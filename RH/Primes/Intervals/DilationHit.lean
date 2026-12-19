module
public import RH.Primes.Grid.GridBands
public import RH.Primes.Rounding.BandLift

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Real Round Finset

namespace ShiftTable
def Valid {n : ℕ} (t : ℕ) (a : Fin n → ℤ) : Prop :=
  ∀ i, -(t : ℤ) ≤ a i ∧ a i < t

def edge (q n D i : ℕ) : ℚ :=
  if i < n then ((D:ℚ) * mark q n D D i + 1) / ((D:ℚ) * D + 1) else q

variable {t q b m n : ℕ} {a : Fin n → ℤ} {g : Mesh (log q) n}

lemma valid_iff (g : Mesh (log q) n) (hb : b = q^t) :
    Valid t a ↔ ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b := by
  have e : log b = t*log q := by rw [hb, Nat.cast_pow, log_pow]
  have hq := g.period_pos
  constructor
  · intro ha i
    have h₁ : -(t:ℝ) ≤ a i := by exact_mod_cast (ha i).1
    have h₂ : (a i:ℝ)+1 ≤ t := by exact_mod_cast Int.add_one_le_iff.mpr (ha i).2
    rw [e, ← neg_mul]
    exact ⟨(mul_le_mul_of_nonneg_right h₁ hq.le).trans (g.bounds i _).1,
      (g.bounds i _).2.trans (by simpa [add_mul] using mul_le_mul_of_nonneg_right h₂ hq.le)⟩
  intro ha i
  obtain ⟨hL,hR⟩ := ha i
  rw [e] at hL hR
  obtain ⟨x,y⟩ := g.bounds i (a i)
  have hn : (0:ℝ) < n := by exact_mod_cast g.size_pos
  have hxy : g.left i (a i) < g.right i (a i) :=
    sub_pos.mp ((show 0 < log q / n / 2 from by positivity).trans_le (g.length i _).1)
  have l : -(t:ℝ) < (a i:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [neg_mul, add_mul, one_mul]
    exact hL.trans_lt (hxy.trans_le y)
  have u : (a i:ℝ) < t := lt_of_mul_lt_mul_right (x.trans_lt (hxy.trans_le hR)) hq.le
  have v : -(t:ℤ) < a i + 1 := by exact_mod_cast l
  exact ⟨by omega,by exact_mod_cast u⟩

theorem edge_eq (hq : 1 < q) (hg : g.Fixed (m^4) (m^4)) (j : ℕ) (hj : j ≤ n) :
    (edge q n (m^4) j : ℝ) = exp (g.cut j) := by
  unfold edge
  rcases hj.eq_or_lt with rfl|hl
  · rw [ite_eq_right (lt_irrefl _),g.last,exp_log (by exact_mod_cast (show 0 < q by omega))]
    simp
  rw [ite_eq_left hl]
  push_cast
  have h := hg ⟨j,hl⟩
  simp only [Nat.cast_pow] at h
  exact (div_eq_iff (by positivity)).mpr h.symm

end ShiftTable

namespace DilationGrid

/-- Include both ends of each possible ray, and both trims of each shifted
cut, scaled by X/p. This list precedes the choice of all the shifts. -/
def ends (A q b m : ℕ) : Finset ℚ :=
  let h := 1 + 1 / (m : ℚ)^32
  let J := range (m^2*b^104 + 1) ×ˢ Icc (-(b:ℤ)) (b:ℤ)
  let P := Icc 1 (m^2*b^100*b^2) ×ˢ ({h,h⁻¹} : Finset ℚ)
  ((range (b^2*A+1) ×ˢ ({1,1+1/(A:ℚ)} : Finset ℚ)).image
    (fun (k,c) => (k:ℚ) / ((b:ℚ)*A) * c)) ∪
    ((J ×ˢ P).image (fun ((i,k),(p,c)) =>
      ShiftTable.edge q (m^2*b^104) (m^4) i * (q:ℚ)^k * c * ((m:ℚ)^2*b^100)/(p:ℚ)))

/-- One test in each open gap, before the shifts are known. -/
def gaps (E : Finset ℚ) : Finset ℚ :=
  E.biUnion fun x => if h : (E.filter (x < ·)).Nonempty then
    {(x + (E.filter (x < ·)).min' h)/2} else ∅

def net (A q b m : ℕ) : Finset ℚ := gaps (ends A q b m)

def stations (A q b m : ℕ) (H : Band) : Set ℝ :=
  H.carrier ∩ {s | ∃ r ∈ net A q b m, s = (r:ℝ)}

variable {q b m t A : ℕ} {H I L : Band}

private lemma events (hq : 1 < q) (hb : b = q^t)
    (hI : Mesh.Coded b q (m^2*b^104) (m^4) (1 / (m:ℝ)^32) L I)
    (p : Nat.Primes) (hp : p.val ≤ m^2*b^100*b^2)
    (u : ℝ × ℝ) (hu : u ∈ I.intervals) :
    u.1 * Xval b m / p.val ∈ (ends A q b m).image RatCast.ratCast ∧
    u.2 * Xval b m / p.val ∈ (ends A q b m).image RatCast.ratCast := by
  obtain ⟨g,a,hg,ha,_,hin⟩ := hI
  obtain ⟨i,rfl⟩ := (hin u).mp hu
  have ht : (t:ℤ) ≤ b := by
    exact_mod_cast (show t ≤ b by rw [hb]; exact (Nat.lt_pow_self hq).le)
  have hv := (ShiftTable.valid_iff g hb).mpr ha i
  have ha' : a i ∈ Icc (-(b:ℤ)) (b:ℤ) := mem_Icc.mpr ⟨by omega,by omega⟩
  have ep : exp (a i * log q) = (q:ℝ)^(a i) := by
    have h : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    rw [← log_zpow,exp_log (by positivity)]
  have e (j : ℕ) (hj : j ≤ m^2*b^104) (c : ℚ)
      (hc : c ∈ ({1+1/(m:ℚ)^32,(1+1/(m:ℚ)^32)⁻¹} : Finset ℚ)) :
      exp (g.cut j + a i * log q) * c * Xval b m / p.val ∈
        (ends A q b m).image RatCast.ratCast := by
    refine mem_image.mpr ⟨_, mem_union_right _ (mem_image.mpr ⟨((j,a i),p.val,c),
      mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),ha'⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨p.property.pos,hp⟩,hc⟩⟩,rfl⟩),?_⟩
    rw [exp_add,ep,← ShiftTable.edge_eq hq hg _ hj,Xval]
    push_cast
    rfl
  have l := e _ i.isLt.le (1+1/(m:ℚ)^32) (by simp)
  push_cast at l
  refine ⟨l,?_⟩
  have h := e _ i.isLt ((1+1/(m:ℚ)^32)⁻¹) (by simp)
  push_cast at h
  change exp (g.cut _ + _) / _ * _ / _ ∈ _
  rw [div_eq_mul_inv (exp _)]
  exact h

/-- Always use a gap inside the interval. At the right endpoint use
the preceding gap, even when the endpoint itself is marked. -/
private theorem bracket {u v a : ℝ} {E : Finset ℚ}
    (hu : u ∈ E.image RatCast.ratCast) (hv : v ∈ E.image RatCast.ratCast)
    (huv : u < v) (ha : u ≤ a) (ha' : a ≤ v) :
    ∃ r ∈ gaps E, u ≤ (r:ℝ) ∧ (r:ℝ) ≤ v ∧
      ∀ z ∈ E.image RatCast.ratCast, (z < a → z < r) ∧ (a < z → (r:ℝ) < z) := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx,hmax⟩ := exists_max_image (E.filter fun x : ℚ => (x:ℝ) ≤ a ∧ (x:ℝ) < w)
    id ⟨l,mem_filter.mpr ⟨hl,ha,huv⟩⟩
  obtain ⟨hx,hxa,hxw⟩ := mem_filter.mp hx
  have hlow : l ≤ x := hmax _ (mem_filter.mpr ⟨hl,ha,huv⟩)
  have hright : w ∈ E.filter (x < ·) := mem_filter.mpr ⟨hw,by exact_mod_cast hxw⟩
  have hne : (E.filter (x < ·)).Nonempty := ⟨w,hright⟩
  let y := (E.filter (x < ·)).min' hne
  have hxy : x < y := (mem_filter.mp (min'_mem _ hne)).2
  have hyw : y ≤ w := min'_le _ _ hright
  refine ⟨(x+y)/2,mem_biUnion.mpr ⟨x,hx,?_⟩,?_⟩
  · rw [dite_eq_left hne]
    exact mem_singleton_self _
  have h₁ : x < (x+y)/2 := by linarith
  have h₂ : (x+y)/2 < y := by linarith
  refine ⟨by exact_mod_cast (hlow.trans h₁.le), by exact_mod_cast (h₂.le.trans hyw), ?_⟩
  intro z hz0
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hz0
  constructor
  · intro h
    have : z ≤ x := hmax _ (mem_filter.mpr ⟨hz,h.le,h.trans_le ha'⟩)
    exact_mod_cast this.trans_lt h₁
  · intro h
    have : y ≤ z := min'_le _ _ (mem_filter.mpr ⟨hz,by exact_mod_cast (hxa.trans_lt h)⟩)
    exact_mod_cast h₂.trans_le this

/-- The same finite list of midpoints works for all sectors and translations.
A closed-endpoint hit may disappear, but no new hit is created. -/
theorem hit (hq : 1 < q) (hb : b = q^t) (hm : 0 < m)
    (hH : Test b m A H) (hL : RegularL b m q L I)
    (hI : Mesh.Coded b q (m^2 * b^104) (m^4) (1 / (m:ℝ)^32) L I)
    {a : ℝ} (ha : a ∈ H.carrier) :
    ∃ r ∈ stations A q b m H, I.primes (r/Xval b m) ⊆ I.primes (a/Xval b m) := by
  obtain ⟨i,hi,hl,hu⟩ := H.mem_carrier.mp ha
  obtain ⟨k,hk,rfl⟩ := hH.onGrid _ hi
  have e (c : ℚ) (hc : c ∈ ({1,1+1/(A:ℚ)} : Finset ℚ)) :
      (k:ℝ)/((b:ℝ)*A) * c ∈ (ends A q b m).image RatCast.ratCast := by
    refine mem_image.mpr ⟨_, mem_union_left _ (mem_image.mpr
      ⟨(k,c),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),hc⟩,rfl⟩),?_⟩
    push_cast
    rfl
  have e₁ := e 1 (by simp)
  have e₂ := e (1+1/(A:ℚ)) (by simp)
  push_cast at e₁ e₂
  rw [mul_one] at e₁
  rw [mul_comm] at e₂
  obtain ⟨r,hr,hl',hu',hs⟩ := bracket e₁ e₂ (H.lt _ hi) hl hu
  have hr' := H.interval_subset hi (show (r:ℝ) ∈ Set.Icc _ _ from ⟨hl',hu'⟩)
  refine ⟨r,⟨hr',r,hr,rfl⟩,?_⟩
  intro p hp
  have hpp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have bp : 0 < b := by rw [hb]; positivity
  have hX : 0 < Xval b m := by unfold Xval; positivity
  rw [Band.mem_primes] at hp ⊢
  have le := (hL.subset (hL.core_subset hp)).2
  rw [div_mul_eq_mul_div,div_le_iff₀ hX] at le
  have h := (mul_le_mul_of_nonneg_right (hH.subset hr').1 hpp.le).trans le
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < (b:ℝ))] at h
  have bound : (p.val:ℝ) ≤ (m:ℝ)^2*b^100*b^2 := h.trans_eq (by unfold Xval; ring)
  obtain ⟨j,hj,h₁,h₂⟩ := I.mem_carrier.mp hp
  obtain ⟨e₃,e₄⟩ := events (A:=A) hq hb hI p (by exact_mod_cast bound) j hj
  rw [div_mul_eq_mul_div,le_div_iff₀ hX,← div_le_iff₀ hpp] at h₁
  rw [div_mul_eq_mul_div,div_le_iff₀ hX,← le_div_iff₀ hpp] at h₂
  apply I.interval_subset hj
  rw [Set.mem_Icc,div_mul_eq_mul_div,le_div_iff₀ hX,div_le_iff₀ hX,
    ← div_le_iff₀ hpp,← le_div_iff₀ hpp]
  exact ⟨not_lt.mp (fun h => h₁.not_gt ((hs _ e₃).2 h)),
    not_lt.mp (fun h => h₂.not_gt ((hs _ e₄).1 h))⟩

end DilationGrid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
