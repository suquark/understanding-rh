import RH.Primes.Intervals.DilationHit
import RH.Primes.Intervals.A40Cuts

/-! Enumerate the interval sets used by the ordinary rational argument.
Every run uses integers and rationals. Band and the real-valued mesh occur
only in the proofs that this enumeration has the desired meaning. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace ExactBands
open Round Real Finset DilationGrid ShiftTable
open Restart (Table Prints liftPair)
open private good_ray separated_ray from RH.Primes.Grid.GridBands

def exactRay (b A k : ℕ) : ℚ × ℚ :=
  let x := (k:ℚ) / ((b:ℚ)*A)
  (x, (1 + 1/(A:ℚ))*x)

def rays (b A : ℕ) : Table :=
  ((range (b^2*A+1)).filter (fun j =>
    marks A j ≤ b^2*A ∧ (exactRay b A (marks A j)).2 ≤ b)).image
      (fun j => exactRay b A (marks A j))

def highs (b m A : ℕ) : Finset Table :=
  (rays b A).powerset.filter (fun D =>
    Nat.log 2 m ≤ A * D.card ∧ D.card ≤ A * Nat.log 2 m)

variable {b m A t q n : ℕ} {H L I : Band} {D : Table}

lemma ray_eq (k : ℕ) : liftPair (exactRay b A k) = ray b A k := by
  unfold liftPair exactRay ray
  push_cast
  rfl

theorem rays_eq (b A : ℕ) : ladder b A = (rays b A).image liftPair := by
  have h (j : ℕ) : (ray b A j).2 ≤ b ↔ (exactRay b A j).2 ≤ b := by
    rw [← ray_eq]
    change (((exactRay b A j).2 : ℚ) : ℝ) ≤ (b:ℝ) ↔ _
    norm_cast
  ext z
  simp only [ladder,rays,image_image,mem_image,Function.comp_apply,ray_eq,h]

theorem lift_injective : Function.Injective liftPair := by
  intro a b e
  exact Prod.ext (Rat.cast_injective (congrArg Prod.fst e))
    (Rat.cast_injective (congrArg Prod.snd e))

theorem high_complete (h : Test b m A H) : ∃ D ∈ highs b m A, Prints D H := by
  let D := (rays b A).filter (fun z => liftPair z ∈ H.intervals)
  have rep : Prints D H := by
    unfold Prints
    ext z
    constructor
    · intro hz
      have hz' := h.fixed hz
      rw [rays_eq] at hz'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hz⟩,rfl⟩
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hu).2
  have card : H.card = D.card := by
    change H.intervals.card = D.card
    rw [show H.intervals = _ from rep,card_image_of_injective _ lift_injective]
  exact ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),card ▸ h.many,card ▸ h.few⟩,rep⟩

theorem high_sound (hb : 0 < b) (hA : 0 < A) (hD : D ∈ highs b m A) :
    ∃ H, Test b m A H ∧ Prints D H := by
  obtain ⟨sub,h₁,h₂⟩ := mem_filter.mp hD
  have fixed : D.image liftPair ⊆ ladder b A := by
    rw [rays_eq]
    exact image_mono liftPair (mem_powerset.mp sub)
  have pos : 0 < 1/(b:ℝ) := by positivity
  let G : Band := {
    intervals := D.image liftPair
    pos := fun _ hz => pos.trans_le (good_ray hb hA (fixed hz)).1
    lt := fun _ hz => (good_ray hb hA (fixed hz)).2.1
    separated := fun _ hz _ hw h =>
      (separated_ray hb hA (fixed hz) (fixed hw) h).imp le_of_lt le_of_lt }
  have card : G.card = D.card := card_image_of_injective _ lift_injective
  refine ⟨G,⟨?_,card.symm ▸ h₁,card.symm ▸ h₂,fixed⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,lo,hi⟩ := G.mem_carrier.mp hx
  obtain ⟨l,_,h⟩ := good_ray hb hA (fixed hz)
  exact ⟨l.trans lo,hi.trans h⟩

/-- The same shift vector supplies an outer and an inner table. -/
def shift (z : Fin n → Fin (2*t)) (i : Fin n) : ℤ := ((z i).val : ℤ) - (t:ℤ)

def row (q m : ℕ) (z : Fin n → Fin (2*t)) (r : ℚ) : Table :=
  univ.image (fun i : Fin n =>
    (edge q n (m^4) i * (q:ℚ)^(shift z i) * r,
      edge q n (m^4) (i.val+1) * (q:ℚ)^(shift z i) / r))

def rows (q m : ℕ) (z : Fin n → Fin (2*t)) : Table × Table :=
  (row q m z 1, row q m z (1+1/(m:ℚ)^32))

lemma shift_valid (z : Fin n → Fin (2*t)) : Valid t (shift z) := by
  intro i
  have h := (z i).isLt
  unfold shift
  omega

lemma encode {a : Fin n → ℤ} (h : Valid t a) : ∃ z : Fin n → Fin (2*t), shift z = a := by
  refine ⟨fun i => ⟨(a i + t).toNat, ?_⟩,?_⟩
  · have := h i
    omega
  · funext i
    simp only [shift]
    have := h i
    omega

lemma row_eq {g : Mesh (log q) n} (hq : 1 < q) (hg : g.Fixed (m^4) (m^4))
    (z : Fin n → Fin (2*t)) (r : ℚ) {B : Band} (h : g.Lifted (shift z) (r:ℝ) B) :
    Prints (row q m z r) B := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ep (k : ℤ) : exp (k*log q) = (q:ℝ)^k := by
    rw [← log_zpow,exp_log (by positivity)]
  unfold Prints row
  rw [image_image]
  ext u
  rw [h u]
  simp only [mem_image,mem_univ,true_and,Function.comp_apply,liftPair]
  apply exists_congr
  intro i
  rw [Mesh.left,Mesh.right,exp_add,exp_add,ep,
      ← edge_eq hq hg _ i.isLt.le,← edge_eq hq hg _ i.isLt]
  push_cast
  exact eq_comm

theorem rows_complete (hq : 1 < q) (hb : b = q^t)
    (hc : Mesh.Coded b q n (m^4) (1/(m:ℝ)^32) L I) :
    ∃ z : Fin n → Fin (2*t), Prints (rows q m z).1 L ∧ Prints (rows q m z).2 I := by
  obtain ⟨g,a,hg,hv,hl,hi⟩ := hc
  obtain ⟨z,rfl⟩ := encode ((valid_iff g hb).mpr hv)
  exact ⟨z,row_eq hq hg z 1 (by simpa only [Rat.cast_one] using hl),
    row_eq hq hg z (1 + 1/(m:ℚ)^32) (by push_cast; exact hi)⟩

end ExactBands
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
