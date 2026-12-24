import RH.Digits.Multiplicity.WeightPaidTagSupport

/-! The raw positions use a common positive half-width. At each position
the original pair records and the permutation suffice for the signed
output. Each position keeps its own pair of shares. The two sites sum the
shares modulo the same power of two before the quotient is used. -/
namespace UniformDigits.Whole.Tag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open BinaryTag BinaryCompute Activation NumberField Primes
open OneLine (Scale offLine)
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {v : Params} {n : ℕ}

/-- One choice for every position, lane, dilation and finite place. -/
def halfWidth (v : Params) : ℝ := 1 / (16*(v.m:ℝ)^1200)

theorem width (v : Params) :
    0 < halfWidth v ∧ halfWidth v ≤ 1/16 ∧
      ∀ j : Index v, halfWidth v ≤ (Scale.ofInput (atPosition v j)).D.layout.χ / 4 := by
  have h : 1 ≤ (v.m:ℝ) := by exact_mod_cast v.m_pos
  have hn := one_le_pow₀ h (n:=1200)
  unfold halfWidth
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hn),?_⟩
  intro j
  let u := atPosition v j
  have hb : 0 < (u.B:ℝ) := (Scale.ofInput u).D.layout.B_pos
  have hB : (u.B:ℝ) ≤ (v.m:ℝ)^100 := by
    change (u.B:ℝ) ≤ (u.m:ℝ)^100
    exact_mod_cast u.precision_upper
  have h12 := pow_le_pow_left₀ hb.le hB 12
  rw [← pow_mul,show 100*12=1200 by decide] at h12
  change _ ≤ 1/(u.B:ℝ)^12/4
  rw [div_div]
  rw [mul_comm (16:ℝ)]
  have hp : 0 < (u.B:ℝ)^12 * 4 := mul_pos (pow_pos hb _) (by norm_num)
  have hnn : 0 ≤ (v.m:ℝ)^1200 := zero_le_one.trans hn
  exact one_div_le_one_div_of_le hp (mul_le_mul h12 (by norm_num : (4:ℝ) ≤ 16)
    (by norm_num) hnn)

private theorem permutation (v : Params) (n : ℕ) :
    (Weight.Table.rawView v n).center.HoldsOn (permutationSites (controllerHeight v)) (Weight.Table.rawTerms v n).π := by
  intro s hs
  refine .actual fun a b h => ?_
  exact (BinaryView.origin_le v n h.1.1).2 (Finset.mem_insert_of_mem hs)

variable {S : Sensors (𝓞 K) (Assign v n)} {l ρ δ : ℝ} {core : Band}

/-- The local input to the permutation step is the strip estimate
for each returned integer. All positions use the same assignment. -/
def Tested (v : Params) (n : ℕ)
    (S : Sensors (𝓞 K) (Assign v n)) (w : FinPlace K) (l ρ : ℝ) : Prop :=
  ∀ j : Index v, ∀ b i r,
    (actual (table v n) S w v.m l ρ (layouts v)).F (cast w.whole (Assign v n)
      (fun a => ((Weight.Table.rawTerms (atPosition v j) n).answer b i r (proj v n j a)).z))
      v.m (fun _ p => ¬ OneFan.Strip (Scale.ofInput (atPosition v j)).D p)

theorem Z_tag {w : FinPlace K} (h : Tested v n S w l ρ) (r : Fin n)
    (wide : ∀ j : Index v, δ ≤ (Scale.ofInput (atPosition v j)).D.layout.χ / 4) :
    (actual (table v n) S w v.m l ρ (layouts v)).F
      (cast w.whole (Assign v n) (Z v n r ∘ old v n)) v.m (offLine δ) := by
  have eq : Z v n r ∘ old v n = ∑ j : Index v, z v n j r ∘ proj v n j := by
    funext i
    rw [Finset.sum_apply]
    rfl
  rw [eq, _root_.map_sum]
  refine OneFan.sum_mem le_rfl ?_
  intro j _
  let T := (Weight.Table.rawTerms (atPosition v j) n).pull (proj v n j)
  refine signed_line (T := T) (wide j) (h j) ?_ r
  exact perm_entry (s := Scale.ofInput (atPosition v j)) (height_le (atPosition v j))
    ((permutation (atPosition v j) n).pull_center ((raw_le v n j).trans (table v n).le_center))

theorem lines_of_tests (h : ∀ l ∈ core.carrier, ∀ w : FinPlace K, v.m < w.resPrime.val →
    Tested v n S w l ρ) : BinaryTag.Lines v.m core (table v n) S (y v n) ρ := by
  obtain ⟨hp,hd,wide⟩ := width v
  exact ⟨layouts v,halfWidth v,hp,fun l hl w hw r => y_tag r hd (Z_tag (h l hl w hw) r wide)⟩

end
end UniformDigits.Whole.Tag

/-! A first-order band exclusion for each actual input suffices.
The argument is independent of how a sensor produced the exclusion. -/
namespace UniformDigits.Whole.Tag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open BinaryTag BinaryCompute Activation NumberField Primes
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {u v : Params} {n : ℕ} {l ρ : ℝ}
    {w : FinPlace K}

section Pair
variable {I : Type} {A : View Plane I} {S : Sensors (𝓞 K) I}
    {L : ℕ → OneBox.Layout}

theorem pair_of_band {x : I → OneCompute.Input} {t : I → OneCompute.Fan}
    (G : BinaryChoice.Geometry (OneLine.Scale.ofInput u).D)
    (ord : Weight.Table.records (v := u) G x t ≤ A) (j : ℕ) (hj : (OneLine.Scale.ofInput u).D = L j)
    (one : (actual A S w u.m l ρ L).F (cast w.whole I (OneCompute.signal u x)) 1
      (fun _ p => ¬ (OneLine.Scale.ofInput u).D.box.Band p)) :
    (actual A S w u.m l ρ L).F (cast w.whole I
      (fun i => (Weight.Program.run u (x i) (t i)).z)) u.m
      (fun _ p => ¬ OneFan.Strip (OneLine.Scale.ofInput u).D p) := by
  let H := allReads A (u.q : ℤ)
  have support : ∀ U p, H.support U p = U.support (BinaryChoice.vec p) := fun _ _ => rfl
  let z := Weight.Table.holds (v := u) (H := H) G ord support allReads_held
  have seed : OneHold.Seed (BinaryChoice.plane A H support allReads_held)
      (actual A S w u.m l ρ L) (cast w.whole I) :=
    BinaryChoice.seed (V := A) (H := H) support allReads_held (fun h => BinaryTag.cell h)
  have coeff : Weight.Paid.Coefficients z := by
    intro n k
    have hx : A.center.HoldsOn z.Ux (fun i => (x i).x) := z.left
    have ha : A.center.HoldsOn z.Ux (fun i => ((x i).A : ℤ)) := z.label
    exact hx.map₂ ha (fun bit label => Weight.factor u.m u.h bit n * label^k)
  exact Weight.Holds.strip_of_band (d:=BinaryChoice.Order.tags G.forward (actual A S w u.m l ρ L))
    z coeff (BinaryChoice.Order.seed G.forward seed)
    (BinaryChoice.Order.cut G.forward (cut_at j hj ((Int.castRingHom w.whole).compLeft I (OneCompute.signal u x)))) one

end Pair

variable {S : Sensors (𝓞 K) (Assign v n)} {core : Band}

theorem lines
    (h : ∀ l ∈ core.carrier, ∀ w : FinPlace K, v.m < w.resPrime.val →
      First v n (proj v n) (table v n) S w l ρ) :
    BinaryTag.Lines v.m core (table v n) S (y v n) ρ :=
  lines_of_tests fun l hl w hw j b i r => by
    let T := (Weight.Table.rawTerms (atPosition v j) n).pull (proj v n j)
    exact pair_of_band (u := atPosition v j) (L := layouts v) (A := table v n)
      (w := w) (S := S) (l := l) (ρ := ρ) (x := T.w b i r) (t := T.t b i r)
      (Weight.Table.geo (atPosition v j) b i)
      (fun _ _ _ e => (raw_le v n j e).2 b i r)
      j (layout_at v j) (h l hl w hw j b i r)

end
end UniformDigits.Whole.Tag
