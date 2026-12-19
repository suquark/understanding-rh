import RH.Geometry.Reflection.Rows.Quote
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]


def Fixed [DecidableEq S] (q : Obj K S → ℝ) (W D T : Obj K S)
    (i j : Plane → S) (A B : Finset (Finset Plane)) (M : ℝ) :=
  q T ≤ M ∧ q D ≤ q W ∧
    (∀ Z ∈ A, width q (Z.image i) = Flat.width Z) ∧
    (∀ Z ∈ B, width q (Z.image j) = Flat.width Z)

/-- The row depends on the requested finite list. Affine elimination
recovers the common equalities on demand without choosing a price
of any of the remaining tensors. -/
theorem fix_prices [DecidableEq S] {i j : Plane → S} {W D T : Obj K S}
    {A B : Finset (Finset Plane)} {M : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Filter (Obj K S → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ q in G, Checks q W D T i j A B M ε) :
    ∃ F : Filter (Obj K S → ℝ), F.NeBot ∧ Sheet F id ∧ Settled F id ∧
      ∀ᶠ q in F, Fixed q W D T i j A B M := by
  let tol (n : ℕ) := 1/((n:ℝ)+1)
  choose H live rules stage using fun n => h (tol n) (by unfold tol; positivity)
  let G := Filter.bind (atTop : Filter ℕ) H
  have lift (P : (Obj K S → ℝ) → Prop) (e : ∀ n, ∀ᶠ q in H n, P q) :
      ∀ᶠ q in G, P q := eventually_bind.mpr (Eventually.of_forall e)
  have ok : Sheet G id := ⟨lift _ fun n => (rules n).zero,
    fun x => lift _ fun n => (rules n).nonneg x,
    fun hx hy => lift _ fun n => (rules n).mul hx hy,
    fun hx c => lift _ fun n => (rules n).tx hx c⟩
  have full : G.NeBot := by
    constructor
    intro e
    have z : ∀ᶠ _ in G, False := by rw [e];simp
    obtain ⟨n,f⟩ := (eventually_bind.mp z).exists
    have := live n
    exact f.exists.choose_spec
  have small {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ p in G, Checks p W D T i j A B M ε := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
    apply eventually_bind.mpr
    filter_upwards [eventually_ge_atTop n] with k hk
    have b : tol k ≤ ε := by
      unfold tol
      rw [div_le_iff₀ (by positivity)]
      linarith only [(div_lt_iff₀ he).mp hn,
        mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ k by exact_mod_cast hk) he.le,he]
    filter_upwards [stage k] with p a
    exact ⟨a.1.trans (by gcongr),a.2.1.trans (by gcongr),
      fun x hx => (a.2.2.1 x hx).trans b,fun x hx => (a.2.2.2 x hx).trans b⟩
  let L := closeRows G id
  have ne : L.NeBot := by
    unfold L
    rw [← map_neBot_iff Prod.fst,projection_eq]
    infer_instance
  have new : Sheet L Prod.snd := by
    refine ShortFit.correct ok.zero ok.nonneg ?_ ?_
    · intro a b ha hb ε he
      filter_upwards [ok.mul ha hb] with _ e
      simpa [e] using he.le
    intro a m ha c ε he
    filter_upwards [ok.tx ha c] with _ e
    obtain ⟨x,mx,le⟩ := e
    exact ⟨x,mx,le.trans (le_add_of_nonneg_right he.le)⟩
  let F := L.map Prod.snd
  have exactRules : Settled F id := fun c hc =>
    eventually_map.mpr (settled G id c (fun d e => eventually_map.mp (hc d e)))
  have price : ∀ᶠ p in F, p T ≤ M := by
    apply exactRules.le (f:=.var T) (g:=.fixed M)
    intro ε he
    apply eventually_map.mpr
    filter_upwards [over.eventually (small (half_pos he)),close (half_pos he)] with p a b
    change p.2 T ≤ M + ε
    have ne : |p.2 T - p.1 T| ≤ ε/2 := b T
    linarith only [a.1,(abs_le.mp ne).2]
  have gap : ∀ᶠ p in F, p D ≤ p W := by
    apply exactRules.le (f:=.var D) (g:=.var W)
    intro ε he
    apply eventually_map.mpr
    have z : 0 < ε/3 := by positivity
    filter_upwards [over.eventually (small z),close z] with p a b
    change p.2 D ≤ p.2 W + ε
    have ne (x) : |p.2 x - p.1 x| ≤ ε/3 := b x
    linarith only [a.2.1,(abs_le.mp (ne D)).2,(abs_le.mp (ne W)).1]
  have exactVal (x : Obj K S) (v : ℝ)
      (imp : ∀ p ε, Checks p W D T i j A B M ε → |p x - v| ≤ ε) :
      ∀ᶠ p in F, p x = v := by
    apply exactRules.coe
    intro ε he
    apply eventually_map.mpr
    filter_upwards [over.eventually (small (half_pos he)),close (half_pos he)] with p a b
    exact (abs_sub_le (p.2 x) (p.1 x) v).trans
      ((add_le_add (b x) (imp _ _ a)).trans_eq (add_halves _))
  refine ⟨F,(map_neBot_iff _).mpr ne,new.mapped,exactRules,
    price.and (gap.and (Eventually.and ?_ ?_))⟩
  · exact (eventually_all_finset A).mpr fun Z m =>
      exactVal _ _ (fun _ _ a => a.2.2.1 Z m)
  · exact (eventually_all_finset B).mpr fun Z m =>
      exactVal _ _ (fun _ _ a => a.2.2.2 Z m)
end FiniteReflection
