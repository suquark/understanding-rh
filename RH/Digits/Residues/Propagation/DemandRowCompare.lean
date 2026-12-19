module
public import RH.Digits.Residues.Propagation.DemandRowCompletion
public import RH.Bounds.Lower.DemandReadPower
public import RH.Digits.Residues.Propagation.UEmpty
import all RH.Geometry.Reflection.Probes.ComparisonSector
import all RH.Geometry.Reflection.Probes.ComparisonMain
import RH.Bounds.PrimePowers.Readout.Change
import RH.Digits.Labels.Representation

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}

variable {κ : Type} [Finite κ]

private lemma bare (T : View Plane E) {α : Type} [Finite α] (M : α → Mask) (x : α → E → ZMod q)
    (t : ℝ) :
    J.toFamily.bose (RingHom.id (ZMod q)) t (T.maskBose M x) 1 =
    J.toFamily.graded ((T.maskBose M x).graded t 1) := by
  refine congrArg (fun Z : Bose (ZMod q) E _ => J.toFamily.graded (Z.graded t 1)) ?_
  rw [View.map_maskBose]
  rfl

public lemma table_read (T : View Plane E) (z : E → κ → ZMod q)
    (s : Fin 3 → Finset Plane) {α : Type} [Finite α] (M : α → Mask)
    (x : α → E → ZMod q) (t : ℝ) :
    count J T M x t + showRows G (fun _ : Unit => J.baseline (κ → ZMod q) s) ≤
      count J (T.read z s) M (fun i => x i ∘ Shares.base) t := by
  rw [count_formula,count_formula,add_right_comm]
  apply add_le_add_left
  rw [bare,bare]
  have e := J.graded_baseline ((T.maskBose M x).graded t 1) z s
  rw [← Bose.graded_read] at e
  refine e.trans_eq ?_
  refine congrArg (fun Z : Bose (ZMod q) (Shares (Fin 3) z) _ =>
    J.toFamily.graded (Z.graded t 1)) ?_
  rw [View.comap_maskBose]
  rfl

private lemma subtract (P : Panel G) (a b c : Ω → ℝ)
    (src : P + showRows G (fun _ : Unit => b) ≤ showRows G (fun _ : Unit => a)) :
    P ≤ showRows G (fun _ : Unit => fun u => c u + (a u - c u - b u)) := by
  induction P using Panel.ind with
  | _ α A =>
    rw [add_rows] at src
    refine le_rows.mpr fun i ε he => ?_
    obtain ⟨_,good⟩ := le_rows.mp src (i,()) ε he
    refine ⟨{()},?_⟩
    filter_upwards [good] with u ⟨_,_,e⟩
    refine ⟨(),Finset.mem_singleton_self _,?_⟩
    change A i u + b u ≤ a u + 0 + ε at e
    linarith only [e]

variable {J} [Nonempty E] {T : View Plane E}

public theorem cost_le_table
    (z : E → κ → ZMod q) {f : PL}
    (s : Fin 3 → Finset Plane)
    (hF : ∀ P, f P ≤ Profile.mask s P) :
    bound J T (singleBand z f) (fun u => J.center T u + J.maskCost T z s u) := by
  intro t ht α _ M x F δ hδ source below
  have step := table_read J T z s M x t
  have top : count J (T.read z s) M (fun i => x i ∘ Shares.base) t ≤
      base J (T.read z s) := by
    refine (family_free (meter J t _) (Bose.empty (ZMod q) (T.read z s)) M
      (fun i => Signal.C (x i ∘ Shares.base)) (free J ht) ?_).trans_eq (at_empty J _ ht)
    intro a
    obtain ⟨i, hi⟩ := source a
    obtain ⟨hx, hf'⟩ := Prod.mk.inj hi
    rw [← hx]
    exact ⟨_, Bose.read_lane T z s i, (below a 0).trans_lt
      ((sub_lt_self _ hδ).trans_le (by rw [← hf']; exact hF 0)), fun P =>
      (below a P).trans ((sub_le_self _ hδ.le).trans (by rw [← hf']; exact hF P))⟩
  exact subtract _ _ _ (J.center T) (step.trans top)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
