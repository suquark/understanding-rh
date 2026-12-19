module
public import RH.Digits.Residues.Propagation.URates
public import RH.Bounds.PrimePowers.Readout.Join
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}

variable {α : Type} [Finite α] {M : α → Mask} {x : α → E → ZMod q}
  [Nonempty E] {v : Plane} {A : ℝ}

omit [Nonempty E] in
lemma count_formula (V : View Plane E) (M : α → Mask) (x : α → E → ZMod q) (t : ℝ) :
    count J V M x t =
      J.toFamily.bose (RingHom.id (ZMod q)) t (V.maskBose M x) 1 +
        value G (-bill M t) := rfl

lemma base_le_count (V : View Plane E) (M : α → Mask) (x : α → E → ZMod q) (ht : 0 < t) :
    base J V ≤ count J V M x t := by
  rw [count_formula,base]
  have e := add_le_add_left (J.under_masks (RingHom.id (ZMod q)) V M x ht) (value G (-bill M t))
  rwa [add_assoc,← value_add,add_neg_cancel,value_zero,add_zero] at e

lemma one_cover (ht : 0 < t) (hM : ∀ i, (M i).profile 0 < 0)
    {A : ℝ} (hA : 0 < A) (V : View Plane E) (i : α)
    (hc : FrobCover q (M i).profile v A) :
    count J (V ⊔ View.copy v (x i)) M x t ≤ count J V M x t + value G (A * q / t) := by
  rw [count_formula,count_formula,add_right_comm _ (value G (-bill M t))]
  refine add_le_add_left ?_ _
  let φ := RingHom.id (ZMod q)
  have hφ : ∀ a, trivAV (ZMod q) (φ a) ≤ 1 := fun _ => trivAV_le_one _
  have hnv := trivAV_ultra (ZMod q)
  have paid : J.toFamily.TapPaid φ t E := by
    intro X _ T a z g hz h0
    exact Bose.fire_tap J.toFamily φ hnv hφ ht T 1 a hz h0
  exact J.toFamily.mask_frob hnv φ hφ ht (V:=V) (x:=x) hM (fun _ : Unit => i)
    (fun _ => rfl) hA (by simpa only [finSup_const] using hc) paid

lemma batch_cover (ht : 0 < t) (hM : ∀ i, (M i).profile 0 < 0)
    (hA : 0 < A) (V : View Plane E) (y : E → α → ZMod q)
    (hc : ∀ i, FrobCover q (M i).profile v A) :
    let z (i : α) (e : E) := y e i
    base J (V ⊔ View.copy v y) ≤
      count J V M z t + value G (Nat.card α * (A * q / t)) := by
  intro z
  let := Fintype.ofFinite α
  have he : View.copy v y = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  apply (base_le_count J _ M z ht).trans
  rw [he]
  have batch := View.price_join_le_add (fun W => count J W M z t) V
    (fun i => View.copy v (z i)) (fun _ => value G (A * q / t))
    (fun W _ i => one_cover J (x:=z) ht hM hA W i (hc i))
  rwa [Finset.sum_const,Finset.card_univ,nsmul_value,← Nat.card_eq_fintype_card] at batch
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
