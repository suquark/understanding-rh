-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Cost.Labels
public import RH.Tensor.Wires.Basic
public import RH.Tensor.Cost.Tensor

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace FiniteMirror.Direct
variable {K S : Type} [Field K]
open scoped Classical

/-- One edge from the anchor to each occurrence supplies a shared bit. -/
lemma broadcast {I : Type} [Fintype I] (a : S) (f : I → S) :
    (∏ i, (Raw.edge K (f i) a (Fin 2)).obj).Res (Raw.label K f (Fin 2)).obj := by
  let r := Raw.label K f (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  let g := fun _ : S => a
  have h (i : I) : r.lay.At (f i) (c i) := fun _ _ e => e i rfl
  have alone : (1 : Obj K S).Res (Raw.of (r.lay.map g) r.val).obj := by
    apply Obj.Res.pure one_ne_zero
    exact Layout.At.pure (s:=a) (fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl)))
  have take := TensorPrice.relay r.val (r.lay.map g) r.lay c f (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)
  simpa only [one_mul] using (alone.mul (.refl _)).trans take

end FiniteMirror.Direct
