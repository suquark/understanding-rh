module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Circuits.Defs
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic

/-! Compose printed extensions and their projections. -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl

@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl

variable {f : Hom S T}

theorem Born.refl (S : State) : Born (.id S) 0 := by
  constructor
  · exact .stable S
  · intro X s a k
    exact ⟨[], k⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  constructor
  · exact .weaken h.path hε
  · exact h.replay

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  constructor
  · exact .concat (f:=f.proj) (g:=g.proj) hf.path hg.path
  · intro X s a k
    obtain ⟨p,hp⟩ := hf.replay s a k
    obtain ⟨q,hq⟩ := hg.replay _ _ hp
    refine ⟨p ++ q,?_⟩
    rw [Fan.IntegerPad.Frame.append]
    exact hq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
