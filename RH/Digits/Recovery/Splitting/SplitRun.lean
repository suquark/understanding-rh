module
public import RH.Digits.Recovery.Splitting.SplitRoute
public import RH.Digits.Recovery.Splitting.SplitChain

/-! At a branch the first child receives g and the second receives x-g.
Only the integer output table of the first child, with its projection,
is needed to start the second. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.Route

open Birth ExactSites IntegerPad NumberField
variable {n : ℕ}

def run : Route n → ℚ → Finset Coord → Program (Bin n → ℤ)
  | .leaf i, _, _ => fun d z =>
    IntegerPad.unit (fun (m : ℤ) j => if j = i then m else 0) d z
  | .fork v l r, a, s => fun d z =>
    chain (IntegerPad.fork a v s)
      (l.run a (s ∪ ExactSites.tips a v)) (r.run a (s ∪ ExactSites.tips a (-v)))
      (fun u w j => u j + w j) d z

variable {K : Type} [Field K] [NumberField K] [IntegralChart K] {S T M N : State}
  {a : ℚ} {s : Finset Coord} {x : S.E → 𝓞 K}

def Encodes (t : Route n) (a : ℚ) (s : Finset Coord) (x : S.E → 𝓞 K)
    (T : State) (f : Hom S T) (y : T.E → Bin n → 𝓞 K) : Prop :=
  Produces (t.run a s) (fun e => chartIntegral K (x e)) f
    (fun e i => chartIntegral K (y e i))

theorem leaf_ok (i : Bin n) :
    (leaf i).Encodes a s x S (.id S) (fun e j => if j = i then x e else 0) := by
  have eq : (fun e j => chartIntegral K (if j = i then x e else 0)) =
      (fun (m : ℤ) j => if j = i then m else 0) ∘ fun e => chartIntegral K (x e) := by
    funext e j
    simp only [Function.comp_apply,apply_ite (chartIntegral K),map_zero]
  unfold Encodes
  rw [eq]
  intro X d u z disp same
  exact unit_ok (S:=S) (fun m j => if j = i then m else 0) (fun e => chartIntegral K (x e)) d u z disp same

theorem branch_ok {f : Hom S T} {g : Hom T M} {h : Hom M N} {v : Coord}
    {l r : Route n} {y : T.E → 𝓞 K × 𝓞 K} {u : M.E → Bin n → 𝓞 K}
    {w : N.E → Bin n → 𝓞 K} (first : Halves K a v s x T f y)
    (up : l.Encodes a (s ∪ ExactSites.tips a v) (fun t => (y t).1) M g u)
    (down : r.Encodes a (s ∪ ExactSites.tips a (-v)) (fun t => (y (g t)).2) N h w) :
    (Route.fork v l r).Encodes a s x N (f.trans (g.trans h))
      (fun t i => u (h t) i + w t i) := by
  unfold Halves at first
  unfold Encodes at up down ⊢
  simp only [map_add]
  exact chain_ok first up down (fun u w j => u j + w j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.Route
end
