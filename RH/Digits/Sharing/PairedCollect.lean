module
public import RH.Digits.Sharing.PairedTri
public import RH.Digits.Recovery.Low.PairedDigit
import all RH.Digits.Comparison.FrameExistence
import RH.Digits.Arithmetic.Residue
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open PriceDescent.Window
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
variable {Ω : Type*} {μ : Filter Ω}
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {J : Ice μ (ZMod Q.q)}
variable {L : Ω → ℝ} {d : Digit s}

variable {E F : Type} {n : ℕ}
variable [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o : Fin n → F → 𝓞 K}

private lemma collect_table_paired (hs : J.balance Q d W o L (n * (4 / d.R)))
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    ∀ᶠ a in μ, (n * (apertureMass * log Q.q - d.τ * penalty Q) + (L a - J.center W a)) ≤
      J.maskCost (V.prod W) (fun z => u z.1 + fun i => Q.res (o i z.2)) (ReadFrame.atDepth s.N).shares a := by
  have h := carry_one_paired J V W u (fun e i => Q.res (o i e)) (ReadFrame.atDepth s.N).shares 0 rfl d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  filter_upwards [h,hs] with a h hs
  rw [div_eq_mul_inv, ← d.τ_sq] at hs
  unfold penalty
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination hs + h

/-- Read with Peel already applied: the top digit in this read is just `o`,
up to carry. -/
lemma collect_each_paired (hs : J.balance Q d W o L (n * (4 / d.R)))
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    ∀ᶠ a in μ, J.maskCost V (residue Q d.j w) (ReadFrame.atDepth s.N).shares a + (n * (apertureMass * log Q.q - d.τ * penalty Q) + (L a - J.center W a)) ≤
      J.maskCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.step d.j * o i t.2)) (ReadFrame.atDepth s.N).shares a := by
  -- Split each vector into its remainder and its top digit.
  let f := (DigitPrime.layer Q.q d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  let lift (z : Fin n → ZMod (Q.q ^ d.j)) (i : Fin n) : ZMod (Q.q ^ (d.j + 1)) :=
    ((z i).val : ZMod (Q.q ^ (d.j + 1)))
  let dec (z : Fin n → ZMod (Q.q ^ (d.j + 1))) (i : Fin n) := DigitPrime.highDigit d.j (z i)
  have lo (z) : g (lift z) = z := by
    funext i
    change Q.trunc (Nat.le_succ d.j) ((z i).val : ZMod (Q.q ^ (d.j + 1))) = z i
    rw [map_natCast, ZMod.natCast_zmod_val]
  have split (l a t) : l + f a = t ↔ g t = g l ∧ a = dec t - dec l := by
    constructor
    · intro h
      have h' (i) := (DigitPrime.layer_decode (Q.trunc (Nat.le_succ d.j))
        (l i) (t i) (a i)).mp (congrFun h i)
      exact ⟨funext fun i => (h' i).1,funext fun i => (h' i).2⟩
    · rintro ⟨e,h⟩
      exact funext fun i => (DigitPrime.layer_decode (Q.trunc (Nat.le_succ d.j))
        (l i) (t i) (a i)).mpr ⟨congrFun e i,congrFun h i⟩
  let pack : (Fin n → ZMod (Q.q ^ d.j)) × (Fin n → ZMod Q.q) ≃
      (Fin n → ZMod (Q.q ^ (d.j+1))) :=
    { toFun := fun z => lift z.1 + f z.2
      invFun := fun z => (g z,dec z - dec (lift (g z)))
      left_inv := fun z => by
        obtain ⟨l,r⟩ := (split (lift z.1) z.2 _).mp rfl
        rw [lo] at l
        exact Prod.ext l (by simp only [l,r.symm])
      right_inv := fun z => (split _ _ _).mpr ⟨(lo _).symm,rfl⟩ }

  -- Express the reads in this language.
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.step d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  let c e (l : Fin 3 → _) := dec (x e) - dec (∑ᶠ i, lift (l i))
  have split := split_table_paired V W (ReadFrame.atDepth s.N).shares J (g ∘ x)
    (fun e l r => c e l + y r) (fun a => x a.1 + f (y a.2)) pack (by
      intro e r l v
      change (∑ᶠ i, (lift (l i) + f (v i))) = _ ↔ _ = g (x e) ∧ _
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),← map_finsum f (Set.toFinite _)]
      have rule := split (∑ᶠ i, lift (l i)) ((∑ᶠ i, v i) - y r) (x e)
      rw [map_finsum g (Set.toFinite _),finsum_congr (fun i => lo (l i)),
        map_sub,← add_sub_assoc,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at rule
      rw [rule,eq_comm (a:=g (x e))])
  let u := fun z : Shares (Fin 3) (g ∘ x) => c z.base z.part
  filter_upwards [split,collect_table_paired hs (V.read (g ∘ x) (ReadFrame.atDepth s.N).shares) u]
    with a e b
  exact (add_le_add le_rfl b).trans_eq e

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
