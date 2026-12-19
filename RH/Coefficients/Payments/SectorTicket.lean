module
public import RH.Coefficients.Payments.SectorPair
public import RH.Coefficients.Exchange.Pressure
public import RH.Coefficients.Family.SectorFamilyExchange

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] {p : ℕ} {D : LocalData R K p} {t : ℝ}

namespace Comparison
variable {J : Comparison G D t L}
    {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
    {w v : BoseWeight K L X} {a b : ℝ}

open LocalData

open Pressure.Exchange
variable [CharZero K] [Fact p.Prime]
structure Operations (J : Comparison G D t L) : Prop where
  lower : WeightLower J.hot t
  free : WeightFree J.cold t
  insert_hot : Insert D t J.P J.hot
  insert_cold : Insert D t J.H J.cold
  pair : PairStep J

variable (op : Operations J)

include op in
theorem compile [Finite X] {x : Signal R L X} {A : Fee} {n : ℕ} {f : PL}
    (h : T.Receipt p n x f A) (hn : n ≤ p) :
    J.Rated false T n x f A.eval := by
  induction h with
  | bottom => exact .bottom
  | read h => exact .read op.lower op.free op.insert_hot op.insert_cold h
  | dvd h => exact .divisible h hn
  | frob h hd r =>
    exact .by_residue (.read op.lower op.free op.insert_hot op.insert_cold h) hd r
  | add _ _ u v => exact .add (u hn) (v hn)
  | sup _ _ hs ht u v => exact .sup op.lower op.free (u hn) (v hn) hs ht
  | mono _ h u => exact .mono (u hn) h
  | smul _ r u => exact .smul (u hn) r
  | mul _ h u => exact .mul (u hn) h
  | mul_add _ _ a b c d e f u v =>
    exact .product_order op.pair (u (by omega)) (v (by omega)) a b d e c f

omit [CharZero K] [Fact p.Prime] in
private theorem shift_apply (a : Pair) (c : ℝ) (x : Plane) :
    (Score.shift c a).pl x = a.pl x + c := by
  have h : Score.shift c a = a + ⟨0,c⟩ := by ext <;> simp
  simp [h]

def fresh [Finite X] (J : Comparison G D t L) (T : J.Space X) (M : SimpleMask) (n : ℕ) :
    J.Space (X ⊕ Unit) where
  T := T.T.phaseSide (D.loweredDual n M.head) (fun y => D.loweredDual n (M.row y))
  ρ := Sum.elim T.ρ (fun _ => D.owe n)
  γ := Sum.elim T.γ (fun _ => D.owe n)
  valid := by
    rintro (i|i)
    · exact (T.valid i).rename J.scalar.ultra (fun _ => rfl)
    · exact Score.payable.var _ rfl

omit [CharZero K] [Fact p.Prime] in
theorem fresh_eq [Finite X] (J : Comparison G D t L) (T : J.Space X)
    (M : SimpleMask) (n : ℕ) (r : ℝ) :
    (J.fresh T M n).atScale r = turn D (T.atScale r) M n r := by
  unfold Weighted.atScale fresh turn Score.tilt Bose.phaseSide Bose.addRows Bose.addTaps
  congr 1
  · funext i; cases i <;> rfl
  · funext i; cases i <;> rfl

omit [CharZero K] [Fact p.Prime] in
theorem fresh_into [Finite X] (J : Comparison G D t L) (T : J.Space X) (M : SimpleMask) (n : ℕ) :
    T.Into (J.fresh T M n) Sum.inl := by
  refine ⟨fun _ => rfl,fun r => ?_⟩
  rw [fresh_eq]
  exact ((T.atScale r).embeds_addRows _).trans (Bose.embeds_addTaps ..)

omit [CharZero K] [Fact p.Prime] in
theorem fresh_tapped [Finite X] (J : Comparison G D t L) (T : J.Space X)
    (M : SimpleMask) (n : ℕ) :
    ∃ g : PL, (∀ r, ((J.fresh T M n).atScale r).Tapped (Signal.var (.inr ()))
      (g + PL.const (r*D.owe n))) ∧ ∀ x, n * D.beta - g (-x) ≤ M.profile x := by
  let a (y : Option M.Y) := D.loweredDual n (y.elim M.head M.row)
  refine ⟨finSup (fun y => (a y).pl), fun r => ?_, fun x => ?_⟩
  · have h : finSup (fun y => (a y).pl) + PL.const (r*D.owe n) =
        finSup (fun y => (Score.shift (r*D.owe n) (a y)).pl) := by
      ext x
      simp only [PL.add_apply,PL.const_apply,PL.finSup_apply,shift_apply]
      rw [monotone_finSup (show Monotone (· + (r*D.owe n)) from
        fun _ _ ht => add_le_add_left ht _)]
    rw [fresh_eq,h]
    refine Tapped.finSup (fun y => Taps.tapped ?_)
    cases y with
    | none => exact Taps.row (T := turn D (T.atScale r) M n r) (.inr ())
    | some y => exact taps_addTaps _ _ _ y
  · have h (y : Option M.Y) :
        n * D.beta - y.elim M.head M.row x ≤ finSup (fun y => (a y).pl) (-x) :=
      (D.loweredDual_neg n (y.elim M.head M.row) x).symm.le.trans
        (le_finSup (fun y => (a y).pl) y (-x))
    rw [M.le_profile]
    exact ⟨sub_le_comm.mp (h none), fun y => sub_le_comm.mp (h (some y))⟩

include op in
theorem one_phase [Finite X] [Finite Y] {U : J.Space Y}
    {z : Signal R L X} {f g : PL}
    (he : (J.basic T).Into U e) (q : LocalData.Sheet D T z f g) (j : q.I) :
    J.Prepaid (J.fresh U (q.mask j) q.n)
      (D.atom false (Signal.rename Sum.inl (Signal.rename e z) * Signal.var (.inr ())))
      (q.code.eval q.gap) := by
  obtain ⟨g',hu,hg⟩ := J.fresh_tapped U (q.mask j) q.n
  rw [Signal.rename_rename]
  refine (compile op q.receipt q.small).extended (he.trans (J.fresh_into U (q.mask j) q.n))
    ⟨Signal.Vanishes.var _,q.positive,Score.payable.var _ rfl,g',hu,?_⟩
  intro y
  linear_combination hg y + q.paid j y

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
