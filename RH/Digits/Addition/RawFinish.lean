module
public import RH.Bounds.Assembly.DemandPocket
public import RH.Digits.Rows.RawStart
public import RH.Digits.Rows.RowBook
public import RH.Digits.Progress.DemandPairLedger
public import RH.Bounds.Pullback.PullCarrier
public import RH.Prices.Places.Extension.PrimeBase
public import RH.Bounds.Lower.DemandBasic
public import RH.Bounds.Cold.IceCuts
import all RH.Digits.Progress.DemandPairLedger
import all RH.Digits.Progress.CarryOn
import all RH.Digits.Addition.Carry
import RH.Digits.Labels.CenteredPrice
import RH.Digits.Arithmetic.Residue
import RH.Digits.Arithmetic.Box
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance 
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] 
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

open Direct Direct.WindowCost Arith
variable (Z : Kit K)
variable [PrimeBase K]
omit [NumberField K] in
private theorem closed_rows [NeZero n] [Nonempty E] {B : Type} [Finite B]
    (c : Extended Q s E n → Fin n → B)
    (d : DigitLabels.Data E)
    (hd : DigitLabels.Shows d.cols V)
    (u : Extended Q s E n → Fin n → ℤ)
    (same : ∀ x y, u x = u y ↔ c x = c y)
    (red : ∀ x y, c x = c y →
      residue Q s.N w x.1 - x.2.1 - x.2.2 = residue Q s.N w y.1 - y.2.1 - y.2.2)
    (price : ∀ᶠ u in G, n * quota Q plan s s.N ≤
      J.center (V.withFinal a y) u - J.center V u - charge a +
      J.maskCost (V.withFinal a y) (residue Q s.N w) (ReadFrame.atDepth s.N).shares u)
    (cheap : WindowCost.extraCost Z J V (n * (credit s.N s.N / 256)))
    (margin : log Q.q + 1 ≤ quota Q plan s s.N -
       s.N * log Q.q * (ReadFrame.atDepth s.N).F.mass - (log (Nat.card B) - s.N * log Q.q)) :
    let view := DigitLabels.sites V s.N c
    ∀ᶠ z in (trial Z) ×ˢ G,
      valueAt z.1 view + (charge a + n * log Q.q - n / 128) ≤
        J.center (view.withFinal (fun i => (a i).comap Prod.fst)
          (fun i => y i ∘ Prod.fst)) z.2 := by
  intro view
  have hJ : ∀ᶠ u in G, J.center ((V.withFinal a y).read (residue Q s.N w) (ReadFrame.atDepth s.N).shares) u ≤
      J.center (view.withFinal (fun i => (a i).comap Prod.fst)
        (fun i => y i ∘ Prod.fst)) u := by
    let x := residue Q s.N w
    let R := (V.withFinal a y).read x (ReadFrame.atDepth s.N).shares
    let W := view.withFinal (fun i => (a i).comap Prod.fst) (fun i => y i ∘ Prod.fst)
    let back (z : Extended Q s E n) : Shares (Fin 3) x :=
      ⟨z.1,![x z.1 - z.2.1 - z.2.2,z.2.1,z.2.2], by
        rw [finsum_eq_sum_of_fintype,Fin.sum_univ_three]; dsimp; abel⟩
    have onto : Function.Surjective back := by
      intro z
      refine ⟨(z.base,z.part 1,z.part 2),Shares.ext rfl ?_⟩
      have h := z.sum_part
      rw [finsum_eq_sum_of_fintype,Fin.sum_univ_three] at h
      funext i
      change ![x z.base - z.part 1 - z.part 2,z.part 1,z.part 2] i = z.part i
      fin_cases i
      · dsimp; rw [← h]; abel
      · rfl
      · rfl
    have hle : R.comap back ≤ W.center := by
      rintro t b b' ⟨⟨⟨⟨⟨⟨hV,h₁⟩,h₂⟩,hc⟩,hl⟩,hy⟩,h₀⟩
      refine ⟨⟨⟨hV,hl⟩,hy⟩, ?_, fun j hj => ?_⟩
      · intro h
        rw [show b = b' from h₀ h]
      have site := ((DigitLabels.share_entry s.N j t).mpr hj).symm
      fin_cases j
      · exact red b b' (hc (site.trans (DigitLabels.share_axis s.N)))
      · exact h₁ site
      · exact h₂ site
    filter_upwards [J.center_comap R back onto,J.center_mono hle] with u eq le
    change J.center R u ≤ J.center W u
    rw [← eq]
    simpa only [Ice.center,View.center_center] using le
  rw [ReadFrame.F] at margin
  have q : (0:ℝ) < 1/2 := by norm_num
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  let iso : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K)
    ⟨(algebraMap ℚ K).injective,PrimeBase.onto⟩
  -- Three estimates at 1/6 and the base comparison at 1/2 use one unit.
  let m : ℕ := 5
  have small : 3/((m:ℝ)+1) ≤ 1/2 := by norm_num [m]
  let g := (DigitLabels.Labels.modular (Q.q ^ s.N)).vec n
  have sent := ExactPrice.Pullback.Three.sent d g s.N m u iso hd c same Z
  have fresh := ExactPrice.Pullback.Three.exact_fresh s.N J (Fin n → ZMod (Q.q ^ s.N))
  filter_upwards [tendsto_fst.eventually sent,tendsto_snd.eventually fresh,
    tendsto_snd.eventually (J.read_ceiling (Fin n → ZMod (Q.q ^ s.N)) (ReadFrame.atDepth s.N).shares),
    cheap _ q,tendsto_snd.eventually hJ,tendsto_snd.eventually price]
    with z sent val read upper le hp
  rw [Ice.maskCost] at hp
  rw [log_card_vec,log_card_fin_fun] at sent
  rw [val,log_card_vec] at read
  rw [credit_end] at upper
  change valueAt z.1 view ≤ _ at sent
  linarith only [le,hp,small,hn,sent,read,upper,
    mul_le_mul_of_nonneg_left margin (Nat.cast_nonneg n)]

namespace Packed

@[expose] public def Collected
    (i : ℚ →+* K) (Q : DigitPrime ℚ) (P : Paired Z (ints i) Q.res G) (s : Scale Q.q sa)
    (C extra : ℕ) (x : Packed n) : Prop :=
  ∃ (_ : Fintype x.E) (_ : Nonempty x.E) (_ : Fintype x.I)
      (V : View Plane x.E) (a : x.I → Low Q x.E) (y : Fin n → x.E → 𝓞 ℚ),
    x.book.Presents s.L V.center a y y ∧
    AdmissibleOn Q s C extra V a y ∧
    (∀ i e, WidthLE (y i e) (2*s.m*Q.c)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in G,
      (P.old r).H (centerRaw K V).obj + (charge a + n * log Q.q - n / 128) ≤
        P.sheet.center (V.withFinal a y) r + ε

public theorem close_exact (i : ℚ →+* K) (P : Paired Z (ints i) Q.res G)
    (t A : ℕ) (large : 10^6 ≤ Q.q) (hA : Q.C ≤ A)
    (s : Scale Q.q sa) {n : ℕ} [NeZero n]
    (width : (extraFor (Module.finrank ℚ ℚ) t 1 A:ℝ) * Q.c + Q.C ≤ s.m * Q.c)
    (rep : ∀ z, (Q.rep s.N z).val.num = (z.val : ℤ))
    {D : ℕ} (x : Packed n) (hs : x.Growing Z Q ⟨t,extraFor (Module.finrank ℚ ℚ) t 1 A⟩
             D s s.N P.sheet) :
    (x.close Q.q s.N).Collected Z i Q P s (100*D+3) (extraFor (Module.finrank ℚ ℚ) t 1 A) := by
  obtain ⟨_, _, _, V, a, y, w, valid, low, has, tag, height, width_acc, cheap, price⟩ := hs
  let c := horizontal width_acc
  have hr := (ReadFrame.calibrated
    (by exact_mod_cast s.m_pos.trans_le s.m_le_N : 0 < (s.N:ℝ))).1
  have prog : ProgressPair s D ⟨t,extraFor (Module.finrank ℚ ℚ) t 1 A⟩
      (ReadFrame.atDepth s.N) s.N V a y w P.sheet :=
    ⟨⟨x.book,valid⟩,low,has,height,width_acc,tag,price⟩
  have adm := prog.admissible hr _ le_rfl
  let book := x.book
  let g := (DigitLabels.Labels.modular (Q.q ^ s.N)).vec n
  let last := DigitLabels.appendAxis book.data g s.N
    (DigitLabels.left book.acc (fun z => (z.val:ℤ)))
  have shown : DigitLabels.Shows last.cols (DigitLabels.sites V s.N c) := by
    refine DigitLabels.appendAxis_ok valid.listed _ _ _ _ ?_
    rw [show book.acc = fun i e => Rat.integerIndex (w i e) from funext fun i => funext (valid.val i),
        show (fun b : ZMod (Q.q^s.N) => (b.val:ℤ)) = fun b => Rat.integerIndex (Q.rep s.N b)
          from (funext rep).symm]
    exact same_horizontal width_acc
  dsimp only [Packed.close,Collected]
  refine ⟨last.labels.census, inferInstance, inferInstance, DigitLabels.sites V s.N c,
      _, _, valid.finish shown Prod.fst,adm,?_,?_⟩
  · intro j e
    refine (height j e.1).mono ?_
    change ((s.m:ℝ) + ↑(extraFor (Module.finrank ℚ ℚ) t 1 A)) * Q.c + Q.C ≤ _
    linarith only [width]
  intro ε pos
  have margin := finite_margin Q large t 1 hA s
  rw [Nat.cast_one,one_mul] at margin
  rw [charge_comap]
  have send : Tendsto P.old G (plus Z) := P.recover.le
  have pair : Tendsto (fun u => ((P.old u).h,u)) G (trial Z ×ˢ G) :=
    ((issued Z).comp send).prodMk tendsto_id
  refine (pair.eventually (closed_rows Z c book.data valid.listed
    (DigitLabels.left (fun i a => Rat.integerIndex (w i a))
      (fun b => Rat.integerIndex (Q.rep s.N b))) (same_horizontal width_acc) (horizontal_red width_acc) price cheap margin)).mono ?_
  exact fun _ h => h.trans (le_add_of_nonneg_right pos.le)

end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
