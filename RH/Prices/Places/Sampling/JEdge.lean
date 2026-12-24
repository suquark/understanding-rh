-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.JGround
public import RH.Tensor.Cost.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {B S X Y : Type} [Field B] {w : AbsoluteValue B ℝ}
    {Ω : Type*} {G : Filter Ω}
    {A : Ω → Live B S → ℝ} (h : ProductKernel G w A)
  {J : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
  (a b : S)

def link (B : Type) [Field B] (a b : S) (J : Type) [Finite J] [Nonempty J] : Live B S :=
  ⟨(Raw.edge B a b J).obj,mem_nonZeroDivisors_iff_ne_zero.mpr (Raw.edge_ne B a b J)⟩

lemma wires_ne (B : Type) [Field B] (J : Type) [Nonempty J] : wire J B ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty J›
  exact Function.ne_iff.mpr ⟨(i,i),by simp [wire]⟩

lemma link_pow (B : Type) [Field B] (a b : S) (J : Type) [Finite J] [Nonempty J] (n : ℕ) :
    link B a b J ^ n = link B a b (Fin n → J) := by
  apply Subtype.ext
  change (Raw.edge B a b J).obj ^ n = (Raw.edge B a b (Fin n → J)).obj
  rw [Raw.edge_label,Raw.edge_label,Raw.label_pow]

include h
lemma small_link (le : Nat.card X ≤ Nat.card Y) :
    ∀ᶠ u in G, A u (link B a b X) ≤ A u (link B a b Y) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  have f : (Layout.wire a b X).Local (Layout.wire a b Y) (Prod.map e e) :=
    fun _ _ _ z => ⟨fun r => congrArg e (z.1 r),fun r => congrArg e (z.2 r)⟩
  have eq : wire Y B ∘ Prod.map e e = wire X B := by ext; simp [wire]
  filter_upwards [h.pull (wire Y B) f] with u g
  rw [eq,read_of _ (wires_ne B X),read_of _ (wires_ne B Y),WithBot.coe_le_coe] at g
  exact g

lemma small_word (n m : ℕ) (le : n*log (Nat.card X) ≤ m*log (Nat.card Y)) :
    ∀ᶠ u in G, n*A u (link B a b X) ≤ m*A u (link B a b Y) := by
  have e : Nat.card (Fin n → X) ≤ Nat.card (Fin m → Y) := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
    have xp : 0 < Nat.card X := Nat.card_pos
    have yp : 0 < Nat.card Y := Nat.card_pos
    have p : 0 < (Nat.card X : ℝ) := by exact_mod_cast xp
    have q : 0 < (Nat.card Y : ℝ) := by exact_mod_cast yp
    have r := (log_le_log_iff (pow_pos p n) (pow_pos q m)).mp (by rw [log_pow,log_pow]; exact le)
    exact_mod_cast r
  filter_upwards [small_link h a b e,h.times (link B a b X) n,h.times (link B a b Y) m]
    with u g l r
  rwa [← l,← r,link_pow,link_pow]

lemma near_link {d : ℝ} (hd : 0 ≤ d)
    (e : ∀ η : ℝ, 0 < η → ∀ᶠ u in G, |A u (link B a b (Fin 2)) - d * log 2| ≤ η) (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ u in G, |A u (link B a b X) - d * log (Nat.card X)| ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d*log 2/(δ/2))
  have l : 0 < log 2 := log_pos (by norm_num)
  have x : 0 ≤ log (Nat.card X) := log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card X from Nat.card_pos))
  let m := ⌊(n:ℝ) * log (Nat.card X) / log 2⌋₊
  have lo : m * log 2 ≤ n*log (Nat.card X) :=
    (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) x) l.le))
  have hi : n*log (Nat.card X) ≤ (↑(m+1:ℕ):ℝ)*log 2 := by
    rw [Nat.cast_succ]
    exact ((div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)).le
  have high := small_word h a b (X:=X) (Y:=Fin 2) n (m+1) (by simpa using hi)
  have low := small_word h a b (X:=Fin 2) (Y:=X) m n (by simpa using lo)
  have np : (0:ℝ) < n := (div_nonneg (mul_nonneg hd l.le) (half_pos pos).le).trans_lt hn
  let η := n * (δ/2) / (m+1:ℝ)
  have hp : 0 < η := by unfold η; positivity
  have mult : (m+1:ℝ)*η = n * (δ/2) := mul_div_cancel₀ _ (by positivity)
  filter_upwards [low,high,e η hp] with u r s eq
  rw [Nat.cast_succ] at s hi
  rw [div_lt_iff₀ (half_pos pos)] at hn
  have up := mul_le_mul_of_nonneg_left (abs_le.mp eq).2 (by positivity : 0 ≤ (m+1:ℝ))
  have down := mul_le_mul_of_nonneg_left (abs_le.mp eq).1 (Nat.cast_nonneg (α:=ℝ) m)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ np <;>
    linarith only [r,s,hn,mult,up,down,hp,
      mul_le_mul_of_nonneg_left lo hd,mul_le_mul_of_nonneg_left hi hd]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
