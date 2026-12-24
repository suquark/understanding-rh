import Supplement.Copy.Separation

/-! One small family can reproduce all joint counts for an ordered list of r words tested with the same key, even if the next query is chosen from earlier answers. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open Finset Filter Real Flat.Cap PlanarPrice Certified.Watch
open UniformDigits BinaryInitial
open scoped Classical RealInnerProductSpace
namespace Permuted

variable {n r : ℕ} {Ω : Type*} {G : Filter Ω}

abbrev Words (n r : ℕ) := Fin r → Word n

def together (r : ℕ) (σ : Sorting n) : Equiv.Perm (Words n r) where
  toFun Y i := act σ (Y i)
  invFun Z i := (act σ).symm (Z i)
  left_inv Y := by ext i j; simp
  right_inv Z := by ext i j; simp

def Agrees (r : ℕ) (σ : Sorting n → Sorting n) :=
  ∀ y z : Words n r,
    Fintype.card {u : Sorting n // together r u y = z} =
    Fintype.card {u : Sorting n // together r (σ u) y = z}

/-- Repetition of a word in a test is allowed. -/
theorem compress_many (n r : ℕ) (hr : 0 < r) :
    ∃ σ : Sorting n → Sorting n, (univ.image σ).card ≤ 8^(n*r) ∧ Agrees r σ := by
  have nr : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  by_cases big : 4 ≤ n*r
  · have size : Fintype.card (Words n r × Words n r) =
        Fintype.card (Word (n*r) × Word (n*r)) := by
      simp [Word,Words,←pow_mul]
    have enough := binary_limit big
    rw [← size] at enough
    obtain ⟨σ,small,h⟩ := dictionary (@together n r) enough
    exact ⟨σ,small.le,h⟩
  refine ⟨id,?_,fun _ _ => rfl⟩
  apply (card_le_univ _).trans
  rw [Fintype.card_perm,Fintype.card_fin]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 8) nr)
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- A test is fed earlier outputs. For a *specified* transcript this gives a
fixed input list, even when the strategy itself is adaptive. -/
def Response (ask : (i : Fin r) → (Fin i.val → Word n) → Word n)
    (p : Sorting n) (transcript : Words n r) : Prop :=
  ∀ i, act p (ask i (fun j => transcript ⟨j.val,j.isLt.trans i.isLt⟩)) = transcript i

theorem transcript_counts {σ : Sorting n → Sorting n} (h : Agrees r σ)
    (ask : (i : Fin r) → (Fin i.val → Word n) → Word n) (z : Words n r) :
    Nat.card {p : Sorting n // Response ask p z} =
    Nat.card {p : Sorting n // Response ask (σ p) z} := by
  let y := fun i : Fin r => ask i (fun j => z ⟨j.val,j.isLt.trans i.isLt⟩)
  have eq (p : Sorting n) : Response ask p z = (together r p y = z) :=
    propext (Iff.intro (fun e => funext e) fun e i => congrFun e i)
  simp_rw [eq]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact h y z

def SameTranscripts (r : ℕ) (σ : Sorting n → Sorting n) :=
  ∀ (ask : (i : Fin r) → (Fin i.val → Word n) → Word n) (z : Words n r),
    Nat.card {p : Sorting n // Response ask p z} =
      Nat.card {p : Sorting n // Response ask (σ p) z}

/-- A fixed list is an adaptive strategy which ignores its answers. -/
theorem counts_of_transcripts {σ : Sorting n → Sorting n} (h : SameTranscripts r σ) :
    Agrees r σ := by
  intro y z
  have m := h (fun i _ => y i) z
  have eq (p : Sorting n) : Response (fun i _ => y i) p z = (together r p y = z) :=
    propext (Iff.intro (fun e => funext e) fun e i => congrFun e i)
  simp_rw [eq, Nat.card_eq_fintype_card] at m
  exact m

theorem single_of_agrees {σ : Sorting n → Sorting n} (hr : 0 < r)
    (h : Agrees r σ) : Single σ := by
  intro y z
  have eq (p : Sorting n) : (together r p (fun _ => y) = fun _ => z) = (act p y = z) := by
    apply propext
    exact ⟨fun e => congrFun e ⟨0,hr⟩, fun e => funext (fun _ => e)⟩
  have m := h (fun _ => y) (fun _ => z)
  simp_rw [eq] at m
  exact m

/-- The same map works for every cut and every strategy. Only one word
is actually written at the destination in each of the two prices. -/
theorem many_words {T : ℝ} (ht : 3 ≤ T) {k : ℕ} (hk : (2*T)^6 ≤ (k:ℝ)) (hr : 0 < r) :
    let n := OnePeriod.count k
    ∃ σ : Sorting n → Sorting n, (univ.image σ).card ≤ 8^(n*r) ∧
      Agrees r σ ∧ Matched σ ∧ SameTranscripts r σ ∧
      ∀ J : Ice G (ZMod 2), ∀ᶠ u in G,
        n * (log 2 - 4*log 2/(3*T)) ≤ increase J (T^2) (word n) u ∧
        increase J (T^2) (target σ) u ≤ (n:ℝ)*r*log 2/(2*T^2) := by
  intro n
  obtain ⟨σ,small,matchAll⟩ := compress_many n r hr
  refine ⟨σ,small,matchAll,matching_of_counts (single_of_agrees hr matchAll),
    transcript_counts matchAll,fun J => (OnePeriod.gain J ht hk).and ?_⟩
  have cheap := alternative J (one_le_pow₀ (n:=2) (by linarith : 1 ≤ T)) σ small
  rw [Nat.cast_mul] at cheap
  exact cheap


/-- A sequence of r test words can name every position if 2^r ≥ n.
The resulting r output words then specify the permutation. -/
theorem identifies (h : n ≤ 2^r) :
    ∃ Y : Words n r, Function.Injective (fun p : Sorting n => together r p Y) := by
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Word r) by simpa [Word,ZMod.card] using h)
  refine ⟨fun i j => tag j i,?_⟩
  intro p q e
  have eq : p.symm = q.symm := by
    refine Equiv.ext fun j => tag.injective ?_
    funext i
    exact congrFun (congrFun e i) j
  exact congrArg Equiv.symm eq

theorem large_batch {σ : Sorting n → Sorting n} (h : Agrees r σ) (enough : n ≤ 2^r) :
    Function.Bijective σ := by
  obtain ⟨Y,detect⟩ := identifies enough
  refine (Fintype.bijective_iff_surjective_and_card σ).2 ⟨?_,rfl⟩
  intro p
  let w := Fintype.equivOfCardEq (h Y (together r p Y))
  obtain ⟨q,e⟩ := w ⟨p,rfl⟩
  exact ⟨q,detect e⟩

theorem forced_bijection {σ : Sorting n → Sorting n} (h : SameTranscripts r σ)
    (enough : n ≤ 2^r) : Function.Bijective σ :=
  large_batch (counts_of_transcripts h) enough

end Permuted
end
