module
public import Supplement.Counting.Pass
public import RH.Tensor.Repeat.Repeat
import Mathlib.Tactic.Choose

@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K X J : Type} [Field K] [Fintype X]
  {n c e k : ℕ} {u : X → K} {W : Finset (X → K)}

def Encodes (W : Finset (X → K)) (v : X → ℤ) :=
  ∃ w ∈ W, ∃ d : K, d ≠ 0 ∧ ∀ i, (v i:K) = d * w i

omit [Fintype X] in
private lemma lift_allowed [DecidableEq X] {q : ℕ} {Y : J → X → ℤ}
    (cols : ∀ j, Encodes W (Y j)) (basis : ∀ i : X, Encodes W (Pi.single i 1))
    {z : (Fin k → X) → ℤ} (ok : allowed Y q z) :
    ∃ w : Fin k → X → K, (∀ i, w i ∈ W) ∧
      ∃ d : K, d ≠ 0 ∧ ∀ i, (z i:K) = d * tpi w i := by
  obtain ⟨s,_,b,y,rfl⟩ := ok
  let v := mix s (fun i => Pi.single (b i) 1) (Y ∘ y)
  have enc (i : Fin k) : Encodes W (v i) := by
    by_cases hi : i ∈ s
    · simpa [v,mix,hi] using basis (b i)
    · simpa [v,mix,hi] using cols (y i)
  choose w hw d hd hv using enc
  refine ⟨w,hw,∏ i, d i,prod_ne_zero_iff.mpr fun i _ => hd i,?_⟩
  intro t
  change (↑(∏ i, v i (t i)) : K) = _
  simp only [Int.cast_prod,hv,prod_mul_distrib,tpi_apply]

private lemma lift_list [DecidableEq X] (E : ℚ ≃+* K) {q h : ℕ} {Y : J → X → ℤ}
    (cols : ∀ j, Encodes W (Y j)) (basis : ∀ i : X, Encodes W (Pi.single i 1))
    {x : X → ℤ} {d : K} (hd : d ≠ 0) (hx : ∀ i, (x i:K) = d * u i)
    (Z : Finset ((Fin k → X) → ℤ)) (sz : Z.card^e ≤ 2^h)
    (ok : ∀ z ∈ Z, allowed Y q z)
    (test : ∀ f : (Fin k → X) → ℤ, (∀ i, |f i| ≤ 2^(c*h)) →
      (∀ z ∈ Z, f ⬝ᵥ z = 0) → f ⬝ᵥ word (fun _ => x) = 0) :
    ∃ T : Finset ((Fin k → X) → K), Pass h c e (tpow u k) T ∧
      ∀ z ∈ T, ∃ w : Fin k → X → K, (∀ i, w i ∈ W) ∧ z = tpi w := by
  choose w hw a ha hw' using fun z : ↥Z => lift_allowed cols basis (ok z z.property)
  let T := univ.image fun z : ↥Z => tpi (w z)
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · have hc : T.card ≤ Z.card := card_image_le.trans (by simp)
    exact (Nat.pow_le_pow_left hc e).trans sz
  · intro g hg hgt
    choose f hf b using fun i => (short_iff E _ _).mp (hg i)
    have hvan (z : ↥Z) : f ⬝ᵥ z.val = 0 := by
      apply (dot_cast E (ha z) (hw' z) f).mpr
      simp only [hf]
      exact hgt _ (mem_image_of_mem _ (mem_univ z))
    have hy := test f b (fun z hz => hvan ⟨z,hz⟩)
    have hu (t : Fin k → X) : (word (fun _ => x) t:K) = (d^k) * tpow u k t := by
      simp only [word,Int.cast_prod,hx,prod_mul_distrib,prod_const,card_univ,
        Fintype.card_fin,tpow_apply]
    simpa only [hf] using (dot_cast E (pow_ne_zero k hd) hu f).mp hy
  · intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    exact ⟨w z,hw z,rfl⟩

variable {S : Type} [Nonempty X] {L : Layout S X} {V : Set (Obj K S)}

theorem repeat_rat (E : ℚ ≃+* K) (live : Live V) {A : ℕ}
    (hA : 0 < A) (he : 0 < e) (hn : 0 < n) (hd : Fintype.card X ≤ 2^(A*n))
    (cap : ∀ o ∈ V^n, o.Light ((A*n:ℕ):ℝ))
    (pass : Pass n (large A c e) (4*e) u W) (imgs : ∀ w ∈ W, ImageAt V n L w) :
    ∃ T : Finset (X → K), Repeatable n c e u T ∧ ∀ t ∈ T, ImageAt V n L t := by
  obtain ⟨d,nz,hx⟩ : ∃ d : K, d ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z:K) = d * u i := by
    obtain ⟨nz,h⟩ := FiniteHeight.clears E (univ.image u)
    exact ⟨_,nz,fun i => ⟨_,h _ (mem_image_of_mem u (mem_univ i))⟩⟩
  choose x hx using hx
  choose a na hb using fun w : ↥W => (imgs w w.property).paid cap
  choose Y hy by' using fun (w : ↥W) i => (short_iff E _ _).mp (hb w i)
  choose b nb bs using ImageAt.select live n L
  let T := W ∪ univ.image (fun i : X => Pi.single i (b i))
  have cols (j : ↥W) : Encodes T (Y j) :=
    ⟨j,mem_union_left _ j.property,_,na j,hy j⟩
  have basis (i : X) : Encodes T (Pi.single i 1) := by
    refine ⟨_,mem_union_right W (mem_image_of_mem _ (mem_univ i)),_,inv_ne_zero (nb i),?_⟩
    intro z
    by_cases h : z = i <;> simp [h,nb]
  have htest (f : X → ℤ) (bnd : ∀ i, |f i| ≤ 2^(large A c e * n))
      (hvan : ∀ j, f ⬝ᵥ Y j = 0) : f ⬝ᵥ x = 0 := by
    apply (dot_cast E nz hx f).mpr
    apply pass.2 _ fun i => (short_iff E _ _).mpr ⟨_,rfl,bnd i⟩
    exact fun w hw => (dot_cast E (na ⟨w,hw⟩) (hy ⟨w,hw⟩) f).mp (hvan _)
  refine ⟨T,?_,?_⟩
  · intro k hk
    let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    have hm : Fintype.card ↥W ^ (4*e) ≤ 2^n := by simpa using pass.1
    obtain ⟨Z,sz,allow,test⟩ :=
      repeat_products A c e n hA he hn x Y hd by' hm htest (Fin k)
    rw [Fintype.card_fin] at sz
    simp only [Fintype.card_fin,mul_assoc] at test
    exact lift_list E cols basis nz hx Z sz allow test
  · intro t ht
    rcases mem_union.mp ht with h|h
    · exact imgs t h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact bs i

end TensorBlocks
