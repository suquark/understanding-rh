module
public import Supplement.Counting.Native
public import RH.Tensor.Comparison.Codes

@[expose] public noncomputable section
namespace TensorBlocks

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {W : Finset (X → K)} {n c e : ℕ}

private def support (K : Type) [Field K] : K →* ℤ where
  toFun x := if x = 0 then 0 else 1
  map_one' := by simp
  map_mul' x y := by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy]

lemma binary_iff : ImageAt V n L u ↔ (Raw.of L u).obj ∈ images V n := by
  constructor
  · rintro ⟨r,hr,f,hf,b,h⟩
    refine ⟨r,Raw.of L u,hr,rfl,fun p => support K (f p),hf.hom (support K),?_,?_⟩
    · intro p
      rcases b p with hp|hp <;> simp [hp,support]
    · intro y
      change u y = ∑ᶠ x, r.val x * (support K (f (x,y)) : K)
      have eq (x) : (support K (f (x,y)) : K) = f (x,y) := by
        rcases b (x,y) with hx|hx <;> simp [hx,support]
      simp only [eq,h]
  · rintro ⟨r,t,hr,ht,m⟩
    obtain ⟨f,hf,b,h⟩ := m.reindex (t:=r) rfl ht.symm
    refine ⟨r,hr,fun p => (f p:K),hf.hom (Int.castRingHom K),?_,h⟩
    intro p
    rcases b p with hp|hp <;> simp [hp]

lemma At.iff_images (he : 0 < e) : At V L u c e n ↔
    DualBound (images V n) ((c*n:ℕ):ℝ) ((n:ℝ)/e) ((Raw.of L u).obj ^ n) := by
  rw [← Raw.power_obj]
  constructor
  · rintro ⟨W,⟨hw,test⟩,hi⟩
    exact Tests.ticket (X:=Fin n → X) (L:=pl L n) (t:=tpow u n)
      ⟨W,(amount he).mp hw,fun w h => binary_iff.mp (hi w h),test⟩
  · intro h
    obtain ⟨W,b,hw,t⟩ := h (Fin n → X) (pl L n) (tpow u n) rfl
    exact ⟨W,⟨(amount he).mpr b,t⟩,fun w h => binary_iff.mpr (hw w h)⟩

def Once (V : Set (Obj K S)) (x : Obj K S) : Prop :=
  ∀ c e : ℕ, 0 < c → 0 < e → ∃ n : ℕ, 0 < n ∧
    DualBound (images V n) ((c*n:ℕ):ℝ) ((n:ℝ)/e) (x ^ n)

lemma once_iff : Once V (Raw.of L u).obj ↔ Compares V L u := by
  constructor
  · intro h c e hc he
    obtain ⟨n,hn,p⟩ := h c e hc he
    exact ⟨n,hn,(At.iff_images he).mpr p⟩
  · intro h c e hc he
    obtain ⟨n,hn,p⟩ := h c e hc he
    exact ⟨n,hn,(At.iff_images he).mp p⟩

theorem all_images [Nonempty X] (fin : V.Finite) (live : Live V)
    (h : Once V (Raw.of L u).obj) (c e : ℕ) (he : 0 < e) :
    ∃ N > 0, ∀ n ≥ N, Block V L u c e n ∧
      DualBound (images V n) ((c*n:ℕ):ℝ) ((n:ℝ)/e) ((Raw.of L u).obj ^ n) := by
  obtain ⟨N,hN,p⟩ := all_lengths fin live (once_iff.mp h) c e he
  exact ⟨N,hN,fun n hn => ⟨(p n hn).1,(At.iff_images he).mp (p n hn).2⟩⟩

end TensorBlocks
