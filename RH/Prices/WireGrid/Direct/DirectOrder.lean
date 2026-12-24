module
public import RH.Prices.WireGrid.Direct.DirectIssue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The power and the auxiliary factor belong to the definition of
a comparison. They can be fixed before selecting the finer grid.
The original grid relation already handles their joint restriction. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight

open scoped Classical Pointwise
namespace FiniteStock.Direct
open TensorHeight.Spool TensorHeight.Request
variable {K B S T : Type} [Field K]
  {s x z : Obj K S} {V : Menu K S} {U : Menu K T} {P r m : ℕ} {i : S → T}

lemma lower [Finite T] [Nonempty T]
    (hs : s ≠ 0) (hx : x ≠ 0)
    (test : Menu.R (Menu.map i (Menu.single x hx ^ P)) U)
    (rel : (s*(x^r)^m).Res z) :
    CertifiedSpan ((Obj.map i z)^P) (units i P hs (r*m) U : Set (Obj K T)) := by
  have mem : (Obj.map i x)^P ∈ (Menu.map i (Menu.single x hx ^ P) : Set (Obj K T)) := by
    rw [Menu.coe_map,Menu.coe_pow,Menu.coe_single,Set.singleton_pow]
    exact ⟨_,Set.mem_singleton _,map_pow ..⟩
  have lifted : ((Obj.map i s)^P * Obj.map id (Obj.map i x ^ P) ^ (r*m)).Res ((Obj.map i z)^P) := by
    rw [Obj.map_id,← pow_mul,show P*(r*m) = r*m*P from Nat.mul_comm ..,pow_mul,← mul_pow]
    simpa only [map_mul,map_pow,← pow_mul] using (rel.map i).pow P
  have done := test T id _ mem (r*m) _ _ lifted
  have self : (⇑(Obj.map id) : Obj K T → Obj K T) = id := funext Obj.map_id
  simpa only [self, Set.image_id, units, Menu.coe_mul, Menu.coe_single, Menu.coe_pow] using done

variable [NumberField K] [TensorHeight.Rows K] {y : Obj K B} {Y : Menu K B}

def Tests (y : Obj K B) (hy : y ≠ 0) (Y : Menu K B) (d : ℕ) :=
  ∀ (S : Type) [Fintype S] [Nonempty S] (f : B → S) (H : ℝ), 0 ≤ H →
    ∃ (T : Type) (_ : Fintype T) (i : S → T) (J : ℕ) (U : Menu K T),
      Function.Injective i ∧ 0 < J ∧ Menu.R (Menu.map (i ∘ f) (Menu.single y hy ^ J)) U ∧
      ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (χ : P → T → S) (D : Tariff K S)
        (q : ℝ) (r : ℚ) (c : ℝ),
        (∀ p, Function.LeftInverse (χ p) i) ∧ Packs D (Menu.map f Y : Set (Obj K S)) (d*q) ∧
        0 ≤ r ∧ (∀ u ∈ U, Funded D χ r u c) ∧
        c+r*(2+J*H) ≤ Fintype.card P * (J:ℝ)*q

set_option maxHeartbeats 800000 in
theorem applyOrder (hy : y ≠ 0) (hr : 0 < r) (good : Tests y hy Y r) :
    Menu.R (Menu.single y hy ^ r) Y := by
  intro S ft nt f x hx m s z rel
  let := Fintype.ofFinite S
  rw [Menu.coe_pow,Menu.coe_single,Set.singleton_pow,Set.mem_singleton_iff] at hx
  subst x
  rw [map_pow] at rel
  obtain ⟨z,rfl⟩ := z.exists_rep
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero] at rel ⊢
    exact CertifiedSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_one.mpr rfl), rel⟩
  by_cases hz : z.obj = 0
  · rw [hz]
    exact CertifiedSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  apply CertifiedSpan.of_blocks ((Live.singleton hs).mul ((Y.live.map f).pow m))
  intro c e hc he
  let H : ℝ := 2*(needed z c e:ℝ) + Reserve.cost s / total K
  have nn : 0 ≤ H := by unfold H; have := total_pos (K:=K); positivity
  obtain ⟨T,t,i,P,U,inj,pos,paid,I,_,_,χ,D,q,ρ,cost,keep,pack,hρ,choice,room⟩ := good S f H nn
  let : Nonempty T := Nonempty.map i inferInstance
  have nx : Obj.map f y ≠ 0 := by simpa using hy
  have eq : Menu.map (i ∘ f) (Menu.single y hy ^ P) =
      Menu.map i (Menu.single (Obj.map f y) nx ^ P) := by
    apply SetLike.coe_injective
    simp only [Menu.coe_map, Menu.coe_pow, Menu.coe_single, Set.singleton_pow, Set.image_singleton,
      map_pow, Obj.map_map]
  rw [eq] at paid
  let A := bank D χ ρ s (Fintype.card I * (m:ℝ) * (r*q))
  obtain ⟨g,left⟩ := inj.hasLeftInverse
  have dim := needed_dim z (c:=c) (e:=e)
  have sold := lower hs nx paid rel
  obtain ⟨W,fin,sub,τ,hit⟩ :=
    ShortFit.Direct.first_table z left pos dim sold (P:=A) (fun l hl R h hk =>
      funded_print (d:=D) (r:=ρ) keep hs pos hm hr (k:=needed z c e) (H:=H) (q:=q) le_rfl
        (fun x hx => by rw [mul_neg]; exact (choice x hx).finish hρ room) l hl R h hk)
  apply ShortFit.Direct.finish z (Menu.single s hs * (Menu.map f Y)^m) he pos fin hit
  intro j u hu _
  rw [Menu.coe_mul,Menu.coe_single,Menu.coe_pow]
  exact redeem pack keep hρ (sub j u hu)

end FiniteStock.Direct
end
