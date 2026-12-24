import RH.Geometry.Reflection.Lanes.ExplicitGroupWidth
import RH.Bounds.Cold.ShareMove

/-! Keep the row order y on all of S. Only sites of I ⊆ S and Q
receive g. Hence I can compute x, but only g selects the matrix at Q. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Real LocalMirror.IceLane Twist Equiv
open Certified Certified.Watch ShareTransfer
open scoped Classical
noncomputable section
namespace BinaryExplicit.DirectList

abbrev K := ZMod 2
variable {I S : Finset Plane} {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
variable {Ω : Type*} {G : Filter Ω} (J : Ice G K) (Q : Plane)

def rows (S : Finset Plane) (X Y : Type) : View Plane (X × Y) :=
  View.copy Q Prod.fst ⊔ View.copies S Prod.snd

def entries (v : Y → X → K) (z : X × Y) : K := v z.2 z.1

lemma row_price (hs : 0 ∈ S) (v : Y → X → K) :
    ∀ᶠ a in G, J.toFamily.seen (rows Q S X Y) (entries v) a = J.score a (cv Q S v) * log 2 := by
  have : Nonempty ↥S := ⟨⟨0,hs⟩⟩
  have eq := tag_view (ctr S) (Layout.atom Q X) v
  rw [show Finset.univ.image (ctr S) = S by ext; simp [ctr]] at eq
  filter_upwards [J.score_res eq.1,J.score_res eq.2] with a h k
  rw [nats]
  exact congrArg (· * log 2) (le_antisymm k h)

def source (I S : Finset Plane) (X Y A : Type) : View Plane ((X × Y) × A) :=
  images (rows Q S X Y) (fun _ => ()) (fun _ g => g) {Q} I

def target (I S : Finset Plane) (X : Type) (shift : Y → Perm A) : View Plane ((X × A) × Y) :=
  images (rows Q I X A) Prod.snd (fun x y => shift y x) (insert Q I) S

theorem translate_res (hs : 0 ∈ S) (sub : I ⊆ S)
    (u : Y → X → K) (v : A → X → K) (shift : Y → Perm A) (M : A → X → X → K)
    (form : ∀ x y j, ∑ i, u y i * M (shift y x) i j = v x j) :
    (seen (source Q I S X Y A) (tmul (entries u) 1)).Res
      (seen (target Q I S X shift) (tmul (entries v) 1)) := by
  let U := source Q I S X Y A
  let V := target Q I S X shift
  let L := Layout.atom Q X
  let C (z : ((X × Y) × A) × X) : (⊤ : Subring K) := ⟨M z.1.2 z.1.1.1 z.2,trivial⟩
  have localC : (U.prod L.view).Has Q C := by
    intro z w h
    apply Subtype.ext
    change M z.1.2 z.1.1.1 z.2 = M w.1.2 w.1.1.1 w.2
    exact congr (congrArg₂ M (h.1.2.2.1 (Finset.mem_singleton_self _))
      (h.1.1.1 rfl)) (h.2 rfl)
  let f (z : ((X × Y) × A) × X) := ((z.2,(shift z.1.1.2).symm z.1.2),z.1.1.2)
  have loc : V.comap f ≤ U.prod L.view := by
    intro p z w h
    have y : p ∈ S → z.1.1.2 = w.1.1.2 := h.1.1.2
    refine ⟨⟨h.2,fun hp => congrArg₂ (fun t g => (shift t).symm g)
      (y (sub hp)) (h.1.2.2.2 hp)⟩,fun e => y (e ▸ hs),?_,y⟩
    intro hp
    change shift _ ((shift _).symm _) = shift _ ((shift _).symm _)
    rw [apply_symm_apply,apply_symm_apply]
    rcases Finset.mem_insert.mp hp with rfl|e
    · exact h.1.2.2.1 (Finset.mem_singleton_self _)
    exact h.1.2.2.2 e
  let F := tmul (entries u) (1 : A → K)
  have eq : View.push f (fun z => F z.1 * (C z : K)) = tmul (entries v) (1 : Y → K) := by
    funext ⟨⟨j,x⟩,y⟩
    simp [View.push_apply,Fintype.sum_prod_type,f,F,C,entries,Equiv.symm_apply_eq,
      ite_and, form]
  refine Obj.res_obj.mpr (Layout.IRes.res (R:=⊤) ?_)
  change U.IRes (⊤ : Subring K) F V (tmul (entries v) 1)
  rw [← eq]
  exact (View.ires_append F localC.pure).trans (View.ires_push _ _ _ loc)

theorem translate_price [Nonempty A] [Nonempty Y] (hi : 0 ∈ I) (sub : I ⊆ S)
    (u : Y → X → K) (v : A → X → K) (nz : ∃ i, v i ≠ 0)
    (shift : Y → Perm A) (inj : ∀ x, Function.Injective (fun y => shift y x))
    (M : A → X → X → K) (form : ∀ x y j, ∑ i, u y i * M (shift y x) i j = v x j) :
    ∀ᶠ a in G, J.score a (cv Q I v) + Flat.width (insert Q S) * bits Y ≤
      J.score a (cv Q S u) + Flat.width (insert Q I) * bits A := by
  have hs := sub hi
  have sep {D : Type} {B : Finset Plane} (h : 0 ∈ B) : (rows Q B X D).Separates :=
    fun _ _ e => Prod.ext ((e Q).1 rfl) ((e 0).2 h)
  have nv : entries v ≠ 0 := by
    obtain ⟨x,h⟩ := nz
    exact fun z => h (funext fun i => congrFun z (i,x))
  have nu : entries u ≠ 0 := by
    intro z
    apply nv
    funext ⟨j,x⟩
    let y := Classical.arbitrary Y
    have e (i) : u y i = 0 := congrFun z (i,y)
    simp [entries,← form x y j,e]
  have upper := known J (rows Q S X Y) (fun _ => ()) (fun _ (g : A) => g)
    {Q} I (sep hs) nu (fun _ => Function.injective_id) (fun _ _ => View.has_const ..)
  have lower := injection_lower J (rows Q I X A) Prod.snd (fun x y => shift y x)
    (insert Q I) S (sep hi) nv inj (fun _ _ h => h.2 hi)
  have sum : insert Q I ∪ S = insert Q S := by
    rw [Finset.insert_union,Finset.union_eq_right.mpr sub]
  filter_upwards [upper,lower,J.score_res (translate_res Q hs sub u v shift M form),
    row_price J Q hs u,row_price J Q hi v] with a h k res x y
  rw [x,Finset.singleton_union,Cell.width_hull_of_zero_mem (Finset.mem_insert_of_mem hi),
    nats] at h
  rw [y,sum,Cell.width_hull_of_zero_mem (Finset.mem_insert_of_mem hs),nats] at k
  apply le_of_mul_le_mul_right _ Ice.logTwo
  rw [add_mul,add_mul,mul_assoc,mul_assoc (Flat.width (insert Q I)),Width.nats,Width.nats]
  exact k.trans ((mul_le_mul_of_nonneg_right res Ice.logTwo.le).trans_eq h)

end BinaryExplicit.DirectList
