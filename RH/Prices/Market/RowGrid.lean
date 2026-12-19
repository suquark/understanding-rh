module
public import RH.Prices.Market.RowStage

@[expose] public section
/-! Each grid is used once, with no auxiliary multiple of its length.
A menu product gives its exact price on a common finite set of tests. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K]

open ShortFit.Batch (block)
variable {i : S → T} {s x z : Obj K S} {m J k : ℕ} {D C Y : Menu K S} {g : Obj K T}

def Lower (i : S → T) (J : ℕ) (D C : Menu K S) (g : Obj K T) : Prop :=
  ∀ A : InsertRows.Rows K T, ∃ Q : InsertRows.Rows K T, Leads A id Q ∧
    ∀ᶠ p in Q.rows, J*(pay (p ∘ Obj.map i) D - pay (p ∘ Obj.map i) C) ≤ p g

def bundle (i : S → T) (hs : s ≠ 0) (m J : ℕ) (C : Menu K S) (hg : g ≠ 0) :=
  repeatRows (Menu.map i (block hs m C)) J * Menu.single (g^m) (pow_ne_zero _ hg)

lemma fee_block (A : InsertRows.Rows K T) (i : S → T) (hs : s ≠ 0) (m : ℕ) (C : Menu K S) :
    ∀ᶠ p in A.rows, pay (p ∘ Obj.map i) (block hs m C) =
      p (Obj.map i s) + m*pay (p ∘ Obj.map i) C := by
  suffices k : ∀ᶠ p in (viewed A i).rows, pay p (block hs m C) = p s + m*pay p C from
    eventually_map.mp k
  filter_upwards [pay_mul (viewed A i) (Menu.single s hs) (repeatRows C m),
    pay_reps (viewed A i) C m] with p v u
  rw [block,v,u,pay_single]

lemma lower_bundle [Finite T] [Nonempty T] (hs : s ≠ 0) (hg : g ≠ 0)
    (hJ : 0 < J) (hx : x ∈ D) (rel : (s*x^m).Res z) (low : Lower i J D C g) :
    CertifiedSpan ((Obj.map i z)^J) (bundle i hs m J C hg : Set (Obj K T)) := by
  let := Fintype.ofFinite T
  by_cases hz : z = 0
  · subst z
    rw [map_zero,zero_pow hJ.ne']
    exact CertifiedSpan.zero _
  have nz := right_ne_zero_of_mul (rel.ne hz)
  rw [← pow_one (bundle i hs m J C hg : Set (Obj K T))]
  refine buy _ id ?_
  intro A
  obtain ⟨Q,ext,h⟩ := low A
  refine ⟨Q,ext,?_⟩
  let R := Menu.map i (block hs m C)
  let U := Menu.single (g^m) (pow_ne_zero _ hg)
  let read := Q.laws.pull i
  have cost : ∀ᶠ p in Q.rows, pay p (bundle i hs m J C hg) =
      J*(p (Obj.map i s) + m*pay (p ∘ Obj.map i) C) + m*p g := by
    filter_upwards [pay_mul Q (repeatRows R J) U,pay_reps Q R J,
      fee_block Q i hs m C,Q.laws.pow g m] with p u v w e
    simp only [id_eq] at e
    change pay p (repeatRows R J * U) = _
    rw [u,v,show pay p U = _ from pay_single p (pow_ne_zero m hg),e]
    unfold R
    rw [pay_map,w]
  filter_upwards [h,cost,read.res rel,read.mul hs nz,read.pow x m,
    Q.laws.pow (Obj.map i z) J] with p hi cost res mul pow e
  have bound := res.trans (mul.trans_le (add_le_add le_rfl
    (pow.trans_le (mul_le_mul_of_nonneg_left (le_pay (p ∘ Obj.map i) hx) (Nat.cast_nonneg m)))))
  simp only [id_eq,Obj.map_id,Function.comp_def] at e bound hi cost ⊢
  rw [Nat.cast_one,one_mul,e,cost]
  linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg J)]

variable [NumberField K] [TensorHeight.Rows K] {a : ℝ} {c e : ℕ}

def Upper (i : S → T) (J : ℕ) (C Y : Menu K S) {g : Obj K T}
    {a : ℝ} (r : Program g a) : Prop :=
  ∀ A : InsertRows.Rows K S, ∃ (Q : InsertRows.Rows K T) (σ : ℝ), 0 ≤ σ ∧ Leads A i Q ∧
    Bill r Q σ (fun p => J*(pay (p ∘ Obj.map i) Y - pay (p ∘ Obj.map i) C))

lemma packet (hs : s ≠ 0) (hg : g ≠ 0) (hm : 0 < m) (hJ : 0 < J)
    (r : Program g (J*a))
    (room : ∀ c ∈ C, 2*(k:ℝ) + (Reserve.cost s / total K + (m:ℝ)*(Reserve.cost c / total K))
      + m*a ≤ 0)
    (x : bundle i hs m J C hg) :
    ∃ R : Program x.val ((J:ℝ)*(-2*(k:ℝ))),
      ∀ (q : InsertRows.Rows K T) (σ : ℝ),
        Bill r q σ (fun p => J*(pay (p ∘ Obj.map i) Y - pay (p ∘ Obj.map i) C)) →
        Bill R q σ (fun p => (J:ℝ) * pay (p ∘ Obj.map i) (block hs m Y)) := by
  obtain ⟨z,hz⟩ := x
  obtain ⟨u,hu,w,hw,rfl⟩ := hz
  obtain ⟨v,hv,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := hv
  obtain ⟨b,hb,e,he,rfl⟩ := hv
  obtain ⟨c,hc,rfl⟩ := he
  dsimp only
  rw [show b = s from hb,show w = g^m from hw]
  obtain ⟨u,hu⟩ := reserve i s
  obtain ⟨v,hv⟩ := reserve i c
  have enough : (J:ℝ) * ((Reserve.cost s:ℝ) / total K + m * (Reserve.cost c / total K)) +
      (m:ℝ) * (J*a) ≤ (J:ℝ) * (-2*(k:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left (room c hc) (Nat.cast_nonneg J)]
  rw [map_mul,map_pow]
  refine ⟨(((u.mul (v.pow hm)).pow hJ).mul (r.pow hm)).mono enough,?_⟩
  intro q σ h
  have a := hu q σ (fun p => p (Obj.map i s)) (Eventually.of_forall fun _ => le_rfl)
  have d := hv q σ (fun p => p (Obj.map i c)) (Eventually.of_forall fun _ => le_rfl)
  refine (((a.join (d.copies hm)).copies hJ).join (h.copies hm)).raise enough ?_
  filter_upwards [fee_block q i hs m Y] with p val
  rw [val]
  have pos := Nat.cast_nonneg (α:=ℝ) J
  have cost : p (Obj.map i c) ≤ pay (p ∘ Obj.map i) C := le_pay (p ∘ Obj.map i) hc
  linarith only [mul_le_mul_of_nonneg_left cost (mul_nonneg (Nat.cast_nonneg m) pos)]

lemma upper_bundle (hs : s ≠ 0) (hg : g ≠ 0) (hm : 0 < m) (hJ : 0 < J)
    (r : Program g (J*a))
    (room : ∀ c ∈ C, 2*(k:ℝ) + (Reserve.cost s / total K + (m:ℝ)*(Reserve.cost c / total K))
      + m*a ≤ 0)
    (high : Upper i J C Y r) :
    ∃ F : Programs (bundle i hs m J C hg) ((J:ℝ)*(-2*(k:ℝ))),
      Paid F J i (block hs m Y) := by
  choose R fees using packet (i:=i) (Y:=Y) hs hg hm hJ r room
  refine ⟨R,fun A => ?_⟩
  obtain ⟨q,σ,pos,ext,hi⟩ := high A
  exact ⟨q,σ,pos,ext,fun x => fees x q σ hi⟩

theorem of_grid [Finite S] [Nonempty S] [Finite T]
    (D C Y : Menu K S) (x : Obj K S) (hx : x ∈ D)
    (targetRow : Raw K S) (rel : (s*x^m).Res targetRow.obj)
    (hc : 0 < c) (he : 0 < e) (hm : 0 < m) (hs : s ≠ 0)
    (hi : Function.Injective i) (hJ : 0 < J) (hg : g ≠ 0)
    (r : Program g (J*a)) (high : Upper i J C Y r) (low : Lower i J D C g)
    (enough : 2*(needed targetRow c e:ℝ) +
      (Reserve.cost s / total K + m*(Reserve.cap C / total K)) + m*a ≤ 0) :
    AtPrecision ({s} * (Y : Set (Obj K S))^m) 1 targetRow.obj c e := by
  suffices AtPrecision (block hs m Y) 1 targetRow.obj c e by
    obtain ⟨A,sub,proof⟩ := this
    refine ⟨A,sub.trans (Packets.mono ?_),proof⟩
    rintro _ ⟨s',hs',_,⟨y,hy,rfl⟩,rfl⟩
    exact Set.mul_mem_mul hs' (Set.pow_mem_pow hy)
  let k := needed targetRow c e
  let : Nonempty T := Nonempty.map i inferInstance
  have room (y) (hy : y ∈ C) :
      2*(k:ℝ) + (Reserve.cost s / total K + (m:ℝ)*(Reserve.cost y / total K)) + m*a ≤ 0 := by
    have pos := total_pos (K:=K)
    refine le_trans ?_ enough
    gcongr
    exact Finset.le_sup (f:=fun x : ↥C => Reserve.cost x.val) (Finset.mem_univ ⟨y,hy⟩)
  obtain ⟨F,paid⟩ := upper_bundle hs hg hm hJ r room high
  exact of_stage targetRow _ hc he hJ hi F paid
    (lower_bundle hs hg hJ hx rel low)



end FiniteStock
