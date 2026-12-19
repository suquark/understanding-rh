module
public import RH.Prices.Interpolate.Alignment
public import RH.Prices.Market.RowSelect
public import RH.Prices.Transit.PayRows
public import RH.Prices.Market.Narrow

@[expose] public section
/-! No choice of a global price is needed. A positive deficit for every
alternative persists through a change of units and any extension of sites.
One successful finite selection of prices on the larger set rules it out. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S T I : Type} [Field K] {A : Rows K S} {B : Rows K T} {C : Rows K I}

def viewed (A : Rows K S) (f : T → S) : Rows K T :=
  ⟨A.rows.map (fun p => p ∘ Obj.map f),inferInstance,pull_rows A.laws f,pull_cap A.cap f⟩

lemma viewed_settled (cl : Settled A.rows id) (f : T → S) :
    Settled (viewed A f).rows id := by
  intro r ok
  apply eventually_map.mpr
  exact cl.linear (fun y => .var (Obj.map f y)) r (fun _ h => eventually_map.mp (ok _ h))

variable [Fintype S] [Nonempty S] {x : Obj K S} {m : ℕ}

theorem buy (V : Menu K S) (i : S → T)
    (fee : ∀ A : Rows K S, ∃ B : Rows K T, Leads A i B ∧
      ∀ᶠ p in B.rows, p (Obj.map i x) ≤ (m:ℝ)*pay (p ∘ Obj.map i) V) :
    CertifiedSpan x ((V : Set (Obj K S))^m) := by
  by_cases hx : x = 0
  · rw [hx]
    exact CertifiedSpan.zero _
  intro c q hc hq
  let W := TensorHeight.repeatRows V m
  have sold : Bought W q (x^q) := by
    by_contra bad
    obtain ⟨G,live,law,h⟩ := normalized (pow_ne_zero q hx) W q bad
    have cap : Bounded G := fun y => ⟨(coinBits y:ℝ)*1,
      (law.covers (h.mono fun _ r => r.1.le) y).mono fun _ t => t.2⟩
    let A : Rows K S := ⟨G,live,law,cap⟩
    obtain ⟨B,shift,upper⟩ := fee A
    have step (y) (hy : y ∈ V) : ∀ᶠ p in B.rows,
        y ≠ 0 → (m:ℝ)*p (Obj.map i y) < p (Obj.map i x) := by
      by_cases ny : y = 0
      · exact Eventually.of_forall fun _ e => (e ny).elim
      have gap : Margin A (y^m) (x^q) q :=
        ⟨1,zero_lt_one,h.mono fun _ j => j.2 _ ⟨y,hy,rfl⟩ (pow_ne_zero m ny)⟩
      obtain ⟨e,he,k⟩ := shift _ _ _ gap
      filter_upwards [k,B.laws.pow (Obj.map i y) m,B.laws.pow (Obj.map i x) q] with p j ey ex
      simp only [id_eq] at ey ex
      rw [map_pow,map_pow,ey,ex] at j
      exact fun _ => (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hq : (0:ℝ)<q)).mp
        ((lt_add_of_pos_right _ he).trans_le j)
    have take : ∀ᶠ p in B.rows, ∃ y ∈ V, y ≠ 0 ∧ pay (p ∘ Obj.map i) V = p (Obj.map i y) :=
      eventually_map.mp (pay_ne_max (viewed B i) V)
    obtain ⟨p,le,⟨y,hy,ny,e⟩,all⟩ :=
      (upper.and (take.and ((eventually_all_finite V.finite).mpr step))).exists
    rw [e] at le
    exact (all _ hy ny).not_ge le
  obtain ⟨Z,sub,J,hJ,τ,r⟩ := sold.block hq hc
  have s : (W : Set (Obj K S)) ⊆ (V : Set (Obj K S))^m := by
    rintro _ ⟨y,hy,rfl⟩
    exact Set.pow_mem_pow hy
  refine ⟨Z,sub.trans (Packets.mono s),q*J,Nat.mul_pos hq hJ,τ,?_⟩
  rw [one_mul,pow_mul x]
  exact r

end FiniteStock
