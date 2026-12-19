module
public import RH.Coefficients.FiniteCuts.Splitting.Variables

/-! One realization for any finite prefix. To add a row, only
earlier variables can occur in the monomial to be divided. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {T : Catalogue R L X} {p m a b : ℕ} {S U : Scene T}
variable {lines : J → Line} {z : ℕ → S.Val} {n : ℕ}

structure Ready (S : Scene T) (p m : ℕ) (lines : J → Line) (z : ℕ → S.Val) (n : ℕ) : Prop where
  centered : ∀ k, center (z k)
  registered : ∀ (c : J) (i : Index L), idOf c i < n →
    Division S p m (lines c) (valAt z (basis R L i))
      (valAt z (basis R L i) - z (idOf c i)) (z (idOf c i))

theorem Ready.previous (r : Ready S p m lines z n) {k : ℕ} (h : k ≤ n) :
    Ready S p m lines z k :=
  ⟨r.centered,fun c i hi => r.registered c i (hi.trans_le h)⟩

theorem earlier (h : Refines U S) {v : U.Val} (c : J) (i : Index L) (hn : idOf c i ≤ n) :
    valAt (fun k => if k = n then v else h.lift (z k)) (basis R L i) =
    h.lift (valAt z (basis R L i)) := by
  rw [← compatible]
  apply same
  intro k hk
  simp [(lt_of_lt_of_le (bounded c i hk) hn).ne]

theorem Ready.step (r : Ready S p m lines z n) (c : J) (i : Index L) (eq : idOf c i = n)
    (h : Refines U S) {u v : U.Val}
    (e : Division U p m (lines c) (h.lift (valAt z (basis R L i))) u v) :
    Ready U p m lines (fun k => if k = n then v else h.lift (z k)) (n+1) := by
  constructor
  · intro k
    by_cases hk : k = n
    · simpa only [hk,↓reduceIte] using e.hi
    · simp only [hk,↓reduceIte]
      exact fun q => (h.env q).taps (r.centered k _)
  · intro d j hj
    have ble := Nat.le_of_lt_succ hj
    rw [earlier h d j ble]
    rcases ble.eq_or_lt with iden|lt
    · obtain ⟨rfl,rfl⟩ := id_unique (iden.trans eq.symm)
      simp only [eq,↓reduceIte]
      rw [← e.sum,add_sub_cancel_right]
      rw [e.sum]
      exact e
    · simp only [lt.ne,↓reduceIte]
      have k := h.division (r.registered d j lt)
      have sub (a b : S.Val) : h.lift (a-b) = h.lift a - h.lift b :=
        funext fun q => map_sub (Signal.rename _) _ _
      rw [sub] at k
      exact k

def lookup (J L : Type) [Encodable J] [Encodable L] (k : ℕ) : Option (J × Index L) :=
  match @Encodable.decode (J × Index L) _ (Nat.unpair (k-1)).2 with
  | none => none
  | some (c,i) => if idOf c i = k then some (c,i) else none

omit [Fintype L] in
theorem lookup_id (c : J) (i : Index L) : lookup J L (idOf c i) = some (c,i) := by
  simp [lookup,idOf]

omit [Fintype L] in
theorem id_lookup {c : J} {i : Index L} (h : lookup J L n = some (c,i)) : idOf c i = n := by
  unfold lookup at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

/-- The prefix is chosen before any margin, point, or mask slope. -/
theorem supply (T : Catalogue R L X) (p m : ℕ) (lines : J → Line) (n : ℕ) :
    ∃ (S : Scene T) (z : ℕ → S.Val), Ready S p m lines z n := by
  induction n with
  | zero => exact ⟨start T,fun _ _ => 0,fun _ _ => Taps.zero _,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨S,z,r⟩ := ih
    cases h : lookup J L n with
    | some item =>
      obtain ⟨c,i⟩ := item
      have e := id_lookup h
      obtain ⟨U,k,u,v,d⟩ := installLine p m (lines c) (centered r.centered (basis R L i))
      exact ⟨U,_,r.step c i e k d⟩
    | none =>
      refine ⟨S,z,r.centered,fun c i hh => r.registered c i ?_⟩
      have ne : idOf c i ≠ n := by
        intro eq
        rw [← eq,lookup_id] at h
        contradiction
      exact lt_of_le_of_ne (Nat.le_of_lt_succ hh) ne


end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
