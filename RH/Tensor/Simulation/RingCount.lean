module
public import RH.Tensor.Simulation.RingVerify
public import RH.Tensor.Simulation.HostSimulate

/-! All nonzero terms have the prescribed form. The bijection uses the
actual n-bit cable assignment, including every unused bit. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost

variable {s : Scale}

abbrev Local (s : Scale) := Host.Star s × (Dir → Host.Star s)

def atSite (z : Host.States s) (v : Site s) : Local s :=
  (Host.star z v.1, fun d => Host.star z (near s v d).1)

def wire (z : Host.States s) : Wiring s := ⟨fun v => pack (atSite z v), by
  intro v d j
  change pair (Host.star z v.1) (Host.star z (near s v d).1) j =
    pair (Host.star z (near s v d).1) (Host.star z (near s (near s v d) (rev d)).1) j.rev
  rw [near_rev]
  exact pair_rev ..⟩

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  have he : Host.star z p = Host.star z' p := by
    apply (starCodec s).inj
    funext k
    have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) (p,first s)) 0) (index k)
    simp only [wire, pack, atSite, pair_index] at h
    exact h
  exact congrFun he none

theorem atSite_checks (x : s.Input) (i : s.Pin) (z : Host.States s) (v : Site s) :
    Checks (header x i v, atSite z v) := by
  constructor
  · by_cases he : v.2 = first s
    · exact .inl he
    · have hz : v.2.val ≠ 0 := fun hn => he (Fin.ext hn)
      right
      change Host.star z (pred s v).1 = Host.star z v.1
      simp only [pred, hz, ite_false]
  · intro j hj
    change v.2 = j at hj
    subst j
    rfl

theorem reverse_read (c : Wiring s) (u : Site s → Local s)
    (he : ∀ v, pack (u v) = c.val v) (v : Site s) (d : Dir) :
    (u v).2 d = (u (near s v d)).1 := by
  apply (starCodec s).inj
  funext k
  have h := c.property v d (index k).rev
  rw [Fin.rev_rev, ← he, ← he, pack, pack, pair_rev_index, pair_index] at h
  exact h

theorem unique_wire (x : s.Input) (i : s.Pin) (c : Wiring s)
    (u : Site s → Local s) (he : ∀ v, pack (u v) = c.val v)
    (hc : ∀ v, Checks (header x i v, u v)) : c ∈ Set.range wire := by
  have r := reverse_read c u he
  have keep : ∀ v, (u v).1 = (u (v.1,first s)).1 := by
    apply same_address (fun v => (u v).1)
    intro v hv
    exact (r v 0).symm.trans ((hc v).1.resolve_left hv)
  let z : Host.States s := fun p => (u (p,first s)).1 none
  have whole (v) : Host.star z v.1 = (u v).1 := by
    funext d
    cases d with
    | none => exact congrFun (keep v).symm none
    | some j =>
      let w : Site s := (v.1,j)
      have h : (u w).1 (some j) = (u w).2 2 none := (hc w).2 j rfl
      rw [r w 2, keep (near s w 2), keep w] at h
      rw [keep v]
      exact h.symm
  refine ⟨z, Subtype.ext (funext fun v => ?_)⟩
  change pack (atSite z v) = _
  rw [← he]
  exact congrArg pack (Prod.ext (whole v) (funext fun d => (whole _).trans (r v d).symm))

def unitWire (s : Scale) : Wiring s := ⟨fun _ => blank s, fun _ _ _ => blank_rev ..⟩

theorem verifier_unit (x : s.Input) (i : Fin (s.D+1)) :
    (verifier s).pinCounts x (i,true) = if i.val = 0 then 1 else 0 := by
  classical
  rw [Table.pinCounts, finsum_eq_single _ (unitWire s)]
  · by_cases hi : i = 0
    · subst i; simp [verifier, table, unitWire]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [verifier, table, unitWire, hi, hn, s.L_pos.ne']
  · intro w hw
    obtain ⟨v,hv⟩ := not_forall.mp (mt (fun h => Subtype.ext (funext h))
      (show w ≠ unitWire s from hw))
    have hne : w.val v ≠ blank s := hv
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [verifier, table, hne])

theorem site_value (x : s.Input) (i : Fin (s.D+1)) (z : Host.States s) (v : Site s) :
    verifier s v (input x v) (i,false) ((wire z).val v) =
    if v.2 = first s then Host.sign (Host.header x (i,false) v.1, Host.star z v.1) else 1 := by
  change Function.extend encode sign (fun _ => 0) (encode (header x (i,false) v,atSite z v)) = _
  rw [(easy_decode s 0).injective.extend_apply, sign, ite_eq_left (atSite_checks ..)]
  by_cases hj : v.2 = first s <;>
    simp [header, read, Host.header, atSite, input, hj]

theorem site_product (x : s.Input) (i : Fin (s.D+1)) (z : Host.States s) :
    (∏ v, verifier s v (input x v) (i,false) ((wire z).val v)) = Host.stateTerm x (i,false) z := by
  rw [Fintype.prod_prod_type]
  simp only [site_value, Host.stateTerm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

local instance stateFinite : Finite (Host.State s) := (Host.stateCodec s).finite_dom

theorem verifier_count (x : s.Input) (i : Fin (s.D+1)) :
    (verifier s).pinCounts x (i,false) = Host.score x (i,false) := by
  rw [Table.pinCounts, ← Host.state_count]
  refine Host.transport wire wire_injective (site_product x i) ?_
  intro c hc
  have loc (v) := witness (header x (i,false) v) (c.val v) rfl
    (Finset.prod_ne_zero_iff.mp hc v (Finset.mem_univ _))
  choose u he hv using loc
  exact unique_wire x _ c u he hv

/-- A single choice of permitted addresses can be tested on all inputs. -/
def reading (u x : s.Input) : ℝ :=
  ∑ i : Fin (s.D+1), (2 : ℝ) ^ (-(i.val : ℤ)) * Host.scoreAt u x (i,false)

def publicValue (x : s.Input) : ℝ := reading x x

theorem public_input (A : Soup s) (h : A.Listed) :
    ∃ u, ∀ x, reading u x = A.val x := by
  obtain ⟨d⟩ := h
  obtain ⟨J⟩ := Host.Sim.exists_session (A := A) d
  refine ⟨J.input, fun x => ?_⟩
  rw [reading, Soup.val_by_pin]
  simp only [J.score_pinCounts]

theorem all_inputs (x : s.Input) : (verifier s).val x = 1 + publicValue x := by
  rw [Table.val, Fintype.sum_prod_type, publicValue, reading]
  simp only [Fintype.sum_bool, verifier_unit, verifier_count, Host.score, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : Fin (s.D+1)) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [ite_eq_right (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]

theorem assemble_gates (s : Scale) : ∃ F : Table s, F.Fast ∧
    ∀ x, F.val x = 1 + reading x x :=
  ⟨verifier s, verifier_fast s, all_inputs⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
