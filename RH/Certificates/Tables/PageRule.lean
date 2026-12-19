module
public import RH.Certificates.Tables.PageProduct
public import RH.Certificates.Tables.PageTrit
public import RH.Certificates.Tables.PageWire

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead

def write (x : RawCode) (z : Fin x.n → ℚ) : RawCode := { x with coeff := z }

/-- Each of the six forms contains only rational data and finite index sets.
The stored products and the shared bit are generated from their inputs. -/
inductive PrimeRule where
  | one
  | bounds (x : RawCode) (i : Fin x.n)
  | product (x y : RawCode)
  | scalar (x : RawCode) (c : ℚ)
  | kernel (x y : RawCode) (u : Kernel Grid (Fin x.n) (Fin y.n))
  | binary (x : RawCode) (z : Fin x.n → ℚ) (m : ℕ) (f : Fin m → Grid)

namespace PrimeRule

def read (r : PrimeRule) (p : ℕ) : LocalTest RawCode :=
  match r with
  | .one => .one gridOne
  | .bounds x i => .bounds x (digits p (x.coeff i))
  | .product x y => .product x y (gridProduct x y)
  | .scalar x c => .scalar x (write x (c • x.coeff)) (digits p c)
  | .kernel x y _ => .kernel x y
  | .binary x z _ f => .binary x (write x z) (write x (x.coeff + z)) (gridBit f)

/-- These are exactly the sites required by the two rules that read
a global price. The rule determines them before any check. -/
def needed : PrimeRule → Finset Grid
  | .bounds x _ => support x
  | .binary _ _ _ f => marks f
  | _ => ∅

def check (r : PrimeRule) (p : ℕ) : Bool :=
  match r with
  | .one => true
  | .bounds x i => maximum p x.coeff i
  | .product x y => live x.coeff && live y.coeff
  | .scalar x c => live x.coeff && decide (c ≠ 0)
  | .kernel x y u =>
    live x.coeff && live y.coeff && u.test (rel x) (rel y) x.coeff y.coeff p
  | .binary x z _ f => live x.coeff && live z && live (x.coeff + z) &&
    decide ((∀ i j, f i = f j → i = j) ∧ (marks f).Nonempty ∧ support x ⊆ marks f)

noncomputable section
variable {K : Subfield ℂ} (w : ℚ ≃+* K) (r : PrimeRule)

def showAt (p : ℕ) :=
  (r.read p).map (fun c => Watch.place (c.obj w))

lemma fixed (p : ℕ) : hits (r.showAt w p) := by
  have hh : ∀ c : RawCode, Obj.map snap (Watch.place (c.obj w)) = Watch.place (c.obj w) :=
    fun c => placed _
  unfold showAt hits
  cases r.read p <;> simp only [LocalTest.map,hh]

theorem write_add (x : RawCode) (z : Fin x.n → ℚ) :
    (write x (x.coeff+z)).tensor w = x.tensor w + (w ∘ z) :=
  funext fun i => map_add w (x.coeff i) (z i)

theorem write_smul (x : RawCode) (c : ℚ) :
    (write x (c • x.coeff)).tensor w = w c • x.tensor w :=
  funext fun i => map_mul w c (x.coeff i)

variable [NumberField K]

theorem sound (v : FinPlace K) (ok : r.check v.resPrime.val = true) :
    AtPrime (sites r.needed) v (r.showAt w v.resPrime.val) := by
  cases r with
  | one =>
    simp only [showAt,read,LocalTest.map,gridOne_eq]
    exact .one
  | bounds x i =>
    obtain ⟨nz,top⟩ := (maximum_iff w v x.coeff i).mp ok
    exact .bounds (x.layout.map Survey.site) (x.tensor w) (support_ok (Finset.Subset.refl _)) i nz top _
      (exp_eq w v ((map_ne_zero_iff w w.injective).mp nz))
  | product x y =>
    simp only [check,Bool.and_eq_true,live_iff w] at ok
    simp only [showAt,read,LocalTest.map,gridProduct_eq]
    exact .product (x.layout.map Survey.site) (y.layout.map Survey.site) (x.tensor w) (y.tensor w) ok.1 ok.2
  | scalar x c =>
    simp only [check,Bool.and_eq_true,live_iff w,decide_eq_true_eq] at ok
    simp only [showAt,read,LocalTest.map,print_eq,write_smul]
    exact .scalar _ _ (w c) ok.1 ((map_ne_zero_iff w w.injective).mpr ok.2) _ (exp_eq w v ok.2)
  | kernel x y u =>
    simp only [check,Bool.and_eq_true,live_iff w] at ok
    obtain ⟨f,hf,hv,eq⟩ := (at_kernel_iff w v x.layout y.layout x.coeff y.coeff
      (rel x) (rel y) (rel_iff x) (rel_iff y)).mpr ⟨u,ok.2⟩
    have h := hf.map Survey.site
    rw [Layout.map_prod] at h
    exact .kernel (x.layout.map Survey.site) (y.layout.map Survey.site) (x.tensor w) (y.tensor w)
      ok.1.1 ok.1.2 f h hv eq
  | binary x z m f =>
    simp only [check,Bool.and_eq_true,live_iff w,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨a,b⟩,c⟩,inj,hs,hl⟩ := ok
    change (write x (x.coeff+z)).tensor w ≠ 0 at c
    rw [write_add] at c
    simp only [showAt,read,LocalTest.map,print_eq (write x _),print_eq x,write_add,
      gridBit_eq f w (fun _ _ => inj _ _)]
    exact .binary (x.layout.map Survey.site) (x.tensor w) (w ∘ z) (sites (marks f)) (hs.image Survey.site)
      (Finset.Subset.refl _) (support_ok hl) a b c

end
end PrimeRule

end Certified.RationalRead
end
