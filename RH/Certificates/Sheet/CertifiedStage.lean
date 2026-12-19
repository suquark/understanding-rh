module
public import RH.Certificates.Detection.RationalStop

/-! The verifier reconstructs the finite table from the request list. At the first
occurrence of each variable the certificate stores one Amount. Further
occurrences use the same entry. No field choices enter this calculation. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
open Certified.RationalRead
namespace ExactPrice.RationalOnly

open Issue Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace Certificate

def table (n : GroundInput) := (sheet (requests n) n.arithmetic).protect globalBit
def system (n : GroundInput) := (table n).rename name
def keys (n : GroundInput) := (system n).vars.reverse.dedup.reverse

def issue (n : GroundInput) := (system n).run.map fun x => (keys n).map x
def value (n : GroundInput) (l : List Amount) (i : Column) :=
  (l[(keys n).idxOf i]?).getD .zero

def passes (x : Column → Amount) : Test Column → Bool
  | .yes => true
  | .no => false
  | .atom f => (f.calcAt x).le .zero
  | .both a b => passes x a && passes x b
  | .either a b => passes x a || passes x b

def check (n : GroundInput) (l : List Amount) : Bool :=
  decide (l.length = (keys n).length) && passes (value n l) (system n)

theorem passes_iff (x : Column → Amount) (s : Test Column) :
    passes x s = true ↔ s.holds 0 (read x) := by
  induction s <;> simp_all only [passes,Test.holds,Bool.and_eq_true,Bool.or_eq_true,
    Amount.le_iff,Amount.val_zero,Lin.correct,Bool.false_eq_true,iff_self]
  rfl

theorem verified {n : GroundInput} {l : List Amount} (ok : issue n = some l) :
    check n l = true := by
  obtain ⟨x,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [check,Bool.and_eq_true,passes_iff]
  refine ⟨decide_eq_true (List.length_map ..),?_⟩
  have valid := (Test.unroll ..).mpr (Test.search_ok (system n).casesOf yes)
  refine ((system n).congr 0 ?_).mp valid
  intro i hi
  have h : i ∈ keys n := by
    simpa only [keys,List.mem_reverse,List.mem_dedup] using hi
  simp only [read,value,List.getElem?_map,List.getElem?_idxOf h]
  rfl

def fetch (n : GroundInput) (l : List Amount) (i : Issue.Reading) :=
  value n l (name i)

def answer (n : GroundInput) (l : List Amount) (i : Issue.Reading) : Amount :=
  if globalBit i then Amount.zero.larger (fetch n l i) else fetch n l i

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}
open scoped Classical

noncomputable def decodeAt (n : GroundInput) (l : List Amount) : Readings K :=
  Function.extend (label w) (value n l) (fun _ => .zero)

theorem fetch_ok (n : GroundInput) (l : List Amount) (i : Issue.Reading) :
    fetch n l i = decodeAt w n l (decode w i) := by
  exact ((label_injective w).extend_apply (value n l) (fun _ => .zero) (name i)).symm

theorem answer_ok (n : GroundInput) (l : List Amount) :
    read (answer n l) = Algebraic.columns (response (decodeAt w n l)) ∘ Issue.decode w := by
  funext i
  rw [read_clip,Function.comp_apply,Test.clip,bit,read,answer,fetch_ok w]
  split
  · rw [Amount.val_larger,Amount.val_zero,read]
  · rfl

theorem confirmed {n : GroundInput} {l : List Amount} (ok : check n l = true) :
    fits w n (decodeAt w n l) := by
  rw [check,Bool.and_eq_true,passes_iff,system,Test.rename_ok] at ok
  rw [fits,read_clip]
  apply Test.accept
  rw [← tagging,Test.rename_ok]
  have h : read (decodeAt w n l) ∘ decode w = read (value n l) ∘ name :=
    funext fun i => congrArg Amount.val (fetch_ok w n l i).symm
  rw [h]
  exact ok.2

/-- All entries of one printed sheet can be required at once.
The finite request is fixed before any price is read. -/
theorem on_sheet (Z : Kit K) (g : GroundInput) :
    ∀ᶠ q : Batch Z in atTop, ∀ y, Algebraic.Exact q (response y) → fits w g y := by
  obtain ⟨s,h⟩ := record w Z (requests g) (fun _ a => approved w g a)
  let r : Batch Z := (s,bundleSet w g.arithmetic)
  filter_upwards [eventually_ge_atTop r] with q le y hy
  exact (decode_sheet w h g.arithmetic _ _).mpr ((Algebraic.pages_ok ..).mpr
    ⟨fun i hi => hy.2.1 i (le.1 hi),fun b hb => hy.2.2 b (le.2 hb)⟩)

include w in
theorem printed [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (n : GroundInput) :
    ∃ l, issue n = some l := by
  obtain ⟨s,h⟩ := record w Z (requests n) (fun _ a => approved w n a)
  let t := (table n).rename (decode w)
  have near : ∀ δ : ℝ, 0 < δ → ∃ x, t.holds δ x := by
    rw [show t = _ from tagging w (sheet (requests n) n.arithmetic)]
    exact prepared seed funded _ (decode_sheet w h n.arithmetic)
  have ok : ∀ δ : ℝ, 0 < δ → ∃ x, (system n).holds δ x := by
    intro δ hd
    obtain ⟨x,hx⟩ := near δ hd
    exact ⟨x ∘ label w,(Test.rename_ok ..).mpr ((Test.rename_ok (decode w) (table n) x δ).mp hx)⟩
  obtain ⟨v,hv,_⟩ := Test.finds _ ok
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨v,hv,rfl⟩⟩

include w in
theorem passed [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (n : GroundInput) :
    ∃ l, check n l = true :=
  (printed w seed funded n).imp (fun _ => verified)

end Certificate
end ExactPrice.RationalOnly
end
