module
public import RH.Supplement.Certificates.Sheet.SheetInput

/-! At a chosen integer level, test all earlier instruction numbers
against every prime in the job. Reject malformed instructions before
forming the list. Ordering of tests never identifies two different
primes. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue.Sheet.Round

abbrev Symbol := Unit ⊕ RawCode ⊕ (RawCode × RawCode) ⊕ (RawCode × ℚ) ⊕
    (Σ x y : RawCode, Fin x.n → Fin y.n → ℚ) ⊕
    (Σ x : RawCode, (Fin x.n → ℚ) × (Σ m : ℕ, Fin m → Grid))

def code : Computation → Symbol
  | .one => .inl ()
  | .bounds x => .inr (.inl x)
  | .product x y => .inr (.inr (.inl (x,y)))
  | .scalar x c => .inr (.inr (.inr (.inl (x,c))))
  | .matrix x y c => .inr (.inr (.inr (.inr (.inl ⟨x,y,fun i j => c (i,j)⟩))))
  | .binary x z m f => .inr (.inr (.inr (.inr (.inr ⟨x,z,m,f⟩))))

def parse : Symbol → Computation
  | .inl _ => .one
  | .inr (.inl x) => .bounds x
  | .inr (.inr (.inl (x,y))) => .product x y
  | .inr (.inr (.inr (.inl (x,c)))) => .scalar x c
  | .inr (.inr (.inr (.inr (.inl ⟨x,y,c⟩)))) => .matrix x y (fun i => c i.1 i.2)
  | .inr (.inr (.inr (.inr (.inr ⟨x,z,m,f⟩)))) => .binary x z m f

theorem parse_code (d : Computation) : parse (code d) = d := by cases d <;> rfl

def showThrough (A : Type) [Encodable A] (k : ℕ) :=
  (List.range k).filterMap (Encodable.decode (α:=A))

theorem shown {A : Type} [Encodable A] (a : A) {k : ℕ} (h : Encodable.encode a < k) :
    a ∈ showThrough A k :=
  List.mem_filterMap.mpr ⟨_,List.mem_range.mpr h,Encodable.encodek _⟩

def ops (k : ℕ) := (showThrough Symbol k).map parse
def edges := showThrough (Grid × Grid)
def slot (d : Computation) := Encodable.encode (code d)

theorem recorded (d : Computation) {k : ℕ} (h : slot d < k) : d ∈ ops k :=
  List.mem_map.mpr ⟨_,shown (code d) h,parse_code d⟩

variable (j : RationalRead.Job) (k : ℕ)

def requests : List Sheet.Action :=
  j.order.flatMap fun p =>
    ((ops k).filter fun d => (Computation.checked p.val.val d).isSome).map fun d => (p.val.val,d)

theorem included (d : Sheet.Action) :
    d ∈ requests j k ↔ d.2 ∈ ops k ∧ admitted j d := by
  constructor
  · intro h
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact ⟨(List.mem_filter.mp hx).1,p,rfl,(List.mem_filter.mp hx).2⟩
  rintro ⟨m,p,e,v⟩
  refine List.mem_flatMap.mpr ⟨p,by simp [RationalRead.Job.order],?_⟩
  exact List.mem_map.mpr ⟨d.2,List.mem_filter.mpr ⟨m,by rw [e]; exact v⟩,Prod.ext e rfl⟩

end ExactPrice.Issue.Sheet.Round
end
