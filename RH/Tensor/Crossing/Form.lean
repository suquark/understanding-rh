module

public import RH.Tensor.Crossing.Degrees
public import RH.Tensor.Crossing.Rows
public import RH.Tensor.Crossing.Readers
public import RH.Tensor.Crossing.Columns
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-! A single polynomial for the two pairings of four arrays. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing

abbrev Side (N : ℕ) := Fin N ⊕ Fin N
abbrev Legs (N : ℕ) := Side N ⊕ Side N
abbrev Wing (N : ℕ) := Form (Side N)
abbrev aL {N : ℕ} (i : Fin N) : Legs N := .inl (.inl i)
abbrev xL {N : ℕ} (i : Fin N) : Legs N := .inl (.inr i)
abbrev bL {N : ℕ} (i : Fin N) : Legs N := .inr (.inl i)
abbrev yL {N : ℕ} (i : Fin N) : Legs N := .inr (.inr i)

variable {N : ℕ} {ι : Type}

def steady (i j : ι) : Form ι := 1 - z * (X i * X j)
def first (i j : ι) : Form ι := 1 - X i - X j + z * (X i * X j)
def last (i j : ι) : Form ι := 1 - z*X i - z*X j + z * (X i * X j)

def block (f : ι → ι → Form ι) (l r : Fin N → ι) :=
  ∏ i, ∏ j, f (l i) (r j)

def series (n : ℕ) (p : Form ι) : Form ι := ∑ k ∈ range (n+1), p^k
def fix (a : Fin N → ι) : Form ι :=
  (∏ i, series N (X (a i)) * series N (z * X (a i)))^N

def curve (a x b y : Fin N → ι) : Form ι :=
  block steady a b * block steady x y * (block first a x * block first b y) *
    (block last a y * block last b x) * (fix a * fix x * (fix b * fix y))

abbrev four (N : ℕ) : Form (Legs N) := curve aL xL bL yL

def key (a x b y : Exp N) : Legs N →₀ ℕ :=
  (a.sumElim x).sumElim (b.sumElim y)

def entry (a x b y : Exp N) : ZP := (four N).coeff (key a x b y)

lemma Mirror.blockwise {f g : ι → ι → Form ι} (h : ∀ i j, Mirror (f i j) (g i j))
    (l r : Fin N → ι) : Mirror (block f l r) (block g l r) :=
  Mirror.prod _ fun _ => Mirror.prod _ fun _ => h _ _

lemma Mirror.pow {p q : Form ι} (h : Mirror p q) (n : ℕ) : Mirror (p^n) (q^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Mirror.one (ι:=ι))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma fixed (a : Fin N → ι) : Mirror (fix a) (fix a) := by
  have left (i : ι) (n : ℕ) : Mirror (series n (X i)) (series n (z * X i)) ∧
      Mirror (series n (z * X i)) (series n (X i)) := by
    induction n with
    | zero => simpa [series] using And.intro (Mirror.one (ι:=ι)) (Mirror.one (ι:=ι))
    | succ n ih =>
      simp only [series,sum_range_succ _ (n+1)] at *
      exact ⟨ih.1.add ((Mirror.linear i).pow _),ih.2.add ((Mirror.linear' i).pow _)⟩
  refine (Mirror.prod _ fun i => ?_).pow _
  conv_rhs => rw [mul_comm]
  exact (left (a i) N).1.mul (left (a i) N).2

lemma reflected (a x b y : Fin N → ι) :
    Mirror (curve a x b y) (curve a y b x) := by
  have ke := Mirror.blockwise (ι:=ι) (N:=N) (f:=steady) (g:=steady)
    fun i j => Mirror.one.sub (Mirror.pair i j)
  have fr := Mirror.blockwise (ι:=ι) (N:=N) (f:=first) (g:=last)
    fun i j => ((Mirror.one.sub (Mirror.linear i)).sub (Mirror.linear j)).add (Mirror.pair i j)
  have bk := Mirror.blockwise (ι:=ι) (N:=N) (f:=last) (g:=first)
    fun i j => ((Mirror.one.sub (Mirror.linear' i)).sub (Mirror.linear' j)).add (Mirror.pair i j)
  have flip : block steady y x = block steady x y := by
    unfold block
    rw [prod_comm]
    simp only [steady,mul_comm (X (y _)) (X (x _))]
  unfold curve
  rw [show fix a * fix y * (fix b * fix x) = fix a * fix x * (fix b * fix y) by ac_rfl]
  refine Mirror.mul ?_ (((fixed a).mul (fixed x)).mul ((fixed b).mul (fixed y)))
  rw [flip, mul_assoc (block steady a b * _),
      mul_assoc (block steady a b * _),mul_comm (block first a y * _)]
  exact ((ke a b).mul (ke x y)).mul (((fr a x).mul (fr b y)).mul ((bk a y).mul (bk b x)))

def turn : Legs N → Legs N
  | .inl (.inl i) => aL i
  | .inl (.inr i) => yL i
  | .inr (.inl i) => bL i
  | .inr (.inr i) => xL i

lemma turn_inj : Function.Injective (turn (N:=N)) :=
  Function.LeftInverse.injective (g:=turn)
    fun v => by rcases v with ((i|i)|(i|i)) <;> rfl

theorem reversal (a x b y : Exp N) :
    Reverse ((a.degree+x.degree)+(b.degree+y.degree)) (entry a x b y) (entry a y b x) := by
  have tr := coeff_rename_mapDomain _ turn_inj (four N) (key a y b x)
  have e : Finsupp.mapDomain turn (key a y b x) = key a x b y := by
    simp only [key,Finsupp.sumElim_eq_add,Finsupp.mapDomain_add,← Finsupp.mapDomain_comp]
    change _ + Finsupp.mapDomain yL y + (_ + Finsupp.mapDomain xL x) =
      _ + Finsupp.mapDomain xL x + (_ + Finsupp.mapDomain yL y)
    ac_rfl
  have eq : rename turn (four N) = curve aL yL bL xL := by
    simp only [four,curve,fix,series,block,steady,first,last,map_mul,map_prod,map_pow,map_sum,map_sub,map_add,
      map_one,rename_X,z,rename_C]
    rfl
  rw [e, eq] at tr
  have g := reflected aL xL bL yL (key a x b y)
  rw [tr, key, degree_join, degree_join, degree_join] at g
  exact g

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! At z = 1 the four outside lists separate into two coefficient matrices. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing

variable {N : ℕ} {ι : Type}

def simple (a b : Fin N → ι) : MvPolynomial ι ℤ :=
  ∏ i, ∏ j, (1-X (a i)*X (b j))

def plug (a b : Fin N → ι) : MvPolynomial ι ℤ :=
  simple a b * (unitOn a)^2 * (unitOn b)^2

def specialize {ι : Type} := MvPolynomial.map (σ:=ι) (Polynomial.evalRingHom (1 : ℤ))

lemma matched (a b : Fin N → ι) :
    specialize (block steady a b) = simple a b := by
  simp [specialize,block,steady,z,simple]

def plain (a : Fin N → ι) : MvPolynomial ι ℤ := (∏ i, (1-X (a i)))^N

private lemma restore (a : Fin N → ι) :
    plain a ^ 2 * specialize (fix a) = (unitOn a)^2 := by
  have e (u : MvPolynomial ι ℤ) : (1-u) * (∑ k ∈ range (N+1), u^k) = 1-u^(N+1) := by
    exact mul_neg_geom_sum u (N+1)
  simp only [plain,unitOn,fix,series,specialize,map_prod,map_mul,map_pow,map_sum,map_X,
     z,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_X,map_one,one_mul,prod_mul_distrib]
  simp only [sq,← mul_pow,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← e]
  ac_rfl

private lemma linear (a b : Fin N → ι) :
    (∏ i, ∏ j, (1-X (a i))*(1-X (b j)) : MvPolynomial ι ℤ) =
      plain a * plain b := by
  simp [prod_mul_distrib,← prod_pow,plain]

private lemma read_first (a b : Fin N → ι) :
    specialize (block first a b) = plain a * plain b := by
  rw [← linear]
  simp only [specialize,block,first,map_prod,map_sub,map_add,map_mul,map_one,map_X,z,map_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_X,map_one,one_mul]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

private lemma read_last (a b : Fin N → ι) :
    specialize (block last a b) = plain a * plain b := by
  rw [← linear]
  simp only [specialize,block,last,map_prod,map_sub,map_add,map_mul,map_one,map_X,z,map_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_X,map_one,one_mul]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

theorem four_one (N : ℕ) :
    specialize (four N) = plug aL bL * plug xL yL := by
  simp only [four,curve,map_mul,matched,read_first,read_last,plug,← restore]
  simp only [sq]
  ac_rfl

def transpose : Legs N → Legs N
  | .inl (.inl i) => aL i
  | .inl (.inr i) => bL i
  | .inr (.inl i) => xL i
  | .inr (.inr i) => yL i

def mat (N : ℕ) := plug (Sum.inl : Fin N → Side N) Sum.inr

lemma flat (a b : Exp N) :
    (mat N).coeff (a.sumElim b) =
      ((kernel N * unary N * C (unary N)).coeff a).coeff b := by
  rw [read_join]
  simp [mat,plug,simple,unitOn,kernel,unary]

theorem eval_one (a x b y : Exp N) :
    (entry a x b y).eval 1 =
       (mat N).coeff (a.sumElim b) * (mat N).coeff (x.sumElim y) := by
  have inj : Function.Injective (transpose (N:=N)) :=
    Function.LeftInverse.injective (g:=transpose)
      fun v => by rcases v with ((i|i)|(i|i)) <;> rfl
  have eq : rename transpose (rename Sum.inl (mat N) * rename Sum.inr (mat N))
      = specialize (four N) := by
    rw [four_one]
    simp only [map_mul,mat,plug,simple,unitOn,map_pow,map_prod,
       map_sub,map_one,rename_X]
    rfl
  have e : Finsupp.mapDomain transpose (key a b x y) = key a x b y := by
    simp only [key,Finsupp.sumElim_eq_add,Finsupp.mapDomain_add,← Finsupp.mapDomain_comp]
    change _ + Finsupp.mapDomain bL b + (Finsupp.mapDomain xL x + _) =
      _ + Finsupp.mapDomain xL x + (Finsupp.mapDomain bL b + _)
    ac_rfl
  have h := coeff_rename_mapDomain _ inj (rename Sum.inl (mat N) * rename Sum.inr (mat N))
    (key a b x y)
  rw [e,eq,specialize,coeff_map,key,key,read_mul] at h
  exact h

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! Group the factors between the two sides by the sorted column degrees. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open MvPolynomial Finset

namespace Crossing

variable {N : ℕ}

def left (N : ℕ) := (rename (R:=ZP) (Sum.inl : Side N → Legs N)).toRingHom
def right (N : ℕ) := (rename (R:=ZP) (Sum.inr : Side N → Legs N)).toRingHom

def r : Side N → Wing N
  | .inl _ => 1
  | .inr i => 1-z*X (.inr i)

def s : Side N → Wing N
  | .inl i => X (.inl i)
  | .inr i => 1-X (.inr i)

def edge (i j : Side N) : Form (Legs N) :=
  left N (r i) * right N (r j) - z * (left N (s i) * right N (s j))

def inside (N : ℕ) : Wing N :=
  block first (Sum.inl : Fin N → Side N) Sum.inr * (fix Sum.inl * fix Sum.inr)

lemma edge_ax (i j : Fin N) :
    edge (.inl i) (.inl j) = steady (aL i) (bL j) := by
  simp [edge,left,right,steady,r,s,aL,bL]

lemma edge_ay (i j : Fin N) :
    edge (.inl i) (.inr j) = last (aL i) (yL j) := by
  simp [edge,left,right,last,r,s,z,aL,yL]
  ring

lemma edge_xb (i j : Fin N) :
    edge (.inr i) (.inl j) = last (bL j) (xL i) := by
  simp [edge,left,right,last,r,s,z,bL,xL]
  ring

lemma edge_xy (i j : Fin N) :
    edge (.inr i) (.inr j) = (1-z)*steady (xL i) (yL j) := by
  simp [edge,left,right,steady,r,s,z,xL,yL]
  ring

theorem expand_four (N : ℕ) :
    (1-z)^(N^2) * four N =
    (∏ i, ∏ j, edge (N:=N) i j) * (left N (inside N) * right N (inside N)) := by
  have insideL : left N (inside N) = block first aL xL * (fix aL * fix xL) := by
    simp [inside,left,block,first,z,aL,xL,fix,series]
  have insideR : right N (inside N) = block first bL yL * (fix bL * fix yL) := by
    simp [inside,right,block,first,z,bL,yL,fix,series]
  rw [insideL, insideR]
  have e : (∏ i : Fin N, ∏ j : Fin N, last (bL j) (xL i)) = block last bL xL :=
    prod_comm
  simp only [Fintype.prod_sum_type,edge_ax,edge_ay,edge_xb,edge_xy,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,← sq,e]
  unfold four curve block
  ac_rfl

theorem by_partitions (N : ℕ) :
    (1-z)^(N^2) * four N =
      ∑ p ∈ states (((Fintype.card (Side N))^2 : ℕ) : ℤ),
        z ^ weight p * (left N (rows r s p * inside N) * right N (columns r s p * inside N)) := by
  rw [expand_four]
  unfold edge
  rw [Partitions.split_eq (left N) (right N) z r s r s,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul,map_mul,mul_assoc,mul_mul_mul_comm (left N (rows r s p))]

end Crossing

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
