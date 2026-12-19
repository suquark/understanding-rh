module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorRound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

/-- The final block name is the first entry in the last row. -/
abbrev Label (M t : ℕ) := Fin t → Round.Label M

variable {M t : ℕ}

def before (i : Fin (t+1)) (r : Fin M × Label M t) : Fin M :=
  Fin.cases r.1 (fun k => Round.merge (r.2 k)) i

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  ∀ i : Fin t, Round.Test Q (e.map fun r => (r.1, before i.castSucc r, r.2 i))

def key (ht : 0 < t) (r : Label M t) := Round.merge (r ⟨t-1, by omega⟩)

theorem key_eq (ht : 0 < t) (r : Label M t) (i : Fin M) :
    key ht r = before (Fin.last t) (i, r) := by
  cases t with
  | zero => omega
  | succ t => rfl

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem replay (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 33^(128*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (128*b), Valid G n Q s) ∧
    ∀ s : V → Label M (128*b), Valid G n Q s →
      Cut G n (fun v => before (Fin.last (128*b)) (n v,s v)) a K := by
  let P := {p // Led G n p}
  choose c f ok uniq step eq using fun p : P => Round.record Q hn p.property
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : Round.merge (c (p i) v) = (p (i+1)).val v := eq (p i) v
  let t := 128*b
  let s (v) : Label M t := fun i => c (p i.val) v
  have read (i : Fin (t+1)) (v) : before i (n v,s v) = (p i.val).val v := by
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact peq k.val v
  have hs : Valid G n Q s := by
    intro v i
    have cur : (fun u => (n u,before i.castSucc (n u,s u),s u i)) =
        (fun u => (n u,(p i.val).val u,c (p i.val) u)) :=
      funext fun u => congrArg (fun a => (n u,a,s u i)) (read i.castSucc u)
    change Round.Test Q (G.env (fun u => (n u,before i.castSucc (n u,s u),s u i)) v)
    rw [cur]
    exact ok _ _
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => before i (n v,w v)) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => w v i) = c (p i.val) := by
      apply uniq (p i.val)
      have he : (fun v => before i.castSucc (n v,w v)) = (p i.val).val := hi
      rw [← he]
      exact fun v => hw v i
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
          exact funext fun v =>
            (congrArg Round.merge (congrFun (rd i ih) v)).trans (peq i.val v)
    exact funext fun v => funext fun i => congrFun (rd i (all _)) v
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw, show (fun v => before (Fin.last t) (n v,s v)) = (p t).val from
    funext (read (Fin.last t))]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ) (pos : 0 < 128*b)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 33^(128*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (128*b)
  finite := inferInstance
  test := Test Q
  key := key pos
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (replay G n hn Q b ha hb hK).1
  cut {V} _ G n hn c hc := by
    let := Fintype.ofFinite V
    simp_rw [fun v => key_eq pos (c v) (n v)]
    exact (replay G n hn Q b ha hb hK).2 c hc

theorem stored (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(1 + Round.expn * t) := by
  rw [Nat.card_fun, Nat.card_fin]
  exact (Nat.pow_le_pow_left (Round.card M) t).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega))

end Separator

namespace Separator

def roundsBits (a : ℕ) := (4*(2*a)).log2+1

def cutCap (a : ℕ) := 33^(128*roundsBits a) * ((2*a)*4+1)

theorem roundsBits_cover (a : ℕ) : 4 * (2*a) ≤ 2^roundsBits a :=
  Nat.lt_log2_self.le

def labelExponent (a : ℕ) := 1 + Round.expn * (128*roundsBits a)

theorem log_scheme (a : ℕ) :
    0 < cutCap a ∧ ∀ M, ∃ S : SepScheme M a (cutCap a),
      Nat.card S.alphabet ≤ (M+2)^(labelExponent a) := by
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _),fun M =>
    ⟨scheme M (2*a) (roundsBits a) (by unfold roundsBits; omega) le_rfl (roundsBits_cover a) le_rfl,
      stored M (128*roundsBits a)⟩⟩

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
