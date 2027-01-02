import OMAStatements.S_oeis_a072567
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime

-- Problem: A072567: A variant of Zarankiewicz problem: maximal number of 1s in n X n 01-matrix with no four 1s forming a rectangle.
-- Upstream: open-math-agents statements/oeis-a072567.lean (declaration OMA.S_oeis_a072567.main)
-- Credit: @samuelmichelich
-- Agent: Codex
-- Model: gpt-6.3-astra

/-!
# A counterexample to symmetric attainment in OEIS A072567

Max Alekseyev conjectured that symmetric boards attain the rectangle-free
maximum at every size. At size 750 there is a board of weight at least 20825,
but every symmetric board has strictly smaller weight. Diagonal ones count once.

Source https://oeis.org/A072567 (OEIS Foundation, CC BY-SA 4.0).
Formalization of the question by @sturdy4days.
The seven-deletion case was isolated in the LtS reductions by @LDJAI and
@samuelmichelich. Earlier deletion arguments also credit @Qwert-ly and
@radiatus-generis. The polarity approach was suggested in broad terms
by @LDJAI in the earlier team notes. We use only the original statement module and Mathlib.

The completion strategy is motivated by Jason Davies, Theorem 5 and
sections 6.2–6.3, https://hexagonmath.org/pdf/2612.04024v1.
The order-27 plane tables at https://jaanos.github.io/tables/moorhouse/pub/planes27/
indicate the occurrence of Fano subplanes. We give explicit coordinates in
an André plane. The obstruction uses classical polarity facts about absolute
points. All geometric and numerical claims used in the proof are derived here.

Proof outline

1. A symmetric board is a graph with loops. In a completed plane with
   symmetric incidence the diagonal count follows by centering the matrix
   and taking traces over the prime field of order 773. Parity and two
   moments then exclude a symmetric Fano block in order 27.
2. At the proposed weight a sum of squares forces all degrees and the
   number of full neighbors of each vertex. Deficient vertices form seven
   classes. Complete by adjoining one vertex per class with the complement
   of the class incidence matrix as the new block. This contradicts 1.
3. Over the field of 27 elements twist the nonsquare slopes by Frobenius.
   Delete seven specified points and seven lines with 21 mutual incidences.
   This gives the required unrestricted board.
-/

/- Integer indicators and double counts, with loops counted once. -/

open Finset
namespace SevenGap
variable {V : Type} [Fintype V]
def Bit (x : ℤ) : Prop := x = 0 ∨ x = 1
lemma Bit.nn {x : ℤ} (h : Bit x) : 0 ≤ x := by rcases h with rfl|rfl <;> decide
lemma Bit.le {x : ℤ} (h : Bit x) : x ≤ 1 := by rcases h with rfl|rfl <;> decide
lemma Bit.sq {x : ℤ} (h : Bit x) : x*x = x := by rcases h with rfl|rfl <;> decide
lemma Bit.flip {x : ℤ} (h : Bit x) : Bit (1-x) := by
  rcases h with rfl|rfl <;> simp [Bit]
lemma Bit.mul {x y : ℤ} (h : Bit x) (g : Bit y) : Bit (x*y) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [Bit]
lemma bit_bounds {x : ℤ} (h : 0 ≤ x) (g : x ≤ 1) : Bit x := by unfold Bit; omega
def dotZ (f g : V → ℤ) : ℤ := ∑ i, f i * g i
lemma dsym (f g : V → ℤ) : dotZ f g = dotZ g f := by simp [dotZ,mul_comm]
lemma dself {f : V → ℤ} (h : ∀ i, Bit (f i)) : dotZ f f = ∑ i, f i :=
  sum_congr rfl fun i _ => (h i).sq
lemma dnn {f g : V → ℤ} (hf : ∀ i, Bit (f i)) (hg : ∀ i, Bit (g i)) :
    0 ≤ dotZ f g := sum_nonneg fun i _ => ((hf i).mul (hg i)).nn
lemma dsingle {f g : V → ℤ} (hf : ∀ i, Bit (f i)) (hg : ∀ i, Bit (g i)) (j : V) :
    f j*g j ≤ dotZ f g :=
  single_le_sum (f := fun i => f i * g i) (fun i _ => ((hf i).mul (hg i)).nn) (mem_univ j)
lemma singles {f : V → ℤ} (hf : ∀ i, 0 ≤ f i) (i : V) : f i ≤ ∑ j, f j :=
  single_le_sum (fun j _ => hf j) (mem_univ i)
lemma dot_sum {U : Type} [Fintype U] (f : V → ℤ) (g : U → V → ℤ) :
    ∑ i, dotZ f (g i) = ∑ k, f k * ∑ i, g i k := by
  simp only [dotZ, mul_sum]
  exact sum_comm

structure Graph (V : Type) [Fintype V] where
  a : V → V → ℤ
  bit : ∀ i j, Bit (a i j)
  sy : ∀ i j, a i j = a j i
  cap : ∀ i j, i ≠ j → dotZ (a i) (a j) ≤ 1

namespace Graph
variable (G : Graph V)
def d (i : V) : ℤ := ∑ j, G.a i j
def pair (i j : V) : ℤ := dotZ (G.a i) (G.a j)
lemma col (i : V) : ∑ j, G.a j i = G.d i :=
  sum_congr rfl fun j _ => G.sy j i
lemma diag (i : V) : G.pair i i = G.d i := dself (G.bit i)
lemma psym (i j : V) : G.pair i j = G.pair j i := dsym _ _
lemma pair_nn (i j : V) : 0 ≤ G.pair i j := dnn (G.bit i) (G.bit j)
lemma pair_sum (i : V) : ∑ j, G.pair i j = dotZ (G.a i) G.d := by
  unfold pair
  rw [dot_sum]
  simp only [G.col,dotZ]
lemma transfer (f g : V → ℤ) :
    ∑ i, f i * dotZ (G.a i) g = ∑ j, g j * dotZ (G.a j) f := by
  simp only [dotZ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [G.sy i j]
  ring
lemma commute (i j : V) : dotZ (G.a i) (G.pair j) = dotZ (G.a j) (G.pair i) := by
  have aux (x y : V) : dotZ (G.a x) (G.pair y) = ∑ k, G.a x k * dotZ (G.a k) (G.a y) :=
    sum_congr rfl fun k _ => by rw [← G.psym k y]; rfl
  rw [aux, aux j i]
  exact G.transfer _ _
lemma sweep (f : V → ℤ) : ∑ i, dotZ (G.a i) f = dotZ G.d f := by
  simp only [dotZ]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_mul,G.col]
lemma moment (f : V → ℤ) :
    ∑ k, dotZ (G.a k) f * dotZ (G.a k) f =
    ∑ i, f i * ∑ j, f j * G.pair i j := by
  change (∑ k, (fun k => dotZ (G.a k) f) k * dotZ (G.a k) f) = _
  rw [G.transfer]
  refine sum_congr rfl fun i _ => congrArg (f i * ·) ?_
  unfold dotZ pair
  simp only [dotZ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [G.sy k j]
  ring
end Graph

structure Plane (V : Type) [Fintype V] (q : ℤ) extends Graph V where
  reg : ∀ i, toGraph.d i = q+1
  hit : ∀ i j, i ≠ j → toGraph.pair i j = 1
end SevenGap

/- For a symmetric plane subtract the constant row mean. The centered matrix T
satisfies T³ = qT. If q^386 = −1 modulo 773, then the trace of T is zero in this
field. -/

open Finset
namespace SevenGap
namespace Plane
variable {V : Type} [Fintype V] {q : ℤ}
def loops (P : Plane V q) (i : V) := P.a i i

lemma pair_formula [DecidableEq V] (P : Plane V q) (i j : V) :
    P.pair i j = 1 + (if i = j then q else 0) := by
  by_cases h : i = j
  · subst j
    rw [P.diag,P.reg, if_pos rfl, add_comm]
  rw [P.hit i j h, if_neg h, add_zero]

lemma cubeTrace [DecidableEq V] (T : Matrix V V (ZMod 773)) (r : ZMod 773)
    (cubic : T * T^2 = r • T) (hn : r^386 = -1) : T.trace = 0 := by
  let _ : Fact (Nat.Prime 773) := ⟨by norm_num⟩
  have odd (k : ℕ) : T^(2*k+1) = (r^k) • T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, ih, Matrix.smul_mul,
        cubic, smul_smul, ← pow_succ]
  have e := ZMod.trace_pow_card T
  rw [ZMod.pow_card, show T^773 = (r^386) • T from odd 386, hn, Matrix.trace_smul,
    smul_eq_mul, neg_one_mul] at e
  have h2 : (2 : ZMod 773) ≠ 0 := by decide
  exact (mul_eq_zero.mp (show 2*T.trace = 0 by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e)).resolve_left h2

lemma traceCount (P : Plane V q) (hc : Fintype.card V < 773) (hv : 0 < Fintype.card V)
    (hq : 0 < q) (hl : q < 772) (hn : (q : ZMod 773)^386 = -1) :
    ∑ i, P.loops i = q+1 := by
  classical
  let _ : Fact (Nat.Prime 773) := ⟨by norm_num⟩
  let M : Matrix V V (ZMod 773) := Matrix.of fun i j => (P.a i j : ZMod 773)
  let J : Matrix V V (ZMod 773) := Matrix.of fun _ _ => 1
  let v : ZMod 773 := Fintype.card V
  let r : ZMod 773 := q
  let c := (r+1)/v
  let T := M - c • J
  have nv : v ≠ 0 := by
    change ((Fintype.card V : ℕ) : ZMod 773) ≠ 0
    intro h
    rw [← Nat.cast_zero (R := ZMod 773), ZMod.natCast_eq_natCast_iff] at h
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt hc, Nat.zero_mod] at h
    omega
  have cv : c*v = r+1 := div_mul_cancel₀ _ nv
  have mm : M*M = J + r • (1 : Matrix V V (ZMod 773)) := by
    ext i j
    have h := congrArg (fun x : ℤ => (x : ZMod 773)) (P.pair_formula i j)
    simp only [Graph.pair,dotZ,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_one,
      apply_ite,Int.cast_zero] at h
    simp only [M,J,Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply,
      Matrix.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp_rw [fun k => P.sy k j]
    by_cases hij : i = j <;> simp only [hij, if_true, if_false] at h ⊢ <;> exact h
  have jm : J*M = (r+1) • J := by
    ext i j
    simp only [M,J,Matrix.mul_apply,Matrix.of_apply,one_mul,Matrix.smul_apply,smul_eq_mul,mul_one]
    rw [← Int.cast_sum, P.col, P.reg, Int.cast_add, Int.cast_one]
  have mj : M*J = (r+1) • J := by
    ext i j
    simp only [M,J,Matrix.mul_apply,Matrix.of_apply,mul_one,Matrix.smul_apply,smul_eq_mul]
    rw [← Int.cast_sum]
    change ((P.d i : ℤ) : ZMod 773) = _
    rw [P.reg, Int.cast_add, Int.cast_one]
  have jj : J*J = v • J := by
    ext i j
    simp [J, v, Matrix.mul_apply]
  have tj : T*J = 0 := by
    unfold T
    rw [sub_mul, mj, Matrix.smul_mul, jj, smul_smul, cv, sub_self]
  have cubic : T * T^2 = r • T := by
    rw [sq]
    conv_lhs =>
      arg 2
      rhs
      unfold T
    rw [mul_sub, Matrix.mul_smul, tj, smul_zero, sub_zero]
    have tm : T*M = J + r • (1 : Matrix V V (ZMod 773)) - c • ((r+1) • J) := by
      unfold T
      rw [sub_mul, mm, Matrix.smul_mul, jm]
    rw [tm, mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      tj, mul_one, smul_zero, smul_zero, sub_zero, zero_add]
  have tr := cubeTrace T r cubic hn
  have trj : J.trace = v := by simp [J,v,Matrix.trace, Matrix.diag]
  have trm : M.trace = ((∑ i, P.loops i : ℤ) : ZMod 773) := by
    simp [loops,M,Matrix.trace, Matrix.diag]
  unfold T at tr
  rw [Matrix.trace_sub, Matrix.trace_smul, trj, smul_eq_mul, cv, trm, sub_eq_zero] at tr
  have he : ((∑ i, P.loops i : ℤ) : ZMod 773) = ((q+1 : ℤ) : ZMod 773) := by
    rw [Int.cast_add,Int.cast_one]; exact tr
  rw [ZMod.intCast_eq_intCast_iff'] at he
  have l : 0 ≤ ∑ i, P.loops i := sum_nonneg fun i _ => (P.bit i i).nn
  have u : ∑ i, P.loops i ≤ ∑ _ : V, (1:ℤ) := sum_le_sum fun i _ => (P.bit i i).le
  simp at u
  omega
end Plane
end SevenGap

/- Near counts loop neighbors. Its parity follows by counting the ordered adjacent
pairs inside one neighborhood, with the diagonal kept separately. In order 27 the
sum of near² − 2 near + diagonal vanishes term by term. -/

open Finset
namespace SevenGap
namespace Plane
variable {V : Type} [Fintype V] {q : ℤ}
lemma twice (w : V → V → ℤ) (s : ∀ i j, w i j = w j i) :
    ∃ z : ℤ, ∑ i, ∑ j, w i j = (∑ i, w i i) + 2*z := by
  classical
  let e := Fintype.equivFin V
  let f := fun i j => if e i < e j then w i j else (0 : ℤ)
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  have splitw (i j : V) : w i j =
      (if j = i then w i i else 0) + f i j + f j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [f,h,not_lt_of_ge h.le,show j ≠ i from fun he => h.ne (congrArg e he.symm)]
    · rw [e.injective h]; simp [f]
    · simp [f,h,not_lt_of_ge h.le,show j ≠ i from fun he => h.ne (congrArg e he),s j i]
  calc
    _ = ∑ i, ∑ j, ((if j = i then w i i else 0) + f i j + f j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => splitw i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq',mem_univ,if_true]
      rw [show (∑ i, ∑ j, f j i) = ∑ j, ∑ i, f j i from sum_comm]
      ring

variable (P : Plane V q)
def near (i : V) := dotZ (P.a i) P.loops
lemma near_sum : ∑ i, P.near i = (q+1) * ∑ i, P.loops i := by
  unfold near
  rw [P.sweep]
  simp only [dotZ, P.reg, mul_sum]
lemma near_sq : ∑ i, P.near i * P.near i =
    (∑ i, P.loops i)^2 + q * ∑ i, P.loops i := by
  classical
  unfold near
  rw [P.moment]
  have inner (i : V) : ∑ j, P.loops j * P.pair i j =
      (∑ j, P.loops j) + P.loops i * q := by
    simp [P.pair_formula, mul_add, mul_ite, sum_add_distrib]
  simp_rw [inner, mul_add, ← mul_assoc, show ∀ i, P.loops i * P.loops i = P.loops i from
    fun i => (P.bit i i).sq]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  ring

lemma parity (i : V) : ∃ z : ℤ, q+1 + P.loops i*q = P.near i + 2*z := by
  classical
  let w := fun j k => P.a i j * (P.a i k * P.a j k)
  have s (j k : V) : w j k = w k j := by unfold w; rw [P.sy j k]; ring
  obtain ⟨z,hz⟩ := twice w s
  have hd (j : V) : w j j = P.a i j * P.loops j := by
    unfold w loops
    rw [← mul_assoc,(P.bit i j).sq]
  have row (j : V) : ∑ k, w j k = P.a i j * P.pair i j := by
    simp only [w,Graph.pair,dotZ,mul_sum]
  simp_rw [hd,row,P.pair_formula,mul_add,mul_one,mul_ite,mul_zero] at hz
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)] at hz
  change P.d i + P.a i i * q = _ at hz
  rw [P.reg] at hz
  exact ⟨z,hz⟩

lemma large (P : Plane V 27) (hv : Fintype.card V = 757) (i : V) : P.near i ≤ 2 := by
  have hl := P.traceCount (by omega) (by omega) (by decide) (by decide) (by
    rw [show 386 = 16*24+2 by decide, pow_add, pow_mul,
      show ((27 : ℤ) : ZMod 773)^16 = 295 by decide]
    decide)
  let f := fun j => P.near j * P.near j - 2*P.near j + P.loops j
  have hn (j : V) : 0 ≤ f j := by
    unfold f
    have b := (P.bit j j).nn
    change 0 ≤ P.loops j at b
    obtain ⟨z,hz⟩ := P.parity j
    by_cases h : P.near j = 1
    · rw [h]; omega
    rcases show P.near j ≤ 0 ∨ 2 ≤ P.near j by omega with hj|hj
    · nlinarith [sq_nonneg (P.near j)]
    nlinarith
  have tot : ∑ j, f j = 0 := by
    unfold f
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, P.near_sq, P.near_sum, hl]
    norm_num
  have l := singles hn i
  rw [tot] at l
  unfold f at l
  have b : 0 ≤ P.loops i := (P.bit i i).nn
  nlinarith

lemma small (P : Plane V 2) (hv : Fintype.card V = 7) : ∃ i, 2 < P.near i := by
  have hl := P.traceCount (by omega) (by omega) (by decide) (by decide) (by
    rw [show 386 = 16*24+2 by decide, pow_add, pow_mul,
      show ((2 : ℤ) : ZMod 773)^16 = 604 by decide]
    decide)
  by_contra! h
  have le (i : V) : P.near i ≤ 1 := by
    obtain ⟨z,hz⟩ := P.parity i
    specialize h i
    omega
  have tot : ∑ i, P.near i ≤ ∑ _ : V, (1 : ℤ) := sum_le_sum fun i _ => le i
  rw [P.near_sum,hl] at tot
  norm_num [hv] at tot
end Plane
end SevenGap

/- Heavy means degree at least 28. Write h for their number and x for the count
adjacent to a vertex. Bound incidences between heavy vertices, then use the second
moment of x. Rigidity comes from the squares of 25x − h + 50 times the heavy
indicator. -/

open Finset
namespace SevenGap
namespace Graph
variable {V : Type} [Fintype V] (G : Graph V)

lemma major [DecidableEq V] (i j : V) :
    G.pair i j ≤ 1 + if i = j then G.d i - 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [G.diag, if_pos rfl]
    omega
  rw [if_neg h, add_zero]
  exact G.cap i j h

lemma pairBound (hv : Fintype.card V = 750) (i : V) :
    dotZ (G.a i) G.d ≤ G.d i + 749 := by
  classical
  rw [← G.pair_sum]
  have s := sum_le_sum (s := univ) (fun j _ => G.major i j)
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ i)] at s
  simp only [sum_const,card_univ,hv,nsmul_eq_mul,mul_one] at s
  omega

def heavy (i : V) : ℤ := if G.d i ≥ 28 then 1 else 0
def h : ℤ := ∑ i, G.heavy i
def x (i : V) : ℤ := dotZ (G.a i) G.heavy
def tot : ℤ := ∑ i, G.x i
def xx : ℤ := dotZ G.heavy G.x
lemma hb (i : V) : Bit (G.heavy i) := by unfold heavy; split <;> simp [Bit]
lemma xnn (i : V) : 0 ≤ G.x i := dnn (G.bit i) G.hb
lemma xle (i : V) : G.x i ≤ G.d i :=
  sum_le_sum fun j _ => mul_le_of_le_one_right (G.bit i j).nn (G.hb j).le
lemma tot_id : G.tot = dotZ G.d G.heavy := G.sweep _
lemma tmin : 28*G.h ≤ G.tot := by
  rw [G.tot_id]
  unfold h dotZ
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold heavy
  split <;> simp_all
lemma tmin' (hw : 20825 ≤ ∑ i, G.d i) (hv : Fintype.card V = 750) :
    27*G.h + 575 ≤ G.tot := by
  have pt (i : V) : G.d i ≤ G.d i * G.heavy i + (27-27*G.heavy i) := by
    unfold heavy
    split <;> simp; omega
  have s := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum] at s
  simp only [sum_const, card_univ,hv,nsmul_eq_mul] at s
  rw [G.tot_id]
  unfold h dotZ
  omega
lemma xbound (hv : Fintype.card V = 750) (hw : 20825 ≤ ∑ i, G.d i) :
    G.xx ≤ 47*G.h - 14950 := by
  have l (i : V) : 27*G.x i + G.heavy i*G.x i -
      26*(27-27*G.heavy i - G.d i + G.d i*G.heavy i) ≤ G.d i * G.x i := by
    have hx := G.xle i
    have hz := G.xnn i
    unfold heavy
    split
    · simp; nlinarith
    · simp
      by_cases eq : G.d i = 27
      · rw [eq]; ring_nf; omega
      linarith only [mul_nonneg (show 0 ≤ 27-G.d i by omega) (show 0 ≤ 26-G.x i by omega)]
  have lo := sum_le_sum (s := univ) fun i _ => l i
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum, sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,← mul_sum] at lo
  simp only [sum_const,card_univ,hv,nsmul_eq_mul] at lo
  have up := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (G.pairBound hv i) (G.hb i).nn
  rw [G.transfer,show (∑ j, G.d j * dotZ (G.a j) G.heavy) =
    ∑ j, G.d j * G.x j from rfl] at up
  simp only [mul_add,sum_add_distrib,← sum_mul] at up
  have eq : ∑ i, G.heavy i * G.d i = ∑ i, G.d i * G.heavy i :=
    dsym _ _
  rw [eq] at up
  have e : ∑ i, G.x i = ∑ i, G.d i * G.heavy i := G.tot_id
  unfold xx h dotZ
  norm_num at lo
  linarith only [e,lo,up,hw]

lemma secondBound : ∑ i, G.x i * G.x i ≤ G.h * G.h + G.tot - G.h := by
  classical
  have pt (i : V) :
      G.heavy i * ∑ j, G.heavy j * G.pair i j ≤
      G.heavy i * G.h + G.d i * G.heavy i - G.heavy i := by
    have s := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (G.major i j) (G.hb j).nn
    simp only [mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,
      if_true] at s
    change (∑ j, G.heavy j * G.pair i j) ≤ G.h + G.heavy i*(G.d i-1) at s
    rcases G.hb i with hi|hi
    · simp [hi]
    rw [hi] at s ⊢
    linarith
  unfold x
  rw [G.moment]
  have s := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_sub_distrib,sum_add_distrib, ← sum_mul] at s
  rw [G.tot_id]
  exact s

def deviation (i : V) := (25 * G.x i - G.h + 50 * G.heavy i)^2
lemma dev_sum :
    ∑ i, G.deviation i =
      625 * (∑ i, G.x i * G.x i) - 50 * G.h * G.tot + 2500*G.xx +
      (Fintype.card V : ℤ)*G.h^2 - 100*G.h*G.h + 2500*G.h := by
  have pt (i : V) : G.deviation i =
      625 * (G.x i * G.x i) - 50 * G.h * G.x i + 2500*(G.heavy i*G.x i) +
      G.h^2 - 100*G.h*G.heavy i + 2500*G.heavy i := by
    unfold deviation
    rcases G.hb i with h|h <;> rw [h] <;> ring
  simp_rw [pt]
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma rigidity (hv : Fintype.card V = 750) (hw : 20825 ≤ ∑ i, G.d i) :
    G.h = 575 ∧ G.tot = 28*G.h ∧ ∑ i, G.deviation i = 0 := by
  have hx := G.xbound hv hw
  have h0 : 0 ≤ G.xx := sum_nonneg fun i _ => mul_nonneg (G.hb i).nn (G.xnn i)
  have hl : 319 ≤ G.h := by omega
  have hd := G.dev_sum
  rw [hv] at hd
  norm_num at hd
  have ht := G.tmin
  have hs := G.tmin' hw hv
  have hn : 0 ≤ ∑ i, G.deviation i := sum_nonneg fun i _ => sq_nonneg _
  have step : (∑ i, G.deviation i) + 125*(G.h-575)^2 + 6875*(G.tot-27*G.h-575)
      + (50*G.h-7500)*(G.tot-28*G.h) ≤ 0 := by
    linarith only [G.secondBound,hx,hd]
  have hp : 0 ≤ (50*G.h-7500)*(G.tot-28*G.h) :=
    mul_nonneg (by omega) (by omega)
  have sq : (G.h-575)^2 ≤ 0 := by linarith only [step,hp,hn,hs]
  have eh : G.h = 575 := by nlinarith only [sq]
  refine ⟨eh,?_,?_⟩ <;> linarith only [step,hp,hn,hs,eh,sq_nonneg (G.h-575)]

structure Tight : Prop where
  size : Fintype.card V = 750
  count : G.h = 575
  deg : ∀ i, G.d i = 27 + G.heavy i
  nh : ∀ i, G.x i = 23 - 2*G.heavy i

lemma tight_of_weight (hv : Fintype.card V = 750) (hw : 20825 ≤ ∑ i, G.d i) :
    G.Tight := by
  obtain ⟨hh,ht,hs⟩ := G.rigidity hv hw
  have z (i : V) : 0 ≤ G.d i * G.heavy i - 28 * G.heavy i := by
    unfold heavy
    split <;> simp_all
  have zs : ∑ i, (G.d i * G.heavy i - 28 * G.heavy i) = 0 := by
    rw [sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (G.tot_id.symm.trans ht)
  have u (i : V) : 0 ≤ 27 + G.heavy i - G.d i := by
    have zi := singles z i
    rw [zs] at zi
    unfold heavy at zi ⊢
    split at zi <;> simp_all; omega
  have us : ∑ i, (27 + G.heavy i - G.d i) ≤ 0 := by
    rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,hv,nsmul_eq_mul]
    change (750 : ℕ) * (27 : ℤ) + G.h - (∑ i, G.d i) ≤ 0
    omega
  refine ⟨hv,hh,fun i => ?_,fun i => ?_⟩
  · have := (singles u i).trans us
    specialize u i
    omega
  have g : ∀ j, 0 ≤ G.deviation j := fun j => sq_nonneg _
  have l := singles g i
  rw [hs] at l
  unfold deviation at l
  have sq : 25 * G.x i - G.h + 50 * G.heavy i = 0 := by nlinarith only [l]
  omega
end Graph
end SevenGap

/- The missing-pair matrix W is J + 27I − A². It has the deficient diagonal included.
Commuting A with A² gives the balance equation. Heavy neighborhoods meet each
nonempty row of W once. -/

open Finset
namespace SevenGap
namespace Graph
variable {V : Type} [Fintype V] (G : Graph V)

def highRow (i k : V) := G.a i k * G.heavy k
def both (i j : V) := dotZ (G.highRow i) (G.a j)
lemma both_sum (z : V) (g : V → ℤ) : dotZ (G.both z) g =
    ∑ k, G.highRow z k * dotZ (G.a k) g := by
  simp only [dotZ, both, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [G.sy i k, mul_assoc]
lemma both_nn (i j : V) : 0 ≤ G.both i j :=
  dnn (fun k => (G.bit i k).mul (G.hb k)) (G.bit j)
lemma both_le (i j : V) : G.both i j ≤ G.pair i j := by
  refine sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (G.bit i k).nn (G.hb k).le)
    (G.bit j k).nn
lemma both_self (i : V) : G.both i i = G.x i := by
  refine sum_congr rfl fun k _ => ?_
  change G.a i k * G.heavy k * G.a i k = _
  rw [mul_right_comm,(G.bit i k).sq]

namespace Tight
variable {G : Graph V}
lemma lightCount (t : G.Tight) (z : V) :
    dotZ (G.both z) (fun y => 1 - G.heavy y) = 7*G.x z := by
  rw [G.both_sum]
  unfold x dotZ
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [← mul_sub]
  change G.highRow z k * (G.d k - G.x k) = _
  rw [t.deg,t.nh]
  unfold highRow
  rcases G.hb k with h|h <;> rw [h] <;> ring
end Tight
variable [DecidableEq V]
def hole (i j : V) : ℤ := 1 + (if i = j then 27 else 0) - G.pair i j
lemma hsym (i j : V) : G.hole i j = G.hole j i := by
  unfold hole
  rw [G.psym]; simp only [@eq_comm V i j]
def touch (i j : V) := dotZ (G.a i) (G.hole j)
lemma touch_exp (i j : V) :
    G.touch i j = G.d i + G.a i j * 27 - dotZ (G.a i) (G.pair j) := by
  simp [touch, dotZ,hole,mul_sub,mul_add,mul_ite,sum_sub_distrib,sum_add_distrib,d]
lemma balance (i j : V) :
    G.touch i j - G.touch j i = G.d i - G.d j := by
  rw [G.touch_exp,G.touch_exp,G.commute,G.sy i j]
  ring
namespace Tight
variable {G : Graph V}
lemma own (t : G.Tight) (i : V) : G.hole i i = 1 - G.heavy i := by
  rw [hole, if_pos rfl, G.diag,t.deg]
  ring
lemma holeBit (t : G.Tight) (i j : V) : Bit (G.hole i j) := by
  by_cases h : i = j
  · subst j; rw [t.own]; exact (G.hb i).flip
  rw [hole,if_neg h,add_zero]
  exact (bit_bounds (G.pair_nn i j) (G.cap i j h)).flip
lemma holeCount (t : G.Tight) (i : V) : ∑ j, G.hole i j = 25*(1-G.heavy i) := by
  have s : dotZ (G.a i) G.d = 27*G.d i + G.x i := by
    unfold dotZ
    simp_rw [t.deg]
    simp only [mul_add,sum_add_distrib,← sum_mul]
    change G.d i * 27 + G.x i = _
    rw [t.deg,mul_comm]; ring
  unfold hole
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,t.size,nsmul_eq_mul,
    sum_ite_eq,if_pos (mem_univ _),G.pair_sum,s,t.deg,t.nh]
  norm_num
  ring
lemma highEmpty (t : G.Tight) (i : V) (hi : G.heavy i = 1) (j : V) : G.hole i j = 0 := by
  have s := singles (fun k => (t.holeBit i k).nn) j
  rw [t.holeCount i,hi] at s
  have := (t.holeBit i j).nn
  omega
lemma light (t : G.Tight) (i j : V) (h : G.hole i j = 1) : G.heavy i = 0 ∧ G.heavy j = 0 := by
  constructor
  · rcases G.hb i with e|e
    · exact e
    rw [t.highEmpty i e] at h
    contradiction
  rcases G.hb j with e|e
  · exact e
  rw [G.hsym,t.highEmpty j e] at h
  contradiction
lemma transverse (t : G.Tight) (k i : V) (hk : G.heavy k = 1) (hi : G.heavy i = 0) :
    G.touch k i = 1 := by
  have hz : G.touch i k = 0 := by simp [touch,dotZ,t.highEmpty k hk]
  have e := G.balance k i
  rw [hz,t.deg,t.deg,hk,hi] at e
  omega
lemma highCount (t : G.Tight) (z i : V) (hi : G.heavy i = 0) :
    dotZ (G.both z) (G.hole i) = G.x z := by
  rw [G.both_sum]
  refine sum_congr rfl fun k _ => ?_
  change G.highRow z k * G.touch k i = _
  unfold highRow
  rcases G.hb k with h|h
  · simp [h]
  rw [t.transverse k i h hi,mul_one]
lemma noBoth (t : G.Tight) (i z y : V) (hz : G.hole i z = 1) (hy : G.hole i y = 1) (ne : z ≠ y) :
    G.both z y = 0 := by
  have hi := (t.light i z hz).1
  have s := t.highCount z i hi
  have dg : G.both z z * G.hole i z = G.x z := by rw [G.both_self,hz,mul_one]
  have l (k : V) : 0 ≤ G.both z k * G.hole i k := mul_nonneg (G.both_nn z k) (t.holeBit i k).nn
  have e := sum_le_sum_of_subset_of_nonneg (s := {z,y}) (t := univ)
    (f := fun k => G.both z k * G.hole i k) (subset_univ _)
    (fun k _ _ => l k)
  rw [sum_insert (by simp [ne]),sum_singleton,dg,hy,mul_one] at e
  unfold dotZ at s
  have := G.both_nn z y
  omega
end Tight
end Graph
end SevenGap

/- Two nonempty rows of W coincide or have disjoint support. A difference forces
overlap at most two. A common member forces overlap at least thirteen. -/

open Finset
namespace SevenGap
namespace Graph.Tight
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}

lemma smallOverlap (t : G.Tight) (i j x : V) (hx : G.hole i x = 1) (nx : G.hole j x = 0)
    (hj : G.heavy j = 0) : dotZ (G.hole i) (G.hole j) ≤ 2 := by
  have p (y : V) : G.both x y * G.hole j y + G.hole i y * G.hole j y ≤ G.hole j y := by
    by_cases e : x = y
    · subst y; simp [nx]
    rcases t.holeBit i y with a|a
    · have l := (G.both_le x y).trans (G.cap x y e)
      rw [a,zero_mul,add_zero]
      exact mul_le_of_le_one_left (t.holeBit j y).nn l
    rw [a,t.noBoth i x y hx a e]
    simp
  have s := sum_le_sum (s := univ) fun y _ => p y
  rw [sum_add_distrib,t.holeCount,hj] at s
  change dotZ (G.both x) (G.hole j) + dotZ (G.hole i) (G.hole j) ≤ _ at s
  rw [t.highCount x j hj,t.nh,(t.light i x hx).2] at s
  omega

lemma bigOverlap (t : G.Tight) (i j z : V) (hz : G.hole i z = 1) (gz : G.hole j z = 1) :
    13 ≤ dotZ (G.hole i) (G.hole j) := by
  obtain ⟨hi,h⟩ := t.light i z hz
  have hj := (t.light j z gz).1
  have p (y : V) :
      G.both z y * (1-G.heavy y) + G.hole i y + G.hole j y ≤
      (1-G.heavy y) + G.hole i y * G.hole j y + (if z = y then 23 else 0) := by
    by_cases e : z = y
    · subst y
      rw [G.both_self,t.nh,h,hz,gz,if_pos rfl]
      decide
    rw [if_neg e, add_zero]
    rcases t.holeBit i y with a|a
    · rcases t.holeBit j y with b|b
      · rw [a,b]
        simp
        exact mul_le_of_le_one_left (G.hb y).flip.nn ((G.both_le z y).trans (G.cap z y e))
      rw [t.noBoth j z y gz b e,(t.light j y b).2,a,b]
      decide
    rw [t.noBoth i z y hz a e,(t.light i y a).2,a]
    omega
  have s := sum_le_sum (s := univ) fun y _ => p y
  simp only [sum_add_distrib, sum_ite_eq, mem_univ,if_true] at s
  have lightTotal : ∑ i, (1-G.heavy i) = 175 := by
    rw [sum_sub_distrib,sum_const,card_univ,t.size,nsmul_eq_mul]
    change (750 : ℕ) * (1 : ℤ) - G.h = 175
    rw [t.count]; decide
  rw [t.holeCount,t.holeCount,hi,hj,lightTotal] at s
  have l := t.lightCount z
  rw [t.nh,h] at l
  simp only [dotZ] at l ⊢
  linarith only [l,s]

lemma equalRows (t : G.Tight) (i j z : V) (hz : G.hole i z = 1) (gz : G.hole j z = 1) :
    G.hole i = G.hole j := by
  have lo := t.bigOverlap i j z hz gz
  funext x
  rcases t.holeBit i x with a|a <;> rcases t.holeBit j x with b|b
  · exact a.trans b.symm
  · have := t.smallOverlap j i x b a (t.light i z hz).1
    rw [dsym] at this
    omega
  · have := t.smallOverlap i j x a b (t.light j z gz).1
    omega
  exact a.trans b.symm

lemma same (t : G.Tight) (i j : V) (h : G.hole i j = 1) : G.hole i = G.hole j := by
  have hj : G.hole j j = 1 := by rw [t.own,(t.light i j h).2]; decide
  exact t.equalRows i j j h hj

lemma touchBit (t : G.Tight) (i j : V) : Bit (G.touch i j) := by
  by_cases ex : ∃ z, G.a i z = 1 ∧ G.hole j z = 1
  · obtain ⟨z,hz,gz⟩ := ex
    right
    unfold touch dotZ
    rw [sum_eq_single z]
    · rw [hz,gz,one_mul]
    · intro y _ ne
      rcases t.holeBit j y with h|h
      · rw [h,mul_zero]
      rw [h,mul_one]
      have e : G.hole z y = 1 := by rw [← t.same j z gz]; exact h
      rw [hole,if_neg (Ne.symm ne)] at e
      have l : G.a z i * G.a y i ≤ G.pair z y := dsingle (G.bit z) (G.bit y) i
      rw [G.sy z i,G.sy y i,hz,one_mul] at l
      have := (G.bit i y).nn
      omega
    simp
  left
  refine sum_eq_zero fun z _ => ?_
  rcases G.bit i z with h|h
  · rw [h,zero_mul]
  rcases t.holeBit j z with g|g
  · rw [g,mul_zero]
  exact (ex ⟨z,h,g⟩).elim

end Graph.Tight
end SevenGap

/- Represent the distinct nonempty rows by labels. Each old light vertex belongs to
exactly one label. The symmetric quotient has degree four and pair intersections
two. -/

open Finset
namespace SevenGap
variable {V C : Type} [Fintype V] [DecidableEq V] {G : Graph V}
structure Labels (G : Graph V) (C : Type) where
  t : G.Tight
  r : C → V
  low : ∀ c, G.heavy (r c) = 0
  inj : Function.Injective (fun c => G.hole (r c))
  cover : ∀ i, G.heavy i = 0 → ∃ c, G.hole (r c) = G.hole i

namespace Labels
variable (R : Labels G C)
def w (c : C) := G.hole (R.r c)
def b (c d : C) := G.touch (R.r c) (R.r d)
lemma wb (c : C) (i : V) : Bit (R.w c i) := R.t.holeBit _ _
lemma bb (c d : C) : Bit (R.b c d) := R.t.touchBit _ _
lemma bsym (c d : C) : R.b c d = R.b d c := by
  have l := G.balance (R.r c) (R.r d)
  rw [R.t.deg,R.t.deg,R.low,R.low] at l
  exact sub_eq_zero.mp (l.trans (sub_self _))
lemma wo (c d : C) (e : c ≠ d) (i : V) : R.w c i * R.w d i = 0 := by
  rcases R.wb c i with h|h
  · rw [h,zero_mul]
  rcases R.wb d i with g|g
  · rw [g,mul_zero]
  exact (e (R.inj (R.t.equalRows _ _ i h g))).elim
lemma ws (c : C) : ∑ i, R.w c i = 25 := by
  unfold w
  rw [R.t.holeCount,R.low]; decide
lemma disjoint (c d : C) (e : c ≠ d) : dotZ (R.w c) (R.w d) = 0 :=
  sum_eq_zero fun i _ => R.wo c d e i
lemma outside (c d : C) (e : c ≠ d) : R.w d (R.r c) = 0 := by
  have l := R.wo c d e (R.r c)
  have f : R.w c (R.r c) = 1 := by rw [w,R.t.own,R.low]; decide
  rwa [f,one_mul] at l

variable [Fintype C]
def member (i : V) (c : C) := R.w c i
lemma unique (i : V) : ∑ c, R.w c i = 1-G.heavy i := by
  classical
  rcases G.hb i with hi|hi
  · obtain ⟨c,hc⟩ := R.cover i hi
    have m : R.w c i = 1 := by rw [w,hc,R.t.own,hi]; decide
    rw [sum_eq_single c]
    · rw [m,hi]; decide
    · intro d _ ne
      have l := R.wo d c ne i
      rwa [m, mul_one] at l
    simp
  have z (c : C) : R.w c i = 0 := by rw [w,G.hsym,R.t.highEmpty i hi]
  simp [z,hi]

lemma seven (R : Labels G C) : Fintype.card C = 7 := by
  have l : ∑ c, ∑ i, R.w c i = ∑ i, ∑ c, R.w c i := sum_comm
  simp only [R.ws, R.unique, sum_sub_distrib,sum_const,card_univ,R.t.size,nsmul_eq_mul] at l
  have eq : ∑ i, G.heavy i = 575 := R.t.count
  rw [eq] at l
  omega

lemma fill (i j : V) : dotZ (R.member i) (R.member j) = G.hole i j := by
  have l (c : C) : R.w c i * R.w c j = R.w c i * G.hole i j := by
    rcases R.wb c i with e|e
    · rw [e,zero_mul,zero_mul]
    rw [← R.t.same (R.r c) i e]; rfl
  unfold dotZ member
  simp_rw [l]
  rw [← sum_mul, R.unique]
  rcases G.hb i with h|h
  · rw [h,sub_zero,one_mul]
  rw [R.t.highEmpty i h,mul_zero]

lemma four (c : C) : ∑ d, R.b c d = 4 := by
  change ∑ d, dotZ (G.a (R.r c)) (R.w d) = 4
  rw [dot_sum]
  simp_rw [R.unique]
  simp only [mul_sub,mul_one,sum_sub_distrib]
  change G.d (R.r c) - G.x (R.r c) = _
  rw [R.t.deg,R.t.nh,R.low]
  decide

lemma route (d : C) (i : V) :
    G.touch i (R.r d) = G.heavy i + dotZ (R.member i) (R.b d) := by
  have p (c : C) : R.w c i * R.b d c = R.w c i * G.touch (R.r d) i := by
    rcases R.wb c i with h|h
    · simp [h]
    unfold b Graph.touch
    rw [R.t.same (R.r c) i h]
  have v : dotZ (R.member i) (R.b d) = (1-G.heavy i)*G.touch (R.r d) i := by
    unfold dotZ member
    simp_rw [p]
    rw [← sum_mul,R.unique]
  rw [v]
  rcases G.hb i with h|h
  · have e := G.balance i (R.r d)
    rw [R.t.deg,R.t.deg,R.low,h] at e
    rw [h]
    linarith
  rw [R.t.transverse i _ h (R.low d),h]; ring

lemma link (i : V) (d : C) :
    dotZ (G.a i) (fun k => G.touch k (R.r d)) = G.x i +
      dotZ (fun c => G.touch i (R.r c)) (R.b d) := by
  have l : ∑ k, G.a i k * dotZ (R.member k) (R.b d) =
      dotZ (fun c => G.touch i (R.r c)) (R.b d) := by
    simp only [dotZ, Graph.touch,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    rfl
  change ∑ k, G.a i k * G.touch k (R.r d) = _
  simp_rw [R.route d]
  rw [show (∑ k, G.a i k * (G.heavy k + dotZ (R.member k) (R.b d))) =
      G.x i + ∑ k, G.a i k * dotZ (R.member k) (R.b d) by
        simp only [mul_add,sum_add_distrib]; rfl, l]

lemma two (c d : C) (e : c ≠ d) : dotZ (R.b c) (R.b d) = 2 := by
  have l := R.link (R.r c) d
  change (∑ i, G.a (R.r c) i * dotZ (G.a i) (R.w d)) =
      G.x (R.r c) + dotZ (R.b c) (R.b d) at l
  rw [G.transfer, R.t.nh,R.low] at l
  have p (y : V) : R.w d y * dotZ (G.a y) (G.a (R.r c)) = R.w d y := by
    rcases R.wb d y with h|h
    · rw [h,zero_mul]
    have ne : R.r c ≠ y := by
      intro hy; subst y; rw [R.outside c d e] at h; contradiction
    have o := R.wo c d e y
    rw [h,mul_one] at o
    change G.hole (R.r c) y = 0 at o
    rw [Graph.hole,if_neg ne] at o
    rw [h,one_mul,dsym]
    change G.pair (R.r c) y = 1
    omega
  simp_rw [p] at l
  rw [R.ws] at l
  omega
end Labels
end SevenGap

/- Insert a vertex for each label. The complement of the quotient supplies a symmetric
Fano block. The full incidence has degree 28 and pair intersections one. -/

open Finset
namespace SevenGap

def asPlane {U : Type} [Fintype U] (q : ℤ) (m : U → U → ℤ)
    (bin : ∀ i j, Bit (m i j)) (sym : ∀ i j, m i j = m j i)
    (degree : ∀ i, ∑ j, m i j = q+1)
    (meet : ∀ i j, i ≠ j → dotZ (m i) (m j) = 1) : Plane U q where
  a := m
  bit := bin
  sy := sym
  cap i j hij := (meet i j hij).le
  reg := degree
  hit := meet

namespace Labels
variable {V C : Type} [Fintype V] [DecidableEq V] {G : Graph V}
variable (R : Labels G C)
def block (c d : C) := 1-R.b c d
lemma blockBit (c d : C) : Bit (R.block c d) := (R.bb c d).flip
lemma blockSym (c d : C) : R.block c d = R.block d c := by rw [block,R.bsym,block]

def full : V ⊕ C → V ⊕ C → ℤ
  | .inl i, .inl j => G.a i j
  | .inl i, .inr c => R.w c i
  | .inr c, .inl i => R.w c i
  | .inr c, .inr d => R.block c d

lemma fullBit (i j : V ⊕ C) : Bit (R.full i j) := by
  cases i <;> cases j
  · exact G.bit _ _
  · exact R.wb _ _
  · exact R.wb _ _
  exact R.blockBit _ _
lemma fullSym (i j : V ⊕ C) : R.full i j = R.full j i := by
  cases i <;> cases j
  · exact G.sy _ _
  · rfl
  · rfl
  exact R.blockSym _ _

variable [Fintype C]
lemma blockDegree (c : C) : ∑ d, R.block c d = 2+1 := by
  unfold block
  rw [sum_sub_distrib,sum_const,card_univ,R.seven,nsmul_eq_mul,R.four]
  decide
lemma blockMeet (c d : C) (e : c ≠ d) : dotZ (R.block c) (R.block d) = 1 := by
  have p (k : C) : R.block c k * R.block d k =
      1 - R.b c k - R.b d k + R.b c k * R.b d k := by unfold block; ring
  unfold dotZ
  simp_rw [p]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,R.four,R.four,sum_const,
    card_univ,R.seven,nsmul_eq_mul]
  have h := R.two c d e
  unfold dotZ at h
  rw [h]
  decide
def fano : Plane C 2 := asPlane 2 R.block R.blockBit R.blockSym R.blockDegree R.blockMeet

lemma fullDegree (i : V ⊕ C) : ∑ j, R.full i j = 27+1 := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl x =>
    change G.d x + (∑ c, R.w c x) = _
    rw [R.unique,R.t.deg]; ring
  | inr c =>
    change (∑ i, R.w c i) + (∑ d, R.block c d) = _
    rw [R.ws,R.blockDegree]; decide

lemma mixed (i : V) (d : C) :
    dotZ (R.full (.inl i)) (R.full (.inr d)) = 1 := by
  unfold dotZ
  rw [Fintype.sum_sum_type]
  change G.touch i (R.r d) + (∑ c, R.w c i * (1-R.b d c)) = _
  simp only [mul_sub, mul_one,sum_sub_distrib]
  rw [R.unique,R.route]
  change G.heavy i + dotZ (R.member i) (R.b d) +
    (1-G.heavy i - dotZ (R.member i) (R.b d)) = _
  ring

lemma fullMeet (i j : V ⊕ C) (e : i ≠ j) : dotZ (R.full i) (R.full j) = 1 := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have ne : x ≠ y := fun h => e (congrArg Sum.inl h)
      unfold dotZ
      rw [Fintype.sum_sum_type]
      change G.pair x y + dotZ (R.member x) (R.member y) = _
      rw [R.fill,Graph.hole,if_neg ne]
      ring
    | inr d => exact R.mixed x d
  | inr c =>
    cases j with
    | inl y => rw [dsym]; exact R.mixed y c
    | inr d =>
      have ne : c ≠ d := fun h => e (congrArg Sum.inr h)
      unfold dotZ
      rw [Fintype.sum_sum_type]
      change dotZ (R.w c) (R.w d) + dotZ (R.block c) (R.block d) = _
      rw [R.disjoint c d ne,R.blockMeet c d ne,zero_add]

def completion : Plane (V ⊕ C) 27 :=
  asPlane 27 R.full R.fullBit R.fullSym R.fullDegree R.fullMeet

lemma impossible (R : Labels G C) : False := by
  obtain ⟨c,hc⟩ := R.fano.small R.seven
  have hf : Fintype.card (V ⊕ C) = 757 := by
    rw [Fintype.card_sum,R.seven,R.t.size]
  have l := R.completion.large hf (.inr c)
  unfold Plane.near dotZ at l
  rw [Fintype.sum_sum_type] at l
  have z : 0 ≤ ∑ i, R.completion.a (.inr c) (.inl i) * R.completion.loops (.inl i) :=
    sum_nonneg fun i _ => ((R.completion.bit _ _).mul (R.completion.bit _ _)).nn
  exact (not_lt.mpr ((le_add_of_nonneg_left z).trans l)) hc
end Labels

lemma symmetricBound {V : Type} [Fintype V] (G : Graph V) (hv : Fintype.card V = 750) :
    ∑ i, G.d i < 20825 := by
  classical
  by_contra! hw
  have t := G.tight_of_weight hv hw
  let L := {i : V // G.heavy i = 0}
  let f : L → V → ℤ := fun i => G.hole i.val
  let C := Set.range f
  let _ : Fintype C := Fintype.ofSurjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective
  let s : C → L := fun c => Classical.choose c.property
  have hs (c : C) : f (s c) = c.val := Classical.choose_spec c.property
  let r : C → V := fun c => (s c).val
  have hr (c : C) : G.hole (r c) = c.val := hs c
  have inj : Function.Injective (fun c => G.hole (r c)) := by
    intro c d h
    exact Subtype.ext ((hr c).symm.trans (h.trans (hr d)))
  have cover (i : V) (hi : G.heavy i = 0) : ∃ c, G.hole (r c) = G.hole i := by
    let x : L := ⟨i,hi⟩
    exact ⟨⟨f x, x, rfl⟩,hr _⟩
  let R : Labels G C := ⟨t,r,fun c => (s c).property,inj,cover⟩
  exact R.impossible
end SevenGap

/- Pass to and from the precise Boolean matrix convention. Deleting seven rows and
columns counts their shared entries just once. -/

open Finset OMA.S_oeis_a072567
namespace SevenGap
variable {n : ℕ}
lemma weight_eq (B : Matrix (Fin n) (Fin n) Bool) :
    (numberOfOnes B : ℤ) = ∑ i, ∑ j, if B i j = true then (1 : ℤ) else 0 := by
  unfold numberOfOnes
  rw [← sum_boole, Fintype.sum_prod_type]

lemma upper (B : Matrix (Fin 750) (Fin 750) Bool) (s : B.IsSymm) (rf : rectangleFree B) :
    numberOfOnes B < 20825 := by
  let a := fun i j => if B i j = true then (1 : ℤ) else 0
  have bit (i j) : Bit (a i j) := by unfold a; split <;> simp [Bit]
  have sym (i j) : a i j = a j i := by unfold a; rw [s.apply]
  have cap (i k) (ne : i ≠ k) : dotZ (a i) (a k) ≤ 1 := by
    have l : (univ.filter fun j => B i j = true ∧ B k j = true).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro j hj u hu
      obtain ⟨hij,hkj⟩ := (mem_filter.mp hj).2
      obtain ⟨hiu,hku⟩ := (mem_filter.mp hu).2
      exact by_contra fun e => rf i k j u ne e ⟨hij,hiu,hkj,hku⟩
    have h (j) : a i j * a k j =
        if B i j = true ∧ B k j = true then (1 : ℤ) else 0 := by
      unfold a
      cases B i j <;> cases B k j <;> decide
    unfold dotZ
    simp_rw [h]
    rw [sum_boole]
    exact_mod_cast l
  let G : Graph (Fin 750) := ⟨a,bit,sym,cap⟩
  have bound := symmetricBound G (Fintype.card_fin _)
  have l : (numberOfOnes B : ℤ) < 20825 := by rw [weight_eq]; exact bound
  omega

def Sparse {P L : Type} (a : P → L → ℤ) : Prop :=
  ∀ i k j u, i ≠ k → a i j = 1 → a i u = 1 → a k j = 1 → a k u = 1 → j = u

lemma toBoard {P L : Type} [Fintype P] [Fintype L] (a : P → L → ℤ)
    (p : Fintype.card P = 750) (l : Fintype.card L = 750)
    (bit : ∀ i j, Bit (a i j)) (sp : Sparse a)
    (sum : 20825 ≤ ∑ i, ∑ j, a i j) :
    ∃ B : Matrix (Fin 750) (Fin 750) Bool, rectangleFree B ∧ 20825 ≤ numberOfOnes B := by
  let e := Fintype.equivOfCardEq (p.trans (Fintype.card_fin 750).symm)
  let f := Fintype.equivOfCardEq (l.trans (Fintype.card_fin 750).symm)
  let B : Matrix (Fin 750) (Fin 750) Bool := Matrix.of fun i j =>
    decide (a (e.symm i) (f.symm j) = 1)
  have h (i j) : B i j = true ↔ a (e.symm i) (f.symm j) = 1 := by simp [B]
  refine ⟨B,?_,?_⟩
  · intro i k j u ne nu
    rintro ⟨ij,iu,kj,ku⟩
    exact nu (f.symm.injective (sp _ _ _ _ (e.symm.injective.ne ne)
      ((h _ _).mp ij) ((h _ _).mp iu) ((h _ _).mp kj) ((h _ _).mp ku)))
  have val (i j) : (if B i j = true then (1 : ℤ) else 0) = a (e.symm i) (f.symm j) := by
    simp only [h]
    rcases bit (e.symm i) (f.symm j) with b|b <;> rw [b] <;> decide
  have w : (numberOfOnes B : ℤ) = ∑ i, ∑ j, a i j := by
    rw [weight_eq]
    simp_rw [val]
    exact Fintype.sum_equiv e.symm _ _ fun i => Fintype.sum_equiv f.symm _ _ fun _ => rfl
  omega

lemma deleteSeven {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (a : P → L → ℤ) (p : Fintype.card P = 757) (l : Fintype.card L = 757)
    (bit : ∀ i j, Bit (a i j)) (sp : Sparse a)
    (row : ∀ i, ∑ j, a i j = 28) (col : ∀ j, ∑ i, a i j = 28)
    (r : Finset P) (c : Finset L) (pr : r.card = 7) (lc : c.card = 7)
    (inc : ∀ j ∈ c, 3 ≤ ∑ i ∈ r, a i j) :
    ∃ B : Matrix (Fin 750) (Fin 750) Bool, rectangleFree B ∧ 20825 ≤ numberOfOnes B := by
  let s := univ \ r
  let t := univ \ c
  have h : s.card = 750 := by simp [s,card_sdiff_of_subset,pr,p]
  have k : t.card = 750 := by simp [t,card_sdiff_of_subset,lc,l]
  let b := fun (i : ↥s) (j : ↥t) => a i.val j.val
  apply toBoard b ((Fintype.card_coe _).trans h) ((Fintype.card_coe _).trans k)
    (fun i j => bit _ _)
  · intro i u j v ne ij iv uj uv
    exact Subtype.ext (sp _ _ _ _ (fun e => ne (Subtype.ext e)) ij iv uj uv)
  have co (j : L) (hj : j ∈ c) : ∑ i ∈ s, a i j ≤ 25 := by
    have e := sum_sdiff (f := fun i => a i j) (subset_univ r)
    rw [col] at e
    have g := inc j hj
    unfold s
    omega
  have cap := sum_le_sum co
  rw [sum_const,lc,nsmul_eq_mul,sum_comm] at cap
  have del (i : P) : ∑ j ∈ t, a i j = 28 - ∑ j ∈ c, a i j := by
    have e := sum_sdiff (f := a i) (subset_univ c)
    rw [row] at e
    exact eq_sub_of_add_eq e
  unfold b
  simp only [sum_coe_sort]
  rw [sum_coe_sort s (fun i => ∑ j ∈ t, a i j)]
  simp_rw [del]
  rw [sum_sub_distrib,sum_const,h,nsmul_eq_mul]
  omega
end SevenGap

/- The two copies of K² describe affine points and ordinary lines. Use the remaining
slots for directions, verticals and the line at infinity. -/

open Finset
namespace SevenGap
namespace Chart
variable {K : Type} [Field K] [DecidableEq K]
abbrev Place (K : Type) := (K × K) ⊕ Option K
def mark (f : K → K → K) : Place K → Place K → ℤ
  | .inl (x,y), .inl (m,b) => if y = f m x + b then 1 else 0
  | .inl (x,_), .inr (some t) => if x = t then 1 else 0
  | .inl _, .inr none => 0
  | .inr u, .inl (m,_) => if u = some m then 1 else 0
  | .inr u, .inr (some _) => if u = none then 1 else 0
  | .inr _, .inr none => 1

variable (f : K → K → K)
lemma bin (i j : Place K) : Bit (mark f i j) := by
  rcases i with ⟨x,y⟩|u <;> rcases j with ⟨m,b⟩|(_|t) <;>
    simp only [mark] <;> first | split <;> simp [Bit] | simp [Bit]

section
variable [Fintype K]
lemma row (hk : Fintype.card K = 27) (i : Place K) :
    ∑ j, mark f i j = 28 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option]
  rcases i with ⟨x,y⟩|(_|m)
  · have h (m b : K) : (y = f m x + b) ↔ b = y - f m x := by
      rw [eq_sub_iff_add_eq, add_comm, eq_comm]
    simp [mark,h,hk]
  · simp [mark, hk]
  simp [mark, hk]

lemma col (hk : Fintype.card K = 27) (j : Place K) :
    ∑ i, mark f i j = 28 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option]
  rcases j with ⟨m,b⟩|(_|x) <;> simp [mark,hk]

end

def atDir (x y : K) : Option K → Place K
  | none => .inr (some x)
  | some m => .inl (m,y - f m x)

lemma finiteDir (x y : K) (u : Option K) (l : Place K)
    (p : mark f (.inl (x,y)) l = 1) (q : mark f (.inr u) l = 1) :
    l = atDir f x y u := by
  rcases l with ⟨m,b⟩|(_|t)
  · simp [mark] at p q
    subst u y
    simp [atDir]
  · simp [mark] at p
  simp [mark] at p q
  subst u t
  rfl

lemma infinite (u v : Option K) (l : Place K) (ne : u ≠ v)
    (p : mark f (.inr u) l = 1) (q : mark f (.inr v) l = 1) : l = .inr none := by
  rcases l with ⟨m,b⟩|(_|t)
  · simp [mark] at p q
    exact (ne (p.trans q.symm)).elim
  · rfl
  simp [mark] at p q
  exact (ne (p.trans q.symm)).elim

lemma vertical (x y v : K) (l : Place K) (ne : y ≠ v)
    (p : mark f (.inl (x,y)) l = 1) (q : mark f (.inl (x,v)) l = 1) :
    l = .inr (some x) := by
  rcases l with ⟨m,b⟩|(_|t)
  · simp [mark] at p q
    exact (ne (p.trans q.symm)).elim
  · simp [mark] at p
  simp [mark] at p
  rw [p]

lemma ordinary (x y u v : K) (l : Place K) (ne : x ≠ u)
    (p : mark f (.inl (x,y)) l = 1) (q : mark f (.inl (u,v)) l = 1) :
    ∃ m b, l = .inl (m,b) ∧ y = f m x + b ∧ v = f m u + b := by
  rcases l with ⟨m,b⟩|(_|t)
  · simp [mark] at p q
    exact ⟨m,b,rfl,p,q⟩
  · simp [mark] at p
  simp [mark] at p q
  exact (ne (p.trans q.symm)).elim

lemma sparse (add : ∀ m x u, f m x - f m u = f m (x-u))
    (uniq : ∀ h : K, h ≠ 0 → Function.Injective (fun m => f m h)) :
    Sparse (mark f) := by
  intro i k j l ne ij il kj kl
  rcases i with ⟨x,y⟩|s <;> rcases k with ⟨u,v⟩|t
  · by_cases e : x = u
    · subst u
      have h : y ≠ v := fun g => ne (by rw [g])
      exact (vertical f x y v j h ij kj).trans (vertical f x y v l h il kl).symm
    obtain ⟨m,b,rfl,p,q⟩ := ordinary f x y u v j e ij kj
    obtain ⟨n,c,rfl,r,w⟩ := ordinary f x y u v l e il kl
    have eq : f m (x-u) = f n (x-u) := by
      rw [← add, ← add]
      linear_combination -p + q + r - w
    have mn := uniq _ (sub_ne_zero.mpr e) eq
    subst n
    have bc := add_left_cancel (p.symm.trans r)
    rw [bc]
  · exact (finiteDir f x y t j ij kj).trans (finiteDir f x y t l il kl).symm
  · exact (finiteDir f u v s j kj ij).trans (finiteDir f u v s l kl il).symm
  have h : s ≠ t := fun g => ne (by rw [g])
  exact (infinite f s t j h ij kj).trans (infinite f s t l h il kl).symm
end Chart
end SevenGap

/- The twist preserves slope separation since h^26 = 1 for nonzero h. To obtain a root
of z³ = z + 1, apply the operator x ↦ x³ − x at most twice to an element outside the
prime field. -/

open Finset
namespace SevenGap
namespace Chart
variable {K : Type} [Field K] [DecidableEq K]

def twist (m x : K) := if m^13 = 1 then m*x else m*x^3

lemma tzero (m : K) : twist m 0 = 0 := by unfold twist; split <;> simp
lemma tone (m : K) : twist m 1 = m := by unfold twist; split <;> simp

lemma direction [Fintype K] (hk : Fintype.card K = 27) (x : K) (hx : x ≠ 0) :
    Function.Injective (fun m => twist m x) := by
  have h26 : x^26 = 1 := by
    have e := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hk] at e
    exact e
  have mixed (m n : K) (hm : m^13 = 1) (hn : n^13 ≠ 1) (e : m*x = n*x^3) : False := by
    have a : m = n*x^2 := mul_right_cancel₀ hx (e.trans (by ring))
    rw [a,mul_pow,← pow_mul,show 2*13 = 26 by decide,h26,mul_one] at hm
    exact hn hm
  intro m n h
  change twist m x = twist n x at h
  unfold twist at h
  split at h <;> split at h
  · exact mul_right_cancel₀ hx h
  · exact (mixed m n (by assumption) (by assumption) h).elim
  · exact (mixed n m (by assumption) (by assumption) h.symm).elim
  exact mul_right_cancel₀ (pow_ne_zero 3 hx) h

lemma roots {K : Type} [Field K] (x : K) (h : x^3 = x) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have e : x*((x-1)*(x+1)) = 0 := by linear_combination h
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at e
  exact e

variable [CharP K 3]
lemma tsub (m x y : K) : twist m x - twist m y = twist m (x-y) := by
  unfold twist
  split
  · ring
  rw [sub_pow_char, mul_sub]

lemma charThree {K : Type} [Field K] [CharP K 3] : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3

lemma existsZ [Fintype K] (hk : Fintype.card K = 27) : ∃ z : K, z^3 = z+1 := by
  have ex : ∃ x : K, x^3 ≠ x := by
    by_contra! h
    have sub : (univ : Finset K) ⊆ {0,1,-1} := by
      intro x _
      simpa using roots x (h x)
    have a := card_le_card sub
    rw [card_univ,hk] at a
    have b := card_insert_le (0 : K) ({1,-1} : Finset K)
    have c := card_insert_le (1 : K) ({-1} : Finset K)
    rw [card_singleton] at c
    omega
  have make (x : K) (h : x^3-x ≠ 0) (fix : (x^3-x)^3 = x^3-x) :
      ∃ z : K, z^3 = z+1 := by
    rcases roots _ fix with u|u|u
    · contradiction
    · exact ⟨x,by linear_combination u⟩
    exact ⟨-x,by linear_combination -u⟩
  obtain ⟨x,hx⟩ := ex
  by_cases f : (x^3-x)^3 = x^3-x
  · exact make x (sub_ne_zero.mpr hx) f
  apply make (x^3-x) (sub_ne_zero.mpr f)
  have p : x^27 = x := by simpa [hk] using FiniteField.pow_card x
  simp only [sub_pow_char]
  linear_combination p + (x^3-x^9) * (charThree (K := K))

lemma zData {K : Type} [Field K] [CharP K 3] {z : K} (hz : z^3 = z+1) :
    z^13 = 1 ∧ (z^2-1)^13 = 1 ∧ (1+z)^13 = 1 ∧ (z^2+z-1)^13 ≠ 1 := by
  have char := charThree (K := K)
  have p : z^9 = z-1 := by
    rw [show 9 = 3*3 by decide,pow_mul,hz,add_pow_char,hz,one_pow]
    linear_combination char
  have d : z^2-1 = z^12 := by
    rw [show 12 = 9+3 by decide,pow_add,p,hz]; ring
  have s : z^13 = 1 := by
    rw [pow_succ,← d]
    linear_combination hz
  have e : z^2+z-1 = -(z^7) := by
    rw [show 7 = 3*2+1 by decide,pow_add,pow_one,pow_mul,hz]
    linear_combination hz + (z^2+z)*char
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [d,← pow_mul, Nat.mul_comm, pow_mul,s,one_pow]
  · rw [add_comm,← hz,← pow_mul, Nat.mul_comm,pow_mul,s,one_pow]
  rw [e,neg_pow,← pow_mul,Nat.mul_comm 7 13,pow_mul,s,one_pow,mul_one]
  intro g
  have no : (1 : K) = 0 := by
    norm_num at g
    linear_combination char + g
  exact one_ne_zero no

lemma atT {z : K} (hz : z^3 = z+1) :
    twist 1 (z^2+1) = z^2+1 ∧
    twist (z^2-1) (z^2+1) = z^2+z-1 ∧
    twist (1+z) (z^2+1) + -z = z^2+z-1 ∧
    twist (z^2+z-1) (z^2+1) + -z = z^2+1 := by
  obtain ⟨_,d,b,e⟩ := zData hz
  have char := charThree (K := K)
  have t : (z^2+1)^3 = z^2-z-1 := by
    rw [add_pow_char,← pow_mul,Nat.mul_comm 2 3,pow_mul,hz,one_pow]
    linear_combination (z+1)*char
  unfold twist
  rw [one_pow,if_pos rfl,if_pos d,if_pos b,if_neg e,t]
  refine ⟨one_mul _, ?_, ?_, ?_⟩
  · linear_combination z*hz
  · linear_combination hz + char
  linear_combination z*hz - z^2*char
end Chart
end SevenGap

/- The six affine points lie on three verticals, each with the same deleted direction.
The other four deleted lines pass through triples of the affine points. -/

open Finset OMA.S_oeis_a072567
namespace SevenGap.Chart
variable {K : Type} [Field K] [DecidableEq K]

def points (t a d e : K) : Finset (Place K) :=
  {.inr none,.inl (0,0),.inl (0,a),.inl (1,1),.inl (1,d),.inl (t,t),.inl (t,e)}
def lines (t a d u e : K) : Finset (Place K) :=
  {.inr (some 0),.inr (some 1),.inr (some t),.inl (1,0),.inl (d,0),.inl (u,a),.inl (e,a)}

lemma geometry (t a d u e : K) (ht : 0 ≠ t) (gt : 1 ≠ t) (ha : 0 ≠ a)
    (hd : 1 ≠ d) (he : t ≠ e) (hu : u ≠ e) :
    (points t a d e).card = 7 ∧ (lines t a d u e).card = 7 := by
  constructor <;>
    simp (disch := simp [ht,gt,ha,hd,he,hu]) only
      [points,lines,card_insert_of_notMem,card_singleton]

lemma minor (t a d u e : K) (ht : 0 ≠ t) (gt : 1 ≠ t) (ha : 0 ≠ a)
    (hd : 1 ≠ d) (he : t ≠ e) (hu : u+a = 1) (gu : e+a = d)
    (h₁ : twist 1 t = t) (h₂ : twist d t = e) (h₃ : twist u t + a = e)
    (h₄ : twist e t + a = t) (j : Place K) (hj : j ∈ lines t a d u e) :
    3 ≤ ∑ i ∈ points t a d e, mark twist i j := by
  simp (disch := simp [ht,gt,ha,hd,he]) only [points,sum_insert,sum_singleton]
  simp only [lines,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [mark,tzero,tone,h₁,h₂,h₃,h₄,hu,gu,ht,gt,ha,hd,he,
      Ne.symm ht,Ne.symm gt,Ne.symm ha,Ne.symm hd,Ne.symm he]

lemma distinct {K : Type} [Field K] [CharP K 3] {z : K} (hz : z^3 = z+1) :
    0 ≠ z^2+1 ∧ 1 ≠ z^2+1 ∧ 0 ≠ -z ∧ 1 ≠ z^2-1 ∧
    z^2+1 ≠ z^2+z-1 ∧ 1+z ≠ z^2+z-1 := by
  have char := charThree (K := K)
  have nz : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have one : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
  have neg : z ≠ -1 := by intro h; rw [h] at hz; norm_num at hz
  have ht : 0 ≠ z^2+1 := by
    intro e
    apply one
    linear_combination z*char + hz + z*e
  have hd : 1 ≠ z^2-1 := by
    intro e
    apply ht
    linear_combination e - char
  refine ⟨ht,?_,?_,hd,?_,?_⟩
  · intro e
    apply pow_ne_zero 2 nz
    linear_combination -e
  · simpa [eq_comm] using nz
  · intro e
    apply neg
    linear_combination -e + char
  intro e
  apply hd
  linear_combination e

lemma build [Fintype K] [CharP K 3] (hk : Fintype.card K = 27) :
    ∃ B : Matrix (Fin 750) (Fin 750) Bool, rectangleFree B ∧ 20825 ≤ numberOfOnes B := by
  obtain ⟨z,hz⟩ := existsZ hk
  obtain ⟨ht,gt,ha,hd,he,hu⟩ := distinct hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := atT hz
  obtain ⟨p,l⟩ := geometry _ _ _ _ _ ht gt ha hd he hu
  have cnt : Fintype.card (Place K) = 757 := by simp [Place,hk]
  exact deleteSeven (mark twist) cnt cnt (bin _) (sparse twist tsub (direction hk))
    (row _ hk) (col _ hk) _ _ p l
    (minor _ _ _ (1+z) _ ht gt ha hd he (by ring) (by ring) h₁ h₂ h₃ h₄)

lemma lower :
    ∃ B : Matrix (Fin 750) (Fin 750) Bool, rectangleFree B ∧ 20825 ≤ numberOfOnes B := by
  classical
  let _ := Fintype.ofFinite (GaloisField 3 3)
  have hk : Fintype.card (GaloisField 3 3) = 27 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
    decide
  exact build hk
end SevenGap.Chart

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072567.main) := by
  intro h
  obtain ⟨B,s,rf,optimal⟩ := h 750 (by decide)
  obtain ⟨A,ha,w⟩ := SevenGap.Chart.lower
  exact (SevenGap.upper B s rf).not_ge (w.trans (optimal A ha))
