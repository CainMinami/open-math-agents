import FormalConjectures.OpenQuantumProblems.«13»
import Mathlib

/-!
A finite arithmetic formula for the number of mutually unbiased bases in dimension ten

The answer is three plus eight bits. For k from 4 through 11, form the integer
expression `loss k` in 200k variables. Write B for `height`, F = 2B + 2 and
M = 1 + F times `budget`. The bit is one if some point with coordinates j/M - 1,
0 ≤ j ≤ 2M, gives loss strictly less than 1/F. All comparisons are rational.
The sizes make numerical evaluation impractical. No numerical claim about the
eight individual bits is made here.

The important issue is why a single prescribed finite mesh suffices. The low
sublevel set lies strictly inside the larger cube of radius two. Adding an
even-power perturbation gives critical equations with simple leading monomials.
A determinant eliminates the coordinates. Its top coefficient in the perturbation
parameter is a nonzero integer polynomial vanishing at the small minimum.
A bound on its coefficients gives a gap above zero, even if zero is a multiple
root. A Lipschitz estimate then proves the converse by rounding a zero.

The count starts with an explicit tensor construction. A rank argument bounds
the number by eleven, and deleting one basis proves the prefix property.
The proof library for OpenQuantumProblem13, dimension fourteen
(lefttosolve2/open-math-agents, 4e22514fa8a36b80b18b5a6c73676a2fc1311590),
suggested the polynomial test and the prefix invariant. The triple is credited below.
-/

namespace Ten
open Polynomial Filter Topology
open scoped BigOperators

/- A small positive number cannot be a root of an integer polynomial of
   bounded height. The constant term may be zero, so strip powers of X. -/
noncomputable section
abbrev valAt (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
abbrev atPair (t x : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (valAt x) t

lemma horner (p : ℤ[X]) (x : ℝ) :
    valAt x p = valAt x p.divX * x + (p.coeff 0 : ℝ) := by
  simpa only [map_add, map_mul, valAt, coe_eval₂RingHom, eval₂_X, eval₂_C, Int.coe_castRingHom] using (congrArg (valAt x) (divX_mul_X_add p)).symm

lemma small (p : ℤ[X]) {B : ℕ} {x : ℝ}
    (hc : ∀ i, |p.coeff i| ≤ (B : ℤ)) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |valAt x p| ≤ 2 * B := by
  by_cases hp : p = 0
  · simp [hp]
  have ih := small p.divX (B := B) (fun i => by rw [coeff_divX]; exact hc _) hx hx'
  have h0 : |(p.coeff 0 : ℝ)| ≤ B := by exact_mod_cast hc 0
  rw [horner]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx]
  nlinarith [mul_le_mul ih hx' hx (by positivity : (0 : ℝ) ≤ 2 * B)]
termination_by p.degree
decreasing_by exact degree_divX_lt hp

lemma rootGap (p : ℤ[X]) {B : ℕ} {x : ℝ} (hp : p ≠ 0)
    (hc : ∀ i, |p.coeff i| ≤ (B : ℤ)) (hx : 0 < x)
    (hs : x * (2 * (B : ℝ) + 2) < 1) (hr : valAt x p = 0) : False := by
  rw [horner] at hr
  by_cases h0 : p.coeff 0 = 0
  · have hn : p.divX ≠ 0 := by
      intro h
      apply hp
      simpa [h, h0] using (divX_mul_X_add p).symm
    apply rootGap p.divX (B := B) hn (fun i => by rw [coeff_divX]; exact hc _) hx hs
    simp only [h0, Int.cast_zero, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_right hx.ne'
  have hk : (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := by
    exact_mod_cast (show 1 ≤ |p.coeff 0| from Int.add_one_le_iff.mpr (abs_pos.mpr h0))
  have ht := small p.divX (B := B) (fun i => by rw [coeff_divX]; exact hc _) hx.le
    (show x ≤ 1/2 by nlinarith [show (0:ℝ) ≤ x * B by positivity])
  rw [show (p.coeff 0 : ℝ) = -(valAt x p.divX * x) by linarith, abs_neg, abs_mul,
    abs_of_pos hx] at hk
  nlinarith
termination_by p.degree
decreasing_by exact degree_divX_lt hp

lemma leadingRoot (P : ℤ[X][X]) {u : ℝ → ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hz : ∀ᶠ t in atTop, atPair t (u t) P = 0) :
    valAt x P.leadingCoeff = 0 := by
  let n := P.natDegree
  have term (i : ℕ) (hi : i ∈ Finset.range n) :
      Tendsto (fun t => valAt (u t) (P.coeff i) * (t⁻¹) ^ (n-i)) atTop (𝓝 0) := by
    have hc : Continuous (fun z => valAt z (P.coeff i)) := by
      simp only [valAt, coe_eval₂RingHom, eval₂_eq_sum_range]
      fun_prop
    have h := (hc.continuousAt.tendsto.comp hu).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (n-i))
    simpa [Function.comp_def, zero_pow (show n - i ≠ 0 by
      have := Finset.mem_range.mp hi; omega)] using h
  have lc : Continuous (fun z => valAt z (P.coeff n)) := by
    simp only [valAt, coe_eval₂RingHom, eval₂_eq_sum_range]
    fun_prop
  have h := (tendsto_finsetSum (Finset.range n) term).add (lc.continuousAt.tendsto.comp hu)
  have he : ∀ᶠ t : ℝ in atTop,
      (∑ i ∈ Finset.range n, valAt (u t) (P.coeff i) * (t⁻¹) ^ (n-i)) +
        valAt (u t) (P.coeff n) = 0 := by
    filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with t ht hpos
    rw [show atPair t (u t) P = ∑ i ∈ Finset.range (n+1),
      valAt (u t) (P.coeff i) * t ^ i from eval₂_eq_sum_range _ _, Finset.sum_range_succ] at ht
    apply mul_right_cancel₀ (pow_ne_zero n hpos.ne')
    rw [zero_mul, add_mul, Finset.sum_mul, ← ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, inv_pow, mul_comm _ (t ^ n), ← pow_sub₀ _ hpos.ne' (Nat.sub_le n i)]
    rw [Nat.sub_sub_self (Finset.mem_range.mp hi).le]
  have z := tendsto_nhds_unique (h.congr' (show _ =ᶠ[atTop] fun _ => (0 : ℝ) from he)) tendsto_const_nhds
  simpa [n, Function.comp_def, coeff_natDegree] using z

/- Coefficient control for a pencil Y(I + T A) - B. Only Laurent-free
   polynomials occur. At T = 0 the determinant is a characteristic polynomial. -/
def Bdd (K : ℕ) (p : ℤ[X][X]) := ∀ i j, |(p.coeff i).coeff j| ≤ (K : ℤ)

lemma Bdd.add {K L : ℕ} {p q : ℤ[X][X]} (hp : Bdd K p) (hq : Bdd L q) :
    Bdd (K + L) (p + q) := by
  intro i j
  rw [coeff_add, coeff_add, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hp i j) (hq i j))

lemma Bdd.neg {K : ℕ} {p : ℤ[X][X]} (hp : Bdd K p) : Bdd K (-p) := by
  intro i j
  rw [coeff_neg, coeff_neg, abs_neg]
  exact hp i j

lemma Bdd.scale {K L : ℕ} {p : ℤ[X][X]} (hp : Bdd K p) {z : ℤ} (hz : |z| ≤ (L : ℤ)) :
    Bdd (L*K) (C (C z) * p) := by
  intro i j
  rw [coeff_C_mul, coeff_C_mul, abs_mul, Nat.cast_mul]
  exact mul_le_mul hz (hp i j) (abs_nonneg _) (by positivity)

lemma Bdd.y {K : ℕ} {p : ℤ[X][X]} (hp : Bdd K p) : Bdd K (C X * p) := by
  intro i j
  rw [coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul]; exact hp i j

lemma Bdd.t {K : ℕ} {p : ℤ[X][X]} (hp : Bdd K p) : Bdd K (X * p) := by
  intro i j
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul]; exact hp i j

lemma sumBdd {ι : Type} (s : Finset ι) (f : ι → ℤ[X][X]) {K : ℕ}
    (h : ∀ i, Bdd K (f i)) : Bdd (s.card * K) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a).add ih

variable {J : Type} [DecidableEq J]

def pencil (A B : Matrix J J ℤ) : Matrix J J ℤ[X][X] :=
  Matrix.of fun i j => ((if i = j then C X else 0) + -C (C (B i j))) +
    X * (C X * C (C (A i j)))

set_option maxHeartbeats 1000000 in
lemma stepBdd {W K : ℕ} {A B : Matrix J J ℤ}
    (ha : ∀ i j, |A i j| ≤ (W : ℤ)) (hb : ∀ i j, |B i j| ≤ (W : ℤ))
    (i j : J) {p : ℤ[X][X]} (hp : Bdd K p) :
    Bdd ((1 + W + W) * K) (pencil A B i j * p) := by
  have h : Bdd K ((if i = j then C X else 0) * p) := by
    split
    · exact hp.y
    · intro r s; simp
  have aux (d : ℤ[X][X]) (a b : ℤ) :
      (d + -C (C b) + X * (C X * C (C a))) * p =
      d*p + -(C (C b) * p) + X * (C X * (C (C a) * p)) := by
    ring
  rw [Nat.add_mul, Nat.add_mul, one_mul, pencil, Matrix.of_apply, aux]
  exact (h.add (hp.scale (hb i j)).neg).add (hp.scale (ha i j)).y.t

def cap (N W : ℕ) := N.factorial * (1 + W + W) ^ N

variable [Fintype J]

lemma detBdd {W : ℕ} {A B : Matrix J J ℤ}
    (ha : ∀ i j, |A i j| ≤ (W : ℤ)) (hb : ∀ i j, |B i j| ≤ (W : ℤ)) :
    Bdd (cap (Fintype.card J) W) (pencil A B).det := by
  have hp (σ : Equiv.Perm J) (s : Finset J) :
      Bdd ((1 + W + W) ^ s.card) (∏ i ∈ s, pencil A B (σ i) i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro i j
      by_cases hi : i = 0
      · by_cases hj : j = 0 <;> simp [hi, hj, coeff_one]
      · simp [hi, coeff_one]
    | @insert a s ha' ih =>
      rw [Finset.prod_insert ha', Finset.card_insert_of_notMem ha', pow_succ']
      exact stepBdd ha hb (σ a) a ih
  rw [Matrix.det_apply', cap, ← Fintype.card_perm, ← Finset.card_univ]
  apply sumBdd
  intro σ
  have h := hp σ Finset.univ
  rw [Finset.card_univ] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · simpa [e] using h
  · rw [e]
    have hh : (((↑(-1 : ℤˣ)) : ℤ) : ℤ[X][X]) = -1 := by
      change ((-1 : ℤ) : ℤ[X][X]) = _
      rw [Int.cast_neg, Int.cast_one]
    erw [hh, neg_one_mul]
    exact h.neg

lemma detNe (A B : Matrix J J ℤ) : (pencil A B).det ≠ 0 := by
  have h : (evalRingHom (0 : ℤ[X])).mapMatrix (pencil A B) = B.charmatrix := by
    ext i j : 1
    change eval 0 (pencil A B i j) = _
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [pencil, h, sub_eq_add_neg]
  intro hz
  have e := congrArg (evalRingHom (0 : ℤ[X])) hz
  rw [RingHom.map_det, h, map_zero] at e
  exact B.charpoly_monic.ne_zero e

lemma eliminate (A B : Matrix J J ℤ) (v : J → ℝ) (o : J) (ho : v o = 1) (t y : ℝ)
    (hrow : ∀ i, y * (v i + t * ∑ j, (A i j : ℝ) * v j) = ∑ j, (B i j : ℝ) * v j) :
    atPair t y (pencil A B).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := o) _ (by rw [ho]; exact one_mem _)
  funext i
  change (∑ j, atPair t y (pencil A B i j) * v j) = 0
  have eval (j : J) : atPair t y (pencil A B i j) =
      (if i = j then y else 0) + -(B i j : ℝ) + t * (y * (A i j : ℝ)) := by
    by_cases h : i = j <;>
      simp only [pencil, Matrix.of_apply, h, if_true, if_false, map_add, map_neg, map_mul,
        map_zero, atPair, valAt, coe_eval₂RingHom, eval₂_X, eval₂_C, Int.coe_castRingHom]
  simp_rw [eval, add_mul, neg_mul, ite_mul, zero_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  linear_combination hrow i

end

/- Arithmetic expressions over integers. The answer itself will use only
   natural numbers, integer coefficients and evaluations at rational points. -/
inductive Expr (ι : Type)
  | const (z : ℤ)
  | var (i : ι)
  | plus (p q : Expr ι)
  | times (p q : Expr ι)

namespace Expr

variable {ι : Type}

def ev {R : Type} [CommRing R] (x : ι → R) : Expr ι → R
  | const z => z
  | var i => x i
  | plus p q => ev x p + ev x q
  | times p q => ev x p * ev x q

def deg : Expr ι → ℕ
  | const _ => 0
  | var _ => 1
  | plus p q => max p.deg q.deg
  | times p q => p.deg + q.deg

def wt : Expr ι → ℕ
  | const z => z.natAbs
  | var _ => 1
  | plus p q => p.wt + q.wt
  | times p q => p.wt * q.wt

variable [DecidableEq ι]

def diff (i : ι) : Expr ι → Expr ι
  | const _ => const 0
  | var j => const (if j = i then 1 else 0)
  | plus p q => plus (diff i p) (diff i q)
  | times p q => plus (times (diff i p) q) (times p (diff i q))

lemma diffDeg (p : Expr ι) (i : ι) : (p.diff i).deg ≤ p.deg := by
  induction p with
  | const z => simp [diff, deg]
  | var j => simp [diff, deg]
  | plus p q hp hq => simp only [diff, deg]; omega
  | times p q hp hq => simp only [diff, deg]; omega

lemma deriv (p : Expr ι) (i : ι) (x : ι → ℝ) :
    HasDerivAt (fun t => ev (Function.update x i t) p) (ev x (p.diff i)) (x i) := by
  induction p with
  | const z => simpa [ev, diff] using hasDerivAt_const (x i) (z : ℝ)
  | var j =>
    by_cases h : j = i
    · subst j
      simpa [ev, diff] using hasDerivAt_id' (x i)
    · simpa [ev, diff, h] using hasDerivAt_const (x i) (x j)
  | plus p q hp hq => simpa only [diff, ev] using! hp.add hq
  | times p q hp hq =>
    simpa only [diff, ev, Function.update_eq_self] using! hp.mul hq

omit [DecidableEq ι] in
lemma cont (p : Expr ι) : Continuous fun x : ι → ℝ => ev x p := by
  induction p with
  | const z => exact continuous_const
  | var i => exact continuous_apply i
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

variable [Fintype ι]

noncomputable section

abbrev Idx (ι : Type) (L : ℕ) := ι → Fin (L+1)
def size (a : ι → ℕ) := ∑ i, a i
def mon (x : ι → ℝ) (a : ι → ℕ) := ∏ i, (x i) ^ a i
def exps {L : ℕ} (j : Idx ι L) : ι → ℕ := fun i => (j i).val
def vec {L : ℕ} (x : ι → ℝ) (j : Idx ι L) : ℝ :=
  if size (exps j) ≤ L then mon x (exps j) else 0

def expand (a : ι → ℕ) (i : ι) (d : ℕ) : ι → ℕ :=
  fun j => a j + if j = i then d else 0

lemma size_expand (a : ι → ℕ) (i : ι) (d : ℕ) :
    size (expand a i d) = size a + d := by
  simp [size, expand, Finset.sum_add_distrib]

lemma mon_expand (a : ι → ℕ) (x : ι → ℝ) (i : ι) (d : ℕ) :
    mon x (expand a i d) = mon x a * x i ^ d := by
  simp only [mon, expand, pow_add, Finset.prod_mul_distrib]
  simp [apply_ite]

def Rep (L W : ℕ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ r : Idx ι L → ℤ, (∀ j, |r j| ≤ (W : ℤ)) ∧
    ∀ x, ∑ j, (r j : ℝ) * vec x j = f x

lemma repMon {a : ι → ℕ} {L W : ℕ} (ha : size a ≤ L) (hw : 1 ≤ W) :
    Rep L W (fun x => mon x a) := by
  have hh (i : ι) : a i < L+1 :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ha)
  let j : Idx ι L := fun i => ⟨a i, hh i⟩
  refine ⟨fun b => if b = j then 1 else 0, ?_, ?_⟩
  · intro b
    by_cases he : b = j <;> simp [he]
    omega
  · intro x
    have hj : exps j = a := rfl
    rw [Finset.sum_eq_single j]
    · simp [vec, hj, ha]
    · intro b _ hb; simp [hb]
    · simp

/- Pass a bounded polynomial factor through the expression tree. This avoids
   choosing an ordering of monomials or running a division algorithm. -/
lemma linearize (p : Expr ι) (a : ι → ℕ) (L K : ℕ) (f : (ι → ℝ) → ℝ)
    (h : ∀ b, size b ≤ size a + p.deg → Rep L K (fun x => mon x b * f x)) :
    Rep L (p.wt*K) (fun x => mon x a * ev x p * f x) := by
  induction p generalizing a K f with
  | const z =>
    obtain ⟨r, hr, he⟩ := h a (by simp [deg])
    refine ⟨fun j => z * r j, ?_, ?_⟩
    · intro j
      simp only [wt, Nat.cast_mul, Int.natCast_natAbs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
    · intro x
      simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum, he, ev]
      ring
  | var i =>
    have hh := h (expand a i 1) (by simp [size_expand, deg])
    simpa [wt, ev, mon_expand] using hh
  | plus p q hp hq =>
    simp only [deg] at h
    obtain ⟨r, hr, he⟩ := hp a K f (fun b hb => h b (by omega))
    obtain ⟨s, hs, hd⟩ := hq a K f (fun b hb => h b (by omega))
    refine ⟨fun i => r i + s i, ?_, ?_⟩
    · intro i
      rw [wt, Nat.add_mul, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (hr i) (hs i))
    · intro x
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, he, hd, ev]
      ring
  | times p q hp hq =>
    simp only [deg] at h
    have hh := hp a (q.wt*K) (fun x => ev x q * f x) (fun b hb => by
      simpa only [mul_assoc] using hq b K f (fun c hc => h c (by omega)))
    simpa only [wt, ev, mul_assoc] using hh

lemma repExpr (p : Expr ι) {a : ι → ℕ} {L W : ℕ} (ha : size a + p.deg ≤ L)
    (hw : p.wt ≤ W) : Rep L W (fun x => mon x a * ev x p) := by
  obtain ⟨r, hr, he⟩ := linearize p a L 1 (fun _ => 1) (fun b hb => by
    simpa using repMon (hb.trans ha) (le_refl 1))
  exact ⟨r, fun i => (hr i).trans (by simpa using hw), fun x => by simpa using he x⟩

end

def power (p : Expr ι) := 2*p.deg + 1
def depth (p : Expr ι) := Fintype.card ι * p.power + p.deg
def width (p : Expr ι) := p.wt + ∑ i : ι, (p.diff i).wt
def height (p : Expr ι) := cap ((p.depth+1) ^ Fintype.card ι) p.width

noncomputable section
def Stationary (p : Expr ι) (x : ι → ℝ) (t : ℝ) :=
  ∀ i, x i ^ p.power + t * ev x (p.diff i) = 0

/- The rows indexed by low monomials encode multiplication by the objective.
   For a high monomial we use one stationarity equation. Exponents outside
   the total-degree cutoff are padded with zero coordinates. -/
lemma row (p : Expr ι) (j : Idx ι p.depth) :
    ∃ r s : Idx ι p.depth → ℤ, (∀ b, |r b| ≤ (p.width : ℤ)) ∧
      (∀ b, |s b| ≤ (p.width : ℤ)) ∧
      ∀ x t, p.Stationary x t →
        ev x p * (vec x j + t * ∑ b, (r b : ℝ) * vec x b) = ∑ b, (s b : ℝ) * vec x b := by
  by_cases hj : size (exps j) ≤ p.depth
  · by_cases h : ∃ i, p.power ≤ exps j i
    · obtain ⟨i, hi⟩ := h
      let a (b : ι) := exps j b - if b = i then p.power else 0
      have ea : expand a i p.power = exps j := by
        funext b
        by_cases he : b = i
        · subst b
          simp [expand, a, Nat.sub_add_cancel hi]
        · simp [expand, a, he]
      have hs : size a + (p.diff i).deg ≤ p.depth := by
        have hh := size_expand a i p.power
        rw [ea] at hh
        have := p.diffDeg i
        unfold power at hh
        omega
      have hw : (p.diff i).wt ≤ p.width :=
        (Finset.single_le_sum (f := fun z => (p.diff z).wt) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
      obtain ⟨r, hr, he⟩ := repExpr _ hs hw
      refine ⟨r, fun _ => 0, hr, by simp, ?_⟩
      intro x t hx
      rw [he, vec, if_pos hj, ← ea, mon_expand]
      simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
      linear_combination ev x p * mon x a * hx i
    · have hs : size (exps j) ≤ Fintype.card ι * p.power := by
        have hh (i : ι) : exps j i ≤ p.power :=
          (lt_of_not_ge (fun hi => h ⟨i, hi⟩)).le
        simpa [size] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
      obtain ⟨s, hs', he⟩ := repExpr p (a := exps j) (L := p.depth) (W := p.width)
        (Nat.add_le_add_right hs _) (Nat.le_add_right _ _)
      refine ⟨fun _ => 0, s, by simp, hs', ?_⟩
      intro x t _
      rw [he, vec, if_pos hj]
      simp [mul_comm]
  · exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, fun x t _ => by simp [vec, hj]⟩

lemma eliminant (p : Expr ι) :
    ∃ P : ℤ[X][X], P ≠ 0 ∧ Bdd p.height P ∧
      ∀ x t, p.Stationary x t → atPair t (ev x p) P = 0 := by
  choose r s hr hs he using p.row
  let A := Matrix.of r
  let B := Matrix.of s
  refine ⟨(pencil A B).det, detNe A B, ?_, ?_⟩
  · have hb := detBdd (A := A) (B := B) hr hs
    simpa only [Idx, Fintype.card_fun, Fintype.card_fin, height] using hb
  · intro x t hx
    apply eliminate A B (vec x) (fun _ => 0)
    · simp [vec, size, exps, mon]
    · exact fun i => he i x t hx

/- Critical values of a small perturbation converge to the minimum on a cube. -/
def box (ι : Type) := Set.Icc (fun _ : ι => (-2 : ℝ)) (fun _ => (2 : ℝ))
def noise (p : Expr ι) (x : ι → ℝ) := ∑ i, x i ^ (p.power+1)
def cost (p : Expr ι) (t : ℝ) (x : ι → ℝ) :=
  ((p.power : ℝ)+1)*t * ev x p + p.noise x

omit [DecidableEq ι] in
lemma noise_nn (p : Expr ι) (x : ι → ℝ) : 0 ≤ p.noise x := by
  apply Finset.sum_nonneg
  intro i _
  exact (show Even (p.power+1) from ⟨p.deg+1, by unfold power; omega⟩).pow_nonneg _

omit [DecidableEq ι] in
lemma cost_cont (p : Expr ι) (t : ℝ) : Continuous (p.cost t) := by
  have hp := p.cont
  unfold cost noise
  fun_prop

lemma critical (p : Expr ι) {x : ι → ℝ} {t : ℝ} (hx : IsMinOn (p.cost t) (box ι) x)
    (hi : ∀ i, |x i| < 2) : p.Stationary x t := by
  intro i
  let g (z : ℝ) := ((p.power : ℝ) + 1) * t * ev (Function.update x i z) p + z ^ (p.power+1)
  let c := ∑ j ∈ Finset.univ.erase i, x j ^ (p.power+1)
  have eq (z : ℝ) : p.cost t (Function.update x i z) = g z + c := by
    unfold cost noise
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, ← add_assoc]
    apply congrArg (g z + ·)
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hm : IsLocalMin g (x i) := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (hi i)
    filter_upwards [Icc_mem_nhds hl hu] with z hz
    have hb : Function.update x i z ∈ box ι := by
      constructor <;> intro j <;> by_cases he : j = i
      · subst j; simpa using hz.1
      · simpa [he] using (abs_lt.mp (hi j)).1.le
      · subst j; simpa using hz.2
      · simpa [he] using (abs_lt.mp (hi j)).2.le
    have hh := hx hb
    have h0 := eq (x i)
    rw [Function.update_eq_self] at h0
    change p.cost t x ≤ p.cost t (Function.update x i z) at hh
    rw [h0, eq] at hh
    exact le_of_add_le_add_right hh
  have hd : HasDerivAt g (((p.power : ℝ)+1)*t * ev x (p.diff i) +
      ((p.power : ℝ)+1)*(x i)^p.power) (x i) := by
    have hd1 := (p.deriv i x).const_mul (((p.power : ℝ)+1)*t)
    have hd2 := (hasDerivAt_id' (x i)).pow (p.power+1)
    simpa [g, Pi.pow_def] using! hd1.fun_add hd2
  have hz := hm.hasDerivAt_eq_zero hd
  apply mul_left_cancel₀ (show (p.power : ℝ) + 1 ≠ 0 by positivity)
  linear_combination hz

lemma gap (p : Expr ι) (hn : ∀ x : ι → ℝ, 0 ≤ ev x p)
    (hi : ∀ x : ι → ℝ, ev x p < 1 → ∀ i, |x i| < 2)
    (v : ι → ℝ) (hv : v ∈ box ι)
    (hs : ev v p * (2 * (p.height : ℝ) + 2) < 1) :
    ∃ x : ι → ℝ, ev x p = 0 := by
  have hc : IsCompact (box ι) := isCompact_Icc
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨v, hv⟩ p.cont.continuousOn
  have hle : ev x p ≤ ev v p := hmin hv
  have hsmall : ev x p * (2 * (p.height : ℝ) + 2) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) hs
  have hlt : ev x p < 1 := by
    nlinarith [hn x, mul_nonneg (hn x) (Nat.cast_nonneg (α := ℝ) p.height)]
  rcases (hn x).eq_or_lt with he | hpos
  · exact ⟨x, he.symm⟩
  exfalso
  choose w hw hm using fun t : ℝ => hc.exists_isMinOn ⟨v, hv⟩ (p.cost_cont t).continuousOn
  have ht : Tendsto (fun t => ev (w t) p) atTop (𝓝 (ev x p)) := by
    have hu : Tendsto (fun t : ℝ => ev x p + p.noise x / t) atTop (𝓝 (ev x p)) := by
      simpa using (tendsto_const_nhds (x := ev x p)).add
        ((tendsto_const_nhds (x := p.noise x)).div_atTop (tendsto_id (α := ℝ) (x := atTop)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun t => hmin (hw t)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := hm t hx
    change p.cost t (w t) ≤ p.cost t x at h
    unfold cost at h
    rw [← sub_le_iff_le_add', le_div_iff₀ ht]
    have hd : ev x p ≤ ev (w t) p := hmin (hw t)
    have hp : 0 ≤ (p.power : ℝ) * t * (ev (w t) p - ev x p) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hd)
    linarith [p.noise_nn (w t)]
  obtain ⟨P, hP, hb, he⟩ := p.eliminant
  apply rootGap P.leadingCoeff (B := p.height) (leadingCoeff_ne_zero.mpr hP)
    (fun i => by rw [← coeff_natDegree]; exact hb _ _) hpos hsmall
  apply leadingRoot P ht
  filter_upwards [ht.eventually (gt_mem_nhds hlt)] with t h
  exact he (w t) t (p.critical (hm t) (hi _ h))
end


/- A recursive upper bound on both magnitude and Lipschitz constant in the unit cube. -/
def budget : Expr ι → ℕ
  | const z => z.natAbs
  | var _ => 1
  | plus p q => p.budget + q.budget
  | times p q => 2*p.budget*q.budget

omit [Fintype ι] [DecidableEq ι] in
lemma mag (p : Expr ι) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |ev x p| ≤ (p.budget : ℝ) := by
  induction p with
  | const z => simp [ev, budget]
  | var i => simpa [ev, budget] using hx i
  | plus p q hp hq =>
    rw [ev, budget, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    simp only [ev, budget, Nat.cast_mul, Nat.cast_ofNat, abs_mul]
    have h := mul_le_mul hp hq (abs_nonneg _) (by positivity)
    nlinarith [show (0:ℝ) ≤ p.budget * (q.budget : ℝ) by positivity]

omit [Fintype ι] [DecidableEq ι] in
lemma lip (p : Expr ι) {x y : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hd : ∀ i, |x i-y i| ≤ e) :
    |ev x p - ev y p| ≤ (p.budget : ℝ)*e := by
  induction p with
  | const z => simp only [ev, sub_self, abs_zero]; positivity
  | var i => simpa [ev, budget] using hd i
  | plus p q hp hq =>
    simp only [ev, budget, Nat.cast_add, add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    simp only [ev, budget, Nat.cast_mul, Nat.cast_ofNat]
    rw [show ev x p * ev x q - ev y p * ev y q =
      (ev x p - ev y p)*ev x q + ev y p*(ev x q - ev y q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hp (q.mag hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (p.mag hy) hq (abs_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)

def factor (p : Expr ι) := 2 * p.height + 2
def mesh (p : Expr ι) := p.budget * p.factor + 1

def grid (M : ℕ) (j : Fin (2*M+1)) : ℚ := (j.val : ℚ) / M - 1

def test (p : Expr ι) : Bool :=
  decide (∃ j : ι → Fin (2*p.mesh+1),
    ev (fun i => grid p.mesh (j i)) p * (p.factor : ℚ) < 1)

lemma grid_bound {M : ℕ} (hm : 0 < M) (i : Fin (2*M+1)) :
    |(grid M i : ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < M := by positivity
  have h : (i.val : ℝ) ≤ 2*M := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  simp only [grid, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
  rw [abs_le]
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hp.le]
  · linarith [(div_le_iff₀ hp).mpr h]

lemma round_point {M : ℕ} (hm : 0 < M) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ j : Fin (2*M+1), |(grid M j : ℝ) - x| ≤ 1 / M := by
  have hp : (0:ℝ) < M := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  let n := ⌊(x+1)*M⌋₊
  have hn : (n:ℝ) ≤ (x+1)*M := Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have hn' : (x+1)*M < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h : n ≤ 2*M := by
    have e : (n:ℝ) ≤ 2*M := hn.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
    exact_mod_cast e
  refine ⟨⟨n, Nat.lt_succ_of_le h⟩, ?_⟩
  simp only [grid, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

omit [Fintype ι] [DecidableEq ι] in
lemma cast_ev (p : Expr ι) (v : ι → ℚ) :
    ((ev v p : ℚ) : ℝ) = ev (fun i => (v i : ℝ)) p := by
  induction p with
  | const z => simp [ev]
  | var i => rfl
  | plus p q hp hq => simp only [ev, Rat.cast_add, hp, hq]
  | times p q hp hq => simp only [ev, Rat.cast_mul, hp, hq]

lemma exactTest (p : Expr ι) (hn : ∀ x : ι → ℝ, 0 ≤ ev x p)
    (hi : ∀ x : ι → ℝ, ev x p < 1 → ∀ i, |x i| < 2)
    (hu : ∀ x : ι → ℝ, ev x p = 0 → ∀ i, |x i| ≤ 1) :
    p.test = true ↔ ∃ x : ι → ℝ, ev x p = 0 := by
  rw [test, decide_eq_true_eq]
  have hm : 0 < p.mesh := Nat.succ_pos _
  have hf : (p.factor : ℝ) = 2*(p.height : ℝ)+2 := by simp [factor]
  constructor
  · rintro ⟨j, hj⟩
    let v := fun i => grid p.mesh (j i)
    have hb : (fun i => (v i : ℝ)) ∈ box ι := by
      constructor <;> intro i <;> have h := abs_le.mp (grid_bound hm (j i))
      · change -2 ≤ (grid p.mesh (j i) : ℝ)
        linarith [h.1]
      · change (grid p.mesh (j i) : ℝ) ≤ 2
        linarith [h.2]
    apply p.gap hn hi _ hb
    rw [← hf, ← cast_ev]
    exact_mod_cast hj
  · rintro ⟨x, hx⟩
    choose j hj using fun i => round_point hm (hu x hx i)
    refine ⟨j, ?_⟩
    have h := p.lip (by positivity : (0 : ℝ) ≤ 1 / p.mesh)
      (fun i => grid_bound hm (j i)) (hu x hx) hj
    rw [hx, sub_zero, ← cast_ev] at h
    have hl := (le_abs_self _).trans h
    have he := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) p.factor)
    suffices ((ev (fun i => grid p.mesh (j i)) p : ℚ) : ℝ) * (p.factor : ℝ) < 1 by
      exact_mod_cast this
    apply he.trans_lt
    rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast (show p.budget * p.factor < p.mesh from Nat.lt_succ_self _)

/- Finite sums in the expression language. -/
def total {n : ℕ} (f : Fin n → Expr ι) : Expr ι :=
  (List.ofFn f).foldr plus (const 0)

omit [Fintype ι] [DecidableEq ι] in
lemma ev_total {n : ℕ} (f : Fin n → Expr ι) (v : ι → ℝ) :
    ev v (total f) = ∑ i, ev v (f i) := by
  have aux (l : List (Expr ι)) :
      ev v (l.foldr plus (const 0)) = (l.map (ev v)).sum := by
    induction l with
    | nil => simp [ev]
    | cons a l ih => simp [ev, ih]
  rw [total, aux, List.map_ofFn, List.sum_ofFn]
  rfl

def minus (p q : Expr ι) := plus p (times (const (-1)) q)
def squareE (p : Expr ι) := times p p

end Expr
open Ten.Expr

abbrev D := Fin 10
abbrev Coord (k : ℕ) := Fin k × D × D × Bool
abbrev Form (k : ℕ) := Expr (Coord k)
variable {k : ℕ}

def re (a : Fin k) (r i : D) : Form k := var (a, r, i, false)
def im (a : Fin k) (r i : D) : Form k := var (a, r, i, true)

def gramR (a b : Fin k) (i j : D) : Form k :=
  total fun r : D => plus (times (re a r i) (re b r j)) (times (im a r i) (im b r j))

def gramI (a b : Fin k) (i j : D) : Form k :=
  total fun r : D => minus (times (re a r i) (im b r j)) (times (im a r i) (re b r j))

def error (a b : Fin k) (i j : D) : Form k :=
  if a = b then plus (squareE (minus (gramR a b i j) (const (if i = j then 1 else 0))))
      (squareE (gramI a b i j))
  else squareE (minus (times (const 10) (plus (squareE (gramR a b i j)) (squareE (gramI a b i j))))
      (const 1))

def loss (k : ℕ) : Form k :=
  total fun a => total fun b => total fun i => total fun j => error (k := k) a b i j


/- Start with three, then add one bit for each of the eight grid tests.
   The order of the tests matters only to the proof of the prefix invariant. -/
def tally : ℕ → ℕ
  | 0 => 3
  | n+1 => tally n + (if (loss (3+n+1)).test then 1 else 0)

end Ten

/-- A finite arithmetic expression. Its grid sizes make numerical evaluation
    impractical. The proof establishes exactness without evaluating the sum. -/
def OMA.answer : ℕ := Ten.tally 8

namespace Ten
open Ten.Expr
variable {k : ℕ}
noncomputable section
abbrev Mat := Matrix D D ℂ
def mat (v : Coord k → ℝ) (a : Fin k) : Mat :=
  Matrix.of fun r i => ⟨v (a,r,i,false), v (a,r,i,true)⟩
def gram (v : Coord k → ℝ) (a b : Fin k) : Mat := star (mat v a) * mat v b

lemma re_eq (v : Coord k → ℝ) (a b : Fin k) (i j : D) :
    ev v (gramR a b i j) = (gram v a b i j).re := by
  simp [gramR, ev_total, ev, Ten.re, Ten.im, gram, mat, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.mul_re]

lemma im_eq (v : Coord k → ℝ) (a b : Fin k) (i j : D) :
    ev v (gramI a b i j) = (gram v a b i j).im := by
  simp [gramI, ev_total, ev, Ten.re, Ten.im, minus, gram, mat, Matrix.mul_apply, Matrix.star_apply,
    Complex.im_sum, Complex.mul_im]

lemma err_same (v : Coord k → ℝ) (a : Fin k) (i j : D) :
    ev v (error a a i j) =
      ((gram v a a i j).re - (if i = j then 1 else 0))^2 + (gram v a a i j).im^2 := by
  by_cases h : i = j <;> simp [error, squareE, minus, ev, re_eq, im_eq, sub_eq_add_neg, pow_two, h]

lemma err_diff (v : Coord k → ℝ) {a b : Fin k} (h : a ≠ b) (i j : D) :
    ev v (error a b i j) = (10 * ‖gram v a b i j‖ ^ 2 - 1)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [error, h, squareE, minus, ev, re_eq, im_eq,
    sub_eq_add_neg, pow_two]

lemma err_nn (v : Coord k → ℝ) (a b : Fin k) (i j : D) : 0 ≤ ev v (error a b i j) := by
  by_cases h : a = b
  · subst b; rw [err_same]; positivity
  · rw [err_diff _ h]; positivity

lemma total_eq (v : Coord k → ℝ) :
    ev v (loss k) = ∑ a, ∑ b, ∑ i, ∑ j, ev v (error a b i j) := by
  simp only [loss, ev_total]

lemma loss_nn (v : Coord k → ℝ) : 0 ≤ ev v (loss k) := by
  rw [total_eq]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => err_nn v a b i j

lemma err_le (v : Coord k → ℝ) (a b : Fin k) (i j : D) :
    ev v (error a b i j) ≤ ev v (loss k) := by
  rw [total_eq]
  have aux {α : Type} [Fintype α] {f : α → ℝ} (a : α) (h : ∀ a, 0 ≤ f a) :
      f a ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ a)
  have nn {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
      0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => h i
  refine le_trans ?_ (aux a (fun aa => nn fun bb => nn fun ii => nn fun jj => err_nn v aa bb ii jj))
  refine le_trans ?_ (aux b (fun bb => nn fun ii => nn fun jj => err_nn v a bb ii jj))
  refine le_trans ?_ (aux i (fun ii => nn fun jj => err_nn v a b ii jj))
  exact aux j (err_nn v a b i)

lemma diag_bound (v : Coord k → ℝ) (a : Fin k) (r i : D) (u : Bool) :
    (v (a,r,i,u))^2 ≤ (gram v a a i i).re := by
  rw [← re_eq, gramR, ev_total]
  refine le_trans ?_ (Finset.single_le_sum (a := r) (fun s _ => ?_) (Finset.mem_univ r))
  · cases u <;> simp only [ev, re, im, pow_two] <;> nlinarith
  · simp only [ev, re, im]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma interior (v : Coord k → ℝ) (hv : ev v (loss k) < 1) (c : Coord k) :
    |v c| < 2 := by
  obtain ⟨a,r,i,u⟩ := c
  have h := (err_le v a a i i).trans_lt hv
  rw [err_same, if_pos rfl] at h
  have hh : (gram v a a i i).re < 2 := by nlinarith [sq_nonneg (gram v a a i i).im]
  have hz := (diag_bound v a r i u).trans_lt hh
  rw [abs_lt]
  constructor <;> nlinarith

lemma unit_cube (v : Coord k → ℝ) (hv : ev v (loss k) = 0) (c : Coord k) :
    |v c| ≤ 1 := by
  obtain ⟨a,r,i,u⟩ := c
  have h := err_le v a a i i
  rw [hv, err_same, if_pos rfl] at h
  have hh : (gram v a a i i).re ≤ 1 := by nlinarith [sq_nonneg (gram v a a i i).im]
  have hz := (diag_bound v a r i u).trans hh
  rw [abs_le]
  constructor <;> nlinarith


lemma zeros_iff (k : ℕ) : (∃ v : Coord k → ℝ, ev v (loss k) = 0) ↔ OpenQuantumProblem13.HasMUBs 10 k := by
  constructor
  · rintro ⟨v, hv⟩
    have he (a b : Fin k) (i j : D) : ev v (error a b i j) = 0 :=
      le_antisymm ((err_le v a b i j).trans hv.le) (err_nn v a b i j)
    have hu (a : Fin k) : star (mat v a) * mat v a = 1 := by
      ext i j : 1
      change gram v a a i j = _
      have ht := he a a i j
      rw [err_same] at ht
      have hr : (gram v a a i j).re = (if i = j then 1 else 0) := by
        nlinarith [sq_nonneg (gram v a a i j).im]
      have hi : (gram v a a i j).im = 0 := by
        rw [hr, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at ht
        exact sq_eq_zero_iff.mp ht
      apply Complex.ext
      · rw [hr, Matrix.one_apply]
        split <;> simp
      · rw [hi, Matrix.one_apply]
        split <;> simp
    refine ⟨fun a => ⟨mat v a, Matrix.mem_unitaryGroup_iff'.mpr (hu a)⟩, ?_⟩
    intro a b h i j
    have ht := he a b i j
    rw [err_diff v h, sq_eq_zero_iff] at ht
    change ‖gram v a b i j‖ ^ 2 = ((10 : ℕ) : ℝ)⁻¹
    norm_num
    linarith
  · rintro ⟨B, hB⟩
    let v : Coord k → ℝ := fun ⟨a,r,i,u⟩ =>
      if u then ((B a).val r i).im else ((B a).val r i).re
    have eq (a : Fin k) : mat v a = (B a).val := by
      ext r i : 1
      rfl
    refine ⟨v, ?_⟩
    rw [total_eq]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : a = b
    · subst b
      rw [err_same, gram, eq, Matrix.UnitaryGroup.star_mul_self]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · have hu : ‖gram v a b i j‖ ^ 2 = ((10 : ℕ) : ℝ)⁻¹ := by
        rw [gram, eq, eq]
        exact hB h i j
      rw [err_diff v h, hu]
      norm_num

lemma hit (k : ℕ) : (loss k).test = true ↔ OpenQuantumProblem13.HasMUBs 10 k :=
  ((loss k).exactTest loss_nn interior unit_cube).trans (zeros_iff k)

end
end Ten

/- The triple below adapts the public contribution of @perturbedmuffin on this
   step, notes 622422, 622472 and 622473. Its role is to start the count at
   three. The higher terms range over completely unrestricted matrices. -/
open scoped ComplexConjugate

noncomputable section

namespace DimFiveMUB

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev phase : AddChar (ZMod 5) ℂ := ZMod.stdAddChar

private lemma phase_star (x : ZMod 5) : star (phase x) = phase (-x) := by
  rw [AddChar.map_neg_eq_inv]
  change conj (↑(ZMod.toCircle x) : ℂ) = (↑(ZMod.toCircle x) : ℂ)⁻¹
  rw [← Circle.coe_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private lemma phase_norm (x : ZMod 5) : ‖phase x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

private lemma phase_sum (a : ZMod 5) :
    ∑ x : ZMod 5, phase (x * a) = if a = 0 then (5 : ℂ) else 0 := by
  simpa using AddChar.sum_mulShift (ψ := phase) a (ZMod.isPrimitive_stdAddChar 5)

private lemma gauss_norm_sq (a : ZMod 5) :
    ‖∑ x : ZMod 5, phase (x ^ 2 + x * a)‖ ^ 2 = 5 := by
  let f (x : ZMod 5) := x ^ 2 + x * a
  let G := ∑ x : ZMod 5, phase (f x)
  change ‖G‖ ^ 2 = 5
  have hconj : conj G = ∑ y : ZMod 5, phase (-f y) := by
    change star (∑ y : ZMod 5, phase (f y)) = _
    simp only [star_sum, phase_star]
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  change (Complex.normSq G : ℂ) = 5
  rw [← Complex.mul_conj, hconj]
  calc
    G * (∑ y : ZMod 5, phase (-f y)) = ∑ x : ZMod 5, ∑ y : ZMod 5, phase (f x - f y) := by
      simp only [G, Fintype.sum_mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul]
    _ = ∑ y : ZMod 5, ∑ x : ZMod 5, phase (f x - f y) := Finset.sum_comm
    _ = ∑ y : ZMod 5, ∑ z : ZMod 5, phase (f (z + y) - f y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x => phase (f x - f y))).symm
    _ = ∑ z : ZMod 5, if z = 0 then (5 : ℂ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hshift (y : ZMod 5) : f (z + y) - f y = f z + y * (2 * z) := by
        dsimp [f]
        ring
      simp_rw [hshift, AddChar.map_add_eq_mul, ← Finset.mul_sum, phase_sum]
      by_cases hz : z = 0
      · simp [hz, f]
      · simp [hz, mul_ne_zero (by decide : (2 : ZMod 5) ≠ 0) hz]
    _ = 5 := by simp

private def coord : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv

private def scale : ℂ := ((Real.sqrt 5 / 5 : ℝ) : ℂ)

private lemma scale_star : star scale = scale := Complex.conj_ofReal _

private lemma real_scale_sq : (Real.sqrt 5 / 5) ^ 2 = (5 : ℝ)⁻¹ := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma scale_mul : scale * scale = (5 : ℂ)⁻¹ := by
  have h : (Real.sqrt 5 / 5) * (Real.sqrt 5 / 5) = (5 : ℝ)⁻¹ := by
    simpa only [pow_two] using real_scale_sq
  unfold scale
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal h

private lemma scale_norm_sq : ‖scale‖ ^ 2 = (5 : ℝ)⁻¹ := by
  rw [Complex.sq_norm, scale, Complex.normSq_ofReal, ← pow_two, real_scale_sq]

private def raw (t : ZMod 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => scale * phase (t * (coord i) ^ 2 + coord i * coord j)

private lemma relative_apply (s t : ZMod 5) (j k : Fin 5) :
    (star (raw s) * raw t) j k =
      (5 : ℂ)⁻¹ * ∑ x : ZMod 5, phase ((t - s) * x ^ 2 + x * (coord k - coord j)) := by
  rw [Matrix.mul_apply, Finset.mul_sum, ← Equiv.sum_comp coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (scale * phase (s * (coord i) ^ 2 + coord i * coord j)) *
      (scale * phase (t * (coord i) ^ 2 + coord i * coord k)) = _
  rw [star_mul, scale_star, phase_star]
  calc
    _ = (scale * scale) * (phase (-(s * (coord i) ^ 2 + coord i * coord j)) *
        phase (t * (coord i) ^ 2 + coord i * coord k)) := by ring
    _ = _ := by
      rw [scale_mul, ← AddChar.map_add_eq_mul]
      congr 2
      ring

private def chirp (t : ZMod 5) : OpenQuantumProblem13.UMat 5 :=
  ⟨raw t, Matrix.mem_unitaryGroup_iff'.mpr (by
    ext j k
    rw [relative_apply]
    simp only [sub_self, zero_mul, zero_add, phase_sum, Matrix.one_apply]
    by_cases h : j = k
    · subst k
      norm_num
    · have h' : coord k - coord j ≠ 0 := sub_ne_zero.mpr (fun he => h (coord.injective he).symm)
      simp [h, h'])⟩

private lemma identity_unbiased (t : ZMod 5) : OpenQuantumProblem13.IsUnbiased 1 (chirp t) := by
  intro i j
  change ‖(star (1 : Matrix (Fin 5) (Fin 5) ℂ) * raw t) i j‖ ^ 2 = (5 : ℝ)⁻¹
  rw [star_one, one_mul]
  change ‖scale * phase (t * (coord i) ^ 2 + coord i * coord j)‖ ^ 2 = (5 : ℝ)⁻¹
  rw [norm_mul, phase_norm, mul_one, scale_norm_sq]

private lemma chirps_unbiased : OpenQuantumProblem13.IsUnbiased (chirp 0) (chirp 1) := by
  intro j k
  change ‖(star (raw 0) * raw 1) j k‖ ^ 2 = (5 : ℝ)⁻¹
  rw [relative_apply]
  simp only [sub_zero, one_mul, norm_mul, mul_pow, gauss_norm_sq]
  norm_num

/-- The standard, Fourier and quadratic-chirp bases in dimension five. -/
theorem hasThreeMUBs : OpenQuantumProblem13.HasMUBs 5 3 := by
  let B : Fin 3 → OpenQuantumProblem13.UMat 5 := ![1, chirp 0, chirp 1]
  refine ⟨B, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  · simpa [B] using identity_unbiased 0
  · simpa [B] using identity_unbiased 1
  · simpa [B] using (identity_unbiased 0).symm
  · simpa [B] using chirps_unbiased
  · simpa [B] using (identity_unbiased 1).symm
  · simpa [B] using chirps_unbiased.symm

end DimFiveMUB

end

namespace OMAMUBTensor

open Matrix
open scoped Kronecker ComplexConjugate

noncomputable section

private abbrev prodReindex (d e : ℕ) :=
  Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv : Fin d × Fin e ≃ Fin (d * e))

private theorem reindex_star {d e : ℕ} (A : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    star (prodReindex d e A) = prodReindex d e (star A) := by
  rfl

private theorem star_tensor_mul {d e : ℕ} (A A' : Matrix (Fin d) (Fin d) ℂ)
    (B B' : Matrix (Fin e) (Fin e) ℂ) :
    star (prodReindex d e (A ⊗ₖ B)) * prodReindex d e (A' ⊗ₖ B') =
      prodReindex d e ((star A * A') ⊗ₖ (star B * B')) := by
  rw [reindex_star, ← map_mul, Matrix.star_eq_conjTranspose (A ⊗ₖ B),
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

/-- Tensor bases, with their product index reindexed as `Fin (d * e)`. -/
def tensorBasis {d e : ℕ} (U : OpenQuantumProblem13.UMat d) (V : OpenQuantumProblem13.UMat e) : OpenQuantumProblem13.UMat (d * e) :=
  ⟨prodReindex d e ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin e) (Fin e) ℂ)),
    Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [star_tensor_mul, Matrix.UnitaryGroup.star_mul_self U, Matrix.UnitaryGroup.star_mul_self V,
        Matrix.one_kronecker_one, map_one])⟩

/-- The overlap moduli multiply under simultaneous tensor products. -/
theorem unbiased_tensor {d e : ℕ} {U U' : OpenQuantumProblem13.UMat d} {V V' : OpenQuantumProblem13.UMat e}
    (hU : OpenQuantumProblem13.IsUnbiased U U') (hV : OpenQuantumProblem13.IsUnbiased V V') :
    OpenQuantumProblem13.IsUnbiased (tensorBasis U V) (tensorBasis U' V') := by
  intro i j
  unfold OpenQuantumProblem13.relativeUnitary
  simp only [tensorBasis]
  rw [star_tensor_mul]
  let ix := (finProdFinEquiv : Fin d × Fin e ≃ Fin (d * e)).symm i
  let jx := (finProdFinEquiv : Fin d × Fin e ≃ Fin (d * e)).symm j
  change ‖OpenQuantumProblem13.relativeUnitary U U' ix.1 jx.1 * OpenQuantumProblem13.relativeUnitary V V' ix.2 jx.2‖ ^ (2 : ℕ) =
    ((d * e : ℕ) : ℝ)⁻¹
  rw [norm_mul, mul_pow, hU ix.1 jx.1, hV ix.2 jx.2, Nat.cast_mul, _root_.mul_inv_rev]
  exact mul_comm _ _

/-- Tensoring families gives as many bases as are present in both factors. -/
theorem hasMUBs_mul {d e k : ℕ} (hD : OpenQuantumProblem13.HasMUBs d k) (hE : OpenQuantumProblem13.HasMUBs e k) : OpenQuantumProblem13.HasMUBs (d * e) k := by
  obtain ⟨U, hU⟩ := hD
  obtain ⟨V, hV⟩ := hE
  exact ⟨fun i => tensorBasis (U i) (V i), fun _ _ hij => unbiased_tensor (hU hij) (hV hij)⟩

/-- The qubit construction and a dimension-five triple suffice in dimension ten. -/
theorem dimTen_of_dimFive (h : OpenQuantumProblem13.HasMUBs 5 3) : OpenQuantumProblem13.HasMUBs 10 3 :=
  hasMUBs_mul OpenQuantumProblem13.Qubit.qubit_hasThreeMUBs h



end
end OMAMUBTensor

namespace Ten
theorem triple : OpenQuantumProblem13.HasMUBs 10 3 :=
  OMAMUBTensor.dimTen_of_dimFive DimFiveMUB.hasThreeMUBs

/- Column projectors of the first nine vectors of each basis have a left
   inverse. The testing row subtracts the last projector from the matching
   projector, cancelling the contribution from every other basis. -/
noncomputable section

def proj (U : OpenQuantumProblem13.UMat 10) (i : D) (z : D × D) := U.val z.1 i * star (U.val z.2 i)

lemma pair (U V : OpenQuantumProblem13.UMat 10) (i j : D) :
    (∑ z : D × D, star (proj U i z) * proj V j z) =
      ((‖OpenQuantumProblem13.relativeUnitary U V i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, OpenQuantumProblem13.relativeUnitary, Matrix.mul_apply,
    map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [proj, Matrix.star_apply, star_mul, star_star, ← Complex.star_def]
  ring

lemma same (U : OpenQuantumProblem13.UMat 10) (i j : D) :
    (∑ z : D × D, star (proj U i z) * proj U j z) = if i = j then 1 else 0 := by
  rw [pair, OpenQuantumProblem13.relativeUnitary, Matrix.UnitaryGroup.star_mul_self, Matrix.one_apply]
  split <;> simp

theorem upper {k : ℕ} (h : OpenQuantumProblem13.HasMUBs 10 k) : k ≤ 11 := by
  obtain ⟨B, hB⟩ := h
  let R : Matrix (Fin k × Fin 9) (D × D) ℂ := Matrix.of fun a z =>
    star (proj (B a.1) a.2.castSucc z) - star (proj (B a.1) (Fin.last 9) z)
  let S : Matrix (D × D) (Fin k × Fin 9) ℂ := Matrix.of fun z a =>
    proj (B a.1) a.2.castSucc z
  have hs : R * S = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 1
    simp only [R, S, Matrix.mul_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h : a = b
    · subst b
      rw [same, same, if_neg (Ne.symm (Fin.castSucc_ne_last j))]
      simp [(Fin.castSucc_injective 9).eq_iff]
    · rw [pair, pair, hB h, hB h]
      simp [h]
  have hh := (Matrix.rank_mul_le_left R S).trans (Matrix.rank_le_card_width R)
  rw [hs, Matrix.rank_one] at hh
  simp only [D, Fintype.card_prod, Fintype.card_fin] at hh
  omega
end

lemma dropLast {k : ℕ} (h : OpenQuantumProblem13.HasMUBs 10 (k+1)) : OpenQuantumProblem13.HasMUBs 10 k := by
  obtain ⟨B, hB⟩ := h
  exact ⟨fun i => B i.castSucc, fun _ _ h => hB (fun e => h (Fin.castSucc_injective k e))⟩

theorem tally_spec (n : ℕ) :
    tally n ≤ 3+n ∧ OpenQuantumProblem13.HasMUBs 10 (tally n) ∧
      ∀ m ≤ 3+n, OpenQuantumProblem13.HasMUBs 10 m → m ≤ tally n := by
  induction n with
  | zero => exact ⟨le_rfl, triple, fun _ h _ => h⟩
  | succ n ih =>
    obtain ⟨hb, hw, hm⟩ := ih
    rw [tally]
    by_cases h : (loss (3+n+1)).test = true
    · have hh := (hit _).mp h
      have eq := le_antisymm hb (hm _ le_rfl (dropLast hh))
      rw [if_pos h, eq]
      exact ⟨le_rfl, hh, fun _ h _ => h⟩
    · rw [if_neg h, Nat.add_zero]
      refine ⟨by omega, hw, ?_⟩
      intro m hle hf
      have hne : m ≠ 3+n+1 := by
        intro e
        exact h ((hit _).mpr (e ▸ hf))
      exact hm m (by omega) hf

theorem maximum : OpenQuantumProblem13.IsMaxMUBCount 10 (tally 8) := by
  obtain ⟨_, hw, hm⟩ := tally_spec 8
  exact ⟨hw, fun m h => hm m (upper h) h⟩

end Ten

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases_dim10.answer = OMA.answer → type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases_dim10 := by
  intro h
  rw [h]
  exact Ten.maximum
