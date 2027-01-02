import OMAStatements.S_mse_2577336_c2
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Probability.Distributions.Beta

/-!
# From a third order hypergeometric equation to two lattice constants

The two elementary Lambert convolution identities imply the differential
system for mass, gap, slope and amp. Use the modular transformation of E₂
at i and i/2 to locate the endpoint. The zero initial values then identify
the transformed solution with a double series on positive integers.
Two coefficient shifts cancel the divergent derivatives before taking the
endpoint limit. Lipschitz summation at (1+ib)/4 gives the lattice sum.
A second order equation and the beta integral evaluate the remaining factor.
-/

open OMA.S_mse_2577336_c2

namespace OMA.P_mse_2577336_c2

open Filter Topology Finset

/-! ## Finite fibres of a double sum -/

lemma by_fibers {F : ℕ × ℕ → ℂ} {v : ℂ} (hf : HasSum F v)
    (g : ℕ × ℕ → ℕ) (s : ℕ → Finset (ℕ × ℕ))
    (hs : ∀ k a, a ∈ s k ↔ g a = k) :
    HasSum (fun k => ∑ a ∈ s k, F a) v := by
  have he (k : ℕ) : g ⁻¹' {k} = (↑(s k) : Set (ℕ × ℕ)) :=
    Set.ext fun a => (hs k a).symm
  refine (hf.tsum_fiberwise g).congr_fun fun n => ?_
  rw [he n]
  exact (Finset.tsum_subtype (s n) F).symm

noncomputable def shellSum (F : ℕ × ℕ → ℂ) (n : ℕ) :=
  2 * (∑ i ∈ range n, F (i, n)) + F (n,n)

lemma by_max {F : ℕ × ℕ → ℂ} {v : ℂ} (hf : HasSum F v) (sym : ∀ i j, F (i,j) = F (j,i)) :
    HasSum (shellSum F) v := by
  let S (k : ℕ) := (range k ×ˢ ({k} : Finset ℕ)) ∪ (({k} : Finset ℕ) ×ˢ range (k+1))
  have h (k : ℕ) (a : ℕ × ℕ) : a ∈ S k ↔ max a.1 a.2 = k := by
    simp only [S, mem_union, mem_product, mem_range, mem_singleton]
    omega
  refine (by_fibers hf (fun a => max a.1 a.2) S h).congr_fun fun k => ?_
  rw [shellSum, show S k = _ from rfl, sum_union (by
    simp only [Finset.disjoint_left, mem_product, mem_range, mem_singleton]
    omega), sum_product, sum_product]
  simp only [sum_singleton, sum_range_succ, sym k, two_mul, add_assoc]

noncomputable def diagSum (F : ℕ × ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), F (i, n-i)

lemma by_add {F : ℕ × ℕ → ℂ} {v : ℂ} (hf : HasSum F v) :
    HasSum (diagSum F) v := by
  refine (by_fibers hf (fun a => a.1 + a.2) antidiagonal
    (fun _ _ => mem_antidiagonal)).congr_fun fun n => ?_
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F (i,j)) n).symm

noncomputable def wt (p : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (ij : ℕ × ℕ) :=
  p ij.1 ij.2 * f ij.1 * f ij.2

noncomputable def line (p : ℕ → ℕ → ℂ) (n : ℕ) :=
  (∑ i ∈ range n, p i (n-i)) - p 0 n

lemma diag_wt {p : ℕ → ℕ → ℂ} {f : ℕ → ℂ} (h0 : f 0 = 0)
    (hs : ∀ i j, p i j = p j i)
    (hf : ∀ i j, 0 < i → 0 < j → f i * f j = f (i+j) * (1 + f i + f j))
    (n : ℕ) :
    diagSum (wt p f) n = line p n * f n +
      2 * ∑ i ∈ range n, p i (n-i) * f i * f n := by
  let g (i : ℕ) := if i=n then (0:ℂ) else p i (n-i) * f i * f n
  let v (i : ℕ) := p i (n-i) - (if i=0 then p 0 n else 0) - (if i=n then p n 0 else 0)
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :
      wt p f (i, n-i) = v i * f n + g i + g (n-i) := by
    have hil : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hi0 : i = 0
    · cases n <;> simp [hi0, wt, v, g, h0]
    by_cases hin : i=n
    · simp [← hin, hi0, wt, v, g, h0]
    simp only [wt, v, g, hi0, hin, show n - i ≠ n by omega, ↓reduceIte,
      Nat.sub_sub_self hil, hs (n-i) i, sub_zero]
    rw [mul_assoc, hf i (n-i) (by omega) (by omega), Nat.add_sub_of_le hil]
    ring
  rw [diagSum, sum_congr rfl hh, sum_add_distrib, sum_add_distrib,
    ← sum_mul, show (∑ i ∈ range (n+1), g (n-i)) = ∑ i ∈ range (n+1), g i from
      sum_range_reflect g (n+1)]
  have hv : (∑ i ∈ range (n+1), v i) = line p n := by
    simp [v, line, sum_sub_distrib, sum_range_succ (fun i => p i (n-i))]
    ring
  have hg : (∑ i ∈ range (n+1), g i) = ∑ i ∈ range n, p i (n-i) * f i * f n := by
    rw [sum_range_succ, show g n = 0 by simp [g], add_zero]
    exact sum_congr rfl fun i hi => by simp [g, (mem_range.mp hi).ne]
  rw [hv, hg, add_assoc, two_mul]

lemma productSummable {f g : ℕ → ℂ} (hf : Summable f) (hg : Summable g) :
    Summable (fun a : ℕ × ℕ => f a.1 * g a.2) :=
  (hf.norm.mul_norm hg.norm).of_norm

lemma by_square {b : ℕ → ℂ} {u : ℂ} (hb : HasSum b u) :
    HasSum (shellSum (fun a => b a.1 * b a.2)) (u * u) :=
  by_max (hb.mul hb (productSummable hb.summable hb.summable)) (fun _ _ => mul_comm _ _)

lemma conv {p : ℕ → ℕ → ℂ} {f a : ℕ → ℂ} {u c : ℂ}
    (h0 : f 0 = 0) (hs : ∀ i j, p i j = p j i)
    (hf : ∀ i j, 0 < i → 0 < j → f i * f j = f (i+j) * (1 + f i + f j))
    (hp : ∀ i n, i < n → p i n - p i (n-i) = c * a i * a n)
    (ht : Summable (wt p f)) (ha : HasSum (fun n => a n * f n) u) :
    HasSum (fun n => line p n * f n - (p n n - c * (a n)^2) * f n ^ 2) (c * (u * u)) := by
  have h := by_max ht.hasSum (by intro i j; simp only [wt, hs i j]; ring)
  have g := by_square ha
  have e := (g.mul_left c).add ((by_add ht.hasSum).sub h)
  rw [sub_self, add_zero] at e
  refine e.congr_fun fun n => ?_
  simp only [diag_wt h0 hs hf, shellSum, wt]
  have hn : (∑ i ∈ range n, p i n * f i * f n) =
      (∑ i ∈ range n, p i (n-i) * f i * f n) +
        c * ∑ i ∈ range n, a i * f i * (a n * f n) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      linear_combination f i * f n * hp i n (mem_range.mp hi)
  linear_combination 2 * hn

/-! ## Two symmetric weights and their finite sums -/

noncomputable def plain (i j : ℕ) : ℂ := (i : ℂ)^2 + (j : ℂ)^2 + i*j

noncomputable def flag (i : ℕ) : ℂ := (↑(i%2) : ℂ)
noncomputable def oddWt (i j : ℕ) : ℂ :=
  flag i * j^2 + flag j * i^2 + 2 * i*j * flag i * flag j

lemma odd_diff (i n : ℕ) (h : i < n) :
    oddWt i n - oddWt i (n-i) =
      4 * (flag i * i) * (flag n * n) := by
  unfold oddWt
  rw [Nat.cast_sub h.le]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    have e : (n-i)%2 = (n%2 + i%2)%2 := by omega
  all_goals norm_num [flag, e, hi, hn]
  all_goals ring

lemma plain_prefix (n k : ℕ) (h : k ≤ n) :
    6 * (∑ i ∈ range k, plain i (n-i)) =
      6*(k:ℂ)*n^2-3*n*k*(k-1)+k*(k-1)*(2*k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, plain, Nat.cast_sub (by omega), Nat.cast_succ]
    linear_combination ih (by omega)

lemma line_plain (n : ℕ) :
    6 * line plain n = 5*(n:ℂ)^3 - 6*n^2 + n := by
  rw [line, show plain 0 n = (n:ℂ)^2 by simp [plain]]
  linear_combination plain_prefix n n le_rfl

lemma flag_e (k : ℕ) : flag (2*k) = 0 := by
  simp [flag]

lemma flag_o (k : ℕ) : flag (2*k+1) = 1 := by
  simp [flag]

lemma sum_flag (k : ℕ) : (∑ i ∈ range (2*k), flag i) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, flag_o, flag_e, ih]
    simp

noncomputable def evenSq (n : ℕ) := (1-flag n) * (n:ℂ)^2

lemma sum_evenSq (k : ℕ) :
    3 * (∑ i ∈ range (2*k+2), evenSq i) = 2 * (k:ℂ) * (k+1) * (2*k+1) := by
  induction k with
  | zero => norm_num [sum_range_succ, evenSq, flag]
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
    rw [evenSq, evenSq, show flag (2*k+2) = 0 by
      rw [← Nat.mul_succ, flag_e], show flag (2*k+3) = 1 by
      rw [show 2*k+3 = 2*(k+1)+1 by omega, flag_o]]
    push_cast
    linear_combination ih

lemma line_even (k : ℕ) : 2 * line oddWt (2*k) = ((2*k:ℕ):ℂ)^3 := by
  have hw (i : ℕ) (hi : i ∈ range (2*k)) :
      oddWt i (2*k-i) = flag i * ((2*k : ℕ):ℂ)^2 := by
    rw [oddWt, show flag (2*k-i) = flag i by
      simp only [flag, show (2*k-i)%2 = i%2 from by have := mem_range.mp hi; omega],
      Nat.cast_sub (mem_range.mp hi).le]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [flag, h]
    ring
  rw [line, sum_congr rfl hw, ← sum_mul, sum_flag, show oddWt 0 (2*k) = 0 by simp [oddWt, flag]]
  push_cast
  ring

lemma line_odd (k : ℕ) : 3 * line oddWt (2*k+1) =
    ((2*k+1:ℕ):ℂ)^3 - ((2*k+1:ℕ):ℂ) := by
  have hw (i : ℕ) (hi : i ∈ range (2*k+2)) :
      oddWt i (2*k+1-i) = evenSq i + evenSq (2*k+1-i) := by
    have h : (2*k+1-i)%2 + i%2 = 1 := by have := mem_range.mp hi; omega
    rcases (show (i%2 = 0 ∧ (2*k+1-i)%2 = 1) ∨ (i%2 = 1 ∧ (2*k+1-i)%2 = 0)
      by omega) with ⟨a,b⟩|⟨a,b⟩ <;> simp [oddWt, evenSq, flag, a, b]
  have he : line oddWt (2*k+1) =
      ∑ i ∈ range (2*k+2), oddWt i (2*k+1-i) := by
    rw [sum_range_succ, line]
    simp [oddWt, flag]
  rw [he, sum_congr rfl hw, sum_add_distrib, show
    (∑ i ∈ range (2*k+2), evenSq (2*k+1-i)) = ∑ i ∈ range (2*k+2), evenSq i from
    sum_range_reflect evenSq (2*k+2), mul_add, sum_evenSq]
  push_cast
  ring

/-! ## Convergence of the Lambert series -/

lemma weight {K : Type*} [RCLike K] {f g : ℕ → K} {b : ℝ}
    (hf : Summable f) (hg : ∀ n, ‖g n‖ ≤ b) :
    Summable (fun n => f n * g n) := by
  exact (hf.norm.mul_right b).of_norm_bounded (fun n => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hg n) (norm_nonneg _)))

lemma weight_limit {K : Type*} [RCLike K] {f g : ℕ → K} {b : K}
    (hf : Summable f) (hg : Tendsto g atTop (𝓝 b)) :
    Summable (fun n => f n * g n) := by
  obtain ⟨C,hC⟩ := hg.norm.bddAbove_range
  exact weight hf (fun n => hC (Set.mem_range_self n))

noncomputable def L (z : ℂ) (n : ℕ) := z^n / (1 - z^n)
noncomputable def U (z : ℂ) := ∑' n : ℕ, (n:ℂ)*L z n
noncomputable def V (z : ℂ) := ∑' n : ℕ, (n:ℂ)^3*L z n
noncomputable def Uo (z : ℂ) := ∑' n : ℕ, (flag n*n)*L z n
noncomputable def Vo (z : ℂ) := ∑' n : ℕ, (flag n*n^3)*L z n
noncomputable def Udot (z : ℂ) := ∑' n : ℕ, (n:ℂ)^2*(L z n + L z n ^ 2)
noncomputable def E (z : ℂ) := 1 - 24*U z
noncomputable def J (z : ℂ) := 1 + 240*V z

lemma L_zero (z : ℂ) : L z 0 = 0 := by simp [L]

lemma L_nonzero {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    1 - z^n ≠ 0 := by
  have h : ‖z^n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hn.ne'
  exact sub_ne_zero.mpr (fun he => by simp [← he] at h)

lemma L_mul {z : ℂ} (hz : ‖z‖ < 1) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    L z i * L z j = L z (i+j) * (1 + L z i + L z j) := by
  unfold L
  field_simp [L_nonzero hz hi, L_nonzero hz hj, L_nonzero hz (add_pos hi hj)]
  ring

lemma L_sum {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℂ)^k * L z n) := by
  have h : Tendsto (fun n : ℕ => (1-z^n)⁻¹) atTop (𝓝 ((1-(0:ℂ))⁻¹)) :=
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz)).inv₀ (by norm_num)
  refine (weight_limit (K := ℂ) (summable_pow_mul_geometric_of_norm_lt_one k hz) h).congr fun n => ?_
  rw [L, div_eq_mul_inv, mul_assoc]

lemma Ls {z : ℂ} (hz : ‖z‖ < 1) : Summable (L z) :=
  (L_sum hz 0).congr (fun n => by simp)

lemma Us {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n : ℕ => (n:ℂ) * L z n) :=
  (L_sum hz 1).congr (fun n => by simp)

lemma flag_bound (n : ℕ) : ‖flag n‖ ≤ 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [flag, h]

lemma Uos {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (flag n*n) * L z n) :=
  (weight (K := ℂ) (Us hz) flag_bound).congr (fun n => by ring)

lemma Vos {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (flag n*n^3) * L z n) :=
  (weight (K := ℂ) (L_sum hz 3) flag_bound).congr (fun n => by ring)

lemma plainS {z : ℂ} (hz : ‖z‖ < 1) : Summable (wt plain (L z)) := by
  refine (((productSummable (L_sum hz 2) (Ls hz)).add
    (productSummable (Ls hz) (L_sum hz 2))).add
    (productSummable (Us hz) (Us hz))).congr fun a => ?_
  unfold wt plain
  ring

lemma oddS {z : ℂ} (hz : ‖z‖ < 1) : Summable (wt oddWt (L z)) := by
  have hs := weight (K := ℂ) (Ls hz) flag_bound
  refine (((productSummable hs (L_sum hz 2)).add
    (productSummable (L_sum hz 2) hs)).add
    ((productSummable (Uos hz) (Uos hz)).mul_left 2)).congr fun a => ?_
  unfold wt oddWt
  ring

/-! ## The differential identity and the level two identity -/

lemma ram_sum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n:ℂ)^2*(L z n + L z n ^ 2))
      ((5*V z + U z)/6 - 2 * (U z * U z)) := by
  have hc := conv (p := plain) (c := 2) (u := U z) (a := fun i => (i:ℂ))
    (L_zero z) (by intro i j; unfold plain; ring) (L_mul hz)
    (by intro i n h; unfold plain; rw [Nat.cast_sub h.le]; ring)
    (plainS hz) (Us hz).hasSum
  refine ((((L_sum hz 3).hasSum.mul_left 5).add
    (Us hz).hasSum).div_const 6 |>.sub hc).congr_fun fun n => ?_
  rw [show plain n n = 3 * (n:ℂ)^2 by unfold plain; ring]
  linear_combination L z n / 6 * line_plain n

lemma ram {z : ℂ} (hz : ‖z‖ < 1) :
    -288 * Udot z = E z ^ 2 - J z := by
  rw [Udot, (ram_sum hz).tsum_eq, E, J]
  ring

lemma take_even {f : ℕ → ℂ} {v : ℂ} (h : HasSum (fun k => f (2*k)) v) :
    HasSum (fun k => f k - flag k * f k) v := by
  nth_rw 1 [← add_zero v]
  exact HasSum.even_add_odd (by simpa only [flag_e, zero_mul, sub_zero] using h) (by simp [flag_o])

lemma sq_disk {z : ℂ} (hz : ‖z‖ < 1) : ‖z^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by decide)

lemma L_even (z : ℂ) (n : ℕ) : L z (2*n) = L (z^2) n := by
  simp only [L, pow_mul]

lemma Uo_eq {z : ℂ} (hz : ‖z‖ < 1) : Uo z = U z - 2 * U (z^2) := by
  have ht : HasSum (fun k : ℕ => ((2*k:ℕ):ℂ)*L z (2*k)) (2 * U (z^2)) := by
    simpa only [U, Nat.cast_mul, Nat.cast_ofNat, L_even, mul_assoc] using
      (Us (sq_disk hz)).hasSum.mul_left 2
  exact (((Us hz).hasSum.sub
    (take_even (f := fun n : ℕ => (n:ℂ)*L z n) ht)).congr_fun
      (g := fun n : ℕ => flag n * n * L z n) (fun n => by ring)).tsum_eq

lemma Vo_eq {z : ℂ} (hz : ‖z‖ < 1) : Vo z = V z - 8 * V (z^2) := by
  have ht : HasSum (fun k : ℕ => ((2*k:ℕ):ℂ)^3 * L z (2*k)) (8 * V (z^2)) := by
    refine ((L_sum (sq_disk hz) 3).hasSum.mul_left 8).congr_fun fun k => ?_
    norm_num [L_even, mul_pow, mul_assoc]
  exact (((L_sum hz 3).hasSum.sub
    (take_even (f := fun n : ℕ => (n:ℂ)^3 * L z n) ht)).congr_fun
      (g := fun n : ℕ => flag n * n^3 * L z n) (fun n => by ring)).tsum_eq

lemma line_oddWt (n : ℕ) : 6*line oddWt n =
    3*(n:ℂ)^3 - flag n * n^3 - 2 * (flag n * n) := by
  rcases (show (∃ k, n = 2*k) ∨ (∃ k, n = 2*k+1) from by
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · exact Or.inl ⟨n/2,by omega⟩
    · exact Or.inr ⟨n/2,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  all_goals simp only [flag_e, flag_o]
  all_goals first | linear_combination 3 * line_even k | linear_combination 2 * line_odd k

lemma odd_conv {z : ℂ} (hz : ‖z‖ < 1) :
    (3 * V z - Vo z - 2 * Uo z) / 6 = 4 * (Uo z * Uo z) := by
  have hc := conv (p := oddWt) (c := 4) (u := Uo z) (a := fun i => flag i * i)
    (L_zero z) (by intro i j; unfold oddWt; ring) (L_mul hz)
    odd_diff (oddS hz) (Uos hz).hasSum
  have hm := ((((L_sum hz 3).hasSum.mul_left 3).sub (Vos hz).hasSum).sub
    ((Uos hz).hasSum.mul_left 2)).div_const 6
  refine (hm.congr_fun ?_).unique hc
  intro n
  have hd : oddWt n n = 4 * (flag n * n)^2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [oddWt, flag, h]
    ring
  linear_combination L z n / 6 * line_oddWt n - (L z n)^2 * hd

lemma level_two {z : ℂ} (hz : ‖z‖ < 1) :
    5 * (2*E (z^2) - E z)^2 = J z + 4*J (z^2) := by
  have h := odd_conv hz
  rw [Vo_eq hz, Uo_eq hz] at h
  unfold E J
  linear_combination -720 * h

/-! ## Twists by minus one and i -/

lemma L_neg {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    L (-z) n = L z n - 2 * flag n * L z n + 2 * flag n * L (z^2) n := by
  rcases n.even_or_odd with he | ho
  · simp [L, flag, Nat.even_iff.mp he, he.neg_pow]
  have hp : 0 < n := ho.pos
  simp only [L, flag, Nat.odd_iff.mp ho, Nat.cast_one]
  field_simp [L_nonzero hz hp, L_nonzero (sq_disk hz) hp,
    L_nonzero (show ‖-z‖ < 1 by rwa [norm_neg]) hp]
  rw [ho.neg_pow, pow_right_comm z 2 n]
  ring

lemma E_neg {z : ℂ} (hz : ‖z‖ < 1) :
    E (-z) = -E z + 6*E (z^2) - 4*E ((z^2)^2) := by
  have h : U (-z) = U z - 2*Uo z + 2*Uo (z^2) := by
    refine ((((Us hz).hasSum.sub ((Uos hz).hasSum.mul_left 2)).add
      ((Uos (sq_disk hz)).hasSum.mul_left 2)).congr_fun
      (g := fun n : ℕ => (n:ℂ)*L (-z) n) ?_).tsum_eq
    exact fun n => by linear_combination (n:ℂ) * L_neg hz n
  simp only [E, h, Uo_eq hz, Uo_eq (sq_disk hz)]
  ring

lemma J_neg {z : ℂ} (hz : ‖z‖ < 1) :
    J (-z) = -J z + 18*J (z^2) - 16*J ((z^2)^2) := by
  have h : V (-z) = V z - 2*Vo z + 2*Vo (z^2) := by
    refine ((((L_sum hz 3).hasSum.sub ((Vos hz).hasSum.mul_left 2)).add
      ((Vos (sq_disk hz)).hasSum.mul_left 2)).congr_fun
      (g := fun n : ℕ => (n:ℂ)^3*L (-z) n) ?_).tsum_eq
    exact fun n => by linear_combination (n:ℂ)^3 * L_neg hz n
  simp only [J, h, Vo_eq hz, Vo_eq (sq_disk hz)]
  ring

open Complex
open scoped ComplexConjugate

noncomputable def lr (t : ℝ) (n : ℕ) := t^n / (1 - t^n)
noncomputable def er (t : ℝ) := 1 - 24 * ∑' n : ℕ, (n:ℝ) * lr t n
noncomputable def jr (t : ℝ) := 1 + 240 * ∑' n : ℕ, (n:ℝ)^3 * lr t n
noncomputable def dr (t : ℝ) := -24 * ∑' n : ℕ, (n:ℝ)^2 * (lr t n + lr t n^2)

lemma E_real (t : ℝ) : E t = (er t : ℂ) := by
  simp [E, er, U, L, lr, ofReal_tsum]

lemma J_real (t : ℝ) : J t = (jr t : ℂ) := by
  simp [J, jr, V, L, lr, ofReal_tsum]

lemma dr_real (t : ℝ) : (dr t : ℂ) = -24 * Udot t := by
  simp [dr, Udot, L, lr, ofReal_tsum]

lemma E_conj (z : ℂ) : conj (E z) = E (conj z) := by
  simp [E, U, L, conj_tsum, map_ofNat]

lemma J_conj (z : ℂ) : conj (J z) = J (conj z) := by
  simp [J, V, L, conj_tsum, map_ofNat]

lemma disk_real {t : ℝ} (ht : |t| < 1) : ‖(t:ℂ)‖ < 1 := by
  simpa using ht

lemma ram_real {t : ℝ} (ht : |t| < 1) : 12 * dr t = er t ^ 2 - jr t := by
  apply Complex.ofReal_injective
  push_cast
  rw [dr_real, ← E_real, ← J_real, ← ram (disk_real ht)]
  ring

lemma level_real {t : ℝ} (ht : |t| < 1) :
    5 * (2*er (t^2) - er t)^2 = jr t + 4*jr (t^2) := by
  exact_mod_cast (show 5 * (2*(er (t^2) : ℂ) - er t)^2 = jr t + 4*(jr (t^2):ℂ) by
    simpa only [← Complex.ofReal_pow, E_real, J_real] using level_two (disk_real ht))

lemma er_neg {t : ℝ} (ht : |t| < 1) :
    er (-t) = -er t + 6 * er (t^2) - 4 * er ((t^2)^2) := by
  exact_mod_cast (show (er (-t) : ℂ) = -(er t : ℂ) + 6 * er (t^2) - 4 * er ((t^2)^2) by
    simpa only [← ofReal_pow, ← ofReal_neg, E_real] using E_neg (disk_real ht))

lemma jr_neg {t : ℝ} (ht : |t| < 1) :
    jr (-t) = -jr t + 18 * jr (t^2) - 16 * jr ((t^2)^2) := by
  exact_mod_cast (show (jr (-t) : ℂ) = -(jr t : ℂ) + 18 * jr (t^2) - 16 * jr ((t^2)^2) by
    simpa only [← ofReal_pow, ← ofReal_neg, J_real] using J_neg (disk_real ht))

noncomputable def mass (r : ℝ) := (4 * er (((r^2)^2)^2) - er (r^2)) / 3
noncomputable def gap (r : ℝ) :=
  er (r^2) - 4 * er ((r^2)^2) + 4 * er (((r^2)^2)^2)
noncomputable def slope (r : ℝ) :=
  (-er (r^2) + 5 * er ((r^2)^2) - 4 * er (((r^2)^2)^2)) / 3
noncomputable def amp (r : ℝ) := -(E (I*r)).im / 24
noncomputable def bell (r : ℝ) := (J (I*r)).im / 240

lemma disk_I {r : ℝ} (hr : |r| < 1) : ‖I*r‖ < 1 := by simpa using hr

lemma iz_sq (r : ℝ) : (I*r)^2 = ((-(r^2):ℝ):ℂ) := by
  simp [mul_pow]

lemma er_twist {r : ℝ} (hr : |r| < 1) :
    (E (I*r)).re = 3 * er (-(r^2)) - 2 * er ((r^2)^2) := by
  have h := E_neg (disk_I hr)
  rw [← show conj (I*r) = -(I*r) by simp, ← E_conj, iz_sq, ← ofReal_pow,
    neg_sq, E_real, E_real] at h
  norm_num [Complex.ext_iff] at h
  linarith only [h]

lemma jr_twist {r : ℝ} (hr : |r| < 1) :
    (J (I*r)).re = 9 * jr (-(r^2)) - 8 * jr ((r^2)^2) := by
  have h := J_neg (disk_I hr)
  rw [← show conj (I*r) = -(I*r) by simp, ← J_conj, iz_sq, ← ofReal_pow,
    neg_sq, J_real, J_real] at h
  norm_num [Complex.ext_iff] at h
  linarith only [h]

lemma level_twist {r : ℝ} (hr : |r| < 1) :
    5 * ((2*er ((r^2)^2) - er (-(r^2)))^2 - (24 * amp r)^2) =
      13*jr (-(r^2)) - 8*jr ((r^2)^2) ∧
    bell r = amp r * (2*er ((r^2)^2) - er (-(r^2))) := by
  have h := level_two (disk_I hr)
  rw [iz_sq, E_real, J_real] at h
  norm_num [Complex.ext_iff, sq, er_twist hr, jr_twist hr] at h
  simp only [amp, bell, sq]
  constructor <;> linarith only [h.1, h.2]

/-! ## Elimination in the modular system -/

lemma sq_real {r : ℝ} (hr : |r| < 1) : |r^2| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hr (by decide)

lemma bell_eq {r : ℝ} (hr : |r| < 1) : bell r = amp r * gap r := by
  rw [(level_twist hr).2, er_neg (sq_real hr), gap]
  ring

lemma core {r : ℝ} (hr : |r| < 1) :
    mass r ^ 2 - gap r ^ 2 = 64 * amp r ^ 2 ∧
    (16 * dr (((r^2)^2)^2) - dr (r^2))/3 = slope r * mass r ∧
    dr (r^2) - 8*dr ((r^2)^2) + 16*dr (((r^2)^2)^2) =
      slope r * gap r - 32*amp r ^ 2 ∧
    (-dr (r^2) + 10*dr ((r^2)^2) - 16*dr (((r^2)^2)^2))/3 =
      slope r ^ 2/2 + 8*amp r ^ 2 := by
  have hq := sq_real hr
  have h := And.intro (level_real (show |-(r^2)| < 1 by rwa [abs_neg])) (level_twist hr).1
  simp only [er_neg hq, jr_neg hq, neg_sq, mass, gap, slope] at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [h.1, h.2, level_real hq, level_real (sq_real hq),
      ram_real hq, ram_real (sq_real hq), ram_real (sq_real (sq_real hq))]

/-! ## Inversion and the boundary values -/

lemma poly_sigma {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    (∑' n : ℕ, (n:ℂ)^k * L z n) =
    ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * z ^ (n:ℕ) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hz k, (L_sum hz k).tsum_eq_zero_add]
  rw [L_zero, mul_zero, zero_add, tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (n:ℂ)^k * z^n / (1-z^n))]
  exact tsum_congr fun n => (mul_div_assoc _ _ _).symm

open scoped Real

lemma E_bridge (τ : UpperHalfPlane) :
    EisensteinSeries.E2 τ = E (cexp (2*π*I*τ)) := by
  rw [EisensteinSeries.E2_eq_tsum_cexp, E, U,
    ← poly_sigma (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ) 1]
  simp only [pow_one]

lemma E_invert (τ : UpperHalfPlane) :
    EisensteinSeries.E2 (ModularGroup.S • τ) =
      (τ:ℂ)^2 * EisensteinSeries.E2 τ - 6*I*τ/π := by
  have ht : (τ:ℂ) ≠ 0 := τ.ne_zero
  simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
  rw [EisensteinSeries.G2_S_transform τ]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

lemma E_imag (t : ℝ) :
    E (cexp (2*π*I*(I*t))) = (er (Real.exp (-2*π*t)) : ℂ) := by
  rw [show (2:ℂ)*π*I*(I*t) = ↑(-2*π*t:ℝ) by
    push_cast
    linear_combination 2*π*t * I_sq, ← ofReal_exp, E_real]

lemma invert_real {t : ℝ} (ht : 0 < t) :
    er (Real.exp (-2*π*t⁻¹)) + t^2 * er (Real.exp (-2*π*t)) = 6*t/π := by
  let τ : UpperHalfPlane := ⟨I*t, by simpa using ht⟩
  have hτ : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = I*(↑(t⁻¹):ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    simp [τ, mul_comm]
  have h := E_invert τ
  rw [E_bridge, E_bridge, hτ, show (τ:ℂ) = I*t by rfl, E_imag, E_imag, mul_pow, I_sq,
    mul_assoc (6:ℂ) I (I*t), ← mul_assoc I I, I_mul_I] at h
  apply Complex.ofReal_injective
  push_cast
  linear_combination h

noncomputable def nome := Real.exp (-π/2)

lemma nome_pos : 0 < nome := Real.exp_pos _

lemma nome_small : nome < 1 / 3 := by
  rw [nome, show -π/2 = -(π/4+π/4) by ring, Real.exp_neg, Real.exp_add]
  rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
  nlinarith [Real.add_one_le_exp (π/4), Real.pi_gt_three]

lemma nome_boundary : gap nome = 0 ∧ slope nome = 1/π := by
  have a := invert_real (t := 1) (by norm_num)
  have b := invert_real (t := 1/2) (by norm_num)
  norm_num [gap, slope, nome, ← Real.exp_nat_mul] at a b ⊢
  ring_nf at a b ⊢
  constructor <;> linarith only [a,b]

/-! ## Positivity from odd terms and paired residues modulo four -/

lemma x_ge {q : ℝ} (h0 : 0 ≤ q) (h : q < 1) : 1 ≤ 2*er (q^2) - er q := by
  have hd := disk_real (show |q| < 1 by rwa [abs_of_nonneg h0])
  have eu : (↑(2*er (q^2) - er q) : ℂ) = 1 + 24 * Uo q := by
    simp only [ofReal_sub, ofReal_mul, ofReal_ofNat, ← E_real, ofReal_pow, E, Uo_eq hd]
    ring
  have re := congrArg Complex.re eu
  simp [Complex.mul_re, Uo, Complex.re_tsum (Uos hd)] at re
  rw [re]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) (tsum_nonneg fun n => ?_))
  simp [flag, show L (↑q) n = (lr q n : ℂ) by simp [lr, L]]
  exact mul_nonneg (by positivity) (div_nonneg (pow_nonneg h0 _) (sub_nonneg.mpr (pow_le_one₀ h0 h.le)))

lemma mass_pos {r : ℝ} (hr : |r| < 1) : 0 < mass r := by
  have h1 := x_ge (sq_nonneg r) (lt_of_abs_lt (sq_real hr))
  have h2 := x_ge (sq_nonneg (r^2)) (lt_of_abs_lt (sq_real (sq_real hr)))
  unfold mass; linarith

noncomputable def aim (r : ℝ) (n : ℕ) := ((n:ℂ)*L (I*r) n).im

lemma aim_even (r : ℝ) (k : ℕ) : aim r (2*k) = 0 := by
  rw [aim, L_even, iz_sq, show L (↑(-(r^2) : ℝ)) k = (lr (-(r^2)) k : ℂ) by simp [L,lr]]
  simp

lemma aim_odd (r : ℝ) (n : ℕ) (b : ℝ) (hb : I^n = I*b) :
    aim r n = n * (b*r^n / (1 + (b*r^n)^2)) := by
  rw [aim, L, mul_pow, hb]
  simp [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, ← ofReal_pow]
  exact Or.inl (by rw [sq])

lemma aim_pair {r : ℝ} (h : 0 < r) (h' : r < 1/3) (k : ℕ) :
    0 < aim r (4*k+1) + aim r (4*k+3) := by
  have i4 : I^4 = 1 := by norm_num [show I^4 = (I^2)^2 by ring, I_sq]
  rw [aim_odd r _ 1 (by rw [pow_add,pow_mul,i4]; simp),
    aim_odd r _ (-1) (by rw [pow_add,pow_mul,i4, pow_succ I 2,I_sq]; simp)]
  simp only [one_mul, neg_one_mul, neg_sq, neg_div, mul_neg, ← sub_eq_add_neg, sub_pos]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity),
    show 4*k+3 = 4*k+1+2 by omega, pow_add]
  have hp : 1+(r^(4*k+1))^2 ≤ 2 := by
    linarith [pow_le_one₀ (pow_nonneg h.le (4*k+1)) (pow_le_one₀ h.le (by linarith)) (n := 2)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  rw [mul_one, mul_comm _ (r^2), ← mul_assoc, mul_right_comm _ _ (2 : ℝ)]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  push_cast
  nlinarith [mul_lt_mul_of_pos_left (show r^2 < 1/9 by nlinarith) (show 0 < (4*(k:ℝ)+1+2) by positivity)]

lemma split_oe {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun k => f (2*k)) ∧ Summable (fun k => f (2*k+1)) ∧
    ∑' k, f (2*k) + ∑' k, f (2*k+1) = ∑' k, f k := by
  have e : Summable (fun k => f (2*k)) :=
    hf.comp_injective (i := fun k => 2*k) (by intro i j hij; dsimp at hij; omega)
  have o : Summable (fun k => f (2*k+1)) :=
    hf.comp_injective (i := fun k => 2*k+1) (by intro i j hij; dsimp at hij; omega)
  exact ⟨e, o, tsum_even_add_odd e o⟩

lemma amp_pos {r : ℝ} (h : 0 < r) (h' : r < 1/3) : 0 < amp r := by
  have hs : HasSum (aim r) (U (I*r)).im :=
    hasSum_im (Us (disk_I (show |r| < 1 by rw [abs_of_pos h]; linarith))).hasSum
  suffices hh : 0 < ∑' k, aim r k by
    rw [hs.tsum_eq] at hh
    simp [amp, E, Complex.mul_im]
    exact hh
  obtain ⟨_, o, t⟩ := split_oe hs.summable
  obtain ⟨oe, oo, s⟩ := split_oe o
  rw [← t, ← s, ← oe.tsum_add oo]
  simp only [aim_even, tsum_zero, zero_add]
  have pp (k : ℕ) : 0 < aim r (2*(2*k)+1) + aim r (2*(2*k+1)+1) := by
    convert aim_pair h h' k using 3 <;> omega
  exact (oe.add oo).tsum_pos (fun k => (pp k).le) 0 (pp 0)

/-! ## Termwise differentiation of the weight two Lambert series -/

noncomputable def dL (n : ℕ) (t : ℝ) := (n:ℝ)^2 * t^(n-1) / (1-t^n)^2

lemma denom {r t : ℝ} (ht : |t| < r) (hr : r ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    1 - r < 1 - t^n := by
  have hh : |t|^n ≤ |t| := pow_le_of_le_one (abs_nonneg _) (ht.le.trans hr) hn
  exact sub_lt_sub_left ((le_abs_self _).trans_lt (by rw [abs_pow]; exact hh.trans_lt ht)) 1

lemma term_diff {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    HasDerivAt (fun r => (n:ℝ)*lr r n) (dL n t) t := by
  by_cases hn : n = 0
  · simp [hn,dL, hasDerivAt_const]
  have hne : 1-t^n ≠ 0 := by linarith [denom ht le_rfl hn]
  convert ((hasDerivAt_pow n t).div ((hasDerivAt_pow n t).const_sub 1) hne).const_mul (n:ℝ) using 1 <;> first | rfl | unfold dL; ring

lemma dL_le {r t : ℝ} (ht : |t| < r) (hr : r < 1) (n : ℕ) :
    ‖dL n t‖ ≤ ((n:ℝ)^2 * r^n) / r / (1-r)^2 := by
  by_cases hn : n = 0
  · simp [dL,hn]
  have hr0 := (abs_nonneg t).trans_lt ht
  have hd := denom ht hr.le hn
  rw [dL, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow t,
    abs_of_nonneg (sq_nonneg (1-t^n)), mul_div_assoc _ (r^n), show r^n / r = r^(n-1) by
      rw [div_eq_iff hr0.ne', ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]]
  have h₁ := sub_pos.mpr hr
  gcongr

lemma er_diff {t : ℝ} (ht : |t| < 1) :
    HasDerivAt er (-24 * ∑' n, dL n t) t := by
  obtain ⟨r,htr,hr⟩ := exists_between ht
  have hp := (abs_nonneg t).trans_lt htr
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
    (by rwa [Real.norm_eq_abs, abs_of_pos hp])).div_const r).div_const ((1-r)^2)
  have h0 : Summable (fun n : ℕ => (n:ℝ)*lr 0 n) := by
    convert (summable_zero : Summable (fun _ : ℕ => (0:ℝ))) using 1
    funext n; cases n <;> simp [lr]
  have hh := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) x => (n:ℝ)*lr x n)
    (g' := dL) hs (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo
    (fun n x hx => term_diff ((abs_lt.mpr hx).trans hr) n)
    (fun n x hx => dL_le (abs_lt.mpr hx) hr n) (by exact ⟨neg_lt_zero.mpr hp,hp⟩) h0
    (show t ∈ Set.Ioo (-r) r from abs_lt.mp htr)
  rw [neg_mul]; exact (hh.const_mul 24).const_sub 1

lemma er_rate {t : ℝ} (ht : |t| < 1) :
    t * (-24 * ∑' n, dL n t) = dr t := by
  rw [dr, mul_left_comm, ← tsum_mul_left]
  congr 1; apply tsum_congr; intro n
  by_cases hn : n = 0
  · simp [hn, dL]
  have hd : 1-t^n ≠ 0 := by linarith [denom ht le_rfl hn]
  rw [dL, ← mul_div_assoc, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), lr]
  field_simp; ring

/-! ## Euler derivative D = (x/2) d/dx -/

section

def HasD (f : ℝ → ℝ) (y x : ℝ) : Prop := ∃ d, HasDerivAt f d x ∧ x*d = 2*y

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.add (hf : HasD f a x) (hg : HasD g b x) :
    HasD (fun r => f r + g r) (a+b) x := by
  obtain ⟨d, hd, h⟩ := hf
  obtain ⟨e, he, k⟩ := hg
  exact ⟨_, hd.add he, by rw [mul_add, h, k, mul_add]⟩

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.sub (hf : HasD f a x) (hg : HasD g b x) :
    HasD (fun r => f r - g r) (a-b) x := by
  obtain ⟨d, hd, h⟩ := hf
  obtain ⟨e, he, k⟩ := hg
  exact ⟨_, hd.sub he, by rw [mul_sub, h, k, mul_sub]⟩

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.mul (hf : HasD f a x) (hg : HasD g b x) :
    HasD (fun r => f r * g r) (a*g x + f x*b) x := by
  obtain ⟨d, hd, h⟩ := hf
  obtain ⟨e, he, k⟩ := hg
  refine ⟨_, hd.mul he, ?_⟩
  linear_combination (g x)*h + (f x)*k

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.div (hf : HasD f a x) (hg : HasD g b x) (hg0 : g x ≠ 0) :
    HasD (fun r => f r / g r) ((a*g x - f x*b) / g x^2) x := by
  obtain ⟨d, hd, h⟩ := hf
  obtain ⟨e, he, k⟩ := hg
  refine ⟨_, hd.div he hg0, ?_⟩
  rw [← mul_div_assoc, ← mul_div_assoc]; congr 1; linear_combination (g x)*h - (f x)*k

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.scale (hf : HasD f a x) (c : ℝ) :
    HasD (fun r => c * f r) (c*a) x :=
  let ⟨_, H, h⟩ := hf
  ⟨_, H.const_mul c, by rw [mul_left_comm, h, mul_left_comm]⟩

lemma HasD.over (hf : HasD f a x) (c : ℝ) :
    HasD (fun r => f r / c) (a/c) x :=
  let ⟨_, H, h⟩ := hf
  ⟨_, H.div_const c, by rw [← mul_div_assoc, h, mul_div_assoc]⟩

lemma HasD.squared (hf : HasD f a x) : HasD (fun r => f r ^ 2) (2 * f x * a) x := by
  simpa only [sq, show a*f x + f x*a = 2*f x*a by ring] using hf.mul hf

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.convert (hf : HasD f a x) (e : a = b) : HasD f b x := e ▸ hf

lemma HasD.const (c x : ℝ) : HasD (fun _ => c) 0 x :=
  ⟨_, hasDerivAt_const x c, by ring⟩

lemma HasD.cont (hf : HasD f a x) : ContinuousAt f x :=
  let ⟨_, H, _⟩ := hf
  H.continuousAt

lemma HasD.at_pos (hf : HasD f a x) (hx : 0 < x) : HasDerivAt f (2*a/x) x :=
  let ⟨d, H, h⟩ := hf
  ((div_eq_iff hx.ne').mpr (by rw [mul_comm d, h] : 2*a = d*x)).symm ▸ H

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.eisenstein (hf : HasD f (a*f x) x) (h : |f x| < 1) :
    HasD (fun r => er (f r)) (a*dr (f x)) x := by
  obtain ⟨d, hd, k⟩ := hf
  refine ⟨_, (er_diff h).comp x hd, ?_⟩
  rw [mul_left_comm x, k, ← er_rate h]; ring

end

lemma at_levels {x : ℝ} (hx : |x| < 1) :
    HasD (fun r => er (r^2)) (dr (x^2)) x ∧
    HasD (fun r => er ((r^2)^2)) (2*dr ((x^2)^2)) x ∧
    HasD (fun r => er (((r^2)^2)^2)) (4*dr (((x^2)^2)^2)) x := by
  have d : HasD (fun r => r^2) (1*x^2) x :=
    ⟨_, hasDerivAt_pow 2 x, by norm_num; ring⟩
  have d2 : HasD (fun r => (r^2)^2) (2*(x^2)^2) x := d.squared.convert (by ring)
  have d4 : HasD (fun r => ((r^2)^2)^2) (4*((x^2)^2)^2) x := d2.squared.convert (by ring)
  exact ⟨(HasD.eisenstein (a:=1) d (sq_real hx)).convert (one_mul _),
    HasD.eisenstein (a:=2) d2 (sq_real (sq_real hx)),
    HasD.eisenstein (a:=4) d4 (sq_real (sq_real (sq_real hx)))⟩

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.neg (hf : HasD f a x) : HasD (fun r => -f r) (-a) x :=
  let ⟨_, H, h⟩ := hf
  ⟨_, H.neg, by rw [mul_neg, h, mul_neg]⟩

end

/-! ## The map to the unit interval -/

lemma systemD {x : ℝ} (hx : |x| < 1) :
    HasD mass (slope x * mass x) x ∧
    HasD gap (slope x * gap x - 32 * amp x ^ 2) x ∧
    HasD slope (slope x ^ 2 / 2 + 8 * amp x ^ 2) x := by
  obtain ⟨d,e,f⟩ := at_levels hx
  obtain ⟨_,m,c,s⟩ := core hx
  refine ⟨(((f.scale 4).sub d).over 3).convert ?_,
    ((d.sub (e.scale 4)).add (f.scale 4)).convert ?_,
    (((d.neg.add (e.scale 5)).sub (f.scale 4)).over 3).convert ?_⟩
  all_goals linarith

noncomputable def w (r : ℝ) := 8 * amp r / mass r

lemma nome_lt : nome < 1 := by linarith [nome_small]

lemma in_disk {x : ℝ} (hx : x ∈ Set.Icc 0 nome) : |x| < 1 := by
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans_lt nome_lt

lemma ratioD {x : ℝ} (hx : |x| < 1) :
    HasD (fun r => gap r / mass r) (-(32*amp x^2 / mass x)) x := by
  obtain ⟨m, c, _⟩ := systemD hx
  have h := (mass_pos hx).ne'
  apply (c.div m h).convert
  field_simp; ring

lemma gap_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : 0 < gap x := by
  have h : StrictAntiOn (fun r => gap r / mass r) (Set.Icc 0 nome) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (ratioD (in_disk ht)).cont.continuousWithinAt) ?_
    rw [interior_Icc]; intro t ht
    have hd := in_disk (Set.Ioo_subset_Icc_self ht)
    rw [((ratioD hd).at_pos ht.1).deriv]
    have hp := amp_pos ht.1 (ht.2.trans nome_small)
    have hm := mass_pos hd
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (by positivity))) ht.1
  have hy := Set.Ioo_subset_Icc_self hx
  have hh := h hy (Set.right_mem_Icc.mpr nome_pos.le) hx.2
  dsimp only at hh
  rw [nome_boundary.1, zero_div, lt_div_iff₀ (mass_pos (in_disk hy)), zero_mul] at hh
  exact hh

lemma origin : mass 0 = 1 ∧ gap 0 = 1 ∧ slope 0 = 0 ∧ amp 0 = 0 ∧ w 0 = 0 := by
  have e0 : er 0 = 1 := by
    have h (n : ℕ) : (n:ℝ) * lr 0 n = 0 := by cases n <;> simp [lr]
    simp [er, h]
  have hh : E 0 = 1 := by simpa only [ofReal_zero, e0,ofReal_one] using E_real 0
  norm_num [mass, gap, slope, amp, w, e0, hh]

lemma amp_sqrt {x : ℝ} (h : 0 ≤ x) (h' : x < 1/3) :
    amp x = Real.sqrt ((mass x^2 - gap x^2)/64) := by
  have ha : 0 ≤ amp x := h.eq_or_lt.elim
    (fun e => by rw [← e,origin.2.2.2.1]) (fun h₁ => (amp_pos h₁ h').le)
  have hx : |x| < 1 := by rw [abs_of_nonneg h]; linarith
  rw [(core hx).1, mul_div_cancel_left₀ _ (by norm_num : (64:ℝ) ≠ 0), Real.sqrt_sq ha]

lemma amp_cont : ContinuousOn amp (Set.Icc 0 nome) := by
  refine ContinuousOn.congr (f := fun x => Real.sqrt ((mass x^2-gap x^2)/64)) ?_
    (fun x hx => amp_sqrt hx.1 (hx.2.trans_lt nome_small))
  intro x hx
  obtain ⟨m,c,_⟩ := systemD (in_disk hx)
  exact (((m.cont.pow 2).sub (c.cont.pow 2)).div_const 64).sqrt.continuousWithinAt

lemma ampD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD amp ((slope x + gap x/2)*amp x) x := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  obtain ⟨m,c,_⟩ := systemD hd
  have h := amp_pos hx.1 (hx.2.trans nome_small)
  have hq := (m.squared.sub c.squared).over 64
  have hn : (mass x^2 - gap x^2) / 64 ≠ 0 := by rw [(core hd).1]; positivity
  have ee : amp =ᶠ[𝓝 x] (fun t => Real.sqrt ((mass t^2 - gap t^2)/64)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact amp_sqrt ht.1.le (ht.2.trans nome_small)
  refine ⟨_, (((hq.at_pos hx.1).sqrt hn).congr_of_eventuallyEq ee), ?_⟩
  rw [← amp_sqrt hx.1.le (hx.2.trans nome_small)]
  have hx0 := hx.1.ne'
  field_simp
  linear_combination (2*slope x)*(core hd).1

lemma wD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD w (gap x * w x / 2) x := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  have hm := (mass_pos hd).ne'
  apply (((ampD hx).scale 8).div (systemD hd).1 hm).convert
  unfold w; field_simp; ring

lemma w_cont : ContinuousOn w (Set.Icc 0 nome) :=
  (continuousOn_const.mul amp_cont).div (fun _ hx =>
    (systemD (in_disk hx)).1.cont.continuousWithinAt) (fun _ hx => (mass_pos (in_disk hx)).ne')

lemma w_nome : w nome = 1 := by
  have h := in_disk (Set.right_mem_Icc.mpr nome_pos.le)
  have h1 := (core h).1
  rw [nome_boundary.1] at h1
  rw [w, div_eq_iff (mass_pos h).ne', one_mul]
  nlinarith [mass_pos h, amp_pos nome_pos nome_small]

lemma w_interval {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : 0 < w x ∧ w x < 1 := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  have hp := amp_pos hx.1 (hx.2.trans nome_small)
  have hm := mass_pos hd
  rw [w, div_lt_iff₀ hm, one_mul]
  refine ⟨by positivity,?_⟩
  nlinarith [(core hd).1, sq_pos_of_pos (gap_pos hx)]

/-! ## Locally convergent sums of powers -/

section

variable {ι : Type} {a b : ι → ℝ} {p : ι → ℕ} {x : ℝ}

noncomputable def series (a : ι → ℝ) (p : ι → ℕ) (r : ℝ) := ∑' i, a i*r^(p i)

noncomputable def derivTerm (a : ι → ℝ) (p : ι → ℕ) (i : ι) (r : ℝ) :=
  a i*((p i:ℝ) * r^(p i-1))

lemma derivTerm_identity (hab : ∀ i, a i * p i = 2*b i)
    (i : ι) (t : ℝ) : t * derivTerm a p i t = 2 * (b i*t^(p i)) := by
  unfold derivTerm
  by_cases h : p i = 0
  · rw [← mul_assoc 2, ← hab, h]; simp
  rw [← mul_assoc (a i), hab, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), mul_assoc]

end

section

variable {ι : Type} {a b : ι → ℝ} {p : ι → ℕ} {x : ℝ}

lemma derivTerm_bound {r t : ℝ} (ht : |t| < r)
    (hab : ∀ i, a i * p i = 2*b i) (i : ι) :
    ‖derivTerm a p i t‖ ≤ 2 * ‖b i*r^(p i)‖ / r := by
  have h0 := (abs_nonneg t).trans_lt ht
  have h := congrArg norm (derivTerm_identity hab i r)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos h0, norm_mul, Real.norm_ofNat] at h
  rw [← h, mul_div_cancel_left₀ _ h0.ne']
  simp only [derivTerm, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos h0]
  gcongr

end

section

variable {ι : Type} {a b : ι → ℝ} {p : ι → ℕ} {x : ℝ}

lemma seriesD (ha : Summable (fun i => a i * x^p i)) (hab : ∀ i, a i * p i = 2*b i)
    (hb : ∀ r : ℝ, |r| < 1 → Summable (fun i => b i*r^(p i))) (hx : |x| < 1) :
    HasD (series a p) (series b p x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have h0 := (abs_nonneg x).trans_lt hxr
  have hs := ((hb r (by rwa [abs_of_pos h0])).norm.mul_left 2).div_const r
  have hh := hasDerivAt_tsum_of_isPreconnected (g := fun i (v : ℝ) => a i*v^p i)
    (g' := derivTerm a p) hs (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo
    (fun i t _ => (hasDerivAt_pow (p i) t).const_mul (a i))
    (fun i _ ht => derivTerm_bound (abs_lt.mpr ht) hab i)
    (abs_lt.mp hxr) ha (show x ∈ Set.Ioo (-r) r from abs_lt.mp hxr)
  refine ⟨_,hh,?_⟩
  rw [series, ← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun i => derivTerm_identity hab i x

end

/-! ## Three successive primitives of the twisted weight four series -/

lemma chi_le (n : ℕ) : |chi n| ≤ 1 :=
  (abs_im_le_norm (I^n)).trans (by simp)

lemma chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  rw [chi, chi, chi, I_pow_eq_pow_mod (m*n), Nat.mul_mod, I_pow_eq_pow_mod m,
    I_pow_eq_pow_mod n, ← I_pow_eq_pow_mod (m%4*(n%4))]
  have hm := Nat.mod_lt m (show 0 < 4 by decide)
  have hn := Nat.mod_lt n (show 0 < 4 by decide)
  interval_cases m%4 <;> interval_cases n%4 <;>
    norm_num [I_sq, I_pow_three, I_pow_eq_pow_mod 6, I_pow_eq_pow_mod 9]

def freq (p : ℕ+ × ℕ+) : ℕ := p.1.val * p.2.val

noncomputable def kcoef (d : ℕ) (p : ℕ+ × ℕ+) : ℝ :=
  2^(3-d) * chi (p.1) * chi (p.2) * (p.2.val:ℝ)^d / (p.1.val:ℝ)^(3-d)

noncomputable def K (d : ℕ) := series (kcoef d) freq

lemma kcoef_le (d : ℕ) (p : ℕ+ × ℕ+) :
    |kcoef d p| ≤ 2^(3-d) * (p.2.val:ℝ)^d := by
  have hb : (1:ℝ) ≤ p.1.val := by exact_mod_cast (p.1.pos : 1 ≤ p.1.val)
  rw [kcoef, abs_div, abs_of_nonneg (by positivity : 0 ≤ (p.1.val:ℝ)^(3-d))]
  refine le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ hb)) ?_
  simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p.2.val:ℝ)^d),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(3-d))]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (chi_le _)).trans
    (mul_le_of_le_one_right (by positivity) (chi_le _))) (by positivity)

lemma Ksum (d : ℕ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun p => kcoef d p * r^(freq p)) := by
  have h : ‖|r|‖ < 1 := by simpa using hr
  apply Summable.of_norm_bounded ((summable_prod_mul_pow d h).mul_left (2^(3-d)))
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (kcoef_le d p) (by positivity)

lemma freq_pos (p : ℕ+ × ℕ+) : 0 < freq p := Nat.mul_pos p.1.pos p.2.pos

lemma KD {r : ℝ} (hr : |r| < 1) {d : ℕ} (hd : d < 3) :
    HasD (K d) (K (d+1) r) r := by
  apply seriesD (Ksum d hr) _ (fun _ h => Ksum (d+1) h) hr
  intro p
  have hb : (p.1.val:ℝ) ≠ 0 := by positivity
  rw [kcoef, kcoef, freq, Nat.cast_mul, show 3-d = (3-(d+1))+1 by omega, pow_succ,
    pow_succ _ (3-(d+1)), pow_succ _ d]
  field_simp

lemma K_zero (d : ℕ) : K d 0 = 0 := by
  simp [K,series, zero_pow (freq_pos _).ne']

lemma K_bell {r : ℝ} (hr : |r| < 1) : K 3 r = bell r := by
  have hh := disk_I hr
  have hv : V (I*r) = ∑' p : ℕ+ × ℕ+, (p.2.val:ℂ)^3 * (I*r)^(p.1.val*p.2.val) := by
    rw [V, poly_sigma hh, ← tsum_prod_pow_eq_tsum_sigma _ hh, (summable_prod_mul_pow 3 hh).tsum_prod]
  rw [bell, J, hv]
  simp only [add_im, one_im, zero_add, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
    mul_div_cancel_left₀ _ (by norm_num : (240:ℝ) ≠ 0)]
  rw [im_tsum (summable_prod_mul_pow 3 hh), K, series]
  apply tsum_congr; intro p
  rw [mul_pow I, ← ofReal_pow, ← ofReal_natCast, ← ofReal_pow]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero,
    kcoef, freq, Nat.sub_self, pow_zero, one_mul, div_one]
  rw [← chi, chi_mul]; ring

/-! ## The original hypergeometric summand and a summable majorant -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a62d16b95ad36672cdba39291e0a41b68196191e/statements/mse-2577336.lean#L50-L55 (via LTS Wiki)
-- Credit: @sachmeetsb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a62d16b95ad36672cdba39291e0a41b68196191e/proofs/mse-2577336.lean#L424-L441 (via LTS Wiki)
-- Credit: @xor2k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a62d16b95ad36672cdba39291e0a41b68196191e/proofs/mse-2577336.lean#L477-L478 (via LTS Wiki)
-- Credit: @xor2k

noncomputable def u (n : ℕ) := ((n.factorial:ℝ) / poch (3/2) n)^3
noncomputable def half (n : ℕ) : ℝ := n + 1/2

lemma poch_succ (a : ℝ) (n : ℕ) : poch a (n+1) = poch a n * (a+n) :=
  ascPochhammer_succ_eval n a

lemma poch_pos {a : ℝ} (h : 0 < a) (n : ℕ) : 0 < poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [poch_succ]; positivity

lemma u_pos (n : ℕ) : 0 < u n :=
  pow_pos (div_pos (by positivity) (poch_pos (by norm_num) n)) _

lemma u_zero : u 0 = 1 := by simp [u, poch]

lemma u_step (n : ℕ) :
    u (n+1) = u n * ((n+1 : ℝ)/(n+3/2))^3 := by
  rw [u, u, Nat.factorial_succ, poch_succ, ← mul_pow]
  push_cast
  rw [add_comm (3/2 : ℝ), mul_comm ((n:ℝ)+1), div_mul_div_comm]

noncomputable def cap (n : ℕ) : ℝ := 3 * (n+1) * u n

lemma cap_drop (n : ℕ) : u n ≤ cap n - cap (n+1) := by
  rw [cap, cap, u_step]
  push_cast
  have hn := u_pos n
  field_simp
  ring_nf
  gcongr <;> norm_num

lemma u_sum : Summable u := by
  refine summable_of_sum_range_le (c := cap 0) (fun n => (u_pos n).le) fun n => ?_
  refine le_trans (sum_le_sum fun i _ => cap_drop i) ?_
  rw [sum_range_sub']
  exact sub_le_self _ (mul_nonneg (by positivity) (u_pos n).le)

lemma poch_shift (a : ℝ) (n : ℕ) : a * poch (a+1) n = (a+n)*poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_succ, ← mul_assoc, ih, poch_succ]
    push_cast
    ring

lemma term_u (n : ℕ) : term n = 9/8 * (1 - 1/(2*n+3:ℝ)^2) * u n := by
  have h1 : poch 1 n = n.factorial := ascPochhammer_eval_one ℝ n
  have h2 := poch_shift 1 n
  have h3 := poch_shift 2 n
  have h5 := poch_shift (3/2) n
  norm_num [h1] at h2 h3 h5
  rw [term,h1,(eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr ((mul_comm _ 2).trans h3),h2,
    (eq_div_iff (by norm_num : (3/2:ℝ) ≠ 0)).mpr ((mul_comm _ (3/2)).trans h5), u]
  have hp := poch_pos (show 0 < (3/2:ℝ) by norm_num) n
  have hf : 0 < (n.factorial:ℝ) := by positivity
  field_simp; ring

lemma term_sum : Summable term := by
  apply Summable.of_nonneg_of_le _ _ (u_sum.mul_left (9/8))
  · intro n
    rw [term_u]
    have h : 1 / (2*n+3:ℝ)^2 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (u_pos n).le
  · intro n
    rw [term_u]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (sub_le_self _ (by positivity))) (u_pos n).le

/-! ## Moments of a power series -/

section

variable {a : ℕ → ℝ} {p : ℕ → ℕ} {x : ℝ}

noncomputable def moment (a : ℕ → ℝ) (p : ℕ → ℕ) (d n : ℕ) :=
  ((p n:ℝ)/2)^d * a n

lemma moment_sum (ha : Summable a) (hp : Function.Injective p) (d : ℕ) (hx : |x| < 1) :
    Summable (fun n => moment a p d n * x ^ p n) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one d (r := x)
    (by simpa using hx)).norm.comp_injective hp
  apply Summable.of_norm_bounded ((hs.div_const (2^d)).mul_right (∑' n, ‖a n‖))
  intro n; rw [moment, div_pow, mul_right_comm]
  simp only [Function.comp_apply, norm_mul, norm_div, norm_pow, Real.norm_ofNat]
  rw [div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_left
    (ha.norm.le_tsum n (fun i _ => norm_nonneg _)) (by positivity)

end

section

variable {a : ℕ → ℝ} {p : ℕ → ℕ} {x : ℝ}

lemma momentD (ha : Summable a) (hp : Function.Injective p) (d : ℕ) (hx : |x| < 1) :
    HasD (series (moment a p d) p) (series (moment a p (d+1)) p x) x := by
  apply seriesD (moment_sum ha hp d hx) _ (fun _ h => moment_sum ha hp (d+1) h) hx
  intro i; rw [moment, moment, pow_succ]; ring

end

section

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma HasD.on_w (hx : x ∈ Set.Ioo 0 nome) (h : HasD f a (w x)) :
    HasD (fun r => f (w r)) (gap x * a) x := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,he',e'⟩ := wD hx
  refine ⟨_, hd.comp x he', ?_⟩
  rw [mul_left_comm, e']; linear_combination gap x * he

end

def idx (n : ℕ) := 2*n+1

lemma idx_inj : Function.Injective idx := by
  intro i j hij; unfold idx at hij; omega

noncomputable def g (d : ℕ) := series (moment u idx d) idx
noncomputable def G (d : ℕ) (x : ℝ) := g d (w x)
noncomputable def F (t : ℝ) := series term idx t

lemma w_disk {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : |w x| < 1 := by
  rw [abs_of_pos (w_interval hx).1]; exact (w_interval hx).2

lemma GD (d : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD (G d) (gap x * G (d+1) x) x :=
  HasD.on_w hx (momentD u_sum idx_inj d (w_disk hx))

lemma G_zero (d : ℕ) : G d 0 = 0 := by
  simp [G, g, series, origin.2.2.2.2, idx]

lemma G_cont_at_zero (d : ℕ) :
    ContinuousWithinAt (G d) (Set.Icc 0 nome) 0 :=
  (momentD u_sum idx_inj d (show |w 0| < 1 by simp [origin.2.2.2.2])).cont.comp_continuousWithinAt
    (w_cont _ (Set.left_mem_Icc.mpr nome_pos.le))

lemma g_sum (d : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n => half n ^ d * u n * t^(idx n)) (g d t) := by
  apply (moment_sum u_sum idx_inj d ht).hasSum.congr_fun
  intro i; rw [moment,show ((idx i : ℝ)/2) = half i by unfold idx half; push_cast; ring]

section

variable {a : ℕ → ℝ} {p : ℕ → ℕ} {x : ℝ}

lemma w_range : Set.MapsTo w (Set.Icc 0 nome) (Set.Icc 0 1) := by
  intro r hr
  rcases hr.1.eq_or_lt with e|a
  · simp [← e,origin.2.2.2.2]
  rcases hr.2.eq_or_lt with e|b
  · simp [e,w_nome]
  exact Set.Ioo_subset_Icc_self (w_interval ⟨a,b⟩)

lemma series_cont (ha : Summable a) (p : ℕ → ℕ) : ContinuousOn (series a p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (f := fun n (t : ℝ) => a n*t^p n) (fun n => by fun_prop) ha.norm ?_
  intro n t ht
  rw [norm_mul, norm_pow, Real.norm_eq_abs t, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

end

section

variable {a : ℕ → ℝ} {p : ℕ → ℕ} {x : ℝ}

lemma series_sum (ha : Summable a) (p : ℕ → ℕ) (hx : |x| ≤ 1) :
    HasSum (fun n => a n*x^p n) (series a p x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ha.norm
  exact fun n => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs x]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)

lemma hs_shift {f h : ℕ → ℝ} {s t c : ℝ} (hf : HasSum f s) (hh : HasSum h t)
    (e : ∀ n, f (n+1) = c*h n) : s = f 0 + c*t := by
  have h1 := (hasSum_nat_add_iff' 1).mpr hf
  have h2 := h1.unique ((hh.mul_left c).congr_fun e)
  rw [sum_range_one] at h2; linarith

end

/-! ## The differential equation and a second shift cancelling the singularities -/

lemma idx_succ (n : ℕ) : idx (n+1) = idx n + 2 := by unfold idx; omega

lemma g_relation {t : ℝ} (ht : |t| < 1) :
    (1-t^2) * g 3 t = t/8 + t^2*(3/2*g 2 t + 3/4*g 1 t + g 0 t/8) := by
  have h := (g_sum 3 ht).add (((g_sum 2 ht).mul_left (3/2)).add
    (((g_sum 1 ht).mul_left (3/4)).add ((g_sum 0 ht).mul_left (1/8))))
  suffices e : g 3 t = half 0 ^ 3 * u 0 * t^(idx 0) + t^2 * (g 3 t +
      (3/2*g 2 t + (3/4*g 1 t + 1/8*g 0 t))) by
    rw [u_zero, show idx 0 = 1 from rfl, half] at e
    norm_num at e
    linarith
  refine hs_shift (g_sum 3 ht) h fun n => ?_
  rw [idx_succ, pow_add, u_step, half, half]
  push_cast
  rw [show (n:ℝ)+1+1/2 = n+3/2 by ring]; field_simp; ring

lemma tel_step (n : ℕ) :
    (12 * half (n+1)^2 + 2 * half (n+1))*u (n+1) =
      (12 * half n ^ 2 + 8 * half n + 1)*u n + 8/9 * term n := by
  rw [term_u, u_step, half, half]
  push_cast
  rw [show 2*(n:ℝ)+3 = 2*(n+3/2) by ring]
  field_simp; ring

lemma tel_relation {t : ℝ} (ht : |t| < 1) :
    t^2 * (8/9*F t + g 0 t) + 4*t =
      12*(1-t^2)*g 2 t + (2-8*t^2)*g 1 t := by
  have f := ((g_sum 2 ht).mul_left 12).add ((g_sum 1 ht).mul_left 2)
  have h := ((((g_sum 2 ht).mul_left 12).add ((g_sum 1 ht).mul_left 8)).add
    (g_sum 0 ht)).add ((series_sum term_sum idx ht.le).mul_left (8/9))
  have s := hs_shift (c := t^2) f h
  have z := s (by
    intro n; rw [idx_succ,pow_add]
    linear_combination t^(idx n)*t^2*tel_step n)
  rw [u_zero, show idx 0 = 1 from rfl, half] at z
  norm_num at z
  unfold F; linear_combination -z

lemma w_eq {x : ℝ} (hx : |x| < 1) : w x * mass x = 8 * amp x :=
  div_mul_cancel₀ _ (mass_pos hx).ne'

lemma complement {x : ℝ} (hx : |x| < 1) :
    (1-w x^2)*mass x^2 = gap x^2 := by
  rw [sub_mul, one_mul, ← mul_pow, w_eq hx]
  linarith [(core hx).1]

lemma G_third {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    gap x^2 * G 3 x = amp x * mass x +
      amp x^2 * (96*G 2 x + 48*G 1 x + 8*G 0 x) := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  have h := congrArg (fun y => y * mass x^2) (g_relation (w_disk hx))
  rw [mul_right_comm, complement hd, add_mul, mul_right_comm (w x^2), ← mul_pow, w_eq hd] at h
  unfold G; linear_combination h + mass x / 8 * (w_eq hd)

/-! ## Identifying the solution by its initial conditions -/

noncomputable def N1 (x : ℝ) := gap x * G 1 x - slope x * G 0 x
noncomputable def N2 (x : ℝ) := gap x^2 * G 2 x +
    (-slope x * gap x - 32*amp x^2)*G 1 x + (slope x^2/2 - 8*amp x^2)*G 0 x

lemma firstD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD (G 0) (slope x * G 0 x + N1 x) x :=
  (GD 0 hx).convert (by unfold N1; norm_num)

lemma nextD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : HasD N1 (slope x * N1 x + N2 x) x := by
  obtain ⟨_,c,s⟩ := systemD (in_disk (Set.Ioo_subset_Icc_self hx))
  apply ((c.mul (GD 1 hx)).sub (s.mul (GD 0 hx))).convert
  unfold N1 N2; norm_num; ring

lemma lastD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD N2 (slope x * N2 x + mass x * K 3 x) x := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  obtain ⟨_,c,s⟩ := systemD hd
  have a := (ampD hx).squared
  apply (((c.squared.mul (GD 2 hx)).add (((s.neg.mul c).sub (a.scale 32)).mul (GD 1 hx))).add
    (((s.squared.over 2).sub (a.scale 8)).mul (GD 0 hx))).convert
  rw [N2, K_bell hd, bell_eq hd]
  norm_num; linear_combination gap x * (G_third hx)

lemma zeroD {f : ℝ → ℝ} {L x : ℝ} (h0 : ContinuousWithinAt f (Set.Icc 0 L) 0)
    (hd : ∀ t ∈ Set.Ioo 0 L, HasD f 0 t) (hx : x ∈ Set.Ioo 0 L) : f x = f 0 := by
  have hc : ContinuousOn f (Set.Icc 0 x) := by
    intro y hy
    rcases hy.1.eq_or_lt with e|p
    · rw [← e]; exact h0.mono (Set.Icc_subset_Icc le_rfl hx.2.le)
    · exact (hd y ⟨p, hy.2.trans_lt hx.2⟩).cont.continuousWithinAt
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx.1 hc
    (fun t ht => by simpa using (hd t ⟨ht.1,ht.2.trans hx.2⟩).at_pos ht.1)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hx.1.ne'))

lemma disk0 : |(0:ℝ)| < 1 := by norm_num

lemma descend {f : ℝ → ℝ} {d : ℕ} (h : d < 3)
    (h0 : ContinuousWithinAt f (Set.Icc 0 nome) 0) (hz : f 0 = 0)
    (hf : ∀ t ∈ Set.Ioo 0 nome, HasD f (slope t * f t + mass t * K (d+1) t) t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : f x = mass x * K d x := by
  have hc := (h0.div (systemD disk0).1.cont.continuousWithinAt (mass_pos disk0).ne').sub
    (KD disk0 h).cont.continuousWithinAt
  have eq := zeroD (x := x) (f := fun t => f t / mass t - K d t) hc
  have hh : ∀ t ∈ Set.Ioo 0 nome, HasD (fun y => f y / mass y - K d y) 0 t := by
    intro t ht
    have ht' := in_disk (Set.Ioo_subset_Icc_self ht)
    have hm := (mass_pos ht').ne'
    apply (((hf t ht).div (systemD ht').1 hm).sub (KD ht' h)).convert
    field_simp; ring
  have z := eq hh hx
  simp only [hz, zero_div, K_zero, sub_zero, sub_eq_zero] at z
  rw [mul_comm]; exact (div_eq_iff (mass_pos (in_disk (Set.Ioo_subset_Icc_self hx))).ne').mp z

lemma second_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : N2 x = mass x * K 2 x := by
  refine descend (by decide) ?_ (by simp [N2, G_zero]) (fun _ h => lastD h) hx
  have hc := (systemD disk0).2.1.cont.continuousWithinAt (s := Set.Icc 0 nome)
  have hs := (systemD disk0).2.2.cont.continuousWithinAt (s := Set.Icc 0 nome)
  have ha := amp_cont _ (Set.left_mem_Icc.mpr nome_pos.le)
  have hg := G_cont_at_zero
  unfold N2; fun_prop

lemma first_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : N1 x = mass x * K 1 x := by
  refine descend (by decide) ?_ (by simp [N1, G_zero])
    (fun _ h => (nextD h).convert (by rw [second_eq h])) hx
  exact (((systemD disk0).2.1.cont.continuousWithinAt).mul (G_cont_at_zero 1)).sub
    ((systemD disk0).2.2.cont.continuousWithinAt.mul (G_cont_at_zero 0))

lemma main_transform {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    G 0 x = mass x * K 0 x :=
  descend (by decide) (G_cont_at_zero 0) (G_zero 0)
    (fun _ h => (firstD h).convert (by rw [first_eq h])) hx

/-! ## Passing to the endpoint in the finite combination -/

lemma tel_transformed {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    (w x^2 * (8/9*F (w x) + G 0 x) + 4*w x) * mass x^2 =
    12*N2 x + (2*gap x + 12*slope x)*N1 x +
      (6*slope x^2 + 96*amp x^2 + 2*slope x*gap x) * G 0 x := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  have hh := congrArg (fun y => y*mass x^2) (tel_relation (w_disk hx))
  have hc := complement hd
  have hq : w x^2 * mass x^2 = 64 * amp x^2 := by rw [← mul_pow, w_eq hd]; ring
  unfold N2 N1 G
  linear_combination hh + (12*g 2 (w x) + 2*g 1 (w x))*hc - 6*g 1 (w x)*hq

lemma to_right {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContinuousWithinAt f (Set.Icc 0 L) L)
    (hg : ContinuousWithinAt g (Set.Icc 0 L) L)
    (h : ∀ x ∈ Set.Ioo 0 L, f x = g x) : f L = g L := by
  have hz : (𝓝[Set.Ioo 0 L] L).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hL.ne]
    exact Set.right_mem_Icc.mpr hL.le
  exact tendsto_nhds_unique_of_eventuallyEq (hf.mono Set.Ioo_subset_Icc_self)
    (hg.mono Set.Ioo_subset_Icc_self) (eventually_mem_nhdsWithin.mono h)

noncomputable def leftEval (x : ℝ) :=
  (w x^2 * (8/9*F (w x) + mass x * K 0 x) + 4*w x) * mass x^2

noncomputable def rightEval (x : ℝ) :=
  12*(mass x * K 2 x) + (2*gap x + 12*slope x)*(mass x * K 1 x) +
  (6*slope x^2 + 96*amp x^2 + 2*slope x*gap x) * (mass x * K 0 x)

lemma at_nome : |nome| < 1 := in_disk (Set.right_mem_Icc.mpr nome_pos.le)

lemma transfer : leftEval nome = rightEval nome := by
  have hi := Set.right_mem_Icc.mpr nome_pos.le
  have hf : ContinuousWithinAt (fun x => F (w x)) (Set.Icc 0 nome) nome :=
    ((series_cont term_sum idx).comp w_cont w_range) _ hi
  obtain ⟨dm,dc,ds⟩ := systemD at_nome
  have h0 := (KD at_nome (show 0 < 3 by decide)).cont
  have h1 := (KD at_nome (show 1 < 3 by decide)).cont
  have h2 := (KD at_nome (show 2 < 3 by decide)).cont
  have hw := w_cont _ hi
  have ha := amp_cont _ hi
  have hm := dm.cont
  have hc := dc.cont
  have hs := ds.cont
  apply to_right nome_pos
  · unfold leftEval; fun_prop
  · unfold rightEval; fun_prop
  · intro x hx
    unfold leftEval rightEval
    rw [← main_transform hx, ← first_eq hx, ← second_eq hx]
    exact tel_transformed hx

lemma F_nome :
    F 1 = 9/8*((mass nome/2 + 6/(π^2*mass nome))*K 0 nome +
    12*(K 2 nome + K 1 nome/π)/mass nome - 4) := by
  have h := transfer
  have e : amp nome = mass nome / 8 := by
    have hw := w_eq at_nome
    rw [w_nome] at hw
    linarith
  rw [leftEval,rightEval,w_nome,nome_boundary.1,nome_boundary.2,e] at h
  have h0 := Real.pi_pos
  have hm := mass_pos at_nome
  field_simp
  field_simp at h
  linarith only [h]

/-! ## The square exit series -/

noncomputable def spin (b : ℕ+) := I * (↑(nome ^ b.val) : ℂ)
noncomputable def row (d : ℕ) (b : ℕ+) :=
  ∑' a : ℕ+, (a.val:ℂ)^d * (spin b)^a.val

lemma spin_disk (b : ℕ+) : ‖spin b‖ < 1 := by
  simpa [spin, abs_of_pos nome_pos] using
    (pow_lt_one₀ nome_pos.le nome_lt b.pos.ne')

lemma row_sum (d : ℕ) (b : ℕ+) :
    Summable (fun a : ℕ+ => (a.val:ℂ)^d * (spin b)^a.val) :=
  (summable_pnat_iff_summable_nat (f := fun a : ℕ => (a:ℂ)^d*(spin b)^a)).mpr
    (summable_pow_mul_geometric_of_norm_lt_one d (spin_disk b))

noncomputable def rowTerm (d : ℕ) (b : ℕ+) :=
  (2^(3-d)*chi b.val/(b.val:ℝ)^(3-d)) * (row d b).im

lemma row_term (d : ℕ) (b : ℕ+) :
    ∑' a : ℕ+, kcoef d (b,a) * nome ^ freq (b,a) = rowTerm d b := by
  rw [rowTerm, row, im_tsum (row_sum d b), ← tsum_mul_left]
  apply tsum_congr; intro a
  rw [spin, mul_pow I, ← ofReal_pow, ← ofReal_natCast, ← ofReal_pow]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero, zero_add, kcoef, freq, pow_mul]
  rw [← chi]; ring

lemma K_rows (d : ℕ) : HasSum (rowTerm d) (K d nome) := by
  rw [K,series,(Ksum d at_nome).tsum_prod]
  exact (Ksum d at_nome).prod.hasSum.congr_fun fun b => (row_term d b).symm

lemma row_zero (b : ℕ+) : (row 0 b).im = (nome^b.val)/(1+(nome^b.val)^2) := by
  rw [row, tsum_pnat_eq_tsum_succ (f := fun a : ℕ => (a:ℂ)^0 * spin b^a)]
  simp only [pow_zero, one_mul, pow_succ, tsum_mul_right, tsum_geometric_of_norm_lt_one (spin_disk b)]
  rw [mul_comm, ← div_eq_mul_inv, spin]
  simp only [div_im, normSq_apply, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    sub_re, sub_im, one_re, one_im]
  simp

lemma row_cosh (b : ℕ+) :
    (row 0 b).im = 1/(2*Real.cosh (π*b.val/2)) := by
  have h : nome^b.val = Real.exp (-(π*b.val/2)) := by
    rw [nome, ← Real.exp_nat_mul]; congr 1; ring
  rw [row_zero, h, Real.cosh_eq, Real.exp_neg]
  have hp := Real.exp_pos (π*b.val/2)
  field_simp

lemma exit_sum : HasSum exitTerm (K 0 nome / 4) := by
  refine ((K_rows 0).div_const 4).congr_fun ?_
  intro b; rw [exitTerm, rowTerm, row_cosh]
  norm_num; ring

lemma K_exit : K 0 nome = π^3/8 * (1 - 2*squareExit) := by
  rw [squareExit, exit_sum.tsum_eq]
  have h := Real.pi_pos
  field_simp
  ring

/-! ## Lipschitz summation and the spanning-tree series -/

noncomputable def quarter (b : ℕ+) : UpperHalfPlane :=
  ⟨(1 + (b.val:ℂ)*I)/4, by simp⟩

lemma quarter_exp (b : ℕ+) : cexp (2*π*I*(quarter b:ℂ)) = spin b := by
  change cexp (2*π*I*((1+(b.val:ℂ)*I)/4)) = _
  rw [spin, nome, ← Real.exp_nat_mul, ofReal_exp]
  have e : 2*π*I*((1+(b.val:ℂ)*I)/4) = π/2*I + ↑((b.val:ℝ)*(-π/2)) := by
    push_cast
    linear_combination (π*(b.val:ℂ)/2)*I_sq
  rw [e, Complex.exp_add, Complex.exp_pi_div_two_mul_I]

noncomputable def pole (k : ℕ) (u v : ℝ) : ℂ := 1 / ((u:ℂ) + v*I)^k
noncomputable def offset (m : ℤ) : ℝ := 4*m+1

lemma pole_sum (b : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℤ => pole (k+1) (offset n) b.val)
      (((-2*π*I)^(k+1)/(k.factorial:ℂ)*row k b)/4^(k+1)) := by
  have hs : Summable (fun n : ℤ => 1/((quarter b:ℂ)+n)^(k+1)) := by
    simpa only [Int.cast_one, one_mul, zpow_natCast, one_div] using
      EisensteinSeries.linear_right_summable (quarter b) 1 (k := ((k+1:ℕ):ℤ)) (by omega)
  have eq := EisensteinSeries.qExpansion_identity_pnat hk (quarter b)
  rw [quarter_exp] at eq
  refine (((hs.hasSum_iff.mpr eq).div_const _).congr_fun ?_)
  intro n; rw [pole, div_div, ← mul_pow]
  congr 2
  rw [offset]; change (↑(4*(n:ℝ)+1) + ↑(b.val:ℝ)*I : ℂ) = ((1+(b.val:ℂ)*I)/4 + n)*4
  push_cast; ring

lemma decompose (u v : ℝ) (hv : 0 < v) :
    kernel u v = -((pole 3 u v).re + (pole 2 u v).im/(2*v))/(4*v) := by
  have h : 0 < u^2 + v^2 := by positivity
  rw [pole,pole,one_div,one_div,← inv_pow,← inv_pow,
    pow_succ _ 2, sq (↑u + ↑v*I : ℂ)⁻¹]
  simp only [kernel, mul_re, mul_im, inv_re, inv_im, add_re, add_im, normSq_apply,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  rw [← sq u, ← sq v]; field_simp; ring

lemma pole_two (b : ℕ+) :
    HasSum (fun n : ℤ => (pole 2 (offset n) b.val).im) (-(π^2/4)*(row 1 b).im) := by
  have hh := hasSum_im (pole_sum b (show 1 ≤ 1 by decide))
  convert hh using 1
  norm_num [mul_pow, I_sq, mul_im, ← ofReal_pow]
  ring

lemma pole_three (b : ℕ+) :
    HasSum (fun n : ℤ => (pole 3 (offset n) b.val).re) (-(π^3/16)*(row 2 b).im) := by
  have hh := hasSum_re (pole_sum b (show 1 ≤ 2 by decide))
  convert hh using 1
  rw [show 2+1 = (3:ℕ) by decide, mul_pow _ I, I_pow_three, mul_pow]
  norm_num [Nat.factorial, mul_re, mul_im, ← ofReal_pow]
  ring

lemma offset_kernel (b : ℕ+) :
    HasSum (fun n : ℤ => kernel (offset n) b.val)
      (π^3/(64*b.val) * (row 2 b).im + π^2/(32*(b.val:ℝ)^2) * (row 1 b).im) := by
  have hb : 0 < (b.val:ℝ) := by positivity
  have h := (((pole_three b).add ((pole_two b).div_const (2*b.val))).neg).div_const (4*b.val)
  rw [show π^3/(64*b.val) * (row 2 b).im + π^2/(32*(b.val:ℝ)^2) * (row 1 b).im =
    -(-(π^3/16)*(row 2 b).im + (-(π^2/4)*(row 1 b).im)/(2*b.val))/(4*b.val) by
      field_simp; ring]
  exact h.congr_fun (fun n => decompose (offset n) (b.val:ℝ) hb)

lemma signed_reindex {v t : ℝ}
    (hs : HasSum (fun n : ℤ => kernel (offset n) v) t) :
    HasSum (fun j : ℕ => chi j * kernel j v) t := by
  let f : ℤ → ℝ := fun n => kernel (offset n) v
  have ep : Summable (fun n : ℕ => f n) := (summable_int_iff_summable_nat_and_neg.mp hs.summable).1
  have en : Summable (fun n : ℕ => f (-(n+1:ℤ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hs.summable).2
  have eq : t = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n+1:ℤ)) :=
    hs.tsum_eq.symm.trans (tsum_of_nat_of_neg_add_one ep en)
  rw [← zero_add ((∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n+1:ℤ)))] at eq
  rw [eq]; apply HasSum.even_add_odd
  · convert (hasSum_zero (β := ℕ) (α := ℝ)) using 1
    funext n; rw [chi_mul, chi, I_sq]; simp
  have h4 : I^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, I_sq]; norm_num
  apply HasSum.even_add_odd
  · refine ep.hasSum.congr_fun fun n => ?_
    rw [show 2*(2*n)+1 = 4*n+1 by omega, chi, pow_add, pow_mul, h4]
    simp [f,offset]
  · refine en.hasSum.congr_fun fun n => ?_
    rw [show 2*(2*n+1)+1 = 4*n+3 by omega, chi, pow_add, pow_mul, h4, I_pow_three]
    simp [f,offset,kernel]
    ring

lemma kernel_bound (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    |kernel u v| ≤ (1 / v^2) * (1 / u^2) := by
  rcases hu.eq_or_lt with h | h
  · simp [kernel,← h]
  rw [kernel, abs_of_pos (by positivity)]
  field_simp
  rw [← mul_pow]; gcongr; nlinarith [sq_nonneg (u-v)]

lemma tree_sum : Summable treeTerm := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
  have hp := (summable_pnat_iff_summable_nat (f := fun n : ℕ => 1/(n:ℝ)^2)).mpr hs
  apply Summable.of_norm_bounded (hp.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity))
  intro p; rw [treeTerm, Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (chi_le _)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (chi_le _)).trans
      (kernel_bound _ _ (by positivity) (by positivity)))

lemma tree_row (b : ℕ+) :
    (∑' j : ℕ, treeTerm (b,j)) = π^3 / 128 * (rowTerm 2 b + rowTerm 1 b / π) := by
  have hh := ((signed_reindex (offset_kernel b)).mul_left (chi b.val)).tsum_eq
  unfold treeTerm; rw [hh, rowTerm, rowTerm]
  have hp := Real.pi_pos
  norm_num
  field_simp; ring

lemma K_bcc : K 2 nome + K 1 nome / π = bcc / 4 := by
  have hh := (((K_rows 2).add ((K_rows 1).div_const π)).mul_left (π^3/128)).congr_fun tree_row
  rw [bcc, tree_sum.tsum_prod, hh.tsum_eq]
  have hp := Real.pi_pos; field_simp
  ring

/-! ## Gauss summation at a quarter by the beta integral -/

noncomputable def aq (n : ℕ) := poch (1/4) n / (n.factorial:ℝ)
noncomputable def v (n : ℕ) := aq n ^ 2

lemma aq_pos (n : ℕ) : 0 < aq n := div_pos (poch_pos (by norm_num) n) (by positivity)

lemma aq_choose (n : ℕ) : Ring.choose ((1:ℝ)/4+n-1) n = aq n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval]
  rw [show (1:ℝ)/4+n-1-n+1 = 1/4 by ring, smul_eq_mul, aq, poch]
  ring

lemma aq_sum {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasSum (fun n : ℕ => aq n * t^n) (1/(1-t)^((1:ℝ)/4)) := by
  have he : t ∈ Metric.eball (0:ℝ) 1 := by
    simp [enorm_eq_nnnorm]
    exact_mod_cast (show ‖t‖ < 1 by simpa [abs_of_pos ht.1] using ht.2)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, aq_choose, smul_eq_mul, zero_add] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/4)).hasSum he

section

open MeasureTheory Set ProbabilityTheory

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a62d16b95ad36672cdba39291e0a41b68196191e/proofs/mse-2577336.lean#L54-L66 (via LTS Wiki)
-- Credit: @xor2k

noncomputable def betaWeight (a b x : ℝ) := x^(a-1)*(1-x)^(b-1)
noncomputable def unitMeasure := volume.restrict (Set.Ioo (0:ℝ) 1)

lemma weight_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, betaWeight a b x ∂unitMeasure) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb]
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← Complex.ofReal_re (∫ x, betaWeight a b x ∂unitMeasure)]
  rw [← integral_complex_ofReal, unitMeasure]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioo; intro x hx
  simp only [betaWeight, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  simp

lemma weight_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaWeight a b) unitMeasure := by
  by_contra h
  exact (beta_pos ha hb).ne' ((weight_integral ha hb).symm.trans (integral_undef h))

noncomputable def betaPiece (n : ℕ) (x : ℝ) :=
  aq n * betaWeight (1/4+n) (3/4) x

lemma beta_pair {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasSum (fun n => betaPiece n x) (betaWeight (1/4) (1/2) x) := by
  have h := (aq_sum hx).mul_right (betaWeight (1/4) (3/4) x)
  have h1 := sub_pos.mpr hx.2
  have e : betaWeight (1/4) (1/2) x = (1/(1-x)^((1:ℝ)/4))*betaWeight (1/4) (3/4) x := by
    rw [betaWeight,betaWeight,one_div ((1-x)^((1:ℝ)/4)),← Real.rpow_neg h1.le, mul_left_comm,← Real.rpow_add h1]
    norm_num
  rw [e]; refine h.congr_fun ?_
  intro n; rw [betaPiece,betaWeight,betaWeight,show (1:ℝ)/4+n-1 = n+(1/4-1:ℝ) by ring,
    Real.rpow_add hx.1, Real.rpow_natCast]; ring

lemma beta_piece_sum :
    HasSum (fun n => ∫ x, betaPiece n x ∂unitMeasure) (beta (1/4) (1/2)) := by
  have hi (n : ℕ) : Integrable (betaPiece n) unitMeasure :=
    (weight_int (a := 1/4+n) (b := 3/4) (by positivity) (by norm_num)).const_mul _
  have hm : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hq := hm.mono (fun x hx => beta_pair hx)
  rw [← weight_integral (by norm_num : 0 < (1:ℝ)/4) (by norm_num : 0 < (1:ℝ)/2)]
  refine hasSum_integral_of_dominated_convergence betaPiece (fun n => (hi n).aestronglyMeasurable)
    ?_ (hq.mono fun x hh => hh.summable) ?_ hq
  · intro n
    filter_upwards [hm] with x hx
    have ha := aq_pos n
    have hp := hx.1
    have h1 := sub_pos.mpr hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold betaPiece betaWeight; positivity)]
  · exact (weight_int (a:=1/4) (b:=1/2) (by norm_num) (by norm_num)).congr
      (hq.mono fun x h => h.tsum_eq.symm)

lemma gamma_poch {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a+n) = Real.Gamma a * poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, poch_succ]
    ring

lemma piece_value (n : ℕ) :
    (∫ x, betaPiece n x ∂unitMeasure) = beta (1/4) (3/4) * v n := by
  unfold betaPiece
  rw [integral_const_mul, weight_integral (by positivity) (by norm_num), beta,beta]
  rw [show (1:ℝ)/4+n+3/4 = n+1 by ring, Real.Gamma_nat_eq_factorial,
    show (1:ℝ)/4+3/4 = 1 by norm_num, Real.Gamma_one, gamma_poch (by norm_num) n]
  unfold v aq; ring

lemma gauss_value :
    HasSum v (Real.sqrt π / Real.Gamma (3/4)^2) := by
  have hp := beta_pos (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 3/4 by norm_num)
  have h : HasSum v (beta (1/4) (1/2) / beta (1/4) (3/4)) := by
    refine (beta_piece_sum.div_const _).congr_fun fun n => ?_
    rw [piece_value, mul_div_cancel_left₀ _ hp.ne']
  have ha := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/4 by norm_num)
  have hb := Real.Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num)
  rw [beta,beta,show (1:ℝ)/4+1/2 = 3/4 by norm_num,show (1:ℝ)/4+3/4 = 1 by norm_num,
    Real.Gamma_one, Real.Gamma_one_half_eq] at h
  convert h using 1; field_simp

end

/-! ## Conserved quotient for the second order equation -/

lemma v_zero : v 0 = 1 := by simp [v,aq,poch]

lemma v_step (n : ℕ) :
    ((n:ℝ)+1)^2 * v (n+1) = ((n:ℝ)+1/4)^2 * v n := by
  rw [v,v,aq,aq,Nat.factorial_succ,poch_succ]
  push_cast
  field_simp; ring

def evenIdx (n : ℕ) := 2*n

lemma even_inj : Function.Injective evenIdx := by
  intro i j hij; unfold evenIdx at hij; omega

noncomputable def ga (d : ℕ) := series (moment v evenIdx d) evenIdx
noncomputable def Ga (d : ℕ) (x : ℝ) := ga d (w x)

lemma GaD (d : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD (Ga d) (gap x * Ga (d+1) x) x :=
  HasD.on_w hx (momentD gauss_value.summable even_inj d (w_disk hx))

lemma ga_sum (d : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => (n:ℝ)^d * v n * t^(evenIdx n)) (ga d t) := by
  apply (moment_sum gauss_value.summable even_inj d ht).hasSum.congr_fun
  intro i; rw [moment,show ((evenIdx i : ℝ)/2) = i by unfold evenIdx; push_cast; ring]

lemma ga_relation {t : ℝ} (ht : |t| < 1) :
    (1-t^2) * ga 2 t = t^2*(ga 1 t / 2 + ga 0 t / 16) := by
  have h := (ga_sum 2 ht).add (((ga_sum 1 ht).div_const 2).add ((ga_sum 0 ht).div_const 16))
  have s := hs_shift (c := t^2) (ga_sum 2 ht) h
  have eq := s (by
    intro n; rw [show evenIdx (n+1) = evenIdx n + 2 by unfold evenIdx;omega,pow_add,Nat.cast_succ,v_step n]
    ring)
  norm_num at eq; linarith

lemma Ga_second {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    gap x^2 * Ga 2 x = amp x^2 * (32*Ga 1 x + 4*Ga 0 x) := by
  have hd := in_disk (Set.Ioo_subset_Icc_self hx)
  have h := congrArg (fun y => y * mass x^2) (ga_relation (w_disk hx))
  rw [mul_right_comm, complement hd, mul_right_comm (w x^2), ← mul_pow, w_eq hd] at h
  unfold Ga; linear_combination h

noncomputable def defect (x : ℝ) := gap x * Ga 1 x - (slope x / 2) * Ga 0 x

lemma defectD {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) :
    HasD defect (slope x/2 * defect x) x := by
  obtain ⟨_,c,s⟩ := systemD (in_disk (Set.Ioo_subset_Icc_self hx))
  apply ((c.mul (GaD 1 hx)).sub ((s.over 2).mul (GaD 0 hx))).convert
  unfold defect; norm_num; linear_combination Ga_second hx

lemma Ga_zero (d : ℕ) : Ga d 0 = (0:ℝ)^d := by
  rw [Ga, origin.2.2.2.2, ← (ga_sum d disk0).tsum_eq, tsum_eq_single 0]
  · simp [evenIdx,v_zero]
  · intro n hn; simp [evenIdx, hn]

lemma Ga_cont (d : ℕ) :
    ContinuousWithinAt (Ga d) (Set.Icc 0 nome) 0 :=
  (momentD gauss_value.summable even_inj d
    (show |w 0| < 1 by simp [origin.2.2.2.2])).cont.comp_continuousWithinAt
      (w_cont _ (Set.left_mem_Icc.mpr nome_pos.le))

lemma conserved_square {f : ℝ → ℝ}
    (h0 : ContinuousWithinAt f (Set.Icc 0 nome) 0)
    (hd : ∀ t ∈ Set.Ioo 0 nome, HasD f (slope t/2 * f t) t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : f x ^ 2 = mass x * f 0 ^ 2 := by
  have hz := (h0.pow 2).div (systemD disk0).1.cont.continuousWithinAt (mass_pos disk0).ne'
  have hh : ∀ t ∈ Set.Ioo 0 nome, HasD (fun y => f y^2 / mass y) 0 t := by
    intro t ht
    have h := in_disk (Set.Ioo_subset_Icc_self ht)
    apply ((hd t ht).squared.div (systemD h).1 (mass_pos h).ne').convert
    ring
  have eq := zeroD (f := fun y => f y^2 / mass y) hz hh hx
  rw [origin.1, div_one, div_eq_iff (mass_pos (in_disk (Set.Ioo_subset_Icc_self hx))).ne',
    mul_comm (f 0 ^ 2)] at eq
  exact eq

lemma defect_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : defect x = 0 := by
  have hc := (systemD disk0).2.1.cont
  have hs := (systemD disk0).2.2.cont
  have hg := Ga_cont
  have h0 : ContinuousWithinAt defect (Set.Icc 0 nome) 0 := by unfold defect; fun_prop
  have h := conserved_square h0 (fun _ h => defectD h) hx
  have hd : defect 0 = 0 := by simp [defect, Ga_zero, origin.2.2.1]
  simpa [hd] using h

lemma Ga_mass {x : ℝ} (hx : x ∈ Set.Ioo 0 nome) : Ga 0 x ^ 2 = mass x := by
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 nome) : HasD (Ga 0) (slope t/2 * Ga 0 t) t :=
    (GaD 0 ht).convert (sub_eq_zero.mp (defect_zero ht))
  simpa [Ga_zero] using conserved_square (Ga_cont 0) hd hx

lemma Ga_series : Ga 0 = fun x => series v evenIdx (w x) := by
  funext x; simp [Ga,ga,series,moment]

lemma mass_value : mass nome = π / Real.Gamma (3/4)^4 := by
  have hc : ContinuousOn (Ga 0) (Set.Icc 0 nome) := by
    rw [Ga_series]
    exact (series_cont gauss_value.summable evenIdx).comp w_cont w_range
  have h := to_right (f := fun t => Ga 0 t ^ 2) (g := mass) nome_pos
    ((hc _ (Set.right_mem_Icc.mpr nome_pos.le)).pow 2)
    (systemD at_nome).1.cont.continuousWithinAt (fun _ h => Ga_mass h)
  simp only [← h, Ga_series,w_nome, series]
  simp only [one_pow, mul_one, gauss_value.tsum_eq, div_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ## Evaluation of the sum and simplification of the volume expression -/

lemma F_value : F 1 = value := by
  rw [F_nome, K_exit, K_bcc, mass_value, value, ratio, wholeVolume]
  have hp := Real.pi_pos
  have hg := Real.Gamma_pos_of_pos (show (0:ℝ) < 3/4 by norm_num)
  field_simp; ring

theorem full :
    Summable exitTerm ∧ Summable treeTerm ∧ HasSum term value ∧
      wholeVolume/16 + (∑' n, term n)/27 =
        (wholeVolume * (1-squareExit) + bcc/ratio)/8 - 1/6 := by
  have h : HasSum term value := by
    rw [← F_value, F, series]
    simpa only [one_pow, mul_one] using term_sum.hasSum
  refine ⟨exit_sum.summable, tree_sum, h, ?_⟩
  rw [h.tsum_eq, value]; ring

end OMA.P_mse_2577336_c2

theorem OMA.solution : type_of% @OMA.S_mse_2577336_c2.main :=
  OMA.P_mse_2577336_c2.full
