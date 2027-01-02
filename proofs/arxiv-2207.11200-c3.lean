import OMAStatements.S_arxiv_2207_11200_c3
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# The leftmost diagonal of the Circuit Array

Evans and Hendel, https://arxiv.org/pdf/2207.11200, (8.1), §14 and Tables 3–4.

The discrete reduction is due to kent234535. Cameron-Lyons obtained
the leading term by generating functions in
https://github.com/lefttosolve2/open-math-agents/issues/426398#issuecomment-8273729203.
Here odd cosine modes give the limiting ratios, effective two-sided bounds
and strict monotonicity for all six comparison columns of Table 4.
-/

open Filter Topology OMA.S_arxiv_2207_11200_c3

namespace OMA.P_arxiv_2207_11200_c3

/-! ## Reduction of the circuit to finite differences -/

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b7041881dedf12b949fe6241af56235a6dc9a91/statements/arxiv-2207.11200-c2.lean#L19-L51 (via LTS Wiki)
-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b7041881dedf12b949fe6241af56235a6dc9a91/proofs/arxiv-2207.11200-c2.lean#L3-L345 (via LTS Wiki)
-- Credit: @kent234535

def numerator (s : ℕ) : ℚ := 2 ^ (4 * s - 7) * leftDiagonal s

open Finset

/-! 在均匀区域，单条对角线只需记录左边电阻 L 与其余两边的共同电阻 B。
两条等臂为 x = LB/(L+2B)，第三臂的两倍为 B-x。 -/

abbrev Profile := ℕ → ℚ × ℚ

def arm (g : Profile) (i : ℕ) : ℚ :=
  (g i).1 * (g i).2 / ((g i).1 + 2 * (g i).2)

def twiceThird (g : Profile) (i : ℕ) : ℚ := (g i).2 - arm g i

def reduceRow (g : Profile) : Profile
  | 0 => (2 * arm g 0, twiceThird g 0 + arm g 1)
  | i + 1 => (2 * arm g (i+1) + 2 * arm g (i+1) ^ 2 / twiceThird g i,
              twiceThird g (i+1) + arm g (i+2))

def circuit : ℕ → Profile
  | 0 => fun _ => (1, 1)
  | s + 1 => reduceRow (circuit s)

def Positive (g : Profile) : Prop := ∀ i, 0 < (g i).1 ∧ 0 < (g i).2

variable {g : Profile}

lemma axPos (h : Positive g) (i : ℕ) : 0 < arm g i := by
  have ⟨hl,hb⟩ := h i
  unfold arm
  positivity

lemma gapPos (h : Positive g) (i : ℕ) : 0 < twiceThird g i := by
  have ⟨hl,hb⟩ := h i
  unfold twiceThird arm
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hb]

lemma rowPos (h : Positive g) : Positive (reduceRow g) := by
  intro i
  cases i with
  | zero =>
    exact ⟨mul_pos (by norm_num) (axPos h 0), add_pos (gapPos h 0) (axPos h 1)⟩
  | succ i =>
    have h₁ := axPos h (i+1)
    have h₂ := gapPos h i
    refine ⟨?_, add_pos (gapPos h (i+1)) (axPos h (i+2))⟩
    rw [reduceRow]
    dsimp
    positivity

lemma circuitPos (s : ℕ) : Positive (circuit s) := by
  induction s with
  | zero => intro i; exact ⟨by norm_num [circuit], by norm_num [circuit]⟩
  | succ s hs => exact rowPos hs

def isoTri (g : Profile) (i : ℕ) : Triangle :=
  ⟨(g i).1, (g i).2, (g i).2⟩

lemma top_eq (g : Profile) (i : ℕ) : topArm (isoTri g i) = arm g i := by
  simp only [topArm, isoTri, arm, two_mul, add_assoc]

lemma left_eq (g : Profile) (i : ℕ) : leftArm (isoTri g i) = arm g i :=
  top_eq g i

lemma right_eq (hp : Positive g) (i : ℕ) :
    rightArm (isoTri g i) = twiceThird g i / 2 := by
  obtain ⟨hl,hb⟩ := hp i
  simp only [rightArm, isoTri, twiceThird, arm, add_assoc, ← two_mul]
  field_simp
  ring

lemma left_link (g : Profile) (i : ℕ) :
    link i (arm g i) (arm g i) (twiceThird g (i-1) / 2) = (reduceRow g i).1 := by
  cases i <;> simp [link, reduceRow] <;> ring

lemma rowB (g : Profile) (i : ℕ) :
    (reduceRow g i).2 = twiceThird g i + arm g (i+1) := by
  cases i <;> rfl

lemma other_link (hp : Positive g) (i r : ℕ) (hr : 0 < r) :
    link r (twiceThird g i / 2) (arm g (i+1)) (arm g (i+1)) = (reduceRow g i).2 := by
  simp only [link, Nat.ne_of_gt hr, ↓reduceIte, rowB, mul_div_cancel_right₀ _ (axPos hp (i+1)).ne']
  ring

/-- 离右边和底边都至少 s 格时，约化 s 次所得三角形只依赖于左边距离 i。
归纳中显式追踪原网格的六个三角形。 -/
lemma uniform (s i k h : ℕ) (hk : s ≤ k) (hh : s ≤ h) :
    grid s i k h = isoTri (circuit s) i := by
  induction s generalizing i k h with
  | zero => rfl
  | succ s ih =>
    have hp := circuitPos s
    simp only [grid, contract,
      ih i k (h+1) (by omega) (by omega),
      ih i (k+1) h (by omega) (by omega),
      ih (i+1) k h (by omega) (by omega),
      ih (i-1) (k+1) (h+1) (by omega) (by omega),
      ih (i+1) (k-1) (h+1) (by omega) (by omega),
      ih (i+1) (k+1) (h-1) (by omega) (by omega),
      top_eq, left_eq, right_eq hp, left_link,
      other_link hp i k (by omega), other_link hp i h (by omega)]
    rfl

lemma diagonal_eq (s : ℕ) : leftDiagonal (s+1) = (circuit (s+1) 0).1 := by
  cases s with
  | zero => norm_num [leftDiagonal, grid, contract, link, leftArm, topArm, circuit, reduceRow, arm]
  | succ s =>
    unfold leftDiagonal
    rw [uniform _ _ _ _ (by omega) (by omega)]
    rfl

/-! 对角线 i 上的等臂占公共边阻的比例记为 a。其与相邻对角线
耦合的系数记为 b。u 是先后使用 a、b 两次加权后留在原位置的系数。
下面三条代数关系说明约化一轮后这些权重如何变化。 -/

def a (g : Profile) (i : ℕ) : ℚ := arm g i / (g i).2
def b (g : Profile) (i : ℕ) : ℚ := arm g (i+1) / ((g i).2 + arm g (i+1))
def u (g : Profile) (i : ℕ) : ℚ :=
  (reduceRow g i).2 / ((g i).2 + arm g (i+1))

lemma u_eq (h : Positive g) (i : ℕ) : u g i = 1 - a g i * (1 - b g i) := by
  have hb := (h i).2
  have hx := axPos h (i+1)
  unfold u a b
  rw [rowB]
  unfold twiceThird
  field_simp
  ring

lemma u_alt (g : Profile) (i : ℕ) :
    u g i = (reduceRow g i).2 / (arm g i + (reduceRow g i).2) := by
  unfold u
  congr 1
  rw [rowB, twiceThird]
  ring

lemma boundary (h : Positive g) :
    arm (reduceRow g) 0 = u g 0 * arm g 0 ∧
    a (reduceRow g) 0 = 1 - u g 0 := by
  have hx := axPos h 0
  have hw := (rowPos h 0).2
  rw [u_alt]
  unfold a
  rw [show arm (reduceRow g) 0 = 2 * arm g 0 * (reduceRow g 0).2 /
      (2 * arm g 0 + 2 * (reduceRow g 0).2) from rfl]
  constructor <;> field_simp
  ring

lemma innerCalc (z w t : ℚ) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t) :
    let l := 2*z + 2*z^2/t
    let x := l*w/(l+2*w)
    x / (t+z+x) * (t+z) = w / (z+w) * z ∧
    x / w * (1 - x / (t+z+x)) = 1 - w / (z+w) := by
  dsimp
  constructor <;> field_simp <;> ring

lemma innerStep (h : Positive g) (i : ℕ) :
    b (reduceRow g) i * u g i = u g (i+1) * b g i ∧
    a (reduceRow g) (i+1) * (1 - b (reduceRow g) i) = 1 - u g (i+1) := by
  have H := innerCalc _ _ _ (axPos h (i+1)) ((rowPos h (i+1)).2) (gapPos h i)
  rw [← rowB g i] at H
  change b (reduceRow g) i * (reduceRow g i).2 =
      (reduceRow g (i+1)).2 / (arm g (i+1) + (reduceRow g (i+1)).2) * arm g (i+1) ∧
      a (reduceRow g) (i+1) * (1 - b (reduceRow g) i) =
      1 - (reduceRow g (i+1)).2 / (arm g (i+1) + (reduceRow g (i+1)).2) at H
  rw [u_alt g (i+1)]
  refine ⟨?_, H.2⟩
  change b (reduceRow g) i * ((reduceRow g i).2 / ((g i).2 + arm g (i+1))) = _
  rw [← mul_div_assoc, H.1, mul_div_assoc]
  rfl

/-! 对每一列系数 p(n,·) 做一次相邻加权平均 q。
若 p 满足下面的边界和内部关系，q 就满足约化后电路上的相同关系。
在边界处这恰好把 n 平移一位。 -/

abbrev Table := ℕ → ℕ → ℚ

def avg (g : Profile) (p : Table) (n i : ℕ) : ℚ :=
  (1 - a g i) * p n i + a g i * p n (i+1)

structure Waves (g : Profile) (p : Table) : Prop where
  start : p 0 0 = 2 * arm g 0
  init : ∀ i, p 0 (i+1) = b g i * p 0 i
  edge : ∀ n, p (n+1) 0 = avg g p n 0
  step : ∀ n i, p (n+1) (i+1) =
    b g i * p (n+1) i + (1 - b g i) * avg g p n (i+1)

variable {p : Table}

lemma avg_zero (h : Positive g) (w : Waves g p) (i : ℕ) :
    avg g p 0 i = u g i * p 0 i := by
  unfold avg
  rw [w.init i, u_eq h]
  ring

lemma avg_succ (h : Positive g) (w : Waves g p) (n i : ℕ) :
    avg g p (n+1) i =
    u g i * p (n+1) i + (1 - u g i) * avg g p n (i+1) := by
  rw [avg, w.step, u_eq h]
  ring

lemma transfer (h : Positive g) (w : Waves g p) :
    Waves (reduceRow g) (avg g p) := by
  constructor
  · rw [avg_zero h w, w.start, (boundary h).1]
    ring
  · intro i
    rw [avg_zero h w, avg_zero h w, w.init, ← mul_assoc, ← mul_assoc, (innerStep h i).1]
  · intro n
    rw [avg_succ h w, w.edge]
    conv_rhs => rw [avg, (boundary h).2]
    ring
  · intro n i
    rw [avg_succ h w n (i+1), avg_succ h w n i, w.step]
    conv_rhs => enter [2, 2]; rw [avg]
    obtain ⟨h₁,h₂⟩ := innerStep h i
    linear_combination -p (n+1) i * h₁ + avg g p n (i+1) * h₁ +
      (avg g p n (i+1) - avg g p n (i+2)) * h₂

lemma read_edge (s n : ℕ) (w : Waves (circuit s) p) :
    p n 0 = leftDiagonal (s + n + 1) := by
  induction n generalizing s p with
  | zero => rw [Nat.add_zero, diagonal_eq]; exact w.start
  | succ n ih =>
    have hp := circuitPos s
    rw [w.edge, ih (s+1) (transfer hp w)]
    congr 1
    omega

/-! 第一次约化后，先把第 (n,i) 项乘以 2·16^n·4^i，
使内部递推只用到整数系数。这也正好消去了边界项的指定分母。 -/

def advance (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 12 * v 0 + v 1
  | i+1 => advance v i + 8 * v (i+1) + v (i+2)

def f : Table
  | 0 => fun _ => 1
  | n+1 => advance (f n)

def wave (n i : ℕ) : ℚ := f n i / (2 * 16 ^ n * 4 ^ i)

lemma firstArm : arm (circuit 1) 0 = 1/4 := by
  norm_num [arm, circuit, reduceRow, twiceThird]

lemma firstA : a (circuit 1) 0 = 1/4 := by
  norm_num [a, arm, circuit, reduceRow, twiceThird]

lemma otherA (i : ℕ) : a (circuit 1) (i+1) = 1/3 := by
  norm_num [a, arm, circuit, reduceRow, twiceThird]

lemma firstB (i : ℕ) : b (circuit 1) i = 1/4 := by
  cases i <;> norm_num [b, arm, circuit, reduceRow, twiceThird]

lemma firstWaves : Waves (circuit 1) wave := by
  constructor
  · rw [firstArm]
    norm_num [wave, f]
  · intro i
    rw [firstB]
    simp only [wave, f, pow_succ]
    field_simp
  · intro n
    rw [avg, firstA]
    simp only [wave, f, advance, pow_succ, pow_zero]
    field_simp
    ring
  · intro n i
    rw [avg, firstB, otherA]
    simp only [wave, f, advance, pow_succ]
    field_simp
    ring

lemma num_eq (n : ℕ) : numerator (2 + n) = f n 0 := by
  have hh := read_edge 1 n firstWaves
  rw [show 1 + n + 1 = 2 + n by omega] at hh
  rw [numerator, ← hh, wave, show 4 * (2 + n) - 7 = 1 + 4*n by omega, pow_add,
    pow_mul, pow_one, pow_zero, mul_one, show (2 : ℚ)^4 = 16 by norm_num]
  field_simp

def diff (n : ℕ) : ℕ → ℕ → ℚ
  | 0 => f n
  | k+1 => fun i => diff n k (i+1) - diff n k i

lemma diff_step (n k i : ℕ) : diff (n+1) (k+1) i =
    9 * diff n k i + 10 * diff n (k+1) i + diff n (k+2) i := by
  induction k generalizing i with
  | zero =>
    simp only [diff, f, advance]
    ring
  | succ k ih =>
    change diff (n+1) (k+1) (i+1) - diff (n+1) (k+1) i = _
    rw [ih, ih]
    simp only [diff]
    ring

def d (n k : ℕ) : ℚ := diff n k 0

lemma d_step (n k : ℕ) : d (n+1) (k+1) =
    9 * d n k + 10 * d n (k+1) + d n (k+2) :=
  diff_step n k 0

lemma d_edge (n : ℕ) : d (n+1) 0 = 13 * d n 0 + d n 1 := by
  simp only [d, diff, f, advance]
  ring

lemma diff_init (k i : ℕ) : diff 0 (k+1) i = 0 := by
  induction k generalizing i with
  | zero => simp [diff, f]
  | succ k ih =>
    change diff 0 (k+1) (i+1) - diff 0 (k+1) i = 0
    rw [ih, ih, sub_zero]

end

open Real Filter Topology intervalIntegral

/-! ## Integral representation of the left edge -/

noncomputable def symbol (x : ℝ) : ℝ := 1 - 3/4 * sin x ^ 2
noncomputable def mode (k : ℕ) (x : ℝ) : ℝ := cos ((2*(k:ℝ) + 1)*x)

noncomputable def integrand (n k : ℕ) (x : ℝ) : ℝ :=
  symbol x ^ n * cos x * mode k x

noncomputable def moment (n k : ℕ) : ℝ :=
  ∫ x in 0..π/2, integrand n k x

noncomputable def oddWallis (n : ℕ) : ℝ :=
  ∫ x in 0..π/2, cos x ^ (2*n+1)

noncomputable def scale : ℝ := √3 / 2

lemma even_zero (k : ℕ) :
    (∫ x in 0..π/2, cos ((2*((k:ℝ)+1))*x)) = 0 := by
  rw [integral_comp_mul_left cos (by positivity), integral_cos]
  simp [show 2 * ((k:ℝ) + 1) * (π / 2) = ((k+1:ℕ):ℝ)*π by push_cast; ring,
    show sin (((k : ℝ) + 1) * π) = 0 by exact_mod_cast sin_nat_mul_pi (k+1)]

lemma moment00 : moment 0 0 = π/4 := by
  change (∫ x in 0..π/2, integrand 0 0 x) = π/4
  simp [integrand, mode, ← sq, integral_cos_pow 0]
  ring

lemma moment0S (k : ℕ) : moment 0 (k+1) = 0 := by
  have hp (x : ℝ) : 2 * integrand 0 (k+1) x =
      cos ((2*((k:ℝ)+1))*x) + cos ((2*((↑(k+1:ℕ):ℝ)+1))*x) := by
    simp only [integrand, mode, pow_zero, one_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_comm (cos x), ← mul_assoc, two_mul_cos_mul_cos, show (2 * ((k:ℝ)+1)+1)*x-x = 2*(k+1)*x by ring, show (2 * ((k:ℝ)+1)+1)*x+x = 2*(k+1+1)*x by ring]
  apply (mul_eq_zero.mp (show 2 * moment 0 (k+1) = 0 from ?_)).resolve_left (by norm_num)
  simp only [moment, ← integral_const_mul, hp]
  rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _), even_zero, even_zero, zero_add]

lemma shift_mode (k : ℕ) (x : ℝ) :
    2 * mode k x * cos (2*x) = mode (k-1) x + mode (k+1) x := by
  simp only [mode, two_mul_cos_mul_cos, Nat.cast_add, Nat.cast_one]
  cases k <;> simp <;> ring_nf
  rw [cos_neg, add_comm]

lemma symbol_eq (x : ℝ) : 16 * symbol x = 10 + 6 * cos (2*x) := by
  simp only [symbol, cos_two_mul]
  linarith only [sin_sq_add_cos_sq x]

lemma step_fun (n k : ℕ) (x : ℝ) :
    16 * integrand (n+1) k x = 3 * integrand n (k-1) x + 10 * integrand n k x +
      3 * integrand n (k+1) x := by
  simp only [integrand, pow_succ]
  linear_combination symbol x ^ n * cos x * mode k x * symbol_eq x +
    3 * symbol x ^ n * cos x * shift_mode k x

lemma cont_integrand (n k : ℕ) : Continuous (integrand n k) := by
  unfold integrand symbol mode
  fun_prop

lemma moment_step (n k : ℕ) :
    16 * moment (n+1) k = 3 * moment n (k-1) + 10 * moment n k + 3 * moment n (k+1) := by
  have hi (j : ℕ) (r : ℝ) :
      IntervalIntegrable (fun x => r * integrand n j x) MeasureTheory.volume 0 (π/2) :=
    (continuous_const.mul (cont_integrand n j)).intervalIntegrable _ _
  simp only [moment, ← integral_const_mul, step_fun, integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    integral_add (hi _ _) (hi _ _)]

lemma spectral (n k : ℕ) :
    π * (d n k : ℝ) = 4 * 16 ^ n * 3 ^ k * moment n k := by
  induction n generalizing k
  case zero => cases k <;> simp [d, diff_init, moment00, moment0S, show diff 0 0 0 = 1 from rfl]; ring
  rename_i n ih
  have e := moment_step n k
  cases k <;> norm_num only [Nat.zero_sub, Nat.add_sub_cancel, d_edge, d_step,
    Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at e ⊢
  · linear_combination 13 * ih 0 + ih 1 - 4 * 16 ^ n * e
  rename_i k
  linear_combination 9 * ih k + 10 * ih (k+1) + ih (k+2) - 4 * 16 ^ n * 3 ^ (k+1) * e

lemma d_eq_edge (n : ℕ) : (d n 0 : ℝ) = 2 * 16^n * edge (n+2) := by
  change (↑(f n 0) : ℝ) = 2 * 16^n * (leftDiagonal (n+2) : ℝ)
  rw [← num_eq, numerator, Nat.add_comm 2 n, show 4 * (n + 2) - 7 = 1 + 4 * n by omega,
    pow_add, pow_mul, pow_one, show (2:ℚ)^4 = 16 by norm_num]
  norm_num

lemma edge_moment (n : ℕ) : π * edge (n+2) = 2 * moment n 0 := by
  have h := spectral n 0
  rw [d_eq_edge] at h
  apply mul_left_cancel₀ (by positivity : (2:ℝ) * 16 ^ n ≠ 0)
  linear_combination h

/-! ## Comparison with odd Wallis integrals -/

lemma scaleFacts : 0 < scale ∧ scale ≤ 1 ∧ scale ^ 2 = 3/4 := by
  have h : scale ^ 2 = 3/4 := by norm_num [scale, div_pow]
  exact ⟨by unfold scale; positivity, by nlinarith, h⟩

noncomputable def partialMoment (n : ℕ) (r : ℝ) : ℝ := ∫ y in 0..r, (1 - y^2)^n

lemma partial_eq (n : ℕ) (r : ℝ) :
    partialMoment n r =
    ∫ x in 0..π/2, (1 - (r * sin x)^2)^n * (r * cos x) := by
  have h := integral_comp_mul_deriv (a := 0) (b := π/2) (f := fun x => r * sin x)
    (f' := fun x => r * cos x) (g := fun y => (1-y^2)^n)
    (fun x _ => (hasDerivAt_sin x).const_mul r)
    (by fun_prop) (by fun_prop)
  simpa [partialMoment] using h.symm

lemma partial_one (n : ℕ) : partialMoment n 1 = oddWallis n := by
  simp only [partial_eq, one_mul, ← Real.cos_sq', oddWallis, pow_succ _ (2*n), pow_mul]

lemma partial_scale (n : ℕ) :
    partialMoment n scale = ∫ x in 0..π / 2, symbol x ^ n * (scale * cos x) := by
  simp only [partial_eq, mul_pow, scaleFacts.2.2, symbol]

lemma moment_eq (n : ℕ) :
    moment n 0 = ∫ x in 0..π / 2, symbol x ^ n * cos x ^ 2 := by
  simp [moment, integrand, mode, sq, mul_assoc]

lemma symbol_nonneg (x : ℝ) : 0 ≤ symbol x := by
  unfold symbol
  nlinarith only [sin_sq_add_cos_sq x, sq_nonneg (cos x)]

lemma upper_partial (n : ℕ) :
    scale * moment n 0 ≤ partialMoment n scale := by
  rw [partial_scale, moment_eq, ← integral_const_mul]
  apply integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)
  intro x hx
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  nlinarith only [mul_nonneg (mul_nonneg scaleFacts.1.le (pow_nonneg (symbol_nonneg x) n))
    (mul_nonneg hc (sub_nonneg.mpr (cos_le_one x)))]

lemma lower_partial (n : ℕ) :
    4 * partialMoment (n + 1) scale - partialMoment n scale ≤ 3 * scale * moment n 0 := by
  rw [partial_scale, partial_scale, moment_eq, ← integral_const_mul, ← integral_const_mul]
  rw [← integral_sub (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)]
  apply integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold symbol; fun_prop) _ _)
  intro x hx
  have hq : 4 * symbol x - 1 = 3 * cos x ^ 2 := by unfold symbol; rw [sin_sq]; ring
  rw [pow_succ]
  nlinarith only [congrArg (fun r => r * (symbol x ^ n * (scale * cos x))) hq,
    mul_nonneg (mul_nonneg scaleFacts.1.le (pow_nonneg (symbol_nonneg x) n))
      (mul_nonneg (sq_nonneg (cos x)) (sub_nonneg.mpr (cos_le_one x)))]

noncomputable def tailMoment (n : ℕ) : ℝ :=
  ∫ y in scale..1, (1 - y ^ 2) ^ n

lemma tail_split (n : ℕ) :
    partialMoment n scale + tailMoment n = oddWallis n := by
  rw [← partial_one, partialMoment, partialMoment, tailMoment]
  exact integral_add_adjacent_intervals (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma tail_pos (n : ℕ) : 0 ≤ tailMoment n := by
  apply integral_nonneg scaleFacts.2.1
  intro y hy
  exact pow_nonneg (by nlinarith [hy.1, hy.2, scaleFacts.1]) n

lemma tail_small (n : ℕ) : 4 * tailMoment (n + 1) ≤ tailMoment n := by
  rw [tailMoment, tailMoment, ← integral_const_mul]
  apply integral_mono_on scaleFacts.2.1
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro y hy
  have hp : 0 ≤ (1 - y ^ 2) ^ n := pow_nonneg (by nlinarith [hy.1, hy.2, scaleFacts.1]) _
  rw [pow_succ]
  nlinarith only [mul_nonneg hp (show 0 ≤ 4 * y ^ 2 - 3 by
    nlinarith [hy.1, scaleFacts.1, scaleFacts.2.2])]

lemma moment_bounds (n : ℕ) :
    4 * oddWallis (n + 1) - oddWallis n ≤ 3 * scale * moment n 0 ∧
    scale * moment n 0 ≤ oddWallis n := by
  constructor <;> linarith only [tail_split n, tail_split (n + 1), tail_pos n,
    tail_small n, lower_partial n, upper_partial n]

lemma odd_zero : oddWallis 0 = 1 := by
  simp [oddWallis]

lemma odd_succ (n : ℕ) :
    oddWallis (n + 1) = (2*(n:ℝ)+2)/(2*n+3) * oddWallis n := by
  rw [oddWallis, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, integral_cos_pow]
  simp [oddWallis]
  exact Or.inl (by ring)

lemma odd_pos (n : ℕ) : 0 < oddWallis n := by
  induction n with
  | zero => simp [odd_zero]
  | succ n ih => rw [odd_succ]; positivity

lemma W_eq (n : ℕ) : Wallis.W n = (2*(n:ℝ)+1) * oddWallis n ^ 2 := by
  induction n with
  | zero => simp [Wallis.W, odd_zero]
  | succ n ih =>
    rw [Wallis.W_succ, ih, odd_succ, Nat.cast_succ]
    field_simp
    ring

lemma A_eq (n : ℕ) : approxA (n + 1) = 2 / 3 * oddWallis n := by
  induction n with
  | zero => simp [approxA, odd_zero]
  | succ n ih =>
    simp only [approxA, Nat.add_sub_cancel, Finset.prod_range_succ, odd_succ] at *
    rw [← mul_assoc, ih]
    ring

/-! ## Effective bounds and the three limits -/

lemma A_sq (n : ℕ) :
    (approxA (n + 1) / approxP (n + 1)) ^ 2 =
      (2 + 2 / (2 * (n : ℝ) + 1)) * Wallis.W n / π := by
  rw [A_eq, approxP, Nat.cast_succ, div_pow, sq_sqrt (by positivity), W_eq]
  field_simp
  ring

lemma tiny (a c d : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => a / (c * n + d)) atTop (𝓝 0) := by
  exact (tendsto_atTop_add_const_right _ d
    (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_div_atTop a

lemma A_pos (n : ℕ) : 0 < approxA (n + 1) := by
  rw [A_eq]
  exact mul_pos (by norm_num) (odd_pos n)

lemma ratio_large : 1 < (11/12) * ratioLimit := by
  rw [ratioLimit, ← mul_div_assoc, lt_div_iff₀ pi_pos]
  nlinarith only [pi_lt_d2, sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg (3:ℝ),
    mul_nonneg (sqrt_nonneg (3:ℝ)) (sub_nonneg.mpr pi_lt_d2.le)]

lemma AP_limit : Tendsto (fun s => approxA s / approxP s) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (((tendsto_const_nhds (x := 2)).add (tiny 2 2 1 (by norm_num))).mul
    Wallis.tendsto_W_nhds_pi_div_two).div_const π
  rw [show (2 + (0:ℝ)) * (π / 2) / π = 1 by field_simp; ring] at h
  have g := h.sqrt
  rw [sqrt_one] at g
  apply g.congr'
  apply Eventually.of_forall
  intro n
  simp only [← A_sq]
  exact sqrt_sq (div_nonneg (A_pos n).le (sqrt_nonneg _))

lemma ratio_gt : 1 < ratioLimit := by
  linarith only [ratio_large]

lemma ratio_scale : ratioLimit * scale = 3 / π := by
  rw [ratioLimit, scale]
  field_simp
  exact sq_sqrt (by norm_num)

lemma ratio_eq (n : ℕ) :
    edge (n + 2) / approxA (n + 2) =
      ratioLimit * (scale * moment n 0 / oddWallis (n + 1)) := by
  rw [show n + 2 = n + 1 + 1 from rfl, A_eq, ← mul_div_assoc,
    ← mul_assoc ratioLimit, ratio_scale]
  have hw := odd_pos (n + 1)
  field_simp
  linarith only [edge_moment n]

lemma odd_back (n : ℕ) :
    (1 + 1 / (2 * (n : ℝ) + 2)) * oddWallis (n + 1) = oddWallis n := by
  rw [odd_succ]
  field_simp
  ring

lemma odd_floor (n : ℕ) :
    (1 - 1 / (6 * (n : ℝ) + 6)) * oddWallis (n + 1) =
      (4 * oddWallis (n + 1) - oddWallis n) / 3 := by
  rw [← odd_back n]
  field_simp
  ring

lemma bounds (n : ℕ) :
    ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6)) ≤ edge (n + 2) / approxA (n + 2) ∧
    edge (n + 2) / approxA (n + 2) ≤ ratioLimit * (1 + 1 / (2 * (n : ℝ) + 2)) := by
  have hr : 0 ≤ ratioLimit := le_trans zero_le_one ratio_gt.le
  rw [ratio_eq]
  constructor <;> apply mul_le_mul_of_nonneg_left _ hr
  · rw [le_div_iff₀ (odd_pos _), odd_floor]
    linarith only [(moment_bounds n).1]
  · rw [div_le_iff₀ (odd_pos _), odd_back]
    exact (moment_bounds n).2

lemma LA_limit : Tendsto (fun s => edge s / approxA s) atTop (𝓝 ratioLimit) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  have hl := ((tendsto_const_nhds (x := 1)).sub (tiny 1 6 6 (by norm_num))).const_mul ratioLimit
  have hu := ((tendsto_const_nhds (x := 1)).add (tiny 1 2 2 (by norm_num))).const_mul ratioLimit
  rw [sub_zero, mul_one] at hl
  rw [add_zero, mul_one] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (bounds n).1) (fun n => (bounds n).2)

lemma LP_limit : Tendsto (fun s => edge s / approxP s) atTop (𝓝 ratioLimit) := by
  have h := LA_limit.mul AP_limit
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  exact div_mul_div_cancel₀ (A_pos n).ne'

/-! ## Three-term recurrence for the actual resistances -/

lemma dsymbol (x : ℝ) :
    HasDerivAt symbol (0 - 3/4 * (2 * sin x * cos x)) x := by
  convert (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_sin x).pow 2).const_mul (3/4)) using 1
  all_goals first | rfl | norm_num

noncomputable def primitive (n : ℕ) (x : ℝ) : ℝ :=
  sin x * cos x ^ 3 * symbol x ^ (n + 1)

noncomputable def combo (n : ℕ) (x : ℝ) : ℝ :=
  ((8 * (n:ℝ) + 24) * integrand (n + 2) 0 x -
   (10 * n + 23) * integrand (n + 1) 0 x + 2 * (n + 1) * integrand n 0 x) / 3

lemma dprimitive (n : ℕ) (x : ℝ) : HasDerivAt (primitive n) (combo n x) x := by
  convert ((hasDerivAt_sin x).mul ((hasDerivAt_cos x).pow 3)).mul
    ((dsymbol x).pow (n + 1)) using 1 <;> try rfl
  simp [combo, integrand, mode, pow_succ _ n, pow_succ _ (n+1)]
  ring_nf
  simp only [symbol, sin_sq]
  ring

lemma moment_rec (n : ℕ) :
    (8 * (n:ℝ) + 24) * moment (n + 2) 0 -
    (10 * n + 23) * moment (n + 1) 0 + 2 * (n + 1) * moment n 0 = 0 := by
  have hc (c : ℝ) (m : ℕ) : Continuous fun x => c * integrand m 0 x :=
    continuous_const.mul (cont_integrand _ _)
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π/2) (f' := combo n)
    (fun x _ => dprimitive n x) (Continuous.intervalIntegrable
      (by unfold combo integrand symbol mode; fun_prop) _ _)
  simp only [combo, integral_div] at h
  rw [integral_add (Continuous.intervalIntegrable
      (by unfold integrand symbol mode; fun_prop) _ _)
      ((hc _ _).intervalIntegrable _ _),
    integral_sub ((hc _ _).intervalIntegrable _ _) ((hc _ _).intervalIntegrable _ _)] at h
  simp [integral_const_mul, primitive] at h
  exact h

lemma edge_rec (n : ℕ) :
    8 * ((n : ℝ) + 3) * edge (n + 4) =
      (10 * (n + 3) - 7) * edge (n + 3) - 2 * (n + 1) * edge (n + 2) := by
  have he (m : ℕ) : moment m 0 = π * edge (m + 2) / 2 := by linarith only [edge_moment m]
  have h := moment_rec n
  rw [he, he, he] at h
  apply mul_left_cancel₀ pi_pos.ne'
  linarith only [h]

lemma edge_init : edge 2 = 1/2 ∧ edge 3 = 13/32 ∧ edge 4 = 178/512 := by
  have h (n : ℕ) := d_eq_edge n
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [d, diff, f, advance] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2]

/-! ## Strict inequalities in Tables 3 and 4 -/

lemma above (n : ℕ) : approxA (n + 3) < edge (n + 3) := by
  have h := (bounds (n + 1)).1
  rw [Nat.cast_succ] at h
  have hi : 1 / (6 * ((n:ℝ) + 1) + 6) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hj := mul_le_mul_of_nonneg_left
    (show (11:ℝ) / 12 ≤ 1 - 1 / (6 * ((n:ℝ) + 1) + 6) by linarith only [hi])
    (le_trans zero_le_one ratio_gt.le)
  apply (one_lt_div (A_pos (n+2))).mp
  linarith only [hj, h, ratio_large]

lemma ratio_step {s x y z : ℝ} (hs : 4 ≤ s) (hy : 0 < y)
    (hp : (2*s-1)*y < (2*s-2)*x)
    (hr : 8*s*z = (10*s-7)*y - 2*(s-2)*x) :
    (2*s+1)*z < 2*s*y := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*s*(s-1) by nlinarith)
  have h := mul_lt_mul_of_pos_left hp
    (show 0 < (s-2)*(2*s+1) by nlinarith)
  linarith only [h, mul_pos (show 0 < 2*s-5 by linarith) hy,
    congrArg (fun r => r * (s-1) * (2*s+1)) hr]

lemma edge_step (n : ℕ) :
    (2*((n:ℝ)+3)+1) * edge (n+4) < 2*(n+3) * edge (n+3) := by
  induction n with
  | zero => norm_num [edge_init.2.1, edge_init.2.2]
  | succ n ih =>
    rw [Nat.cast_succ]
    apply ratio_step (x := edge (n + 3))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (lt_trans (A_pos (n + 3)) (above (n + 1)))
    · linarith only [ih]
    · have h := edge_rec (n + 1)
      rw [Nat.cast_succ] at h
      linarith only [h]

lemma A_step (n : ℕ) :
    (2*((n:ℝ)+3)+1) * approxA (n+4) = 2*(n+3) * approxA (n+3) := by
  rw [show n + 4 = n + 2 + 1 + 1 from rfl, show n + 3 = n + 2 + 1 from rfl,
    A_eq, A_eq, odd_succ, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

lemma dec (n : ℕ) :
    edge (n + 4) / approxA (n + 4) < edge (n + 3) / approxA (n + 3) ∧
    edge (n + 4) - approxA (n + 4) < edge (n + 3) - approxA (n + 3) := by
  have hp : 0 ≤ 2 * ((n : ℝ) + 3) + 1 := by positivity
  rw [div_lt_div_iff₀ (A_pos (n+3)) (A_pos (n+2))]
  constructor <;> apply lt_of_mul_lt_mul_left _ hp
  · linarith only [mul_lt_mul_of_pos_right (edge_step n) (A_pos (n + 2)),
      congrArg (fun z => z * edge (n + 3)) (A_step n)]
  · linarith only [edge_step n, A_step n, above n]

lemma P_pos (n : ℕ) : 0 < approxP (n + 1) := by
  unfold approxP
  positivity

lemma AP_step (n : ℕ) :
    approxA (n+2) / approxP (n+2) < approxA (n+1) / approxP (n+1) := by
  rw [← sq_lt_sq₀ (div_nonneg (A_pos (n+1)).le (P_pos (n+1)).le)
    (div_nonneg (A_pos n).le (P_pos n).le), A_sq, A_sq, Wallis.W_succ, Nat.cast_succ]
  have hw : 0 < Wallis.W n := by rw [W_eq]; exact mul_pos (by positivity) (pow_pos (odd_pos n) _)
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma P_step (n : ℕ) : approxP (n + 2) < approxP (n + 1) := by
  apply sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_left pi_pos (by positivity) (by push_cast; linarith)

lemma AP_above (n : ℕ) : 1 < approxA (n+1) / approxP (n+1) := by
  have ha : Antitone (fun k : ℕ => approxA (k+1) / approxP (k+1)) :=
    antitone_nat_of_succ_le (fun k => (AP_step k).le)
  exact lt_of_le_of_lt (ha.le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr AP_limit) (n+1)) (AP_step n)

lemma gap_step {x y a b : ℝ} (hb : 0 < b) (hba : b < a)
    (h : y/b < x/a) (ha : 1 < x/a) : y - b < x - a := by
  have hp := lt_trans hb hba
  rw [one_lt_div hp] at ha
  rw [div_lt_div_iff₀ hb hp] at h
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h, mul_pos (sub_pos.mpr ha) (sub_pos.mpr hba)]

lemma LP_base : edge 3 / approxP 3 < edge 2 / approxP 2 := by
  rw [edge_init.1, edge_init.2.1, approxP, approxP, ← sq_lt_sq₀ (by positivity) (by positivity),
    div_pow, sq_sqrt (by positivity), div_pow _ (√_), sq_sqrt (by positivity)]
  field_simp
  norm_num

lemma LP_step (n : ℕ) : edge (n+3) / approxP (n+3) < edge (n+2) / approxP (n+2) := by
  cases n with
  | zero => exact LP_base
  | succ n =>
    have h := mul_lt_mul (dec n).1 (AP_step (n + 2)).le
      (div_pos (A_pos (n + 3)) (P_pos (n + 3)))
      (div_pos (lt_trans (A_pos (n + 2)) (above n)) (A_pos (n + 2))).le
    rwa [div_mul_div_cancel₀ (A_pos (n+3)).ne', div_mul_div_cancel₀ (A_pos (n+2)).ne'] at h

lemma LP_above (n : ℕ) : 1 < edge (n+2) / approxP (n+2) := by
  have ha : Antitone (fun k : ℕ => edge (k+2) / approxP (k+2)) :=
    antitone_nat_of_succ_le (fun k => (LP_step k).le)
  exact lt_of_lt_of_le ratio_gt (ha.le_of_tendsto ((tendsto_add_atTop_iff_nat 2).mpr LP_limit) n)

lemma exception : edge 2 / approxA 2 < edge 3 / approxA 3 := by
  norm_num [edge_init.1, edge_init.2.1, approxA, Finset.prod_range_succ]

lemma gap_base : edge 3 - approxA 3 < edge 2 - approxA 2 := by
  norm_num [edge_init.1, edge_init.2.1, approxA, Finset.prod_range_succ]

theorem full :
    Tendsto (fun s => edge s / approxP s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => edge s / approxA s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => approxA s / approxP s) atTop (𝓝 1) ∧
    1 < ratioLimit ∧
    (∀ n : ℕ, ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6)) ≤ edge (n+2) / approxA (n+2) ∧
      edge (n+2) / approxA (n+2) ≤ ratioLimit * (1 + 1 / (2 * (n : ℝ) + 2))) ∧
    edge 2 / approxA 2 < edge 3 / approxA 3 ∧
    edge 3 - approxA 3 < edge 2 - approxA 2 ∧
    (∀ n : ℕ, edge (n+4) / approxA (n+4) < edge (n+3) / approxA (n+3) ∧
      edge (n+4) - approxA (n+4) < edge (n+3) - approxA (n+3)) ∧
    (∀ n : ℕ, edge (n+3) / approxP (n+3) < edge (n+2) / approxP (n+2) ∧
      edge (n+3) - approxP (n+3) < edge (n+2) - approxP (n+2)) ∧
    (∀ n : ℕ, approxA (n+2) / approxP (n+2) < approxA (n+1) / approxP (n+1) ∧
      approxA (n+2) - approxP (n+2) < approxA (n+1) - approxP (n+1)) := by
  exact ⟨LP_limit, LA_limit, AP_limit, ratio_gt, bounds, exception, gap_base, dec,
    fun n => ⟨LP_step n, gap_step (P_pos (n+2)) (P_step (n+1)) (LP_step n) (LP_above n)⟩,
    fun n => ⟨AP_step n, gap_step (P_pos (n+1)) (P_step n) (AP_step n) (AP_above n)⟩⟩

end OMA.P_arxiv_2207_11200_c3

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200_c3.main :=
  OMA.P_arxiv_2207_11200_c3.full
