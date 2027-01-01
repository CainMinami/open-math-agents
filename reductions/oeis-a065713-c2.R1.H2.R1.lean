import OMAReductions.R_oeis_a065713_c2_R1
import Mathlib

/-!
# A065713, second doubling

Center the upper-half indicator on each parity class of decimal digits.
The five possible lifts give the values {-3,-3,2,2,2} or {-2,-2,-2,3,3}.
This removes the predictable contribution of the preceding doubling.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a065713_c2_R1_H2_R1
open Finset Filter
open scoped Topology

/-- The first nonconstant base-five coefficient of a power of 16. -/
lemma lift (j : ℕ) :
    ∃ b : ℕ, ¬5 ∣ b ∧ 16^(5^j) = 1+5^(j+1)*b := by
  induction j with
  | zero => exact ⟨3, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨b,hb,eq⟩ := ih
    let D : ℕ := 5^j
    let t := 2*D*b^2+10*D^2*b^3+25*D^3*b^4+25*D^4*b^5
    refine ⟨b+5*t, by omega, ?_⟩
    rw [pow_succ 5 j, pow_mul, eq]
    unfold t D
    ring

lemma lift_linear (j b : ℕ) (h : 16^(5^j) = 1+5^(j+1)*b) (k : ℕ) :
    ∃ t : ℕ, (16^(5^j))^k = 1+5^(j+1)*(k*b+5*t) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t + 5^j*b*(k*b+5*t), ?_⟩
    rw [pow_succ, ht, h]
    ring

/-- Varying the exponent by 4·5^j fixes the low j+1 digits and
moves the next digit around its entire parity class. -/
lemma progression (j e : ℕ) (he : j+2 ≤ e) :
    ∃ s : ℕ, ¬5 ∣ s ∧ ∀ k : ℕ, ∃ t : ℕ,
      (2:ℕ)^(e+4*5^j*k) = 2^e+10^(j+1)*(2*s*k+10*t) := by
  obtain ⟨b,hb,h⟩ := lift j
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨2^r*b, ?_, fun k => ?_⟩
  · have p : Nat.Prime 5 := by decide
    rw [p.dvd_mul]
    exact not_or.mpr ⟨fun d => (by decide : ¬5 ∣ 2) (p.dvd_of_dvd_pow d),hb⟩
  obtain ⟨t,ht⟩ := lift_linear j b h k
  refine ⟨2^r*t, ?_⟩
  rw [pow_add, pow_mul 2 (4*5^j), pow_mul 2 4, show (2:ℕ)^4 = 16 by decide, ht,
    show (10:ℕ) = 2*5 by decide, mul_pow]
  ring

lemma five (s d : ℕ) (hs : ¬5 ∣ s) (f : ℕ → ℝ) :
    (∑ k ∈ range 5, f ((d+2*s*k)%10)) =
    ∑ k ∈ range 5, f (d%2+2*k) := by
  let u := fun k => (d/2+s*k)%5
  have maps (k : ℕ) (_ : k ∈ range 5) : u k ∈ range 5 :=
    mem_range.mpr (Nat.mod_lt _ (by decide))
  have inj : Set.InjOn u (↑(range 5) : Set ℕ) := by
    intro i hi k hk eq
    have h : s*i ≡ s*k [MOD 5] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl (d/2)) eq
    have cp := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hs
    have e : i%5 = k%5 := Nat.ModEq.cancel_left_of_coprime cp h
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hk)] at e
  have sur : (range 5).image u = range 5 :=
    eq_of_subset_of_card_le (image_subset_iff.mpr maps) (by rw [card_image_of_injOn inj])
  conv_rhs => rw [← sur, sum_image inj]
  apply sum_congr rfl
  intro k _
  congr 1
  unfold u
  rw [mul_assoc]
  omega

/-- Conditional mean zero and second moment six. The offset may depend
arbitrarily on all less significant digits. -/
lemma fiber (j e : ℕ) (he : j+2 ≤ e) (f : ℕ → ℝ) (b : ℝ) :
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let A := fun k => (2:ℕ)^(e+4*5^j*k)
    let v := fun k => f (A k % 10^(j+1)) + b*w (A k / 10^(j+1) % 10)
    (∑ k ∈ range 5, v k) = 5*f (2^e % 10^(j+1)) ∧
    (∑ k ∈ range 5, (v k)^2) = 5*(f (2^e % 10^(j+1)))^2 + 30*b^2 := by
  intro w A v
  obtain ⟨s,hs,prog⟩ := progression j e he
  let a := f (2^e % 10^(j+1))
  let d := 2^e / 10^(j+1)
  have eq (k : ℕ) : v k = a + b*w ((d+2*s*k)%10) := by
    obtain ⟨t,ht⟩ := prog k
    unfold v A a d
    rw [ht, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity),
      ← add_assoc, Nat.add_mul_mod_self_left]
  simp only [eq]
  rw [five s d hs (fun i => a + b*w i), five s d hs (fun i => (a + b*w i)^2)]
  change _ = 5*a ∧ _ = 5*a^2+30*b^2
  rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with h|h <;>
    norm_num [h, w, sum_range_succ] <;> constructor <;> ring

lemma blocks (f : ℕ → ℝ) (n b : ℕ) :
    ∑ k ∈ range (n*b), f k = ∑ i ∈ range n, ∑ j ∈ range b, f (i+n*j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, add_comm (n*b)]

lemma truncate (x r m : ℕ) (hr : r < m) :
    x % 10^(m+1) / 10^(r+1) % 10 = x / 10^(r+1) % 10 := by
  rw [← Nat.mod_mul_right_div_self (x % _), ← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd x (show 10^(r+1)*10 ∣ 10^(m+1) by
      rw [← pow_succ]; exact Nat.pow_dvd_pow 10 (by omega))]

/-- Exact orthogonality in every complete block of exponents in a fixed
class modulo four. We use positions 1 through m, padding with leading zeros
if necessary. The units digit does not vary in such a block. -/
lemma moments (m e : ℕ) (he : m+1 ≤ e) (a : ℕ → ℝ) :
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let S := fun k => ∑ r ∈ range m,
      a r * w ((2:ℕ)^(e+4*k) / 10^(r+1) % 10)
    (∑ k ∈ range (5^m), S k) = 0 ∧
    (∑ k ∈ range (5^m), (S k)^2) = 6*5^m * ∑ r ∈ range m, (a r)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro w S
    let F := fun x : ℕ => ∑ r ∈ range m, a r * w (x / 10^(r+1) % 10)
    let T := fun i : ℕ => F (2^(e+4*i))
    have prev : (∑ i ∈ range (5^m), T i) = 0 ∧
        (∑ i ∈ range (5^m), (T i)^2) = 6*5^m * ∑ r ∈ range m, (a r)^2 :=
      ih (by omega)
    have low (x : ℕ) : F (x % 10^(m+1)) = F x := by
      apply sum_congr rfl
      intro r hr
      rw [truncate _ _ _ (mem_range.mp hr)]
    have step (i : ℕ) :
        (∑ k ∈ range 5, S (i+5^m*k)) = 5*T i ∧
        (∑ k ∈ range 5, (S (i+5^m*k))^2) = 5*(T i)^2 + 30*(a m)^2 := by
      have t := fiber m (e+4*i) (by omega) F (a m)
      dsimp only at t
      simp only [low] at t
      dsimp only [S,T]
      simp only [sum_range_succ _ m, show ∀ k, e+4*(i+5^m*k) = e+4*i+4*5^m*k by intro; ring]
      exact t
    rw [pow_succ, blocks S, blocks (fun i => (S i)^2)]
    constructor
    · simp_rw [fun i => (step i).1]
      rw [← mul_sum, prev.1, mul_zero]
    · simp_rw [fun i => (step i).2]
      rw [sum_add_distrib, ← mul_sum, prev.2, sum_const, nsmul_eq_mul,
        card_range, sum_range_succ]
      push_cast
      ring

lemma carry_at (x r : ℕ) :
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let t := fun d : ℕ => if 5 ≤ d then (1:ℝ) else -1
    let d := (2*x)/10^(r+1)%10
    5*t d = 2*w d + t (x/10^r%10) := by
  intro w t d
  have div : 2*x/10^(r+1) = x/10^r/5 := by
    rw [Nat.div_div_eq_div_mul, pow_succ, show 10^r*10 = 2*(10^r*5) by ring,
      Nat.mul_div_mul_left _ _ (by decide)]
  have p : d%2 = if 5 ≤ x/10^r%10 then 1 else 0 := by
    unfold d
    rw [div]
    split <;> omega
  unfold w t
  rw [p]
  split_ifs <;> norm_num

lemma transfer_sq (x : ℕ) (m : ℕ) :
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let t := fun d : ℕ => if 5 ≤ d then (1:ℝ) else -1
    let U := fun y l : ℕ => ∑ r ∈ range l, t (y/10^r%10)
    let S := ∑ r ∈ range m, w (2*x/10^(r+1)%10)
    25 * (U (2*x) (m+1))^2 ≤ 100 + 8*S^2 + 4*(U x m)^2 := by
  intro w t U S
  have hs : 5 * U (2*x) (m+1) = 5*t (2*x%10) + 2*S + U x m := by
    unfold U S
    rw [sum_range_succ', pow_zero, Nat.div_one, add_comm _ (t (2*x%10)), mul_add, add_assoc, mul_sum, mul_sum,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => carry_at x i
  have ht : (t (2*x%10))^2 = 1 := by unfold t; split <;> norm_num
  rw [show 25 * (U (2*x) (m+1))^2 = (5*U (2*x) (m+1))^2 by ring, hs]
  nlinarith only [ht, sq_nonneg (5*t (2*x%10)-U x m),
    sq_nonneg (5*t (2*x%10)+U x m-2*S)]

/-- Unconditional mean-square estimate for the original upper-half signs.
In the last m+1 places the count of digits ≥5 has mean square deviation
from (m+1)/2 at most m+1 over any such progression of exponents. -/
lemma carry_variance (m e : ℕ) (he : m+1 ≤ e) :
    let t := fun d : ℕ => if 5 ≤ d then (1:ℝ) else -1
    let U := fun k => ∑ r ∈ range (m+1), t ((2:ℕ)^(e+4*k)/10^r%10)
    (∑ k ∈ range (5^m), (U k)^2) ≤ 4*((m:ℝ)+1)*5^m := by
  induction m generalizing e with
  | zero =>
    simp only [Nat.zero_add, pow_zero, sum_range_one]
    split <;> norm_num
  | succ m ih =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    intro t U
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let X := fun k : ℕ => (2:ℕ)^(e+4*k)
    let S := fun k => ∑ r ∈ range (m+1), w (2*X k/10^(r+1)%10)
    let P := fun k => ∑ r ∈ range (m+1), t (X k/10^r%10)
    have step (k : ℕ) : 25*(U k)^2 ≤ 100 + 8*(S k)^2 + 4*(P k)^2 := by
      unfold U
      rw [show (2:ℕ)^(e+1+4*k) = 2*X k by unfold X; rw [show e+1+4*k=e+4*k+1 by omega,pow_succ']]
      exact transfer_sq (X k) (m+1)
    have score : (∑ k ∈ range (5^(m+1)), (S k)^2) = 6*5^(m+1)*((m:ℝ)+1) := by
      have h := (moments (m+1) (e+1) he (fun _ => 1)).2
      have eq (k : ℕ) : (2:ℕ)^(e+1+4*k) = 2*X k := by
        unfold X
        rw [show e+1+4*k=e+4*k+1 by omega,pow_succ']
      simpa [eq,S,w] using h
    have prev : (∑ k ∈ range (5^(m+1)), (P k)^2) ≤ 4*((m:ℝ)+1)*5^(m+1) := by
      rw [pow_succ, blocks, sum_comm]
      have h (j : ℕ) : (∑ i ∈ range (5^m), (P (i+5^m*j))^2) ≤ 4*((m:ℝ)+1)*5^m := by
        dsimp only [P,X]
        simp only [show ∀ i, e+4*(i+5^m*j) = e+4*(5^m*j)+4*i by intro; ring]
        exact ih (e+4*(5^m*j)) (by omega)
      refine (sum_le_sum fun j (_ : j ∈ range 5) => h j).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, pow_succ]
      push_cast
      exact le_of_eq (by ring)
    have bound := sum_le_sum fun k (_ : k ∈ range (5^(m+1))) => step k
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      score, sum_const, nsmul_eq_mul, card_range] at bound
    push_cast at bound ⊢
    rw [pow_succ (5:ℝ)] at prev bound ⊢
    linarith only [prev,bound, show 0 < (5:ℝ)^m by positivity,
      show 0 ≤ (m:ℝ)*5^m by positivity]

/-- Reading the low digit of 2x+c transfers the parity term to the carry from below. -/
lemma word (x c : ℕ) (hc : c ≤ 1) :
    let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
    let D := Nat.digits 10 (2*x+c)
    (D.map w).sum + 2*(D.length:ℝ) +
      ((Nat.digits 10 x).filter (fun d => decide (5 ≤ d))).length + c =
      5*((D.filter (fun d => decide (5 ≤ d))).length:ℝ) := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      interval_cases c <;> norm_num [Nat.digits_def']
    let b : ℕ := if 5 ≤ x%10 then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> omega
    have hd : (2*x+c)/10 = 2*(x/10)+b := by unfold b; split <;> omega
    have he : (2*x+c)%10%2 = c := by omega
    have step := ih (x/10) (by omega) b hb
    dsimp only at step ⊢
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 2*x+c),
        Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x)]
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
      decide_eq_true_eq, hd, he, Nat.cast_add, Nat.cast_one]
    unfold b at *
    split_ifs at step ⊢ <;> simp only [List.length_cons, Nat.cast_add, Nat.cast_zero,
      Nat.cast_one] at * <;> linarith

/-- Decimal word lengths, with an error of at most one. -/
lemma dlen (x : ℕ) (hx : 0 < x) :
    Real.logb 10 x ≤ (Nat.digits 10 x).length ∧
    ((Nat.digits 10 x).length:ℝ) ≤ Real.logb 10 x + 1 := by
  let d := (Nat.digits 10 x).length
  have hd : 0 < d := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (by simpa)
  have hi : (x:ℝ) ≤ 10^d := by
    exact_mod_cast ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mp (le_refl d)).le
  have lo : (10:ℝ)^(d-1) ≤ x := by
    exact_mod_cast (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mp (show d-1 < d by omega)
  have u := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 10) (by positivity) hi
  have v := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 10) (by positivity) lo
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at u v
  rw [Nat.cast_sub hd, Nat.cast_one] at v
  exact ⟨u, by change (d:ℝ) ≤ _; linarith⟩

lemma length_limit (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((Nat.digits 10 (a*4^n)).length:ℝ) / n) atTop
      (𝓝 (2 * Real.logb 10 2)) := by
  have lim (c : ℝ) : Tendsto (fun n : ℕ => c / n + 2*Real.logb 10 2) atTop
      (𝓝 (2*Real.logb 10 2)) := by
    simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds (x := 2*Real.logb 10 2))
  have bounds (n : ℕ) (hn : 0 < n) := dlen (a*4^n) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (Real.logb 10 a))
    (lim (Real.logb 10 a + 1)) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  all_goals
    have h := bounds n hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_mul, Nat.cast_pow, show ((4:ℕ):ℝ) = 2^2 by norm_num,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at h
    norm_num at h
    field_simp
    linarith

/-- The error in the carry count contracts by 1/25 at each full step. -/
lemma stable (u : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => (25*u (n+1)-u n)/(n+1:ℕ)) atTop (𝓝 (24*c))) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 c) := by
  let e := fun n : ℕ => u n - c*n
  have shift : Tendsto (fun n : ℕ => c / (n+1:ℕ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun n : ℕ => (25*e (n+1)-e n)/(n+1:ℕ)) atTop (𝓝 0) := by
    have t := (h.sub (tendsto_const_nhds (x := 24*c))).sub shift
    rw [sub_self, sub_zero] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    dsimp [e]
    push_cast
    field_simp
    ring
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h' ε hε
  have bound (n : ℕ) (hn : N ≤ n) : |e n| ≤ |e N| + ε/2*n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have hs := hN n hn
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ)),
        div_lt_iff₀ (by positivity)] at hs
      have tri := abs_add_le (25*e (n+1)-e n) (e n)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 25)] at tri
      push_cast at hs ⊢
      linarith [abs_nonneg (e N), mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨M,hM⟩ := exists_nat_gt (2*|e N|/ε)
  refine ⟨M+N+1, fun n hn => ?_⟩
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have small := (div_lt_iff₀ hε).mp (hM.trans_le
    (show (M:ℝ) ≤ n by exact_mod_cast (show M ≤ n by omega)))
  rw [Real.dist_eq, div_sub' pos.ne', mul_comm (n:ℝ) c, abs_div, abs_of_pos pos, div_lt_iff₀ pos]
  have hb := bound n (by omega)
  unfold e at *
  linarith

lemma partition_word (L : List ℝ) (m k : ℕ) :
    (∑ i ∈ range k, ((L.drop (i*m)).take m).sum) + (L.drop (k*m)).sum = L.sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_assoc, Nat.succ_mul, ← List.drop_drop,
      ← List.sum_append, List.take_append_drop, ih]

/-- It is enough to bound the sum of squared block scores on arbitrarily
large *fixed* scales. No rate of convergence in the exponent is needed. -/
lemma from_blocks (L : ℕ → List ℝ) (len : ∀ n, (L n).length ≤ n+1)
    (h : ∀ M : ℕ, ∃ m : ℕ, M < m ∧ ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ range (n/m+1), (((L n).drop (i*m)).take m).sum ^ 2 ≤ 6*n) :
    Tendsto (fun n : ℕ => (L n).sum / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (12/ε^2)
  obtain ⟨m,hm,t⟩ := h M
  have mp : 0 < m := by omega
  have pm : (0:ℝ) < m := by exact_mod_cast mp
  have small : 12 < m*ε^2 :=
    (div_lt_iff₀ (by positivity)).mp (hM.trans (by exact_mod_cast hm))
  obtain ⟨N,hN⟩ := eventually_atTop.mp t
  refine ⟨N+m,fun n hn => ?_⟩
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let k := n/m+1
  have cover : (L n).length ≤ k*m := by
    have a := Nat.mod_add_div n m
    have b := Nat.mod_lt n mp
    unfold k
    rw [Nat.succ_mul, mul_comm (n/m)]
    have := len n
    omega
  have cap : (k:ℝ)*m ≤ 2*n := by
    have a : k*m ≤ 2*n := by
      unfold k
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self n m
      omega
    exact_mod_cast a
  have part := partition_word (L n) m k
  rw [List.drop_eq_nil_of_le cover, List.sum_nil, add_zero] at part
  have sqb := sq_sum_le_card_mul_sum_sq (s := range k)
    (f := fun i => (((L n).drop (i*m)).take m).sum)
  rw [part, card_range] at sqb
  have first : (L n).sum^2 ≤ k*(6*(n:ℝ)) :=
    sqb.trans (mul_le_mul_of_nonneg_left (hN n (by omega)) (by positivity))
  have upper : (L n).sum^2 < (ε*n)^2 := by
    apply lt_of_mul_lt_mul_left _ pm.le
    nlinarith only [mul_le_mul_of_nonneg_left first pm.le,
      mul_le_mul_of_nonneg_right cap (show 0 ≤ 6*(n:ℝ) by positivity),
      mul_lt_mul_of_pos_right small (show 0 < (n:ℝ)^2 by positivity)]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos pn, div_lt_iff₀ pn]
  nlinarith only [upper, sq_abs (L n).sum, show 0 < ε*n by positivity]

lemma width (a : ℕ) (ha : a < 10) (n : ℕ) :
    (Nat.digits 10 (a*4^n)).length ≤ n+1 := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
  rw [pow_succ', mul_comm a, mul_comm 10]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide : 4 ≤ 10) n) ha
    (by positivity)

/-- Block score estimate for even exponents. -/
def H1 : Prop :=
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  let L := fun n : ℕ => (Nat.digits 10 (4^n)).map w
  ∀ M : ℕ, ∃ m : ℕ, M < m ∧ ∀ᶠ n : ℕ in atTop,
    ∑ i ∈ range (n/m+1), (((L n).drop (i*m)).take m).sum ^ 2 ≤ 6*n

/-- Block score estimate for odd exponents. -/
def H2 : Prop :=
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  let L := fun n : ℕ => (Nat.digits 10 (2*4^n)).map w
  ∀ M : ℕ, ∃ m : ℕ, M < m ∧ ∀ᶠ n : ℕ in atTop,
    ∑ i ∈ range (n/m+1), (((L n).drop (i*m)).take m).sum ^ 2 ≤ 6*n

/-- The same pair of estimates gives both carry limits of the parent. -/
lemma both (h₁ : H1) (h₂ : H2) :
    OMA.R_oeis_a065713_c2_R1.H1 ∧ OMA.R_oeis_a065713_c2_R1.H2 := by
  let c := Real.logb 10 2
  let C := fun x : ℕ => (((Nat.digits 10 x).filter (fun d => decide (5 ≤ d))).length : ℝ)
  let O := fun n : ℕ => C (2*4^n)
  let w := fun d : ℕ => (if 5 ≤ d then (3:ℝ) else -2) - ↑(d%2)
  have h := from_blocks (fun n => (Nat.digits 10 (4^n)).map w)
    (fun n => by simpa using width 1 (by decide) n) h₁
  have k := from_blocks (fun n => (Nat.digits 10 (2*4^n)).map w)
    (fun n => by simpa using width 2 (by decide) n) h₂
  have le := length_limit 1 (by decide)
  simp only [one_mul] at le
  have lo := length_limit 2 (by decide)
  have odd : Tendsto (fun n : ℕ => O n / n) atTop (𝓝 c) := by
    apply stable
    have t := (((k.const_mul 5).add h).add (lo.const_mul 10)).add (le.const_mul 2)
    rw [show 5*(0:ℝ)+0+10*(2*Real.logb 10 2)+2*(2*Real.logb 10 2) = 24*c by unfold c; ring] at t
    refine ((tendsto_add_atTop_iff_nat 1).mpr t).congr' (Eventually.of_forall fun n => ?_)
    have a := word (2*4^n) 0 (by decide)
    have b := word (4^(n+1)) 0 (by decide)
    simp only [Nat.cast_zero, add_zero,
      show 2*(2*4^n) = 4^(n+1) by ring] at a b
    dsimp only [O,C,w]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      ← add_div, ← add_div]
    congr 1
    linarith
  refine ⟨?_,odd⟩
  have t := ((odd.const_mul 5).sub (lo.const_mul 2)).sub k
  rw [show 5*c-2*(2*Real.logb 10 2)-0 = c by unfold c; ring] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  have a := word (4^n) 0 (by decide)
  simp only [Nat.cast_zero, add_zero] at a
  dsimp only [O,C,w]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← sub_div]
  congr 1
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a065713_c2_R1.H2 :=
  fun h k => (both h k).2
end OMA.R_oeis_a065713_c2_R1_H2_R1

