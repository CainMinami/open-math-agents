import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1
import Mathlib

/-!
# Necessary tests on intervals preceding a Skewes crossover

A first crossing among primes above 10^19 forces unusually high counts
on every window starting at an earlier prime above that cutoff. The
tests use local counts only. The first two use integer arithmetic.
-/

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/168751
-- Extends the midpoint method in the note by @MonMothma1ABY on
-- SkewesNumber.skewes_number using both integrated log moments.
namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H2_R1
open Real MeasureTheory
open scoped Interval

/-- Lower bounds using the integrated logarithm B and its second moment C. -/
def H1 : Prop := ∀ a b : ℝ, 2 ≤ a → a < b →
    let d := b-a
    let B := b*log b - a*log a - d
    let C := b*(log b)^2 - a*(log a)^2 - 2*B
    let I := logIntegral b - logIntegral a
    0 < B ∧ d^2 ≤ B*I ∧ d^2*C - d*B^2 ≤ log b * (B^2*I - d^2*B)

/-- It suffices to check primes that pass all three tests at every
preceding prime m in the upper range. K counts primes in (m,p].
The one index k here gives the strongest dyadic test by oneScale. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10^19 < p → (p:ℝ) < exp (72795132/100000) →
    (∀ m : ℕ, m.Prime → 10^19 < m → m < p →
        let d := p - m
        let K := ((Finset.Ioc m p).filter Nat.Prime).card
        let k := 10^9*(d+K) / (693147181*K) - 1
        let B := p * log p - m * log m - (d : ℝ)
        let C := p * (log p)^2 - m * (log m)^2 - 2*B
        200000*p*d + 100000*d*K < 145590264*p*K ∧
        2*10^9*2^k*(d+K) < (2*2^k*693147181*k + 10^9*(m+p))*K ∧
        (d:ℝ)^2*C - d*B^2 < log p * (B^2*K - (d:ℝ)^2*B)) →
    (Nat.primeCounting p : ℝ) ≤ logIntegral p

open Set

lemma logCont {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn log (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact continuousOn_log.mono fun t ht => (show t ≠ 0 by linarith [ht.1])

lemma invInt {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div (logCont ha hab)
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (log_pos (show 1 < x by linarith [hx.1])).ne'

/-- Tangent at the mean logarithm and chord through both log endpoints. -/
theorem enclose {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    let B := b * log b - a * log a - (b - a)
    0 < B ∧ (b - a)^2 ≤ B * (logIntegral b - logIntegral a) ∧
      log a * log b * (logIntegral b - logIntegral a) ≤
        (b - a) * (log a + log b) - B := by
  intro B
  have c := logCont ha hab.le
  have l : IntervalIntegrable log volume a b := c.intervalIntegrable
  have i := invInt ha hab.le
  have e : (∫ t in a..b, log t) = B := by rw [integral_log]; unfold B; ring
  have p : 0 < B := by
    rw [← e]
    rw [uIcc_of_le hab.le] at c
    exact intervalIntegral.integral_pos hab c
      (fun x hx => (log_pos (by linarith [hx.1])).le)
      ⟨a, left_mem_Icc.mpr hab.le, log_pos (by linarith)⟩
  have j : (∫ t in a..b, 1 / log t) = logIntegral b - logIntegral a := by
    have h := intervalIntegral.integral_add_adjacent_intervals (invInt le_rfl ha) i
    unfold logIntegral
    linarith
  refine ⟨p, ?_, ?_⟩
  · have k : IntervalIntegrable (fun _ => 2 * B * (b-a)) volume a b :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hab.le
      (k.sub (l.const_mul ((b-a)^2))) (i.const_mul (B^2)) (by
        intro x hx
        have hx' : 0 < log x := log_pos (by linarith [hx.1])
        field_simp
        nlinarith only [sq_nonneg (B - (b-a)*log x)])
    rw [intervalIntegral.integral_sub k (l.const_mul _), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      e, j] at h
    apply le_of_mul_le_mul_left _ p
    linarith only [h]
  · have k : IntervalIntegrable (fun _ => log a + log b) volume a b :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hab.le
      (i.const_mul (log a * log b)) (k.sub l) (by
        intro x hx
        have hx' : 0 < log x := log_pos (by linarith [hx.1])
        have m := log_le_log (show 0 < a by linarith) hx.1
        have n := log_le_log (show 0 < x by linarith [hx.1]) hx.2
        field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n)])
    rw [intervalIntegral.integral_sub k l, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, e, j] at h
    exact h

/-- The second log moment on a window away from the singularity. -/
lemma logSq {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    (∫ x in a..b, (log x)^2) =
      b * (log b)^2 - a * (log a)^2 - 2 * (b * log b - a * log a - (b-a)) := by
  let F := fun t : ℝ => t * (log t)^2 - 2*(t*log t-t)
  have int : IntervalIntegrable (fun x => (log x)^2) volume a b :=
    ((logCont ha hab.le).pow 2).intervalIntegrable
  have h (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt F ((log x)^2) x := by
    rw [uIcc_of_le hab.le] at hx
    have pos : 0 < x := by linarith [hx.1]
    have l := hasDerivAt_log pos.ne'
    have d := hasDerivAt_id' x
    convert (d.mul (l.pow 2)).sub (((d.mul l).sub d).const_mul 2) using 1
    all_goals try rfl
    norm_num [Pi.pow_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h int]
  unfold F
  ring

/-- Exact quadratic residual. Both endpoints of the enclosure use just
arithmetic and logs of a and b. -/
theorem secondMoment {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    let d := b - a
    let B := b * log b - a * log a - d
    let C := b * (log b)^2 - a * (log a)^2 - 2 * B
    let R := B^2 * (logIntegral b - logIntegral a) - d^2 * B
    let V := d^2 * C - d * B^2
    log a * R ≤ V ∧ V ≤ log b * R := by
  intro d B C R V
  let r := fun x => B^2 * (1/log x) - (2*B*d - d^2 * log x)
  let v := fun x => d^2 * (log x)^2 - (2*B*d * log x - B^2)
  have l : IntervalIntegrable log volume a b := (logCont ha hab.le).intervalIntegrable
  have l2 : IntervalIntegrable (fun x => (log x)^2) volume a b :=
    ((logCont ha hab.le).pow 2).intervalIntegrable
  have i := invInt ha hab.le
  have k : IntervalIntegrable (fun _ => 2*B*d) volume a b := intervalIntegrable_const
  have k' : IntervalIntegrable (fun _ => B^2) volume a b := intervalIntegrable_const
  have ir : IntervalIntegrable r volume a b :=
    (i.const_mul _).sub (k.sub (l.const_mul _))
  have iv : IntervalIntegrable v volume a b :=
    (l2.const_mul _).sub ((l.const_mul _).sub k')
  have e : (∫ x in a..b, log x) = B := by rw [integral_log]; unfold B d; ring
  have j : (∫ x in a..b, 1/log x) = logIntegral b - logIntegral a := by
    have h := intervalIntegral.integral_add_adjacent_intervals (invInt le_rfl ha) i
    unfold logIntegral
    linarith
  have ri : (∫ x in a..b, r x) = R := by
    unfold r
    rw [intervalIntegral.integral_sub (i.const_mul _) (k.sub (l.const_mul _)),
      intervalIntegral.integral_sub k (l.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul (d^2) log, intervalIntegral.integral_const, smul_eq_mul, e, j]
    unfold R d
    ring
  have vi : (∫ x in a..b, v x) = V := by
    have c : (∫ x in a..b, (log x)^2) = C := logSq ha hab
    unfold v
    rw [intervalIntegral.integral_sub (l2.const_mul _) ((l.const_mul _).sub k'),
      intervalIntegral.integral_sub (l.const_mul _) k', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, e, c]
    unfold V d
    ring
  have point (x : ℝ) (hx : x ∈ Icc a b) : log a * r x ≤ v x ∧ v x ≤ log b * r x := by
    have p : 0 < log x := log_pos (by linarith [hx.1])
    have eq : v x = log x * r x := by unfold v r; field_simp; ring
    have nn : 0 ≤ r x := by
      apply nonneg_of_mul_nonneg_right _ p
      rw [← eq]
      unfold v
      nlinarith only [sq_nonneg (d * log x - B)]
    rw [eq]
    exact ⟨mul_le_mul_of_nonneg_right (log_le_log (by linarith) hx.1) nn,
      mul_le_mul_of_nonneg_right (log_le_log (by linarith [hx.1]) hx.2) nn⟩
  rw [← ri, ← vi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hab.le (ir.const_mul _) iv (fun x hx => (point x hx).1),
    intervalIntegral.integral_mono_on hab.le iv (ir.const_mul _) (fun x hx => (point x hx).2)⟩

theorem moments : H1 := by
  intro a b ha hab
  exact ⟨(enclose ha hab).1, (enclose ha hab).2.1, (secondMoment ha hab).2⟩

/-- Integrate the tangent to log at any positive q. In the application
q is either the right endpoint or any power of two. -/
theorem tangent {a b q : ℝ} (ha : 2 ≤ a) (hab : a < b) (hq : 0 < q) :
    2*q*(b*log b - a*log a - (b-a)) ≤
      (b-a)*(2*q*log q + a + b - 2*q) := by
  have l : IntervalIntegrable log volume a b := (logCont ha hab.le).intervalIntegrable
  have k : IntervalIntegrable (fun _ => q * log q - q) volume a b :=
    intervalIntegrable_const
  have i : IntervalIntegrable (fun x => x) volume a b := continuous_id.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab.le (l.const_mul q) (i.add k) (by
    intro x hx
    have hx' : 0 < x := by linarith [hx.1]
    have s := log_le_sub_one_of_pos (div_pos hx' hq)
    rw [log_div hx'.ne' hq.ne'] at s
    field_simp at s
    linarith)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i k,
    intervalIntegral.integral_const, smul_eq_mul, integral_log, integral_id] at h
  linarith only [h]

/-- An interval count needs no prime count at the origin. -/
theorem windowCount {m p : ℕ} (h : m < p) :
    Nat.primeCounting p = Nat.primeCounting m + ((Finset.Ioc m p).filter Nat.Prime).card := by
  have part : Finset.range (p + 1) = Finset.range (m + 1) ∪ Finset.Ioc m p := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, part,
    Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i hi ht
  have lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).1
  have up := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega

/-- A lower bound on the increment forces a density test using
any rational upper bound L on the log at a positive tangent point. -/
lemma score {a b q L K : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (hq : 0 < q) (hL : log q ≤ L) (hk : 0 ≤ K)
    (win : (b-a)^2 < (b*log b - a*log a - (b-a))*K) :
    2*q*(b-a) < (2*q*L + a + b - 2*q)*K := by
  have gap := sub_pos.mpr hab
  have u := mul_lt_mul_of_pos_left win (show 0 < 2*q by positivity)
  have v := mul_le_mul_of_nonneg_right (tangent ha hab hq) hk
  have w := mul_le_mul_of_nonneg_right hL (show 0 ≤ 2*q*(b-a)*K by positivity)
  apply lt_of_mul_lt_mul_left _ gap.le
  linarith only [u, v, w]

/-- Both screens use only integer arithmetic and the prime count
on (m,p]. The second permits a choice of scale for each window. -/
lemma screens {m p K : ℕ} (hm : 2 ≤ m) (hmp : m < p)
    (cap : (p:ℝ) < exp (72795132/100000))
    (win : ((p:ℝ)-m)^2 < (p*log p - m*log m - ((p:ℝ)-m))*(K:ℝ)) :
    200000*p*(p-m) + 100000*(p-m)*K < 145590264*p*K ∧
    ∀ k : ℕ, 2*10^9*2^k*((p-m)+K) < (2*2^k*693147181*k + 10^9*(m+p))*K := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : (m:ℝ) < p := by exact_mod_cast hmp
  have pos : (0:ℝ) < p := by linarith
  constructor
  · have r := score a b pos ((log_lt_iff_lt_exp pos).mpr cap).le (Nat.cast_nonneg K) win
    have s : 200000*(p:ℝ)*((p-m:ℕ):ℝ) + 100000*((p-m:ℕ):ℝ)*K < 145590264*(p:ℝ)*K := by
      rw [Nat.cast_sub hmp.le]
      linarith only [r]
    exact_mod_cast s
  intro k
  have l : log ((2:ℝ)^k) ≤ k * (693147181/10^9 : ℝ) := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg k)
  have r := score a b (by positivity) l (Nat.cast_nonneg K) win
  have s : 2*10^9*(2:ℝ)^k*(((p-m:ℕ):ℝ)+K) <
      (2*(2:ℝ)^k*693147181*k + 10^9*((m:ℝ)+p))*K := by
    rw [Nat.cast_sub hmp.le]
    linarith only [r]
  exact_mod_cast s

/-- If the sign changes between m and p in the indicated direction,
the local count must pass every test. -/
theorem necessary (bounds : H1) {m p : ℕ} (hm : 2 ≤ m) (hmp : m < p)
    (cap : (p:ℝ) < exp (72795132/100000))
    (left : (Nat.primeCounting m : ℝ) ≤ logIntegral m)
    (right : logIntegral p < (Nat.primeCounting p : ℝ)) :
    let d := p - m
    let K := ((Finset.Ioc m p).filter Nat.Prime).card
    let B := p * log p - m * log m - (d : ℝ)
    let C := p * (log p)^2 - m * (log m)^2 - 2*B
    200000*p*d + 100000*d*K < 145590264*p*K ∧
    (∀ k : ℕ, 2*10^9*2^k*(d+K) < (2*2^k*693147181*k + 10^9*(m+p))*K) ∧
    (d:ℝ)^2*C - d*B^2 < log p * (B^2*K - (d:ℝ)^2*B) := by
  intro d K B C
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : (m:ℝ) < p := by exact_mod_cast hmp
  have count : (Nat.primeCounting p : ℝ) = Nat.primeCounting m + (K:ℝ) := by
    rw [windowCount hmp, Nat.cast_add]
  have diff : logIntegral p - logIntegral m < (K:ℝ) := by linarith only [left, right, count]
  obtain ⟨pos, low, var⟩ := bounds _ _ a b
  have s := screens hm hmp cap (low.trans_lt (mul_lt_mul_of_pos_left diff pos))
  refine ⟨s.1, s.2, ?_⟩
  unfold C B d
  rw [Nat.cast_sub hmp.le]
  apply lt_of_le_of_lt var
  apply mul_lt_mul_of_pos_left _ (log_pos (show (1:ℝ) < p by linarith))
  linarith only [mul_lt_mul_of_pos_left diff (pow_pos pos 2)]

/-- Locate the minimum of a dyadic expression by comparing consecutive
terms. The index is computed with a single natural number division. -/
lemma optimal (L R M : ℕ) (pos : 0 < R) (lo : R ≤ L) :
    let n := L / R - 1
    (∀ k : ℕ, 2 * 2^k * L < 2 * 2^k * (R*k) + M) ↔
      2 * 2^n * L < 2 * 2^n * (R*n) + M := by
  intro n
  let P (k : ℕ) := 2 * 2^k * L < 2 * 2^k * (R*k) + M
  have one : 1 ≤ L / R := (Nat.le_div_iff_mul_le pos).mpr (by simpa using lo)
  have eq : n + 1 = L / R := by unfold n; omega
  have left (k : ℕ) (hk : k < n) : P (k+1) → P k := by
    have h : (k+2)*R ≤ L := (Nat.le_div_iff_mul_le pos).mp (by omega)
    have z := Nat.mul_le_mul_left (2*2^k) h
    unfold P
    rw [pow_succ]
    intro w
    linarith only [w, z]
  have right (k : ℕ) (hk : n ≤ k) : P k → P (k+1) := by
    have h : L < (k+2)*R := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    have z := Nat.mul_le_mul_left (2*2^k) h.le
    unfold P
    rw [pow_succ]
    intro w
    linarith only [w, z]
  refine ⟨fun h => h n, ?_⟩
  intro best k
  change P k
  rcases le_total n k with hk | hk
  · induction k, hk using Nat.le_induction with
    | base => exact best
    | succ k hk ih => exact right k hk ih
  suffices ∀ j, k ≤ j → j ≤ n → P j → P k from this n hk le_rfl best
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ a => a
  | succ j _ ih => exact fun h w => ih (by omega) (left j (by omega) w)

/-- Thus the universal test from screens is a single computable
comparison for each interval. The right endpoint contributes to K. -/
theorem oneScale (m p d K : ℕ) (hk : 0 < K) :
    let n := 10^9*(d+K) / (693147181*K) - 1
    (∀ k : ℕ, 2*10^9*2^k*(d+K) < (2*2^k*693147181*k + 10^9*(m+p))*K) ↔
      2*10^9*2^n*(d+K) < (2*2^n*693147181*n + 10^9*(m+p))*K := by
  have h := optimal (10^9*(d+K)) (693147181*K) (10^9*(m+p)*K)
    (by positivity) (by omega)
  have a (k : ℕ) : 2*10^9*2^k*(d+K) = 2*2^k*(10^9*(d+K)) := by ring
  have b (k : ℕ) : (2*2^k*693147181*k + 10^9*(m+p))*K =
      2*2^k*(693147181*K*k) + 10^9*(m+p)*K := by ring
  intro n
  simp only [a, b]
  exact h

/-- A quick cutoff bound independent of both endpoint logs. -/
lemma coarse {p d K : ℕ} (hp : 0 < p)
    (test : 200000*p*d + 100000*d*K < 145590264*p*K) :
    100000*d < 72795132*K := by
  apply (Nat.mul_lt_mul_left (show 0 < 2*p by omega)).mp
  have weak : 200000*p*d < 145590264*p*K := by omega
  linarith only [weak]

/-- For candidates passing the first integer test, the exponent
in the second is bounded independently of the size of the window. -/
theorem scaleBound {p d K : ℕ} (hp : 0 < p)
    (test : 200000*p*d + 100000*d*K < 145590264*p*K) :
    10^9*(d+K) / (693147181*K) - 1 ≤ 1050 := by
  have h := coarse hp test
  have pos : 0 < 693147181*K := by omega
  have hq : 10^9*(d+K) / (693147181*K) < 1052 :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by norm_num; omega)
  omega

/-- Consecutive primes above the cutoff cannot straddle a crossing
from below if their gap exceeds 726. -/
theorem gap {m p : ℕ} (pm : m.Prime) (pp : p.Prime) (hm : 2 < m) (mp : m < p)
    (next : ((Finset.Ioc m p).filter Nat.Prime).card = 1)
    (cap : (p:ℝ) < exp (72795132/100000))
    (left : (Nat.primeCounting m : ℝ) ≤ logIntegral m)
    (right : logIntegral p < (Nat.primeCounting p : ℝ)) : p - m ≤ 726 := by
  have h := coarse pp.pos (necessary moments hm.le mp cap left right).1
  rw [next] at h
  have h₁ := pm.eq_two_or_odd
  have h₂ := pp.eq_two_or_odd
  omega

/-- Strong induction is only over the upper range. This argument needs
no verified initial segment and assumes nothing about the sign at 10^19. -/
theorem recover (bounds : H1) (candidates : H2) :
    ∀ p : ℕ, p.Prime → 10^19 < p → (p:ℝ) < exp (72795132/100000) →
      (Nat.primeCounting p : ℝ) ≤ logIntegral p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro prime big cap
    by_contra! cross
    apply cross.not_ge
    apply candidates p prime big cap
    intro m pm bm mp
    have lt : (m:ℝ) < p := by exact_mod_cast mp
    obtain ⟨s, t, u⟩ := necessary bounds pm.two_le mp cap (ih m mp pm bm (lt.trans cap)) cross
    have pos : 0 < ((Finset.Ioc m p).filter Nat.Prime).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨mp, le_rfl⟩, prime⟩⟩
    exact ⟨s, (oneScale m p (p-m) _ pos).mp t, u⟩

-- Credit: @UCHAkerman
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/168751
-- Abel summation identity from the parent, with the prime weight inlined.
private lemma log_pos_of_mem {a b t : ℝ} (ha : 1 < a) (ht : t ∈ Set.Icc a b) :
    0 < log t :=
  Real.log_pos (ha.trans_le ht.1)

private lemma inv_log_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
    (log_pos_of_mem ha ht).ne').continuousWithinAt

private lemma li_diff {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logIntegral b - logIntegral a = ∫ t in a..b, 1 / log t := by
  unfold logIntegral
  rw [add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (inv_log_integrable (by norm_num) (ha.trans hab)) (inv_log_integrable (by norm_num) ha)

private lemma theta_sum (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then log k else (0:ℝ))) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

private lemma prime_count_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, (1 / log k) * (if k.Prime then log k else (0:ℝ))) = (Nat.primeCounting n : ℝ) := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  rw [Finset.sum_congr rfl (g := fun k : ℕ => if k.Prime then (1 : ℝ) else 0)]
  · rw [← Finset.sum_filter]
    simp
  · intro k _
    by_cases hk : k.Prime
    · have hlog : log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp [hk, hlog]
    · simp [hk]

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 1 / log x) (-(1 / (t * log t ^ 2))) t := by
  have ht₀ : t ≠ 0 := by linarith
  have hlog := (Real.log_pos ht).ne'
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) / log) (-(1 / (t * log t ^ 2))) t
  convert (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht₀) hlog using 1 <;>
    first | rfl | simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

private lemma chebyshev_discrepancy {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (Nat.primeCounting b : ℝ) - (Nat.primeCounting a : ℝ) -
        (logIntegral b - logIntegral a) =
      (Chebyshev.theta b - b) / log b - (Chebyshev.theta a - a) / log a +
        ∫ t in (a : ℝ)..b, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ht₁ {t : ℝ} (ht : t ∈ Set.Icc (a : ℝ) b) : 1 < t := by linarith [ht.1]
  let kernel : ℝ → ℝ := fun t => 1 / (t * log t ^ 2)
  have hk : ContinuousOn kernel (Set.Icc (a : ℝ) b) := by
    intro t ht
    have ht₀ : t ≠ 0 := by linarith [ht₁ ht]
    have hlog := (Real.log_pos (ht₁ ht)).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht₀).pow 2))
      (mul_ne_zero ht₀ (pow_ne_zero _ hlog))).continuousWithinAt
  have hderiv : Set.EqOn (deriv (fun t : ℝ => 1 / log t)) (fun t => -kernel t)
      (Set.Icc (a : ℝ) b) := fun _ ht => (hasDerivAt_inv_log (ht₁ ht)).deriv
  have hkOn : IntegrableOn kernel (Set.Icc (a : ℝ) b) :=
    hk.integrableOn_compact isCompact_Icc
  have hθOn : IntegrableOn (fun t => kernel t * Chebyshev.theta t) (Set.Icc (a : ℝ) b) := by
    simpa only [theta_sum] using
      (integrableOn_mul_sum_Icc (fun n : ℕ => if n.Prime then log n else (0:ℝ)) (m := 0) (Nat.cast_nonneg a) hkOn)
  have hθ := (intervalIntegrable_iff_integrableOn_Icc_of_le habR).2 hθOn
  have hlinear : IntervalIntegrable (fun t => kernel t * t) volume (a : ℝ) b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le habR]
    exact hk.mul continuousOn_id
  have hAbel := sum_mul_eq_sub_sub_integral_mul' (f := fun t : ℝ => 1 / log t)
    (fun n : ℕ => if n.Prime then log n else (0:ℝ)) hab (fun _ ht => (hasDerivAt_inv_log (ht₁ ht)).differentiableAt)
    (hkOn.neg.congr_fun hderiv.symm measurableSet_Icc)
  have hunion : Finset.Icc 0 b \ Finset.Icc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    omega
  have hcount := Finset.sum_sdiff (f := fun k : ℕ => (1 / log k) * (if k.Prime then log k else (0:ℝ)))
    (Finset.Icc_subset_Icc (le_rfl : (0 : ℕ) ≤ 0) hab)
  rw [hunion, prime_count_sum, prime_count_sum] at hcount
  have hθnat (n : ℕ) : (∑ k ∈ Finset.Icc 0 n, (if k.Prime then log k else (0:ℝ))) = Chebyshev.theta n := by
    simpa only [Nat.floor_natCast] using theta_sum (n : ℝ)
  simp only [hθnat, ← Chebyshev.theta_eq_theta_coe_floor] at hAbel
  have hAbelIntegral :
      (∫ t in Set.Ioc (a : ℝ) b, deriv (fun x : ℝ => 1 / log x) t * Chebyshev.theta t) =
        -(∫ t in (a : ℝ)..b, kernel t * Chebyshev.theta t) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le habR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hderiv (Set.Ioc_subset_Icc_self ht), neg_mul]
  rw [hAbelIntegral] at hAbel
  have hFTC : (∫ t in (a : ℝ)..b, (1 / log t - kernel t * t)) =
      b * (1 / log b) - a * (1 / log a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t * (1 / log t))
    · intro t ht
      rw [Set.uIcc_of_le habR] at ht
      convert (hasDerivAt_id t).mul (hasDerivAt_inv_log (ht₁ ht)) using 1 <;>
        first | rfl | (simp only [id_eq, kernel]; ring)
    · exact (inv_log_integrable (by linarith) habR).sub hlinear
  rw [intervalIntegral.integral_sub (inv_log_integrable (by linarith) habR) hlinear,
    ← li_diff ha₂ habR] at hFTC
  have hcombine : (∫ t in (a : ℝ)..b, (Chebyshev.theta t - t) / (t * log t ^ 2)) =
      (∫ t in (a : ℝ)..b, kernel t * Chebyshev.theta t) -
        ∫ t in (a : ℝ)..b, kernel t * t := by
    rw [← intervalIntegral.integral_sub hθ hlinear]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [kernel, div_eq_mul_inv, one_mul]
    ring
  rw [hcombine]
  linear_combination hAbel - hFTC - hcount

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1.H2 := by
  intro bounds h p hp big cap
  rw [← chebyshev_discrepancy (by norm_num) big.le]
  linarith only [recover bounds h p hp big cap]

/-- After cancellation the integral target is precisely the sign test
on primes in the upper range. -/
theorem equivalence : OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1.H2 ↔ H2 := by
  refine ⟨?_, main moments⟩
  intro h p hp big cap _
  have w := h p hp big cap
  rw [← chebyshev_discrepancy (by norm_num) big.le] at w
  linarith only [w]

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H2_R1
