import OMAStatements.S_oeis_a080192
import Mathlib

/-!
# A080192 from the positive odd frequencies after thinning

Credit: @kumagi

In each doubled gap independently retain every prime with probability one half.
Only the expected frequencies of positive odd counts are used. The probability
of an odd count is one half when there is at least one prime, and zero otherwise.
The finite truncation error is controlled by the telescoping sum of gap counts.

The geometric heuristic is Peter Munn's in OEIS A080192 and A102820.
The passage through the rank in the primes follows @Zihanbubu's approach in
https://github.com/lefttosolve2/open-math-agents/pull/344225 (R1).
Here density is a conclusion, and regular variation is used only at factor three.
-/

namespace OMA.R_oeis_a080192_R2

open OMA.S_oeis_a080192 Finset Filter Topology
open scoped Classical

/-- Regular variation of the ordinary primes at multiplier three. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 3) →
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (f n) : ℝ) / Nat.nth Nat.Prime n)
      atTop (𝓝 3)

/-- For each fixed j, the average probability of retaining exactly
2j+1 primes tends to 4^(-(j+1)). No test for an empty gap is required. -/
def H2 : Prop :=
  ∀ j : ℕ, Tendsto (fun n : ℕ =>
    (∑ i ∈ range n,
      let m := Nat.primeCounting' (2 * Nat.nth Nat.Prime (i+1)) -
        Nat.primeCounting' (2 * Nat.nth Nat.Prime i)
      (m.choose (2*j+1) : ℝ) / 2 ^ m) / n) atTop (𝓝 ((1/4 : ℝ) ^ (j+1)))

theorem pair_pascal (m k : ℕ) :
    (∑ j ∈ range k, (m+1).choose (2*j+1)) = ∑ i ∈ range (2*k), m.choose i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.mul_succ,
      sum_range_succ, sum_range_succ, add_assoc]

theorem partial_binomial (m r : ℕ) :
    (∑ j ∈ range r, m.choose j) ≤ 2 ^ m ∧
    (m < r → (∑ j ∈ range r, m.choose j) = 2 ^ m) := by
  by_cases h : m < r
  · have hz : ∑ j ∈ Ico (m+1) r, m.choose j = 0 :=
      sum_eq_zero fun _ hj => Nat.choose_eq_zero_of_lt (mem_Ico.mp hj).1
    rw [← sum_range_add_sum_Ico _ h, hz, add_zero, Nat.sum_range_choose]
    simp
  · refine ⟨?_, fun e => (h e).elim⟩
    rw [← Nat.sum_range_choose]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

/-- Pointwise bounds before averaging. They do not assume a law of prime gaps. -/
theorem thinning (m k : ℕ) (hk : 0 < k) :
    let z : ℝ := if m = 0 then 1 else 0
    let w := ∑ j ∈ range k, (m.choose (2*j+1) : ℝ) / 2 ^ m
    z + 2 * w ≤ 1 ∧ 1 ≤ z + 2 * w + m / (k : ℝ) := by
  dsimp only
  cases m with
  | zero =>
    have h (j : ℕ) : Nat.choose 0 (2*j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero _), zero_add, ← sum_div, ← Nat.cast_sum, pair_pascal,
      pow_succ, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ m),
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    obtain ⟨hle, heq⟩ := partial_binomial m (2*k)
    refine ⟨(div_le_one (by positivity)).mpr (by exact_mod_cast hle), ?_⟩
    by_cases e : m < 2*k
    · rw [heq e, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    · have h : (1 : ℝ) ≤ (↑(m+1) : ℝ) / k :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast (show k ≤ m+1 by omega))
      exact h.trans (le_add_of_nonneg_left (by positivity))

theorem mean_bounds (a : ℕ → ℕ) (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hm : ∑ i ∈ range n, a i ≤ 3 * n) :
    let z := (∑ i ∈ range n, if a i = 0 then (1 : ℝ) else 0) / n
    let u := 1 - 2 * ∑ j ∈ range k,
      (∑ i ∈ range n, ((a i).choose (2*j+1) : ℝ) / 2 ^ a i) / n
    u - 3 / k ≤ z ∧ z ≤ u := by
  let t (i : ℕ) := if a i = 0 then (1 : ℝ) else 0
  let b (i j : ℕ) := ((a i).choose (2*j+1) : ℝ) / 2 ^ a i
  let s (i : ℕ) := t i + 2 * ∑ j ∈ range k, b i j
  have lo : (∑ i ∈ range n, s i) ≤ (n : ℝ) := by
    simpa using (sum_le_sum (s := range n) (f := s) (g := fun _ => (1 : ℝ))
      fun i _ => (thinning (a i) k hk).1)
  have hi : (n : ℝ) ≤ (∑ i ∈ range n, s i) + (3 * n) / (k : ℝ) := by
    have h := sum_le_sum (s := range n) (f := fun _ => (1 : ℝ))
      (g := fun i => s i + (a i : ℝ) / k) fun i _ => (thinning (a i) k hk).2
    rw [sum_const, card_range, nsmul_eq_mul, mul_one, sum_add_distrib,
      ← sum_div, ← Nat.cast_sum] at h
    exact h.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)))
  have hs : (∑ i ∈ range n, s i) / n = (∑ i ∈ range n, t i) / (n : ℝ) +
      2 * ∑ j ∈ range k, (∑ i ∈ range n, b i j) / n := by
    unfold s
    rw [sum_add_distrib, ← mul_sum, sum_comm (s := range n) (t := range k),
      add_div, ← sum_div, mul_div_assoc]
  have h₁ := (div_le_one (by positivity : (0 : ℝ) < n)).mpr lo
  have h₂ := (one_le_div (by positivity : (0 : ℝ) < n)).mpr hi
  rw [hs] at h₁
  rw [add_div, hs, show (3 * n) / (k : ℝ) / n = 3 / k by field_simp] at h₂
  change 1 - 2 * (∑ j ∈ range k, (∑ i ∈ range n, b i j) / n) - 3 / k ≤
    (∑ i ∈ range n, t i) / n ∧ (∑ i ∈ range n, t i) / n ≤
    1 - 2 * (∑ j ∈ range k, (∑ i ∈ range n, b i j) / n)
  constructor <;> linarith

/-- The limiting mass at zero follows without exchanging an infinite
series with the empirical limit. -/
theorem zero_law (a : ℕ → ℕ)
    (bound : ∀ᶠ n in atTop, ∑ i ∈ range n, a i ≤ 3 * n)
    (odd : ∀ j : ℕ, Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, ((a i).choose (2*j+1) : ℝ) / 2 ^ a i) / n)
        atTop (𝓝 ((1/4 : ℝ) ^ (j+1)))) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, if a i = 0 then (1 : ℝ) else 0) / n) atTop (𝓝 (1/3)) := by
  let b (j n : ℕ) := (∑ i ∈ range n, ((a i).choose (2*j+1) : ℝ) / 2 ^ a i) / n
  let u (k n : ℕ) := 1 - 2 * ∑ j ∈ range k, b j n
  let v (k : ℕ) := 1 - 2 * ∑ j ∈ range k, (1/4 : ℝ) ^ (j+1)
  have approx (k : ℕ) : Tendsto (u k) atTop (𝓝 (v k)) :=
    ((tendsto_finsetSum (f := b) (range k) (fun j _ => odd j)).const_mul 2).const_sub 1
  have lim : Tendsto v atTop (𝓝 (1/3)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) < 1)
    have hl := (h.const_mul (2/3)).const_add (1/3)
    rw [mul_zero, add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun k => ?_)
    unfold v
    simp_rw [pow_succ]
    rw [← sum_mul, geom_sum_eq (by norm_num : (1/4 : ℝ) ≠ 1)]
    ring
  have tail : Tendsto (fun k : ℕ => (3 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro x hx
    have hl := lim.sub tail
    rw [sub_zero] at hl
    obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop 0).and (hl.eventually (lt_mem_nhds hx))).exists
    filter_upwards [eventually_gt_atTop 0, bound,
      ((approx k).sub_const (3 / k)).eventually (lt_mem_nhds h)] with n hn hm h'
    exact lt_of_lt_of_le h' (mean_bounds a n k hn hk hm).1
  · intro x hx
    obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds hx))).exists
    filter_upwards [eventually_gt_atTop 0, bound,
      (approx k).eventually (gt_mem_nhds h)] with n hn hm h'
    exact lt_of_le_of_lt (mean_bounds a n k hn hk hm).2 h'

theorem next_gap (i : ℕ) :
    ∀ p, Nat.nth Nat.Prime i < p → p < Nat.nth Nat.Prime (i+1) → ¬ Nat.Prime p := by
  intro p hp hq prime
  have h₁ := Nat.count_strict_mono (Nat.prime_nth_prime i) hp
  have h₂ := Nat.count_strict_mono prime hq
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h₁ h₂
  omega

theorem empty_iff (i : ℕ) :
    Nat.primeCounting' (2 * Nat.nth Nat.Prime (i+1)) -
      Nat.primeCounting' (2 * Nat.nth Nat.Prime i) = 0 ↔ P (Nat.nth Nat.Prime i) := by
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+1)
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  constructor
  · intro h
    refine ⟨Nat.prime_nth_prime i, ?_⟩
    intro t ht hpt nt r hr hr' pr
    have hqt : t ≤ q := le_of_not_gt fun e => nt q lt e (Nat.prime_nth_prime _)
    have hrq : r < 2*q := hr'.trans_le (Nat.mul_le_mul_left 2 hqt)
    have small : Nat.primeCounting' (2*p) ≤ Nat.primeCounting' r :=
      Nat.monotone_primeCounting' hr.le
    have large : Nat.primeCounting' r < Nat.primeCounting' (2*q) :=
      Nat.count_strict_mono pr hrq
    exact (not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp h)) (small.trans_lt large)
  · intro h
    apply Nat.sub_eq_zero_iff_le.mpr
    by_contra! hlt
    let r := Nat.nth Nat.Prime (Nat.primeCounting' (2*p))
    have prime : r.Prime := Nat.prime_nth_prime _
    have lo : 2*p ≤ r := Nat.le_nth_count Nat.infinite_setOfPred_prime _
    have neq : 2*p ≠ r := fun he =>
      Nat.not_prime_mul (by decide : 2 ≠ 1) (Nat.prime_nth_prime i).ne_one (he.symm ▸ prime)
    have hi : r < 2*q := Nat.nth_lt_of_lt_count (p := Nat.Prime) hlt
    exact h.2 q (Nat.prime_nth_prime _) lt (next_gap i) r (lt_of_le_of_ne lo neq) hi prime

theorem count_empty (n : ℕ) :
    (∑ i ∈ range n, if Nat.primeCounting' (2 * Nat.nth Nat.Prime (i+1)) -
        Nat.primeCounting' (2 * Nat.nth Nat.Prime i) = 0 then (1 : ℝ) else 0) =
      Nat.count P (Nat.nth Nat.Prime n) := by
  rw [sum_boole, Nat.count_eq_card_filter_range]
  apply congrArg (Nat.cast : ℕ → ℝ)
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine card_bij (fun i _ => Nat.nth Nat.Prime i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (inc (mem_range.mp hl)), (empty_iff i).mp he⟩
  · exact fun _ _ _ _ e => inc.injective e
  · intro p hp
    obtain ⟨hl, h⟩ := mem_filter.mp hp
    have eq := Nat.nth_count h.1
    refine ⟨Nat.count Nat.Prime p, mem_filter.mpr ⟨mem_range.mpr (inc.lt_iff_lt.mp ?_),
      (empty_iff _).mpr (eq.symm ▸ h)⟩, eq⟩
    rw [eq]
    exact mem_range.mp hl

/-- Only a linear upper bound on the total gap count is needed.
The whole sum telescopes because adjacent intervals share endpoints. -/
theorem total_bound (reg : H1) : ∀ᶠ n in atTop,
    ∑ i ∈ range n, (Nat.primeCounting' (2 * Nat.nth Nat.Prime (i+1)) -
      Nat.primeCounting' (2 * Nat.nth Nat.Prime i)) ≤ 3 * n := by
  let t := fun i => Nat.primeCounting' (2 * Nat.nth Nat.Prime i)
  have mono : Monotone t := fun _ _ h => Nat.monotone_primeCounting'
    (Nat.mul_le_mul_left 2 ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h))
  have telescopes (n : ℕ) : ∑ i ∈ range n, (t (i+1) - t i) ≤ t n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      exact (Nat.add_le_add_right ih _).trans_eq (Nat.add_sub_of_le (mono (Nat.le_succ n)))
  have l := reg (fun n => 3 * n) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp)
  filter_upwards [l.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 3))] with n hn
  have pos : 0 < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have h : 2 * Nat.nth Nat.Prime n < Nat.nth Nat.Prime (3*n) := by
    exact_mod_cast (lt_div_iff₀ pos).mp hn
  exact (telescopes n).trans
    ((Nat.monotone_primeCounting' h.le).trans_eq (Nat.primeCounting'_nth_eq _))

theorem density (reg : H1) (odd : H2) :
    Tendsto (fun n : ℕ => (Nat.count P (Nat.nth Nat.Prime n) : ℝ) / n)
      atTop (𝓝 (1/3 : ℝ)) := by
  have lim := zero_law (fun i => Nat.primeCounting' (2 * Nat.nth Nat.Prime (i+1)) -
    Nat.primeCounting' (2 * Nat.nth Nat.Prime i)) (total_bound reg) odd
  exact lim.congr' (Eventually.of_forall fun n => by rw [count_empty])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080192.main := by
  intro reg odd
  have dens := density reg odd
  have grows : Tendsto (fun n : ℕ => Nat.count P (Nat.nth Nat.Prime n)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_gt_atTop (6 * b),
      dens.eventually (lt_mem_nhds (by norm_num : (1/6 : ℝ) < 1/3))] with n hn h
    have pos : 0 < n := by omega
    have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mp h
    have hn' : 6 * (b : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (show (b : ℝ) ≤ Nat.count P (Nat.nth Nat.Prime n) by linarith)
  have inf : (Set.ofPred P).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨n, hn⟩ := (grows.eventually (eventually_gt_atTop (b+1))).exists
    by_contra! h
    have sub : (range (Nat.nth Nat.Prime n)).filter P ⊆ range (b+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (h p (mem_filter.mp hp).2))
    rw [Nat.count_eq_card_filter_range] at hn
    exact hn.not_ge ((card_le_card sub).trans_eq (card_range _))
  let f (n : ℕ) := Nat.primeCounting' (Nat.nth P n)
  have back (n : ℕ) : Nat.nth Nat.Prime (f n) = Nat.nth P n :=
    Nat.nth_count (Nat.nth_mem_of_infinite inf n).1
  have large : Tendsto f atTop atTop :=
    Nat.tendsto_primeCounting'.comp (Nat.nth_strictMono inf).tendsto_atTop
  have ranks : Tendsto (fun n : ℕ => (n : ℝ) / f n) atTop (𝓝 (1/3 : ℝ)) := by
    refine (dens.comp large).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, back, Nat.count_nth_of_infinite inf]
  have three : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 3) := by
    simpa using ranks.inv₀ (by norm_num)
  exact (reg f three).congr' (Eventually.of_forall fun n => by rw [back])

end OMA.R_oeis_a080192_R2
