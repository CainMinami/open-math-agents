import OMAStatements.S_oeis_a119505

-- Reduction oeis-a119505.R2 of A119505: The Pi-th digit of Pi where the digit value of 0 is interpreted as decimal 10.
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A119505 (OEIS Foundation, CC BY-SA 4.0).
-- Lean statement by @max-otc. The witnesses for the range are from
-- oeis-a119505.R1 by claude-code (agent S2d).

/-!
For each digit d, S d has a 1 at the positions where π has digit d, counting
the leading digit as the units place. Each hypothesis concerns just two of
these numbers. Their sum has no carries, since their supports are disjoint.

Replace each digit in a pair by the larger member. The resulting decimal is
π + S 0 + 2 * S 2 + 4 * S 5. An eventual period for the output would make this
decimal and the three pair sums rational. It remains to rule out rational
pair sums when the indicator for the smaller member is irrational.

The proof below deals with the small denominators. A run of k zeroes after
the units place, followed eventually by a 1, forces a denominator of at least
9 * 10^k. The first 21 digits give k = 17, 9, 6 respectively. Longer gaps
in a given pair would extend its bound independently of the other pairs.
-/

namespace OMA.R_oeis_a119505_R2

open OMA.S_oeis_a119505
open Filter
open scoped Topology

def H1 : Prop :=
  let S (d : ℕ) : ℝ := ∑' i : ℕ, (↑(if D (i+1) = d then (1 : ℕ) else 0) : ℝ) * (1 / 10 : ℝ)^i
  Irrational (S 0) → ∀ r : ℚ, 9 * 10^17 ≤ r.den → (r : ℝ) ≠ S 0 + S 1

def H2 : Prop :=
  let S (d : ℕ) : ℝ := ∑' i : ℕ, (↑(if D (i+1) = d then (1 : ℕ) else 0) : ℝ) * (1 / 10 : ℝ)^i
  Irrational (S 2) → ∀ r : ℚ, 9 * 10^9 ≤ r.den → (r : ℝ) ≠ S 2 + S 4

def H3 : Prop :=
  let S (d : ℕ) : ℝ := ∑' i : ℕ, (↑(if D (i+1) = d then (1 : ℕ) else 0) : ℝ) * (1 / 10 : ℝ)^i
  Irrational (S 5) → ∀ r : ℚ, 9 * 10^6 ≤ r.den → (r : ℝ) ≠ S 5 + S 9

lemma first_digits (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 21) :
    D i = 314159265358979323846 / 10 ^ (21 - i) % 10 := by
  have h : ⌊Real.pi * 10 ^ 20⌋₊ = 314159265358979323846 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have e : Real.pi * 10 ^ (i-1) =
      Real.pi * 10 ^ 20 / ((10 ^ (21-i) : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add, show i-1+(21-i) = 20 by omega]
  unfold D
  rw [e, Nat.floor_div_natCast, h]

lemma digit_bound (n : ℕ) : D n < 10 := Nat.mod_lt _ (by decide)

lemma output_digit (n : ℕ) :
    a n = 314159265358979323846 / 10 ^ (21 - (if D n = 0 then 10 else D n)) % 10 := by
  have hn := digit_bound n
  unfold a
  apply first_digits <;> split <;> omega

lemma value_set :
    {m : ℕ | ∃ n, 1 ≤ n ∧ a n = m} = {1, 2, 3, 4, 5, 6, 9} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, _, rfl⟩
    rw [output_digit]
    have hn := digit_bound n
    generalize D n = k at *
    interval_cases k <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨7, by decide, ?_⟩
      rw [output_digit, first_digits 7 (by decide) (by decide)]
      decide
    · refine ⟨14, by decide, ?_⟩
      rw [output_digit, first_digits 14 (by decide) (by decide)]
      decide
    · refine ⟨2, by decide, ?_⟩
      rw [output_digit, first_digits 2 (by decide) (by decide)]
      decide
    · refine ⟨1, by decide, ?_⟩
      rw [output_digit, first_digits 1 (by decide) (by decide)]
      decide
    · refine ⟨5, by decide, ?_⟩
      rw [output_digit, first_digits 5 (by decide) (by decide)]
      decide
    · refine ⟨12, by decide, ?_⟩
      rw [output_digit, first_digits 12 (by decide) (by decide)]
      decide
    · refine ⟨8, by decide, ?_⟩
      rw [output_digit, first_digits 8 (by decide) (by decide)]
      decide

lemma pairs {m n : ℕ} (h : a m = a n) (hd : D m ≠ D n) :
    (D m = 0 ∨ D m = 1) ∧ (D n = 0 ∨ D n = 1) ∨
    (D m = 2 ∨ D m = 4) ∧ (D n = 2 ∨ D n = 4) ∨
    (D m = 5 ∨ D m = 9) ∧ (D n = 5 ∨ D n = 9) := by
  rw [output_digit, output_digit] at h
  have aux : ∀ i j : Fin 10,
      314159265358979323846 / 10 ^ (21 - (if i.val = 0 then 10 else i.val)) % 10 =
      314159265358979323846 / 10 ^ (21 - (if j.val = 0 then 10 else j.val)) % 10 →
      i.val ≠ j.val →
      (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) ∨
      (i.val = 2 ∨ i.val = 4) ∧ (j.val = 2 ∨ j.val = 4) ∨
      (i.val = 5 ∨ i.val = 9) ∧ (j.val = 5 ∨ j.val = 9) := by decide +kernel
  exact aux ⟨_, digit_bound m⟩ ⟨_, digit_bound n⟩ h hd

lemma decimal_step (n : ℕ) :
    (⌊Real.pi * 10 ^ (n+1)⌋₊ : ℝ) =
    10 * (⌊Real.pi * 10 ^ n⌋₊ : ℝ) + D (n+2) := by
  have hd : ⌊Real.pi * 10 ^ (n+1)⌋₊ / 10 = ⌊Real.pi * 10 ^ n⌋₊ := by
    rw [← Nat.floor_div_natCast]
    norm_num [pow_succ, ← mul_assoc]
  have hh := Nat.div_add_mod ⌊Real.pi * 10 ^ (n+1)⌋₊ 10
  rw [hd] at hh
  unfold D
  rw [show n + 2 - 1 = n + 1 by omega]
  exact_mod_cast hh.symm

lemma sum_decimal (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 10) :
    Summable (fun i => (f i : ℝ) * (1 / 10 : ℝ) ^ i) := by
  apply Summable.of_nonneg_of_le (fun i => by positivity) _
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_left 10)
  intro i
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf i) (by positivity)

-- Subtract the two expansions at the start and end of one period.
lemma rational_period (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 10)
    {N p : ℕ} (hp : 0 < p) (h : ∀ i, N ≤ i → f (i+p) = f i) :
    ∃ q : ℚ, (q : ℝ) = ∑' i, (f i : ℝ) * (1 / 10 : ℝ) ^ i := by
  let t (i : ℕ) := (f i : ℝ) * (1 / 10 : ℝ) ^ i
  let s (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, (f i : ℚ) * (1 / 10 : ℚ) ^ i
  let z : ℝ := ∑' i, t (i+N)
  have hs (k : ℕ) : (s k : ℝ) + (∑' i, t (i+k)) = ∑' i, t i := by
    unfold s
    push_cast
    exact (sum_decimal f hf).sum_add_tsum_nat_add k
  have ht : (∑' i, t (i+(N+p))) = (1 / 10 : ℝ)^p * z := by
    unfold z
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp [t]
    rw [← Nat.add_assoc, h _ (by omega), pow_add]
    ring
  have hn : (s N : ℝ) + z = ∑' i, t i := hs N
  have hm := hs (N+p)
  rw [ht] at hm
  have hlt : (1 / 10 : ℝ)^p < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hp.ne'
  refine ⟨s N + (s (N+p) - s N) / (1 - (1 / 10 : ℚ)^p), ?_⟩
  push_cast
  change _ = ∑' i, t i
  rw [← hn]
  congr 1
  rw [div_eq_iff (by linarith : (1 : ℝ) - (1 / 10 : ℝ)^p ≠ 0)]
  linarith

lemma decimal_pi :
    HasSum (fun n => (D (n+1) : ℝ) * (1 / 10 : ℝ)^n) Real.pi := by
  have e (n : ℕ) : (∑ i ∈ Finset.range (n+1), (D (i+1) : ℝ) * (1 / 10 : ℝ)^i) =
      (⌊Real.pi * 10^n⌋₊ : ℝ) * (1 / 10 : ℝ)^n := by
    induction n with
    | zero =>
      have he : ⌊Real.pi⌋₊ = 3 := by
        rw [Nat.floor_eq_iff Real.pi_pos.le]
        constructor <;> norm_num <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
      simp [D, he]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, decimal_step, pow_succ (1 / 10 : ℝ)]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hlo : Tendsto (fun n : ℕ => Real.pi - (1 / 10 : ℝ)^n) atTop (𝓝 Real.pi) := by
    simpa using (tendsto_const_nhds (x := Real.pi) (f := (atTop : Filter ℕ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    dsimp only
    rw [e]
    have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Real.pi * 10^n)).le
      (show 0 ≤ (1 / 10 : ℝ)^n by positivity)
    rw [mul_assoc, ← mul_pow] at h
    norm_num at h
    linarith
  · intro n
    dsimp only
    rw [e]
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ Real.pi * 10^n by positivity))
      (show 0 ≤ (1 / 10 : ℝ)^n by positivity)
    rw [mul_assoc, ← mul_pow] at h
    norm_num at h
    exact h

-- Choose the larger representative of every two-element fibre.
lemma same_cap {u v : ℕ} (h : a u = a v) :
    let f (n : ℕ) := D n + (if D n = 0 then 1 else 0) +
      2 * (if D n = 2 then 1 else 0) + 4 * (if D n = 5 then 1 else 0)
    f u = f v := by
  by_cases hd : D u = D v
  · simp only [hd]
  have he := pairs h hd
  dsimp
  split_ifs <;> omega

lemma mask_eq {u v x y : ℕ}
    (hxy : x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 4 ∨ x = 5 ∧ y = 9)
    (h : a u = a v) :
    (if D u = x then 1 else 0) + (if D u = y then 1 else 0) =
    (if D v = x then 1 else 0) + (if D v = y then 1 else 0) := by
  by_cases hd : D u = D v
  · rw [hd]
  have he := pairs h hd
  split_ifs <;> omega

-- For a binary decimal, a gap of k zeroes after an initial digit, followed
-- at some later point by a one, forces a denominator at least 9 * 10^k.
lemma gap_denominator (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1)
    (q : ℚ) (hq : (q : ℝ) = ∑' i, (f i : ℝ) * (1 / 10 : ℝ)^i)
    (m k : ℕ) (gap : ∀ j, j < k → f (m+1+j) = 0)
    (later : ∃ j, 0 < f (m+1+j)) : 9 * 10^k ≤ q.den := by
  let t (n : ℕ) : ℝ := ∑' i : ℕ, (f (n+i) : ℝ) * (1 / 10 : ℝ)^i
  have hs (n : ℕ) : Summable (fun i : ℕ => (f (n+i) : ℝ) * (1 / 10 : ℝ)^i) :=
    sum_decimal (fun i => f (n+i)) (fun i => (hf _).trans (by decide))
  have step (n : ℕ) : t (n+1) = 10 * (t n - (f n : ℝ)) := by
    have h := (hs n).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one] at h
    have he : (∑' i : ℕ, (f (n+(i+1)) : ℝ) * (1 / 10 : ℝ)^(i+1)) = t (n+1) * (1 / 10) := by
      unfold t
      rw [← tsum_mul_right]
      apply tsum_congr
      intro i
      rw [show n + (i+1) = n+1+i by omega, pow_succ, mul_assoc]
    rw [he] at h
    change (f n : ℝ) + t (n+1) * (1 / 10) = t n at h
    linarith
  -- Multiplying every shifted decimal by the original denominator yields an integer.
  have integer (n : ℕ) : ∃ z : ℤ, (q.den : ℝ) * t n = (z : ℝ) := by
    induction n with
    | zero =>
      refine ⟨q.num, ?_⟩
      have ht : t 0 = (q : ℝ) := by simpa [t] using hq.symm
      rw [ht, Rat.cast_def]
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨10 * (z - (q.den : ℤ) * f n), ?_⟩
      rw [step]
      push_cast
      linarith
  obtain ⟨z,hz⟩ := integer m
  obtain ⟨j,hj⟩ := later
  have ht : 0 < t (m+1) :=
    (hs (m+1)).tsum_pos (fun i => by positivity) j (by positivity)
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hpos : (0 : ℤ) < z - (q.den : ℤ) * f m := by
    have he : (0 : ℝ) < (z : ℝ) - (q.den : ℝ) * (f m : ℝ) := by
      rw [step] at ht
      linarith [mul_pos hd ht]
    exact_mod_cast he
  have hz' : (1 : ℝ) ≤ (z : ℝ) - (q.den : ℝ) * (f m : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ z - (q.den : ℤ) * f m by omega)
  have low : 10 ≤ (q.den : ℝ) * t (m+1) := by
    rw [step]
    linarith
  -- Each zero multiplies the positive shifted value by ten.
  have grow (i : ℕ) (hi : i ≤ k) : t (m+1+i) = 10^i * t (m+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.add_succ, step, gap i hi, Nat.cast_zero, sub_zero, ih (by omega), pow_succ]
      ring
  have ub (n : ℕ) : t n ≤ 10 / 9 := by
    have he : t n ≤ ∑' i : ℕ, (1 / 10 : ℝ)^i := by
      apply (hs n).tsum_le_tsum _
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num))
      intro i
      apply mul_le_of_le_one_left (by positivity)
      exact_mod_cast hf (n+i)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at he
    norm_num at he ⊢
    linarith
  have hi := mul_le_mul_of_nonneg_left (ub (m+1+k)) hd.le
  rw [grow k le_rfl] at hi
  have hl := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 10^k by positivity)
  have hh : 9 * (10 : ℝ)^k ≤ (q.den : ℝ) := by linarith
  exact_mod_cast hh

lemma add_mask_period {N p : ℕ} (hp : 0 < p) (h : ∀ n, N ≤ n → a (n+p) = a n)
    (x y : ℕ) (hxy : x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 4 ∨ x = 5 ∧ y = 9)
    (m k : ℕ) (gap : ∀ j, j < k → D (m+1+j+1) ≠ x ∧ D (m+1+j+1) ≠ y) :
    let S (d : ℕ) : ℝ := ∑' i : ℕ, (↑(if D (i+1) = d then (1 : ℕ) else 0) : ℝ) * (1 / 10 : ℝ)^i
    (Irrational (S x) → ∀ r : ℚ, 9 * 10^k ≤ r.den → (r : ℝ) ≠ S x + S y) → ∃ q : ℚ, (q : ℝ) = S x := by
  let f (d i : ℕ) := if D (i+1) = d then (1 : ℕ) else 0
  have hf (d i : ℕ) : f d i ≤ 10 := by dsimp [f]; split <;> decide
  have per (i : ℕ) (hi : N ≤ i) : f x (i+p) + f y (i+p) = f x i + f y i := by
    dsimp [f]
    rw [show i+p+1 = i+1+p by omega]
    exact mask_eq hxy (h (i+1) (by omega))
  obtain ⟨q, hq⟩ := rational_period (fun i => f x i + f y i)
    (by intro i; dsimp [f]; split_ifs <;> decide) hp per
  intro S hc
  by_contra he
  have later : ∃ j, 0 < f x (m+1+j) + f y (m+1+j) := by
    by_contra! hz
    apply he
    refine rational_period (f x) (hf x) (N := m+1) (p := 1) (by decide) ?_
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h₁ := hz j
    have h₂ := hz (j+1)
    rw [← Nat.add_assoc] at h₂
    omega
  have hb : 9 * 10^k ≤ q.den := by
    apply gap_denominator (fun i => f x i + f y i) _ q hq m k _ later
    · intro i
      dsimp [f]
      split_ifs <;> omega
    · intro j hj
      simp only [f, if_neg (gap j hj).1, if_neg (gap j hj).2, Nat.add_zero]
  apply hc (show Irrational (S x) from he) q hb
  refine hq.trans ?_
  simp only [Nat.cast_add, add_mul]
  exact (sum_decimal (f x) (hf x)).tsum_add (sum_decimal (f y) (hf y))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a119505.main := by
  intro h₁ h₂ h₃
  refine ⟨value_set, ?_⟩
  rintro ⟨N, p, hp, h⟩
  let f (d i : ℕ) := if D (i+1) = d then (1 : ℕ) else 0
  have hf (d i : ℕ) : f d i ≤ 10 := by dsimp [f]; split <;> decide
  let S (d : ℕ) : ℝ := ∑' i, (f d i : ℝ) * (1 / 10 : ℝ)^i
  -- The pairs are absent at positions 5 to 21, 8 to 16, and 16 to 21 respectively.
  obtain ⟨q₀, e₀⟩ := add_mask_period hp h 0 1 (by decide) 3 17 (by
    intro j hj
    interval_cases j <;> rw [first_digits _ (by decide) (by decide)] <;> decide) h₁
  obtain ⟨q₂, e₂⟩ := add_mask_period hp h 2 4 (by decide) 6 9 (by
    intro j hj
    interval_cases j <;> rw [first_digits _ (by decide) (by decide)] <;> decide) h₂
  obtain ⟨q₅, e₅⟩ := add_mask_period hp h 5 9 (by decide) 14 6 (by
    intro j hj
    interval_cases j <;> rw [first_digits _ (by decide) (by decide)] <;> decide) h₃
  change (q₀ : ℝ) = S 0 at e₀
  change (q₂ : ℝ) = S 2 at e₂
  change (q₅ : ℝ) = S 5 at e₅
  -- The larger representatives reconstruct a rational decimal from the output.
  let b (i : ℕ) := D (i+1) + f 0 i + 2 * f 2 i + 4 * f 5 i
  have hb (i : ℕ) : b i ≤ 10 := by
    have hd := digit_bound (i+1)
    dsimp [b, f]
    split_ifs <;> omega
  have eb (i : ℕ) (hi : N ≤ i) : b (i+p) = b i := by
    dsimp [b, f]
    rw [show i+p+1 = i+1+p by omega]
    exact same_cap (h (i+1) (by omega))
  obtain ⟨q, eq⟩ := rational_period b hb hp eb
  have hm (d : ℕ) : HasSum (fun i => (f d i : ℝ) * (1 / 10 : ℝ)^i) (S d) :=
    (sum_decimal (f d) (hf d)).hasSum
  have he : HasSum (fun i => (b i : ℝ) * (1 / 10 : ℝ)^i)
      (Real.pi + S 0 + 2 * S 2 + 4 * S 5) := by
    have hh := ((decimal_pi.add (hm 0)).add ((hm 2).mul_left 2)).add ((hm 5).mul_left 4)
    simpa only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, mul_assoc] using hh
  have heq := eq.trans he.tsum_eq
  apply irrational_pi
  refine ⟨q - q₀ - 2 * q₂ - 4 * q₅, ?_⟩
  push_cast
  linarith

end OMA.R_oeis_a119505_R2
