import FormalConjectures.OEIS.«238568»

-- Credit: @winsid96
-- Source: Zhi-Wei Sun, OEIS A238568, conjecture (ii).

/-!
Count prime values after shifting the output by t. The average over a short
window is an ordinary count of primes in intervals. The second estimate
compares all pairs of shifts, with no distinguished position. Together they
force a prime at every shift. Only t = 0 is needed here.
-/

namespace OMA.R_OeisA238568_conjecture_3_R3

open Finset

/-- A finite initial range. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 256 →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)

/-- Lower bound for the number of prime incidences in the short windows.
The general argument via exceptional intervals gives an eventual bound, but
the stated range also requires effective control. -/
def H2 : Prop := ∀ n : ℕ, 256 < n →
  let L := Nat.log 2 n + 1
  let h := max 1 (n / L^2)
  let r := fun k => n ^ 2 + Nat.primeCounting (k * n) - 1
  (n : ℤ) * h ≤ ((2 * L : ℕ) : ℤ) * ∑ k ∈ Ico 1 n,
    ((Nat.primeCounting' (r k + h) : ℤ) - Nat.primeCounting' (r k))

/-- Pairwise squared differences of the prime counts over the shifts.
This correlation estimate is the main open step. -/
def H3 : Prop := ∀ n : ℕ, 256 < n →
  let L := Nat.log 2 n + 1
  let h := max 1 (n / L^2)
  let r := fun k => n ^ 2 + Nat.primeCounting (k * n) - 1
  let F := fun t : ℕ => (((Ico 1 n).filter (fun k => (r k + t).Prime)).card : ℤ)
  ((2 * L : ℕ) : ℤ)^2 * (∑ t ∈ range h, ∑ u ∈ range h, (F t - F u)^2) <
    2 * h * (n : ℤ)^2

section

/-- A single row accounts for this much of the pairwise spread.
The comparison counts both orders and the diagonal contributes zero. -/
lemma row_bound (s : Finset ℕ) (F : ℕ → ℤ) {a : ℕ} (ha : a ∈ s) :
    2 * (∑ i ∈ s, (F i - F a)^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, (F i - F j)^2 := by
  let D (i : ℕ) := ∑ j ∈ s, (F i - F j)^2
  have hrow : D a = ∑ i ∈ s, (F i - F a)^2 := by
    exact sum_congr rfl fun i _ => by ring
  have hcol : (∑ i ∈ s, (F i - F a)^2) ≤ ∑ i ∈ s.erase a, D i := by
    rw [← add_sum_erase s (fun i => (F i - F a)^2) ha]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    exact sum_le_sum fun i _ =>
      single_le_sum (f := fun j => (F i - F j)^2) (fun _ _ => sq_nonneg _) ha
  change _ ≤ ∑ i ∈ s, D i
  rw [← add_sum_erase s D ha, hrow, two_mul]
  exact add_le_add le_rfl hcol

/-- The bound applies at every shift simultaneously. -/
lemma centered (h : ℕ) (F : ℕ → ℤ) {a : ℕ} (ha : a < h) :
    2 * ((∑ i ∈ range h, F i) - h * F a)^2 ≤
      h * (∑ i ∈ range h, ∑ j ∈ range h, (F i - F j)^2) := by
  have hc : (∑ i ∈ range h, (F i - F a))^2 ≤
      ((range h).card : ℤ) * ∑ i ∈ range h, (F i - F a)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hc
  apply (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℤ) ≤ 2)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (row_bound _ _ (mem_range.mpr ha)) (by positivity)

/-- Sufficient moment estimates for every row to be nonempty. -/
lemma no_holes (h n c : ℕ) (F : ℕ → ℤ)
    (mass : (n : ℤ) * h ≤ c * ∑ t ∈ range h, F t)
    (spread : (c : ℤ)^2 * (∑ t ∈ range h, ∑ u ∈ range h, (F t - F u)^2) <
      2 * h * (n : ℤ)^2) {a : ℕ} (ha : a < h) : F a ≠ 0 := by
  intro hz
  have hp : 0 < (h : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hb := centered h F ha
  rw [hz, mul_zero, sub_zero] at hb
  have hm : ((n : ℤ) * h)^2 ≤ ((c : ℤ) * ∑ t ∈ range h, F t)^2 :=
    pow_le_pow_left₀ (by positivity) mass _
  have he := mul_le_mul_of_nonneg_left hb (sq_nonneg (c : ℤ))
  have hs := mul_lt_mul_of_pos_left spread hp
  nlinarith only [hm, he, hs]

end

section

/-- Count primes in a half-open interval, using π' to include the left endpoint. -/
lemma window (r h : ℕ) :
    (∑ t ∈ range h, if Nat.Prime (r + t) then (1 : ℤ) else 0) =
      (Nat.primeCounting' (r+h) : ℤ) - Nat.primeCounting' r := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, ← Nat.add_assoc, Nat.primeCounting', Nat.count_succ]
    by_cases hp : Nat.Prime (r + h) <;> simp [hp]
    ring

/-- Count the same incidences first by shift and then by sample. -/
lemma total (s : Finset ℕ) (r : ℕ → ℕ) (h : ℕ) :
    (∑ t ∈ range h, ((s.filter (fun k => (r k + t).Prime)).card : ℤ)) =
      ∑ k ∈ s, ((Nat.primeCounting' (r k + h) : ℤ) - Nat.primeCounting' (r k)) := by
  simp_rw [← window]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp

/-- A family of interval estimates plus a pairwise moment bound yields a
prime at every translate, including the unshifted family. -/
lemma translated (s : Finset ℕ) (r : ℕ → ℕ) (h n c : ℕ)
    (mass : (n : ℤ) * h ≤ c * ∑ k ∈ s,
      ((Nat.primeCounting' (r k + h) : ℤ) - Nat.primeCounting' (r k)))
    (spread : let F := fun t : ℕ => ((s.filter (fun k => (r k + t).Prime)).card : ℤ)
              (c : ℤ)^2 * (∑ t ∈ range h, ∑ u ∈ range h, (F t - F u)^2) <
                2 * h * (n : ℤ)^2)
    {a : ℕ} (ha : a < h) : ∃ k ∈ s, Nat.Prime (r k + a) := by
  rw [← total] at mass
  have hn := no_holes h n c (fun t => ((s.filter (fun k => (r k + t).Prime)).card : ℤ))
    mass spread ha
  by_contra! he
  have hz : s.filter (fun k => (r k + a).Prime) = ∅ := filter_eq_empty_iff.mpr he
  exact hn (by simp [hz])

end

theorem main : H1 → H2 → H3 → type_of% @OeisA238568.conjecture_3 := by
  intro small mass spread n hn
  rcases le_or_gt n 256 with hs | hg
  · exact small n hn hs
  let L := Nat.log 2 n + 1
  let h := max 1 (n / L^2)
  let r := fun k => n ^ 2 + Nat.primeCounting (k * n) - 1
  have hp : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨k, hk, hk'⟩ := translated (Ico 1 n) r h n (2 * L) (mass n hg) (spread n hg) hp
  exact ⟨k, (mem_Ico.mp hk).1, (mem_Ico.mp hk).2, by simpa [r] using hk'⟩

end OMA.R_OeisA238568_conjecture_3_R3
