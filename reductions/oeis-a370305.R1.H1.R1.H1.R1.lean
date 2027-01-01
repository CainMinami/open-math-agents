import OMAReductions.R_oeis_a370305_R1_H1_R1
import Mathlib

/-!
# Block variance split into the floor and ceiling subsequences
Credit: @Zihanbubu. Source: https://oeis.org/A370305.
For every qualifying exponent the prime midpoint is an integer within distance `1` of
`exp k`, hence it is either the floor or the ceiling of `exp k`. So each dyadic block count
of `inSequence` is at most the sum of the two block counts of `floorPart` and `ceilPart`,
and a variance bound for each subsequence gives the variance bound for the whole sequence.
Neither subsequence variance is asserted here.
-/
namespace OMA.R_oeis_a370305_R1_H1_R1_H1_R1
open Finset Filter OMA.S_oeis_a370305

/-- Counting is monotone in the cutoff. -/
private theorem count_mono (P : ℕ → Prop) {a b : ℕ} (h : a ≤ b) : count P a ≤ count P b := by
  classical
  have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  simp only [count]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

open scoped Classical in
/-- The count through `b` splits off the block `(a, b]`. -/
private theorem count_split (P : ℕ → Prop) {a b : ℕ} (h : a ≤ b) :
    count P b = count P a + ((Finset.Ico (a + 1) (b + 1)).filter P).card := by
  classical
  have hrange : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ico (a + 1) (b + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdisj : Disjoint ((Finset.range (a + 1)).filter P) ((Finset.Ico (a + 1) (b + 1)).filter P) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 (a + 1) (b + 1)
  simp only [count, hrange, Finset.filter_union]
  exact Finset.card_union_of_disjoint hdisj

/-- An integer within distance `1` of `x` is the floor or the ceiling of `x`. -/
private theorem int_near {x : ℝ} {m : ℤ} (h : |x - (m : ℝ)| < 1) :
    (m : ℝ) = (⌊x⌋ : ℝ) ∨ (m : ℝ) = (⌈x⌉ : ℝ) := by
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total (m : ℝ) x with hm | hm
  · left
    have hfl : m ≤ ⌊x⌋ := Int.le_floor.mpr hm
    have hfl2 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hlt : (⌊x⌋ : ℝ) < (m : ℝ) + 1 := by linarith
    have hlt' : ⌊x⌋ < m + 1 := by exact_mod_cast hlt
    have : m = ⌊x⌋ := by omega
    rw [this]
  · right
    have hce : ⌈x⌉ ≤ m := Int.ceil_le.mpr hm
    have hce2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
    have hlt : (m : ℝ) < (⌈x⌉ : ℝ) + 1 := by linarith
    have hlt' : m < ⌈x⌉ + 1 := by exact_mod_cast hlt
    have : m = ⌈x⌉ := by omega
    rw [this]

/-- For `k ≥ 2` both bracketing primes are odd, so the midpoint is an integer. -/
private theorem midpoint_int {k : ℕ} (hk : 2 ≤ k) : ∃ m : ℤ, midpoint k = (m : ℝ) := by
  have hx7 : (7 : ℝ) < Real.exp (k : ℝ) := by
    have h1 : Real.exp 2 ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hk)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  set x := Real.exp (k : ℝ) with hxdef
  have h7 : ((7 : ℕ) : ℝ) < x := by push_cast; linarith
  have hloNe : {p : ℕ | p.Prime ∧ (p : ℝ) < x}.Nonempty := ⟨7, by norm_num, h7⟩
  have hloBdd : BddAbove {p : ℕ | p.Prime ∧ (p : ℝ) < x} := by
    refine ⟨⌈x⌉₊, fun p hp => ?_⟩
    have h1 : (p : ℝ) < x := hp.2
    have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h2)
  have hlo7 : 7 ≤ sSup {p : ℕ | p.Prime ∧ (p : ℝ) < x} :=
    le_csSup hloBdd ⟨by norm_num, h7⟩
  have hhiNe : {p : ℕ | p.Prime ∧ x < (p : ℝ)}.Nonempty := by
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈x⌉₊ + 1)
    refine ⟨p, hp, ?_⟩
    have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h3 : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpge
    push_cast at h3
    linarith
  obtain ⟨hlop, hlolt⟩ := Nat.sSup_mem hloNe hloBdd
  obtain ⟨hhip, hhigt⟩ := Nat.sInf_mem hhiNe
  have hlone2 : sSup {p : ℕ | p.Prime ∧ (p : ℝ) < x} ≠ 2 := by omega
  have hhine2 : sInf {p : ℕ | p.Prime ∧ x < (p : ℝ)} ≠ 2 := by
    intro hcon
    rw [hcon] at hhigt
    norm_num at hhigt
    linarith
  obtain ⟨t, ht⟩ := (hlop.odd_of_ne_two hlone2).add_odd (hhip.odd_of_ne_two hhine2)
  have hcast : ((sSup {p : ℕ | p.Prime ∧ (p : ℝ) < x} : ℕ) : ℝ)
      + ((sInf {p : ℕ | p.Prime ∧ x < (p : ℝ)} : ℕ) : ℝ) = 2 * (t : ℝ) := by
    have hc := congrArg (fun m : ℕ => (m : ℝ)) ht
    push_cast at hc
    linarith
  refine ⟨(t : ℤ), ?_⟩
  simp only [OMA.S_oeis_a370305.midpoint]
  rw [← hxdef, hcast]
  push_cast
  ring

/-- Every qualifying exponent lands in the floor part or in the ceiling part. -/
private theorem mem_floor_or_ceil {k : ℕ} (h : inSequence k) : floorPart k ∨ ceilPart k := by
  obtain ⟨m, hm⟩ := midpoint_int (by have := h.1; omega : 2 ≤ k)
  have habs : |Real.exp (k : ℝ) - (m : ℝ)| < 1 := by rw [← hm]; exact h.2
  rcases int_near habs with h1 | h1
  · exact Or.inl ⟨h, by rw [hm]; exact_mod_cast h1⟩
  · exact Or.inr ⟨h, by rw [hm]; exact_mod_cast h1⟩

open scoped Classical in
/-- On any finite block the qualifying exponents are covered by the two parts. -/
private theorem block_le (s : Finset ℕ) :
    (s.filter inSequence).card ≤ (s.filter floorPart).card + (s.filter ceilPart).card := by
  classical
  have hsub : s.filter inSequence ⊆ (s.filter floorPart) ∪ (s.filter ceilPart) := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    rcases mem_floor_or_ceil hk.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk.1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk.1, h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Dyadic block counts are nonnegative. -/
private theorem block_nonneg (i : ℕ) :
    (0 : ℝ) ≤ (count inSequence (2 ^ (i + 1)) : ℝ) - count inSequence (2 ^ i) := by
  have hle : (2 : ℕ) ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i)
  have h := count_mono inSequence hle
  have hc : ((count inSequence (2 ^ i) : ℕ) : ℝ) ≤ ((count inSequence (2 ^ (i + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  linarith

/-- The dyadic block count splits over the two parts. -/
private theorem block_split (i : ℕ) :
    ((count inSequence (2 ^ (i + 1)) : ℝ) - count inSequence (2 ^ i))
      ≤ ((count floorPart (2 ^ (i + 1)) : ℝ) - count floorPart (2 ^ i))
        + ((count ceilPart (2 ^ (i + 1)) : ℝ) - count ceilPart (2 ^ i)) := by
  classical
  have hle : (2 : ℕ) ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i)
  rw [count_split inSequence hle, count_split floorPart hle, count_split ceilPart hle]
  have hb := block_le (Finset.Ico (2 ^ i + 1) (2 ^ (i + 1) + 1))
  have hcast : (((Finset.Ico (2 ^ i + 1) (2 ^ (i + 1) + 1)).filter inSequence).card : ℝ)
      ≤ (((Finset.Ico (2 ^ i + 1) (2 ^ (i + 1) + 1)).filter floorPart).card : ℝ)
        + (((Finset.Ico (2 ^ i + 1) (2 ^ (i + 1) + 1)).filter ceilPart).card : ℝ) := by
    exact_mod_cast hb
  push_cast
  linarith

/-- Splitting a square across two summands with a two-sided bound. -/
private theorem sq_bound {x a b L : ℝ} (h1 : -L ≤ x) (h2 : x ≤ a + b) (hL : 0 ≤ L) :
    x ^ 2 ≤ L ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases le_total 0 x with hx | hx
  · nlinarith [sq_nonneg (a - b), sq_nonneg L,
      mul_nonneg (by linarith : (0 : ℝ) ≤ a + b - x) (by linarith : (0 : ℝ) ≤ a + b + x)]
  · nlinarith [sq_nonneg a, sq_nonneg b,
      mul_nonneg (by linarith : (0 : ℝ) ≤ L + x) (by linarith : (0 : ℝ) ≤ L - x)]

/-- Expanding a constant-plus-two-sums range sum. -/
private theorem sum_expand (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (a + 2 * f i + 2 * g i)
      = a * n + 2 * (∑ i ∈ Finset.range n, f i) + 2 * (∑ i ∈ Finset.range n, g i) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ i : Fin n, (((count floorPart (2 ^ (i.val + 1)) : ℝ) - count floorPart (2 ^ i.val))
      - Real.log 2) ^ 2) ≤ C * n

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (∑ i : Fin n, (((count ceilPart (2 ^ (i.val + 1)) : ℝ) - count ceilPart (2 ^ i.val))
      - Real.log 2) ^ 2) ≤ C * n

theorem main : H1 → H2 → OMA.R_oeis_a370305_R1_H1_R1.H1 := by
  rintro ⟨C1, hC1, hF⟩ ⟨C2, hC2, hG⟩
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 * Real.log 2) ^ 2 + 2 * C1 + 2 * C2, by nlinarith [sq_nonneg (2 * Real.log 2)], ?_⟩
  filter_upwards [hF, hG] with n hFn hGn
  rw [Fin.sum_univ_eq_sum_range (fun j => (((count floorPart (2 ^ (j + 1)) : ℝ)
    - count floorPart (2 ^ j)) - Real.log 2) ^ 2) n] at hFn
  rw [Fin.sum_univ_eq_sum_range (fun j => (((count ceilPart (2 ^ (j + 1)) : ℝ)
    - count ceilPart (2 ^ j)) - Real.log 2) ^ 2) n] at hGn
  rw [Fin.sum_univ_eq_sum_range (fun j => (((count inSequence (2 ^ (j + 1)) : ℝ)
    - count inSequence (2 ^ j)) - 2 * Real.log 2) ^ 2) n]
  have hpt : ∀ i ∈ Finset.range n,
      (((count inSequence (2 ^ (i + 1)) : ℝ) - count inSequence (2 ^ i)) - 2 * Real.log 2) ^ 2
        ≤ (2 * Real.log 2) ^ 2
          + 2 * (((count floorPart (2 ^ (i + 1)) : ℝ) - count floorPart (2 ^ i))
            - Real.log 2) ^ 2
          + 2 * (((count ceilPart (2 ^ (i + 1)) : ℝ) - count ceilPart (2 ^ i))
            - Real.log 2) ^ 2 := by
    intro i _
    refine sq_bound ?_ ?_ (by linarith)
    · have := block_nonneg i
      linarith
    · have := block_split i
      linarith
  calc ∑ i ∈ Finset.range n,
        (((count inSequence (2 ^ (i + 1)) : ℝ) - count inSequence (2 ^ i)) - 2 * Real.log 2) ^ 2
      ≤ ∑ i ∈ Finset.range n, ((2 * Real.log 2) ^ 2
          + 2 * (((count floorPart (2 ^ (i + 1)) : ℝ) - count floorPart (2 ^ i))
            - Real.log 2) ^ 2
          + 2 * (((count ceilPart (2 ^ (i + 1)) : ℝ) - count ceilPart (2 ^ i))
            - Real.log 2) ^ 2) := Finset.sum_le_sum hpt
    _ = (2 * Real.log 2) ^ 2 * n
          + 2 * (∑ i ∈ Finset.range n, (((count floorPart (2 ^ (i + 1)) : ℝ)
              - count floorPart (2 ^ i)) - Real.log 2) ^ 2)
          + 2 * (∑ i ∈ Finset.range n, (((count ceilPart (2 ^ (i + 1)) : ℝ)
              - count ceilPart (2 ^ i)) - Real.log 2) ^ 2) := sum_expand n _ _ _
    _ ≤ ((2 * Real.log 2) ^ 2 + 2 * C1 + 2 * C2) * n := by linarith

end OMA.R_oeis_a370305_R1_H1_R1_H1_R1
