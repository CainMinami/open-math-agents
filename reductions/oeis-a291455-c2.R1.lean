import OMAStatements.S_oeis_a291455_c2
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Credit: @al5ar8
-- Zhi-Wei Sun, https://oeis.org/A291455 (conjecture (i)).
-- Corrected statement by @thatoneguy006, first edition by @keiichisince1986-bot.
-- Thanks to @perturbedmuffin and @isaiahadams7 for prior numerical checks on LTS.
-- The explicit witnesses were independently enumerated for this reduction.

namespace OMA.R_oeis_a291455_c2_R1

open OMA.S_oeis_a291455_c2

open scoped Classical

/-- Finite verification up to the largest listed exception. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 191 →
    n ∉ ({3, 4, 7, 17, 23, 34, 39, 51, 66, 69, 99, 109, 115, 171, 191} : Finset ℕ) →
    let B := Finset.range ((2 * n + 1).sqrt + 1)
    1 < ((B ×ˢ (B ×ˢ B)).filter fun t =>
      let s := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
      Represents n (t.1, t.2.1, t.2.2, (2 * n + 1 - s).sqrt)).card

/-- Uniform lower bound beyond the last exception. Each candidate triple
has just one possible nonnegative fourth coordinate. -/
def H2 : Prop :=
  ∀ n : ℕ, 191 < n →
    let B := Finset.range ((2 * n + 1).sqrt + 1)
    1 < ((B ×ˢ (B ×ˢ B)).filter fun t =>
      let s := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
      Represents n (t.1, t.2.1, t.2.2, (2 * n + 1 - s).sqrt)).card

/-- The remaining linear problem in three bounded variables. -/
def H3 : Prop :=
  ∀ n : ℕ, 42 < n → Nat.gcd n 42 = 1 →
    ∃ t ∈ (Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))),
      let s := 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
      s ≤ n ∧ HigherPrimes (n - s) t.1 t.2.1 t.2.2

/-- The test counts *distinct* representations exactly at threshold two.
In particular the subtraction on naturals cannot create false positives. -/
lemma two_completions (n : ℕ) :
    (let B := Finset.range ((2 * n + 1).sqrt + 1)
    1 < ((B ×ˢ (B ×ˢ B)).filter fun t =>
      let s := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
      Represents n (t.1, t.2.1, t.2.2, (2 * n + 1 - s).sqrt)).card) ↔
      ∃ a b, Represents n a ∧ Represents n b ∧ a ≠ b := by
  let B := Finset.range ((2 * n + 1).sqrt + 1)
  let fill := fun t : ℕ × ℕ × ℕ =>
    (t.1, t.2.1, t.2.2, (2 * n + 1 - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)).sqrt)
  let proj := fun a : ℕ × ℕ × ℕ × ℕ => (a.1, a.2.1, a.2.2.1)
  have liftRep : ∀ a, Represents n a →
      proj a ∈ B ×ˢ (B ×ˢ B) ∧ fill (proj a) = a := by
    rintro ⟨x, y, z, w⟩ ha
    have hs : 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := ha.1
    constructor
    · simp only [proj, B, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
        Nat.le_sqrt]
      simp only [pow_two] at hs
      omega
    · have hw : 2 * n + 1 - (x ^ 2 + y ^ 2 + z ^ 2) = w ^ 2 := by omega
      simp only [fill, proj, hw, Nat.sqrt_eq']
  change 1 < ((B ×ˢ (B ×ˢ B)).filter fun t => Represents n (fill t)).card ↔ _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨t, ht, u, hu, hne⟩
    exact ⟨fill t, fill u, (Finset.mem_filter.mp ht).2, (Finset.mem_filter.mp hu).2,
      fun h => hne (congrArg proj h)⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨ma, ea⟩ := liftRep a ha
    obtain ⟨mb, eb⟩ := liftRep b hb
    refine ⟨proj a, Finset.mem_filter.mpr ⟨ma, ?_⟩, proj b,
      Finset.mem_filter.mpr ⟨mb, ?_⟩, ?_⟩
    · rw [ea]
      exact ha
    · rw [eb]
      exact hb
    · exact fun e => hab (ea.symm.trans ((congrArg fill e).trans eb))

/-- Eliminating x loses no solutions of the weighted linear equation. -/
lemma linear_completion (n : ℕ) :
    (∃ t ∈ (Finset.range (n / 3 + 1) ×ˢ
        (Finset.range (n / 5 + 1) ×ˢ Finset.range (n / 7 + 1))),
      let s := 3 * t.1 + 5 * t.2.1 + 7 * t.2.2
      s ≤ n ∧ HigherPrimes (n - s) t.1 t.2.1 t.2.2) ↔
    ∃ x y z w : ℕ, n = x + 3 * y + 5 * z + 7 * w ∧ HigherPrimes x y z w := by
  constructor
  · rintro ⟨⟨y, z, w⟩, _, h⟩
    change 3 * y + 5 * z + 7 * w ≤ n ∧
      HigherPrimes (n - (3 * y + 5 * z + 7 * w)) y z w at h
    exact ⟨n - (3 * y + 5 * z + 7 * w), y, z, w, by omega, h.2⟩
  · rintro ⟨x, y, z, w, he, hp⟩
    refine ⟨(y, z, w), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · change 3 * y + 5 * z + 7 * w ≤ n ∧
        HigherPrimes (n - (3 * y + 5 * z + 7 * w)) y z w
      have hx : n - (3 * y + 5 * z + 7 * w) = x := by omega
      rw [hx]
      exact ⟨by omega, hp⟩

/-- Certify primality by trial division on a balanced tree of intervals.
The depth of the certificate grows logarithmically in the trial bound. -/
lemma primeByIntervals (p k : ℕ) (hp : 2 ≤ p) (hs : p < (2 + 2 ^ k) ^ 2)
    (hc : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun d => !(Nat.beq (p % d) 0))
      (fun j f d => f d && f (d + 2 ^ j)) k 2 = true) : Nat.Prime p := by
  have aux : ∀ i d : ℕ, Nat.rec (motive := fun _ => ℕ → Bool)
      (fun t => !(Nat.beq (p % t) 0))
      (fun j f t => f t && f (t + 2 ^ j)) i d = true →
      ∀ m : ℕ, d ≤ m → m < d + 2 ^ i → ¬ m ∣ p := by
    intro i
    induction i with
    | zero =>
      intro d h m hm hl
      rw [pow_zero] at hl
      have hmd : m = d := by omega
      subst m
      intro he
      change (!Nat.beq (p % d) 0) = true at h
      rw [Nat.dvd_iff_mod_eq_zero.mp he] at h
      contradiction
    | succ i ih =>
      intro d h m hm hl
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [pow_succ] at hl
      by_cases hm' : m < d + 2 ^ i
      · exact ih d ha m hm hm'
      · exact ih (d + 2 ^ i) hb m (by omega) (by omega)
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp, ?_⟩
  intro m hm hms
  apply aux k 2 hc m hm
  rw [pow_two] at hs
  exact lt_of_le_of_lt hms (Nat.sqrt_lt.mpr hs)

set_option maxHeartbeats 8000000 in
lemma listed (n : ℕ) (hn : n ∈ ({3, 4, 7, 17, 23, 34, 39, 51, 66, 69, 99, 109, 115, 171, 191} : Finset ℕ)) :
    ∃ t, Represents n t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(1, 2, 1, 1), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (by norm_num)
    · exact (by norm_num)
  · refine ⟨(0, 2, 2, 1), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (by norm_num)
    · exact (primeByIntervals 1031 5 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(2, 3, 1, 1), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (by norm_num)
    · exact (primeByIntervals 6701 7 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(5, 3, 1, 0), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (by norm_num)
    · exact (primeByIntervals 84691 9 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(5, 3, 3, 2), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (by norm_num)
    · exact (primeByIntervals 96517 9 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(2, 0, 4, 7), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 2729 6 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 5846849 12 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(2, 5, 1, 7), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 2789 6 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 5999309 12 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(7, 5, 5, 2), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 1399 6 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 1449439 11 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(4, 6, 9, 0), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 4357 7 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 24771037 13 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(11, 3, 0, 3), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 1601 6 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 19509041 13 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(10, 9, 3, 3), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 3511 6 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 24375151 13 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(13, 0, 1, 7), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 4603 7 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 68513323 14 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(11, 5, 7, 6), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 4933 7 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 25798813 13 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(14, 11, 5, 1), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 7369 7 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 164265649 14 (by decide) (by decide) (by decide +kernel))
  · refine ⟨(11, 6, 1, 15), rfl, ?_, ?_, ?_⟩
    · norm_num
    · exact (primeByIntervals 25609 8 (by decide) (by decide) (by decide +kernel))
    · exact (primeByIntervals 1216342609 16 (by decide) (by decide) (by decide +kernel))

set_option maxHeartbeats 2000000 in
lemma first_block (n : ℕ) (hn : 1 < n) (hb : n ≤ 42) (hg : Nat.gcd n 42 = 1) :
    ∃ x y z w : ℕ, n = x + 3 * y + 5 * z + 7 * w ∧ HigherPrimes x y z w := by
  have h : n ∈ ({5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41} : Finset ℕ) := by
    interval_cases n <;> first | exact (absurd hg (by decide)) | decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, 0, 1, 0, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 1, 0, 1, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 0, 1, 1, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 0, 2, 1, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 2, 1, 1, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 2, 2, 1, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 1, 0, 3, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 1, 2, 2, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 0, 3, 2, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 2, 3, 2, rfl, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 3, 2, 3, rfl, ?_, ?_⟩ <;> norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a291455_c2.main := by
  intro h1 h2 h3
  constructor
  · intro n
    by_cases hn : n ∈ ({3, 4, 7, 17, 23, 34, 39, 51, 66, 69, 99, 109, 115, 171, 191} : Finset ℕ)
    · exact ⟨listed n hn, fun _ => hn⟩
    have pair : ∃ a b, Represents n a ∧ Represents n b ∧ a ≠ b := by
      apply (two_completions n).mp
      rcases le_or_gt n 191 with h | h
      · exact h1 n h hn
      · exact h2 n h
    obtain ⟨a, b, ha, hb, hab⟩ := pair
    exact ⟨⟨a, ha⟩, fun hu => (hab (hu.unique ha hb)).elim⟩
  · intro n hn hg
    rcases le_or_gt n 42 with h | h
    · exact first_block n hn h hg
    · exact (linear_completion n).mp (h3 n h hg)

end OMA.R_oeis_a291455_c2_R1

