import OMAReductions.R_oeis_a398551_R1

/-!
# Isolated primes via an ordered representation count

OEIS A398551 (Liu Junhui), infinite part of the reduction by @hkvst.
The finite range is certified in the kernel by a bit sieve and a union of
translates. For larger n the two *hypotheses* bound ordinary Goldbach
representations from below and the ones spoiled on the left from above.
The normalizing factor is motivated by the Hardy-Littlewood heuristic,
with a first logarithmic correction. No asymptotic estimate is assumed true
outside the hypotheses, and the two estimates remain open.
-/

namespace OMA.R_oeis_a398551_R1_H2_R3

open OMA.S_oeis_a398551

/- A bit at index i represents membership of i. The kernel checks a periodicity
identity for each proposed multiple mask, so no division formula is trusted. -/
private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun x acc => f x ||| acc) 0).testBit i = true ↔
      ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem multiple_bits (m : ℕ → ℕ)
    (cert : ((List.range 448).filter (fun d => decide (2 ≤ d))).all
      (fun d => (m d &&& (2 ^ 200003 - 1)) ==
        ((1 ||| (m d <<< d)) &&& (2 ^ 200003 - 1))) = true)
    (d : ℕ) (hd : 2 ≤ d) (hu : d < 448) (i : ℕ) (hi : i < 200003) :
    (m d).testBit i = true ↔ d ∣ i := by
  have eq := eq_of_beq (List.all_eq_true.mp cert d (by simp [hd, hu]))
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have step := congrArg (fun x : ℕ => x.testBit i) eq
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true,
      Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft] at step
    rw [step, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
        Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : d ≤ i
    · have ih' : (m d).testBit (i-d) = true ↔ d ∣ i-d :=
        ih (i-d) (by omega) (by omega)
      rw [ih', Nat.dvd_sub_iff_left h (dvd_refl d)]
      simp [h, show i ≠ 0 by omega]
    · constructor
      · rintro (rfl | ⟨hle, _⟩)
        · exact dvd_zero d
        · exact (h hle).elim
      · intro hv
        left
        by_contra hn
        exact h (Nat.le_of_dvd (by omega) hv)

private theorem complement_bit (x i : ℕ) (hi : i < 200003) :
    ((2 ^ 200003 - 1) ^^^ x).testBit i = true ↔ ¬ x.testBit i = true := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases x.testBit i <;> decide

private theorem prime_bits (m : ℕ → ℕ)
    (hm : ∀ d, 2 ≤ d → d < 448 → ∀ i, i < 200003 → ((m d).testBit i = true ↔ d ∣ i))
    (i : ℕ) (hi : i < 200003) :
    let ds := (List.range 448).filter (fun d => decide (2 ≤ d))
    let primes := (2 ^ 200003 - 1) ^^^ (3 ||| ds.foldr (fun d acc => (m d <<< (2*d)) ||| acc) 0)
    primes.testBit i = true ↔ i.Prime := by
  intro ds primes
  unfold primes
  rw [complement_bit _ _ hi, Nat.testBit_or, Bool.or_eq_true,
      bit_union ds (fun d => m d <<< (2*d)), show (3 : ℕ) = 2^2-1 by rfl,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro hn
    have hlo : 2 ≤ i := by omega
    by_contra hnp
    let d := i.minFac
    have hd : 2 ≤ d := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hs : d^2 ≤ i := Nat.minFac_sq_le_self (by omega) hnp
    have hu : d < 448 := by nlinarith
    have ht : 2*d ≤ i := by nlinarith
    apply hn
    right
    refine ⟨d, by simp [ds, hd, hu], ?_⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        hm d hd hu _ (by omega)]
    exact ⟨ht, Nat.dvd_sub (Nat.minFac_dvd i) (dvd_mul_left d 2)⟩
  · rintro hp (hlt | ⟨d, hd, hit⟩)
    · exact (not_lt.mpr hp.two_le) hlt
    · have hds : d < 448 ∧ 2 ≤ d := by simpa [ds] using hd
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          hm d hds.2 hds.1 _ (by omega)] at hit
      have hv := (Nat.dvd_sub_iff_left hit.1 (dvd_mul_left d 2)).mp hit.2
      exact Nat.not_prime_of_dvd_of_lt hv hds.2 (by omega) hp

private theorem isolated_bits (primes : ℕ)
    (hp : ∀ i, i < 200003 → (primes.testBit i = true ↔ i.Prime))
    (i : ℕ) (hi : i ≤ 200000) :
    (primes &&& ((2 ^ 200003 - 1) ^^^ ((primes <<< 2) ||| (primes >>> 2)))).testBit i = true ↔
      IsIsolated i := by
  rw [Nat.testBit_and, Bool.and_eq_true, hp i (by omega), complement_bit _ _ (by omega),
    Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq, hp (i-2) (by omega), hp (2+i) (by omega), Nat.add_comm 2 i]
  by_cases h : i.Prime
  · simp [IsIsolated, h, h.two_le]
  · simp [IsIsolated, h]

private theorem coverage (iso : ℕ)
    (hs : ∀ i, i ≤ 200000 → (iso.testBit i = true ↔ IsIsolated i))
    (n : ℕ) (hn : n ≤ 200000)
    (hc : ((List.range 1742).foldr
      (fun p acc => if iso.testBit p then (iso <<< p) ||| acc else acc) 0).testBit n = true) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  have eq : ∀ (p acc : ℕ), (if iso.testBit p then (iso <<< p) ||| acc else acc) =
      (if iso.testBit p then iso <<< p else 0) ||| acc := by
    intro p acc
    split <;> simp
  simp only [eq] at hc
  rw [bit_union _ (fun p => if iso.testBit p then iso <<< p else 0)] at hc
  obtain ⟨p, _, hp⟩ := hc
  by_cases hb : iso.testBit p = true
  · rw [if_pos hb, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨p, n-p, (hs p (by omega)).mp hb, (hs (n-p) (by omega)).mp hp.2, by omega⟩
  · simp [hb] at hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem sieve_certificate :
  let ds := (List.range 448).filter (fun d => decide (2 ≤ d))
  let m : ℕ → ℕ := fun d : ℕ => (2 ^ (d * (200003 / d + 1)) - 1) / (2 ^ d - 1)
  let cap : ℕ := 2 ^ 200003 - 1
  let primes := cap ^^^ (3 ||| ds.foldr (fun d acc => (m d <<< (2*d)) ||| acc) 0)
  let iso := primes &&& (cap ^^^ ((primes <<< 2) ||| (primes >>> 2)))
  let cover := (List.range 1742).foldr
    (fun p acc => if iso.testBit p then (iso <<< p) ||| acc else acc) 0
  let evens := m 2 &&& (2 ^ 200001 - 1)
  (ds.all (fun d => (m d &&& cap) == ((1 ||| (m d <<< d)) &&& cap))) = true ∧
    evens = evens &&& ((2 ^ 629 - 1) ||| cover) := by
  decide +kernel

private theorem cover_bit (evens cover n k : ℕ)
    (check : evens = evens &&& ((2 ^ k - 1) ||| cover))
    (hv : evens.testBit n = true) (lo : k ≤ n) :
    cover.testBit n = true := by
  have hc := congrArg (fun x : ℕ => x.testBit n) check
  change evens.testBit n = (evens &&& ((2 ^ k - 1) ||| cover)).testBit n at hc
  rw [hv, Nat.testBit_and, hv, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_false (show ¬ n < k by omega), Bool.true_and, Bool.false_or] at hc
  exact hc.symm

private theorem finite_range (n : ℕ) (lo : 628 < n) (hi : n ≤ 200000) (he : Even n) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  let ds := (List.range 448).filter (fun d => decide (2 ≤ d))
  let m : ℕ → ℕ := fun d : ℕ => (2 ^ (d * (200003 / d + 1)) - 1) / (2 ^ d - 1)
  let cap : ℕ := 2 ^ 200003 - 1
  let primes := cap ^^^ (3 ||| ds.foldr (fun d acc => (m d <<< (2*d)) ||| acc) 0)
  let iso := primes &&& (cap ^^^ ((primes <<< 2) ||| (primes >>> 2)))
  let cover := (List.range 1742).foldr
    (fun p acc => if iso.testBit p then (iso <<< p) ||| acc else acc) 0
  let evens := m 2 &&& (2 ^ 200001 - 1)
  have check :
      (ds.all (fun d => (m d &&& cap) == ((1 ||| (m d <<< d)) &&& cap))) = true ∧
        evens = evens &&& ((2 ^ 629 - 1) ||| cover) := sieve_certificate
  have hm := multiple_bits m check.1
  have hp : ∀ i, i < 200003 → (primes.testBit i = true ↔ i.Prime) := prime_bits m hm
  have hv : evens.testBit n = true := by
    unfold evens
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨(hm 2 (by decide) (by decide) n (by omega)).mpr (even_iff_two_dvd.mp he), by omega⟩
  exact coverage iso (isolated_bits primes hp) n hi (cover_bit evens cover n 629 check.2 hv lo)

/- If isolation fails for every representation, each left summand is
either spoiled itself or the reflection of a spoiled left summand. -/
private theorem reflect_count (n : ℕ)
    (h : ¬ ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n) :
    let G := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)
    let B := G.filter (fun p => (p-2).Prime ∨ (p+2).Prime)
    G.card ≤ 2 * B.card := by
  intro G B
  have sub : G ⊆ B ∪ B.image (fun p => n-p) := by
    intro p hp
    obtain ⟨hle, hpr, hqr⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range.mp hle
    have eq : n - (n-p) = p := by omega
    by_cases bad : (p-2).Prime ∨ (p+2).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, bad⟩)
    have hq : (n-p-2).Prime ∨ (n-p+2).Prime := by
      by_contra hb
      exact h ⟨p, n-p, ⟨hpr, not_or.mp bad⟩, ⟨hqr, not_or.mp hb⟩, by omega⟩
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-p, ?_, eq⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqr, ?_⟩, hq⟩
    rwa [eq]
  calc
    G.card ≤ (B ∪ B.image (fun p => n-p)).card := Finset.card_le_card sub
    _ ≤ B.card + (B.image (fun p => n-p)).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * B.card := (two_mul _).symm

/-- A quantitative binary Goldbach lower bound, counting ordered pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 < n → Even n →
    let G := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)
    let L := Real.log n
    let V := (n : ℝ) / L^2 * (1 + 2 / L) *
      ∏ p ∈ n.primeFactors.erase 2, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    5 / 4 * V ≤ (G.card : ℝ)

/-- Upper bound for the union of the two one-sided prime triple patterns. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n → Even n →
    let G := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)
    let B := G.filter (fun p => (p-2).Prime ∨ (p+2).Prime)
    let L := Real.log n
    let V := (n : ℝ) / L^2 * (1 + 2 / L) *
      ∏ p ∈ n.primeFactors.erase 2, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    2 * (B.card : ℝ) < 5 / 4 * V

theorem main : H1 → H2 → OMA.R_oeis_a398551_R1.H2 := by
  intro lower upper n hn he
  by_cases small : n ≤ 200000
  · exact finite_range n hn small he
  have big := Nat.lt_of_not_ge small
  have gap := lt_of_lt_of_le (upper n big he) (lower n big he)
  by_contra h
  apply (not_le_of_gt gap)
  exact_mod_cast reflect_count n h

end OMA.R_oeis_a398551_R1_H2_R3
