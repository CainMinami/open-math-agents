import OMAReductions.R_oeis_a395565_R1_H1_R1
import Mathlib

open Finset Nat

noncomputable def nxt (q : ℕ) : ℕ := nth Nat.Prime (count Nat.Prime q + 1)

private lemma intGap {m : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    (m : ℝ) > y ↔ Nat.floor y + 1 ≤ m := by
  constructor
  · intro h
    by_contra hlt
    have hm : m ≤ Nat.floor y := by omega
    have : (m : ℝ) ≤ y := (Nat.cast_le.mpr hm).trans (Nat.floor_le hy)
    linarith
  · intro h
    have h1 : (Nat.floor y : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one y]

private lemma next_gt (q : ℕ) (hq : q.Prime) :
    q < nth Nat.Prime (count Nat.Prime q + 1) := by
  have hq' : nth Nat.Prime (count Nat.Prime q) = q := nth_count hq
  have hlt : count Nat.Prime q < count Nat.Prime q + 1 := Nat.lt_succ_self _
  simpa [hq'] using (nth_strictMono infinite_setOfPred_prime) hlt

private lemma next_le (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    nth Nat.Prime (count Nat.Prime q + 1) ≤ r := by
  have hc : count Nat.Prime q < count Nat.Prime r := count_strict_mono hq hqr
  rw [← nth_count hr]
  exact (nth_strictMono infinite_setOfPred_prime).monotone (by omega)

private lemma window (q : ℕ) (hq : q.Prime) :
    Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) = Nat.primeCounting q ↔
      q + ⌊2 * Real.log q⌋₊ < nth Nat.Prime (count Nat.Prime q + 1) := by
  let K := ⌊2 * Real.log q⌋₊
  let nxt := nth Nat.Prime (count Nat.Prime q + 1)
  change Nat.primeCounting (q + K) = Nat.primeCounting q ↔ q + K < nxt
  have hnxt : q < nxt := next_gt q hq
  have hprime : nxt.Prime := nth_mem_of_infinite infinite_setOfPred_prime (count Nat.Prime q + 1)
  constructor
  · intro hzero
    by_contra hle
    have hle' : nxt ≤ q + K := by omega
    have hcount : count Nat.Prime (q + 1) < count Nat.Prime (nxt + 1) := by
      have hprev : count Nat.Prime nxt = count Nat.Prime (q + 1) := by
        apply le_antisymm
        · refine le_of_not_gt ?_
          intro hlt
          obtain ⟨n, hn, hp⟩ := exists_of_count_lt_count hlt
          have hnq : q < n := by
            have := Set.mem_Ico.mp hn
            omega
          have hnn : n < nxt := by
            have := Set.mem_Ico.mp hn
            omega
          have := next_le q n hq hp hnq
          omega
        · exact count_monotone Nat.Prime (by omega)
      rw [← hprev]
      exact count_lt_count_succ_iff.mpr hprime
    have hpi : Nat.primeCounting q < Nat.primeCounting nxt := by
      unfold primeCounting primeCounting' at *
      exact hcount
    have hmono : Nat.primeCounting nxt ≤ Nat.primeCounting (q + K) :=
      monotone_primeCounting hle'
    omega
  · intro hbig
    apply le_antisymm
    · by_contra hlt
      have hlt' : Nat.primeCounting q < Nat.primeCounting (q + K) := by omega
      have hcount : count Nat.Prime (q + 1) < count Nat.Prime (q + K + 1) := by
        unfold primeCounting primeCounting' at hlt'
        exact hlt'
      obtain ⟨r, hr, hrp⟩ := exists_of_count_lt_count hcount
      have hqr : q < r := by
        have := Set.mem_Ico.mp hr
        omega
      have hrK : r ≤ q + K := by
        have := Set.mem_Ico.mp hr
        omega
      have := next_le q r hq hrp hqr
      omega
    · exact monotone_primeCounting (Nat.le_add_right _ _)

theorem OMA.solution : OMA.R_oeis_a395565_R1_H1_R1.H2 := by
  intro x
  let f (q : ℕ) := Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) - Nat.primeCounting q
  let L (p : ℕ) := nth Nat.Prime (count Nat.Prime p - 1)
  let A := ((range (x + 1)).filter Nat.Prime).filter fun q => f q = 0
  let B := (range (x + 1)).filter fun p =>
    p.Prime ∧ 3 ≤ p ∧ 2 * Real.log (L p) < (p : ℝ) - L p
  have hlog (q : ℕ) (hq : 2 ≤ q) : 0 ≤ 2 * Real.log (q : ℝ) := by
    have hpos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    positivity
  have hL (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
      L p < p ∧ (L p).Prime ∧ nxt (L p) = p := by
    have h2 : 2 < p := by omega
    have hc0 : 0 < count Nat.Prime p := by
      have : count Nat.Prime 2 < count Nat.Prime p := count_strict_mono prime_two h2
      have h2c : count Nat.Prime 2 = 0 := by decide
      omega
    have hp' : nth Nat.Prime (count Nat.Prime p) = p := nth_count hp
    have hlt : count Nat.Prime p - 1 < count Nat.Prime p := by omega
    have hprev : L p < p := by
      have : nth Nat.Prime (count Nat.Prime p - 1) < nth Nat.Prime (count Nat.Prime p) :=
        (nth_strictMono infinite_setOfPred_prime) hlt
      simpa [L, hp'] using this
    have hprime : (L p).Prime := nth_mem_of_infinite infinite_setOfPred_prime _
    have hnext : nxt (L p) = p := by
      unfold nxt
      rw [count_nth_of_infinite infinite_setOfPred_prime _]
      have : count Nat.Prime p - 1 + 1 = count Nat.Prime p := by omega
      rw [this, hp']
    exact ⟨hprev, hprime, hnext⟩
  have hzero (q : ℕ) (hq : q.Prime) :
      f q = 0 ↔ q + ⌊2 * Real.log q⌋₊ < nxt q := by
    have hiff := window q hq
    unfold f nxt
    constructor
    · intro h0
      have hle : Nat.primeCounting (q + ⌊2 * Real.log q⌋₊) ≤ Nat.primeCounting q :=
        Nat.sub_eq_zero_iff_le.mp h0
      have heq := le_antisymm hle (monotone_primeCounting (Nat.le_add_right _ _))
      exact hiff.mp heq
    · intro hlt
      have heq := hiff.mpr hlt
      simp [heq]
  have hinB (q : ℕ) (hqA : q ∈ A) (hx : nxt q ≤ x) : nxt q ∈ B := by
    obtain ⟨hqR, hq0⟩ := mem_filter.mp hqA
    obtain ⟨hqx, hq⟩ := mem_filter.mp hqR
    have hq2 : 2 ≤ q := hq.two_le
    have hnxt : q < nxt q := next_gt q hq
    have h3 : 3 ≤ nxt q := by omega
    have hprime : (nxt q).Prime := nth_mem_of_infinite infinite_setOfPred_prime _
    have hprev : L (nxt q) = q := by
      have hc : count Nat.Prime (nxt q) = count Nat.Prime q + 1 := by
        simpa [nxt] using count_nth_of_infinite infinite_setOfPred_prime (count Nat.Prime q + 1)
      unfold L
      rw [hc, Nat.add_sub_cancel, nth_count hq]
    have hgap : (nxt q : ℝ) - q > 2 * Real.log q := by
      have hwin := (hzero q hq).mp hq0
      have hy : 0 ≤ 2 * Real.log (q : ℝ) := hlog q hq2
      have hnat : ⌊2 * Real.log q⌋₊ + 1 ≤ nxt q - q := by
        unfold nxt at hwin ⊢
        omega
      have hreal : ((nxt q - q : ℕ) : ℝ) > 2 * Real.log q := (intGap hy).2 hnat
      rwa [Nat.cast_sub (by omega)] at hreal
    have hmem : nxt q ∈ range (x + 1) := mem_range.mpr (by omega)
    refine mem_filter.mpr ⟨hmem, hprime, h3, ?_⟩
    rw [hprev]
    exact hgap
  let S := A.filter fun q => nxt q ≤ x
  let R := A.filter fun q => x < nxt q
  have hSB : S.card ≤ B.card := by
    refine card_le_card_of_injOn nxt (fun q hq => hinB q (mem_filter.mp hq).1 (mem_filter.mp hq).2) ?_
    intro a ha b hb hab
    by_contra hne
    have haA := (mem_filter.mp ha).1
    have hbA := (mem_filter.mp hb).1
    have haP : a.Prime := ((mem_filter.mp (mem_filter.mp haA).1).2)
    have hbP : b.Prime := ((mem_filter.mp (mem_filter.mp hbA).1).2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := next_le a b haP hbP hlt
      have hgtb : b < nxt b := next_gt b hbP
      unfold nxt at hab hle hgtb
      omega
    · have hle := next_le b a hbP haP hgt
      have hgta : a < nxt a := next_gt a haP
      unfold nxt at hab hle hgta
      omega
  have hR : R.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hne
    have haA := (mem_filter.mp ha).1
    have hbA := (mem_filter.mp hb).1
    have haP : a.Prime := (mem_filter.mp (mem_filter.mp haA).1).2
    have hbP : b.Prime := (mem_filter.mp (mem_filter.mp hbA).1).2
    have hax : a < x + 1 := mem_range.mp (mem_filter.mp (mem_filter.mp haA).1).1
    have hbx : b < x + 1 := mem_range.mp (mem_filter.mp (mem_filter.mp hbA).1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := next_le a b haP hbP hlt
      have hbig := (mem_filter.mp ha).2
      unfold nxt at hle hbig
      omega
    · have hle := next_le b a hbP haP hgt
      have hbig := (mem_filter.mp hb).2
      unfold nxt at hle hbig
      omega
  have hun : S ∪ R = A := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with hqS | hqR
      · exact (mem_filter.mp hqS).1
      · exact (mem_filter.mp hqR).1
    · intro hq
      by_cases hle : nxt q ≤ x
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq, hle⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq, by omega⟩))
  have hdisj : Disjoint S R := by
    rw [disjoint_left]
    intro q hqS hqR
    have hle := (mem_filter.mp hqS).2
    have hgt := (mem_filter.mp hqR).2
    omega
  have hsplit : A.card = S.card + R.card := by
    rw [← hun, card_union_of_disjoint hdisj]
  have hAB : A.card ≤ B.card + 1 := by
    omega
  have hBA : B.card ≤ A.card := by
    refine card_le_card_of_injOn L (fun p hp => ?_) ?_
    · obtain ⟨hpR, hpP, h3, hgap⟩ := mem_filter.mp hp
      obtain ⟨hlt, hprime, hnext⟩ := hL p hpP h3
      have hq2 : 2 ≤ L p := hprime.two_le
      have hy : 0 ≤ 2 * Real.log (L p : ℝ) := hlog _ hq2
      have hsub : ((p - L p : ℕ) : ℝ) > 2 * Real.log (L p) := by
        rw [Nat.cast_sub (by omega)]
        exact hgap
      have hnat : ⌊2 * Real.log (L p)⌋₊ + 1 ≤ p - L p := (intGap hy).1 hsub
      have hwin : f (L p) = 0 := (hzero (L p) hprime).mpr (by
        have hle : ⌊2 * Real.log (L p)⌋₊ + 1 + L p ≤ p :=
          (Nat.le_sub_iff_add_le (show L p ≤ p by omega)).mp hnat
        have hltp : L p + ⌊2 * Real.log (L p)⌋₊ < p := by omega
        rw [hnext]
        exact hltp)
      have hmem : L p ∈ range (x + 1) := mem_range.mpr (hlt.trans (mem_range.mp hpR))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, hprime⟩, hwin⟩
    · intro a ha b hb hab
      obtain ⟨_, haP, ha3, _⟩ := mem_filter.mp ha
      obtain ⟨_, hbP, hb3, _⟩ := mem_filter.mp hb
      have haN := (hL a haP ha3).2.2
      have hbN := (hL b hbP hb3).2.2
      rw [← haN, ← hbN, hab]
  have hgoal : |((A.card : ℝ) - B.card)| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (B.card : ℝ) ≤ A.card + 1 := by exact_mod_cast (hBA.trans (Nat.le_succ _))
      linarith
    · have hA : (A.card : ℝ) ≤ B.card + 1 := by exact_mod_cast hAB
      linarith
  simpa [f, L, A, B] using hgoal
