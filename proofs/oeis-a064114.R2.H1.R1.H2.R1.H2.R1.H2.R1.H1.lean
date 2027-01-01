import OMAReductions.R_oeis_a064114_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: Amiram Eldar (conjecture), @gblacher2 (statement), @yantisj2 (R2).
-- The quotient interval is also used in the preceding step by @charlesbreeze.
-- Source: https://oeis.org/A064114
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a04ff45544d3f2b38892fc82b22c9d5300d6236/proofs/oeis-a064114.R2.H1.R1.H2.R1.H2.R1.H1.lean

/-!
Pair unitary divisors with their complementary factors. This gives a square-root
cutoff for the computation of σ*, independent of the number of prime factors.
For 1200 < m ≤ 2400 we classify all admissible pairs (m,q) even when q is an
arbitrary coprime multiplier. The only pair is (1932,157), with excess 72.
-/

open Finset OMA.S_oeis_a064114

private def paired (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => paired m k +
      if m % k = 0 then
        if k < m / k then
          if Nat.gcd k (m / k) = 1 then k + m / k else 0
        else 0
      else 0

private lemma paired_sum (m k : ℕ) :
    paired m k = ∑ d ∈ range k, if d ∣ m then
      (if d < m / d then (if d.Coprime (m / d) then d + m / d else 0) else 0)
      else 0 := by
  induction k with
  | zero => simp [paired]
  | succ k ih =>
    rw [paired, ih, sum_range_succ]
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.coprime_iff_gcd_eq_one]

private lemma complement {m d : ℕ} (hm : 1 < m) (hd : d ∈ unitaryDivisors m) :
    m / d ∈ unitaryDivisors m ∧ m / (m / d) = d ∧ d ≠ m / d := by
  have pos : 0 < m := by omega
  obtain ⟨hdiv, hc⟩ := mem_filter.mp hd
  have mul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
  have hpos : 0 < m / d := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at mul
    omega
  refine ⟨OMA.R_oeis_a064114_R2.mem_unitary pos |>.mpr
    ⟨d, by rw [mul_comm, mul], Nat.Coprime.symm hc⟩, ?_, ?_⟩
  · exact Nat.div_eq_of_eq_mul_left hpos mul.symm
  · intro he
    change d.Coprime (m / d) at hc
    rw [← he] at hc mul
    have hd1 : d = 1 := by simpa [Nat.coprime_iff_gcd_eq_one] using hc
    rw [hd1, one_mul] at mul
    omega

private lemma paired_eq {m k : ℕ} (hm : 1 < m) (hk : m < k * k) :
    paired m k = usigma m := by
  let U := unitaryDivisors m
  let P := fun d : ℕ => d < m / d
  have hs : (U.filter P) =
      (((range k).filter (fun d => d ∣ m)).filter P).filter
        (fun d => d.Coprime (m / d)) := by
    ext d
    simp only [U, unitaryDivisors, mem_filter, Nat.mem_divisors, mem_range]
    constructor
    · rintro ⟨⟨⟨hd, _⟩, hc⟩, hlt⟩
      refine ⟨⟨⟨?_, hd⟩, hlt⟩, hc⟩
      change d < m / d at hlt
      by_contra! h
      exact (Nat.not_le_of_gt hk) ((Nat.mul_le_mul h (h.trans hlt.le)).trans
        (Nat.mul_div_cancel' hd).le)
    · rintro ⟨⟨⟨_, hd⟩, hlt⟩, hc⟩
      exact ⟨⟨⟨hd, by omega⟩, hc⟩, hlt⟩
  have hl : (∑ d ∈ U.filter P, m / d) = ∑ d ∈ U.filter (fun i => ¬ P i), d := by
    refine sum_bij (fun d _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨hu, hlt⟩ := mem_filter.mp hd
      obtain ⟨hv, he, _⟩ := complement hm hu
      refine mem_filter.mpr ⟨hv, ?_⟩
      change d < m / d at hlt
      change ¬ m / d < m / (m / d)
      omega
    · intro a ha b hb hab
      have ea := (complement hm (mem_filter.mp ha).1).2.1
      have eb := (complement hm (mem_filter.mp hb).1).2.1
      rw [hab] at ea
      exact ea.symm.trans eb
    · intro d hd
      obtain ⟨hu, hlt⟩ := mem_filter.mp hd
      obtain ⟨hv, he, hne⟩ := complement hm hu
      refine ⟨m / d, mem_filter.mpr ⟨hv, ?_⟩, he⟩
      change ¬ d < m / d at hlt
      change m / d < m / (m / d)
      omega
  change paired m k = ∑ d ∈ U, d
  rw [← sum_filter_add_sum_filter_not U P, ← hl, ← sum_add_distrib, hs,
    sum_filter, sum_filter, sum_filter, paired_sum]

-- The interval for q is (S/(D+1), (S-1)/D] with integer division.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private theorem screen (j : Fin 12) : ∀ i : Fin 100,
    let m := 1201 + 100 * j.val + i.val
    let S := paired m 49
    let D := 2 * m - S
    m % 10 = 0 ∨ D = 0 ∨ (S - 1) / D ≤ S / (D + 1) ∨
      (m = 1365 ∧ S = 2688) ∨ (m = 1932 ∧ S = 3840) := by
  fin_cases j <;> decide +kernel

private theorem classify (m q D e : ℕ) (lo : 1200 < m) (hi : m ≤ 2400)
    (hc : q.Coprime m) (ht : ¬ 10 ∣ q * m) (hd : 0 < D)
    (hs : usigma m + D = 2 * m) (he : 0 < e) (hq : usigma m = q * D + e)
    (hlt : e < q) : m = 1932 ∧ q = 157 ∧ e = 72 := by
  have h₁ : usigma m / (D + 1) < q := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < D + 1)).mpr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h₂ : q ≤ (usigma m - 1) / D :=
    (Nat.le_div_iff_mul_le hd).mpr (by omega)
  let j : Fin 12 := ⟨(m - 1201) / 100, by omega⟩
  let i : Fin 100 := ⟨(m - 1201) % 100, by omega⟩
  have h := screen j i
  dsimp only at h
  rw [show 1201 + 100 * j.val + i.val = m by dsimp [j, i]; omega,
    paired_eq (by omega : 1 < m) (by omega : m < 49 * 49),
    show 2 * m - usigma m = D by omega] at h
  rcases h with h | h | h | ⟨hm, hv⟩ | ⟨hm, hv⟩
  · exact (ht (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) q)).elim
  · omega
  · omega
  · have hD : D = 42 := by omega
    rw [hv, hD] at h₁ h₂
    have eq : q = 63 := by omega
    rw [hm, eq] at hc
    exact absurd hc (by decide)
  · have hD : D = 24 := by omega
    rw [hv, hD] at h₁ h₂ hq
    have low : 154 ≤ q := by omega
    have high : q ≤ 159 := by omega
    rw [hm] at hc ht
    have eq : q = 157 := by
      interval_cases q <;> first | rfl | exact absurd hc (by decide) | exact (ht (by decide)).elim
    exact ⟨hm, eq, by omega⟩

theorem OMA.solution : OMA.R_oeis_a064114_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p a q D e lo hi _ hp _ hqa hpm ht hd hs he hq hlt
  have hc : q.Coprime m := by
    rw [hqa]
    exact (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
  obtain ⟨rfl, rfl, rfl⟩ := classify m q D e lo hi hc ht hd hs he hq hlt
  refine ⟨{1, 3, 7, 12, 21, 28}, ?_, ?_⟩
  · intro d h
    simp only [mem_insert, mem_singleton] at h
    simp only [unitaryDivisors, mem_filter, Nat.mem_divisors]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
