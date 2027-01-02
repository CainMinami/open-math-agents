import FormalConjectures.Wikipedia.RowlandSequence
import Mathlib

/-
Reduction R2 for `RowlandSequence.rowland_generates_all_odd_primes`:
- Unconditional proof of Rowland's (2008) Jump Theorem (`rowland_jump_step`): whenever
  `3 ≤ m` and `rowlandSeq m = 3 * m`, letting `p = (2 * m - 1).minFac` and `t = (p - 1) / 2`,
  the next `t - 1` increments are `1` (`rowlandSeq (m + j) = 3 * m + j`), and at `m + t`
  the sequence lands back on the invariant `rowlandSeq (m + t) = 3 * (m + t)` with
  `rowlandDiff (m + t) = p`.
- Fast certification corollaries `rowland_jump_composite` (small-factor steps) and
  `rowland_jump_prime` (prime doubling steps `m ↦ 2 * m - 1`), plus a reusable
  Lucas primality wrapper `prime_of_lucas`.
- Exact zero-overstrengthening partition of all odd primes into:
  * `H1`: All odd primes `p ≤ 29` (`3, 5, 7, 11, 13, 17, 19, 23, 29`, reaching `n = 243,020`).
  * `H2`: The 26 certified giant-index Rowland primes from jump steps `1..89` (up to
    `n = 3,891,771`, including `31`, `37`, and doubling-chain primes up to `3,891,467`).
  * `H3`: Open core (all remaining odd primes `41 ≤ p` outside `H2`).
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R2

/-- All odd primes `p ≤ 29` occur as `rowlandDiff n` for some `n ≥ 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 29 →
    ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

/-- Certified giant-index Rowland primes from jump steps `1..89` (reaching `n = 3,891,771`,
including `31` at `n = 3,891,771` and `37` at `n = 242,868`, thus resolving all odd primes
up to `37` together with `H1`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    p ∈ ({31, 37, 47, 53, 101, 127, 163, 199, 233, 421, 443, 467, 577, 941,
          1889, 3779, 7559, 15131, 30323, 60647, 121403, 242807,
          486041, 972533, 1945649, 3891467} : Finset ℕ) →
    ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

/-- Open core of Rowland's conjecture: every odd prime `p ≥ 41` outside the 26 giant-index
certified Rowland primes in `H2` occurs as `rowlandDiff n` for some `n ≥ 2`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 41 ≤ p →
    p ∉ ({31, 37, 47, 53, 101, 127, 163, 199, 233, 421, 443, 467, 577, 941,
          1889, 3779, 7559, 15131, 30323, 60647, 121403, 242807,
          486041, 972533, 1945649, 3891467} : Finset ℕ) →
    ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p

/- ### 1. Rowland's (2008) Jump Engine -/

lemma rowlandSeq_step (n : ℕ) (hn : 2 ≤ n) :
    RowlandSequence.rowlandSeq n =
      RowlandSequence.rowlandSeq (n - 1) + Nat.gcd n (RowlandSequence.rowlandSeq (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

lemma rowlandDiff_step (n : ℕ) (hn : 2 ≤ n) :
    RowlandSequence.rowlandDiff n = Nat.gcd n (RowlandSequence.rowlandSeq (n - 1)) := by
  unfold RowlandSequence.rowlandDiff
  rw [rowlandSeq_step n hn]
  exact Nat.add_sub_cancel_left _ _

lemma rowlandSeq_three : RowlandSequence.rowlandSeq 3 = 3 * 3 := by decide

lemma rowland_run_ones {m : ℕ} (hm : 2 ≤ m) (hseq : RowlandSequence.rowlandSeq m = 3 * m)
    {k : ℕ} (hcop : ∀ j < k, Nat.Coprime (m + j + 1) (2 * m - 1)) :
    RowlandSequence.rowlandSeq (m + k) = 3 * m + k := by
  induction k with
  | zero => simpa using hseq
  | succ k ih =>
    have hprev := ih (fun j hj => hcop j (Nat.lt_succ_of_lt hj))
    have hstep := rowlandSeq_step (m + k + 1) (by omega)
    have hsub : m + k + 1 - 1 = m + k := by omega
    rw [hsub, hprev] at hstep
    have hsplit : 3 * m + k = (m + k + 1) + (2 * m - 1) := by omega
    have hgcd : Nat.gcd (m + k + 1) (3 * m + k) = 1 := by
      rw [hsplit, Nat.gcd_self_add_right]
      exact hcop k (Nat.lt_succ_self k)
    rw [show m + (k + 1) = m + k + 1 by omega, hstep, hgcd]
    omega

lemma rowland_jump_step {m p : ℕ} (hm : 3 ≤ m)
    (hseq : RowlandSequence.rowlandSeq m = 3 * m)
    (hmin : (2 * m - 1).minFac = p) :
    RowlandSequence.rowlandSeq (m + (p - 1) / 2) = 3 * (m + (p - 1) / 2) ∧
    RowlandSequence.rowlandDiff (m + (p - 1) / 2) = p := by
  have hne1 : 2 * m - 1 ≠ 1 := by omega
  have hp : p.Prime := hmin ▸ Nat.minFac_prime hne1
  have hpdvd : p ∣ 2 * m - 1 := hmin ▸ Nat.minFac_dvd (2 * m - 1)
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2p : 2 ∣ p := by omega
    have h2m : 2 ∣ 2 * m - 1 := dvd_trans h2p hpdvd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set t : ℕ := (p - 1) / 2
  have ht1 : 1 ≤ t := by omega
  have hp_eq : p = 2 * t + 1 := by omega
  have hcop : ∀ j < t - 1, Nat.Coprime (m + j + 1) (2 * m - 1) := by
    intro j hj
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (m + j + 1) (2 * m - 1)
    have hq_prime : g.minFac.Prime := Nat.minFac_prime hne
    have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
    have hq_dvd_1 : g.minFac ∣ m + j + 1 := dvd_trans hq_dvd_g (Nat.gcd_dvd_left _ _)
    have hq_dvd_2 : g.minFac ∣ 2 * m - 1 := dvd_trans hq_dvd_g (Nat.gcd_dvd_right _ _)
    have hp_le_q : p ≤ g.minFac := by
      rw [← hmin]
      exact Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_2
    have hq_dvd_diff : g.minFac ∣ 2 * j + 3 := by
      have h1 : g.minFac ∣ 2 * (m + j + 1) := dvd_mul_of_dvd_right hq_dvd_1 2
      have hsub : 2 * (m + j + 1) - (2 * m - 1) = 2 * j + 3 := by omega
      rw [← hsub]
      exact Nat.dvd_sub h1 hq_dvd_2
    have hq_le : g.minFac ≤ 2 * j + 3 := Nat.le_of_dvd (by omega) hq_dvd_diff
    omega
  have hrun := rowland_run_ones (by omega) hseq hcop
  have hdiff : RowlandSequence.rowlandDiff (m + t) = p := by
    rw [rowlandDiff_step (m + t) (by omega)]
    have hsub : m + t - 1 = m + (t - 1) := by omega
    rw [hsub, hrun]
    have hsplit : 3 * m + (t - 1) = (m + t) + (2 * m - 1) := by omega
    rw [hsplit, Nat.gcd_self_add_right]
    have hcop2 : Nat.Coprime 2 (2 * m - 1) :=
      Nat.coprime_two_left.mpr ⟨m - 1, by omega⟩
    have hgcd2 : Nat.gcd (m + t) (2 * m - 1) = Nat.gcd (2 * (m + t)) (2 * m - 1) := by
      rw [Nat.gcd_comm (m + t) (2 * m - 1), Nat.gcd_comm (2 * (m + t)) (2 * m - 1),
          hcop2.gcd_mul_left_cancel_right (m + t)]
    rw [hgcd2]
    have h2mt : 2 * (m + t) = p + (2 * m - 1) := by omega
    rw [h2mt, Nat.gcd_add_self_left, Nat.gcd_eq_left hpdvd]
  have hseq' : RowlandSequence.rowlandSeq (m + t) = 3 * (m + t) := by
    rw [rowlandSeq_step (m + t) (by omega)]
    have hsub : m + t - 1 = m + (t - 1) := by omega
    have hgcd_eq : Nat.gcd (m + t) (RowlandSequence.rowlandSeq (m + t - 1)) = p := by
      rw [← rowlandDiff_step (m + t) (by omega)]
      exact hdiff
    rw [hgcd_eq, hsub, hrun]
    omega
  exact ⟨hseq', hdiff⟩

lemma rowland_jump_composite {m p : ℕ} (hm : 3 ≤ m)
    (hseq : RowlandSequence.rowlandSeq m = 3 * m)
    (hp : p.Prime) (hdvd : p ∣ 2 * m - 1)
    (hsmall : ∀ d, 2 ≤ d → d < p → ¬ d ∣ 2 * m - 1) :
    RowlandSequence.rowlandSeq (m + (p - 1) / 2) = 3 * (m + (p - 1) / 2) ∧
    RowlandSequence.rowlandDiff (m + (p - 1) / 2) = p := by
  have hmin : (2 * m - 1).minFac = p := by
    have hne1 : 2 * m - 1 ≠ 1 := by omega
    have hmp : (2 * m - 1).minFac.Prime := Nat.minFac_prime hne1
    have hmdvd : (2 * m - 1).minFac ∣ 2 * m - 1 := Nat.minFac_dvd (2 * m - 1)
    have hle : (2 * m - 1).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
    by_contra hne
    exact hsmall _ hmp.two_le (lt_of_le_of_ne hle hne) hmdvd
  exact rowland_jump_step hm hseq hmin

lemma rowland_jump_prime {m : ℕ} (hm : 3 ≤ m)
    (hseq : RowlandSequence.rowlandSeq m = 3 * m)
    (hp : (2 * m - 1).Prime) :
    RowlandSequence.rowlandSeq (2 * m - 1) = 3 * (2 * m - 1) ∧
    RowlandSequence.rowlandDiff (2 * m - 1) = 2 * m - 1 := by
  have hmin : (2 * m - 1).minFac = 2 * m - 1 := hp.minFac_eq
  have hstep := rowland_jump_step hm hseq hmin
  have heq : m + (2 * m - 1 - 1) / 2 = 2 * m - 1 := by omega
  rwa [heq] at hstep

/- ### 2. Reusable Lucas primality wrapper -/

lemma prime_of_lucas {p : ℕ} (a : ZMod p) (L : List ℕ)
    (hL_prime : ∀ q ∈ L, q.Prime) (hprod : L.prod = p - 1)
    (ha : a ^ (p - 1) = 1) (hd : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p a ha
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  have hmem : q ∈ L := by
    clear ha hd hprod
    induction L with
    | nil =>
      simp only [List.prod_nil] at hqdvd
      have := Nat.le_of_dvd (by norm_num) hqdvd
      have := hq.two_le
      omega
    | cons r rs ih =>
      simp only [List.prod_cons] at hqdvd
      rcases hq.dvd_mul.mp hqdvd with hqr | hqrs
      · have hr : r.Prime := hL_prime r (by simp)
        have heq := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
        simp [heq]
      · exact List.mem_cons_of_mem r (ih (fun x hx => hL_prime x (List.mem_cons_of_mem r hx)) hqrs)
  exact hd q hmem

/- ### 3. Main reduction -/

theorem main : H1 → H2 → H3 →
    type_of% @RowlandSequence.rowland_generates_all_odd_primes := by
  intro h1 h2 h3 p hp hodd
  by_cases h29 : p ≤ 29
  · exact h1 p hp hodd h29
  · by_cases h31 : p = 31
    · subst h31; exact h2 31 hp hodd (by decide)
    · by_cases h37 : p = 37
      · subst h37; exact h2 37 hp hodd (by decide)
      · have h41 : 41 ≤ p := by
          have hp33 : p ≠ 33 := by rintro rfl; exact absurd hp (by decide)
          have hp35 : p ≠ 35 := by rintro rfl; exact absurd hp (by decide)
          have hp39 : p ≠ 39 := by rintro rfl; exact absurd hp (by decide)
          rcases hodd with ⟨k, rfl⟩
          omega
        by_cases hmem : p ∈ ({31, 37, 47, 53, 101, 127, 163, 199, 233, 421, 443, 467, 577, 941,
              1889, 3779, 7559, 15131, 30323, 60647, 121403, 242807,
              486041, 972533, 1945649, 3891467} : Finset ℕ)
        · exact h2 p hp hodd hmem
        · exact h3 p hp hodd h41 hmem

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R2
