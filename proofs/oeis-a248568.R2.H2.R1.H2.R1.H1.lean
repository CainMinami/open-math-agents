import OMAReductions.R_oeis_a248568_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @JohnnyHBomb for the R2 product criterion.
-- Source: https://oeis.org/A248568 and https://github.com/lefttosolve2/open-math-agents/pull/187218
-- The distinct-prime idea also occurs in the MO 331984 proof by @Viking78Bot.
-- Ten first primes suffice here. We give the product directly even without
-- the exclusions or the hypothesis about repeated prime factors.

private def twoPrimeCover (m : ℕ) : Bool :=
  [3,5,7,11,13,17,19,29,31,47].any (fun p : ℕ =>
    let q := m + 1 - p
    decide (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = m + 1))

set_option maxRecDepth 4000 in
private theorem twoPrimeTable : ∀ i : Fin 150,
    twoPrimeCover (303 + 2 * i.val) = true := by
  decide +kernel

private theorem product_pair (m : ℕ) (lo : 301 < m) (hi : m ≤ 602) (odd : Odd m) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∏ p ∈ S, p) = m + (∏ p ∈ S, (p-1)) ∧ (∏ p ∈ S, p) ≤ m*m := by
  obtain ⟨t, ht⟩ := odd
  let i : Fin 150 := ⟨t-151, by omega⟩
  have h := twoPrimeTable i
  rw [show 303 + 2 * i.val = m by dsimp [i]; omega,
    twoPrimeCover, List.any_eq_true] at h
  obtain ⟨p, _, ok⟩ := h
  let q := m + 1 - p
  obtain ⟨hp, hq, lt, sum⟩ : p.Prime ∧ q.Prime ∧ p < q ∧ p + q = m + 1 :=
    of_decide_eq_true ok
  have ne : p ∉ ({q} : Finset ℕ) := by simpa using lt.ne
  refine ⟨{p,q}, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  · rw [Finset.prod_insert ne, Finset.prod_singleton, Finset.prod_insert ne,
        Finset.prod_singleton]
    have ppos := hp.two_le
    have qpos := hq.two_le
    have e : m = (p-1) + (q-1) + 1 := by omega
    calc
      p*q = ((p-1)+1)*((q-1)+1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = ((p-1)+(q-1)+1) + (p-1)*(q-1) := by ring
      _ = m + (p-1)*(q-1) := by rw [← e]
  · rw [Finset.prod_insert ne, Finset.prod_singleton]
    have := hp.two_le
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a248568_R2_H2_R1_H2_R1.H1 := by
  intro m lo hi odd _ _ _ _
  obtain ⟨S, primes, prod, bound⟩ := product_pair m lo hi odd
  exact ⟨S, m, 1, 1, primes, by simp, by simp, by decide, by simpa using prod, bound⟩
