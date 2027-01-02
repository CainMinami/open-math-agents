import OMAReductions.R_Green59_green_59_R1_H2_R1_H2_R1_H1_R1

/-!
It suffices to write n as a sum of two positive y-smooth numbers: then every prime
factor q of a or b satisfies q ≤ y, so q^j ≤ y^j ≤ N.  From 800*n^2 ≤ y^5 and y ≤ 300
we get y^5 < 800*y^4, hence n < y^2.  With c = n / y and r = n % y (so c ≤ y, r < y):
if n < y take (1, n-1); if r ≥ 1 take (c*y, r); if r = 0, c ≥ 2 take ((c-1)*y, y);
if r = 0, c = 1 then n = y and 800*y^2 ≤ y^5 gives y ≥ 10, so (2, y-2) works.
-/

namespace AuxG59

private theorem pf_le {m y : ℕ} (hm : m ≤ y) {p : ℕ} (hp : p ∈ m.primeFactors) : p ≤ y :=
  (Nat.le_of_mem_primeFactors hp).trans hm

private theorem pf_mul_le {c m y : ℕ} (hc : c ≤ y) (hm : m ≤ y) (hc0 : c ≠ 0) (hm0 : m ≠ 0)
    {p : ℕ} (hp : p ∈ (c * m).primeFactors) : p ≤ y := by
  rw [Nat.primeFactors_mul hc0 hm0] at hp
  rcases Finset.mem_union.mp hp with h' | h'
  · exact pf_le hc h'
  · exact pf_le hm h'

private theorem pf_one_le (y p : ℕ) (hp : p ∈ (1 : ℕ).primeFactors) : p ≤ y := by
  rw [Nat.primeFactors_one] at hp
  exact absurd hp (Finset.notMem_empty p)

theorem solve {y j N n : ℕ} (hy300 : y ≤ 300) (hy2 : 2 ≤ y) (hyj : y ^ j ≤ N) (hn2 : 2 ≤ n)
    (h800 : 800 * n ^ 2 ≤ y ^ 5) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      ∀ q : ℕ, q ∈ a.primeFactors ∨ q ∈ b.primeFactors → q ^ j ≤ N := by
  have hypos : 0 < y := by omega
  have hy4 : 0 < y ^ 4 := by positivity
  have hlt : y ^ 5 < 800 * y ^ 4 := by
    have e : y ^ 5 = y * y ^ 4 := by ring
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right (by omega : y < 800) hy4
  have hn2sq : n ^ 2 < y ^ 4 := by omega
  have hnlt : n < y ^ 2 := by
    by_contra! h
    have h3 := Nat.pow_le_pow_left h 2
    have e : (y ^ 2) ^ 2 = y ^ 4 := by ring
    rw [e] at h3
    omega
  have finish : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      (∀ p ∈ a.primeFactors, p ≤ y) → (∀ p ∈ b.primeFactors, p ≤ y) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
        ∀ q : ℕ, q ∈ a.primeFactors ∨ q ∈ b.primeFactors → q ^ j ≤ N := by
    intro a b ha hb hab sa sb
    refine ⟨a, b, ha, hb, hab, fun q hq => ?_⟩
    have hqle : q ≤ y := hq.elim (sa q) (sb q)
    exact (Nat.pow_le_pow_left hqle j).trans hyj
  by_cases hny : n < y
  · refine finish 1 (n - 1) (by omega) (by omega) (by omega) ?_ ?_
    · intro p hp
      exact pf_one_le y p hp
    · intro p hp
      exact pf_le (by omega : n - 1 ≤ y) hp
  · push_neg at hny
    have hdiv : n / y * y + n % y = n := Nat.div_add_mod' n y
    have hrlt : n % y < y := Nat.mod_lt n hypos
    have hclt : n / y < y := by
      rw [Nat.div_lt_iff_lt_mul hypos]
      calc n < y ^ 2 := hnlt
        _ = y * y := by ring
    have hcpos : 1 ≤ n / y := (Nat.le_div_iff_mul_le hypos).mpr (by rw [one_mul]; exact hny)
    by_cases hr : n % y = 0
    · by_cases hc : n / y = 1
      · have hny_eq : n = y := by
          have hh := hdiv
          rw [hr, hc, one_mul, add_zero] at hh
          omega
        have h800' : 800 * y ^ 2 ≤ y ^ 5 := by
          rw [hny_eq] at h800
          exact h800
        have hy3 : 800 ≤ y ^ 3 := by
          have hy2pos : 0 < y ^ 2 := by positivity
          have e1 : 800 * y ^ 2 = y ^ 2 * 800 := by ring
          have e2 : y ^ 5 = y ^ 2 * y ^ 3 := by ring
          rw [e1, e2] at h800'
          exact Nat.le_of_mul_le_mul_left h800' hy2pos
        have hy10 : 10 ≤ y := by
          by_contra! h
          have h3 := Nat.pow_le_pow_left (show y ≤ 9 by omega) 3
          norm_num at h3
          omega
        refine finish 2 (y - 2) (by omega) (by omega) (by omega) ?_ ?_
        · intro p hp
          exact (Nat.le_of_mem_primeFactors hp).trans hy2
        · intro p hp
          exact pf_le (by omega : y - 2 ≤ y) hp
      · have hc2 : 2 ≤ n / y := by omega
        refine finish ((n / y - 1) * y) y ?_ ?_ ?_ ?_ ?_
        · have h1 : 1 ≤ n / y - 1 := by omega
          exact Nat.mul_pos (by omega) hypos
        · exact hypos
        · have hcy : n / y * y = n := by
            have := hdiv
            rw [hr, add_zero] at this
            exact this
          have hstep : (n / y - 1) * y + y = ((n / y - 1) + 1) * y := by
            rw [Nat.add_mul, one_mul]
          rw [hstep, Nat.sub_add_cancel hcpos, hcy]
        · intro p hp
          exact pf_mul_le (by omega : n / y - 1 ≤ y) le_rfl (by omega) (by omega) hp
        · intro p hp
          exact pf_le le_rfl hp
    · have hr1 : 1 ≤ n % y := by omega
      refine finish (n / y * y) (n % y) ?_ ?_ ?_ ?_ ?_
      · exact Nat.mul_pos (by omega) hypos
      · omega
      · omega
      · intro p hp
        exact pf_mul_le (c := n / y) (m := y) (hc := by omega) (hm := le_rfl) (hc0 := by omega)
          (hm0 := by omega) hp
      · intro p hp
        exact pf_le (by omega : n % y ≤ y) hp

end AuxG59

theorem OMA.solution : OMA.R_Green59_green_59_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro y j N n hy300 hy2 hyj hn2 h800
  exact AuxG59.solve hy300 hy2 hyj hn2 h800
