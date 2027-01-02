import FormalConjectures.Wikipedia.SumOfThreeCubes

/-
Reduction SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3 of the Sum of Three Cubes
conjecture (Mordell / Heath-Brown).

This reduction proves unconditionally in `main`:
1. Necessity (`→`): every integer cube is congruent to `0, 1, 8 (mod 9)`, so a sum of three
   cubes is never congruent to `4` or `5 (mod 9)`.
2. Negation symmetry (`IsSumOfThreeCubes (-n) ↔ IsSumOfThreeCubes n`), reducing sufficiency
   to `n : ℕ` with `n % 9 ≠ 4 ∧ n % 9 ≠ 5`.
3. Cube-scaling invariance (`IsSumOfThreeCubes m → IsSumOfThreeCubes (k ^ 3 * m)`),
   3-coprime cube-factor stripping (preserving admissibility mod 9), and admissible 27-factor
   stripping, reducing unconditionally to a positive core `c : ℕ` with no 3-coprime cube
   factor `d ^ 3 ∣ c` (`d ≥ 2`) and no admissible `27 ∣ c` factor.

It then splits the remaining admissible cores into three zero-over-strengthening subgoals
using only public Core/Mathlib/`SumOfThreeCubes` symbols:
- `H1` (proved in `R3.H1`): complete resolution of all 78 admissible integers `0 ≤ n ≤ 100`
  (including the celebrated cases `30, 33, 39, 42, 51, 52, 74, 75, 84, 87`).
- `H2` (proved in `R3.H2`): five infinite classical algebraic families (`a ^ 3 + b ^ 3`,
  `3 * u * v * (u + v)`, `a ^ 3 + 6 * a * b ^ 2`, `2 * a ^ 3 + 6 * a * b ^ 2 ± 1`,
  `9 * t ^ 3 ± 1`, and `3 * t ^ 2 + 3 * t + 2 / 9`).
- `H3` (open core): admissible reduced integers `n > 100` outside those families.
-/

namespace OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3

open SumOfThreeCubes

private lemma isSumOfThreeCubes_neg {n : ℤ} (h : IsSumOfThreeCubes n) :
    IsSumOfThreeCubes (-n) := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨-x, -y, -z, by ring⟩

private lemma isSumOfThreeCubes_mul_cube (k : ℤ) {m : ℤ} (h : IsSumOfThreeCubes m) :
    IsSumOfThreeCubes (k ^ 3 * m) := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨k * x, k * y, k * z, by ring⟩

private lemma mod9_preserved_of_not_dvd_three {d m : ℕ} (hd3 : ¬ 3 ∣ d)
    (h4 : (d ^ 3 * m) % 9 ≠ 4) (h5 : (d ^ 3 * m) % 9 ≠ 5) :
    m % 9 ≠ 4 ∧ m % 9 ≠ 5 := by
  have htable : ∀ r s : Fin 9, r.val % 3 ≠ 0 →
      (r.val ^ 3 * s.val) % 9 ≠ 4 → (r.val ^ 3 * s.val) % 9 ≠ 5 →
      s.val ≠ 4 ∧ s.val ≠ 5 := by decide
  have heq : (d ^ 3 * m) % 9 = ((d % 9) ^ 3 * (m % 9)) % 9 :=
    (((Nat.mod_modEq d 9).pow 3).mul (Nat.mod_modEq m 9)).symm
  have hd3' : (d % 9) % 3 ≠ 0 := by omega
  have hres := htable ⟨d % 9, Nat.mod_lt _ (by decide)⟩ ⟨m % 9, Nat.mod_lt _ (by decide)⟩
    hd3' (heq ▸ h4) (heq ▸ h5)
  exact hres

private lemma extract_reduced_core (n : ℕ) (hn : 0 < n) (h4 : n % 9 ≠ 4) (h5 : n % 9 ≠ 5) :
    ∃ a c : ℕ, 0 < c ∧ n = a ^ 3 * c ∧ c % 9 ≠ 4 ∧ c % 9 ≠ 5 ∧
      (∀ d : ℕ, 2 ≤ d → ¬ 3 ∣ d → ¬ d ^ 3 ∣ c) ∧
      ¬ (27 ∣ c ∧ (c / 27) % 9 ≠ 4 ∧ (c / 27) % 9 ≠ 5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hcop : ∀ d : ℕ, 2 ≤ d → ¬ 3 ∣ d → ¬ d ^ 3 ∣ n
    · by_cases h27 : 27 ∣ n ∧ (n / 27) % 9 ≠ 4 ∧ (n / 27) % 9 ≠ 5
      · rcases h27 with ⟨hdvd, hm4, hm5⟩
        obtain ⟨m, rfl⟩ := hdvd
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this
          omega
        have hm_lt : m < 27 * m := by omega
        have hdiv : 27 * m / 27 = m := Nat.mul_div_cancel_left m (by decide)
        rw [hdiv] at hm4 hm5
        obtain ⟨a, c, hc_pos, hmeq, hc4, hc5, hccop, hc27⟩ := ih m hm_lt hm_pos hm4 hm5
        refine ⟨3 * a, c, hc_pos, ?_, hc4, hc5, hccop, hc27⟩
        rw [hmeq]
        ring
      · exact ⟨1, n, hn, by simp, h4, h5, hcop, h27⟩
    · push Not at hcop
      obtain ⟨d, hd2, hd3, hdvd⟩ := hcop
      obtain ⟨m, rfl⟩ := hdvd
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        simp at hn
      have hd3_gt1 : 1 < d ^ 3 := one_lt_pow₀ (by omega) (by decide)
      have hm_lt : m < d ^ 3 * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hd3_gt1 hm_pos
      have ⟨hm4, hm5⟩ := mod9_preserved_of_not_dvd_three hd3 h4 h5
      obtain ⟨a, c, hc_pos, hmeq, hc4, hc5, hccop, hc27⟩ := ih m hm_lt hm_pos hm4 hm5
      refine ⟨d * a, c, hc_pos, ?_, hc4, hc5, hccop, hc27⟩
      rw [hmeq]
      ring

/-- H1: Every admissible integer `0 ≤ n ≤ 100` (`n % 9 ≠ 4, 5`) is a sum of three integer cubes. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 → n % 9 ≠ 4 → n % 9 ≠ 5 →
    SumOfThreeCubes.IsSumOfThreeCubes (n : ℤ)

/-- H2: Classical infinite algebraic families of sums of three integer cubes. -/
def H2 : Prop :=
  ∀ n : ℕ,
    ((∃ a b : ℤ, (n : ℤ) = a ^ 3 + b ^ 3) ∨
     (∃ u v : ℤ, (n : ℤ) = 3 * u * v * (u + v)) ∨
     (∃ a b : ℤ, (n : ℤ) = a ^ 3 + 6 * a * b ^ 2) ∨
     (∃ a b : ℤ, (n : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 + 1 ∨
       (n : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 - 1) ∨
     (∃ t : ℤ, (n : ℤ) = 9 * t ^ 3 + 1 ∨ (n : ℤ) = 9 * t ^ 3 - 1 ∨
       (n : ℤ) = 3 * t ^ 2 + 3 * t + 2 ∨ (n : ℤ) = 3 * t ^ 2 + 3 * t + 9)) →
    SumOfThreeCubes.IsSumOfThreeCubes (n : ℤ)

/-- H3: Open core of the Sum of Three Cubes conjecture:
admissible reduced integers `n > 100` with no 3-coprime cube factor, no admissible 27-factor,
and outside the classical algebraic families. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → n % 9 ≠ 4 → n % 9 ≠ 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ 3 ∣ d → ¬ d ^ 3 ∣ n) →
    ¬ (27 ∣ n ∧ (n / 27) % 9 ≠ 4 ∧ (n / 27) % 9 ≠ 5) →
    (¬ ∃ a b : ℤ, (n : ℤ) = a ^ 3 + b ^ 3) →
    (¬ ∃ u v : ℤ, (n : ℤ) = 3 * u * v * (u + v)) →
    (¬ ∃ a b : ℤ, (n : ℤ) = a ^ 3 + 6 * a * b ^ 2) →
    (¬ ∃ a b : ℤ, (n : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 + 1 ∨
      (n : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 - 1) →
    (¬ ∃ t : ℤ, (n : ℤ) = 9 * t ^ 3 + 1 ∨ (n : ℤ) = 9 * t ^ 3 - 1 ∨
      (n : ℤ) = 3 * t ^ 2 + 3 * t + 2 ∨ (n : ℤ) = 3 * t ^ 2 + 3 * t + 9) →
    SumOfThreeCubes.IsSumOfThreeCubes (n : ℤ)

theorem main : H1 → H2 → H3 → type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 := by
  intro h1 h2 h3 n
  have nat_case : ∀ k : ℕ, k % 9 ≠ 4 → k % 9 ≠ 5 → IsSumOfThreeCubes (k : ℤ) := by
    intro k hk4 hk5
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, 0, by norm_num⟩
    · obtain ⟨a, c, _, heq, hc4, hc5, hcop, h27⟩ := extract_reduced_core k hk hk4 hk5
      have hc_sum : IsSumOfThreeCubes (c : ℤ) := by
        by_cases hle : c ≤ 100
        · exact h1 c hle hc4 hc5
        · by_cases hf1 : ∃ a b : ℤ, (c : ℤ) = a ^ 3 + b ^ 3
          · exact h2 c (Or.inl hf1)
          · by_cases hf2 : ∃ u v : ℤ, (c : ℤ) = 3 * u * v * (u + v)
            · exact h2 c (Or.inr (Or.inl hf2))
            · by_cases hf3 : ∃ a b : ℤ, (c : ℤ) = a ^ 3 + 6 * a * b ^ 2
              · exact h2 c (Or.inr (Or.inr (Or.inl hf3)))
              · by_cases hf4 : ∃ a b : ℤ, (c : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 + 1 ∨
                    (c : ℤ) = 2 * a ^ 3 + 6 * a * b ^ 2 - 1
                · exact h2 c (Or.inr (Or.inr (Or.inr (Or.inl hf4))))
                · by_cases hf5 : ∃ t : ℤ, (c : ℤ) = 9 * t ^ 3 + 1 ∨
                      (c : ℤ) = 9 * t ^ 3 - 1 ∨
                      (c : ℤ) = 3 * t ^ 2 + 3 * t + 2 ∨
                      (c : ℤ) = 3 * t ^ 2 + 3 * t + 9
                  · exact h2 c (Or.inr (Or.inr (Or.inr (Or.inr hf5))))
                  · exact h3 c (by omega) hc4 hc5 hcop h27 hf1 hf2 hf3 hf4 hf5
      have hcast : (k : ℤ) = (a : ℤ) ^ 3 * (c : ℤ) := by
        exact_mod_cast heq
      rw [hcast]
      exact isSumOfThreeCubes_mul_cube (a : ℤ) hc_sum
  constructor
  · exact SumOfThreeCubes.mod_9_of_isSumOfThreeCubes n
  · intro hn
    change ¬ (n % 9 = 4 % 9 ∨ n % 9 = 5 % 9) at hn
    cases n with
    | ofNat k =>
      change ¬ ((k : ℤ) % 9 = 4 ∨ (k : ℤ) % 9 = 5) at hn
      have hk4 : k % 9 ≠ 4 := by omega
      have hk5 : k % 9 ≠ 5 := by omega
      exact nat_case k hk4 hk5
    | negSucc k =>
      have hneg_eq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hneg_eq] at hn ⊢
      have hk4 : (k + 1) % 9 ≠ 4 := by omega
      have hk5 : (k + 1) % 9 ≠ 5 := by omega
      exact isSumOfThreeCubes_neg (nat_case (k + 1) hk4 hk5)

end OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3
