import FormalConjectures.ErdosProblems.«1142»

/-!
# Reduction for Erdős Problem 1142

We unconditionally prove the congruence obstruction: every `n > 7` satisfying `Erdos1142Prop n`
must satisfy `n % 6 = 3` (since `n - 2 > 5` prime forces `2 ∤ n` and `n % 3 ≠ 2`, while
`n - 4 > 3` prime forces `n % 3 ≠ 1`).
We decompose the infinitude conjecture into two stages:
* `H1`: infinitely many `n > 7` with `n % 6 = 3` whose first three shifts `n - 2, n - 4, n - 8` are prime,
* `H2`: upgrading `H1` to infinitely many `n > 7` with `n % 6 = 3` satisfying `Erdos1142Prop n`.
-/

namespace OMA.R_Erdos1142_erdos_1142_R3

private lemma mod_six_eq_three {n : ℕ} (hn : 7 < n) (h : Erdos1142.Erdos1142Prop n) :
    n % 6 = 3 := by
  have hp2 : (n - 2).Prime := h.2 1 (by omega) (by omega)
  have hp4 : (n - 4).Prime := h.2 2 (by omega) (by omega)
  have hodd : (n - 2) % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h2 | h1
    · omega
    · exact h1
  have hndvd3_2 : ¬ 3 ∣ (n - 2) := by
    intro hdvd
    rcases (Nat.dvd_prime hp2).mp hdvd with h1 | heq
    · omega
    · omega
  have hndvd3_4 : ¬ 3 ∣ (n - 4) := by
    intro hdvd
    rcases (Nat.dvd_prime hp4).mp hdvd with h1 | heq
    · omega
    · omega
  omega

def H1 : Prop :=
  Set.Infinite { n : ℕ | 7 < n ∧ n % 6 = 3 ∧ (n - 2).Prime ∧ (n - 4).Prime ∧ (n - 8).Prime }

def H2 : Prop :=
  (Set.Infinite { n : ℕ | 7 < n ∧ n % 6 = 3 ∧ (n - 2).Prime ∧ (n - 4).Prime ∧ (n - 8).Prime }) → Set.Infinite { n : ℕ | 7 < n ∧ n % 6 = 3 ∧ Erdos1142.Erdos1142Prop n }

theorem main : H1 → H2 → type_of% @Erdos1142.erdos_1142 := by
  intro h1 h2
  rw [Set.infinite_coe_iff]
  apply (h2 h1).mono
  intro n ⟨hn, _, hprop⟩
  have _ := mod_six_eq_three hn hprop
  exact hprop

end OMA.R_Erdos1142_erdos_1142_R3
