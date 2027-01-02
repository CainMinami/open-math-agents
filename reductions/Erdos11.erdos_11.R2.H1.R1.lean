import OMAReductions.R_Erdos11_erdos_11_R2

/-!
# Refinement of the `n ≡ 1 (mod 4)` class for Erdős Problem 11, split modulo 8

`Erdos11.erdos_11.R2.H1` asks that eventually every `n ≡ 1 (mod 4)` is a squarefree
number plus a power of two. Inside that residue class the next distinction is modulo 8:
`n ≡ 1 (mod 8)` or `n ≡ 5 (mod 8)`, two disjoint classes covering `n ≡ 1 (mod 4)`.

The two classes constrain the representation `n = k + 2^l` differently: for `l ≥ 3` the
squarefree part `k` must be congruent to `n` modulo 8 (odd), and the choice `l = 2` shifts
`k = n - 4` between the classes (1 ↔ 5 modulo 8). So the smallest power of two that can be
stripped without destroying squarefreeness behaves differently in the two classes.
-/

namespace OMA.R_Erdos11_erdos_11_R2_H1_R1

open Filter

/-- Eventually every `n ≡ 1 (mod 8)` is a squarefree number plus a power of two. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 1 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Eventually every `n ≡ 5 (mod 8)` is a squarefree number plus a power of two. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 8 = 5 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_R2.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2 h4
  have h : n % 8 = 1 ∨ n % 8 = 5 := by omega
  rcases h with h | h
  · exact hn1 h
  · exact hn2 h

end OMA.R_Erdos11_erdos_11_R2_H1_R1
