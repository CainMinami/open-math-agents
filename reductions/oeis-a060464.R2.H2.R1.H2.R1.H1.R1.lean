import OMAReductions.R_oeis_a060464_R2_H2_R1_H2_R1

/-!
Split the band 374 < n ≤ 748 (n % 9 ∈ {1, 2, 7, 8}) of sums of three cubes.

H1 covers the 161 values of the band that have a representation with all coordinates of absolute value
at most 48969; it is closed by an explicit table checked by kernel evaluation.
H2 is the residue: the six values [439, 452, 478, 530, 542, 556]. None of them has a representation with
all three coordinates of absolute value at most 100000 (exhaustive search), but none of them is in the
list of n < 1000 with no known representation (114, 390, 627, 633, 732, 921, 975).
-/

namespace OMA.R_oeis_a060464_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 374 < n → n ≤ 748 → (n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) →
    n ∉ ([439, 452, 478, 530, 542, 556] : List ℕ) → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n ∈ ([439, 452, 478, 530, 542, 556] : List ℕ), ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi hmod
  by_cases hm : n ∈ ([439, 452, 478, 530, 542, 556] : List ℕ)
  · exact h2 n hm
  · exact h1 n hlo hhi hmod hm

end OMA.R_oeis_a060464_R2_H2_R1_H2_R1_H1_R1
