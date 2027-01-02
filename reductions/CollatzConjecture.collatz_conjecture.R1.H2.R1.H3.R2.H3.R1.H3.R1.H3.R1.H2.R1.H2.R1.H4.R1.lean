import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n → n % 8192 ∈ ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ) →
    Nat.testBit 0x8a0989898a080a0b8a098b8b8a018b8b262820282e28262e2e28062e2e28262614131313141014171413171714031717fbfffffffbfbf9fffafffffffbbfffff500c5c5c504c4c4c5040505c504c5c5cf6d7763777d756c7f7d776f7f7d576f6e7ffebffffffeeffffffefffffffefeffffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeec55dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabbb8b8a0989898a080a0b8a098b8b8a018c504c4c4c5040505c504c5c5c500c5c5bbbebab63fbebbb7bfbeabb7b7b6bbb1ffffff77ffffff7fffffff7f7f3fff5f28062e2e282626262820282e28262e2e7d776f7f7d576f6f6d7763777d756c7fe7ffebffffffeeffffffefffffffefefbfffffffbfbf9fffafffffffbbfffffffff7f7f3fff5fffffff77ffffff7ffff4171413171714031717141313131410128262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe (128 * ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n → n % 8192 ∈ ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ) →
    Nat.testBit 0x8a0989898a080a0b8a098b8b8a018b8b262820282e28262e2e28062e2e28262614131313141014171413171714031717fbfffffffbfbf9fffafffffffbbfffff500c5c5c504c4c4c5040505c504c5c5cf6d7763777d756c7f7d776f7f7d576f6e7ffebffffffeeffffffefffffffefeffffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeec55dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabbb8b8a0989898a080a0b8a098b8b8a018c504c4c4c5040505c504c5c5c500c5c5bbbebab63fbebbb7bfbeabb7b7b6bbb1ffffff77ffffff7fffffff7f7f3fff5f28062e2e282626262820282e28262e2e7d776f7f7d576f6f6d7763777d756c7fe7ffebffffffeeffffffefffffffefefbfffffffbfbf9fffafffffffbbfffffffff7f7f3fff5fffffff77ffffff7ffff4171413171714031717141313131410128262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe (128 * ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
