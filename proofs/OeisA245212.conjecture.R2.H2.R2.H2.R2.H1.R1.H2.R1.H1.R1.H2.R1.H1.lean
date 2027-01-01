import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @huurou
-- 151以上300以下の奇数を列挙すれば、素因数に関する仮定を使わずに結論が成り立つ。
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checkOdds : ∀ i : Fin 75,
    let m := 151 + 2 * i.val
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m ≠ 2 * (m * σ 0 m) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi _ ho _ _ _ _ _ _ _
  rw [Nat.odd_iff] at ho
  let i : Fin 75 := ⟨(m - 151) / 2, by omega⟩
  have h : m = 151 + 2 * i.val := by
    dsimp [i]
    omega
  rw [h]
  exact checkOdds i
