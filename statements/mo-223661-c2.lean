-- corrects: mo-223661
import Mathlib

namespace OMA.S_mo_223661_c2

/-!
原帖公式 (3) 的超几何函数自变量按第二个平面的半径取 ρ₂²。
用两个平面上的二维径向多项式展开四维径向多项式。每一项的两个
二维次数之和为 l + 2k，系数只依赖于指标和夹角，与半径无关。
-/

noncomputable def poch (a : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (a + i)

noncomputable def hyperCoeff (a b c : ℝ) (k : ℕ) : ℝ :=
  poch a k * poch b k / (poch c k * (k.factorial : ℝ))

noncomputable def hyper (a b c x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), hyperCoeff a b c k * x ^ k

noncomputable def zernike4 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt (2 * n + 4) * ((β + 1).choose α : ℝ) *
      ρ ^ l * hyper (-(α : ℝ)) (β + 2 : ℝ) (l + 2 : ℝ) (ρ ^ 2) α
  else 0

noncomputable def zernike2 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt (2 * n + 2) * (β.choose α : ℝ) *
      ρ ^ l * hyper (-(α : ℝ)) (β + 1 : ℝ) (l + 1 : ℝ) (ρ ^ 2) α
  else 0

noncomputable def planeSum (d : ℕ) (γ ρ₁ ρ₂ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    (Real.cos γ ^ j * Real.sin γ ^ (d - j) * (d.choose j : ℝ)) *
      (zernike2 j j ρ₁ / Real.sqrt (2 * j + 2)) *
      (zernike2 (d - j) (d - j) ρ₂ / Real.sqrt (2 * ((d - j : ℕ) : ℝ) + 2))

theorem main :
    ∀ (n l : ℕ), l ≤ n → ∀ (ρ γ ρ₁ ρ₂ : ℝ),
      0 ≤ ρ → 0 ≤ γ → γ ≤ Real.pi / 2 →
      ρ₁ = ρ * Real.cos γ → ρ₂ = ρ * Real.sin γ →
      ρ₁ ∈ Set.Icc (0 : ℝ) 1 → ρ₂ ∈ Set.Icc (0 : ℝ) 1 →
      zernike4 n l ρ =
        if Even (n - l) then
          let α := (n - l) / 2
          let β := (n + l) / 2
          (-1 : ℝ) ^ α * Real.sqrt (2 * n + 4) * ((β + 1).choose α : ℝ) *
            ∑ k ∈ Finset.range (α + 1),
              hyperCoeff (-(α : ℝ)) (β + 2 : ℝ) (l + 2 : ℝ) k *
                planeSum (l + 2 * k) γ ρ₁ ρ₂
        else 0 := by sorry

end OMA.S_mo_223661_c2
