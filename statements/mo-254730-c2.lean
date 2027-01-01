-- corrects: mo-254730
import Mathlib

/-!
原题 https://mathoverflow.net/questions/254730
取 n = m²，r = (2m)³。所有 Fin 下标从零开始，格点和频率的实际系数均加一。
先对任意非零系数证明最大盒存在，再对任意六个整数构造有界的 Siegel 解。
当六个整数是 Lang 反证假设中的指数值时，同一个解给出 s ≥ m²。
-/
namespace OMA.S_mo_254730_c2
noncomputable section
open scoped Matrix.Norms.Elementwise

abbrev Modes (r : ℕ) := Fin 2 → Fin r
abbrev Grid := Fin 3 → ℕ

def point (z : Fin 3 → ℂ) (k : Grid) : ℂ := ∑ j, (k j : ℂ) * z j

def freq {r : ℕ} (b : Fin 2 → ℂ) (p : Modes r) : ℂ :=
  ∑ i, ((p i).val + 1 : ℂ) * b i

def auxF {r : ℕ} (b : Fin 2 → ℂ) (a : Modes r → ℤ) (w : ℂ) : ℂ :=
  ∑ p, (a p : ℂ) * Complex.exp (freq b p * w)

def box (z : Fin 3 → ℂ) (F : ℂ → ℂ) (s : ℕ) : Prop :=
  ∀ k : Grid, (∀ j, k j < s) → F (point z (k + 1)) = 0

def lastBox (z : Fin 3 → ℂ) (F : ℂ → ℂ) (s : ℕ) : Prop :=
  IsGreatest {t | box z F t} s ∧
    ∃ k : Grid, (∀ j, k j ≤ s) ∧ (∃ j, k j = s) ∧ F (point z (k + 1)) ≠ 0

def systemMatrix (m : ℕ) (u : Fin 2 → Fin 3 → ℤ) :
    Matrix (Fin 3 → Fin (m^2)) (Modes ((2*m)^3)) ℤ :=
  fun k p => ∏ i, ∏ j, u i j ^ (((p i).val + 1) * ((k j).val + 1))

theorem main :
    (∀ (b : Fin 2 → ℂ) (z : Fin 3 → ℂ), LinearIndependent ℚ b →
      LinearIndependent ℚ z → ∀ (r : ℕ) (a : Modes r → ℤ), a ≠ 0 →
      ∃ s, lastBox z (auxF b a) s) ∧
    (∀ (m : ℕ), 0 < m → ∀ u : Fin 2 → Fin 3 → ℤ,
      let A := systemMatrix m u
      let N := Fintype.card (Modes ((2*m)^3))
      let M := Fintype.card (Fin 3 → Fin (m^2))
      ∃ a : Modes ((2*m)^3) → ℤ, a ≠ 0 ∧ A.mulVec a = 0 ∧
        ‖a‖ ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / (N - (M : ℝ))) ∧
        ∀ (b : Fin 2 → ℂ) (z : Fin 3 → ℂ), LinearIndependent ℚ b →
          LinearIndependent ℚ z → (∀ i j, Complex.exp (b i * z j) = (u i j : ℂ)) →
          ∃ s, m^2 ≤ s ∧ lastBox z (auxF b a) s) ∧
    (∀ a : ℕ → ℝ, (∀ s : ℕ, s ≥ 1 → 0 < a s) →
      (∃ A : ℝ, ∀ s : ℕ, s ≥ 1 → |Real.log (a s)| ≤ A * (s : ℝ) ^ (5 / 2 : ℝ)) →
      ∃ C : ℝ, 1 < C ∧ ∀ s : ℕ, s ≥ 1 → C ^ (-((s : ℝ) ^ (5 / 2 : ℝ))) ≤ a s) ∧
    (∃ a : ℕ → ℝ, (∀ s : ℕ, s ≥ 1 → 0 < a s) ∧
      (∀ s : ℕ, s ≥ 1 → Real.log (a s) ≤ (s : ℝ) ^ (5 / 2 : ℝ)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, s ≥ 1 → C ^ (-((s : ℝ) ^ (5 / 2 : ℝ))) ≤ a s) := by sorry
end
end OMA.S_mo_254730_c2
