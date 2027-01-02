-- corrects: mo-157564
import Mathlib

/-!
MathOverflow 157564，https://mathoverflow.net/questions/157564

用有限检验刻画所有可能的圆周收敛域 D 和其上的值 g。
检验中可以留空位。每批只用有限个位置和有限个指数，各批的选择无需相容。
收敛和发散都指普通有序部分和的逐点行为。
-/

namespace OMA.S_mo_157564_c2

open Filter Topology

noncomputable def sums (a : ℕ → ℂ) (σ : ℕ ≃ ℕ) (z : ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ Finset.range t, a (σ j) * z ^ (σ j)

/-- 正有限收敛半径，且至少有一个圆周点条件收敛。 -/
def Hyp (a : ℕ → ℂ) (R : ℝ) : Prop :=
  0 < R ∧
  (∀ z : ℂ, ‖z‖ < R → Summable (fun i => ‖a i * z ^ i‖)) ∧
  (∀ z : ℂ, R < ‖z‖ → ¬ Summable (fun i => ‖a i * z ^ i‖)) ∧
  ∃ z : ℂ, ‖z‖ = R ∧ (∃ w, Tendsto (sums a (Equiv.refl ℕ) z) atTop (𝓝 w)) ∧
    ¬ Summable (fun i => ‖a i * z ^ i‖)

/-- 要求某指数在前 t 个位置出现，或某部分和接近目标，或两部分和彼此分离。 -/
inductive Test where
  | useTerm (i t : ℕ)
  | near (z : ℂ) (ε : ℝ) (t : ℕ)
  | gap (z : ℂ) (ε : ℝ) (s t : ℕ)

def Test.horizon : Test → ℕ
  | .useTerm _ t | .near _ _ t => t
  | .gap _ _ s t => max s t

def Test.valid (R : ℝ) : Test → Prop
  | .useTerm _ _ => True
  | .near z ε _ | .gap z ε _ _ => ‖z‖ = R ∧ 0 < ε

/-- 只考察指数小于 K 的项。遗漏项对每个被检验的部分和至多贡献 ε/4。 -/
def Test.cutoff (a : ℕ → ℂ) (R : ℝ) (K : ℕ) (q : Test) : Prop :=
  match q with
  | .useTerm i _ => i < K
  | .near _ ε _ | .gap _ ε _ _ =>
    ∀ i ≥ K, ‖a i‖ * R ^ i ≤ ε / (4 * ((q.horizon : ℝ) + 1))

/-- OnePoint ℕ 中附加的点表示空位，贡献为零。 -/
noncomputable def poly (a : ℕ → ℂ) (p : ℕ → OnePoint ℕ) (z : ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ Finset.range t, (p j).elim 0 (fun i => a i * z ^ i)

def Test.passes (a : ℕ → ℂ) (g : ℂ → ℂ) (p : ℕ → OnePoint ℕ) : Test → Prop
  | .useTerm i t => ∃ j < t, p j = ↑i
  | .near z ε t => dist (poly a p z t) (g z) ≤ ε
  | .gap z ε s t => ε ≤ dist (poly a p z s) (poly a p z t)

def NoRepeat (p : ℕ → OnePoint ℕ) : Prop :=
  ∀ i j k : ℕ, p j = ↑i → p k = ↑i → j = k

/-- 有限二分匹配，左侧为时间位置，右侧为指数。 -/
def Feasible (a : ℕ → ℂ) (g : ℂ → ℂ) (F : Finset Test) (K : ℕ) : Prop :=
  ∃ p : ℕ → OnePoint ℕ, NoRepeat p ∧
    (∀ j i : ℕ, p j = ↑i → j < F.sup Test.horizon ∧ i < K) ∧
    ∀ q ∈ F, q.passes a g p

/-- 只指定期限、逼近精度和振荡见证，不指定任何全局排列。 -/
def FiniteCriterion (a : ℕ → ℂ) (R : ℝ) (D : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ C : Set Test, (∀ q ∈ C, q.valid R) ∧
    (∀ i, ∃ t, Test.useTerm i t ∈ C) ∧
    (∀ z ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Test.near z ε t ∈ C) ∧
    (∀ z : ℂ, ‖z‖ = R → z ∉ D → ∃ ε : ℝ, 0 < ε ∧
      ∀ N : ℕ, ∃ s ≥ N, ∃ t ≥ N, Test.gap z ε s t ∈ C) ∧
    ∀ F : Finset Test, ↑F ⊆ C → ∀ K, (∀ q ∈ F, q.cutoff a R K) → Feasible a g F K

/-- 同一个排列恰在 D 上收敛到 g，当且仅当上述有限检验可行。 -/
theorem main : ∀ (a : ℕ → ℂ) (R : ℝ), Hyp a R →
    ∀ (D : Set ℂ), D ⊆ {z | ‖z‖ = R} → ∀ g : ℂ → ℂ,
    (∃ σ : ℕ ≃ ℕ, (∀ z ∈ D, Tendsto (sums a σ z) atTop (𝓝 (g z))) ∧
      ∀ z : ℂ, ‖z‖ = R → z ∉ D → ¬ ∃ w, Tendsto (sums a σ z) atTop (𝓝 w)) ↔
    FiniteCriterion a R D g := by sorry

end OMA.S_mo_157564_c2
