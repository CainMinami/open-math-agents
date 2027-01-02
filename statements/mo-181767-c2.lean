-- corrects: mo-181767
import Mathlib

/-!
# 无限 Cayley 图的同谱、群的限制与扩张性

原题 https://mathoverflow.net/questions/181767 没有指定无限图的谱约定。
这里取无向简单 Cayley 图的组合 Laplacian 的 ℓ² 谱，按 Weyl 判据表述。
对有限对称生成集，算子是有界自伴的，所以可用实近似特征向量描述整个谱。
同谱指谱集相等，不要求谱测度相等。

给出三个问题的一组一般性答案。群的限制采用 Reiter 条件 P₂（离散群
可和性的等价刻画），扩张性采用正的 ℓ² Poincaré 常数。逆向问题中，
无限循环群与二生成元自由群无法匹配，而给同一无限有限生成群分别
直乘任意两个同阶有限群总能匹配。有限因子无须同构。
-/

noncomputable section
namespace OMA.S_mo_181767_c2

abbrev V (X : Type) := lp (fun _ : X => ℝ) 2

def pull {X Y : Type} (e : X ≃ Y) (f : V Y) : V X :=
  ⟨fun x => f (e x), memℓp_gen (e.summable_iff.mpr
    ((lp.memℓp f).summable (by norm_num)))⟩

variable {G : Type} [Group G]

def Generating (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

def shift (g : G) (f : V G) : V G := pull (Equiv.mulLeft g) f

def lap (S : Finset G) (f : V G) : V G := ∑ g ∈ S, (f - shift g f)

def lapSpectrum (S : Finset G) : Set ℝ :=
  {t | ∀ ε : ℝ, 0 < ε → ∃ f : V G, ‖lap S f - t • f‖ < ε * ‖f‖}

def ReiterP2 (G : Type) [Group G] : Prop :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ f : V G, 0 < ‖f‖ ∧ ∀ g ∈ F, ‖f - shift g f‖ < ε * ‖f‖

def Expands (S : Finset G) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : V G, c * ‖f‖ ^ 2 ≤ ∑ g ∈ S, ‖f - shift g f‖ ^ 2

def CanMatch (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (S : Finset G) (T : Finset H), Generating S ∧ Generating T ∧ lapSpectrum S = lapSpectrum T

theorem main :
    (∀ (G H : Type) [Group G] [Group H] [Infinite G] [Infinite H]
      (S : Finset G) (T : Finset H), Generating S → Generating T →
      lapSpectrum S = lapSpectrum T →
        (ReiterP2 G ↔ ReiterP2 H) ∧ (Expands S ↔ Expands T)) ∧
    (Infinite (Multiplicative ℤ) ∧ Infinite (FreeGroup Bool) ∧
      Group.FG (Multiplicative ℤ) ∧ Group.FG (FreeGroup Bool) ∧
      ¬ CanMatch (Multiplicative ℤ) (FreeGroup Bool)) ∧
    (∀ (G A B : Type) [Group G] [Infinite G] [Group.FG G]
      [Group A] [Group B] [Fintype A] [Fintype B],
      Fintype.card A = Fintype.card B → CanMatch (G × A) (G × B)) := by
  sorry

end OMA.S_mo_181767_c2
