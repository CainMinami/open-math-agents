-- corrects: mo-485413
import Mathlib

/-!
# Trace inequality involving random projections

Yaroslav Bulatov, https://mathoverflow.net/questions/485413 (CC BY-SA 4.0).

将原题的 “large d or s” 理解为固定其中一个参数，让另一个趋于无穷，
分别问上界成立的概率是否趋于一。下界要求对每个样本成立。
幂次取正整数。上界按精确不等式判断，严格超出上界即计为失败。

当 d > 0 时，d 份球面面积测度的乘积除以其总质量，给出 d 个独立均匀
单位向量的联合分布。
-/

namespace OMA.S_mo_485413_c2

open Matrix MeasureTheory Filter Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1
abbrev Sample (d : ℕ) := Fin d → Sphere d
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def proj {d : ℕ} (v : Sphere d) : Mat d :=
  1 - vecMulVec (fun i => v.val i) (fun i => v.val i)

noncomputable def walk {d : ℕ} (w : Sample d) : Mat d :=
  (List.ofFn (fun i => proj (w i))).prod

def froSq {d : ℕ} (M : Mat d) : ℝ := ∑ i, ∑ j, (M i j)^2

noncomputable def area (d : ℕ) : Measure (Sample d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure (Space d)).toSphere)

def failures (d s : ℕ) : Set (Sample d) :=
  {w | ((walk w)^s).trace < froSq ((walk w)^s)}

noncomputable def failureProb (d s : ℕ) : ℝ :=
  (area d).real (failures d s) / (area d).real Set.univ

theorem main :
    (∀ d s : ℕ, 0 < d → 0 < s → ∀ w : Sample d,
      ((walk w)^(2*s)).trace ≤ froSq ((walk w)^s)) ∧
    (∀ s : ℕ, 0 < s → Tendsto (fun d => failureProb d s) atTop (𝓝 0)) ∧
    (∀ d : ℕ, 0 < d → Tendsto (failureProb d) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_485413_c2
