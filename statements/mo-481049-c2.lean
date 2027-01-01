-- corrects: mo-481049
import Mathlib

/-!
在连续路径空间上用标准布朗运动的有限维高斯分布刻画 Wiener 测度。
沿任意稠密时间序列，以有限维高斯概率的下确界计算存活概率和紧集上的
联合概率。内正则性给出所有 Borel 集的条件概率。若存活概率为零，
普通事件条件化没有定义，Mathlib 的 cond 此时给出零测度。
-/

namespace OMA.S_mo_481049_c2
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

abbrev Time (T : ℝ) := Icc (0 : ℝ) T
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Paths (T : ℝ) (d : ℕ) := C(Time T, Vec d)

variable {T : ℝ} {d n : ℕ}

instance pathSpace : MeasurableSpace (Paths T d) := borel _
instance pathBorel : BorelSpace (Paths T d) := ⟨rfl⟩

def sample (t : Fin n → Time T) (w : Paths T d) : Fin n → Vec d :=
  fun i => w (t i)

def splitVec (x : EuclideanSpace ℝ (Fin n × Fin d)) : Fin n → Vec d :=
  fun i => WithLp.toLp 2 (fun j => x (i,j))

def gaussianGrid (d : ℕ) (t : Fin n → Time T) : Measure (Fin n → Vec d) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d))
    (Matrix.of fun i j => if i.2 = j.2 then min (t i.1).val (t j.1).val else 0)).map splitVec

def Wiener (P : Measure (Paths T d)) : Prop :=
  ∀ (m : ℕ) (t : Fin m → Time T), P.map (sample t) = gaussianGrid d t

def growth (T : ℝ) (d : ℕ) (a : ℝ) : Set (Paths T d) :=
  {w | ∀ s : Time T, a * s.val ≤ ‖w s‖}

def grid (q : ℕ → Time T) (m : ℕ) : Fin m → Time T := fun i => q i.val

def survive (d : ℕ) (a : ℝ) (t : Fin n → Time T) : Set (Fin n → Vec d) :=
  {x | ∀ i, a * (t i).val ≤ ‖x i‖}

def mass (d : ℕ) (a : ℝ) (q : ℕ → Time T) : ℝ≥0∞ :=
  ⨅ m : ℕ, gaussianGrid d (grid q m) (survive d a (grid q m))

def joint (a : ℝ) (q : ℕ → Time T) (K : Set (Paths T d)) : ℝ≥0∞ :=
  ⨅ m : ℕ, gaussianGrid d (grid q m)
    (survive d a (grid q m) ∩ sample (grid q m) '' K)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (T a : ℝ), 0 < T → 0 < a →
    ∀ (P : Measure (Paths T d)) [IsProbabilityMeasure P], Wiener P →
    ∀ (q : ℕ → Time T), DenseRange q →
    P (growth T d a) = mass d a q ∧
    (mass d a q = 0 → cond P (growth T d a) = 0) ∧
    (mass d a q ≠ 0 →
      IsProbabilityMeasure (cond P (growth T d a)) ∧
      ∀ A : Set (Paths T d), MeasurableSet A →
        cond P (growth T d a) A = (mass d a q)⁻¹ *
          ⨆ (K : Set (Paths T d)) (_ : K ⊆ A) (_ : IsCompact K), joint a q K) := by
  sorry

end
end OMA.S_mo_481049_c2
