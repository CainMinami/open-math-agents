-- corrects: mo-422879
import Mathlib

/-!
# MathOverflow 422879. Which ideals are kernels of pullback?

考虑任意拓扑空间上的非约化奇异上同调，系数可取任意交换环。
用有限多个次数上的余循环表示上同调类，用理想在余循环环中的原像表示理想。
不预设理想齐次。

给出几何充要条件。对理想外每个类，选取一个次数 n，将若干标准 n 维单形沿面粘合，
并把所得空间连续映到 X。要求理想中所有类的拉回为零，而所选分量在这些单形上
给出的余边界方程组无解。这一判据不需要假定理想对初级上同调运算封闭就已足够。

若系数为域（例如 F₂），每个理想外的类都只需有限多个单形。有限性仅针对单次
检测所用的粘合图，不限定理想、空间或待检测类的个数。
-/

namespace OMA.S_mo_422879_c2

noncomputable section

abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))
abbrev Sing (X : Type) [TopologicalSpace X] (n : ℕ) := C(Simplex n, X)
abbrev Co (X R : Type) [TopologicalSpace X] (n : ℕ) := Sing X n → R
abbrev Total (X R : Type) [TopologicalSpace X] := (n : ℕ) → Co X R n

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]

def face {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨_, stdSimplex.continuous_map i.succAbove⟩

def cob {n : ℕ} (b : Co X R n) : Co X R (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), (-1 : R) ^ i.val * b (σ.comp (face i))

def Boundary : (n : ℕ) → Co X R n → Prop
  | 0, c => ∀ σ, c σ = 0
  | n + 1, c => ∃ b : Co X R n, ∀ σ, cob b σ = c σ

def Represents (z : Total X R) : Prop :=
  (∃ N, ∀ n ≥ N, z n = 0) ∧ ∀ n, cob (z n) = 0

/-- 依次选取第 k 到第 k + m 个顶点的仿射映射。以下调用均满足 k + m ≤ n。 -/
def block (n k m : ℕ) : C(Simplex m, Simplex n) :=
  ⟨_, stdSimplex.continuous_map (fun j : Fin (m + 1) =>
    (⟨min (k + j.val) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)))⟩

/-- Alexander–Whitney 杯积，对 n 的所有次数分解求和。 -/
def cup (z w : Total X R) : Total X R :=
  fun n σ => ∑ i ∈ Finset.range (n + 1),
    z i (σ.comp (block n 0 i)) * w (n - i) (σ.comp (block n i (n - i)))

/-- 用余循环表示 H*(X; R) 的理想。包含零类的全部代表元且对减法封闭，
因此同一上同调类的不同代表元具有相同的理想归属。 -/
structure CohomologyIdeal (X R : Type) [TopologicalSpace X] [CommRing R] where
  carrier : Set (Total X R)
  cycles : ∀ z ∈ carrier, Represents z
  boundaries : ∀ z, Represents z → (∀ n, Boundary n (z n)) → z ∈ carrier
  sub : ∀ z ∈ carrier, ∀ w ∈ carrier, z - w ∈ carrier
  absorb : ∀ z ∈ carrier, ∀ w, Represents w → cup z w ∈ carrier ∧ cup w z ∈ carrier

def pull (f : C(Y, X)) {n : ℕ} (c : Co X R n) : Co Y R n :=
  fun σ => c (f.comp σ)

def Vanishes (f : C(Y, X)) (z : Total X R) : Prop :=
  ∀ n, Boundary n (pull f (z n))

/-- 按顶点顺序将若干 n 维单形的指定面逐点粘合。零维时无须粘合。 -/
structure Diagram (n : ℕ) where
  A : Type
  seam : A → Fin (n + 1) → A → Fin (n + 1) → Prop

def glued : ∀ {n}, (P : Diagram n) →
    (Σ _ : P.A, Simplex n) → (Σ _ : P.A, Simplex n) → Prop
  | 0, _, _, _ => False
  | n + 1, P, x, y => ∃ (i j : Fin (n + 2)) (t : Simplex n),
      P.seam x.1 i y.1 j ∧ x.2 = face i t ∧ y.2 = face j t

abbrev Space {n : ℕ} (P : Diagram n) := Quot (glued P)

def cell {n : ℕ} (P : Diagram n) (a : P.A) : Sing (Space P) n :=
  ⟨fun t => Quot.mk (glued P) ⟨a, t⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

/-- 仅用图中指定的单形就能排除余边界方程的解。 -/
def Detects : ∀ {n}, (P : Diagram n) → Co (Space P) R n → Prop
  | 0, P, c => ∃ a, c (cell P a) ≠ 0
  | n + 1, P, c => ¬ ∃ b : P.A → Fin (n + 2) → R,
      (∀ a i a' j, P.seam a i a' j → b a i = b a' j) ∧
      ∀ a, (∑ i : Fin (n + 2), (-1 : R) ^ i.val * b a i) = c (cell P a)

theorem main :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (I : CohomologyIdeal X R),
      (∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Y, X)),
        ∀ z, Represents z → (z ∈ I.carrier ↔ Vanishes f z)) ↔
      (∀ z, Represents z → z ∉ I.carrier →
        ∃ (n : ℕ) (P : Diagram n) (g : C(Space P, X)),
          (IsField R → Finite P.A) ∧
          (∀ w ∈ I.carrier, Vanishes g w) ∧ Detects P (pull g (z n))) := by sorry

end

end OMA.S_mo_422879_c2
