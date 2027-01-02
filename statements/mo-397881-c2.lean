-- corrects: mo-397881
import Mathlib

/-!
给定有限扇各锥的齐次不等式，判定其支集是否凸。允许锥含有直线。
采用精确域运算及比较模型。算法对有序域参数化，实数情形需要精确比较。
枚举两个输入锥及每个锥被两点之和违反的一行，再用 Fourier–Motzkin
消元检查混合严格与非严格不等式组。扇的面取非空支撑面。
https://mathoverflow.net/questions/397881
-/
namespace OMA.S_mo_397881_c2

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev Rows (K : Type) (n : ℕ) := List (Vec K n)

variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {n : ℕ}

def form (a : Vec K n) : Vec K n →ₗ[K] K where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

def cone (A : Rows K n) : Set (Vec K n) := {x | ∀ a ∈ A, 0 ≤ form a x}

def support (F : List (Rows K n)) : Set (Vec K n) := {x | ∃ A ∈ F, x ∈ cone A}

def Face (D C : Set (Vec K n)) : Prop :=
  ∃ a : Vec K n, (∀ x ∈ C, 0 ≤ form a x) ∧ D = {x ∈ C | form a x = 0}

def IsFan (F : List (Rows K n)) : Prop :=
  (∀ A ∈ F, ∀ D, Face D (cone A) → ∃ B ∈ F, cone B = D) ∧
  (∀ A ∈ F, ∀ B ∈ F, Face (cone A ∩ cone B) (cone A) ∧ Face (cone A ∩ cone B) (cone B))

/-- true 表示严格正，false 表示非负。 -/
abbrev Row (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  (V →ₗ[K] K) × Bool

def root (v : V) (r : Row K V) : V →ₗ[K] K := (-(r.1 v)⁻¹) • r.1

def elim (v : V) (L : List (Row K V)) : List (Row K V) :=
  L.filter (fun r => decide (r.1 v = 0)) ++
  (L.filter (fun r => decide (0 < r.1 v))).flatMap fun r =>
    (L.filter (fun s => decide (s.1 v < 0))).map fun s =>
      (root v s - root v r, r.2 || s.2)

def feasible : List V → List (Row K V) → Bool
  | [], L => L.all fun r => !r.2
  | v :: vs, L => feasible vs (elim v L)

abbrev PairVec (K : Type) (n : ℕ) := Vec K n × Vec K n

def directions (K : Type) [Field K] (n : ℕ) : List (PairVec K n) :=
  List.ofFn (fun i : Fin n => (Pi.single i 1, 0)) ++
  List.ofFn (fun i : Fin n => (0, Pi.single i 1))

def bad : List (Rows K n) → List (Row K (PairVec K n)) → Bool
  | [], L => feasible (directions K n) L
  | A :: F, L => A.any fun a =>
    bad F ((-((form a).comp (LinearMap.fst K _ _ + LinearMap.snd K _ _)), true) :: L)

def test (F : List (Rows K n)) : Bool :=
  !(F.any fun A => F.any fun B => bad F
    (A.map (fun a => ((form a).comp (LinearMap.fst K _ _), false)) ++
     B.map (fun b => ((form b).comp (LinearMap.snd K _ _), false))))

theorem main : ∀ (n : ℕ) (F : List (Rows ℝ n)), IsFan F →
    (test F = true ↔ Convex ℝ (support F)) := by sorry

end OMA.S_mo_397881_c2
