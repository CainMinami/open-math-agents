-- corrects: mo-261128
import Mathlib

/-!
任意矩形二值矩阵的最大三角子矩阵。行列可以独立重排。
枚举所有候选并保留阶数最大的合法者，空矩阵也允许。
https://mathoverflow.net/questions/261128
-/
namespace OMA.S_mo_261128_c2

abbrev Pick (m n : ℕ) := Σ k : ℕ, (Fin k → Fin m) × (Fin k → Fin n)

variable {m n : ℕ}

def triangular {k : ℕ} (B : Fin k → Fin k → Fin 2) : Prop :=
  ((∀ i, B i i = 1) ∧
    ((∀ i j, j < i → B i j = 0) ∨ (∀ i j, i < j → B i j = 0))) ∨
  ((∀ i, B i i.rev = 1) ∧
    ((∀ i j, j < i.rev → B i j = 0) ∨ (∀ i j, i.rev < j → B i j = 0)))

def valid (A : Matrix (Fin m) (Fin n) (Fin 2)) (p : Pick m n) : Prop :=
  (∀ i j, p.2.1 i = p.2.1 j → i = j) ∧ (∀ i j, p.2.2 i = p.2.2 j → i = j) ∧
    triangular (fun i j => A (p.2.1 i) (p.2.2 j))

instance {k : ℕ} (B : Fin k → Fin k → Fin 2) : Decidable (triangular B) := by
  unfold triangular
  infer_instance

instance (A : Matrix (Fin m) (Fin n) (Fin 2)) (p : Pick m n) : Decidable (valid A p) := by
  unfold valid
  infer_instance

def tuples (d : ℕ) : (k : ℕ) → List (Fin k → Fin d)
  | 0 => [Fin.elim0]
  | k + 1 => (List.finRange d).flatMap fun i =>
      (tuples d k).map fun f => Fin.cons i f

def candidates (m n : ℕ) : List (Pick m n) :=
  (List.range (min m n + 1)).flatMap fun k =>
    (tuples m k).flatMap fun r => (tuples n k).map fun c => ⟨k, r, c⟩

def search (A : Matrix (Fin m) (Fin n) (Fin 2)) (xs : List (Pick m n)) : Pick m n :=
  xs.foldl (fun b p => if b.1 < p.1 ∧ valid A p then p else b)
    ⟨0, Fin.elim0, Fin.elim0⟩

def largest (A : Matrix (Fin m) (Fin n) (Fin 2)) := search A (candidates m n)

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (Fin 2)),
    valid A (largest A) ∧ ∀ p : Pick m n, valid A p → p.1 ≤ (largest A).1 := by
  sorry

end OMA.S_mo_261128_c2
