-- corrects: mo-500718
import Mathlib

/-!
https://mathoverflow.net/questions/500718

Group triples by their last index k. Project the earlier points from point k
and use binary monomials on those directions. The resulting single determinant
has order n choose 2. For the variant use order 2n, multiplying evaluations
of the earlier quadratics modulo the current monic quadratic X² + t X + s.
The first column is negated in each evaluation to account for row order.
-/
namespace OMA.S_mo_500718_c2
open Matrix
variable {n : ℕ} (s t : Fin n → ℂ)

def prev (k : Fin n) (i : Fin k.val) : Fin n := ⟨i.val, lt_trans i.isLt k.isLt⟩

def directions (k : Fin n) :=
  projVandermonde (fun i : Fin k.val => t (prev k i) - t k)
    (fun i => s (prev k i) - s k)

def evaluation (k i : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s k - s i, -(s k) * (t i - t k);
     t k - t i, s i - s k - t k * (t i - t k)]

def composeEval : (m : ℕ) → (Fin m → Matrix (Fin 2) (Fin 2) ℂ) →
    Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | m+1, f => f 0 * composeEval m (fun i => f i.succ)

def quadBlock (k : Fin n) := composeEval k.val (fun i => evaluation s t k (prev k i))

theorem main : ∀ (n : ℕ) (s t : Fin n → ℂ),
    (blockDiagonal' (directions s t)).det =
      (∏ k : Fin n, ∏ i : Fin k.val, ∏ j ∈ Finset.Ioi i,
        (!![s (prev k i), t (prev k i), 1;
            s (prev k j), t (prev k j), 1;
            s k, t k, 1]).det) ∧
    (blockDiagonal (quadBlock s t)).det =
      (∏ k : Fin n, ∏ i : Fin k.val,
        (!![s k, t k, 1, 0;
            s (prev k i), t (prev k i), 1, 0;
            0, s k, t k, 1;
            0, s (prev k i), t (prev k i), 1]).det) := by sorry

end OMA.S_mo_500718_c2
