-- corrects: arxiv-2012.01516
import Mathlib

/-!
Joint Realizability of Monotone Boolean functions, https://arxiv.org/abs/2012.01516
Peter Crawford-Kahrl, Bree Cummins, Tomas Gedeon

Question: "what collections of MBFs can be realized by ODEs that belong to nested classes defined by increased algebraic
complexity of their right-hand sides". In the paper's discussion: "is it possible that there are pairs of MBFs that are
not realizable in any of the infinite progression of algebraic classes with alternating products and sums, but are
K-jointly realizable?"

Partial answer: yes to that second question, and a necessary condition for all classes at once.
(1) If a k-tuple f_1, ..., f_k of Boolean functions of n >= 2 variables is jointly realizable with some interaction
function of the progression, then there are two different inputs i, j such that for every l and every x with
x_i = x_j = 0, f_l(x + e_i) = 1 implies f_l(x + e_j) = 1 (input j is at least as strong as i for all f_l together).
(2) The functions f = [10x0+9x1+8x2+7x3+6x4+5x5+4x6 >= 28] and g = [4x0+5x1+6x2+7x3+8x4+9x5+10x6 >= 21] of 7 variables
are positive, f implies g, the pair is K-jointly realizable, each of them alone is realizable with a plain sum (class
Sigma), but the pair is not jointly realizable in any class of the progression.

What stays open: which collections are jointly realizable in each class, and whether every step of the progression is strict.

Model: the criterion of Theorem 4.3 and Lemma 4.7 of the paper is used as definition, so the ODE itself does not appear:
a realizing function R on the Boolean cube and thresholds t_l with f_l(x) = 1 iff R(x) > t_l. For K, R is any positive
monotone function; for the algebraic classes R = L(z), z_i one of two values 0 <= lo_i < hi_i, and L is in `Expr`: built
from variables by sums and products of expressions in disjoint sets of variables. This contains Sigma, Pi-Sigma,
Sigma-Pi-Sigma and all longer alternations.
The parent stated Boolean lemmas on floors and ceilings, not realizability. We did not check whether (2) is in the
literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2012_01516_c2

/-- Interaction functions of all alternating sum/product classes, with the set of variables used. -/
inductive Expr {n : ℕ} : Finset (Fin n) → ((Fin n → ℝ) → ℝ) → Prop
  | var (i : Fin n) : Expr {i} (fun z => z i)
  | add (S T : Finset (Fin n)) (L M : (Fin n → ℝ) → ℝ) :
      Disjoint S T → Expr S L → Expr T M → Expr (S ∪ T) (fun z => L z + M z)
  | mul (S T : Finset (Fin n)) (L M : (Fin n → ℝ) → ℝ) :
      Disjoint S T → Expr S L → Expr T M → Expr (S ∪ T) (fun z => L z * M z)

/-- `R` with suitable thresholds cuts out the functions `f l`. -/
def Cuts {n k : ℕ} (R : (Fin n → Bool) → ℝ) (f : Fin k → (Fin n → Bool) → Bool) : Prop :=
  ∃ t : Fin k → ℝ, ∀ l x, f l x = true ↔ t l < R x

def KRealizable {n k : ℕ} (f : Fin k → (Fin n → Bool) → Bool) : Prop :=
  ∃ R : (Fin n → Bool) → ℝ, Monotone R ∧ (∀ x, 0 < R x) ∧ Cuts R f

/-- The input values: `hi i` where `x i` is true, `lo i` elsewhere. -/
def enc {n : ℕ} (lo hi : Fin n → ℝ) (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then hi i else lo i

def SumRealizable {n k : ℕ} (f : Fin k → (Fin n → Bool) → Bool) : Prop :=
  ∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i ∧ lo i < hi i) ∧ Cuts (fun x => ∑ i, enc lo hi x i) f

/-- Realizable with some interaction function of the whole progression of classes. -/
def AlgRealizable {n k : ℕ} (f : Fin k → (Fin n → Bool) → Bool) : Prop :=
  ∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i ∧ lo i < hi i) ∧
    ∃ S L, Expr S L ∧ Cuts (fun x => L (enc lo hi x)) f

def fEx (x : Fin 7 → Bool) : Bool := decide (28 ≤ ∑ i : Fin 7, if x i then 10 - (i : ℕ) else 0)
def gEx (x : Fin 7 → Bool) : Bool := decide (21 ≤ ∑ i : Fin 7, if x i then 4 + (i : ℕ) else 0)

theorem main :
    (∀ (n k : ℕ) (f : Fin k → (Fin n → Bool) → Bool), 2 ≤ n → AlgRealizable f →
      ∃ i j, i ≠ j ∧ ∀ l x, x i = false → x j = false →
        f l (Function.update x i true) = true → f l (Function.update x j true) = true) ∧
    (Monotone fEx ∧ Monotone gEx ∧ (∀ x, fEx x = true → gEx x = true) ∧
      KRealizable ![fEx, gEx] ∧ SumRealizable ![fEx] ∧ SumRealizable ![gEx] ∧ ¬ AlgRealizable ![fEx, gEx]) := by sorry

end OMA.S_arxiv_2012_01516_c2
