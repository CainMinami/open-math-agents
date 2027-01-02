-- corrects: mo-297758
import Mathlib

/-!
MathOverflow 297758, https://mathoverflow.net/questions/297758

For the general case take the two one-parameter subgroups A(t) = exp(tX),
B(t) = exp(tY). We use the generation fact given in the question, expressed
as algebraic subgroup generation, not just density. No Lie structure beyond
this is needed for the general formula. Form T = range A * range B. Stop at
the first k for which T^k = T^(k+1). Such k always exists. Test whether
T^(k-1) * range A already fills T^k to decide between 2k-1 and 2k factors
(natural subtraction gives zero for the trivial group).

There is no number depending on G alone, even for the fixed compact, connected,
simply connected Lie group SU(2). We give the exact minimum for a family realizing
every integer at least three. The axes have angle 2u in the real Lie algebra of
traceless skew-Hermitian matrices. We start with X, allow real times (including
zero), and require coverage of the entire group. See also F. Lowenthal,
Uniform Finite Generation of SU(2) and SL(2, R), Canad. J. Math. 24 (1972).
-/
namespace OMA.S_mo_297758_c2

open Matrix Real
open scoped Matrix

noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def inSu (A : M) : Prop := Aᴴ = -A ∧ A.trace = 0

def generates (A B : M) : Prop :=
  inSu A ∧ inSu B ∧
  ∀ L : Submodule ℝ M, (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) →
    A ∈ L → B ∈ L → ∀ Z : M, inSu Z → Z ∈ L

def word : ℕ → M → M → M → Prop
  | 0, _, _, g => g = 1
  | n + 1, A, B, g => ∃ (t : ℝ) (h : M), word n B A h ∧ g = NormedSpace.exp (t • A) * h

def covers (A B : M) (n : ℕ) : Prop :=
  ∀ g ∈ specialUnitaryGroup (Fin 2) ℂ, word n A B g

def X : M := !![Complex.I, 0; 0, -Complex.I]

def rot (u : ℝ) : M := !![↑(cos u), ↑(sin u); -↑(sin u), ↑(cos u)]

def Y (u : ℝ) : M := rot u * X * rot (-u)

open scoped Pointwise

def flow {H : Type} [Group H] [TopologicalSpace H] (A : ℝ → H) : Prop :=
  Continuous A ∧ A 0 = 1 ∧ ∀ s t, A (s + t) = A s * A t

def products {H : Type} [Group H] : ℕ → (ℝ → H) → (ℝ → H) → Set H
  | 0, _, _ => 1
  | n+1, A, B => Set.range A * products n B A

open Classical in
theorem main :
    (∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [CompactSpace H] [T2Space H] (A B : ℝ → H), flow A → flow B →
      Subgroup.closure (Set.range A ∪ Set.range B) = ⊤ →
      let T := Set.range A * Set.range B
      ∃ k : ℕ, IsLeast {j : ℕ | T ^ j = T ^ (j+1)} k ∧
        IsLeast {n : ℕ | products n A B = Set.univ}
          (if T ^ (k-1) * Set.range A = T ^ k then 2*k-1 else 2*k)) ∧
    (∀ u : ℝ, 0 < u → u ≤ π / 4 →
      generates X (Y u) ∧
      ∀ n : ℕ, covers X (Y u) n ↔ π / 2 ≤ ((n : ℝ) - 1) * u) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ A B : M, generates A B ∧
      IsLeast {n : ℕ | covers A B n} (m + 1)) ∧
    (let A : M := !![0, Complex.I; Complex.I, 0]
     let B : M := !![0, 1; -1, 0]
     generates A B ∧ IsLeast {n : ℕ | covers A B n} 3) := by sorry

end
end OMA.S_mo_297758_c2
