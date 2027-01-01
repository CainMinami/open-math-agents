-- corrects: oeis-a334279
import Mathlib

/-!
# Cross-polytope chromatic coefficients

Catalogue entry: https://oeis.org/A334279

Peter Kagey's three coefficient conjectures concern the one-skeleton of the
cross-polytope. Its vertices are (n) opposite pairs. Two vertices are adjacent
exactly when they lie in different pairs.

The chromatic polynomial is characterized by its value at every natural palette
size, with colours labelled by the corresponding finite ordinal. The three OEIS
sequences below use their number-of-permutations, number-of-quadruples, and
explicit triangular number definitions respectively. All counts start at the
zero-based index given by the corresponding OEIS entry.

Corrected edition of oeis-a334279. The entry prints the third conjecture as
T(n,2n-1) = A046092(n-1), without a sign. The coefficient of x^(2n-1) in a chromatic polynomial is
minus the number of edges, here -2n(n-1) = -A046092(n-1); the data of the entry have
T(2,3) = -4 and T(3,5) = -12. The sign is added here. The first two conjectures,
T(n,1) = -A161131(2n-1) and T(n,2n-2) = A212689(2n-1), are as printed.
-/

namespace OMA.S_oeis_a334279_c2

def crossGraph (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def IsChromatic (n : ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ q : ℕ, P.eval (q : ℤ) = (Nat.card ((crossGraph n).Coloring (Fin q)) : ℤ)

noncomputable def a161131 (k : ℕ) : ℕ :=
  Nat.card {s : Equiv.Perm (Fin k) // ∀ i : Fin k, Even i.val → s i ≠ i}

noncomputable def a212689 (k : ℕ) : ℕ :=
  Nat.card {t : Fin k × Fin k × Fin k × Fin k //
    k + Nat.dist t.2.2.1.val t.2.2.2.val < 2 * Nat.dist t.1.val t.2.1.val}

def a046092 (k : ℕ) : ℕ := 2 * k * (k+1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ P : Polynomial ℤ, IsChromatic n P →
    P.coeff 1 = -(a161131 (2*n-1) : ℤ) ∧
    P.coeff (2*n-2) = (a212689 (2*n-1) : ℤ) ∧
    P.coeff (2*n-1) = -(a046092 (n-1) : ℤ) := by
  sorry

end OMA.S_oeis_a334279_c2

