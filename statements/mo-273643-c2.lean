-- corrects: mo-273643
import Mathlib

/-!
# Maximal all-zero submatrix of a sparse binary matrix

https://mathoverflow.net/questions/273643

The two scale separations are uniform in arbitrary positive factors a and b.
The recurrence keeps one count per n-set of columns. Rows that vanish on a
given set increment its count. Equal vectors merge after each step, so the
state space at step k has size at most (k+1)^(N choose n).
The initial upper bound M in the minimum is the total number of rows.
-/

namespace OMA.S_mo_273643_c2

abbrev Columns (N n : ℕ) := {C : Finset (Fin N) // C.card = n}

def sparse {N : ℕ} (d : ℕ) (r : Fin N → Bool) : Prop :=
  (Finset.univ.filter (fun j => r j = true)).card ≤ d

instance {N d : ℕ} (r : Fin N → Bool) : Decidable (sparse d r) := by
  unfold sparse
  infer_instance

def stepCount {N n : ℕ} (r : Fin N → Bool) (v : Columns N n → ℕ)
    (C : Columns N n) : ℕ :=
  (if ∀ j ∈ C.val, r j = false then 1 else 0) + v C

def profiles (N d n : ℕ) : ℕ → Finset (Columns N n → ℕ)
  | 0 => {fun _ => 0}
  | k + 1 => (Finset.univ.filter (sparse (N := N) d)).biUnion fun r =>
      (profiles N d n k).image (stepCount r)

def rowCount (M N d n : ℕ) : ℕ :=
  (insert M ((profiles N d n M).image fun v => Finset.univ.sup v)).min'
    (Finset.insert_nonempty _ _)

def rectangle {M N : ℕ} (A : Fin M → Fin N → Bool) (m n : ℕ) : Prop :=
  ∃ R : Finset (Fin M), ∃ C : Finset (Fin N),
    R.card = m ∧ C.card = n ∧ ∀ i ∈ R, ∀ j ∈ C, A i j = false

theorem main : ∀ M N d a b : ℕ, d ≤ M → 1 ≤ a → 1 ≤ b →
    a * M ≤ N → b * N ≤ M * d → ∀ n ≤ N,
    IsGreatest {m : ℕ | ∀ A : Fin M → Fin N → Bool,
      (∀ i, sparse d (A i)) → rectangle A m n} (rowCount M N d n) := by sorry

end OMA.S_mo_273643_c2
