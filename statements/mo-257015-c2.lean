-- corrects: mo-257015
import Mathlib

/-!
Decidable open problems, https://mathoverflow.net/questions/257015
Credit: @pankajarm
The question asks for programs that are known to halt but whose Yes/No output is an open problem. This is the example named
by bof in the comments and discussed in Timothy Chow's answer: is there a projective plane of order 12?
`search q` is a concrete finite program: it runs through all 0/1 incidence tables on q²+q+1 points and q²+q+1 lines and
tests four finite conditions. Proved for every q ≥ 2: it returns true exactly when a finite projective plane of order q
(Mathlib's `Configuration.ProjectivePlane`, on any point and line types) exists; and it returns true for every prime
power q. So the case q = 12, like every q ≥ 2, is settled by this halting program; its output at 12 is not determined here.
This gives one example; it does not rate its significance or list others.
-/

namespace OMA.S_mo_257015_c2

open Configuration

/-- 0/1 incidence tables: `m i l = true` means that point `i` is on line `l`. -/
abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- The finite test: joining lines, meeting points, uniqueness, and `q + 1` points on each line. -/
def IsPlane (q : ℕ) {n : ℕ} (m : Table n) : Prop :=
  (∀ i j, i ≠ j → ∃ l, m i l = true ∧ m j l = true) ∧
  (∀ k l, k ≠ l → ∃ i, m i k = true ∧ m i l = true) ∧
  (∀ i j k l, m i k = true → m j k = true → m i l = true → m j l = true → i = j ∨ k = l) ∧
  (∀ l, (Finset.univ.filter fun i => m i l = true).card = q + 1)

instance (q : ℕ) {n : ℕ} (m : Table n) : Decidable (IsPlane q m) := by
  unfold IsPlane; infer_instance

/-- Exhaustive search over all tables of size `q² + q + 1`. -/
def search (q : ℕ) : Bool := decide (∃ m : Table (q ^ 2 + q + 1), IsPlane q m)

theorem main :
    (∀ q : ℕ, 2 ≤ q → (search q = true ↔
      ∃ (P L : Type) (_ : Membership P L) (_ : Finite P) (_ : Finite L) (_ : ProjectivePlane P L),
        ProjectivePlane.order P L = q)) ∧
    (∀ q : ℕ, IsPrimePow q → search q = true) := by sorry

end OMA.S_mo_257015_c2
