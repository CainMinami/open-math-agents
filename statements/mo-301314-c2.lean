-- corrects: mo-301314
import Mathlib

/-!
https://mathoverflow.net/questions/301314

The graph is a finite union of polyhedral cones. Setting Y = 0 gives
linear feasibility systems for the entire zero set. For the entrywise
maximum norm we characterize every valid bound on a row-weighted box.
The finite tests involve the negative row mass and all two-way partitions
of the positive row mass. No sign restriction is imposed on U.
-/
namespace OMA.S_mo_301314_c2

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
variable {r m n : ℕ}

noncomputable def pos (X : Mat m n) : Mat m n := X.map (fun x => max x 0)

noncomputable def comm (U : Mat r m) (X : Mat m n) :=
  pos (U * X) - U * pos X

def region (U : Mat r m) (X Y : Mat m n) (Z : Mat r n)
    (s : Fin m → Fin n → Bool) (t : Fin r → Fin n → Bool) : Prop :=
  (∀ k j, 0 ≤ X k j ∧ 0 ≤ Y k j ∧ (if s k j then Y k j = 0 else X k j = 0)) ∧
  ∀ i j, let a := (U * X) i j
         let b := (U * Y) i j
         if t i j then a ≤ b ∧ Z i j = -a else b ≤ a ∧ Z i j = -b

def tests (u B : Fin m → ℝ) (L : ℝ) : Prop :=
  (∑ k, max (-u k) 0 * B k) ≤ L ∧
  ∀ s : Fin m → Bool,
    min (∑ k, if s k then max (u k) 0 * B k else 0)
        (∑ k, if s k then 0 else max (u k) 0 * B k) ≤ L

theorem main :
    ∀ (r m n : ℕ) (U : Mat r m),
    (∀ (X : Mat m n) (Z : Mat r n), comm U X = Z ↔
      ∃ A D : Mat m n, ∃ s t, X = A - D ∧ region U A D Z s t) ∧
    (∀ X : Mat m n, comm U X = 0 ↔
      ∃ A D : Mat m n, ∃ s t, X = A - D ∧ region U A D 0 s t) ∧
    (0 < n → ∀ (B : Fin m → ℝ), (∀ k, 0 ≤ B k) → ∀ L : ℝ,
      (∀ X : Mat m n, (∀ k j, |X k j| ≤ B k) → ∀ i j, |comm U X i j| ≤ L) ↔
      ∀ i, tests (U i) B L) ∧
    (∀ (X : Mat m n) (a b : ℝ), (∀ i k, |U i k| ≤ a) → (∀ k j, |X k j| ≤ b) →
      ∀ i j, |comm U X i j| ≤ (m : ℝ) * (a * b)) := by sorry

end OMA.S_mo_301314_c2
