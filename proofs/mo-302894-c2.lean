import OMAStatements.S_mo_302894_c2
import Mathlib

open OMA.S_mo_302894_c2

namespace OMA.P_mo_302894_c2

private lemma monodromy_gauge {R : Type*} [CommRing R] {n : ℕ}
    (A G Ginv : ℕ → Matrix (Fin n) (Fin n) R)
    (hright : ∀ i, G i * Ginv i = 1)
    (hleft : ∀ i, Ginv i * G i = 1) :
    ∀ m : ℕ, monodromy (fun i => G (i + 1) * A i * Ginv i) m =
      G m * monodromy A m * Ginv 0 := by
  intro m
  induction m with
  | zero =>
    simp [monodromy, hright 0]
  | succ m ih =>
    simp only [monodromy, ih]
    calc G (m + 1) * A m * Ginv m * (G m * monodromy A m * Ginv 0)
        = G (m + 1) * A m * ((Ginv m * G m) * monodromy A m) * Ginv 0 := by
            simp only [Matrix.mul_assoc]
      _ = G (m + 1) * (A m * monodromy A m) * Ginv 0 := by
            rw [hleft m, Matrix.one_mul]
            simp only [Matrix.mul_assoc]

end OMA.P_mo_302894_c2

open OMA.P_mo_302894_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_302894_c2.main := by
  intro R _ n k A G Ginv hper hright hleft
  dsimp only
  have hconj : monodromy (fun i => G (i + 1) * A i * Ginv i) k =
      G 0 * monodromy A k * Ginv 0 := by
    rw [monodromy_gauge A G Ginv hright hleft k, hper]
  refine ⟨hconj, ?_, ?_, ?_⟩
  · rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hleft 0, Matrix.one_mul]
  · rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hright 0, Matrix.det_one, one_mul]
  · rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hleft 0, Matrix.one_mul]
