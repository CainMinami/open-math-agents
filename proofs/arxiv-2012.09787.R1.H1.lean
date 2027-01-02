import OMAReductions.R_arxiv_2012_09787_R1
import Mathlib

namespace OMA.Arxiv201209787Transfer

open OMA.S_arxiv_2012_09787 MvPolynomial

/-- A set cut out by polynomials in the coordinates alone is Diophantine. -/
theorem dioph_of_poly {R : Type} [CommRing R] {r m : ℕ} (S : (Fin r → R) → Prop)
    (G : Fin m → MvPolynomial (Fin r) R) (h : ∀ x, S x ↔ ∀ i, eval x (G i) = 0) :
    IsDiophantineSet R r S := by
  refine ⟨m, 0, fun i => rename (Fin.castAdd 0) (G i), fun x => ?_⟩
  have key : ∀ y : Fin 0 → R, (Fin.append x y) ∘ Fin.castAdd 0 = x :=
    fun y => funext fun j => Fin.append_left x y j
  rw [h x]
  constructor
  · intro hG
    refine ⟨Fin.elim0, fun i => ?_⟩
    rw [eval_rename, key]
    exact hG i
  · rintro ⟨y, hy⟩ i
    have hi := hy i
    rw [eval_rename, key] at hi
    exact hi

theorem one_ext {R : Type} (x y : Fin 1 → R) (h : x 0 = y 0) : x = y := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact h

theorem transfer (R : Type) [CommRing R] [CharZero R]
    (hS : IsDiophantineSet R 1 (fun x => ∃ z : ℤ, x 0 = (z : R))) :
    IsDiophantineInterpretableInt R := by
  refine ⟨1, fun x => ∃ z : ℤ, x 0 = (z : R), fun x y => x = y,
    fun x y z => x 0 + y 0 = z 0, fun x y z => x 0 * y 0 = z 0,
    fun z _ => (z : R), Nat.one_pos, hS, ?_, ?_, ?_, fun z => ⟨z, rfl⟩, ?_,
    fun x _ => rfl, fun x y _ _ h => h.symm, fun x y z _ _ _ h1 h2 => h1.trans h2,
    ?_, ?_, ?_⟩
  · refine dioph_of_poly _
      (fun _ : Fin 1 => X (Fin.castAdd 1 0) - X (Fin.natAdd 1 0)) fun v => ?_
    simp only [map_sub, eval_X, sub_eq_zero]
    constructor
    · intro h _
      exact congrFun h 0
    · intro h
      exact one_ext _ _ (h 0)
  · refine dioph_of_poly _
      (fun _ : Fin 1 => X (Fin.castAdd 1 (Fin.castAdd 1 0)) +
        X (Fin.castAdd 1 (Fin.natAdd 1 0)) - X (Fin.natAdd (1 + 1) 0)) fun v => ?_
    simp only [map_sub, map_add, eval_X, sub_eq_zero]
    constructor
    · intro h _
      exact h
    · intro h
      exact h 0
  · refine dioph_of_poly _
      (fun _ : Fin 1 => X (Fin.castAdd 1 (Fin.castAdd 1 0)) *
        X (Fin.castAdd 1 (Fin.natAdd 1 0)) - X (Fin.natAdd (1 + 1) 0)) fun v => ?_
    simp only [map_sub, map_mul, eval_X, sub_eq_zero]
    constructor
    · intro h _
      exact h
    · intro h
      exact h 0
  · rintro x ⟨z, hz⟩
    exact ⟨z, one_ext _ _ hz⟩
  · intro a b
    constructor
    · intro h
      have h0 : (a : R) = (b : R) := congrFun h 0
      exact_mod_cast h0
    · rintro rfl
      rfl
  · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    constructor
    · intro h
      refine ⟨a, b, c, one_ext _ _ ha, one_ext _ _ hb, one_ext _ _ hc, ?_⟩
      have hR : ((a + b : ℤ) : R) = (c : R) := by
        rw [Int.cast_add, ← ha, ← hb, ← hc]
        exact h
      exact_mod_cast hR
    · rintro ⟨a', b', c', ha', hb', hc', habc⟩
      rw [ha', hb', hc']
      show (a' : R) + b' = c'
      rw [← habc, Int.cast_add]
  · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    constructor
    · intro h
      refine ⟨a, b, c, one_ext _ _ ha, one_ext _ _ hb, one_ext _ _ hc, ?_⟩
      have hR : ((a * b : ℤ) : R) = (c : R) := by
        rw [Int.cast_mul, ← ha, ← hb, ← hc]
        exact h
      exact_mod_cast hR
    · rintro ⟨a', b', c', ha', hb', hc', habc⟩
      rw [ha', hb', hc']
      show (a' : R) * b' = c'
      rw [← habc, Int.cast_mul]

end OMA.Arxiv201209787Transfer

theorem OMA.solution : OMA.R_arxiv_2012_09787_R1.H1 :=
  fun R _ _ hS => OMA.Arxiv201209787Transfer.transfer R hS
