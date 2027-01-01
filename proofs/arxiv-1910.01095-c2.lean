import OMAStatements.S_arxiv_1910_01095_c2
import Mathlib

namespace OMA.P_arxiv_1910_01095_c2

open OMA.S_arxiv_1910_01095_c2

/-- A polynomial in one variable, written as an `MvPolynomial (Fin 1)`, evaluates like its
univariate image. -/
lemma eval_fin_one (f : MvPolynomial (Fin 1) ℂ) (w : Fin 1 → ℂ) :
    MvPolynomial.eval w f =
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) f).eval (w 0) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, Polynomial.eval_mul,
      Polynomial.eval_X, hp]
    rw [Subsingleton.elim i 0]

/-- An infinite algebraic subset of `ℂ¹` is everything. -/
lemma infinite_alg_eq_univ (k : ℕ) (hk : k = 1) (V : Set (Fin k → ℂ)) (hV : IsAlgebraicSet V)
    (hinf : V.Infinite) (z : Fin k → ℂ) : z ∈ V := by
  subst hk
  obtain ⟨T, rfl⟩ := hV
  intro f hf
  set q := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) f with hq
  have hroots : Set.Infinite {x : ℂ | q.IsRoot x} := by
    have himg : (fun w : Fin 1 → ℂ => w 0) '' {z | ∀ f ∈ T, MvPolynomial.eval z f = 0} ⊆
        {x : ℂ | q.IsRoot x} := by
      rintro x ⟨w, hw, rfl⟩
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def]
      rw [← eval_fin_one]
      exact hw f hf
    refine Set.Infinite.mono himg (Set.Infinite.image ?_ hinf)
    intro a _ b _ hab
    funext i
    rw [Subsingleton.elim i 0]
    exact hab
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hroots
  rw [eval_fin_one, ← hq, hq0, Polynomial.eval_zero]

end OMA.P_arxiv_1910_01095_c2

open OMA.S_arxiv_1910_01095_c2 OMA.P_arxiv_1910_01095_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_01095_c2.main := by
  intro m widths hw p
  constructor
  · rintro ⟨V, hV, hvan⟩
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have := hvan (fun i j => x ⟨i, j⟩)
      (fun i => infinite_alg_eq_univ (widths i) (hw i) (V i) (hV i).1 (hV i).2 _)
    exact this
  · rintro rfl
    refine ⟨fun _ => Set.univ, fun i => ⟨⟨∅, by simp⟩, ?_⟩, fun t _ => by simp⟩
    haveI : Nonempty (Fin (widths i)) := ⟨⟨0, by rw [hw i]; norm_num⟩⟩
    exact Set.infinite_univ
