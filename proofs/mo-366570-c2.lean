import OMAStatements.S_mo_366570_c2

open OMA.S_mo_366570_c2
noncomputable section
namespace Obstruction

private def b (x y : V 4) : V 4 :=
  ![0, 0, 0, x 3 * y 0 - x 0 * y 3]

private def c (t : ℝ) (x y : V 4) : V 4 :=
  ![t * (x 0 * y 1 - x 1 * y 0), x 1 * y 2 - x 2 * y 1, 0, 0]

private theorem hb : Binary b := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> funext i <;> fin_cases i <;>
    simp [b] <;> ring

private theorem lie : ∀ x y z, jac b x y z = 0 := by
  intros
  funext i
  fin_cases i <;> simp [jac, b]
  ring

private theorem hc (t : ℝ) : Binary (c t) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> funext i <;> fin_cases i <;>
    simp [c] <;> ring

private theorem line (t : ℝ) (x y z : V 4) :
    jac (c t) x y z = t • jac (c 1) x y z := by
  funext i
  fin_cases i <;> simp [jac, c] <;> ring

private def X : Fin 4 → V 4 :=
  ![![0,0,0,1], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0]]

private theorem witness (J : C 4 3)
    (hj : ∀ x, J x = jac (c 1) (x 0) (x 1) (x 2)) :
    ce b J X 3 = 1 := by
  have kill (u v y z : V 4) : jac (c 1) (b u v) y z = 0 := by
    funext i
    fin_cases i <;> simp [jac, b, c]
  have last (x : Fin 3 → V 4) : J x 3 = 0 := by
    rw [hj]
    simp [jac, c]
  unfold ce
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : Fin 4 =>
    ∑ j : Fin 3, if i < i.succAbove j then
      (-1 : ℝ) ^ (i.val + (i.succAbove j).val) •
        J (Fin.cons (α := fun _ => V 4) (b (X i) (X (i.succAbove j)))
          (X ∘ i.succAbove ∘ j.succAbove)) else 0)]
  · rw [add_zero, Finset.sum_eq_single (0 : Fin 4)]
    · simp only [Fin.val_zero, pow_zero, one_smul, hj]
      change b (X 0) (jac (c 1) (X 1) (X 2) (X 3)) 3 = 1
      norm_num [jac, c, b, X, Matrix.cons_val_three, Matrix.cons_val_two,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    · intro i _ hi
      have h : X i 3 = 0 := by
        fin_cases i
        · exact (hi rfl).elim
        · rfl
        · rfl
        · rfl
      have hz (x : Fin 3 → V 4) : b (X i) (J x) = 0 := by
        funext p
        fin_cases p <;> simp [b, h, last]
      rw [hz, smul_zero]
    · simp
  · intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    · rw [hj, Fin.cons_zero, kill, smul_zero]
    · rfl

end Obstruction

open Obstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366570_c2.main) := by
  intro h
  obtain ⟨F, hJ, hF⟩ := h 4 b hb lie
  obtain ⟨J, hj, _⟩ := hJ (c 1) (hc 1)
  have vanish : F 0 ∘ (fun t : ℝ => t • J) = fun _ => 0 := by
    funext t
    obtain ⟨K, hk, hz⟩ := hJ (c t) (hc t)
    have heq : K = t • J := by
      apply ContinuousAlternatingMap.ext
      intro x
      rw [hk, line]
      change _ = t • J x
      rw [hj]
    rw [heq] at hz
    exact hz
  obtain ⟨hs, _, hd, _⟩ := hF 0
  have hf : HasFDerivAt (F 0) (fderiv ℝ (F 0) 0) ((0 : ℝ) • J) := by
    rw [zero_smul]
    exact (hs.differentiable (by simp) _).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => t • J) J 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const J
  have hh := hf.comp_hasDerivAt (0 : ℝ) ht
  rw [vanish] at hh
  have hz := hh.unique (hasDerivAt_const (0 : ℝ) (0 : C 4 4))
  have hw := witness J hj
  rw [← hd J X, hz] at hw
  exact zero_ne_one (show (0 : ℝ) = 1 from hw)
