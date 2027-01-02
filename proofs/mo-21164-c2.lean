import OMAStatements.S_mo_21164_c2
open OMA.S_mo_21164_c2
namespace IRFProof

variable {X Y : Type} [Fintype Y] [DecidableEq Y]

theorem glue (f : X → Y) (M : Matrix Y Y ℂ) (x y : X) :
    (wire f * M * (wire f).transpose) x y = M (f x) (f y) := by
  simp [Matrix.mul_apply, wire, ite_mul, mul_ite]

theorem row {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} [NeZero n]
    (W : Fin n → Weight A) (u v : Row n A) :
    strip W u v = ∏ j, (W j (u j) (u (j+1)) (v (j+1)) (v j) : ℂ) := by
  unfold strip
  rw [glue]
  rfl

variable {k : ℕ} [Fintype X]

theorem splitSum (F : (Fin (k+1) → X) → ℂ) :
    ∑ s, F s = ∑ x : X, ∑ t : Fin k → X, F (Fin.cons x t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => X)).sum_comp F, Fintype.sum_prod_type]
  rfl

omit [Fintype X] in
theorem shift (x y : X) (t : Fin k → X) :
    Fin.snoc (α := fun _ => X) (Fin.cons x t) y =
      Fin.cons (α := fun _ => X) x (Fin.snoc t y) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]


theorem paths (M : Fin (k+1) → Matrix X X ℂ) (x y : X) :
    stack k M x y = ∑ t : Fin k → X, ∏ i : Fin (k+1),
      M i (Fin.cons (α := fun _ => X) x t i) (Fin.snoc (α := fun _ => X) t y i) := by
  induction k generalizing x with
  | zero =>
    have h (t : Fin 0 → X) : Fin.snoc (α := fun _ => X) t y 0 = y :=
      Fin.snoc_last (α := fun _ => X) y t
    simp [stack, h]
  | succ k ih =>
    rw [stack, Matrix.mul_apply, splitSum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [shift, Fin.prod_univ_succ (n := k+1)]
    simp only [Fin.cons_zero, Fin.cons_succ]

theorem close (M : Fin (k+1) → Matrix X X ℂ) :
    (stack k M).trace = ∑ s : Fin (k+1) → X, ∏ i, M i (s i) (rotate s i) := by
  rw [splitSum, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, paths]
  simp [rotate]

omit [Fintype X] in
theorem compose {Z : Type} [DecidableEq Z] (f : X → Y) (g : Y → Z) :
    wire f * wire g = wire (g ∘ f) := by
  ext x z : 2
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [wire]
  · intro b _ hb
    simp [wire, Ne.symm hb]
  · simp

theorem copies {A : Type} [DecidableEq A] (n : ℕ) :
    parallel (fun _ : Fin n => wire (fun a : A => (a,a))) =
      wire (fun x : Row n A => fun i => (x i, x i)) := by
  ext x y : 2
  by_cases h : (fun i => (x i, x i)) = y
  · subst y
    simp [parallel, wire]
  · simp only [parallel, Matrix.of_apply, wire, if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end IRFProof

open IRFProof

theorem OMA.solution : type_of% @OMA.S_mo_21164_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z _ _ _ f g
    exact compose f g
  · intro I X Y Z _ _ _ M N
    ext x z : 2
    simp only [Matrix.mul_apply, parallel, Matrix.of_apply, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (κ := fun _ : I => Y)
      (fun i y => M i (x i) y * N i y (z i))).symm
  · intro A _ _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      ext a b : 2
      simp [wire, Matrix.mul_apply, Matrix.one_apply]
    · intro M N a b c d e f
      rw [glue]
      rfl
    · intro n _
      refine ⟨?_, ?_, row, ?_⟩
      · let back : (Fin n → A × A) → Fin n → A × A :=
          fun x j => ((x j).1, (x (j - 1)).2)
        have l : Function.LeftInverse back route := by
          intro x
          funext j
          simp [back, route]
        have r : Function.RightInverse back route := by
          intro x
          funext j
          simp [back, route]
        exact ⟨l.injective, r.surjective⟩
      · rw [copies, compose]
        rfl
      intro m W
      rw [close]
      simp only [row]
