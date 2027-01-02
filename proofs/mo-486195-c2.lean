import OMAStatements.S_mo_486195_c2

open OMA.S_mo_486195_c2

private structure LeftMagma where
  val : ℕ

private instance : Mul LeftMagma where
  mul a _ := a

private structure RightMagma where
  val : ℕ

private instance : Mul RightMagma where
  mul _ b := b

private lemma eval_leftMagma (v : ℕ → LeftMagma) (t : FreeMagma ℕ) :
    eval v t = v (leftmost t) := by
  induction t with
  | ih1 a => rfl
  | ih2 t u ih _ =>
    change eval v t * eval v u = v (leftmost t)
    rw [ih]
    rfl

private lemma eval_rightMagma (v : ℕ → RightMagma) (t : FreeMagma ℕ) :
    eval v t = v (rightmost t) := by
  induction t with
  | ih1 a => rfl
  | ih2 t u _ ih =>
    change eval v t * eval v u = v (rightmost u)
    rw [ih]
    rfl

private lemma eval_of_left_id {M : Type} [Mul M] (h : ∀ a b : M, a * b = a)
    (v : ℕ → M) (t : FreeMagma ℕ) : eval v t = v (leftmost t) := by
  induction t with
  | ih1 a => rfl
  | ih2 t u ih _ =>
    change eval v t * eval v u = v (leftmost t)
    rw [h, ih]

private lemma eval_of_right_id {M : Type} [Mul M] (h : ∀ a b : M, a * b = b)
    (v : ℕ → M) (t : FreeMagma ℕ) : eval v t = v (rightmost t) := by
  induction t with
  | ih1 a => rfl
  | ih2 t u _ ih =>
    change eval v t * eval v u = v (rightmost u)
    rw [h, ih]

theorem OMA.solution : type_of% @OMA.S_mo_486195_c2.main := by
  dsimp only
  set x : FreeMagma ℕ := FreeMagma.of 0
  set y : FreeMagma ℕ := FreeMagma.of 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ hS v
    have h1 := hS (x, x * y) (by simp) v
    have h2 := hS (x * y, y) (by simp) v
    exact h1.trans h2
  · intro hImp
    have hsat := hImp LeftMagma (fun e he v => by
      simp only [Set.mem_singleton_iff] at he
      subst he
      rfl)
    have hv := hsat (fun n => ⟨n⟩)
    have : (⟨0⟩ : LeftMagma) = ⟨1⟩ := hv
    cases this
  · intro hImp
    have hsat := hImp RightMagma (fun e he v => by
      simp only [Set.mem_singleton_iff] at he
      subst he
      rfl)
    have hv := hsat (fun n => ⟨n⟩)
    have : (⟨0⟩ : RightMagma) = ⟨1⟩ := hv
    cases this
  · intro t u
    constructor
    · intro hImp
      have hsat := hImp LeftMagma (fun e he v => by
        simp only [Set.mem_singleton_iff] at he
        subst he
        rfl)
      have hv := hsat (fun n => ⟨n⟩)
      rw [eval_leftMagma, eval_leftMagma] at hv
      exact congrArg LeftMagma.val hv
    · intro hlm M _ hS v
      have hid : ∀ a b : M, a * b = a := fun a b =>
        (hS (x, x * y) (by simp) (fun n => if n = 0 then a else b)).symm
      rw [eval_of_left_id hid, eval_of_left_id hid, hlm]
  · intro t u
    constructor
    · intro hImp
      have hsat := hImp RightMagma (fun e he v => by
        simp only [Set.mem_singleton_iff] at he
        subst he
        rfl)
      have hv := hsat (fun n => ⟨n⟩)
      rw [eval_rightMagma, eval_rightMagma] at hv
      exact congrArg RightMagma.val hv
    · intro hrm M _ hS v
      have hid : ∀ a b : M, a * b = b := fun a b =>
        hS (x * y, y) (by simp) (fun n => if n = 0 then a else b)
      rw [eval_of_right_id hid, eval_of_right_id hid, hrm]
