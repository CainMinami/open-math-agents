import OMAStatements.S_mo_244457_c2

open OMA.S_mo_244457_c2

private theorem frames (x : Circle) :
    Function.Bijective (coord₀ x) ∧ Function.Bijective (coord₁ x) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f g h
    apply Subtype.ext
    funext p
    obtain ⟨_, rfl⟩ := p
    exact h
  · intro z
    exact ⟨⟨fun _ => z, LinearMap.mem_ker.mpr (by funext; exact sub_self _)⟩, rfl⟩
  · intro f g
    obtain ⟨a, rfl⟩ := (LinearMap.range (δ x)).mkQ_surjective f
    obtain ⟨b, rfl⟩ := (LinearMap.range (δ x)).mkQ_surjective g
    intro h
    apply congrArg (LinearMap.range (δ x)).mkQ
    funext e
    obtain ⟨_, rfl⟩ := e
    exact h
  · intro z
    exact ⟨(LinearMap.range (δ x)).mkQ (fun _ => z), rfl⟩

private theorem parallelFrame (x y : Circle) :
    gm₀ x y (unit₀ y) = unit₀ x ∧ gm₁ x y (unit₁ y) = unit₁ x :=
  ⟨rfl, rfl⟩

private theorem connection (x : Circle) (u : ℝ) : A₀ x u = 0 ∧ A₁ x u = 0 := by
  unfold A₀ A₁ nabla
  simp only [(parallelFrame _ _).1, (parallelFrame _ _).2, deriv_const, and_self]

private theorem lineCharacter (A : Circle → ℝ → ℂ) (h : ∀ x u, A x u = 0)
    (k : ℕ) (x : Circle) (v : Fin (k*2) → ℝ) :
    component A k x v = if k = 0 then 1 else 0 := by
  have flat (p : Circle) (u w : ℝ) : curvature A p u w = 0 := by
    simp [curvature, h]
  cases k with
  | zero => simp [component]
  | succ n => simp [component, flat]

theorem OMA.solution : type_of% @OMA.S_mo_244457_c2.main := by
  refine ⟨frames, parallelFrame, connection, ?_⟩
  intro k x v
  rw [lineCharacter A₀ (fun p u => (connection p u).1),
      lineCharacter A₁ (fun p u => (connection p u).2)]
  split <;> norm_num
