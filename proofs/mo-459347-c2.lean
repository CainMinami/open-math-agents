import OMAStatements.S_mo_459347_c2

open OMA.S_mo_459347_c2

private noncomputable def readZero : C(JoinSpace Bool 0, Bool) := by
  have h : ∀ a b : Simplex 0 × (Fin 1 → Bool), samePoint a b → a.2 0 = b.2 0 := by
    intro a b hab
    apply hab.2
    have he := a.1.property.2
    simp at he
    rw [he]
    exact zero_lt_one
  exact ⟨Quot.lift (fun a => a.2 0) h, continuous_quot_lift h
    ((continuous_apply 0).comp continuous_snd)⟩

private noncomputable def vertex {n : ℕ} (i : Fin (n+1)) : Simplex n :=
  ⟨fun j => if i = j then 1 else 0, by
    constructor
    · intro j
      by_cases h : i = j <;> simp [h]
    · simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459347_c2.main) := by
  intro h
  obtain ⟨D, _⟩ := h Bool false
  let g : Arrow 1 0 := ⟨fun _ => 0, monotone_const⟩
  let y : Fin 2 → Bool := ![false, true]
  let F : Simplex 1 → Bool := fun t => readZero (D.act g (point t y))
  have hc : Continuous F := readZero.continuous.comp ((D.act g).continuous.comp
    (continuous_quot_mk.comp (continuous_id.prodMk continuous_const)))
  have hv (i : Fin 2) : F (vertex i) = y i := by
    let f : Arrow 0 1 := ⟨fun _ => i, monotone_const⟩
    let t : Simplex 0 := vertex 0
    let x : Fin 1 → Bool := fun _ => y i
    have hp : pushes f t (vertex i) := by
      intro j
      simp [f, t, vertex]
    have hid : g.comp f = OrderHom.id := by
      apply OrderHom.ext
      funext j
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    change readZero (D.act g (point (vertex i) y)) = _
    rw [← D.faces f (by intro a b _; omega) t (vertex i) x y hp
      (fun _ => rfl), D.comp, hid, D.unit]
    rfl
  let _ : PreconnectedSpace (Simplex 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have e := isPreconnected_univ.constant hc.continuousOn
    (Set.mem_univ (vertex (n := 1) 0)) (Set.mem_univ (vertex (n := 1) 1))
  rw [hv, hv] at e
  exact Bool.false_ne_true e
