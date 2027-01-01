import OMAStatements.S_mo_418461_c2

open OMA.S_mo_418461_c2

private def J : Mat 3 := !![0,1,0; 0,0,1; 0,0,0]
private noncomputable def L (t : ℂ) : Mat 3 := !![0,t,0; -1,0,t; 0,1,0]

private lemma bound :
    Module.finrank ℂ (Subalgebra.centralizer ℂ ({J} : Set (Mat 3))) ≤ 3 := by
  let C := Subalgebra.centralizer ℂ ({J} : Set (Mat 3))
  let f : C →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun a => a.val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro a ha
    have h := (Subalgebra.mem_centralizer_iff ℂ).mp a.property J (by simp)
    have row : ∀ j, a.val 0 j = 0 := congrFun ha
    have next (i k : Fin 3) (hi : J i = Pi.single k 1)
        (hz : ∀ j, a.val i j = 0) (j : Fin 3) : a.val k j = 0 := by
      have e := congrFun (congrFun h i) j
      simp [Matrix.mul_apply, hi, hz, Pi.single_apply] at e
      exact e
    have r := next 0 1 (by funext j; fin_cases j <;> simp [J]) row
    have s := next 1 2 (by funext j; fin_cases j <;> simp [J]) r
    apply Subtype.ext
    ext i j
    fin_cases i
    · exact row j
    · exact r j
    · exact s j
  simpa [C] using LinearMap.finrank_le_finrank_of_injective inj

private lemma line_mem (t : ℂ) : L t ∈ slice 3 J (L 0) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, L, Matrix.mul_apply, Fin.sum_univ_succ]
  · refine ⟨3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418461_c2.main) := by
  classical
  intro H
  have hn : IsNilpotent J := by
    refine ⟨3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  have hr : (J * L 0 - L 0 * J + 1).rank = 1 := by
    have e : J * L 0 - L 0 * J + 1 =
        Matrix.diagonal (fun i : Fin 3 => if i = 1 then (3 : ℂ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [J, L, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.diagonal_apply]
    rw [e, Matrix.rank_diagonal]
    simp
  have hd := H 3 J (L 0) hn hr
  rw [Nat.sub_eq_zero_of_le bound] at hd
  have bad : 1 ≤ (0 : ℕ) := by
    apply hd.2
    refine ⟨fun _ => (0,1), ?_⟩
    intro p hp
    apply MvPolynomial.funext
    intro u
    rw [map_zero]
    have eq : u = fun _ : Fin 1 => L (u 0) 0 1 := by
      funext i
      fin_cases i
      rfl
    exact eq.symm ▸ hp _ (line_mem (u 0))
  omega
