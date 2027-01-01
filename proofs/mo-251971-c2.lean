import OMAStatements.S_mo_251971_c2
open MvPolynomial OMA.S_mo_251971_c2

private noncomputable def lin (a b : ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 0 + C a * X 1 + C b * X 2

private theorem degLin (a b : ℂ) : (lin a b).totalDegree = 1 := by
  apply Nat.le_antisymm
  · unfold lin
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  · by_contra! h
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega : (lin a b).totalDegree ≤ 0))
    have h₁ := congrArg (eval ![(1 : ℂ),0,0]) e
    have h₀ := congrArg (eval ![(0 : ℂ),0,0]) e
    simp [lin] at h₁ h₀

private theorem distinctLin {a b c d : ℂ} (h : a ≠ c) :
    ¬ Associated (lin a b) (lin c d) := by
  intro he
  obtain ⟨q, eq⟩ := he.dvd
  have t := congrArg (eval ![-a,1,0]) eq
  simp [lin] at t
  apply h
  linear_combination -t

private def tab : Fin 3 → Fin 3 → Fin 3 := fun i j => i - j

private theorem pattern : FrobeniusPattern (tableDet tab) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  let a := (s - 1) / 2
  let b := -1 - a
  have ha : a ^ 2 + a + 1 = 0 := by
    unfold a
    linear_combination hs / 4
  have h1 : a ≠ 1 := by intro e; rw [e] at ha; norm_num at ha
  have h2 : b ≠ 1 := by
    intro e
    have t : a = -2 := by unfold b at e; linear_combination -e
    rw [t] at ha
    norm_num at ha
  have h3 : a ≠ b := by
    intro e
    have t : a = -1/2 := by unfold b at e; linear_combination e / 2
    rw [t] at ha
    norm_num at ha
  let u : Fin 3 → ℂ := ![1,a,b]
  let v : Fin 3 → ℂ := ![1,b,a]
  refine ⟨3, fun i => lin (u i) (v i), ?_, ?_, ?_⟩
  · intro i
    apply irreducible_of_totalDegree_eq_one (degLin _ _)
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    have hz : lin (u i) (v i) = 0 := by
      ext m
      simpa using hx m
    have := degLin (u i) (v i)
    simp [hz] at this
  · intro i j hij
    apply distinctLin
    fin_cases i <;> fin_cases j <;> simp_all [u, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · rw [Fin.prod_univ_three]
    refine (Matrix.det_fin_three (Matrix.of fun i j => (X (tab i j) : MvPolynomial (Fin 3) ℂ))).trans ?_
    simp only [degLin, pow_one]
    let x : MvPolynomial (Fin 3) ℂ := X 0
    let y : MvPolynomial (Fin 3) ℂ := X 1
    let z : MvPolynomial (Fin 3) ℂ := X 2
    change x*x*x - x*z*y - z*y*x + z*z*z + y*y*y - y*x*z =
      lin 1 1 * lin a b * lin b a
    have eq : (C a : MvPolynomial (Fin 3) ℂ)^2 + C a + 1 = 0 := by
      simpa using congrArg (C : ℂ →+* MvPolynomial (Fin 3) ℂ) ha
    simp only [lin, b, map_one, map_sub, map_neg]
    unfold x y z
    linear_combination (X 0 + X 1 + X 2) * (X 1 - X 2)^2 * eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971_c2.main) := by
  intro h
  have latin : IsLatin tab := by
    unfold IsLatin Function.Bijective Function.Injective Function.Surjective
    decide
  obtain ⟨σ, G, e⟩ := h 3 tab (by decide) latin pattern
  have fixed : ∀ j, tab (σ G.one) j = j := fun j => (e G.one j).trans (G.one_mul j)
  exact (show ∀ i, ¬ ∀ j, tab i j = j by decide) _ fixed
