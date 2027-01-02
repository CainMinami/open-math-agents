import OMAStatements.S_mo_263675_c2

open OMA.S_mo_263675_c2

theorem OMA.solution : type_of% @OMA.S_mo_263675_c2.main := by
  classical
  intro E _ _ _ hd Q hsk hnd U z ho hz h01 h02 s hs
  have hzA := (hz.analyticOnNhd ho) s hs
  have hdiff0 := hzA.differentiableAt.hasDerivAt
  have hdiff2 := hzA.deriv.deriv.differentiableAt.hasDerivAt
  have hq := Q.hasFDerivAt.comp_hasDerivAt s hdiff0
  have hp := hq.clm_apply hdiff2
  let a := z s
  let b := deriv z s
  let c := deriv (deriv z) s
  let d := deriv (deriv (deriv z)) s
  let v : Fin 4 → E := ![a,b,c,d]
  change LinearIndependent ℂ v ↔ Q a d ≠ 0
  have hzero (x : E) : Q x x = 0 := by
    have h := hsk x x
    linear_combination h / 2
  have hac : Q a c = 0 := h02 s hs
  have hab : Q a b = 0 := h01 s hs
  have hrel : Q b c + Q a d = 0 := by
    have he : (fun t ↦ Q (z t) (deriv (deriv z) t)) =ᶠ[nhds s] fun _ ↦ 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, ho.mem_nhds hs, h02⟩
    exact hp.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq he)
  constructor
  · intro hi had
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
      hi.span_eq_top_of_card_eq_finrank (by simpa using hd.symm)
    have ha : a = 0 := hnd a fun x ↦ by
      have hx : x ∈ Submodule.span ℂ (Set.range v) := hspan ▸ Submodule.mem_top
      have hle : Submodule.span ℂ (Set.range v) ≤ LinearMap.ker (Q a).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change Q a (v i) = 0
        fin_cases i
        · exact hzero a
        · exact hab
        · exact hac
        · exact had
      exact hle hx
    exact hi.ne_zero (0 : Fin 4) ha
  · intro had
    have hbc : Q b c ≠ 0 := by
      intro h
      exact had (by simpa [h] using hrel)
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simp only [Fin.sum_univ_four] at hw
    change w 0 • a + w 1 • b + w 2 • c + w 3 • d = 0 at hw
    have eval (x : E) := congrArg (Q x) hw
    have h3 : w 3 = 0 := by
      simpa [map_add, map_smul, smul_eq_mul, hzero, hab, hac, had] using eval a
    have h2 : w 2 = 0 := by
      have hba : Q b a = 0 := by rw [hsk b a, hab, neg_zero]
      simpa [map_add, map_smul, smul_eq_mul, hzero, hba, hbc, h3] using eval b
    have h1 : w 1 = 0 := by
      have hca : Q c a = 0 := by rw [hsk c a, hac, neg_zero]
      have hcb : Q c b ≠ 0 := by rwa [hsk c b, neg_ne_zero]
      simpa [map_add, map_smul, smul_eq_mul, hzero, hca, hcb, h2, h3] using eval c
    have h0 : w 0 = 0 := by
      have hda : Q d a ≠ 0 := by rwa [hsk d a, neg_ne_zero]
      simpa [map_add, map_smul, smul_eq_mul, hda, h1, h2, h3] using eval d
    fin_cases i <;> assumption
