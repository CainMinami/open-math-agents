import OMAStatements.S_mo_395384_c2

open Projectivization
namespace OMA.S_mo_395384_c2

variable {r : ℕ} {d : Fin r → ℕ}

private theorem coord {n : ℕ} (a : Projectivization ℂ (V n)) :
    ∃ k, a.rep k ≠ 0 := by
  by_contra! h
  exact a.rep_nonzero (funext h)

private theorem minors {n : ℕ} (a : Projectivization ℂ (V n)) (u : V n) :
    (∀ j k, u j * a.rep k = u k * a.rep j) ↔
      ∀ h : u ≠ 0, a = mk ℂ u h := by
  constructor
  · intro H h
    obtain ⟨k, hk⟩ := coord a
    symm
    refine (mk_eq_mk_iff' ℂ u a.rep h a.rep_nonzero).2 ?_ |>.trans (mk_rep a)
    refine ⟨u k / a.rep k, ?_⟩
    ext j
    change u k / a.rep k * a.rep j = u j
    rw [div_mul_eq_mul_div, div_eq_iff hk, H j k]
  · intro H j k
    by_cases h : u = 0
    · simp [h]
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ u a.rep h a.rep_nonzero).1
      ((H h).symm.trans (mk_rep a).symm)
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem fiber (v : Blocks d) (hv : v ≠ 0) (a : Base d) :
    incidence a (mk ℂ v hv) ↔ ∀ i (h : v i ≠ 0), a i = mk ℂ (v i) h := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
  unfold incidence
  rw [← hc]
  apply forall_congr'
  intro i
  rw [← minors (a i) (v i)]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_right_inj' c.ne_zero]

private def embedBlocks (x : Blocks d) : (Fin r → ℂ) →ₗ[ℂ] Blocks d where
  toFun := scaleBlocks x
  map_add' := by
    intro u v
    funext i
    exact add_smul (u i) (v i) (x i)
  map_smul' := by
    intro c u
    funext i
    exact mul_smul c (u i) (x i)

end OMA.S_mo_395384_c2

open OMA.S_mo_395384_c2

theorem OMA.solution : type_of% @OMA.S_mo_395384_c2.main := by
  classical
  intro r d
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, fiber v hv⟩
    let a : Base d := fun i => if h : v i ≠ 0 then mk ℂ (v i) h
      else mk ℂ (fun _ : Fin (d i + 1) => (1 : ℂ)) (by
        intro e
        exact one_ne_zero (congrFun e 0))
    refine ⟨a, (fiber v hv a).2 ?_⟩
    intro i hi
    simp [a, hi]
  · intro a
    choose j hj using fun i => coord (a i)
    let x : Blocks d := fun i => ((a i).rep (j i))⁻¹ • (a i).rep
    have hx : ∀ i, x i (j i) = 1 := fun i => inv_mul_cancel₀ (hj i)
    refine ⟨j, x, hx, ?_⟩
    intro i
    have h : x i ≠ 0 := by
      intro e
      exact one_ne_zero ((hx i).symm.trans (congrFun e (j i)))
    refine ⟨h, ?_⟩
    symm
    exact ((mk_eq_mk_iff' ℂ (x i) (a i).rep h (a i).rep_nonzero).2
      ⟨((a i).rep (j i))⁻¹, rfl⟩).trans (mk_rep _)
  · intro j x hx a ha
    let f := embedBlocks x
    have left : Function.LeftInverse (selectCoords j) f := by
      intro t
      funext i
      change t i * x i (j i) = t i
      rw [hx, mul_one]
    have inj := left.injective
    let F := Projectivization.map f inj
    have forward (t : Fin r → ℂ) (ht : t ≠ 0) :
        ∃ h : scaleBlocks x t ≠ 0, F (mk ℂ t ht) = mk ℂ (scaleBlocks x t) h :=
      ⟨show f t ≠ 0 from fun e => ht (inj (e.trans (map_zero f).symm)), rfl⟩
    have backward (v : Blocks d) (hv : v ≠ 0) (H : incidence a (mk ℂ v hv)) :
        ∃ h : selectCoords j v ≠ 0, F (mk ℂ (selectCoords j v) h) = mk ℂ v hv := by
      have eq : scaleBlocks x (selectCoords j v) = v := by
        funext i
        change v i (j i) • x i = v i
        by_cases hi : v i = 0
        · simp [hi]
        obtain ⟨h, e⟩ := ha i
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℂ (v i) (x i) hi h).1
          (((fiber v hv a).1 H i hi).symm.trans e)
        rw [← hc, Pi.smul_apply, smul_eq_mul, hx, mul_one]
      have hn : selectCoords j v ≠ 0 := by
        intro e
        apply hv
        rw [← eq, e]
        exact map_zero f
      obtain ⟨h, he⟩ := forward _ hn
      refine ⟨hn, he.trans ?_⟩
      exact (mk_eq_mk_iff' ℂ _ _ h hv).2 ⟨1, (one_smul ℂ v).trans eq.symm⟩
    refine ⟨F, Projectivization.map_injective f inj, ?_, forward, backward⟩
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Projectivization.ind with
      | h t ht =>
        obtain ⟨h, he⟩ := forward t ht
        change incidence a (F (mk ℂ t ht))
        rw [he, fiber]
        intro i hi
        obtain ⟨hxi, e⟩ := ha i
        exact e.trans ((mk_eq_mk_iff' ℂ _ _ hi hxi).2 ⟨t i, rfl⟩).symm
    · intro hz
      change incidence a z at hz
      obtain ⟨h, he⟩ := backward z.rep z.rep_nonzero (by rwa [mk_rep])
      exact ⟨_, he.trans (mk_rep z)⟩
