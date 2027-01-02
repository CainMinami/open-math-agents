import OMAStatements.S_mo_261861_c2

open OMA.S_mo_261861_c2

theorem OMA.solution : type_of% @OMA.S_mo_261861_c2.main := by
  intro n m hm w hw
  let : NeZero m := ⟨by omega⟩
  let rotate (g : rootsOfUnity m ℂ) (x : Sphere n) : Sphere n :=
    ⟨WithLp.toLp 2 (fun i => g.val.val ^ w i * x.val i), by
      have hx := x.property
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx ⊢
      simpa only [WithLp.ofLp_toLp, norm_mul, norm_pow,
        Complex.norm_eq_one_of_mem_rootsOfUnity g.property, one_pow, one_mul] using hx⟩
  let : MulAction (rootsOfUnity m ℂ) (Sphere n) := {
    smul := rotate
    one_smul := by
      intro x
      apply Subtype.ext
      ext i
      change (1 : ℂ) ^ w i * x.val i = x.val i
      simp
    mul_smul := by
      intro g h x
      apply Subtype.ext
      ext i
      change (g.val.val * h.val.val) ^ w i * x.val i =
        g.val.val ^ w i * (h.val.val ^ w i * x.val i)
      rw [mul_pow, mul_assoc] }
  let : ContinuousConstSMul (rootsOfUnity m ℂ) (Sphere n) := by
    constructor
    intro g
    change Continuous (rotate g)
    unfold rotate
    fun_prop
  let : IsCancelSMul (rootsOfUnity m ℂ) (Sphere n) := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro g x h
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! hz
      have he : x.val = 0 := by ext i; exact hz i
      have hx := mem_sphere_zero_iff_norm.mp x.property
      simp [he] at hx
    have he := congrArg (fun y : Sphere n => y.val i) h
    change g.val.val ^ w i * x.val i = x.val i at he
    have hp : g.val.val ^ w i = 1 :=
      mul_right_cancel₀ hi (he.trans (one_mul _).symm)
    apply Subtype.ext
    apply Units.ext
    change g.val.val = 1
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_one
    rw [← (hw i).gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hp)
      (orderOf_dvd_iff_pow_eq_one.mpr ((mem_rootsOfUnity' m g.val).mp g.property))
  have hc := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := rootsOfUnity m ℂ) (E := Sphere n)
  refine ⟨_, _, _, hc.isCoveringMap, hc.surjective, ?_, ?_⟩
  · intro b
    obtain ⟨x, hx⟩ := hc.surjective b
    exact (Nat.card_congr (hc.fiberEquivGroup (x := b) ⟨x, hx⟩)).trans
      (Complex.card_rootsOfUnity m)
  · intro x y
    rw [hc.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun i => rfl⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, Subtype.ext ?_⟩
      ext i
      exact (hg i).symm
