import OMAStatements.S_mo_384907_c2

open OMA.S_mo_384907_c2

private theorem ratio_pow {k G : Type} [Field k] [Group G]
    (α : G → G → kˣ) (h : Multiplier α) (x a : G) (hx : Commute x a) (n : ℕ) :
    α x (a ^ n) / α (a ^ n) x = (α x a / α a x) ^ n := by
  induction n with
  | zero => simp [(h.2 x).1, (h.2 x).2]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    have h₁ := h.1 x (a ^ n) a
    have h₂ := h.1 (a ^ n) a x
    have h₃ := h.1 (a ^ n) x a
    rw [(hx.pow_right n).eq] at h₁
    rw [hx.eq] at h₃
    rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    refine mul_right_cancel (show _ * α (a ^ n) a = _ * α (a ^ n) a from ?_)
    calc
      _ = (α x (a ^ n * a) * α (a ^ n) a) * α (a ^ n) x * α a x := by ac_rfl
      _ = α x (a ^ n) * (α (a ^ n) x * α (a ^ n * x) a) * α a x := by
        rw [← h₁]
        ac_rfl
      _ = α x (a ^ n) * α x a * (α (a ^ n) (a * x) * α a x) := by
        rw [h₃]
        ac_rfl
      _ = _ := by rw [← h₂]; ac_rfl

private theorem example_group :
    ∃ (G : Type) (_ : CommGroup G), Infinite G ∧
      ∃ α : G → G → ℂˣ, Multiplier α ∧ ∀ a, Regular α a → a = 1 := by
  let q : ℂˣ := Units.mk0 2 (by norm_num)
  have inj : Function.Injective (fun i : ℤ => q ^ i) := by
    intro i j hij
    have e := congrArg Units.val hij
    simp only [Units.val_zpow_eq_zpow_val, q, Units.val_mk0] at e
    apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    apply Complex.ofReal_injective
    simpa using e
  let Z := Multiplicative ℤ
  let α : Z × Z → Z × Z → ℂˣ := fun s t => q ^ (s.1.toAdd * t.2.toAdd)
  refine ⟨Z × Z, inferInstance, inferInstance, α, ⟨?_, ?_⟩, ?_⟩
  · intro s t r
    simp only [α, Prod.fst_mul, Prod.snd_mul, ← zpow_add]
    congr 1
    change s.1.toAdd * t.2.toAdd + (s.1.toAdd + t.1.toAdd) * r.2.toAdd =
      s.1.toAdd * (t.2.toAdd + r.2.toAdd) + t.1.toAdd * r.2.toAdd
    ring
  · intro s
    simp [α]
  · intro a ha
    have e₁ := inj (ha (1, Multiplicative.ofAdd 1) (mul_comm _ _))
    have e₂ := inj (ha (Multiplicative.ofAdd 1, 1) (mul_comm _ _))
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      simpa [α] using e₁.symm
    · apply Multiplicative.toAdd.injective
      simpa [α] using e₂

theorem OMA.solution : type_of% @OMA.S_mo_384907_c2.main := by
  refine ⟨?_, example_group⟩
  intro k G _ _ _ α h n _ π hπ a ha hn
  refine ⟨a ^ n, rfl, hn, ?_⟩
  rintro c ⟨u, hu⟩
  have cent (x : G) : Commute x (a ^ n) := (show Commute x a from ha x).pow_right n
  have ec : a ^ n = c := mul_right_cancel ((cent u.val).eq.symm.trans hu)
  subst c
  intro x _
  have d := congrArg Matrix.det (hπ x a)
  have e := congrArg Matrix.det (hπ a x)
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, ha x, mul_comm] at d
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at e
  have nz := (Matrix.isUnit_iff_isUnit_det _).mp (π (a * x)).isUnit
  have eq : (α x a) ^ n = (α a x) ^ n := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using mul_right_cancel₀ nz.ne_zero (d.symm.trans e)
  apply div_eq_one.mp
  rw [ratio_pow α h x a (ha x), div_pow, eq, div_self']
