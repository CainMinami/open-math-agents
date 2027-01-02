import OMAStatements.S_mo_425996_c2

open OMA.S_mo_425996_c2

private theorem scaleWP (P Q : PeriodPair) (j : ℂ) (hj : j ≠ 0)
    (h : ∀ x : ℂ, x ∈ Q.lattice ↔ j * x ∈ P.lattice) (w : ℂ) :
    Q.weierstrassP w = j ^ 2 * P.weierstrassP (j * w) := by
  let e : Q.lattice ≃ P.lattice :=
    { toFun := fun x => ⟨j * x.val, (h _).mp x.property⟩
      invFun := fun x => ⟨x.val / j, (h _).mpr (by rw [mul_div_cancel₀ _ hj]; exact x.property)⟩
      left_inv := fun x => Subtype.ext (mul_div_cancel_left₀ _ hj)
      right_inv := fun x => Subtype.ext (mul_div_cancel₀ _ hj) }
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← e.tsum_eq]
  apply tsum_congr
  intro l
  change _ = j ^ 2 * (1 / (j * w - j * l.val) ^ 2 - 1 / (j * l.val) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hj), mul_div_mul_left _ _ (pow_ne_zero 2 hj)]

theorem OMA.solution : type_of% @OMA.S_mo_425996_c2.main := by
  intro n hn ξ hξ A b C d det τ z ht j u P Q p r q s
  have hd : (1 + (n : ℂ) * A) * d - b * (n * C) = 1 := by exact_mod_cast det
  have hj : j ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [j] at hi
    have hc : (n : ℂ) * C = 0 := by
      simp [((hi.resolve_right ht.ne').resolve_left hn.ne')]
    have hz : (d : ℂ) = 0 := by simpa [j, hc] using he
    simp [hc, hz] at hd
  have hu : j * u = (1 + n * A) * τ + b := mul_div_cancel₀ _ hj
  have lat : ∀ x : ℂ, x ∈ Q.lattice ↔ j * x ∈ P.lattice := by
    intro x
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice, p, r, q, s]
    constructor
    · rintro ⟨m,l,rfl⟩
      refine ⟨m * (1 + (n : ℤ) * A) + l * C, m * n * b + l * d, ?_⟩
      push_cast
      generalize hj' : j = J at hu ⊢
      have hJ : J = n * (C : ℂ) * τ + d := hj'.symm
      linear_combination - (m : ℂ) * n * hu - l * hJ
    · rintro ⟨m,l,hx⟩
      refine ⟨m * d - l * C, l * (1 + (n : ℤ) * A) - m * n * b, ?_⟩
      apply mul_left_cancel₀ hj
      push_cast
      rw [← hx]
      have hJ : j = n * (C : ℂ) * τ + d := rfl
      linear_combination ((m : ℂ) * d - l * C) * n * hu +
        (l * (1 + (n : ℂ) * A) - m * n * b) * hJ + (m * (n : ℂ) * τ + l) * hd
  unfold twist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hl : (k : ℂ) * (A * (n * τ) + b) ∈ P.lattice := by
    rw [PeriodPair.mem_lattice, p, r]
    refine ⟨k * A, k * b, ?_⟩
    push_cast
    ring
  have eq : j * (z / j + k * u) = z + k * τ + (k : ℂ) * (A * (n * τ) + b) := by
    rw [mul_add, mul_div_cancel₀ _ hj, mul_left_comm j, hu]
    ring
  rw [scaleWP P Q j hj lat, eq, P.weierstrassP_add_coe _ ⟨_, hl⟩]
  ring
