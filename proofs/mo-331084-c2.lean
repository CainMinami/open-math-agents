import OMAStatements.S_mo_331084_c2

open OMA.S_mo_331084_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_331084_c2.main := by
  classical
  intro ℓ hℓ τ hτ
  rintro ⟨L, hL⟩
  have limit (a : ℕ) (ha : a < 4) (ho : Odd a) (hc : a.Coprime 4) :
      L = frobenius ℓ a ho := by
    apply tendsto_nhds_unique_of_frequently_eq hL
      (tendsto_const_nhds (x := frobenius ℓ a ho))
    intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 h)
    obtain ⟨p, hbig, hp, hm⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (N + ℓ) (by decide : 4 ≠ 0) hc
    change p % 4 = a % 4 at hm
    rw [Nat.mod_eq_of_lt ha] at hm
    have oddp : Odd p := Nat.odd_iff.mpr (by
      have := Nat.odd_iff.mp ho
      omega)
    apply hN p (by omega) ⟨p, hp, oddp, by omega⟩ rfl
    change frobenius ℓ p oddp = frobenius ℓ a ho
    apply LinearMap.ext
    intro f
    funext z
    change f (powerPoint p oddp z) = f (powerPoint a ho z)
    congr 1
    apply Subtype.ext
    change z.val ^ p = z.val ^ a
    have hz : z.val ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, z.property]
      norm_num
    rw [show p = 4 * (p / 4) + a by omega, pow_add, pow_mul, hz, one_pow, one_mul]
  have eq := (limit 1 (by decide) (by decide) (by decide)).symm.trans
    (limit 3 (by decide) (by decide) (by decide))
  let f : H0 ℓ := fun z => if z.val = Complex.I then 1 else 0
  have e := congrArg (fun T : Operators ℓ => T f ⟨Complex.I, Complex.I_sq⟩) eq
  change (if Complex.I ^ 1 = Complex.I then (1 : ℚ_[ℓ]) else 0) =
    (if Complex.I ^ 3 = Complex.I then 1 else 0) at e
  have ne : Complex.I ^ 3 ≠ Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
    intro he
    have := congrArg Complex.im he
    norm_num at this
  rw [if_neg ne, pow_one, if_pos rfl] at e
  exact one_ne_zero e
