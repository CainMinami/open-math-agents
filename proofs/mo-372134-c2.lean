import OMAStatements.S_mo_372134_c2

open OMA.S_mo_372134_c2

private theorem odd_sq (m : ℕ) (h : Odd m) : (m : ZMod 8)^2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (by decide : ∀ a : ZMod 8, (2*a+1)^2 = 1) k

private theorem restriction (n : ℕ) (ho : Odd n)
    (hp : ArithmeticFunction.sigma 1 n = 2*n) : (n : ZMod 4) = 1 := by
  rw [ArithmeticFunction.sigma_one_apply] at hp
  have hs : (∑ d ∈ n.divisors, (d : ZMod 8)) = 2*n := by
    rw [← Nat.cast_sum, hp]
    norm_num
  have he : (2 : ZMod 8)*n = n*(2*n : ZMod 8) := by
    rw [← hs, ← Nat.sum_div_divisors n (fun d => (d : ZMod 8))] -- replace both sums
    conv_rhs => rw [Nat.sum_div_divisors]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have heq : (n : ZMod 8) = (↑(n/d) : ZMod 8)*d := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdv]
    rw [heq, mul_assoc, ← sq, odd_sq d (ho.of_dvd_nat hdv), mul_one]
  have ht : (2 : ZMod 8)*n = 2 := by
    rw [he, mul_left_comm, ← sq, odd_sq n ho, mul_one]
  have hm := congrArg ZMod.val ht
  rw [← Nat.cast_ofNat (R := ZMod 8) (n := 2), ← Nat.cast_mul, ZMod.val_natCast,
    ZMod.val_natCast] at hm
  change (2 * n) % 8 = 2 at hm
  have hn : n % 4 = 1 := by omega
  apply ZMod.val_injective
  rw [ZMod.val_natCast, hn]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_372134_c2.main := by
  intro n ho hp
  have hn : 0 < n := by obtain ⟨k,hk⟩ := ho; omega
  have h4 := restriction n ho hp
  have model (x y : ℤ) : IntegralPoint n x y ↔ y^2 = x*(x-(n : ℤ))*(x+2) := by
    unfold IntegralPoint
    dsimp
    rw [hp]
    push_cast
    have hnq : (n : ℚ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hnq, mul_comm (2 : ℚ), mul_div_cancel_right₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
    rw [← @Int.cast_inj ℚ _ _ (y^2) (x*(x-(n : ℤ))*(x+2))]
    norm_num
  have oddx (x y : ℤ) (h : IntegralPoint n x y) (hx : Odd x) : x % 4 = 1 := by
    rw [model] at h
    have hz : (y : ZMod 4)^2 = x*((x : ZMod 4)-n)*(x+2) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod 4)) h
      push_cast at hh
      exact hh
    rw [h4] at hz
    have hx' : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
      obtain ⟨k,rfl⟩ := hx
      push_cast
      exact (by decide : ∀ a : ZMod 4, 2*a+1 = 1 ∨ 2*a+1 = 3) k
    rcases hx' with h1|h3
    · have hd : (4 : ℤ) ∣ x - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simp [h1]
      omega
    · rw [h3] at hz
      exact absurd hz ((by decide : ∀ a : ZMod 4, a^2 ≠ 3*(3-1)*(3+2)) y)
  refine ⟨?_, oddx⟩
  intro x y hx
  constructor
  · intro h
    have hl : -2 ≤ x := by
      by_contra! hh
      have ht : 0 < x*(x-(n : ℤ)) := mul_pos_of_neg_of_neg (by omega) (by omega)
      have hf := mul_neg_of_pos_of_neg ht (show x+2 < 0 by omega)
      rw [← (model x y).mp h] at hf
      exact (sq_nonneg y).not_gt hf
    have ha : x ≠ -1 := by
      intro he
      subst x
      have := oddx (-1) y h (by decide)
      norm_num at this
    rw [model] at h
    have hb : x = -2 ∨ x = 0 := by omega
    refine ⟨hb, ?_⟩
    rcases hb with rfl|rfl <;> norm_num at h <;> nlinarith
  · rintro ⟨h, rfl⟩
    rw [model]
    rcases h with rfl|rfl <;> ring
