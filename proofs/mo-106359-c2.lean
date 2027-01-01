import OMAStatements.S_mo_106359_c2

open OMA.S_mo_106359_c2

private lemma twice (p a : ℕ) (ha : a < p) :
    2*a % p = if 2*a < p then 2*a else 2*a-p := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma quarters (p a : ℕ) (hp : p % 4 = 3) (ha : a < p) (h0 : 0 < a) :
    let b := 2*a % p
    ((↑(2*b % p) : ℚ) - b - 2*a + p) =
      p * ((if 0 < a ∧ 4*a < p then (1:ℚ) else 0) -
        (if 0 < p-a ∧ 4*(p-a) < p then (1:ℚ) else 0)) := by
  dsimp
  rw [twice p _ (Nat.mod_lt _ (by omega)), twice p a ha]
  split_ifs <;> try omega
  all_goals
    repeat rw [Nat.cast_sub (by omega)]
    push_cast
    repeat rw [Nat.cast_sub (by omega)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_106359_c2.main := by
  intro p inst hp _
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ht : (2 : ZMod p) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    omega
  let χ := fun x : ZMod p => (quadraticChar (ZMod p) x : ℚ)
  have hn (x : ZMod p) : χ (-x) = -χ x := by
    have e : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod p 4, hp]; norm_num
    dsimp [χ]
    rw [← neg_one_mul x, map_mul, quadraticChar_neg_one hc, ZMod.card, e,
      show ZMod.χ₄ 3 = -1 by decide]
    simp
  have ht' : χ 2 = if p % 8 = 7 then 1 else -1 := by
    dsimp [χ]
    rw [quadraticChar_two hc, ZMod.card, ← ZMod.natCast_mod p 8]
    split
    · rw [‹p % 8 = 7›]; norm_num
    · rw [show p % 8 = 3 by omega]; norm_num
  have dbl (g : ZMod p → ℚ) :
      ∑ x, g (2*x) * χ x = χ 2 * ∑ x, g x * χ x := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) ht) (fun x => g x * χ x)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change _ = χ 2 * (g (2*x) * χ (2*x))
    have hm : χ (2*x) = χ 2 * χ x := by dsimp [χ]; rw [map_mul, Int.cast_mul]
    rw [hm, ht']
    split <;> ring
  let A := fun x : ZMod p => if 0 < x.val ∧ 4*x.val < p then χ x else 0
  let v := fun x : ZMod p => (x.val : ℚ)
  have point (x : ZMod p) :
      v (2*(2*x))*χ x - v (2*x)*χ x - 2*(v x*χ x) + p*χ x =
        p * (A x + A (-x)) := by
    by_cases hx : x = 0
    · simp [hx, A, χ, v]
    have : NeZero x := ⟨hx⟩
    have ht2 : (2 : ZMod p).val = 2 := by
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (by simpa using hx)
    dsimp [A, v]
    simp only [ZMod.val_mul, ht2, ZMod.val_neg_of_ne_zero x, hn]
    have eq := congrArg (fun z : ℚ => z * χ x) (quarters p x.val hp x.val_lt hpos)
    split_ifs at * <;> linear_combination eq
  have zero : ∑ x, χ x = 0 := by
    have e : ∑ x, χ (-x) = ∑ x, χ x := Equiv.sum_comp (Equiv.neg (ZMod p)) χ
    simp only [hn, Finset.sum_neg_distrib] at e
    linarith
  have negA : ∑ x, A (-x) = ∑ x, A x := Equiv.sum_comp (Equiv.neg (ZMod p)) A
  have s := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod p)) = Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    negA, zero, mul_zero, add_zero] at s
  have d := dbl (fun x => v (2*x))
  rw [d, dbl v, ht'] at s
  change ∑ x, A x = (↑(if p % 8 = 7 then (1 : ℤ) else 0) : ℚ) *
    (-(∑ x, v x * χ x) / p)
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  split_ifs at * <;> norm_num
  · field_simp
    linarith
  · apply mul_left_cancel₀ hpn
    linarith
