import OMAReductions.R_oeis_a078902_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A078902
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420886

/-!
For a prime value N the ratio (k+1)/k has exact order D = 2^(m+1).
The residue 3^((N-1)/D) must therefore coincide with a power of this
ratio. Quadratic reciprocity determines the parity of that power before
any modular exponentiation. The two remaining problems concern only
explicit congruences, with 2^m possible exponents in each test.

For k = 1 the odd-exponent test is also sufficient by Pépin's criterion.
For other k only necessity is asserted.
-/

namespace OMA.R_oeis_a078902_R1_H2_R1

/-- Odd exponents when neither consecutive base is divisible by three. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 ≠ 0 → 1 ≤ k → k % 3 = 1 →
    {m : ℕ | 1 < m ∧
      let N := (k+1)^(2^m) + k^(2^m)
      ∃ j < 2^(m+1), j % 2 = 1 ∧
        (k+1)^j ≡ 3^((N-1)/2^(m+1)) * k^j [MOD N]}.Finite

/-- Even exponents when one of the bases is divisible by three. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 ≠ 0 → 1 ≤ k → k % 3 ≠ 1 →
    {m : ℕ | 1 < m ∧
      let N := (k+1)^(2^m) + k^(2^m)
      ∃ j < 2^(m+1), j % 2 = 0 ∧
        (k+1)^j ≡ 3^((N-1)/2^(m+1)) * k^j [MOD N]}.Finite

lemma mod_three (k m : ℕ) (hm : 1 < m) :
    ((k+1)^(2^m) + k^(2^m)) % 3 = if k % 3 = 1 then 2 else 1 := by
  have two : (2:ℕ)^(2^m) % 3 = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [pow_succ' (2:ℕ) n, pow_mul, Nat.pow_mod]
    norm_num
  have pos : (2:ℕ)^m ≠ 0 := by positivity
  rw [Nat.add_mod, Nat.pow_mod (k+1), Nat.pow_mod k]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with e | e | e
  · rw [show (k+1)%3 = 1 by omega, e, one_pow, zero_pow pos]
    decide
  · rw [show (k+1)%3 = 2 by omega, e, two, one_pow]
    decide
  · rw [show (k+1)%3 = 0 by omega, e, two, zero_pow pos]
    decide

lemma euler_three (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h3 : p % 3 = 1 ∨ p % 3 = 2) :
    (3 : ZMod p)^((p-1)/2) = if p % 3 = 2 then -1 else 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := legendreSym.eq_pow p 3
  rw [show (p-1)/2 = p/2 by omega]
  norm_num only [Int.cast_ofNat] at h
  rw [← h]
  have qr := legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2)
  norm_num only [Nat.cast_ofNat] at qr
  rw [← qr, legendreSym.mod]
  rcases h3 with e | e
  · rw [show (p:ℤ) % (3:ℕ) = 1 by omega, legendreSym.at_one, if_neg (by omega)]
    simp
  · rw [show (p:ℤ) % (3:ℕ) = 2 by omega, if_pos e]
    have htwo : legendreSym 3 2 = -1 := by
      rw [legendreSym.at_two (by decide)]
      rfl
    rw [htwo]
    simp

/-- Taking the 2^m-th power recovers the sign even for a composite modulus. -/
lemma sign_of_power (p m j : ℕ) (r : ZMod p) (hr : r^(2^m) = -1)
    (hd : 2^(m+1) ∣ p-1)
    (hit : r^j = (3 : ZMod p)^((p-1)/2^(m+1))) :
    (3 : ZMod p)^((p-1)/2) = (-1)^j := by
  have ex : (p-1)/2 = (p-1)/2^(m+1) * 2^m := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [mul_assoc, ← pow_succ, Nat.div_mul_cancel hd]
    exact Nat.div_mul_cancel ((dvd_pow_self 2 (by omega : m+1 ≠ 0)).trans hd)
  rw [ex, pow_mul, ← hit, ← pow_mul, mul_comm j, pow_mul, hr]

lemma power_hit (k m p : ℕ) (hk : 1 ≤ k) (hm : 1 < m)
    (eq : p = (k+1)^(2^m) + k^(2^m)) (hp : p.Prime) :
    ∃ j < 2^(m+1), j % 2 = (if k % 3 = 1 then 1 else 0) ∧
      (k+1)^j ≡ 3^((p-1)/2^(m+1)) * k^j [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have big : 3 < p := by
    have e : 2 ≤ 2^m := Nat.le_self_pow (by omega) _
    have h := Nat.pow_le_pow_right (by omega : 0 < k+1) e
    have g := Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 2
    omega
  have : Fact (2 < p) := ⟨by omega⟩
  have kp : k < p := by
    have h := Nat.le_self_pow (show (2:ℕ)^m ≠ 0 by positivity) (k+1)
    omega
  have kn : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk kp
  have tn : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from
      fun h => Nat.not_dvd_of_pos_of_lt (by decide) big ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let r : ZMod p := ((k : ZMod p)+1) / k
  have hr : r^(2^m) = -1 := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ kn), neg_one_mul, eq_neg_iff_add_eq_zero]
    have z := (ZMod.natCast_eq_zero_iff ((k+1)^(2^m) + k^(2^m)) p).mpr (dvd_of_eq eq)
    push_cast at z
    exact z
  have ord : orderOf r = 2^(m+1) := by
    apply orderOf_eq_prime_pow
    · rw [hr]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hr, neg_one_sq]
  have root : IsPrimitiveRoot r (2^(m+1)) := IsPrimitiveRoot.iff_orderOf.mpr ord
  have hd : 2^(m+1) ∣ p-1 := by
    rw [← ord]
    exact ZMod.orderOf_dvd_card_sub_one (root.ne_zero (by positivity))
  have h4 : p % 4 = 1 := by
    have four : 4 ∣ p-1 := (show 2^2 ∣ 2^(m+1) from pow_dvd_pow 2 (by omega)).trans hd
    omega
  have hpw : ((3 : ZMod p)^((p-1)/2^(m+1)))^(2^(m+1)) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, ZMod.pow_card_sub_one_eq_one tn]
  obtain ⟨j,hj,hit⟩ := root.eq_pow_of_pow_eq_one hpw
  refine ⟨j,hj,?_,?_⟩
  · have h3 : p % 3 = if k % 3 = 1 then 2 else 1 := eq ▸ mod_three k m hm
    have h := sign_of_power p m j r hr hd hit
    rw [euler_three p h4 (by split_ifs at h3 <;> omega)] at h
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with even | odd
    · have he : Even j := Nat.even_iff.mpr even
      rw [he.neg_one_pow] at h
      split_ifs at h3 h ⊢ <;> first | omega | exact (ZMod.neg_one_ne_one h).elim
    · have ho : Odd j := Nat.odd_iff.mpr odd
      rw [ho.neg_one_pow] at h
      split_ifs at h3 h ⊢ <;> first | omega | exact (ZMod.neg_one_ne_one h.symm).elim
  · apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    unfold r at hit
    rw [div_pow, div_eq_iff (pow_ne_zero _ kn)] at hit
    push_cast
    exact hit

/-- At the classical base an odd collision suffices, by Pépin's test. -/
lemma classical_converse (m j : ℕ) (odd : j % 2 = 1)
    (hit : 2^j ≡ 3^((Nat.fermatNumber m-1)/2^(m+1)) [MOD Nat.fermatNumber m]) :
    (Nat.fermatNumber m).Prime := by
  have hr : (2 : ZMod (Nat.fermatNumber m))^(2^m) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^m)+1) (Nat.fermatNumber m)).mpr
      (dvd_refl (Nat.fermatNumber m))
  have hd : 2^(m+1) ∣ Nat.fermatNumber m - 1 := by
    rw [Nat.fermatNumber, Nat.add_sub_cancel]
    exact pow_dvd_pow 2 (Nat.lt_two_pow_self)
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hit
  push_cast at he
  apply Nat.pepin_primality'
  rw [sign_of_power _ m j 2 hr hd he, (Nat.odd_iff.mpr odd).neg_one_pow]

theorem main : H1 → H2 → OMA.R_oeis_a078902_R1.H2 := by
  intro h1 h2 k odd hk
  by_cases c : k % 3 = 1
  · apply (h1 k odd hk c).subset
    rintro m ⟨hm,hp⟩
    obtain ⟨j,hj,e,h⟩ := power_hit k m _ hk hm rfl hp
    exact ⟨hm,j,hj,by simpa [c] using e,h⟩
  · apply (h2 k odd hk c).subset
    rintro m ⟨hm,hp⟩
    obtain ⟨j,hj,e,h⟩ := power_hit k m _ hk hm rfl hp
    exact ⟨hm,j,hj,by simpa [c] using e,h⟩

end OMA.R_oeis_a078902_R1_H2_R1
