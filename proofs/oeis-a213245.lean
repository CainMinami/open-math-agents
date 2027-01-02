import OMAStatements.S_oeis_a213245

/-!
Credit: @ivillar
Proof (the argument behind the OEIS formula a(n) = M/gcd(M,7), M = 2^n - 1, which Robert Israel
used to verify Barker's conjectures): the nonzero 7th powers of GF(2^n) are the image of the
7th-power map on the cyclic group of units, of order M, so there are M/gcd(M,7) of them; since
2^3 = 8 = 1 mod 7, gcd(M,7) is 7 when 3 divides n and 1 otherwise. The recurrence and the g.f.
follow by algebra.
-/

open PowerSeries OMA.S_oeis_a213245

private theorem card_pow (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) :
    Nat.card {x : GaloisField 2 n // x ≠ 0 ∧ ∃ y : GaloisField 2 n, y ^ d = x} =
      (2 ^ n - 1) / Nat.gcd (2 ^ n - 1) d := by
  have hU : Nat.card (GaloisField 2 n)ˣ = 2 ^ n - 1 := by
    rw [Nat.card_units, GaloisField.card 2 n hn]
  rw [← hU, ← IsCyclic.card_powMonoidHom_range]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨Units.mk0 x.1 x.2.1, by
      obtain ⟨y, hy⟩ := x.2.2
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact x.2.1 (by rw [← hy, zero_pow hd])
      exact MonoidHom.mem_range.mpr ⟨Units.mk0 y hy0, by ext; simp [hy]⟩⟩
    invFun := fun u => ⟨((u : (GaloisField 2 n)ˣ) : GaloisField 2 n), Units.ne_zero _, by
      obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp u.2
      refine ⟨(v : GaloisField 2 n), ?_⟩
      rw [← hv]
      simp⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun u => Subtype.ext (Units.ext (by simp)) }

private def d (n : ℕ) := Nat.gcd (2^n - 1) 7

-- The same divisor occurs at all three indices of the recurrence.
private lemma shift (n : ℕ) : d (n+3) = d n := by
  unfold d
  rw [Nat.gcd_comm, Nat.gcd_comm _ 7, Nat.gcd_rec 7, Nat.gcd_rec 7 (2^n-1), pow_add]
  have : 1 ≤ 2^n := Nat.one_le_two_pow
  norm_num
  congr 1
  omega

private lemma val (n : ℕ) (hn : 0 < n) : a n = (2^n-1) / d n :=
  card_pow n 7 hn.ne' (by decide)

private lemma scaled (n : ℕ) (hn : 0 < n) : (d n : ℤ) * a n = 2^n-1 := by
  rw [← Nat.cast_mul,val _ hn,d,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  push_cast [Nat.cast_sub Nat.one_le_two_pow]
  rfl

private lemma recu (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℤ) = 9 * a (n-3) - 8 * a (n-6) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 6 := ⟨n-6,by omega⟩
  have h : (0 : ℤ) < d m := by unfold d; positivity
  apply mul_left_cancel₀ h.ne'
  have u := scaled (m+3+3) (by omega)
  have v := scaled (m+3) (by omega)
  rw [shift,shift] at u
  rw [shift] at v
  rw [show m+6-3 = m+3 by omega, Nat.add_sub_cancel]
  linear_combination u - 9*v + 8*scaled m (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a213245.main := by
  refine ⟨recu, ?_⟩
  have D (F : ℤ⟦X⟧) : F * ((X-1)*(2*X-1)*(X^2+X+1)*(4*X^2+2*X+1)) =
      F - C 9*(F*X^3) + C 8*(F*X^6) := by simp only [map_ofNat]; ring
  have P : X*(4*X^4+6*X^3+X^2+3*X+1 : ℤ⟦X⟧) =
      C 4*X^5 + C 6*X^4 + X^3 + C 3*X^2 + X := by simp only [map_ofNat]; ring
  rw [D,P]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_X_pow,coeff_X,coeff_C]
  by_cases h : 7 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recu n h]
  · interval_cases n <;> norm_num [val,d]
