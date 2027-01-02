import OMAReductions.R_oeis_a046932_R2_H2_R1
import Mathlib

/-! The trace-zero plane in a cubic extension in characteristic two. -/

open Polynomial OMA.S_oeis_a046932

private theorem shortPeriodB : a 2 = 3 := by
  let f := (X^2 + X + 1 : (ZMod 2)[X])
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  have h3 : 3 ∈ {j : ℕ | 0 < j ∧ f ∣ X^j + 1} := by
    refine ⟨by decide, X + 1, ?_⟩
    have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
    unfold f
    linear_combination -(X^2 + X) * h
  apply le_antisymm (Nat.sInf_le h3)
  obtain ⟨hpos, hdiv⟩ := Nat.sInf_mem (Set.nonempty_of_mem h3)
  change 0 < a 2 at hpos
  change f ∣ X ^ a 2 + 1 at hdiv
  by_contra! hlt
  change a 2 < 3 at hlt
  rcases (show a 2 = 1 ∨ a 2 = 2 by omega) with h|h
  · rw [h, pow_one] at hdiv
    have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro e
      have hdeg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
      simp [e] at hdeg
    have := natDegree_le_of_dvd hdiv hne
    rw [hd, show (X + 1 : (ZMod 2)[X]).natDegree = 1 by compute_degree!] at this
    omega
  · rw [h] at hdiv
    have hx : f ∣ X := by
      convert dvd_sub (dvd_refl f) hdiv using 1
      unfold f
      ring
    have := natDegree_le_of_dvd hx X_ne_zero
    rw [hd, natDegree_X] at this
    omega

/-- Every element outside the base field is a quotient of two elements of trace zero.
Use the sum of its two other conjugates for the denominator. -/
private theorem traceWitnessB {K : Type} [Field K] [CharP K 2] (m t : ℕ)
    (x : K) (hx : x ≠ 0) (hcycle : x ^ ((2 ^ m) ^ 3 : ℕ) = x)
    (hbad : (x ^ (2 ^ m - 1 : ℕ)) ^ t ≠ 1) :
    ∃ w : K, w ≠ 0 ∧ w ^ ((2 ^ m) ^ 2 : ℕ) = w ^ (2 ^ m : ℕ) + w ∧
      (w ^ (2 ^ m - 1 : ℕ)) ^ t ≠ 1 := by
  let q := 2 ^ m
  let y := x ^ q
  let z := y ^ q
  have hxq : x ^ q = y := rfl
  have hyq : y ^ q = z := rfl
  have hzq : z ^ q = x := by
    change ((x ^ q) ^ q) ^ q = x
    rw [← pow_mul, ← pow_mul, ← sq, ← pow_succ']
    exact hcycle
  have hv : y + z ≠ 0 := by
    intro hv
    have he : y = z := by
      rw [← CharTwo.neg_eq z]
      exact eq_neg_of_add_eq_zero_left hv
    have hz : z = x := by
      calc
        z = y ^ q := rfl
        _ = z ^ q := by rw [he]
        _ = x := hzq
    have hfix : x ^ q = x := he.trans hz
    have hu : x ^ (q-1) = 1 := by
      apply mul_right_cancel₀ hx
      rw [← pow_succ, Nat.sub_add_cancel (show 0 < q by unfold q; positivity), hfix, one_mul]
    apply hbad
    rw [hu, one_pow]
  have hpow (a b : K) : (a+b)^q = a^q + b^q := add_pow_char_pow a b 2 m
  have hvq : (y+z)^q = z+x := by rw [hpow, hyq, hzq]
  have htr : (y+z)^(q^2) = (y+z)^q + (y+z) := by
    rw [sq, pow_mul, hvq, hpow, hzq, hxq]
    linear_combination -(CharTwo.add_self_eq_zero z)
  by_cases hd : ((y+z)^(q-1))^t = 1
  · refine ⟨x*(y+z), mul_ne_zero hx hv, ?_, ?_⟩
    · change (x*(y+z))^(q^2) = (x*(y+z))^q + x*(y+z)
      rw [sq, pow_mul, mul_pow, hxq, hvq, mul_pow, hyq, hpow, hzq, hxq]
      linear_combination -(CharTwo.add_self_eq_zero (x*y))
    · change ((x*(y+z))^(q-1))^t ≠ 1
      rw [mul_pow, mul_pow, hd, mul_one]
      exact hbad
  · exact ⟨y+z, hv, htr, hd⟩

theorem OMA.solution : OMA.R_oeis_a046932_R2_H2_R1.H1 := by
  intro m hm
  rw [shortPeriodB]
  dsimp only
  let q : ℕ := 2 ^ m
  let D := (q ^ 3 - 1) / (q - 1)
  intro p hp hpd _
  change p ∣ D at hpd
  have hq : 2 ≤ q := by
    simpa [q] using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have hqm : 0 < q - 1 := by omega
  have hd : 0 < D := by
    have hle : q ≤ q ^ 3 := by
      simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ 3 by decide)
    exact Nat.div_pos (by omega) hqm
  have ht : 0 < D / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
  have hlt : (q - 1) * (D / p) < q ^ 3 - 1 := by
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hd hp.one_lt) hqm)
      (Nat.div_mul_le_self _ _)
  let K := GaloisField 2 (m * 3)
  have hcard : Nat.card K = q ^ 3 := by
    unfold K q
    rw [GaloisField.card 2 (m * 3) (by omega), pow_mul]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, hcard] at hg
  apply traceWitnessB m (D / p) (g : K) g.ne_zero
  · let _ : Fintype K := Fintype.ofFinite K
    change (g : K) ^ (q ^ 3) = (g : K)
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · intro he
    have hu : g ^ ((q-1) * (D / p)) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul]
      exact he
    have hv := Nat.le_of_dvd (Nat.mul_pos hqm ht) (orderOf_dvd_of_pow_eq_one hu)
    rw [hg] at hv
    exact hlt.not_ge hv
