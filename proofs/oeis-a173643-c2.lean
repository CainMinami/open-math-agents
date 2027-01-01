import OMAStatements.S_oeis_a173643_c2

namespace OMA.P_oeis_a173643_c2

/-- Odd parts are unique. -/
private lemma oddPart_unique {a b s t : ℕ} (hs : Odd s) (ht : Odd t)
    (h : 2 ^ a * s = 2 ^ b * t) : s = t := by
  wlog hab : a ≤ b generalizing a b s t
  · exact (this ht hs h.symm (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_assoc] at h
  have h' : s = 2 ^ c * t := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rcases c with _ | c
  · simpa using h'
  · exfalso
    rw [pow_succ] at h'
    have : Even s := ⟨2 ^ c * t, by rw [h']; ring⟩
    exact (Nat.not_even_iff_odd.mpr hs) this

/-- Which exponents give a multiple of nine. -/
private lemma residues (r s : ℕ) (hr : r < 6) (hs : s < 6)
    (h : (2 ^ r * 2 ^ s) % 9 = (2 ^ r + 3) % 9) :
    (r % 2 = 0 ∧ s = 2) ∨ (r % 2 = 1 ∧ s = 4) := by
  interval_cases r <;> interval_cases s <;> simp_all

private lemma pow_six (a r : ℕ) : 2 ^ (6 * a + r) % 9 = 2 ^ r % 9 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

end OMA.P_oeis_a173643_c2

open OMA.P_oeis_a173643_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173643_c2.main := by
  intro x e o hx h9 hq ho
  obtain ⟨hpos, m, l, k, hlm, hkl, hx⟩ := hx
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt hlm
  obtain ⟨y, rfl⟩ := h9
  have hy : 9 * y / 9 = y := by omega
  rw [hy] at hq
  -- an identity in ℕ without subtraction
  have key : 9 * y + 2 ^ k * (2 ^ (L + 1) + 3) = 2 ^ k * (2 ^ (L + 1) * 2 ^ (D + 1)) := by
    have : ((9 * y + 2 ^ k * (2 ^ (L + 1) + 3) : ℕ) : ℤ)
        = ((2 ^ k * (2 ^ (L + 1) * 2 ^ (D + 1)) : ℕ) : ℤ) := by
      push_cast at hx ⊢
      rw [hx]; ring
    exact_mod_cast this
  have hle : 2 ^ (L + 1) + 3 ≤ 2 ^ (L + 1) * 2 ^ (D + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ k) ?_ (by positivity)
    omega
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hle
  have hyN : 9 * y = 2 ^ k * N := by
    rw [hN, mul_add (2 ^ k) (2 ^ (L + 1) + 3) N] at key
    linarith
  have hdvd : 9 ∣ N := by
    have hc : Nat.Coprime 9 (2 ^ k) := Nat.Coprime.pow_right k (by norm_num)
    exact hc.dvd_of_dvd_mul_left ⟨y, hyN.symm⟩
  obtain ⟨t, rfl⟩ := hdvd
  have hyt : y = 2 ^ k * t := by
    have : 9 * y = 9 * (2 ^ k * t) := by rw [hyN]; ring
    omega
  have htodd : Odd t := by
    rw [Nat.odd_iff]
    have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have e2 : 2 ^ (L + 1) * 2 ^ (D + 1) = 2 * (2 ^ L * 2 ^ (D + 1)) := by ring
    rw [e2, e1] at hN
    omega
  have hot : t = o := oddPart_unique htodd ho (by rw [← hyt, hq])
  subst hot
  -- residues modulo nine
  have hmod : (2 ^ ((L + 1) % 6) * 2 ^ ((D + 1) % 6)) % 9 = (2 ^ ((L + 1) % 6) + 3) % 9 := by
    have a1 := pow_six ((L + 1) / 6) ((L + 1) % 6)
    have a2 := pow_six ((D + 1) / 6) ((D + 1) % 6)
    rw [Nat.div_add_mod] at a1 a2
    have h1 : (2 ^ (L + 1) * 2 ^ (D + 1)) % 9 = (2 ^ (L + 1) + 3) % 9 := by omega
    rw [Nat.mul_mod, a1, a2, ← Nat.mul_mod] at h1
    omega
  have hNq : (2 : ℚ) ^ (L + 1) * 2 ^ (D + 1) = 2 ^ (L + 1) + 3 + 9 * t := by
    exact_mod_cast hN
  rcases residues _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hmod with
    ⟨hr, hs⟩ | ⟨hr, hs⟩
  · obtain ⟨c, hc⟩ : ∃ c, L + 1 = 2 * c := ⟨(L + 1) / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, D + 1 = 6 * b + 2 := ⟨(D + 1) / 6, by omega⟩
    refine ⟨c, 2 * b + 1, by omega, ?_⟩
    rw [hc, hb] at hNq
    have p1 : (2 : ℚ) ^ (2 * c) = 4 ^ c := by rw [pow_mul]; norm_num
    have p2 : (2 : ℚ) ^ (6 * b + 2) = 4 * 64 ^ b := by rw [pow_add, pow_mul]; norm_num; ring
    have p3 : (8 : ℚ) ^ (2 * b + 1) = 8 * 64 ^ b := by rw [pow_add, pow_mul]; norm_num; ring
    have p4 : (-1 : ℚ) ^ (2 * b + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [p1, p2] at hNq
    rw [p3, p4]
    linear_combination (-1 / 9 : ℚ) * hNq
  · obtain ⟨c, hc⟩ : ∃ c, L + 1 = 2 * c + 1 := ⟨(L + 1) / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, D + 1 = 6 * b + 4 := ⟨(D + 1) / 6, by omega⟩
    refine ⟨c, 2 * b + 2, by omega, ?_⟩
    rw [hc, hb] at hNq
    have p1 : (2 : ℚ) ^ (2 * c + 1) = 2 * 4 ^ c := by rw [pow_add, pow_mul]; norm_num; ring
    have p2 : (2 : ℚ) ^ (6 * b + 4) = 16 * 64 ^ b := by rw [pow_add, pow_mul]; norm_num; ring
    have p3 : (8 : ℚ) ^ (2 * b + 2) = 64 * 64 ^ b := by rw [pow_add, pow_mul]; norm_num; ring
    have p4 : (-1 : ℚ) ^ (2 * b + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
    rw [p1, p2] at hNq
    rw [p3, p4]
    linear_combination (-1 / 9 : ℚ) * hNq
