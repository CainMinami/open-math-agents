import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace BealAux8

def cm (u : ℕ) : ℕ := (u ^ 7 + (1323 - u) ^ 7) / 1323

def cubeMod (q n : ℕ) : Bool := (List.range q).any (fun r => r ^ 3 % q == n % q)

def qs : List ℕ := [9, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163]

def ok (u : ℕ) : Bool :=
  u % 3 == 0 || u % 7 == 0 || cm u % 7 != 0 || qs.any (fun q => !cubeMod q (cm u / 7))

def allOK : ℕ → Bool
  | 0 => true
  | n + 1 => ok (n + 901) && allOK n

theorem allOK_spec : ∀ n, allOK n = true → ∀ k, k < n → ok (k + 901) = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [allOK, Bool.and_eq_true] at h
    by_cases hkn : k < n
    · exact ih h.2 k hkn
    · have hk' : k = n := by omega
      subst hk'
      exact h.1

theorem allOK300 : allOK 300 = true := by decide +kernel

theorem cubeMod_of_cube (q t : ℕ) (hq : 0 < q) : cubeMod q (t ^ 3) = true := by
  unfold cubeMod
  rw [List.any_eq_true]
  exact ⟨t % q, List.mem_range.mpr (Nat.mod_lt _ hq), beq_iff_eq.mpr (Nat.pow_mod t 3 q).symm⟩

theorem qs_pos : ∀ q ∈ qs, 0 < q := by decide

theorem ok_elim (u t : ℕ) (h3 : u % 3 ≠ 0) (h7 : u % 7 ≠ 0) (hc : cm u = 7 * t ^ 3)
    (h : ok u = true) : False := by
  unfold ok at h
  rw [hc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)] at h
  simp [Nat.mul_mod_right, h3, h7] at h
  obtain ⟨q, hq, hnq⟩ := h
  have := cubeMod_of_cube q t (qs_pos q hq)
  simp [this] at hnq

end BealAux8

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v s t hlo hhi hv hvu hcop h7u h7v hs ht337 htodd ht14 hst hus hvs h7t hpr hlt hcheb hS hg h56 h42 h49 hQ
  clear hg hlt hcheb hpr h56 h42 h49 htodd ht14 hst hvs h7t h7v ht337 hcop
  have hc : s ^ 3 < 49 := by omega
  have hs3 : s = 3 := by
    have hle : s ≤ 3 := by
      by_contra h
      have h64 : 64 ≤ s ^ 3 := by
        calc (64:ℕ) = 4 ^ 3 := by norm_num
          _ ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hge : 3 ≤ s := by
      by_contra h
      have h8 : s ^ 3 ≤ 8 := by
        calc s ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 := by norm_num
      omega
    omega
  subst hs3
  have h1323 : u + v = 1323 := by norm_num at hS; omega
  have h3u : u % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ Nat.gcd u 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_refl 3)
    rw [hus.gcd_eq_one] at h3
    omega
  have h7 : u % 7 ≠ 0 := fun h => h7u (Nat.dvd_of_mod_eq_zero h)
  obtain rfl : v = 1323 - u := by omega
  have hQ' : BealAux8.cm u = 7 * t ^ 3 := by
    have e : u + (1323 - u) = 1323 := by omega
    rw [e] at hQ
    exact hQ
  have hk := BealAux8.allOK_spec 300 BealAux8.allOK300 (u - 901) (by omega)
  rw [show u - 901 + 901 = u by omega] at hk
  exact BealAux8.ok_elim u t h3u h7 hQ' hk
