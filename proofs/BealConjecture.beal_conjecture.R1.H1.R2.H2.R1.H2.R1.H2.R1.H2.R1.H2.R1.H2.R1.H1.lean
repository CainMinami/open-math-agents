import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def OMAaux_allIn (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo + n) && OMAaux_allIn f lo n

theorem OMAaux_allIn_spec (f : ℕ → Bool) (lo : ℕ) : ∀ n, OMAaux_allIn f lo n = true →
    ∀ k, lo ≤ k → k < lo + n → f k = true := by
  intro n
  induction n with
  | zero => intro _ k h1 h2; omega
  | succ n ih =>
    intro h k h1 h2
    simp only [OMAaux_allIn, Bool.and_eq_true] at h
    by_cases hk : k = lo + n
    · subst hk; exact h.1
    · exact ih h.2 k h1 (by omega)

def OMAaux_check (N u : ℕ) : Bool :=
  [9, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].any
    (fun m => (List.range m).all (fun r => (7 * r ^ 3) % m != ((u ^ 7 + (N - u) ^ 7) / N) % m))

theorem OMAaux_no_sol {N u t : ℕ} (hc : OMAaux_check N u = true)
    (h : (u ^ 7 + (N - u) ^ 7) / N = 7 * t ^ 3) : False := by
  unfold OMAaux_check at hc
  rw [h] at hc
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc
  obtain ⟨m, hm, hall⟩ := hc
  have hm0 : 0 < m := by simp at hm; omega
  have key : (7 * (t % m) ^ 3) % m = (7 * t ^ 3) % m := by
    rw [Nat.mul_mod, Nat.mul_mod 7 (t ^ 3), Nat.pow_mod t]
  exact hall (t % m) (Nat.mod_lt t hm0) key

theorem OMAaux_c1323 : OMAaux_allIn (OMAaux_check 1323) 1201 122 = true := by decide +kernel

theorem OMAaux_c3136 : OMAaux_allIn (OMAaux_check 3136) 1569 832 = true := by decide +kernel

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro u v s t hu1 hu2 hv hvu hcop h7u h7v hs ht ht_odd ht14 hst hus hvs h7t hprimes hlt hcheb hS hgauss hm56 hm42 h49 hQ
  have hs4 : s ≤ 4 := by
    by_contra h
    have h5 : 5 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : (5:ℕ) ^ 3 = 125 := by norm_num
    omega
  have hs3 : 3 ≤ s := by
    by_contra h
    have h2 : s ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : (2:ℕ) ^ 3 = 8 := by norm_num
    omega
  obtain rfl | rfl : s = 3 ∨ s = 4 := by omega
  · have h27 : (49:ℕ) * 3 ^ 3 = 1323 := by norm_num
    have hN : u + v = 1323 := by omega
    have hv' : v = 1323 - u := by omega
    rw [hN, hv'] at hQ
    exact OMAaux_no_sol (OMAaux_allIn_spec _ 1201 122 OMAaux_c1323 u (by omega) (by omega)) hQ
  · have h64 : (49:ℕ) * 4 ^ 3 = 3136 := by norm_num
    have hN : u + v = 3136 := by omega
    have hv' : v = 3136 - u := by omega
    rw [hN, hv'] at hQ
    exact OMAaux_no_sol (OMAaux_allIn_spec _ 1569 832 OMAaux_c3136 u (by omega) (by omega)) hQ
