import OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a166051.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- by @tharunekam: https://github.com/lefttosolve2/open-math-agents/pull/407028


/-!
Step `oeis-a166051.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`: the 39 values `k = 24t + 21`
with `930 < k ≤ 1860` (`38 ≤ t ≤ 76`).  15 are not squarefree (9, 25 or 49 divides k),
14 fail `jacobiSym 7 k = 1` or `0 ≤ jacobiSym 11 k + jacobiSym 13 k`, and for the remaining
10 values an explicit `u` is given whose partial sum of `jacobiSym i k` equals `-1`.
Legendre symbols of prime factors are computed by `powMod` (Euler's criterion) and `decide`.
-/

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, n =>
    if n = 0 then 1 % m
    else
      let h := powMod m fuel ((b * b) % m) (n / 2)
      if n % 2 = 0 then h else (b * h) % m

private lemma powMod_eq (m : ℕ) :
    ∀ (fuel b n : ℕ), n < 2 ^ fuel → powMod m fuel b n = b ^ n % m
  | 0, b, n, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | fuel + 1, b, n, hn => by
    unfold powMod
    split_ifs with h0 h2
    · subst h0; simp
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]
      have hne : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hne, pow_mul, sq]
      rw [Nat.pow_mod (b * b % m), Nat.mod_mod, ← Nat.pow_mod]
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]
      have hne : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hne, pow_succ', pow_mul, sq]
      dsimp only; rw [Nat.mul_mod b ((b * b) ^ (n / 2)), Nat.pow_mod (b * b) (n / 2), Nat.pow_mod (b * b % m) (n / 2), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod]

private def legB (p : ℕ) (i : ℕ) : ℤ :=
  if i % p = 0 then 0 else if powMod p 10 i (p / 2) = 1 then 1 else -1

private lemma legB_eq_jacobiSym {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hp_lt : p < 2048) (i : ℕ) :
    legB p i = jacobiSym (i : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym (p := p)]
  unfold legB
  have hpow_eq : powMod p 10 i (p / 2) = i ^ (p / 2) % p := powMod_eq p 10 i (p / 2) (by norm_num; omega)
  by_cases hdvd : i % p = 0
  · simp only [hdvd, ↓reduceIte]
    symm
    exact legendreSym.eq_zero_iff p i |>.mpr (by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd)
  · simp only [hdvd, ↓reduceIte, hpow_eq]
    have hndvd : ¬ p ∣ i := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
    have hnz : (i : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hndvd
    have heuler : (legendreSym p (i : ℤ) : ZMod p) = (i : ZMod p) ^ (p / 2) := by
      simpa using legendreSym.eq_pow p (i : ℤ)
    have hcast : ((i ^ (p / 2) % p : ℕ) : ZMod p) = (i : ZMod p) ^ (p / 2) := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
    have hval := legendreSym.eq_one_or_neg_one p (a := (i : ℤ)) (by rw [ne_eq, Int.cast_natCast]; exact hnz)
    rcases hval with h1 | hm1
    · have hmod1 : (i ^ (p / 2) % p : ℕ) = 1 := by
        have hzeq : ((i ^ (p / 2) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
          rw [hcast, ← heuler, h1]; simp
        have h1lt : 1 < p := hp.one_lt
        have hmlt : i ^ (p / 2) % p < p := Nat.mod_lt _ hp.pos
        have := (ZMod.natCast_eq_natCast_iff (i ^ (p / 2) % p) 1 p).mp (by simpa using hzeq)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt h1lt] at this
        exact this
      simp [hmod1, h1]
    · have hmod_ne1 : (i ^ (p / 2) % p : ℕ) ≠ 1 := by
        intro heq1
        have hzeq : (-1 : ZMod p) = (1 : ZMod p) := by
          have : (legendreSym p (i : ℤ) : ZMod p) = ((i ^ (p / 2) % p : ℕ) : ZMod p) := by
            rw [heuler, hcast]
          rw [hm1, heq1] at this; simpa using this
        have h2dvd : (p : ℤ) ∣ 2 := by
          have : ((2 : ℤ) : ZMod p) = 0 := by
            have := sub_eq_zero.mpr hzeq.symm
            simpa [sub_neg_eq_add, one_add_one_eq_two] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp this
        have hple2 : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) h2dvd
        have := hp.two_le; omega
      simp [hmod_ne1, hm1]

private lemma sum_Icc_eq_list_sum (f : ℕ → ℤ) (u : ℕ) :
    ∑ i ∈ Finset.Icc 1 u, f i = ((List.range' 1 u).map f).sum := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
        show List.range' 1 (u + 1) = List.range' 1 u ++ [u + 1] by simp [List.range'_concat, Nat.add_comm],
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private lemma sum_jacobi_933 : ∑ i ∈ Finset.Icc (1 : ℕ) 37, jacobiSym (i : ℤ) 933 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 933 = legB 3 i * legB 311 i := by
    intro i
    rw [show (933 : ℕ) = 3 * 311 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 37).map (fun i => legB 3 i * legB 311 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1005 : ∑ i ∈ Finset.Icc (1 : ℕ) 38, jacobiSym (i : ℤ) 1005 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1005 = legB 3 i * legB 5 i * legB 67 i := by
    intro i
    rw [show (1005 : ℕ) = 3 * 5 * 67 by norm_num, jacobiSym.mul_right, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 38).map (fun i => legB 3 i * legB 5 i * legB 67 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1101 : ∑ i ∈ Finset.Icc (1 : ℕ) 115, jacobiSym (i : ℤ) 1101 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1101 = legB 3 i * legB 367 i := by
    intro i
    rw [show (1101 : ℕ) = 3 * 367 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have hsp : List.range' 1 115 = List.range' 1 40 ++ (List.range' 41 40 ++ (List.range' 81 35)) := by decide
  have h0 : ((List.range' 1 40).map (fun i => legB 3 i * legB 367 i)).sum = 5 := by decide
  have h1 : ((List.range' 41 40).map (fun i => legB 3 i * legB 367 i)).sum = 1 := by decide
  have h2 : ((List.range' 81 35).map (fun i => legB 3 i * legB 367 i)).sum = -7 := by decide
  rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append, h0, h1, h2]
  norm_num

private lemma sum_jacobi_1149 : ∑ i ∈ Finset.Icc (1 : ℕ) 118, jacobiSym (i : ℤ) 1149 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1149 = legB 3 i * legB 383 i := by
    intro i
    rw [show (1149 : ℕ) = 3 * 383 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have hsp : List.range' 1 118 = List.range' 1 40 ++ (List.range' 41 40 ++ (List.range' 81 38)) := by decide
  have h0 : ((List.range' 1 40).map (fun i => legB 3 i * legB 383 i)).sum = 1 := by decide
  have h1 : ((List.range' 41 40).map (fun i => legB 3 i * legB 383 i)).sum = 7 := by decide
  have h2 : ((List.range' 81 38).map (fun i => legB 3 i * legB 383 i)).sum = -9 := by decide
  rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append, h0, h1, h2]
  norm_num

private lemma sum_jacobi_1173 : ∑ i ∈ Finset.Icc (1 : ℕ) 20, jacobiSym (i : ℤ) 1173 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1173 = legB 3 i * legB 17 i * legB 23 i := by
    intro i
    rw [show (1173 : ℕ) = 3 * 17 * 23 by norm_num, jacobiSym.mul_right, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 20).map (fun i => legB 3 i * legB 17 i * legB 23 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1317 : ∑ i ∈ Finset.Icc (1 : ℕ) 37, jacobiSym (i : ℤ) 1317 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1317 = legB 3 i * legB 439 i := by
    intro i
    rw [show (1317 : ℕ) = 3 * 439 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 37).map (fun i => legB 3 i * legB 439 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1509 : ∑ i ∈ Finset.Icc (1 : ℕ) 160, jacobiSym (i : ℤ) 1509 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1509 = legB 3 i * legB 503 i := by
    intro i
    rw [show (1509 : ℕ) = 3 * 503 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have hsp : List.range' 1 160 = List.range' 1 40 ++ (List.range' 41 40 ++ (List.range' 81 40 ++ (List.range' 121 40))) := by decide
  have h0 : ((List.range' 1 40).map (fun i => legB 3 i * legB 503 i)).sum = 1 := by decide
  have h1 : ((List.range' 41 40).map (fun i => legB 3 i * legB 503 i)).sum = 7 := by decide
  have h2 : ((List.range' 81 40).map (fun i => legB 3 i * legB 503 i)).sum = 2 := by decide
  have h3 : ((List.range' 121 40).map (fun i => legB 3 i * legB 503 i)).sum = -11 := by decide
  rw [hsp, List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append, h0, h1, h2, h3]
  norm_num

private lemma sum_jacobi_1653 : ∑ i ∈ Finset.Icc (1 : ℕ) 23, jacobiSym (i : ℤ) 1653 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1653 = legB 3 i * legB 19 i * legB 29 i := by
    intro i
    rw [show (1653 : ℕ) = 3 * 19 * 29 by norm_num, jacobiSym.mul_right, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 23).map (fun i => legB 3 i * legB 19 i * legB 29 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1677 : ∑ i ∈ Finset.Icc (1 : ℕ) 23, jacobiSym (i : ℤ) 1677 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1677 = legB 3 i * legB 13 i * legB 43 i := by
    intro i
    rw [show (1677 : ℕ) = 3 * 13 * 43 by norm_num, jacobiSym.mul_right, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 23).map (fun i => legB 3 i * legB 13 i * legB 43 i)).sum = -1 := by decide
  rw [h0]; norm_num

private lemma sum_jacobi_1821 : ∑ i ∈ Finset.Icc (1 : ℕ) 55, jacobiSym (i : ℤ) 1821 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 1821 = legB 3 i * legB 607 i := by
    intro i
    rw [show (1821 : ℕ) = 3 * 607 by norm_num, jacobiSym.mul_right, legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num), legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have hsp : List.range' 1 55 = List.range' 1 40 ++ (List.range' 41 15) := by decide
  have h0 : ((List.range' 1 40).map (fun i => legB 3 i * legB 607 i)).sum = 3 := by decide
  have h1 : ((List.range' 41 15).map (fun i => legB 3 i * legB 607 i)).sum = -4 := by decide
  rw [hsp, List.map_append, List.sum_append, h0, h1]
  norm_num

theorem OMA.solution :
    OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hmod hsqf hj7 hj1113
  have hk_cases : k = 933 ∨ k = 957 ∨ k = 981 ∨ k = 1005 ∨ k = 1029 ∨ k = 1053 ∨ k = 1077 ∨ k = 1101 ∨ k = 1125 ∨ k = 1149 ∨ k = 1173 ∨ k = 1197 ∨ k = 1221 ∨ k = 1245 ∨ k = 1269 ∨ k = 1293 ∨ k = 1317 ∨ k = 1341 ∨ k = 1365 ∨ k = 1389 ∨ k = 1413 ∨ k = 1437 ∨ k = 1461 ∨ k = 1485 ∨ k = 1509 ∨ k = 1533 ∨ k = 1557 ∨ k = 1581 ∨ k = 1605 ∨ k = 1629 ∨ k = 1653 ∨ k = 1677 ∨ k = 1701 ∨ k = 1725 ∨ k = 1749 ∨ k = 1773 ∨ k = 1797 ∨ k = 1821 ∨ k = 1845 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨37, by norm_num, by norm_num, sum_jacobi_933⟩
  · exfalso; have h7 : jacobiSym 7 957 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exact ⟨38, by norm_num, by norm_num, sum_jacobi_1005⟩
  · exfalso; exact (by decide : Nat.Prime 7).not_isUnit (hsqf 7 (by norm_num))
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1077 = -1 := by norm_num
    omega
  · exact ⟨115, by norm_num, by norm_num, sum_jacobi_1101⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exact ⟨118, by norm_num, by norm_num, sum_jacobi_1149⟩
  · exact ⟨20, by norm_num, by norm_num, sum_jacobi_1173⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1221 = -1 := by norm_num
    omega
  · exfalso; have h7 : jacobiSym 7 1245 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1293 = -1 := by norm_num
    omega
  · exact ⟨37, by norm_num, by norm_num, sum_jacobi_1317⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1365 = 0 := by norm_num
    omega
  · exfalso; have h7 : jacobiSym 7 1389 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h11 : jacobiSym 11 1437 = -1 := by norm_num
    have h13 : jacobiSym 13 1437 = -1 := by norm_num
    omega
  · exfalso; have h7 : jacobiSym 7 1461 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exact ⟨160, by norm_num, by norm_num, sum_jacobi_1509⟩
  · exfalso; have h7 : jacobiSym 7 1533 = 0 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1581 = -1 := by norm_num
    omega
  · exfalso; have h11 : jacobiSym 11 1605 = -1 := by norm_num
    have h13 : jacobiSym 13 1605 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exact ⟨23, by norm_num, by norm_num, sum_jacobi_1653⟩
  · exact ⟨23, by norm_num, by norm_num, sum_jacobi_1677⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; exact (by decide : Nat.Prime 5).not_isUnit (hsqf 5 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1749 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 1797 = -1 := by norm_num
    omega
  · exact ⟨55, by norm_num, by norm_num, sum_jacobi_1821⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
