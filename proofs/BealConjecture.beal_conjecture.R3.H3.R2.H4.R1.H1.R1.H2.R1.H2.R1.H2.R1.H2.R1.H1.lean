import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def bealR_r5go (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 5 ≤ n then bealR_r5go n f ((lo + hi) / 2) hi
    else bealR_r5go n f lo ((lo + hi) / 2)

def bealR_r5 (n : ℕ) : ℕ := bealR_r5go n 30 0 16384

def bealR_chkQ (Q : ℕ) : Bool :=
  decide (bealR_r5 Q ^ 5 < Q) && decide (Q < (bealR_r5 Q + 1) ^ 5)

def bealR_chk (u : ℕ) : Bool :=
  (u % 5 == 0 || bealR_chkQ ((u ^ 7 + (3125 - u) ^ 7) / 3125))

theorem bealR_chk_all : (List.range 838).all (fun i => bealR_chk (1563 + i)) = true := by
  decide +kernel

theorem bealR_chk_ok (u : ℕ) (h1 : 1563 ≤ u) (h2 : u ≤ 2400) : bealR_chk u = true := by
  have h := bealR_chk_all
  rw [List.all_eq_true] at h
  have e : u = 1563 + (u - 1563) := by omega
  rw [e]
  exact h (u - 1563) (List.mem_range.mpr (by omega))

theorem bealR_chkQ_sound (t : ℕ) (h : bealR_chkQ (t ^ 5) = true) : False := by
  unfold bealR_chkQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  generalize bealR_r5 (t ^ 5) = k at h1 h2
  have a : k < t := by
    by_contra hc
    have : t ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have b : t < k + 1 := by
    by_contra hc
    have : (k + 1) ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  omega

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v s t h1 h2 hv hvu huv h7uv h7s h7t hS hs3 ht337 ht14 ht2 hus hvs hst hprimes htlt hcheb hgauss hm2 hm3 hQ
  have hs5 : s = 5 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h' : s ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have e : (4:ℕ) ^ 5 = 1024 := by norm_num
      rw [e] at h'
      omega
    · have h' : 6 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hgt 5
      have e : (6:ℕ) ^ 5 = 7776 := by norm_num
      rw [e] at h'
      omega
  subst hs5
  have hS' : u + v = 3125 := by rw [hS]; norm_num
  have hu5 : u % 5 ≠ 0 := by
    intro h0
    have h5u : 5 ∣ u := Nat.dvd_of_mod_eq_zero h0
    have h5v : 5 ∣ v := by omega
    have hg := Nat.dvd_gcd h5u h5v
    rw [huv.gcd_eq_one] at hg
    omega
  have hvu' : v = 3125 - u := by omega
  rw [hS', hvu'] at hQ
  have hc := bealR_chk_ok u (by omega) (by omega)
  unfold bealR_chk at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with hc | hc
  · exact hu5 hc
  · rw [hQ] at hc
    exact bealR_chkQ_sound t hc
