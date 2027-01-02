import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
No solution of `A ^ 4 + B ^ p = C ^ p` with `1 ≤ A ≤ 75`, `B ≠ 0`, `p` prime, `p ≥ 3`,
`gcd A B = 1` and `C ≥ 2` exists (the other hypotheses are not needed). Write `d = C - B`:
then `d ≥ 1`, `d ∣ A ^ 4` and `d ^ p ≤ A ^ 4`; also `A ^ 4 = C ^ p - B ^ p ≥ 2 ^ (p - 1)` gives
`p ≤ 25`, and `d ^ p ≤ 75 ^ 4 < 317 ^ 3 ≤ 317 ^ p` gives `d ≤ 316`. For every `A ≤ 75`, prime
`p ≤ 25` and `d ≤ DmaxOf p` (a table of `⌊75 ^ (4 / p)⌋`) with `d ^ p ≤ A ^ 4` and `d ∣ A ^ 4`,
the kernel check computes `B₀`, the largest `B ≤ hiOf p` with `(B + d) ^ p - B ^ p ≤ A ^ 4`
(binary search), and verifies that `(B₀ + d) ^ p - B₀ ^ p ≤ A ^ 4 < (B₀ + 1 + d) ^ p - (B₀ + 1) ^ p`
and that `1 ≤ B₀` with `(B₀ + d) ^ p - B₀ ^ p = A ^ 4` forces `gcd A B₀ ≠ 1`. Since
`B ↦ (B + d) ^ p - B ^ p` is strictly increasing (binomial expansion), any solution has
`B = B₀`, contradicting `gcd A B = 1`.
-/

namespace Aux

private def g (B d p : ℕ) : ℕ := (B + d) ^ p - B ^ p

private def bs (A4 d p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | lo, hi, 0 => lo
  | lo, hi, fuel + 1 =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if g mid d p ≤ A4 then bs A4 d p mid hi fuel else bs A4 d p lo mid fuel

private def hiOf (p : ℕ) : ℕ :=
  if p = 3 then 3250 else if p = 5 then 61 else if p = 7 then 16 else 8

private def okTriple (A A4 d p : ℕ) : Bool :=
  let B := bs A4 d p 0 (hiOf p) 14
  decide (g B d p ≤ A4) && decide (A4 < g (B + 1) d p) &&
    decide (¬ (1 ≤ B ∧ g B d p = A4) ∨ Nat.gcd A B ≠ 1)

private def DmaxOf (p : ℕ) : ℕ :=
  if p = 3 then 316 else if p = 5 then 31 else if p = 7 then 11 else if p = 11 then 4
  else if p = 13 then 3 else if p = 17 then 2 else if p = 19 then 2 else if p = 23 then 2
  else 316

private def okD (A A4 p d : ℕ) : Bool :=
  if d ^ p ≤ A4 then (if A4 % d = 0 then okTriple A A4 d p else true) else true

private def loopD (A A4 p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => okD A A4 p d && loopD A A4 p fuel (d + 1)

set_option maxRecDepth 100000 in
private lemma dmax_ok : ∀ j : Fin 23,
    decide (Nat.Prime (3 + j.val)) = true →
    DmaxOf (3 + j.val) < 317 ∧ (75 : ℕ) ^ 4 < (DmaxOf (3 + j.val) + 1) ^ (3 + j.val) := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma all_ok : ∀ i : Fin 75, ∀ j : Fin 23,
    decide (Nat.Prime (3 + j.val)) = true →
    loopD (1 + i.val) ((1 + i.val) ^ 4) (3 + j.val) (DmaxOf (3 + j.val)) 1 = true := by
  decide +kernel

private lemma loopD_spec (A A4 p : ℕ) : ∀ fuel d : ℕ, loopD A A4 p fuel d = true →
    ∀ d0 : ℕ, d ≤ d0 → d0 < d + fuel → okD A A4 p d0 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d h d0 h1 h2
    omega
  | succ f ih =>
    intro d h d0 h1 h2
    simp only [loopD, Bool.and_eq_true] at h
    rcases h with ⟨h1', h2'⟩
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · rw [← heq]; exact h1'
    · exact ih (d + 1) h2' d0 (by omega) (by omega)

private lemma okD_spec (A A4 p d : ℕ) (hp : d ^ p ≤ A4) (hd : A4 % d = 0) :
    okD A A4 p d = true → okTriple A A4 d p = true := by
  intro h
  simp only [okD, if_pos hp, if_pos hd] at h
  exact h

private lemma g_eq_sum (B d p : ℕ) :
    g B d p = ∑ m ∈ Finset.range p, B ^ m * d ^ (p - m) * p.choose m := by
  unfold g
  have hadd := add_pow B d p
  simp only [Nat.cast_id] at hadd
  rw [Finset.sum_range_succ] at hadd
  have hlast : B ^ p * d ^ (p - p) * p.choose p = B ^ p := by simp
  rw [hlast] at hadd
  rw [hadd]
  omega

private lemma g_strictMono {d p : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    StrictMono (fun B => g B d p) := by
  intro b b' hlt
  show g b d p < g b' d p
  rw [g_eq_sum b d p, g_eq_sum b' d p]
  apply Finset.sum_lt_sum
  · intro m hm
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (pow_le_pow_left₀ (Nat.zero_le _) hlt.le m))
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have hb : b ^ 1 < b' ^ 1 := by simpa using hlt
    have hc : 0 < d ^ (p - 1) := pow_pos (by omega) _
    have hd1 : 0 < p.choose 1 := by
      have hpc : p.choose 1 = p := by simp
      omega
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hb hc) hd1

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B C p hAle hA0 hB0 hC0 hp2 hk hgcd hcopC hC2 hpar hEvenA hEvenB hEvenC hEq
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hCge2 : 2 ≤ C := hC2.1
  have hA4pos : 0 < A ^ 4 := pow_pos (by omega) 4
  have hClt : B < C := by
    by_contra hcon
    have hle : C ≤ B := by omega
    have h1 : C ^ p ≤ B ^ p := pow_le_pow_left₀ (Nat.zero_le _) hle p
    omega
  have hpge : 3 ≤ p := by omega
  have hCpow_ge : C ^ (p - 1) ≤ C ^ p - B ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hCB : B ≤ C - 1 := by omega
    have h1 : B ^ p ≤ (C - 1) ^ p := pow_le_pow_left₀ (Nat.zero_le _) hCB p
    have h2 : C ^ p - (C - 1) ^ p ≤ C ^ p - B ^ p := Nat.sub_le_sub_left h1 _
    have hX : (C - 1) ^ p = (C - 1) ^ (p - 1) * (C - 1) := by
      conv_lhs => rw [hp1]
      exact pow_succ _ _
    have hY : C ^ p = C ^ (p - 1) * C := by
      conv_lhs => rw [hp1]
      exact pow_succ _ _
    have h4 : (C - 1) ^ p ≤ C ^ (p - 1) * (C - 1) := by
      rw [hX]
      exact Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) (by omega) (p - 1))
    have h5 : C ^ p = C ^ (p - 1) * (C - 1) + C ^ (p - 1) := by
      calc C ^ p = C ^ (p - 1) * C := hY
        _ = C ^ (p - 1) * ((C - 1) + 1) := by
            rw [show C - 1 + 1 = C by omega]
        _ = C ^ (p - 1) * (C - 1) + C ^ (p - 1) := by rw [mul_add, mul_one]
    omega
  have hApow : C ^ p - B ^ p = A ^ 4 := by omega
  have h2p : 2 ^ (p - 1) ≤ A ^ 4 := by
    have h2 : (2 : ℕ) ^ (p - 1) ≤ C ^ (p - 1) :=
      pow_le_pow_left₀ (by norm_num) hCge2 (p - 1)
    omega
  have hA4le : A ^ 4 ≤ 75 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hAle 4
  have h75 : (75 : ℕ) ^ 4 < 2 ^ 25 := by norm_num
  have hp25 : p ≤ 25 := by
    by_contra hcon
    have h25 : 2 ^ 25 ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  set d := C - B with hd
  have hd1 : 1 ≤ d := by omega
  have hdvd : d ∣ A ^ 4 := by
    have h := Nat.sub_dvd_pow_sub_pow C B p
    rw [hApow] at h
    exact h
  have hdp : d ^ p ≤ A ^ 4 := by
    have hbin : B ^ p + d ^ p ≤ C ^ p := by
      have hCB : C = B + d := by omega
      rw [hCB]
      exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
    omega
  have hpmem : decide (Nat.Prime (3 + (p - 3))) = true := by
    have h : 3 + (p - 3) = p := by omega
    rw [h]
    exact decide_eq_true hk
  have hpeq : 3 + (p - 3) = p := by omega
  have hdmax := Aux.dmax_ok ⟨p - 3, by omega⟩ hpmem
  simp only [Fin.val_mk] at hdmax
  rw [hpeq] at hdmax
  obtain ⟨hDlt, hDpow⟩ := hdmax
  have hdle : d ≤ Aux.DmaxOf p := by
    by_contra hcon
    have h1 : (Aux.DmaxOf p + 1) ^ p ≤ d ^ p :=
      pow_le_pow_left₀ (Nat.zero_le _) (by omega) p
    omega
  have hloop := Aux.all_ok ⟨A - 1, by omega⟩ ⟨p - 3, by omega⟩ hpmem
  simp only [Fin.val_mk] at hloop
  have hAeq : 1 + (A - 1) = A := by omega
  rw [hAeq, hpeq] at hloop
  have hspec := Aux.loopD_spec A (A ^ 4) p (Aux.DmaxOf p) 1 hloop d (by omega) (by omega)
  have hok : Aux.okTriple A (A ^ 4) d p = true :=
    Aux.okD_spec A (A ^ 4) p d hdp (Nat.dvd_iff_mod_eq_zero.mp hdvd) hspec
  set B0 := Aux.bs (A ^ 4) d p 0 (Aux.hiOf p) 14 with hB0def
  unfold Aux.okTriple at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlo1, hlo2⟩, hlo3⟩ := hok
  rw [← hB0def] at hlo1 hlo2 hlo3
  have hmono : StrictMono (fun B => Aux.g B d p) :=
    Aux.g_strictMono (d := d) (p := p) hd1 (by omega)
  have hgB : Aux.g B d p = A ^ 4 := by
    unfold Aux.g
    have hBC : B + d = C := by omega
    rw [hBC]
    omega
  by_cases hle : B ≤ B0
  · by_cases heq : B = B0
    · rw [heq] at hgB
      rw [heq] at hgcd
      rcases hlo3 with hnot | hg
      · exact hnot ⟨by omega, hgB⟩
      · exact hg hgcd
    · have hlt : B < B0 := by omega
      have hlt2 : Aux.g B d p < Aux.g B0 d p := hmono hlt
      omega
  · have hlt : B0 < B := by omega
    have h2 : Aux.g (B0 + 1) d p ≤ Aux.g B d p := hmono.monotone (by omega)
    omega
