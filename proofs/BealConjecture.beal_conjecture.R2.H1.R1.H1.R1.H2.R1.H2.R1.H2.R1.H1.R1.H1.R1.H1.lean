import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Nothing meets all the conditions. If a^p + b^p = c^p (a ≤ 375, p an odd prime ≥ 5):
The branch p ∣ a is impossible by size: c - b = p^(p-1) u^p ≥ 625 > 375 ≥ a ≥ c - b.
In the branch ¬ p ∣ a we have c - b = u^p and S = ∑_{k<p} c^k b^{p-1-k} = v^p with
c^{p-1} ≤ v^p ≤ p c^{p-1}, v ≤ a ≤ 375. Then u^p = c - b ≥ 3126 if u ≥ 5, contradicting
v^p ≤ 75^p < 3126^{p-1}; so u ∈ {1, 3}. Mod p (c^p = a^p + b^p and c - b = u^p) gives
u v = a ≡ c - b = u^p ≡ u (mod p), so p ∣ v - 1 and p ≤ 374.
c ≤ 1650 (1651^4 > 375^5), and modulo b resp. c the sum gives
v^p ≡ u^{p(p-1)} (mod b) and v^p ≡ b^{p-1} (mod c). The bounds and u ∈ {1,3} leave
only a few dozen (u, v, p); a kernel check over the residues b ≡ u v - u^p and b ≡ -u v
(mod 8) (from the parity hypotheses) with b ≤ 1650 shows no solution. -/

namespace Aux

lemma add_pow_ge (x y n : ℕ) (hn : 1 ≤ n) : x ^ n + y ^ n ≤ (x + y) ^ n := by
  rw [add_pow]
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun m => x ^ m * y ^ (n - m) * Nat.choose n m)
    (fun t _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)] at hle
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.sub_zero,
    Nat.sub_self, mul_one] at hle
  exact le_trans (by omega : x ^ n + y ^ n ≤ y ^ n + x ^ n) hle

lemma le_sum_term (c b p : ℕ) (hp : 1 ≤ p) :
    c ^ (p - 1) ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := by
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (p - 1 - k))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : p - 1 < p))
  simpa using h

lemma sum_le (c b p : ℕ) (hbc : b ≤ c) :
    (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) ≤ p * c ^ (p - 1) := by
  have h1 : ∀ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) ≤ c ^ (p - 1) := by
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    have hb : b ^ (p - 1 - k) ≤ c ^ (p - 1 - k) := Nat.pow_le_pow_left hbc _
    have h2 : c ^ k * b ^ (p - 1 - k) ≤ c ^ k * c ^ (p - 1 - k) := Nat.mul_le_mul_left _ hb
    have h3 : c ^ k * c ^ (p - 1 - k) = c ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    exact h2.trans_eq h3
  calc (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k))
      ≤ ∑ k ∈ Finset.range p, c ^ (p - 1) := Finset.sum_le_sum h1
    _ = p * c ^ (p - 1) := by simp

lemma prime_dvd_pred (a b c p u v : ℕ) (hp : p.Prime) (hpnot : ¬ p ∣ a) (huv : u * v = a)
    (hcb : c - b = u ^ p) (hgoal : a ^ p + b ^ p = c ^ p) (hbc : b < c) (hv : 0 < v) :
    p ∣ v - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hble : b ≤ c := by omega
  have h1 : ((c : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) + ((b : ℕ) : ZMod p) := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hgoal
    push_cast at h
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at h
    exact h.symm
  have h2 : ((c - b : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hble]
    push_cast
    rw [h1]
    ring
  have h3 : ((u : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
    have h := h2
    rw [hcb] at h
    have h' := h.symm
    push_cast at h'
    rw [ZMod.pow_card] at h'
    exact h'.symm
  have h5 : ((u : ℕ) : ZMod p) * ((v : ℕ) : ZMod p) = ((u : ℕ) : ZMod p) := by
    have h : ((u * v : ℕ) : ZMod p) = ((u : ℕ) : ZMod p) * ((v : ℕ) : ZMod p) := Nat.cast_mul u v
    rw [huv, ← h3] at h
    exact h.symm
  have h6 : ((u : ℕ) : ZMod p) * (((v : ℕ) : ZMod p) - 1) = 0 := by
    rw [mul_sub, mul_one, h5, sub_self]
  rcases mul_eq_zero.mp h6 with hu0 | hv0
  · rw [ZMod.natCast_eq_zero_iff] at hu0
    exact absurd (Dvd.dvd.mul_right hu0 v) (by rwa [← huv] at hpnot)
  · have hv1 : ((v - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ v)]
      simpa using hv0
    rwa [ZMod.natCast_eq_zero_iff] at hv1

lemma dvd_mod (b c p u v : ℕ) (hp : 1 ≤ p) (hb : 0 < b) (hc : c = b + u ^ p)
    (hsum : (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) :
    v ^ p % b = u ^ (p * (p - 1)) % b := by
  have hbc : ((v ^ p : ℕ) : ZMod b) = ((u ^ (p * (p - 1)) : ℕ) : ZMod b) := by
    rw [← hsum]
    push_cast
    rw [Finset.sum_eq_single (p - 1)]
    · have h1 : (p - 1) - (p - 1) = 0 := by omega
      rw [h1, pow_zero, mul_one, hc]
      push_cast
      rw [ZMod.natCast_self, zero_add, pow_mul]
    · intro k hk hne
      have hkp : k < p := Finset.mem_range.mp hk
      have hge : 0 < p - 1 - k := by omega
      rw [show ((b : ZMod b)) = 0 from ZMod.natCast_self b, zero_pow (by omega : p - 1 - k ≠ 0), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : p - 1 < p)) hmem
  exact (ZMod.natCast_eq_natCast_iff' (v ^ p) (u ^ (p * (p - 1))) b).mp hbc

def scanOne (p up vp aq upow b : ℕ) : Bool :=
  if b = 0 then true
  else if vp % b == upow % b then ((b + up) ^ p != b ^ p + aq)
  else true

def scanRes (p up vp aq upow r : ℕ) : Bool :=
  (List.range 208).all fun k => scanOne p up vp aq upow (r + 8 * k)

lemma res_even (x w b : ℕ) (h : x % 8 = (b + w) % 8) : b % 8 = (x + 8 - w % 8) % 8 := by
  have hwlt : w % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have key : x + 8 - w % 8 = x + (8 - w % 8) := by omega
  rw [key]
  have hwv : w = 8 * (w / 8) + w % 8 := by omega
  have hbw : b + w ≡ x [MOD 8] := h.symm
  have h1 : x + (8 - w % 8) ≡ (b + w) + (8 - w % 8) [MOD 8] := by
    have h2 : (b + w) + (8 - w % 8) ≡ x + (8 - w % 8) [MOD 8] :=
      Nat.ModEq.add_right _ hbw
    exact h2.symm
  have h2 : (b + w) + (8 - w % 8) ≡ b [MOD 8] := by
    have e : (b + w) + (8 - w % 8) = b + 8 * (w / 8 + 1) := by omega
    rw [Nat.ModEq, e, Nat.add_mul_mod_self_left]
  have h3 : b % 8 ≡ x + (8 - w % 8) [MOD 8] := by
    have h4 : b % 8 ≡ b [MOD 8] := Nat.mod_modEq b 8
    exact h4.trans (h2.symm.trans h1.symm)
  have h3' : b % 8 ≡ (x + (8 - w % 8)) % 8 [MOD 8] :=
    h3.trans (Nat.mod_modEq (x + (8 - w % 8)) 8).symm
  exact Nat.ModEq.eq_of_lt_of_lt h3' (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

lemma res_odd (x b : ℕ) (h : (x + b) % 8 = 0) : b % 8 = (8 - x % 8) % 8 := by
  have hx : x = 8 * (x / 8) + x % 8 := by omega
  have hlt : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : (x % 8 + b) % 8 = 0 := by
    have e : x + b = (x % 8 + b) + 8 * (x / 8) := by omega
    rw [e, Nat.add_mul_mod_self_left] at h
    exact h
  have h3 : (b + x % 8) % 8 = 0 := by
    rw [show b + x % 8 = x % 8 + b by omega]
    exact h2
  have hd : 8 ∣ b + x % 8 := Nat.dvd_of_mod_eq_zero h3
  obtain ⟨q, hq⟩ := hd
  omega

lemma finish (p up vp aq upow b : ℕ) (hdiv : vp % b = upow % b)
    (hgoal' : (b + up) ^ p = b ^ p + aq) (hb : 0 < b) (hb1650 : b ≤ 1650)
    (r : ℕ) (hrlt : r < 8) (hbm : b % 8 = r) (hsc : scanRes p up vp aq upow r = true) : False := by
  have hkb : b = r + 8 * (b / 8) := by omega
  have hklt : b / 8 < 208 := by omega
  have hstep := List.all_eq_true.mp hsc (b / 8) (List.mem_range.mpr hklt)
  rw [← hkb] at hstep
  have hbne : b ≠ 0 := by omega
  have hcond : (vp % b == upow % b) = true := beq_iff_eq.mpr hdiv
  simp [scanOne, hbne, hcond] at hstep
  exact hstep hgoal'

def scanVP (u v p : ℕ) : Bool :=
  let up := u ^ p
  let vp := v ^ p
  let aq := (u * v) ^ p
  let upow := if u = 1 then 1 else u ^ (p * (p - 1))
  scanRes p up vp aq upow ((u * v + 8 - up % 8) % 8) &&
    scanRes p up vp aq upow ((8 - (u * v) % 8) % 8)

def okVP (u v p : ℕ) : Bool :=
  if (v % 2 == 1) && decide (300 < u * v) && decide (u * v ≤ 375) && decide (5 ≤ p) &&
      ((v - 1) % p == 0) then scanVP u v p else true

lemma okVP_true (u v p : ℕ) (h1 : v % 2 = 1) (h2 : 300 < u * v) (h3 : u * v ≤ 375)
    (h4 : 5 ≤ p) (h5 : (v - 1) % p = 0) (hsc : scanVP u v p = true) : okVP u v p = true := by
  simp [okVP, h1, h2, h3, h4, h5, hsc]

lemma scanVP_of_okVP (u v p : ℕ) (h1 : v % 2 = 1) (h2 : 300 < u * v) (h3 : u * v ≤ 375)
    (h4 : 5 ≤ p) (h5 : (v - 1) % p = 0) (hok : okVP u v p = true) : scanVP u v p = true := by
  simp [okVP, h1, h2, h3, h4, h5] at hok
  exact hok

def checkAll1 : Bool :=
  (List.range 38).all fun i => (List.range 371).all fun j => okVP 1 (301 + 2 * i) (5 + j)

def checkAll3 : Bool :=
  (List.range 13).all fun i => (List.range 371).all fun j => okVP 3 (101 + 2 * i) (5 + j)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b c p u v hlo hhi ha hb hbc hc6 haodd hab hac hbcop hp hpod hp5 hu hv huodd hvodd hnpv
    huv hprod hpar hevenb hevenc hbranch
  intro hgoal
  have hgg : a ^ p = c ^ p - b ^ p := by omega
  -- the two kernel checks
  have hchk1 : Aux.checkAll1 = true := by decide +kernel
  have hchk3 : Aux.checkAll3 = true := by decide +kernel
  rcases hbranch with ⟨hnpa, huv_a, hcb, hsum⟩ | ⟨hpa, hpuv_a, hcb, hsum⟩
  · -- ===== branch ¬ p ∣ a =====
    have hc_eq : c = b + u ^ p := by omega
    have hble : b ≤ c := by omega
    have hSge : c ^ (p - 1) ≤ v ^ p := by
      have h := Aux.le_sum_term c b p (by omega)
      rw [hsum] at h
      exact h
    have hSle : v ^ p ≤ p * c ^ (p - 1) := by
      have h := Aux.sum_le c b p hble
      rw [hsum] at h
      exact h
    have hucases : u = 1 ∨ u = 3 ∨ 5 ≤ u := by
      obtain ⟨t, ht⟩ := huodd
      omega
    have hpu : p ∣ v - 1 := Aux.prime_dvd_pred a b c p u v hp hnpa huv_a hcb hgoal hbc hv
    have hvp : v ≤ 375 := by
      have h1 : v ≤ u * v := by
        have h := Nat.le_mul_of_pos_left v hu
        omega
      omega
    -- b modulo 8
    have hbmod8 : b % 8 = (u * v + 8 - u ^ p % 8) % 8 ∨ b % 8 = (8 - (u * v) % 8) % 8 := by
      by_cases hb2 : 2 ∣ b
      · left
        have h := (hevenb hb2).2.2
        have hv8 : (u * v) % 8 = (b + u ^ p) % 8 := by
          rw [huv_a, ← hc_eq]
          exact h
        exact Aux.res_even (u * v) (u ^ p) b hv8
      · right
        have hbodd2 : b % 2 = 1 := by
          have h0 : b % 2 ≠ 0 := by
            intro h0
            exact hb2 (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hbu : Odd b := Nat.odd_iff.mpr hbodd2
        have hcu : Odd (u ^ p) := huodd.pow
        have hevc : Even c := by
          rw [hc_eq]
          exact Odd.add_odd hbu hcu
        have h8 := hevenc (even_iff_two_dvd.mp hevc)
        have h80 : (u * v + b) % 8 = 0 := by
          have h := Nat.mod_eq_zero_of_dvd h8
          rwa [← huv_a] at h
        exact Aux.res_odd (u * v) b h80
    -- c ≤ 1650
    have hc1650 : c ≤ 1650 := by
      by_contra hcon
      push_neg at hcon
      have h1651 : 1651 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hcon 4
      have hsplit : c ^ (p - 1) = c ^ 4 * c ^ (p - 5) := by
        rw [← pow_add, show 4 + (p - 5) = p - 1 by omega]
      have hge : 375 ^ (p - 5) ≤ c ^ (p - 5) := Nat.pow_le_pow_left (by omega) _
      have hbig : (375 : ℕ) ^ 5 < 1651 ^ 4 := by norm_num
      have hsp : (375 : ℕ) ^ p = 375 ^ 5 * 375 ^ (p - 5) := by
        rw [← pow_add, show 5 + (p - 5) = p by omega]
      have hvp' : v ^ p ≤ 375 ^ p := Nat.pow_le_pow_left hvp p
      have h2 : 1651 ^ 4 * 375 ^ (p - 5) ≤ v ^ p := by
        rw [hsplit] at hSge
        exact le_trans (Nat.mul_le_mul h1651 hge) hSge
      have h3 : 375 ^ p < 1651 ^ 4 * 375 ^ (p - 5) := by
        rw [hsp]
        have hpp : 0 < 375 ^ (p - 5) := pow_pos (by norm_num) _
        exact Nat.mul_lt_mul_of_pos_right hbig hpp
      omega
    have hb1650 : b ≤ 1650 := by omega
    have hdiv := Aux.dvd_mod b c p u v (by omega) hb hc_eq hsum
    -- goal shape
    have hgoal' : (b + u ^ p) ^ p = b ^ p + (u * v) ^ p := by
      calc (b + u ^ p) ^ p = c ^ p := by rw [hc_eq]
        _ = a ^ p + b ^ p := hgoal.symm
        _ = (u * v) ^ p + b ^ p := by rw [← huv_a]
        _ = b ^ p + (u * v) ^ p := by ring
    rcases hucases with hu1 | hu3 | hu5
    · -- ===== u = 1 =====
      subst hu1
      have hc1 : c = b + 1 := by simpa using hc_eq
      have hbm8 : b % 8 = (1 * v + 8 - 1 ^ p % 8) % 8 ∨ b % 8 = (8 - (1 * v) % 8) % 8 := hbmod8
      have hv301 : 301 ≤ v := by
        have h : 1 * v = a := huv_a
        simp only [one_mul] at h
        omega
      have hp374 : p ≤ 374 := by
        have h := Nat.le_of_dvd (by omega : 0 < v - 1) hpu
        omega
      obtain ⟨s, hs⟩ := hvodd
      obtain ⟨i, rfl⟩ : ∃ i, v = 301 + 2 * i := ⟨s - 150, by omega⟩
      have hi38 : i < 38 := by omega
      have hpmem : p - 5 < 371 := by omega
      have hok : Aux.okVP 1 (301 + 2 * i) p = true := by
        have h1 := List.all_eq_true.mp hchk1 i (List.mem_range.mpr hi38)
        have h2 := List.all_eq_true.mp h1 (p - 5) (List.mem_range.mpr hpmem)
        rwa [show 5 + (p - 5) = p by omega] at h2
      have hg1 : (301 + 2 * i) % 2 = 1 := by omega
      have hg2 : 300 < 1 * (301 + 2 * i) := by omega
      have hg3 : 1 * (301 + 2 * i) ≤ 375 := by omega
      have hg4 : 5 ≤ p := hp5
      have hg5 : (301 + 2 * i - 1) % p = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hpu)
      have hscan : Aux.scanVP 1 (301 + 2 * i) p = true :=
        Aux.scanVP_of_okVP 1 (301 + 2 * i) p hg1 hg2 hg3 hg4 hg5 hok
      simp only [Aux.scanVP] at hscan
      try simp only [if_pos rfl] at hscan
      rw [Bool.and_eq_true] at hscan
      obtain ⟨hscE, hscO⟩ := hscan
      have hdiv' : ((301 + 2 * i) ^ p) % b = 1 % b := by
        simpa using hdiv
      rcases hbm8 with hbm | hbm
      · exact Aux.finish p (1 ^ p) ((301 + 2 * i) ^ p) ((1 * (301 + 2 * i)) ^ p) 1
          b hdiv' hgoal' hb hb1650 _ (Nat.mod_lt _ (by norm_num)) hbm hscE
      · exact Aux.finish p (1 ^ p) ((301 + 2 * i) ^ p) ((1 * (301 + 2 * i)) ^ p) 1
          b hdiv' hgoal' hb hb1650 _ (Nat.mod_lt _ (by norm_num)) hbm hscO
    · -- ===== u = 3 =====
      subst hu3
      have hbm8 : b % 8 = (3 * v + 8 - 3 ^ p % 8) % 8 ∨ b % 8 = (8 - (3 * v) % 8) % 8 := hbmod8
      have hv101 : 101 ≤ v := by
        have h : 3 * v = a := huv_a
        omega
      have hp374 : p ≤ 374 := by
        have h := Nat.le_of_dvd (by omega : 0 < v - 1) hpu
        omega
      have hv125 : v ≤ 125 := by
        have h : 3 * v = a := huv_a
        omega
      obtain ⟨s, hs⟩ := hvodd
      obtain ⟨i, rfl⟩ : ∃ i, v = 101 + 2 * i := ⟨s - 50, by omega⟩
      have hi13 : i < 13 := by omega
      have hpmem : p - 5 < 371 := by omega
      have hok : Aux.okVP 3 (101 + 2 * i) p = true := by
        have h1 := List.all_eq_true.mp hchk3 i (List.mem_range.mpr hi13)
        have h2 := List.all_eq_true.mp h1 (p - 5) (List.mem_range.mpr hpmem)
        rwa [show 5 + (p - 5) = p by omega] at h2
      have hg1 : (101 + 2 * i) % 2 = 1 := by omega
      have hg2 : 300 < 3 * (101 + 2 * i) := by omega
      have hg3 : 3 * (101 + 2 * i) ≤ 375 := by omega
      have hg4 : 5 ≤ p := hp5
      have hg5 : (101 + 2 * i - 1) % p = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hpu)
      have hscan : Aux.scanVP 3 (101 + 2 * i) p = true :=
        Aux.scanVP_of_okVP 3 (101 + 2 * i) p hg1 hg2 hg3 hg4 hg5 hok
      simp only [Aux.scanVP] at hscan
      try simp only [if_neg (by decide : ¬ ((3 : ℕ) = 1))] at hscan
      rw [Bool.and_eq_true] at hscan
      obtain ⟨hscE, hscO⟩ := hscan
      have hdiv' : ((101 + 2 * i) ^ p) % b = (3 ^ (p * (p - 1))) % b := by
        simpa using hdiv
      rcases hbm8 with hbm | hbm
      · exact Aux.finish p (3 ^ p) ((101 + 2 * i) ^ p) ((3 * (101 + 2 * i)) ^ p) (3 ^ (p * (p - 1)))
          b hdiv' hgoal' hb hb1650 _ (Nat.mod_lt _ (by norm_num)) hbm hscE
      · exact Aux.finish p (3 ^ p) ((101 + 2 * i) ^ p) ((3 * (101 + 2 * i)) ^ p) (3 ^ (p * (p - 1)))
          b hdiv' hgoal' hb hb1650 _ (Nat.mod_lt _ (by norm_num)) hbm hscO
    · -- ===== u ≥ 5 =====
      have hc3126 : 3126 ≤ c := by
        have h3125 : (5 : ℕ) ^ 5 ≤ u ^ p := by
          have h1 : 5 ^ p ≤ u ^ p := Nat.pow_le_pow_left hu5 p
          have h2 : 5 ^ 5 ≤ 5 ^ p := Nat.pow_le_pow_right (by norm_num) hp5
          omega
        have h5 : (5 : ℕ) ^ 5 = 3125 := by norm_num
        omega
      have hv75 : v ≤ 75 := by
        have h1 : 5 * v ≤ u * v := Nat.mul_le_mul_right v hu5
        omega
      have hv4 : v ^ p ≤ 75 ^ p := Nat.pow_le_pow_left hv75 p
      have hc4 : 3126 ^ (p - 1) ≤ v ^ p := le_trans (Nat.pow_le_pow_left hc3126 (p - 1)) hSge
      have hkey : (75 : ℕ) ^ p < 3126 ^ (p - 1) := by
        have e1 : 3126 ^ (p - 1) = 3126 ^ 4 * 3126 ^ (p - 5) := by
          rw [← pow_add, show 4 + (p - 5) = p - 1 by omega]
        have e2 : (75 : ℕ) ^ p = 75 ^ 5 * 75 ^ (p - 5) := by
          rw [← pow_add, show 5 + (p - 5) = p by omega]
        have hge : 75 ^ (p - 5) ≤ 3126 ^ (p - 5) := Nat.pow_le_pow_left (by norm_num) _
        have hbig : (75 : ℕ) ^ 5 < 3126 ^ 4 := by norm_num
        have hpp : 0 < 75 ^ (p - 5) := pow_pos (by norm_num) _
        rw [e1, e2]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbig hpp)
          (Nat.mul_le_mul_left _ hge)
      omega
  · -- ===== branch p ∣ a =====
    have hcB : c = b + p ^ (p - 1) * u ^ p := by omega
    have h1 : (p ^ (p - 1) * u ^ p) ^ p ≤ c ^ p - b ^ p := by
      have h := Aux.add_pow_ge b (p ^ (p - 1) * u ^ p) p (by omega)
      have hc' : b + p ^ (p - 1) * u ^ p = c := hcB.symm
      rw [hc'] at h
      omega
    have h2 : (p ^ (p - 1) * u ^ p) ^ p ≤ 375 ^ p := by
      have hle' : a ^ p ≤ 375 ^ p := Nat.pow_le_pow_left hhi p
      omega
    have h3 : p ^ (p - 1) * u ^ p ≤ 375 := by
      have := (Nat.pow_le_pow_iff_left (n := p) (by omega : p ≠ 0)).mp h2
      exact this
    have h4 : 625 ≤ p ^ (p - 1) * u ^ p := by
      have hp4 : p ^ 4 ≤ p ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h54 : 625 ≤ p ^ 4 := by
        have := Nat.pow_le_pow_left hp5 4
        simpa using this
      have hu1 : 1 ≤ u ^ p := by
        have := pow_pos hu p
        omega
      calc 625 ≤ p ^ 4 := h54
        _ ≤ p ^ (p - 1) := hp4
        _ = p ^ (p - 1) * 1 := (mul_one _).symm
        _ ≤ p ^ (p - 1) * u ^ p := Nat.mul_le_mul_left _ hu1
    omega
