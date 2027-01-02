import OMAReductions.R_oeis_a321576_R3_H1_R1_H2_R1

private def powMod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := powMod b (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * b) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 hpar
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      dsimp only
      rw [← Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [ih (e / 2) hlt]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      dsimp only
      rw [← Nat.mul_mod, Nat.mul_mod _ b, Nat.mod_mod, ← Nat.mul_mod]

private lemma list_prod_mod_one (m : ℕ) (hm : 1 < m) (l : List ℕ)
    (h : ∀ q ∈ l, q % m = 1) : l.prod % m = 1 := by
  induction l with
  | nil => simp [Nat.mod_eq_of_lt hm]
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod, h a List.mem_cons_self,
        ih (fun q hq => h q (List.mem_cons_of_mem a hq)), one_mul, Nat.mod_eq_of_lt hm]

private def checkRange : Bool :=
  (List.range 300).all fun i =>
    let p := 301 + i
    if Nat.Prime p then powMod 2 p (p * p) != 2 else true

private lemma checkRange_true : checkRange = true := by decide +kernel

private lemma not_wieferich (p : ℕ) (hlo : 300 < p) (hhi : p ≤ 600) (hp : p.Prime) :
    2 ^ p % (p * p) ≠ 2 := by
  have hc := List.all_eq_true.mp checkRange_true (p - 301) (List.mem_range.mpr (by omega))
  have hp_eq : 301 + (p - 301) = p := by omega
  simp only [hp_eq, hp, ↓reduceIte, bne_iff_ne, ne_eq] at hc
  rwa [powMod_eq] at hc

private lemma solve_H1 :
    ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2 := by
  intro p hlo hhi hp x hxp
  have hp2 : 1 < p * p := by nlinarith
  have h2p_gt : 2 < 2 ^ p := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hn0 : 2 ^ p - 1 ≠ 0 := by omega
  have h_all_q : ∀ q ∈ (2 ^ p - 1).primeFactorsList, q % (p * p) = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqn : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactorsList hq
    have : Fact q.Prime := ⟨hqp⟩
    let φ : ZMod (2 ^ p - 1) →+* ZMod q := ZMod.castHom hqn (ZMod q)
    let y : ZMod q := φ x
    have hyp : y ^ p = (2 : ZMod q) := by
      have := congrArg φ hxp
      simpa [y, map_pow, map_ofNat] using this
    have h2pow : (2 : ZMod q) ^ p = 1 := by
      have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqn
      have h1 : ((2 ^ p : ℕ) : ZMod q) = 1 := by
        have hsub : 2 ^ p = (2 ^ p - 1) + 1 := by omega
        rw [hsub, Nat.cast_add, h0, zero_add, Nat.cast_one]
      simpa using h1
    have hyp2 : y ^ (p * p) = 1 := by
      rw [pow_mul, hyp, h2pow]
    have hyp_ne : y ^ p ≠ 1 := by
      rw [hyp]
      intro h21
      have hq1 : ((1 : ℕ) : ZMod q) = 0 := by
        have : ((2 : ZMod q) - 1) = 0 := sub_eq_zero.mpr h21
        norm_num at this
      have := (ZMod.natCast_eq_zero_iff 1 q).mp hq1
      exact hqp.ne_one (Nat.eq_one_of_dvd_one this)
    have hord_dvd : orderOf y ∣ p ^ 2 := by
      rw [sq]; exact orderOf_dvd_of_pow_eq_one hyp2
    have hord_ndvd : ¬ orderOf y ∣ p := by
      intro hd
      exact hyp_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hord_eq : orderOf y = p * p := by
      rcases (Nat.dvd_prime_pow hp).mp hord_dvd with ⟨k, hk, hkeq⟩
      have hk2 : k = 2 := by
        by_contra hne
        have : k ≤ 1 := by omega
        apply hord_ndvd
        rw [hkeq]
        simpa using pow_dvd_pow p this
      rw [hkeq, hk2, sq]
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at hyp2
      exact zero_ne_one hyp2
    have hflt : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
    have hdvd : p * p ∣ q - 1 := by
      rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hflt
    have hq_ge : 1 ≤ q := hqp.one_lt.le
    obtain ⟨k, hk⟩ := hdvd
    have hq_eq : q = p * p * k + 1 := by omega
    rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
  have hprod : (2 ^ p - 1) % (p * p) = 1 := by
    have h := list_prod_mod_one (p * p) hp2 (2 ^ p - 1).primeFactorsList h_all_q
    rwa [Nat.prod_primeFactorsList hn0] at h
  have h2p_mod : 2 ^ p % (p * p) = 2 := by
    have hsub : 2 ^ p = (2 ^ p - 1) + 1 := by omega
    rw [hsub, Nat.add_mod, hprod, Nat.mod_eq_of_lt hp2]
    exact Nat.mod_eq_of_lt (by nlinarith)
  exact not_wieferich p hlo hhi hp h2p_mod

theorem OMA.solution : OMA.R_oeis_a321576_R3_H1_R1_H2_R1.H1 := solve_H1
