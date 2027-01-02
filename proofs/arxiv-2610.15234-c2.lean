import OMAStatements.S_arxiv_2610_15234_c2

namespace OMA_P_2610_15234_c2

open scoped BigOperators PowerSeries
open OMA.S_arxiv_2610_15234_c2

/-! ### Section 1: Prime-local rationals `ℤ_{(K)}` and Parent Lemma 2.1 -/

private lemma isLocalInt_iff_exists (K : ℕ) (hK : K ≠ 0) (a : ℚ) :
    isLocalInt K a ↔ ∃ (u : ℤ) (v : ℕ), ¬ K ∣ v ∧ a = (u : ℚ) / (v : ℚ) := by
  constructor
  · intro ha
    exact ⟨a.num, a.den, ha, (Rat.num_div_den a).symm⟩
  · rintro ⟨u, v, hv, rfl⟩
    intro hdvd
    have hv0 : v ≠ 0 := fun h => hv (h ▸ dvd_zero K)
    have hdiv : ((u : ℚ) / (v : ℚ)).den ∣ v := by
      let q : ℚ := (u : ℚ) / (v : ℚ)
      have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv0
      have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmulq : (q.num : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := by
        have := (Rat.num_div_den q).symm
        change (u : ℚ) / (v : ℚ) = (q.num : ℚ) / (q.den : ℚ) at this
        field_simp [hvq, hdq] at this
        linarith
      have hmulz : q.num * (v : ℤ) = u * (q.den : ℤ) := by exact_mod_cast hmulq
      have hdvd_nat : q.den ∣ q.num.natAbs * v := by
        have h1 : (q.den : ℤ) ∣ q.num * (v : ℤ) := ⟨u, by linarith⟩
        have h2 : q.den ∣ (q.num * (v : ℤ)).natAbs := by
          have hd : (q.den : ℤ) ∣ ((q.num * (v : ℤ)).natAbs : ℤ) := Int.dvd_natAbs.mpr h1
          exact Int.natCast_dvd_natCast.mp hd
        simpa [Int.natAbs_mul] using h2
      exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    exact hv (hdvd.trans hdiv)

private lemma isLocalInt_intCast' {K : ℕ} [hK : Fact K.Prime] (z : ℤ) :
    isLocalInt K (z : ℚ) := by
  intro hd
  rw [Rat.den_intCast] at hd
  exact hK.out.not_dvd_one hd

private lemma isLocalInt_natCast {K : ℕ} [Fact K.Prime] (n : ℕ) :
    isLocalInt K (n : ℚ) := by
  simpa using isLocalInt_intCast' (K := K) (n : ℤ)

private lemma isLocalInt_zero {K : ℕ} [Fact K.Prime] : isLocalInt K 0 := by
  simpa using isLocalInt_natCast (K := K) 0

private lemma isLocalInt_one {K : ℕ} [Fact K.Prime] : isLocalInt K 1 := by
  simpa using isLocalInt_natCast (K := K) 1

private lemma isLocalInt_neg {K : ℕ} {a : ℚ} (ha : isLocalInt K a) :
    isLocalInt K (-a) := by
  simpa [isLocalInt, Rat.den_neg_eq_den] using ha

private lemma isLocalInt_add {K : ℕ} [hK : Fact K.Prime] {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) : isLocalInt K (a + b) := by
  rw [isLocalInt_iff_exists K hK.out.ne_zero]
  refine ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den,
    fun h => (hK.out.dvd_mul.mp h).elim ha hb, ?_⟩
  have h1 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have h2 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  have heq : a + b = (a.num : ℚ) / (a.den : ℚ) + (b.num : ℚ) / (b.den : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  rw [heq]; push_cast; field_simp

private lemma isLocalInt_sub {K : ℕ} [Fact K.Prime] {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) : isLocalInt K (a - b) := by
  rw [sub_eq_add_neg]; exact isLocalInt_add ha (isLocalInt_neg hb)

private lemma isLocalInt_mul {K : ℕ} [hK : Fact K.Prime] {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) : isLocalInt K (a * b) := by
  rw [isLocalInt_iff_exists K hK.out.ne_zero]
  refine ⟨a.num * b.num, a.den * b.den,
    fun h => (hK.out.dvd_mul.mp h).elim ha hb, ?_⟩
  have heq : a * b = (a.num : ℚ) / (a.den : ℚ) * ((b.num : ℚ) / (b.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  rw [heq]; push_cast; ring

private lemma isLocalInt_pow {K : ℕ} [Fact K.Prime] {a : ℚ}
    (ha : isLocalInt K a) (n : ℕ) : isLocalInt K (a ^ n) := by
  induction n with
  | zero => simpa using isLocalInt_one (K := K)
  | succ n ih => rw [pow_succ]; exact isLocalInt_mul ih ha

private lemma isLocalInt_sum {K : ℕ} [Fact K.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isLocalInt K (f i)) : isLocalInt K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocalInt_zero (K := K)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isLocalInt_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma isLocalInt_inv {K : ℕ} [hK : Fact K.Prime] {a : ℚ}
    (hnum : ¬ (K : ℤ) ∣ a.num) : isLocalInt K a⁻¹ := by
  rw [isLocalInt_iff_exists K hK.out.ne_zero]
  by_cases ha : a = 0
  · subst ha; exact absurd (dvd_zero _) hnum
  · have hn0 : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
    have hn_nat : ¬ K ∣ a.num.natAbs := fun h => hnum (Int.natCast_dvd.mpr h)
    refine ⟨if 0 < a.num then (a.den : ℤ) else -(a.den : ℤ), a.num.natAbs, hn_nat, ?_⟩
    have hinv : a⁻¹ = (a.den : ℚ) / (a.num : ℚ) := by
      calc a⁻¹ = ((a.num : ℚ) / (a.den : ℚ))⁻¹ := by rw [Rat.num_div_den]
        _ = (a.den : ℚ) / (a.num : ℚ) := inv_div _ _
    rw [hinv]
    by_cases hpos : 0 < a.num
    · rw [if_pos hpos]
      have habs : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg hpos.le
      have hq : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
        rw [← Int.cast_natCast, habs]
      rw [hq, Int.cast_natCast]
    · rw [if_neg hpos]
      have habs : (a.num.natAbs : ℤ) = -a.num := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hpos)
      have hq : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
        rw [← Int.cast_natCast, habs, Int.cast_neg]
      rw [hq, Int.cast_neg, Int.cast_natCast, neg_div_neg_eq]

private lemma isLocalInt_div {K : ℕ} [Fact K.Prime] {a b : ℚ}
    (ha : isLocalInt K a) (hnum : ¬ (K : ℤ) ∣ b.num) : isLocalInt K (a / b) := by
  rw [div_eq_mul_inv]; exact isLocalInt_mul ha (isLocalInt_inv hnum)

private lemma isLocalInt_div_nat {K : ℕ} [hK : Fact K.Prime] {a : ℚ} {n : ℕ}
    (ha : isLocalInt K a) (hn : ¬ K ∣ n) : isLocalInt K (a / (n : ℚ)) := by
  refine isLocalInt_div ha ?_
  rw [Rat.num_natCast]
  exact fun h => hn (Int.natCast_dvd_natCast.mp h)

private lemma isLocalInt_not_dvd_num_of_not_cong {K : ℕ} [Fact K.Prime] {a : ℚ}
    (ha : isLocalInt K a) (hnc : ¬ localCong K a 0) : ¬ (K : ℤ) ∣ a.num := by
  intro hd
  exact hnc ⟨ha, isLocalInt_zero, by simpa using hd⟩

private lemma localCong_iff_exists {K : ℕ} [hK : Fact K.Prime] {a b : ℚ} :
    localCong K a b ↔ isLocalInt K a ∧ isLocalInt K b ∧
      ∃ γ : ℚ, isLocalInt K γ ∧ a - b = (K : ℚ) * γ := by
  constructor
  · rintro ⟨ha, hb, hd⟩
    obtain ⟨q, hq⟩ := hd
    refine ⟨ha, hb, (q : ℚ) / ((a - b).den : ℚ),
      isLocalInt_div_nat (isLocalInt_intCast' q) (isLocalInt_sub ha hb), ?_⟩
    calc a - b = ((a - b).num : ℚ) / ((a - b).den : ℚ) := (Rat.num_div_den (a - b)).symm
      _ = (((K : ℤ) * q : ℤ) : ℚ) / ((a - b).den : ℚ) := by rw [hq]
      _ = (K : ℚ) * ((q : ℚ) / ((a - b).den : ℚ)) := by
          rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
  · rintro ⟨ha, hb, γ, hγ, heq⟩
    refine ⟨ha, hb, ?_⟩
    have hK0 : (K : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK.out.ne_zero
    have h1 : (a - b).num * (γ.den : ℤ) = (K : ℤ) * γ.num * ((a - b).den : ℤ) := by
      have : ((a - b).num : ℚ) / ((a - b).den : ℚ) =
          (K : ℚ) * ((γ.num : ℚ) / (γ.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, heq]
      have hd1 : ((a - b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a - b).pos.ne'
      have hd2 : (γ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr γ.pos.ne'
      have hq : ((a - b).num : ℚ) * (γ.den : ℚ) =
          (K : ℚ) * (γ.num : ℚ) * ((a - b).den : ℚ) := by
        field_simp at this; linarith
      exact_mod_cast hq
    have hdvd : (K : ℤ) ∣ (a - b).num * (γ.den : ℤ) := ⟨γ.num * ((a - b).den : ℤ), by linarith⟩
    have hprime : Prime (K : ℤ) := Nat.prime_iff_prime_int.mp hK.out
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hγ

private lemma localCong_refl {K : ℕ} [Fact K.Prime] {a : ℚ} (ha : isLocalInt K a) :
    localCong K a a :=
  ⟨ha, ha, by simp⟩

private lemma localCong_symm {K : ℕ} {a b : ℚ} (h : localCong K a b) :
    localCong K b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  have : b - a = -(a - b) := by ring
  rw [this, Rat.neg_num]
  exact dvd_neg.mpr h.2.2

private lemma localCong_trans {K : ℕ} [Fact K.Prime] {a b c : ℚ}
    (h1 : localCong K a b) (h2 : localCong K b c) : localCong K a c := by
  rw [localCong_iff_exists] at h1 h2 ⊢
  obtain ⟨ha, hb, γ₁, hγ₁, heq₁⟩ := h1
  obtain ⟨_, hc, γ₂, hγ₂, heq₂⟩ := h2
  exact ⟨ha, hc, γ₁ + γ₂, isLocalInt_add hγ₁ hγ₂, by linarith⟩

private lemma localCong_add {K : ℕ} [Fact K.Prime] {a b c d : ℚ}
    (h1 : localCong K a b) (h2 : localCong K c d) : localCong K (a + c) (b + d) := by
  rw [localCong_iff_exists] at h1 h2 ⊢
  obtain ⟨ha, hb, γ₁, hγ₁, heq₁⟩ := h1
  obtain ⟨hc, hd, γ₂, hγ₂, heq₂⟩ := h2
  exact ⟨isLocalInt_add ha hc, isLocalInt_add hb hd, γ₁ + γ₂, isLocalInt_add hγ₁ hγ₂, by linarith⟩

private lemma localCong_mul {K : ℕ} [Fact K.Prime] {a b c d : ℚ}
    (h1 : localCong K a b) (h2 : localCong K c d) : localCong K (a * c) (b * d) := by
  rw [localCong_iff_exists] at h1 h2 ⊢
  obtain ⟨ha, hb, γ₁, hγ₁, heq₁⟩ := h1
  obtain ⟨hc, hd, γ₂, hγ₂, heq₂⟩ := h2
  refine ⟨isLocalInt_mul ha hc, isLocalInt_mul hb hd, γ₁ * c + b * γ₂,
    isLocalInt_add (isLocalInt_mul hγ₁ hc) (isLocalInt_mul hb hγ₂), ?_⟩
  have : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [this, heq₁, heq₂]; ring

private lemma localCong_pow {K : ℕ} [Fact K.Prime] {a b : ℚ}
    (h : localCong K a b) (n : ℕ) : localCong K (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using localCong_refl isLocalInt_one
  | succ n ih => rw [pow_succ, pow_succ]; exact localCong_mul ih h

private lemma localCong_eval_poly {K : ℕ} [Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a b : ℚ} (hab : localCong K a b) :
    localCong K (f.eval a) (f.eval b) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  have hsum : ∀ s : Finset ℕ,
      localCong K (∑ i ∈ s, f.coeff i * a ^ i) (∑ i ∈ s, f.coeff i * b ^ i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using localCong_refl isLocalInt_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact localCong_add (localCong_mul (localCong_refl (hf i)) (localCong_pow hab i)) ih
  exact hsum _

private lemma exists_nat_localCong' {K : ℕ} [hK : Fact K.Prime] {a : ℚ}
    (ha : isLocalInt K a) : ∃ m : ℕ, m < K ∧ localCong K a (m : ℚ) := by
  have hvd : (a.den : ZMod K) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact ha
  let r : ZMod K := (a.num : ZMod K) * (a.den : ZMod K)⁻¹
  refine ⟨r.val, ZMod.val_lt r, ha, isLocalInt_natCast r.val, ?_⟩
  have hsub : a - (r.val : ℚ) =
      ((a.num - (r.val : ℤ) * (a.den : ℤ) : ℤ) : ℚ) / (a.den : ℚ) := by
    have h1 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    calc a - (r.val : ℚ)
        = (a.num : ℚ) / (a.den : ℚ) - (r.val : ℚ) := by rw [Rat.num_div_den]
      _ = ((a.num : ℚ) - (r.val : ℚ) * (a.den : ℚ)) / (a.den : ℚ) := by
          rw [sub_div, mul_div_cancel_right₀ _ h1]
      _ = ((a.num - (r.val : ℤ) * (a.den : ℤ) : ℤ) : ℚ) / (a.den : ℚ) := by
          push_cast; rfl
  have hz : ((a.num - (r.val : ℤ) * (a.den : ℤ) : ℤ) : ZMod K) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (a.num : ZMod K) - ((a.num : ZMod K) * (a.den : ZMod K)⁻¹) * (a.den : ZMod K) = 0
    rw [mul_assoc, inv_mul_cancel₀ hvd, mul_one, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp hz
  have hmul : (a - (r.val : ℚ)).num * (a.den : ℤ) =
      (K : ℤ) * q * ((a - (r.val : ℚ)).den : ℤ) := by
    have h3 : ((a - (r.val : ℚ)).num : ℚ) / ((a - (r.val : ℚ)).den : ℚ) =
        ((a.num - (r.val : ℤ) * (a.den : ℤ) : ℤ) : ℚ) / (a.den : ℚ) := by
      rw [Rat.num_div_den, hsub]
    rw [hq] at h3
    have hd1 : ((a - (r.val : ℚ)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a - (r.val : ℚ)).pos.ne'
    have hd2 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    have h4 : ((a - (r.val : ℚ)).num : ℚ) * (a.den : ℚ) =
        (K : ℚ) * (q : ℚ) * ((a - (r.val : ℚ)).den : ℚ) := by
      push_cast at h3; field_simp [hd1, hd2] at h3; linarith
    exact_mod_cast h4
  have hp : Prime (K : ℤ) := Nat.prime_iff_prime_int.mp hK.out
  have hdvd : (K : ℤ) ∣ (a - (r.val : ℚ)).num * (a.den : ℤ) :=
    ⟨q * ((a - (r.val : ℚ)).den : ℤ), by rw [hmul]; ring⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · exact h
  · exact absurd (Int.natCast_dvd_natCast.mp h) ha

private lemma exists_nat_cong_mod_pow {p : ℕ} [hp : Fact p.Prime] (e : ℕ) {a : ℚ}
    (ha : ¬ p ∣ a.den) :
    ∃ (m : ℕ) (γ : ℚ), isLocalInt p γ ∧ a - (m : ℚ) = (p : ℚ) ^ e * γ := by
  have hcop : Nat.Coprime a.den (p ^ e) := (hp.out.coprime_iff_not_dvd.mpr ha).symm.pow_right e
  have hinv : IsUnit (a.den : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime a.den (p ^ e)).mpr hcop
  let u : ZMod (p ^ e) := (a.num : ZMod (p ^ e)) * ↑(hinv.unit⁻¹)
  refine ⟨u.val, ?_⟩
  have hz : ((a.num - (u.val : ℤ) * (a.den : ℤ) : ℤ) : ZMod (p ^ e)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hunit : (↑(hinv.unit⁻¹) : ZMod (p ^ e)) * (a.den : ZMod (p ^ e)) = 1 := by
      change (↑(hinv.unit⁻¹) : ZMod (p ^ e)) * (↑hinv.unit : ZMod (p ^ e)) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    change (a.num : ZMod (p ^ e)) -
      ((a.num : ZMod (p ^ e)) * ↑(hinv.unit⁻¹)) * (a.den : ZMod (p ^ e)) = 0
    rw [mul_assoc, hunit, mul_one, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp hz
  refine ⟨(q : ℚ) / (a.den : ℚ), isLocalInt_div_nat (isLocalInt_intCast' q) ha, ?_⟩
  have h1 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hq' : (a.num : ℚ) - (u.val : ℚ) * (a.den : ℚ) = (p : ℚ) ^ e * (q : ℚ) := by
    have : ((a.num - (u.val : ℤ) * (a.den : ℤ) : ℤ) : ℚ) = (((p ^ e : ℕ) : ℤ) * q : ℤ) := by
      exact_mod_cast hq
    push_cast at this; linarith
  calc a - (u.val : ℚ)
      = (a.num : ℚ) / (a.den : ℚ) - (u.val : ℚ) := by rw [Rat.num_div_den]
    _ = ((a.num : ℚ) - (u.val : ℚ) * (a.den : ℚ)) / (a.den : ℚ) := by
        rw [sub_div, mul_div_cancel_right₀ _ h1]
    _ = ((p : ℚ) ^ e * (q : ℚ)) / (a.den : ℚ) := by rw [hq']
    _ = (p : ℚ) ^ e * ((q : ℚ) / (a.den : ℚ)) := by rw [mul_div_assoc]

private lemma descPochhammer_eval_eq_smeval (r : ℕ) (x : ℚ) :
    (descPochhammer ℚ r).eval x = (descPochhammer ℤ r).smeval x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, ih]
    simp

private lemma choose_eq_prod_div_fact (x : ℚ) (j : ℕ) :
    Ring.choose x j = (∏ i ∈ Finset.range j, (x - (i : ℚ))) / (j.factorial : ℚ) := by
  rw [Ring.choose_eq_smul, ← descPochhammer_eval_eq_smeval, smul_eq_mul, inv_mul_eq_div]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ, ih]

private lemma part1_choose_local : ∀ (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ),
    ¬ p ∣ a.den → ¬ p ∣ (Ring.choose a n).den := by
  intro p hp a n ha
  let k : ℕ := n.factorial.factorization p
  obtain ⟨m, γ, hγ, heq⟩ := exists_nat_cong_mod_pow (p := p) (k + 1) ha
  have ha_eq : a = (m : ℚ) + (p : ℚ) ^ (k + 1) * γ := by linarith
  rw [ha_eq, Ring.add_choose_eq n (Commute.all _ _)]
  refine isLocalInt_sum _ _ fun ij hij => ?_
  have hij_le : ij.2 ≤ n := (Finset.HasAntidiagonal.antidiagonal.snd_le hij)
  refine isLocalInt_mul ?_ ?_
  · rw [Ring.choose_natCast]; exact isLocalInt_natCast _
  · cases hj : ij.2 with
    | zero => rw [Ring.choose_zero_right]; exact isLocalInt_one
    | succ j =>
      rw [choose_eq_prod_div_fact, Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      have hdvd_fact : (j + 1).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (hj ▸ hij_le)
      let s : ℕ := (j + 1).factorial.factorization p
      have hs_le : s ≤ k := by
        have h1 : (j + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
        have h2 : n.factorial ≠ 0 := Nat.factorial_ne_zero _
        exact (Nat.factorization_le_iff_dvd h1 h2).mpr hdvd_fact p
      have hpow_dvd : p ^ s ∣ (j + 1).factorial := Nat.ordProj_dvd _ p
      obtain ⟨r, hr⟩ := hpow_dvd
      have hr_ndvd : ¬ p ∣ r := by
        intro hpr
        have hps1 : p ^ (s + 1) ∣ (j + 1).factorial := by
          obtain ⟨t, ht⟩ := hpr
          exact ⟨t, by rw [hr, ht, pow_succ]; ring⟩
        have := (hp.out.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hps1
        omega
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hfrac : (∏ i ∈ Finset.range j, ((p : ℚ) ^ (k + 1) * γ - ((i + 1 : ℕ) : ℚ))) *
            ((p : ℚ) ^ (k + 1) * γ) / ((j + 1).factorial : ℚ) =
          (∏ i ∈ Finset.range j, ((p : ℚ) ^ (k + 1) * γ - ((i + 1 : ℕ) : ℚ))) *
            ((p : ℚ) ^ (k + 1 - s) * γ) / (r : ℚ) := by
        have hcast : ((j + 1).factorial : ℚ) = (p : ℚ) ^ s * (r : ℚ) := by
          exact_mod_cast hr
        rw [hcast]
        have hpow_split : (p : ℚ) ^ (k + 1) = (p : ℚ) ^ s * (p : ℚ) ^ (k + 1 - s) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow_split]
        have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hr_ndvd (h ▸ dvd_zero p))
        field_simp
      rw [hfrac]
      refine isLocalInt_div_nat (isLocalInt_mul ?_ (isLocalInt_mul
        (isLocalInt_pow (isLocalInt_natCast (K := p) p) _) hγ)) hr_ndvd
      clear hfrac
      have hprod_loc : ∀ m : ℕ, isLocalInt p
          (∏ i ∈ Finset.range m, ((p : ℚ) ^ (k + 1) * γ - ((i + 1 : ℕ) : ℚ))) := by
        intro m
        induction m with
        | zero => simpa using isLocalInt_one (K := p)
        | succ m ih =>
          rw [Finset.prod_range_succ]
          exact isLocalInt_mul ih (isLocalInt_sub
            (isLocalInt_mul (isLocalInt_pow (isLocalInt_natCast (K := p) p) _) hγ)
            (isLocalInt_natCast _))
      exact hprod_loc j

/-! ### Section 2: `P(z, ℤ_{(K)})` characterization via Newton expansion -/

private noncomputable def choosePoly (r : ℕ) : Polynomial ℚ :=
  descPochhammer ℚ r * Polynomial.C ((r.factorial : ℚ)⁻¹)

private lemma choosePoly_eval (r : ℕ) (x : ℚ) :
    (choosePoly r).eval x = Ring.choose x r := by
  rw [choosePoly, Polynomial.eval_mul, Polynomial.eval_C, mul_comm,
    descPochhammer_eval_eq_smeval, ← smul_eq_mul, ← Ring.choose_eq_smul]

private lemma choosePoly_natDegree_le (r : ℕ) : (choosePoly r).natDegree ≤ r := by
  rw [choosePoly]
  calc (descPochhammer ℚ r * Polynomial.C ((r.factorial : ℚ)⁻¹)).natDegree
      ≤ (descPochhammer ℚ r).natDegree + (Polynomial.C ((r.factorial : ℚ)⁻¹)).natDegree :=
        Polynomial.natDegree_mul_le
    _ = (descPochhammer ℚ r).natDegree := by simp
    _ = r := descPochhammer_natDegree ℚ r

private lemma eval_eq_sum_fwdDiff_choose (p : Polynomial ℚ) (x : ℚ) :
    p.eval x =
      ∑ r ∈ Finset.range (p.natDegree + 1),
        ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0) * Ring.choose x r := by
  let q : Polynomial ℚ :=
    p - ∑ r ∈ Finset.range (p.natDegree + 1),
      Polynomial.C ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0) * choosePoly r
  suffices hq : q = 0 by
    have := congrArg (Polynomial.eval x) hq
    simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, choosePoly_eval, Polynomial.eval_zero, sub_eq_zero] at this
    exact this
  refine Polynomial.eq_zero_of_infinite_isRoot q ?_
  have hsub : Set.range (Nat.cast : ℕ → ℚ) ⊆ {y : ℚ | q.IsRoot y} := by
    rintro _ ⟨n, rfl⟩
    change q.eval (n : ℚ) = 0
    simp only [q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, choosePoly_eval, sub_eq_zero]
    have hgn := shift_eq_sum_fwdDiff_iter (1 : ℤ) (fun z : ℤ => p.eval (z : ℚ)) n 0
    simp only [zero_add, nsmul_eq_mul, mul_one, Int.cast_natCast, zsmul_eq_mul] at hgn
    rw [hgn]
    have hrw : ∀ r : ℕ,
        ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0) * Ring.choose (n : ℚ) r =
        (n.choose r : ℚ) * ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0) := fun r => by
      rw [Ring.choose_natCast, mul_comm]
    simp_rw [hrw]
    symm
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro r hr hnot
      have hlt : n < r := by
        simp only [Finset.mem_range, not_lt] at hr hnot; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro r hr hnot
      have hlt : p.natDegree < r := by
        simp only [Finset.mem_range, not_lt] at hr hnot; omega
      have hzero : (fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0 = 0 := by
        have h1 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := p) (n := r) hlt
        have h2 : (fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0 =
            (fwdDiff (1 : ℚ))^[r] (fun y : ℚ => p.eval y) 0 := by
          simp only [fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one, Int.cast_natCast]
        rw [h2, show (fun y : ℚ => p.eval y) = (p.eval : ℚ → ℚ) from rfl, h1]
        rfl
      simp [hzero]
    · intro _ _ _; rfl
  exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub

private lemma part2_poly_char (K : ℕ) [Fact K.Prime] (p : Polynomial ℚ) :
    ((∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) ↔
      ∀ r : ℕ, isLocalInt K ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0)) ∧
    ((∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) ↔
      ∃ c : ℕ → ℚ, (∀ r : ℕ, isLocalInt K (c r)) ∧
        ∀ x : ℚ, p.eval x =
          ∑ r ∈ Finset.range (p.natDegree + 1), c r * Ring.choose x r) := by
  have h1 : (∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) →
      ∀ r : ℕ, isLocalInt K ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0) := by
    intro hz r
    rw [fwdDiff_iter_eq_sum_shift]
    refine isLocalInt_sum _ _ fun k _ => ?_
    rw [zsmul_eq_mul]
    exact isLocalInt_mul (isLocalInt_intCast' _) (hz _)
  have h2 : (∀ r : ℕ, isLocalInt K ((fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0)) →
      ∃ c : ℕ → ℚ, (∀ r : ℕ, isLocalInt K (c r)) ∧
        ∀ x : ℚ, p.eval x =
          ∑ r ∈ Finset.range (p.natDegree + 1), c r * Ring.choose x r :=
    fun hr => ⟨fun r => (fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) 0, hr,
      eval_eq_sum_fwdDiff_choose p⟩
  have h3 : (∃ c : ℕ → ℚ, (∀ r : ℕ, isLocalInt K (c r)) ∧
        ∀ x : ℚ, p.eval x =
          ∑ r ∈ Finset.range (p.natDegree + 1), c r * Ring.choose x r) →
      ∀ z : ℤ, isLocalInt K (p.eval (z : ℚ)) := by
    rintro ⟨c, hc, hceval⟩ z
    rw [hceval (z : ℚ)]
    refine isLocalInt_sum _ _ fun r _ => ?_
    exact isLocalInt_mul (hc r) (part1_choose_local K (z : ℚ) r (isLocalInt_intCast' z))
  exact ⟨⟨h1, fun hr => h3 (h2 hr)⟩, ⟨fun hz => h2 (h1 hz), h3⟩⟩

/-! ### Section 3: Formal `q`-powers and congruence mod `Φ_K(1 + X)` -/

private lemma localSeries_natCast {K : ℕ} [Fact K.Prime] (m : ℕ) :
    localSeries K (m : PowerSeries ℚ) := by
  intro n
  cases n with
  | zero => simpa using isLocalInt_natCast (K := K) m
  | succ n =>
    rw [show (m : PowerSeries ℚ) = PowerSeries.C (m : ℚ) from rfl,
      PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    exact isLocalInt_zero

private lemma localSeries_zero {K : ℕ} [Fact K.Prime] : localSeries K 0 := by
  simpa using localSeries_natCast (K := K) 0

private lemma localSeries_one {K : ℕ} [Fact K.Prime] : localSeries K 1 := by
  simpa using localSeries_natCast (K := K) 1

private lemma localSeries_neg {K : ℕ} {φ : PowerSeries ℚ} (h : localSeries K φ) :
    localSeries K (-φ) := fun n => by
  rw [map_neg]; exact isLocalInt_neg (h n)

private lemma localSeries_add {K : ℕ} [Fact K.Prime] {φ ψ : PowerSeries ℚ}
    (h1 : localSeries K φ) (h2 : localSeries K ψ) : localSeries K (φ + ψ) := fun n => by
  rw [map_add]; exact isLocalInt_add (h1 n) (h2 n)

private lemma localSeries_sub {K : ℕ} [Fact K.Prime] {φ ψ : PowerSeries ℚ}
    (h1 : localSeries K φ) (h2 : localSeries K ψ) : localSeries K (φ - ψ) := fun n => by
  rw [map_sub]; exact isLocalInt_sub (h1 n) (h2 n)

private lemma localSeries_mul {K : ℕ} [Fact K.Prime] {φ ψ : PowerSeries ℚ}
    (h1 : localSeries K φ) (h2 : localSeries K ψ) : localSeries K (φ * ψ) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact isLocalInt_sum _ _ fun ij _ => isLocalInt_mul (h1 ij.1) (h2 ij.2)

private lemma localSeries_pow {K : ℕ} [Fact K.Prime] {φ : PowerSeries ℚ}
    (h : localSeries K φ) (m : ℕ) : localSeries K (φ ^ m) := by
  induction m with
  | zero => simpa using localSeries_one (K := K)
  | succ m ih => rw [pow_succ]; exact localSeries_mul ih h

private lemma localSeries_smul {K : ℕ} [Fact K.Prime] {c : ℚ} {φ : PowerSeries ℚ}
    (hc : isLocalInt K c) (h : localSeries K φ) : localSeries K (c • φ) := fun n => by
  rw [map_smul, smul_eq_mul]; exact isLocalInt_mul hc (h n)

private lemma localSeries_sum {K : ℕ} [Fact K.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℚ) (hf : ∀ i ∈ s, localSeries K (f i)) :
    localSeries K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localSeries_zero (K := K)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact localSeries_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma localSeries_X {K : ℕ} [Fact K.Prime] : localSeries K PowerSeries.X := fun n => by
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact isLocalInt_one
  · exact isLocalInt_zero

private lemma localSeries_phiK {K : ℕ} [Fact K.Prime] : localSeries K (phiK K) :=
  localSeries_sum _ _ fun j _ =>
    localSeries_pow (localSeries_add localSeries_one localSeries_X) j

private lemma localSeries_inv {K : ℕ} [Fact K.Prime] {φ : PowerSeries ℚ}
    (hφ : localSeries K φ) (hunit : ¬ (K : ℤ) ∣ (PowerSeries.constantCoeff φ).num) :
    localSeries K φ⁻¹ := by
  have hc0_ne : PowerSeries.constantCoeff φ ≠ 0 :=
    fun h => hunit (by simp [h])
  have hmul : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ hc0_ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hcoeff
    simp only [tsub_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff
    have heq : PowerSeries.coeff n φ⁻¹ =
        ((if n = 0 then (1 : ℚ) else 0) -
          ∑ k ∈ Finset.range n,
            PowerSeries.coeff (k + 1) φ * PowerSeries.coeff (n - (k + 1)) φ⁻¹) /
        PowerSeries.constantCoeff φ := by
      have hrhs : PowerSeries.coeff n (1 : PowerSeries ℚ) = if n = 0 then 1 else 0 := by
        cases n <;> simp
      rw [hrhs] at hcoeff
      field_simp [hc0_ne]
      linarith
    rw [heq]
    refine isLocalInt_div (isLocalInt_sub ?_ ?_) hunit
    · split_ifs <;> [exact isLocalInt_one; exact isLocalInt_zero]
    · refine isLocalInt_sum _ _ fun k hk => ?_
      have hk_lt : n - (k + 1) < n := by
        have := Finset.mem_range.mp hk; omega
      exact isLocalInt_mul (hφ _) (ih _ hk_lt)

private lemma congPhi_refl' {K : ℕ} [Fact K.Prime] {φ : PowerSeries ℚ} (h : localSeries K φ) :
    congPhi K φ φ :=
  ⟨h, h, 0, localSeries_zero, by simp⟩

private lemma congPhi_symm {K : ℕ} {φ ψ : PowerSeries ℚ} (h : congPhi K φ ψ) :
    congPhi K ψ φ := by
  obtain ⟨h1, h2, θ, hθ, heq⟩ := h
  exact ⟨h2, h1, -θ, localSeries_neg hθ, by rw [mul_neg, ← heq]; ring⟩

private lemma congPhi_trans {K : ℕ} [Fact K.Prime] {φ ψ χ : PowerSeries ℚ}
    (h1 : congPhi K φ ψ) (h2 : congPhi K ψ χ) : congPhi K φ χ := by
  obtain ⟨hφ, hψ, θ₁, hθ₁, heq₁⟩ := h1
  obtain ⟨_, hχ, θ₂, hθ₂, heq₂⟩ := h2
  exact ⟨hφ, hχ, θ₁ + θ₂, localSeries_add hθ₁ hθ₂, by
    rw [mul_add, ← heq₁, ← heq₂]; ring⟩

private lemma congPhi_add {K : ℕ} [Fact K.Prime] {φ₁ ψ₁ φ₂ ψ₂ : PowerSeries ℚ}
    (h1 : congPhi K φ₁ ψ₁) (h2 : congPhi K φ₂ ψ₂) : congPhi K (φ₁ + φ₂) (ψ₁ + ψ₂) := by
  obtain ⟨hφ₁, hψ₁, θ₁, hθ₁, heq₁⟩ := h1
  obtain ⟨hφ₂, hψ₂, θ₂, hθ₂, heq₂⟩ := h2
  exact ⟨localSeries_add hφ₁ hφ₂, localSeries_add hψ₁ hψ₂,
    θ₁ + θ₂, localSeries_add hθ₁ hθ₂, by rw [mul_add, ← heq₁, ← heq₂]; ring⟩

private lemma congPhi_sub {K : ℕ} [Fact K.Prime] {φ₁ ψ₁ φ₂ ψ₂ : PowerSeries ℚ}
    (h1 : congPhi K φ₁ ψ₁) (h2 : congPhi K φ₂ ψ₂) : congPhi K (φ₁ - φ₂) (ψ₁ - ψ₂) := by
  obtain ⟨hφ₁, hψ₁, θ₁, hθ₁, heq₁⟩ := h1
  obtain ⟨hφ₂, hψ₂, θ₂, hθ₂, heq₂⟩ := h2
  exact ⟨localSeries_sub hφ₁ hφ₂, localSeries_sub hψ₁ hψ₂,
    θ₁ - θ₂, localSeries_sub hθ₁ hθ₂, by rw [mul_sub, ← heq₁, ← heq₂]; ring⟩

private lemma congPhi_mul {K : ℕ} [Fact K.Prime] {φ₁ ψ₁ φ₂ ψ₂ : PowerSeries ℚ}
    (h1 : congPhi K φ₁ ψ₁) (h2 : congPhi K φ₂ ψ₂) : congPhi K (φ₁ * φ₂) (ψ₁ * ψ₂) := by
  obtain ⟨hφ₁, hψ₁, θ₁, hθ₁, heq₁⟩ := h1
  obtain ⟨hφ₂, hψ₂, θ₂, hθ₂, heq₂⟩ := h2
  refine ⟨localSeries_mul hφ₁ hφ₂, localSeries_mul hψ₁ hψ₂,
    θ₁ * φ₂ + ψ₁ * θ₂, localSeries_add (localSeries_mul hθ₁ hφ₂) (localSeries_mul hψ₁ hθ₂), ?_⟩
  calc φ₁ * φ₂ - ψ₁ * ψ₂ = (φ₁ - ψ₁) * φ₂ + ψ₁ * (φ₂ - ψ₂) := by ring
    _ = (phiK K * θ₁) * φ₂ + ψ₁ * (phiK K * θ₂) := by rw [heq₁, heq₂]
    _ = phiK K * (θ₁ * φ₂ + ψ₁ * θ₂) := by ring

private lemma congPhi_smul {K : ℕ} [Fact K.Prime] {c : ℚ} (hc : isLocalInt K c)
    {φ ψ : PowerSeries ℚ} (h : congPhi K φ ψ) : congPhi K (c • φ) (c • ψ) := by
  obtain ⟨hφ, hψ, θ, hθ, heq⟩ := h
  exact ⟨localSeries_smul hc hφ, localSeries_smul hc hψ,
    c • θ, localSeries_smul hc hθ, by
      rw [← smul_sub, heq, mul_smul_comm]⟩

private lemma congPhi_sum {K : ℕ} [Fact K.Prime] {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries ℚ) (hfg : ∀ i ∈ s, congPhi K (f i) (g i)) :
    congPhi K (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using congPhi_refl' localSeries_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congPhi_add (hfg i (Finset.mem_insert_self i s))
      (ih fun j hj => hfg j (Finset.mem_insert_of_mem hj))

private lemma qPow_zero : qPow 0 = 1 := by
  ext n
  rw [qPow, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n => simp [Ring.choose_zero_succ]

private lemma qPow_one : qPow 1 = 1 + PowerSeries.X := by
  ext n
  rw [qPow, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have : Ring.choose (1 : ℚ) (n + 2) = (Nat.choose 1 (n + 2) : ℚ) := by
        simpa using Ring.choose_natCast (R := ℚ) 1 (n + 2)
      rw [this, Nat.choose_eq_zero_of_lt (by omega)]
      simp [PowerSeries.coeff_X]

private lemma qPow_add (a b : ℚ) : qPow (a + b) = qPow a * qPow b := by
  ext n
  rw [qPow, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Ring.add_choose_eq n (Commute.all a b)]
  exact Finset.sum_congr rfl fun ij _ => by simp [qPow]

private lemma qPow_natCast (m : ℕ) : qPow (m : ℚ) = (1 + PowerSeries.X) ^ m := by
  induction m with
  | zero => simpa using qPow_zero
  | succ m ih =>
    push_cast; rw [qPow_add, ih, qPow_one, pow_succ]

private lemma qPow_mul_neg (a : ℚ) : qPow a * qPow (-a) = 1 := by
  rw [← qPow_add, add_neg_cancel, qPow_zero]

private lemma qPow_mul_nat (a : ℚ) (m : ℕ) : qPow (a * (m : ℚ)) = qPow a ^ m := by
  induction m with
  | zero => simpa using qPow_zero
  | succ m ih =>
    have : a * ((m + 1 : ℕ) : ℚ) = a * (m : ℚ) + a := by push_cast; ring
    rw [this, qPow_add, ih, pow_succ]

private lemma qPow_localSeries {K : ℕ} [Fact K.Prime] {a : ℚ} (ha : isLocalInt K a) :
    localSeries K (qPow a) := fun n => by
  rw [qPow, PowerSeries.coeff_mk]
  exact part1_choose_local K a n ha

private lemma phiK_mul_X (K : ℕ) :
    phiK K * PowerSeries.X = (1 + PowerSeries.X) ^ K - 1 := by
  have := geom_sum_mul ((1 : PowerSeries ℚ) + PowerSeries.X) K
  simpa [phiK] using this

private lemma phiK_constantCoeff (K : ℕ) :
    PowerSeries.constantCoeff (phiK K) = (K : ℚ) := by
  simp [phiK]

private lemma congPhi_qPow_int_mul_K {K : ℕ} [Fact K.Prime] (r : ℤ) :
    congPhi K (qPow ((r * (K : ℤ) : ℤ) : ℚ)) 1 := by
  have hnat : ∀ m : ℕ, congPhi K (qPow ((m * K : ℕ) : ℚ)) 1 := by
    intro m
    induction m with
    | zero => simpa [qPow_zero] using congPhi_refl' localSeries_one
    | succ m ih =>
      have hK : congPhi K (qPow (K : ℚ)) 1 := by
        refine ⟨qPow_localSeries (isLocalInt_natCast K), localSeries_one,
          PowerSeries.X, localSeries_X, ?_⟩
        rw [qPow_natCast, phiK_mul_X]
      have : ((m + 1) * K : ℕ) = m * K + K := by ring
      rw [this]; push_cast; rw [qPow_add]
      simpa using congPhi_mul ih hK
  cases r with
  | ofNat m =>
    exact_mod_cast hnat m
  | negSucc m =>
    have hpos := hnat (m + 1)
    have hneg : localSeries K (qPow ((Int.negSucc m * (K : ℤ) : ℤ) : ℚ)) :=
      qPow_localSeries (isLocalInt_intCast' (Int.negSucc m * (K : ℤ)))
    have h1 := congPhi_mul (congPhi_refl' hneg) hpos
    have hcancel : qPow ((Int.negSucc m * (K : ℤ) : ℤ) : ℚ) * qPow (((m + 1) * K : ℕ) : ℚ) = 1 := by
      rw [← qPow_add]
      have : ((Int.negSucc m * (K : ℤ) : ℤ) : ℚ) + (((m + 1) * K : ℕ) : ℚ) = 0 := by
        push_cast [Int.negSucc_eq]; ring
      rw [this, qPow_zero]
    rw [hcancel, mul_one] at h1
    exact congPhi_symm (by exact_mod_cast h1)

private lemma congPhi_qPow_of_localCong {K : ℕ} [hK : Fact K.Prime] {a b : ℚ}
    (hab : localCong K a b) : congPhi K (qPow a) (qPow b) := by
  obtain ⟨ha, hb, γ, hγ, heq⟩ := (localCong_iff_exists.mp hab)
  have hdiff : congPhi K (qPow (a - b)) 1 := by
    let u : ℤ := γ.num
    let s : ℕ := γ.den
    have hs_ndvd : ¬ K ∣ s := hγ
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr γ.pos.ne'
    have hγ_eq : a - b = ((u * (K : ℤ) : ℤ) : ℚ) / (s : ℚ) := by
      rw [heq, ← Rat.num_div_den γ]; push_cast; ring
    let T : PowerSeries ℚ := qPow (a - b)
    let S : PowerSeries ℚ := ∑ j ∈ Finset.range s, T ^ j
    have hT_loc : localSeries K T := qPow_localSeries (isLocalInt_sub ha hb)
    have hS_loc : localSeries K S := localSeries_sum _ _ fun j _ => localSeries_pow hT_loc j
    have hS_c0 : PowerSeries.constantCoeff S = (s : ℚ) := by
      have hTc0 : PowerSeries.constantCoeff T = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        change PowerSeries.coeff 0 (qPow (a - b)) = 1
        rw [qPow, PowerSeries.coeff_mk, Ring.choose_zero_right]
      simp [S, hTc0]
    have hS_inv_loc : localSeries K S⁻¹ := by
      refine localSeries_inv hS_loc ?_
      rw [hS_c0, Rat.num_natCast]
      exact fun h => hs_ndvd (Int.natCast_dvd_natCast.mp h)
    have hTs : T ^ s = qPow ((u * (K : ℤ) : ℤ) : ℚ) := by
      rw [← qPow_mul_nat, hγ_eq, div_mul_cancel₀ _ hs0]
    have hprod : (T - 1) * S = T ^ s - 1 := by
      simpa [S] using mul_geom_sum T s
    have hS_ne : PowerSeries.constantCoeff S ≠ 0 := by rw [hS_c0]; exact hs0
    obtain ⟨_, _, θ, hθ, hθeq⟩ := congPhi_qPow_int_mul_K (K := K) u
    refine ⟨hT_loc, localSeries_one, S⁻¹ * θ, localSeries_mul hS_inv_loc hθ, ?_⟩
    have hsub_eq : T - 1 = S⁻¹ * (T ^ s - 1) := by
      calc T - 1 = (T - 1) * (S * S⁻¹) := by rw [PowerSeries.mul_inv_cancel S hS_ne, mul_one]
        _ = S⁻¹ * ((T - 1) * S) := by ring
        _ = S⁻¹ * (T ^ s - 1) := by rw [hprod]
    rw [hsub_eq, hTs, hθeq]; ring
  have hmul := congPhi_mul (congPhi_refl' (qPow_localSeries hb)) hdiff
  rw [← qPow_add, add_sub_cancel, mul_one] at hmul
  exact hmul

private lemma localCong_of_congPhi_qPow {K : ℕ} [hK : Fact K.Prime] {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) (h : congPhi K (qPow a) (qPow b)) :
    localCong K a b := by
  have h1 := congPhi_mul (congPhi_refl' (qPow_localSeries (isLocalInt_neg hb))) h
  rw [← qPow_add, ← qPow_add, neg_add_cancel, qPow_zero,
    show -b + a = a - b by ring] at h1
  obtain ⟨_, _, θ, hθ, heq⟩ := h1
  have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.out.ne_zero
  have hc0 := congrArg (PowerSeries.coeff 0) heq
  simp only [map_sub, map_one, qPow, PowerSeries.coeff_mk, Ring.choose_zero_right,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, phiK_constantCoeff,
    sub_self, zero_eq_mul, hK0, false_or] at hc0
  have hc1 := congrArg (PowerSeries.coeff 1) heq
  rw [map_sub, qPow, PowerSeries.coeff_mk, Ring.choose_one_right,
    PowerSeries.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0), sub_zero,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
    phiK_constantCoeff] at hc1
  rw [show PowerSeries.constantCoeff θ = 0 from hc0, mul_zero, add_zero] at hc1
  rw [localCong_iff_exists]
  exact ⟨ha, hb, PowerSeries.coeff 1 θ, hθ 1, hc1⟩

private lemma part3_qpow_phiK :
    qPow 0 = 1 ∧
    (∀ a b : ℚ, qPow (a + b) = qPow a * qPow b) ∧
    (∀ m : ℕ, qPow (m : ℚ) = (1 + PowerSeries.X) ^ m) ∧
    (∀ (K : ℕ) [Fact K.Prime], Odd K →
      (∀ a : ℚ, isLocalInt K a → localSeries K (qPow a)) ∧
      (∀ a b : ℚ, isLocalInt K a → isLocalInt K b →
        (congPhi K (qPow a) (qPow b) ↔ localCong K a b))) :=
  ⟨qPow_zero, qPow_add, qPow_natCast, fun K _ _ =>
    ⟨fun _ ha => qPow_localSeries ha,
     fun _ _ ha hb => ⟨localCong_of_congPhi_qPow ha hb, congPhi_qPow_of_localCong⟩⟩⟩

/-! ### Section 4: Linear sums and generalized quadratic Gauss sums -/

private lemma localCong_nat_mod {K : ℕ} [Fact K.Prime] (n : ℕ) :
    localCong K (n : ℚ) ((n % K : ℕ) : ℚ) := by
  rw [localCong_iff_exists]
  refine ⟨isLocalInt_natCast n, isLocalInt_natCast _, ((n / K : ℕ) : ℚ),
    isLocalInt_natCast _, ?_⟩
  have := Nat.div_add_mod n K
  have hq : (n : ℚ) = (K : ℚ) * ((n / K : ℕ) : ℚ) + ((n % K : ℕ) : ℚ) := by
    exact_mod_cast this.symm
  linarith

private lemma congPhi_sum_qPow_range_zero {K : ℕ} [Fact K.Prime] :
    congPhi K (∑ r ∈ Finset.range K, qPow (r : ℚ)) 0 := by
  have heq : ∑ r ∈ Finset.range K, qPow (r : ℚ) = phiK K := by
    rw [phiK]
    exact Finset.sum_congr rfl fun r _ => qPow_natCast r
  rw [heq]
  exact ⟨localSeries_phiK, localSeries_zero, 1, localSeries_one, by ring⟩

private lemma linear_sum_congPhi {K : ℕ} [hK : Fact K.Prime] {a : ℚ}
    (ha : isLocalInt K a) :
    (localCong K a 0 →
      congPhi K (∑ z ∈ Finset.range K, qPow (a * (z : ℚ))) (K : PowerSeries ℚ)) ∧
    (¬ localCong K a 0 →
      congPhi K (∑ z ∈ Finset.range K, qPow (a * (z : ℚ))) 0) := by
  constructor
  · intro h0
    have hsum := congPhi_sum (Finset.range K) (fun z => qPow (a * (z : ℚ))) (fun _ => 1)
      fun z _ => by
        rw [← qPow_zero]
        exact congPhi_qPow_of_localCong (by
          simpa using localCong_mul h0 (localCong_refl (isLocalInt_natCast z)))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
  · intro hnc
    obtain ⟨t, ht_lt, ht⟩ := exists_nat_localCong' ha
    have ht_pos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      subst ht0; exact hnc (by simpa using ht)
    have ht_ne : (t : ZMod K) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hd; exact absurd (Nat.le_of_dvd ht_pos hd) (not_le_of_gt ht_lt)
    have h1 : congPhi K (∑ z ∈ Finset.range K, qPow (a * (z : ℚ)))
        (∑ z ∈ Finset.range K, qPow ((t * z % K : ℕ) : ℚ)) :=
      congPhi_sum _ _ _ fun z _ =>
        congPhi_qPow_of_localCong (localCong_trans
          (localCong_mul ht (localCong_refl (isLocalInt_natCast z)))
          (by simpa [Nat.cast_mul] using localCong_nat_mod (K := K) (t * z)))
    have hperm : ∑ z ∈ Finset.range K, qPow ((t * z % K : ℕ) : ℚ) =
        ∑ r ∈ Finset.range K, qPow (r : ℚ) := by
      refine Finset.sum_bij (fun z _ => t * z % K)
        (fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hK.out.pos)) ?_ ?_ (fun _ _ => rfl)
      · intro z₁ hz₁ z₂ hz₂ heq
        have hzm : ((t * z₁ : ℕ) : ZMod K) = ((t * z₂ : ℕ) : ZMod K) := by
          rw [← ZMod.natCast_mod (t * z₁), ← ZMod.natCast_mod (t * z₂), heq]
        push_cast at hzm
        have hz := mul_left_cancel₀ ht_ne hzm
        have hlt1 := Finset.mem_range.mp hz₁
        have hlt2 := Finset.mem_range.mp hz₂
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      · intro r hr
        let z0 : ZMod K := (t : ZMod K)⁻¹ * (r : ZMod K)
        refine ⟨z0.val, Finset.mem_range.mpr (ZMod.val_lt z0), ?_⟩
        have hzm : ((t * z0.val : ℕ) : ZMod K) = (r : ZMod K) := by
          push_cast; rw [ZMod.natCast_zmod_val]
          change (t : ZMod K) * ((t : ZMod K)⁻¹ * (r : ZMod K)) = (r : ZMod K)
          rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
        have hval := congrArg ZMod.val hzm
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at hval
    exact congPhi_trans (by rwa [hperm] at h1) congPhi_sum_qPow_range_zero

private lemma card_sq_eq_legendre {K : ℕ} [hK : Fact K.Prime] (hodd : Odd K) (u : ZMod K) :
    ((Finset.univ.filter fun z : ZMod K => z ^ 2 = u).card : ℤ) =
      1 + legendreSym K (u.val : ℤ) := by
  have hK2 : K ≠ 2 := by intro h; subst h; exact (by decide : ¬ Odd 2) hodd
  by_cases hu : u = 0
  · subst hu
    have hset : (Finset.univ.filter fun z : ZMod K => z ^ 2 = 0) = {0} := by
      ext z; simp [sq_eq_zero_iff]
    rw [hset, Finset.card_singleton, ZMod.val_zero]
    simp [legendreSym.at_zero]
  · by_cases hsq : IsSquare u
    · obtain ⟨w, hw⟩ := hsq
      have hw0 : w ≠ 0 := fun h => hu (by simp [hw, h])
      have hne : w ≠ -w := by
        intro h
        have h2 : (2 : ZMod K) * w = 0 := by
          calc (2 : ZMod K) * w = w + w := by ring
            _ = -w + w := by rw [← h]
            _ = 0 := neg_add_cancel w
        have h2ne : (2 : ZMod K) ≠ 0 := by
          rw [ne_eq, show (2 : ZMod K) = ((2 : ℕ) : ZMod K) from rfl, ZMod.natCast_eq_zero_iff]
          intro hd; exact hK2 ((Nat.prime_dvd_prime_iff_eq hK.out Nat.prime_two).mp hd)
        exact hw0 ((mul_eq_zero.mp h2).resolve_left h2ne)
      have hset : (Finset.univ.filter fun z : ZMod K => z ^ 2 = u) = {w, -w} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hw, ← pow_two]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hset, Finset.card_pair hne]
      have hl : legendreSym K (u.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff K (by simpa [ZMod.natCast_zmod_val] using hu)]
        change IsSquare ((u.val : ℤ) : ZMod K)
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact ⟨w, hw⟩
      rw [hl]; norm_num
    · have hset : (Finset.univ.filter fun z : ZMod K => z ^ 2 = u) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hz; exact hsq ⟨z, by rw [← hz, pow_two]⟩
      rw [hset, Finset.card_empty]
      have hl : legendreSym K (u.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa [ZMod.natCast_zmod_val] using hsq
      rw [hl]; norm_num

private lemma gauss_sum_scaled {K : ℕ} [hK : Fact K.Prime] (hodd : Odd K)
    {t : ℕ} (ht_pos : 0 < t) (ht_lt : t < K) :
    congPhi K (∑ z ∈ Finset.range K, qPow ((t : ℚ) * (z : ℚ) ^ 2))
      ((legendreSym K (t : ℤ) : ℚ) • gaussSum K) := by
  have ht_ne : (t : ZMod K) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd ht_pos hd) (not_le_of_gt ht_lt)
  have h1 : ∀ c : ℕ, 0 < c → c < K →
      congPhi K (∑ z ∈ Finset.range K, qPow ((c : ℚ) * (z : ℚ) ^ 2))
        ((legendreSym K (c : ℤ) : ℚ) •
          ∑ u ∈ Finset.range K, (legendreSym K (u : ℤ) : ℚ) • qPow (u : ℚ)) := by
    intro c hc_pos hc_lt
    have hc_ne : (c : ZMod K) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hd; exact absurd (Nat.le_of_dvd hc_pos hd) (not_le_of_gt hc_lt)
    have hstep1 : congPhi K (∑ z ∈ Finset.range K, qPow ((c : ℚ) * (z : ℚ) ^ 2))
        (∑ z ∈ Finset.range K, qPow ((c * z ^ 2 % K : ℕ) : ℚ)) :=
      congPhi_sum _ _ _ fun z _ =>
        congPhi_qPow_of_localCong (by
          have hmod := localCong_nat_mod (K := K) (c * z ^ 2)
          push_cast at hmod
          exact hmod)
    have hgroup : ∑ z ∈ Finset.range K, qPow ((c * z ^ 2 % K : ℕ) : ℚ) =
        ∑ u ∈ Finset.range K,
          ((Finset.univ.filter fun z : ZMod K => (c : ZMod K) * z ^ 2 = (u : ZMod K)).card : ℚ) •
            qPow (u : ℚ) := by
      have hreidx : ∑ z ∈ Finset.range K, qPow ((c * z ^ 2 % K : ℕ) : ℚ) =
          ∑ z : ZMod K, qPow ((((c : ZMod K) * z ^ 2).val : ℕ) : ℚ) := by
        refine Finset.sum_bij (fun z _ => (z : ZMod K))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ h
          have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hz₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hz₂)] at hv
        · intro z _
          exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
        · intro z _
          congr 2; push_cast
          have : ((c : ZMod K) * (z : ZMod K) ^ 2) = ((c * z ^ 2 : ℕ) : ZMod K) := by push_cast; rfl
          rw [this, ZMod.val_natCast]
      rw [hreidx]
      have hfib : ∑ z : ZMod K, qPow ((((c : ZMod K) * z ^ 2).val : ℕ) : ℚ) =
          ∑ u : ZMod K, ∑ z ∈ Finset.univ.filter (fun z : ZMod K => (c : ZMod K) * z ^ 2 = u),
            qPow (u.val : ℚ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ZMod K => (c : ZMod K) * z ^ 2)
          (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z hz => by
          rw [(Finset.mem_filter.mp hz).2]
      rw [hfib]
      refine Finset.sum_bij (fun u _ => u.val)
        (fun u _ => Finset.mem_range.mpr (ZMod.val_lt u))
        (fun u₁ _ u₂ _ h => ZMod.val_injective K h)
        (fun r hr => ⟨(r : ZMod K), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun u _ => by rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, ZMod.natCast_zmod_val])
    have hcard : ∀ u ∈ Finset.range K,
        ((Finset.univ.filter fun z : ZMod K => (c : ZMod K) * z ^ 2 = (u : ZMod K)).card : ℚ) =
          1 + (legendreSym K (c : ℤ) : ℚ) * (legendreSym K (u : ℤ) : ℚ) := by
      intro u hu
      have heq_f : (Finset.univ.filter fun z : ZMod K => (c : ZMod K) * z ^ 2 = (u : ZMod K)) =
          Finset.univ.filter fun z : ZMod K => z ^ 2 = (c : ZMod K)⁻¹ * (u : ZMod K) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [← h, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul],
          fun h => by rw [h, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]⟩
      rw [heq_f]
      have hcz := card_sq_eq_legendre hodd ((c : ZMod K)⁻¹ * (u : ZMod K))
      have hleg_eq : legendreSym K (((c : ZMod K)⁻¹ * (u : ZMod K)).val : ℤ) =
          legendreSym K (c : ℤ) * legendreSym K (u : ℤ) := by
        have hsq : legendreSym K (c : ℤ) ^ 2 = 1 :=
          legendreSym.sq_one K (by simpa using hc_ne)
        have hlm : legendreSym K ((c : ℤ) * (((c : ZMod K)⁻¹ * (u : ZMod K)).val : ℤ)) =
            legendreSym K (u : ℤ) := by
          rw [legendreSym.mod K, legendreSym.mod K (u : ℤ)]
          congr 1
          exact (ZMod.intCast_eq_intCast_iff _ _ K).mp (by
            push_cast; rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul])
        rw [legendreSym.mul] at hlm
        have : legendreSym K (c : ℤ) * (legendreSym K (c : ℤ) *
            legendreSym K (((c : ZMod K)⁻¹ * (u : ZMod K)).val : ℤ)) =
            legendreSym K (c : ℤ) * legendreSym K (u : ℤ) := congrArg _ hlm
        rw [← mul_assoc, ← sq, hsq, one_mul] at this
        exact this
      rw [hleg_eq] at hcz
      exact_mod_cast hcz
    rw [hgroup] at hstep1
    have hsplit : ∑ u ∈ Finset.range K,
          ((Finset.univ.filter fun z : ZMod K => (c : ZMod K) * z ^ 2 = (u : ZMod K)).card : ℚ) •
            qPow (u : ℚ) =
        (∑ u ∈ Finset.range K, qPow (u : ℚ)) +
        (legendreSym K (c : ℤ) : ℚ) •
          ∑ u ∈ Finset.range K, (legendreSym K (u : ℤ) : ℚ) • qPow (u : ℚ) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hcard u hu, add_smul, one_smul, mul_smul]
    rw [hsplit] at hstep1
    have hzero := congPhi_add congPhi_sum_qPow_range_zero
      (congPhi_refl'
        (φ := (legendreSym K (c : ℤ) : ℚ) •
          ∑ u ∈ Finset.range K, (legendreSym K (u : ℤ) : ℚ) • qPow (u : ℚ))
        (localSeries_smul (isLocalInt_intCast' (K := K) _)
          (localSeries_sum _ _ fun u _ =>
            localSeries_smul (isLocalInt_intCast' (K := K) _)
              (qPow_localSeries (isLocalInt_natCast (K := K) u)))))
    rw [zero_add] at hzero
    exact congPhi_trans hstep1 hzero
  have ht_res := h1 t ht_pos ht_lt
  have h1_res := h1 1 (by decide) hK.out.one_lt
  simp only [Nat.cast_one, one_mul, legendreSym.at_one, Int.cast_one, one_smul] at h1_res
  have hgauss_eq : OMA.S_arxiv_2610_15234_c2.gaussSum K = ∑ z ∈ Finset.range K, qPow ((z : ℚ) ^ 2) := rfl
  rw [← hgauss_eq] at h1_res
  have hscale := congPhi_smul (isLocalInt_intCast' (legendreSym K (t : ℤ))) (congPhi_symm h1_res)
  exact congPhi_trans ht_res hscale

private lemma legendreSym_local_eq {K : ℕ} [hK : Fact K.Prime] {a : ℚ} {t : ℕ}
    (ha : isLocalInt K a) (ht : localCong K a (t : ℚ)) :
    legendreSym K (t : ℤ) = legendreSym K (a.num * (a.den : ℤ)) := by
  have hvd : (a.den : ZMod K) ≠ 0 := (ZMod.natCast_eq_zero_iff a.den K).not.mpr ha
  obtain ⟨γ, hγ, heq⟩ := (localCong_iff_exists.mp ht).2.2
  have hmod : (t : ZMod K) * (a.den : ZMod K) = (a.num : ZMod K) := by
    have h1 : (a.num : ℚ) - (t : ℚ) * (a.den : ℚ) = (K : ℚ) * (a.den : ℚ) * γ := by
      have : (a.num : ℚ) / (a.den : ℚ) = a := Rat.num_div_den a
      have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
      have h2 : (a.num : ℚ) / (a.den : ℚ) - (t : ℚ) = (K : ℚ) * γ := by rw [this, heq]
      field_simp at h2; linarith
    have h2 : ((a.num - (t : ℤ) * (a.den : ℤ) : ℤ) : ℚ) * (γ.den : ℚ) =
        (K : ℚ) * (a.den : ℚ) * (γ.num : ℚ) := by
      have hd : (γ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr γ.pos.ne'
      have := (Rat.num_div_den γ).symm
      rw [this] at h1; push_cast; field_simp at h1; linarith
    have h3 : (a.num - (t : ℤ) * (a.den : ℤ)) * (γ.den : ℤ) =
        (K : ℤ) * (a.den : ℤ) * γ.num := by exact_mod_cast h2
    have hz : (((a.num - (t : ℤ) * (a.den : ℤ)) * (γ.den : ℤ) : ℤ) : ZMod K) = 0 := by
      rw [h3]; push_cast; simp [ZMod.natCast_self]
    push_cast at hz
    have hγd : (γ.den : ZMod K) ≠ 0 := (ZMod.natCast_eq_zero_iff γ.den K).not.mpr hγ
    have hsub := (mul_eq_zero.mp hz).resolve_right hγd
    linear_combination -hsub
  have hmul : ((a.num * (a.den : ℤ) : ℤ) : ZMod K) = (((t : ℤ) * (a.den : ℤ) ^ 2 : ℤ) : ZMod K) := by
    push_cast; rw [← hmod]; ring
  have hleg1 : legendreSym K (a.num * (a.den : ℤ)) =
      legendreSym K ((t : ℤ) * (a.den : ℤ) ^ 2) := by
    rw [legendreSym.mod K, legendreSym.mod K ((t : ℤ) * (a.den : ℤ) ^ 2)]
    congr 1
    exact (ZMod.intCast_eq_intCast_iff _ _ K).mp hmul
  rw [hleg1, legendreSym.mul, legendreSym.sq_one' K (by simpa using hvd), mul_one]

/-! ### Section 5: Symbolic Bernoulli integral, Euler–Maclaurin, and 1D carry-over -/

private lemma bInt_add (a b : ℚ) (p q : Polynomial ℚ) :
    bInt a b (p + q) = bInt a b p + bInt a b q := by
  let N := max p.natDegree q.natDegree + 1
  have hext : ∀ r : Polynomial ℚ, r.natDegree + 1 ≤ N →
      bInt a b r = ∑ k ∈ Finset.range N, r.coeff k / ((k : ℚ) + 1) *
        ((Polynomial.bernoulli (k + 1)).eval b - (Polynomial.bernoulli (k + 1)).eval a) := by
    intro r hr
    rw [bInt]
    exact Finset.sum_subset (Finset.range_mono hr) fun k _ hk => by
      have hlt : r.natDegree < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hpq : (p + q).natDegree + 1 ≤ N :=
    Nat.succ_le_succ (Polynomial.natDegree_add_le p q)
  rw [hext (p + q) hpq, hext p (by omega), hext q (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add]; ring

private lemma bInt_smul (a b c : ℚ) (p : Polynomial ℚ) :
    bInt a b (Polynomial.C c * p) = c * bInt a b p := by
  by_cases hc : c = 0
  · subst hc; simp [bInt]
  · rw [bInt, bInt, Polynomial.natDegree_C_mul hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul]; ring

private lemma bInt_sub (a b : ℚ) (p q : Polynomial ℚ) :
    bInt a b (p - q) = bInt a b p - bInt a b q := by
  rw [sub_eq_add_neg, bInt_add, show -q = Polynomial.C (-1 : ℚ) * q by simp,
    bInt_smul]; ring

private lemma bInt_split (a b c : ℚ) (p : Polynomial ℚ) :
    bInt a b p + bInt b c p = bInt a c p := by
  simp only [bInt, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma bInt_self (a : ℚ) (p : Polynomial ℚ) : bInt a a p = 0 := by
  simp [bInt]

private lemma bInt_neg_swap (a b : ℚ) (p : Polynomial ℚ) : bInt b a p = -bInt a b p := by
  have h := bInt_split a b a p
  rw [bInt_self] at h
  linarith

private lemma bInt_zero_poly (a b : ℚ) : bInt a b 0 = 0 := by
  simp [bInt]

private lemma bInt_sum {ι : Type*} (a b : ℚ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    bInt a b (∑ i ∈ s, f i) = ∑ i ∈ s, bInt a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bInt_zero_poly a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bInt_add, ih]

private lemma bInt_monomial (a b : ℚ) (k : ℕ) (c : ℚ) :
    bInt a b (Polynomial.monomial k c) =
      c / ((k : ℚ) + 1) *
        ((Polynomial.bernoulli (k + 1)).eval b - (Polynomial.bernoulli (k + 1)).eval a) := by
  by_cases hc : c = 0
  · subst hc; simp [bInt]
  rw [bInt]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hj; simp [Polynomial.coeff_monomial, hj.symm]
  · intro hk
    exfalso
    have : k ≤ (Polynomial.monomial k c).natDegree := by
      rw [Polynomial.natDegree_monomial_eq k hc]
    exact hk (Finset.mem_range.mpr (by omega))

private lemma bInt_zero_nat_eq_sum (n : ℕ) (p : Polynomial ℚ) :
    bInt 0 (n : ℚ) p = ∑ z ∈ Finset.range n, p.eval (z : ℚ) := by
  have hmono : ∀ (k : ℕ) (c : ℚ),
      bInt 0 (n : ℚ) (Polynomial.monomial k c) =
        ∑ z ∈ Finset.range n, (Polynomial.monomial k c).eval (z : ℚ) := by
    intro k c
    rw [bInt_monomial, Polynomial.bernoulli_eval_zero]
    have hsum := Polynomial.sum_range_pow_eq_bernoulli_sub n k
    rw [← hsum]
    simp_rw [Polynomial.eval_monomial]
    rw [← Finset.mul_sum]
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  rw [p.as_sum_support, bInt_sum]
  simp_rw [hmono, Polynomial.eval_finsetSum]
  exact Finset.sum_comm

private lemma bInt_int_eq_sum (a b : ℤ) (p : Polynomial ℚ) (hab : a < b) :
    bInt (a : ℚ) (b : ℚ) p = ∑ z ∈ Finset.Ico a b, p.eval (z : ℚ) := by
  have hshift_sum : ∀ (m : ℕ) (s : ℤ),
      bInt (s : ℚ) ((s + m : ℤ) : ℚ) p = ∑ j ∈ Finset.range m, p.eval ((s + j : ℤ) : ℚ) := by
    intro m s
    have h1 : ∀ (k : ℕ) (c : ℚ),
        bInt (s : ℚ) ((s + m : ℤ) : ℚ) (Polynomial.monomial k c) =
          ∑ j ∈ Finset.range m, (Polynomial.monomial k c).eval ((s + j : ℤ) : ℚ) := by
      intro k c
      rw [bInt_monomial]
      have htel : ∀ (t : ℤ),
          (Polynomial.bernoulli (k + 1)).eval ((t + 1 : ℤ) : ℚ) -
            (Polynomial.bernoulli (k + 1)).eval (t : ℚ) =
          ((k : ℚ) + 1) * (t : ℚ) ^ k := by
        intro t
        have h := Polynomial.bernoulli_eval_one_add (k + 1) (t : ℚ)
        rw [show ((t + 1 : ℤ) : ℚ) = 1 + (t : ℚ) by push_cast; ring, h]
        push_cast; ring
      have hsum_tel : (Polynomial.bernoulli (k + 1)).eval ((s + m : ℤ) : ℚ) -
            (Polynomial.bernoulli (k + 1)).eval (s : ℚ) =
          ∑ j ∈ Finset.range m, ((k : ℚ) + 1) * ((s + j : ℤ) : ℚ) ^ k := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih,
            show s + (m + 1 : ℕ) = (s + (m : ℕ)) + 1 by omega]
          linarith [htel (s + (m : ℕ))]
      rw [hsum_tel]
      simp_rw [Polynomial.eval_monomial]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    rw [p.as_sum_support, bInt_sum]
    simp_rw [h1, Polynomial.eval_finsetSum]
    exact Finset.sum_comm
  let m : ℕ := (b - a).toNat
  have hbm : b = a + m := by omega
  rw [hbm, hshift_sum m a]
  refine Finset.sum_bij (fun j _ => a + (j : ℤ))
    (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h => by omega)
    (fun z hz => ⟨(z - a).toNat, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hz; omega),
      by have := Finset.mem_Ico.mp hz; omega⟩)
    (fun _ _ => rfl)

private lemma bInt_degree_le (n : ℕ) (p : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ p.natDegree + 1 ∧ ∀ x : ℚ, Q.eval x = bInt 0 x p := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℚ) + 1)) *
      (Polynomial.bernoulli (k + 1) - Polynomial.C ((Polynomial.bernoulli (k + 1)).eval 0)),
    ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le _ _ |> le_trans <| Finset.sup_le fun k hk => ?_
    calc (Polynomial.C (p.coeff k / ((k : ℚ) + 1)) *
            (Polynomial.bernoulli (k + 1) - Polynomial.C ((Polynomial.bernoulli (k + 1)).eval 0))).natDegree
        ≤ (Polynomial.C (p.coeff k / ((k : ℚ) + 1))).natDegree +
            (Polynomial.bernoulli (k + 1) - Polynomial.C ((Polynomial.bernoulli (k + 1)).eval 0)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + max (Polynomial.bernoulli (k + 1)).natDegree 0 := by
          gcongr
          · simp
          · simpa using Polynomial.natDegree_sub_le (Polynomial.bernoulli (k + 1))
              (Polynomial.C ((Polynomial.bernoulli (k + 1)).eval 0))
      _ = (Polynomial.bernoulli (k + 1)).natDegree := by simp
      _ ≤ k + 1 := by
          rw [Polynomial.bernoulli_def]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i hi => ?_)
          dsimp only [Function.comp_apply]
          have hi_le : i ≤ k + 1 := Finset.mem_range_succ_iff.mp hi
          exact Polynomial.natDegree_monomial_le _ |>.trans (by omega)
      _ ≤ p.natDegree + 1 := by have := Finset.mem_range.mp hk; omega
  · simp [bInt, Polynomial.eval_finsetSum]

private lemma bInt_shift (a b s : ℚ) (p : Polynomial ℚ) :
    bInt (a + s) (b + s) p = bInt a b (p.comp (Polynomial.X + Polynomial.C s)) := by
  suffices h0 : ∀ x : ℚ, bInt s (x + s) p = bInt 0 x (p.comp (Polynomial.X + Polynomial.C s)) by
    have h1 := bInt_split s (a + s) (b + s) p
    rw [h0 a, h0 b] at h1
    have h2 := bInt_split 0 a b (p.comp (Polynomial.X + Polynomial.C s))
    linarith
  have hber_shift : ∀ (k : ℕ) (s x : ℚ),
      bInt s (x + s) (Polynomial.monomial k 1) =
        bInt 0 x ((Polynomial.X + Polynomial.C s) ^ k) := by
    intro k s x
    -- Compare coefficients as polynomials in s for fixed x ∈ ℕ, then extend to x ∈ ℚ!
    have hnat_x : ∀ (m : ℕ),
        bInt s ((m : ℚ) + s) (Polynomial.monomial k 1) =
          bInt 0 (m : ℚ) ((Polynomial.X + Polynomial.C s) ^ k) := by
      intro m
      rw [bInt_monomial, bInt_zero_nat_eq_sum]
      have htel : ∀ (y : ℚ),
          (Polynomial.bernoulli (k + 1)).eval (1 + y) - (Polynomial.bernoulli (k + 1)).eval y =
          ((k : ℚ) + 1) * y ^ k := by
        intro y
        have h := Polynomial.bernoulli_eval_one_add (k + 1) y
        rw [h]; push_cast; ring
      have hsum : (Polynomial.bernoulli (k + 1)).eval ((m : ℚ) + s) -
            (Polynomial.bernoulli (k + 1)).eval s =
          ∑ z ∈ Finset.range m, ((k : ℚ) + 1) * ((z : ℚ) + s) ^ k := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih,
            show ((m + 1 : ℕ) : ℚ) + s = 1 + ((m : ℚ) + s) by push_cast; ring]
          linarith [htel ((m : ℚ) + s)]
      rw [hsum, ← Finset.mul_sum]
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      field_simp
    obtain ⟨L, _, hL⟩ := bInt_degree_le 0 (Polynomial.monomial k (1 : ℚ))
    obtain ⟨R, _, hR⟩ := bInt_degree_le 0 ((Polynomial.X + Polynomial.C s) ^ k)
    let E : Polynomial ℚ := L.comp (Polynomial.X + Polynomial.C s) - Polynomial.C (L.eval s) - R
    have hE : E = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot E ?_
      refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
      rintro _ ⟨m, rfl⟩
      change E.eval (m : ℚ) = 0
      simp only [E, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hL, hR, sub_eq_zero]
      have hsp := bInt_split 0 s ((m : ℚ) + s) (Polynomial.monomial k 1)
      linarith [hnat_x m]
    have hx := congrArg (Polynomial.eval x) hE
    simp only [E, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, hL, hR, Polynomial.eval_zero, sub_eq_zero] at hx
    have hsp := bInt_split 0 s (x + s) (Polynomial.monomial k 1)
    linarith
  intro x
  have hcomp_sum : ∀ q : Polynomial ℚ,
      q.comp (Polynomial.X + Polynomial.C s) =
        ∑ k ∈ q.support, Polynomial.C (q.coeff k) * (Polynomial.X + Polynomial.C s) ^ k := by
    intro q
    rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    simp [Polynomial.sum_def, Polynomial.algebraMap_eq]
  have hcomp := hcomp_sum p
  conv_lhs => rw [p.as_sum_support]
  rw [bInt_sum, hcomp, bInt_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Polynomial.monomial k (p.coeff k) = Polynomial.C (p.coeff k) * Polynomial.monomial k 1 := by
    rw [Polynomial.C_mul_monomial, mul_one]
  rw [this, bInt_smul, bInt_smul, hber_shift k s x]

private lemma bInt_choosePoly (n : ℕ) (x : ℚ) :
    bInt 0 x (choosePoly n) = Ring.choose x (n + 1) := by
  obtain ⟨L, _, hL⟩ := bInt_degree_le 0 (choosePoly n)
  let D : Polynomial ℚ := L - choosePoly (n + 1)
  have hD : D = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot D ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨m, rfl⟩
    change D.eval (m : ℚ) = 0
    simp only [D, Polynomial.eval_sub, hL, choosePoly_eval, sub_eq_zero]
    rw [bInt_zero_nat_eq_sum]
    simp_rw [choosePoly_eval, Ring.choose_natCast]
    norm_cast
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  have hx := congrArg (Polynomial.eval x) hD
  simpa [D, hL, choosePoly_eval, sub_eq_zero] using hx

private lemma bInt_localInt_of_poly {K : ℕ} [Fact K.Prime] (p : Polynomial ℚ)
    (hp : ∀ z : ℤ, isLocalInt K (p.eval (z : ℚ))) {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) : isLocalInt K (bInt a b p) := by
  obtain ⟨c, hc, hceval⟩ := (part2_poly_char K p).2.mp hp
  have hp_eq : p = ∑ r ∈ Finset.range (p.natDegree + 1), Polynomial.C (c r) * choosePoly r := by
    refine Polynomial.funext fun x => ?_
    rw [Polynomial.eval_finsetSum, hceval x]
    exact Finset.sum_congr rfl fun r _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, choosePoly_eval]
  have h0 : ∀ x : ℚ, isLocalInt K x → isLocalInt K (bInt 0 x p) := fun x hx => by
    rw [hp_eq, bInt_sum]
    refine isLocalInt_sum _ _ fun r _ => ?_
    rw [bInt_smul, bInt_choosePoly]
    exact isLocalInt_mul (hc r) (part1_choose_local K x (r + 1) hx)
  have hsp := bInt_split 0 a b p
  have : bInt a b p = bInt 0 b p - bInt 0 a p := by linarith
  rw [this]
  exact isLocalInt_sub (h0 b hb) (h0 a ha)

private lemma qPowPoly_eval (f : Polynomial ℚ) (n : ℕ) (z : ℚ) :
    (qPowPoly f n).eval z = Ring.choose (f.eval z) n := by
  rw [qPowPoly, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, mul_comm,
    descPochhammer_eval_eq_smeval, ← smul_eq_mul, ← Ring.choose_eq_smul]

private lemma qPowPoly_comp_add (f : Polynomial ℚ) (n : ℕ) (s : ℚ) :
    (qPowPoly f n).comp (Polynomial.X + Polynomial.C s) =
      qPowPoly (f.comp (Polynomial.X + Polynomial.C s)) n := by
  simp [qPowPoly, Polynomial.mul_comp, Polynomial.comp_assoc]

private lemma bIntQ_localSeries {K : ℕ} [Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) : localSeries K (bIntQ a b f) := fun n => by
  rw [bIntQ, PowerSeries.coeff_mk]
  refine bInt_localInt_of_poly (qPowPoly f n) (fun z => ?_) ha hb
  rw [qPowPoly_eval]
  refine part1_choose_local K (f.eval (z : ℚ)) n ?_
  rw [Polynomial.eval_eq_sum_range]
  exact isLocalInt_sum _ _ fun i _ =>
    isLocalInt_mul (hf i) (isLocalInt_pow (isLocalInt_intCast' z) i)

private lemma bIntQ_split (a b c : ℚ) (f : Polynomial ℚ) :
    bIntQ a b f + bIntQ b c f = bIntQ a c f := by
  ext n; simp [bIntQ, bInt_split]

private lemma bIntQ_self (a : ℚ) (f : Polynomial ℚ) : bIntQ a a f = 0 := by
  ext n; simp [bIntQ, bInt_self]

private lemma bIntQ_neg_swap (a b : ℚ) (f : Polynomial ℚ) : bIntQ b a f = -bIntQ a b f := by
  ext n; rw [bIntQ, bIntQ, map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk, bInt_neg_swap]

private lemma bIntQ_shift (a b s : ℚ) (f : Polynomial ℚ) :
    bIntQ (a + s) (b + s) f = bIntQ a b (f.comp (Polynomial.X + Polynomial.C s)) := by
  ext n; simp [bIntQ, bInt_shift, qPowPoly_comp_add]

private lemma bIntQ_int_eq_sum (a b : ℤ) (f : Polynomial ℚ) (hab : a < b) :
    bIntQ (a : ℚ) (b : ℚ) f = ∑ z ∈ Finset.Ico a b, qPow (f.eval (z : ℚ)) := by
  ext n
  rw [bIntQ, PowerSeries.coeff_mk, bInt_int_eq_sum a b _ hab, map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [qPowPoly_eval, qPow, PowerSeries.coeff_mk]

private lemma bIntQ_zero_nat_eq_sum (K : ℕ) (f : Polynomial ℚ) (hK : 0 < K) :
    bIntQ 0 (K : ℚ) f = ∑ z ∈ Finset.range K, qPow (f.eval (z : ℚ)) := by
  have := bIntQ_int_eq_sum 0 (K : ℤ) f (by exact_mod_cast hK)
  rw [show ((0 : ℤ) : ℚ) = 0 by simp, show ((K : ℤ) : ℚ) = (K : ℚ) by simp] at this
  rw [this]
  exact Finset.sum_bij (fun z _ => z.toNat)
    (fun z hz => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hz; omega))
    (fun z₁ hz₁ z₂ hz₂ h => by
      have h1 := Finset.mem_Ico.mp hz₁; have h2 := Finset.mem_Ico.mp hz₂; omega)
    (fun r hr => ⟨(r : ℤ), Finset.mem_Ico.mpr ⟨by omega, by
      have := Finset.mem_range.mp hr; omega⟩, by simp⟩)
    (fun z hz => by
      have h1 := Finset.mem_Ico.mp hz
      congr 2; exact_mod_cast (Int.toNat_of_nonneg h1.1).symm)

private lemma bIntQ_congPhi_of_pointwise {K : ℕ} [hK : Fact K.Prime]
    (f g : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i))
    (hg : ∀ i : ℕ, isLocalInt K (g.coeff i))
    (hpt : ∀ z : ℤ, localCong K (f.eval (z : ℚ)) (g.eval (z : ℚ)))
    {a b : ℚ} (ha : isLocalInt K a) (hb : isLocalInt K b) :
    congPhi K (bIntQ a b f) (bIntQ a b g) := by
  -- Recursively define polynomial coefficients θ_n(z) such that d_n = ∑_{j=0}^n (phiK K)_j * θ_{n-j}
  have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.out.ne_zero
  let theta : ℕ → Polynomial ℚ := fun n =>
    Nat.strongRecOn n fun m rec =>
      Polynomial.C ((K : ℚ)⁻¹) *
        (qPowPoly f m - qPowPoly g m -
          ∑ j ∈ (Finset.range m).attach,
            Polynomial.C (PowerSeries.coeff (j.1 + 1) (phiK K)) *
              rec (m - (j.1 + 1)) (by have := Finset.mem_range.mp j.2; omega))
  have htheta_eq : ∀ n : ℕ,
      theta n = Polynomial.C ((K : ℚ)⁻¹) *
        (qPowPoly f n - qPowPoly g n -
          ∑ j ∈ Finset.range n,
            Polynomial.C (PowerSeries.coeff (j + 1) (phiK K)) * theta (n - (j + 1))) := by
    intro n
    dsimp only [theta]
    rw [Nat.strongRecOn_eq]
    congr 2
    exact Finset.sum_attach (Finset.range n) (fun j =>
      Polynomial.C (PowerSeries.coeff (j + 1) (phiK K)) * theta (n - (j + 1)))
  have hmul_eq : ∀ n : ℕ,
      qPowPoly f n - qPowPoly g n =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (PowerSeries.coeff j (phiK K)) * theta (n - j) := by
    intro n
    rw [Finset.sum_range_succ']
    simp only [tsub_zero, PowerSeries.coeff_zero_eq_constantCoeff, phiK_constantCoeff]
    rw [htheta_eq n, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hK0, Polynomial.C_1, one_mul]
    ring
  have htheta_loc : ∀ (n : ℕ) (z : ℤ), isLocalInt K ((theta n).eval (z : ℚ)) := by
    intro n z
    obtain ⟨_, _, ψ, hψ, hψeq⟩ := congPhi_qPow_of_localCong (hpt z)
    suffices heq : ∀ m : ℕ, (theta m).eval (z : ℚ) = PowerSeries.coeff m ψ by
      rw [heq n]; exact hψ n
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have h1 := congrArg (Polynomial.eval (z : ℚ)) (htheta_eq m)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_finsetSum, qPowPoly_eval] at h1
      have h2 := congrArg (PowerSeries.coeff m) hψeq
      rw [map_sub, qPow, qPow, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ'] at h2
      simp only [tsub_zero, PowerSeries.coeff_zero_eq_constantCoeff, phiK_constantCoeff] at h2
      rw [h1]
      have hsum_eq : ∑ j ∈ Finset.range m,
            PowerSeries.coeff (j + 1) (phiK K) * (theta (m - (j + 1))).eval (z : ℚ) =
          ∑ j ∈ Finset.range m,
            PowerSeries.coeff (j + 1) (phiK K) * PowerSeries.coeff (m - (j + 1)) ψ :=
        Finset.sum_congr rfl fun j hj => by
          rw [ih _ (by have := Finset.mem_range.mp hj; omega)]
      rw [hsum_eq]
      field_simp [hK0]
      linarith
  refine ⟨bIntQ_localSeries f hf ha hb, bIntQ_localSeries g hg ha hb,
    PowerSeries.mk fun n => bInt a b (theta n),
    fun n => by rw [PowerSeries.coeff_mk]; exact bInt_localInt_of_poly (theta n) (htheta_loc n) ha hb,
    ?_⟩
  ext n
  rw [map_sub, bIntQ, bIntQ, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← bInt_sub, hmul_eq n, bInt_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bInt_smul, PowerSeries.coeff_mk]

private lemma carry_over_step {K : ℕ} [Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a b : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) :
    congPhi K (bIntQ (a + (K : ℚ)) (b + (K : ℚ)) f) (bIntQ a b f) := by
  rw [bIntQ_shift]
  refine bIntQ_congPhi_of_pointwise (f.comp (Polynomial.X + Polynomial.C (K : ℚ))) f
    ?_ hf ?_ ha hb
  · intro i
    have hcomp : f.comp (Polynomial.X + Polynomial.C (K : ℚ)) =
        ∑ k ∈ f.support, Polynomial.C (f.coeff k) * (Polynomial.X + Polynomial.C (K : ℚ)) ^ k := by
      rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      simp [Polynomial.sum_def, Polynomial.algebraMap_eq]
    rw [hcomp, Polynomial.finsetSum_coeff]
    refine isLocalInt_sum _ _ fun k _ => ?_
    rw [Polynomial.coeff_C_mul]
    refine isLocalInt_mul (hf k) ?_
    rw [add_pow]
    rw [Polynomial.finsetSum_coeff]
    refine isLocalInt_sum _ _ fun j _ => ?_
    rw [show Polynomial.X ^ j * Polynomial.C (K : ℚ) ^ (k - j) * ↑(k.choose j) =
        Polynomial.C ((K : ℚ) ^ (k - j) * (k.choose j : ℚ)) * Polynomial.X ^ j by
      simp [Polynomial.C_mul, Polynomial.C_pow]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact isLocalInt_mul (isLocalInt_pow (isLocalInt_natCast (K := K) K) _) (isLocalInt_natCast _)
    · exact isLocalInt_zero (K := K)
  · intro z
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact localCong_eval_poly f hf (by
      rw [localCong_iff_exists]
      exact ⟨isLocalInt_add (isLocalInt_intCast' z) (isLocalInt_natCast K),
        isLocalInt_intCast' z, 1, isLocalInt_one, by ring⟩)

private lemma carry_over_unit {K : ℕ} [Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a : ℚ} (ha : isLocalInt K a) :
    congPhi K (bIntQ a (a + (K : ℚ)) f) (bIntQ 0 (K : ℚ) f) := by
  have h1 := carry_over_step f hf isLocalInt_zero ha
  rw [zero_add] at h1
  have h2 : bIntQ 0 (K : ℚ) f + bIntQ (K : ℚ) (a + (K : ℚ)) f = bIntQ 0 (a + (K : ℚ)) f :=
    bIntQ_split 0 (K : ℚ) (a + (K : ℚ)) f
  have h3 : bIntQ 0 a f + bIntQ a (a + (K : ℚ)) f = bIntQ 0 (a + (K : ℚ)) f :=
    bIntQ_split 0 a (a + (K : ℚ)) f
  have hsub : bIntQ a (a + (K : ℚ)) f =
      bIntQ 0 (K : ℚ) f + (bIntQ (K : ℚ) (a + (K : ℚ)) f - bIntQ 0 a f) := by
    have : bIntQ a (a + (K : ℚ)) f = bIntQ 0 (a + (K : ℚ)) f - bIntQ 0 a f := by
      rw [← h3]; abel
    rw [this, ← h2]; abel
  rw [hsub]
  have hdiff := congPhi_sub h1 (congPhi_refl' (bIntQ_localSeries f hf isLocalInt_zero ha))
  rw [sub_self] at hdiff
  simpa using congPhi_add (congPhi_refl' (bIntQ_localSeries f hf isLocalInt_zero (isLocalInt_natCast K))) hdiff

private lemma carry_over_int' {K : ℕ} [Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a : ℚ} (ha : isLocalInt K a) (m : ℤ) :
    congPhi K (bIntQ a (a + (m : ℚ) * (K : ℚ)) f) ((m : ℚ) • bIntQ 0 (K : ℚ) f) := by
  have hnat : ∀ (x : ℚ), isLocalInt K x → ∀ n : ℕ,
      congPhi K (bIntQ x (x + (n : ℚ) * (K : ℚ)) f) ((n : ℚ) • bIntQ 0 (K : ℚ) f) := by
    intro x hx n
    induction n with
    | zero => simpa [bIntQ_self] using congPhi_refl' localSeries_zero
    | succ n ih =>
      have hsp : bIntQ x (x + ((n + 1 : ℕ) : ℚ) * (K : ℚ)) f =
          bIntQ x (x + (n : ℚ) * (K : ℚ)) f +
          bIntQ (x + (n : ℚ) * (K : ℚ)) (x + (n : ℚ) * (K : ℚ) + (K : ℚ)) f := by
        rw [show x + ((n + 1 : ℕ) : ℚ) * (K : ℚ) = x + (n : ℚ) * (K : ℚ) + (K : ℚ) by
          push_cast; ring]
        exact (bIntQ_split _ _ _ _).symm
      rw [hsp]
      have hstep := carry_over_unit f hf
        (isLocalInt_add hx (isLocalInt_mul (isLocalInt_natCast n) (isLocalInt_natCast K)))
      have hsum := congPhi_add ih hstep
      have hrhs : ((n : ℚ) • bIntQ 0 (K : ℚ) f) + bIntQ 0 (K : ℚ) f =
          (((n + 1 : ℕ) : ℚ) • bIntQ 0 (K : ℚ) f) := by
        push_cast; rw [add_smul, one_smul]
      rwa [hrhs] at hsum
  cases m with
  | ofNat n => simpa using hnat a ha n
  | negSucc n =>
    let x := a + (Int.negSucc n : ℚ) * (K : ℚ)
    have hx : isLocalInt K x :=
      isLocalInt_add ha (isLocalInt_mul (isLocalInt_intCast' _) (isLocalInt_natCast K))
    have hpos := hnat x hx (n + 1)
    have heq : x + ((n + 1 : ℕ) : ℚ) * (K : ℚ) = a := by
      dsimp only [x]; push_cast [Int.negSucc_eq]; ring
    rw [heq] at hpos
    have hneg := congPhi_smul (isLocalInt_intCast' (-1 : ℤ)) hpos
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at hneg
    rw [← bIntQ_neg_swap] at hneg
    have hcoeff : -(((n + 1 : ℕ) : ℚ) • bIntQ 0 (K : ℚ) f) =
        ((Int.negSucc n : ℤ) : ℚ) • bIntQ 0 (K : ℚ) f := by
      rw [← neg_smul]; congr 1
    exact hcoeff ▸ hneg

private lemma carry_over_general {K : ℕ} [hK : Fact K.Prime] (f : Polynomial ℚ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) {a b : ℚ} (hab : localCong K a b) :
    congPhi K (bIntQ a b f) (((b - a) / (K : ℚ)) • bIntQ 0 (K : ℚ) f) := by
  obtain ⟨ha, hb, γ, hγ, heq⟩ := localCong_iff_exists.mp hab
  let r : ℤ := γ.num
  let s : ℕ := γ.den
  have hs_ndvd : ¬ K ∣ s := hγ
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr γ.pos.ne'
  have hs_inv_loc : isLocalInt K ((s : ℚ)⁻¹) := by
    refine isLocalInt_inv ?_
    rw [Rat.num_natCast]
    exact fun h => hs_ndvd (Int.natCast_dvd_natCast.mp h)
  have hba : (s : ℚ) * (b - a) = (-r : ℤ) * (K : ℚ) := by
    have : γ = (r : ℚ) / (s : ℚ) := (Rat.num_div_den γ).symm
    rw [this] at heq
    push_cast; field_simp at heq ⊢; linarith
  have hstep_k : ∀ j : ℕ,
      congPhi K (bIntQ (a + (j : ℚ) * (b - a)) (a + ((j + 1 : ℕ) : ℚ) * (b - a)) f)
        (bIntQ a b f) := by
    intro j
    have hshift_eq : bIntQ (a + (j : ℚ) * (b - a)) (a + ((j + 1 : ℕ) : ℚ) * (b - a)) f =
        bIntQ a b (f.comp (Polynomial.X + Polynomial.C ((j : ℚ) * (b - a)))) := by
      have h1 : a + (j : ℚ) * (b - a) = a + (j : ℚ) * (b - a) := rfl
      have h2 : a + ((j + 1 : ℕ) : ℚ) * (b - a) = b + (j : ℚ) * (b - a) := by
        push_cast; ring
      rw [h2, bIntQ_shift]
    rw [hshift_eq]
    refine bIntQ_congPhi_of_pointwise _ f ?_ hf ?_ ha hb
    · intro i
      have hjd : isLocalInt K ((j : ℚ) * (b - a)) :=
        isLocalInt_mul (isLocalInt_natCast j) (isLocalInt_sub hb ha)
      have hcomp : f.comp (Polynomial.X + Polynomial.C ((j : ℚ) * (b - a))) =
          ∑ k ∈ f.support,
            Polynomial.C (f.coeff k) * (Polynomial.X + Polynomial.C ((j : ℚ) * (b - a))) ^ k := by
        rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        simp [Polynomial.sum_def, Polynomial.algebraMap_eq]
      rw [hcomp, Polynomial.finsetSum_coeff]
      refine isLocalInt_sum _ _ fun k _ => ?_
      rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
      refine isLocalInt_mul (hf k) (isLocalInt_sum _ _ fun t _ => ?_)
      rw [show Polynomial.X ^ t * Polynomial.C ((j : ℚ) * (b - a)) ^ (k - t) * ↑(k.choose t) =
          Polynomial.C (((j : ℚ) * (b - a)) ^ (k - t) * (k.choose t : ℚ)) * Polynomial.X ^ t by
        simp [Polynomial.C_mul, Polynomial.C_pow]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs
      · exact isLocalInt_mul (isLocalInt_pow hjd (k - t)) (isLocalInt_natCast _)
      · exact isLocalInt_zero (K := K)
    · intro z
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine localCong_eval_poly f hf ?_
      rw [localCong_iff_exists]
      exact ⟨isLocalInt_add (isLocalInt_intCast' z)
          (isLocalInt_mul (isLocalInt_natCast j) (isLocalInt_sub hb ha)),
        isLocalInt_intCast' z, -(j : ℚ) * γ,
        isLocalInt_mul (isLocalInt_neg (isLocalInt_natCast j)) hγ,
        by
          have hba_eq : b - a = -(K : ℚ) * γ := by linarith
          calc (z : ℚ) + (j : ℚ) * (b - a) - (z : ℚ)
              = (j : ℚ) * (b - a) := by ring
            _ = (j : ℚ) * (-(K : ℚ) * γ) := by rw [hba_eq]
            _ = (K : ℚ) * (-(j : ℚ) * γ) := by ring⟩
  have htel : ∑ j ∈ Finset.range s,
      bIntQ (a + (j : ℚ) * (b - a)) (a + ((j + 1 : ℕ) : ℚ) * (b - a)) f =
      bIntQ a (a + (s : ℚ) * (b - a)) f := by
    induction s with
    | zero => simp [bIntQ_self]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, bIntQ_split]
  have hsum_lhs : congPhi K (bIntQ a (a + (s : ℚ) * (b - a)) f) ((s : ℚ) • bIntQ a b f) := by
    rw [← htel]
    simpa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ] using
      congPhi_sum (Finset.range s) _ (fun _ => bIntQ a b f) fun j _ => hstep_k j
  have hsum_rhs : congPhi K (bIntQ a (a + (s : ℚ) * (b - a)) f) (((-r : ℤ) : ℚ) • bIntQ 0 (K : ℚ) f) := by
    rw [hba]; exact carry_over_int' f hf ha (-r)
  have hcomb := congPhi_trans (congPhi_symm hsum_lhs) hsum_rhs
  have hdiv := congPhi_smul hs_inv_loc hcomb
  have hls : (s : ℚ)⁻¹ • ((s : ℚ) • bIntQ a b f) = bIntQ a b f := by
    rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hrs : (s : ℚ)⁻¹ * ((-r : ℤ) : ℚ) = (b - a) / (K : ℚ) := by
    have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.out.ne_zero
    rw [show (b - a) = (-r : ℤ) * (K : ℚ) / (s : ℚ) by field_simp; linarith]
    field_simp
  rw [hls, smul_smul, hrs] at hdiv
  exact hdiv

/-! ### Section 6: Bernoulli multiplication and reverse multiplication -/

private lemma part6_bern_mult :
    ∀ (m n : ℕ) (x : ℚ), 1 ≤ m →
      (∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (x + (r : ℚ) / (m : ℚ)) =
        (m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * x)) ∧
      (∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (x - (r : ℚ) / (m : ℚ)) =
        (-1 : ℚ) ^ n * (m : ℚ) ^ (1 - (n : ℤ)) *
          (Polynomial.bernoulli n).eval ((m : ℚ) * (1 - x))) := by
  intro m n x hm
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmult : ∀ y : ℚ, ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (y + (r : ℚ) / (m : ℚ)) =
      (m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * y) := by
    intro y
    let F : ℚ → PowerSeries ℚ := fun t =>
      PowerSeries.mk fun k => ((1 / (k.factorial : ℚ)) • Polynomial.bernoulli k).eval t
    have hgen : ∀ t : ℚ, F t * (PowerSeries.exp ℚ - 1) =
        PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℚ) := by
      intro t
      simpa [F, Polynomial.aeval_def, Polynomial.eval_smul] using
        Polynomial.bernoulli_generating_function (A := ℚ) t
    have hexp_add : ∀ a b : ℚ,
        PowerSeries.rescale (a + b) (PowerSeries.exp ℚ) =
        PowerSeries.rescale a (PowerSeries.exp ℚ) * PowerSeries.rescale b (PowerSeries.exp ℚ) := by
      intro a b; ext k
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      rw [add_pow]
      have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ k := Finset.mem_range_succ_iff.mp hi
      have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
      have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      simp only [smul_eq_mul, one_div, Algebra.algebraMap_self, RingHom.id_apply]
      field_simp [hk, h1, h2]
      calc a ^ i * b ^ (k - i) * (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ)
          = a ^ i * b ^ (k - i) * ((k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ)) := by ring
        _ = a ^ i * b ^ (k - i) * (k.factorial : ℚ) := by rw [hch]
    have hexp_nat : ∀ (a : ℚ) (r : ℕ),
        PowerSeries.rescale ((r : ℚ) * a) (PowerSeries.exp ℚ) =
        (PowerSeries.rescale a (PowerSeries.exp ℚ)) ^ r := by
      intro a r
      induction r with
      | zero => simp [PowerSeries.rescale_zero, PowerSeries.constantCoeff_exp]
      | succ r ih =>
        rw [show ((r + 1 : ℕ) : ℚ) * a = (r : ℚ) * a + a by push_cast; ring,
          hexp_add, ih, pow_succ]
    have hE1_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
      intro h
      have := congrArg (PowerSeries.coeff 1) h
      simp [PowerSeries.coeff_exp] at this
    have hEm_ne : PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1 ≠ 0 := by
      intro h
      have := congrArg (PowerSeries.coeff 1) h
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hm0] at this
    have hpow_m : (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ m = PowerSeries.exp ℚ := by
      rw [← hexp_nat, mul_inv_cancel₀ hm0]
      ext k; simp [PowerSeries.coeff_rescale]
    have hLHS : (∑ r ∈ Finset.range m, F (y + (r : ℚ) / (m : ℚ))) *
        (PowerSeries.exp ℚ - 1) *
        (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) =
        PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
      rw [Finset.sum_mul]
      simp_rw [hgen]
      rw [← Finset.mul_sum]
      have hsplit : ∑ r ∈ Finset.range m, PowerSeries.rescale (y + (r : ℚ) / (m : ℚ)) (PowerSeries.exp ℚ) =
          PowerSeries.rescale y (PowerSeries.exp ℚ) *
            ∑ r ∈ Finset.range m, (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [div_eq_mul_inv, hexp_add, hexp_nat]
      rw [hsplit]
      calc PowerSeries.X * (PowerSeries.rescale y (PowerSeries.exp ℚ) *
              ∑ r ∈ Finset.range m, (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ r) *
              (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)
          = PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) *
              ((∑ r ∈ Finset.range m, (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ r) *
                (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)) := by ring
        _ = PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) *
              ((PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ m - 1) := by
              rw [geom_sum_mul]
        _ = PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
              rw [hpow_m]
    have hRHS : ((m : ℚ) • PowerSeries.rescale ((m : ℚ)⁻¹) (F ((m : ℚ) * y))) *
        (PowerSeries.exp ℚ - 1) *
        (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) =
        PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
      have hres := congrArg (PowerSeries.rescale ((m : ℚ)⁻¹)) (hgen ((m : ℚ) * y))
      rw [map_mul, map_mul, PowerSeries.rescale_X,
        PowerSeries.rescale_rescale,
        show (m : ℚ) * y * (m : ℚ)⁻¹ = y by field_simp [hm0],
        map_sub, map_one] at hres
      calc ((m : ℚ) • PowerSeries.rescale ((m : ℚ)⁻¹) (F ((m : ℚ) * y))) *
              (PowerSeries.exp ℚ - 1) *
              (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)
          = (m : ℚ) • (PowerSeries.rescale ((m : ℚ)⁻¹) (F ((m : ℚ) * y)) *
              (PowerSeries.rescale ((m : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)) *
              (PowerSeries.exp ℚ - 1) := by simp [smul_mul_assoc]; ring
        _ = (m : ℚ) • ((PowerSeries.C ((m : ℚ)⁻¹) * PowerSeries.X) *
              PowerSeries.rescale y (PowerSeries.exp ℚ)) *
              (PowerSeries.exp ℚ - 1) := by rw [hres]
        _ = PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp ℚ) * (PowerSeries.exp ℚ - 1) := by
              rw [show (m : ℚ) • ((PowerSeries.C ((m : ℚ)⁻¹) * PowerSeries.X) *
                PowerSeries.rescale y (PowerSeries.exp ℚ)) =
                (PowerSeries.C ((m : ℚ) * (m : ℚ)⁻¹) * PowerSeries.X) *
                  PowerSeries.rescale y (PowerSeries.exp ℚ) by
                simp [Algebra.smul_def, map_mul, mul_assoc]]
              rw [mul_inv_cancel₀ hm0, map_one, one_mul]
    have heq_ps : ∑ r ∈ Finset.range m, F (y + (r : ℚ) / (m : ℚ)) =
        (m : ℚ) • PowerSeries.rescale ((m : ℚ)⁻¹) (F ((m : ℚ) * y)) := by
      have h1 : (∑ r ∈ Finset.range m, F (y + (r : ℚ) / (m : ℚ))) * (PowerSeries.exp ℚ - 1) =
          ((m : ℚ) • PowerSeries.rescale ((m : ℚ)⁻¹) (F ((m : ℚ) * y))) *
            (PowerSeries.exp ℚ - 1) :=
        mul_right_cancel₀ hEm_ne (by rw [← hRHS] at hLHS; exact hLHS)
      exact mul_right_cancel₀ hE1_ne h1
    have hcoeff := congrArg (PowerSeries.coeff n) heq_ps
    rw [map_sum, map_smul, PowerSeries.coeff_rescale] at hcoeff
    simp only [F, PowerSeries.coeff_mk, Polynomial.eval_smul, smul_eq_mul, one_div] at hcoeff
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1 := congrArg ((n.factorial : ℚ) * ·) hcoeff
    simp only [Finset.mul_sum] at h1
    have hL : ∑ r ∈ Finset.range m, (n.factorial : ℚ) *
          ((n.factorial : ℚ)⁻¹ * (Polynomial.bernoulli n).eval (y + (r : ℚ) / (m : ℚ))) =
        ∑ r ∈ Finset.range m, (Polynomial.bernoulli n).eval (y + (r : ℚ) / (m : ℚ)) :=
      Finset.sum_congr rfl fun r _ => by field_simp
    have hR : (n.factorial : ℚ) * ((m : ℚ) * (((m : ℚ)⁻¹) ^ n *
          ((n.factorial : ℚ)⁻¹ * (Polynomial.bernoulli n).eval ((m : ℚ) * y)))) =
        (m : ℚ) ^ (1 - (n : ℤ)) * (Polynomial.bernoulli n).eval ((m : ℚ) * y) := by
      rw [zpow_sub₀ hm0, zpow_one, zpow_natCast, inv_pow, div_eq_mul_inv]
      field_simp
    rwa [hL, hR] at h1
  refine ⟨hmult x, ?_⟩
  have hsub_eval : ∀ r : ℕ,
      (Polynomial.bernoulli n).eval (x - (r : ℚ) / (m : ℚ)) =
      (-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval ((1 - x) + (r : ℚ) / (m : ℚ)) := by
    intro r
    have h := Polynomial.bernoulli_eval_one_sub n ((1 - x) + (r : ℚ) / (m : ℚ))
    rw [show 1 - ((1 - x) + (r : ℚ) / (m : ℚ)) = x - (r : ℚ) / (m : ℚ) by ring] at h
    exact h
  simp_rw [hsub_eval, ← Finset.mul_sum]
  rw [hmult (1 - x), mul_assoc]

/-! ### Section 7: Generalized quadratic Gauss sum, 1D QPT, mod lcm, and concatenation -/

private lemma bInt_easy_gauss {K : ℕ} [hK : Fact K.Prime] (hodd : Odd K)
    {a b c : ℚ} (ha : isLocalInt K a) (hb : isLocalInt K b) (hc : isLocalInt K c)
    (hna : ¬ localCong K a 0) :
    congPhi K (bIntQ 0 (K : ℚ) (quadPoly a b c))
      (((legendreSym K (a.num * (a.den : ℤ)) : ℚ) •
        qPow (c - b ^ 2 / (4 * a))) * gaussSum K) := by
  have hK2 : ¬ K ∣ 2 := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hK.out Nat.prime_two).mp hd
    subst this; exact (by decide : ¬ Odd 2) hodd
  have hK_an : ¬ (K : ℤ) ∣ a.num := isLocalInt_not_dvd_num_of_not_cong ha hna
  have h2a_num : ¬ (K : ℤ) ∣ (2 * a).num := by
    have ha_d0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    have h2eq : 2 * a = ((2 * a.num : ℤ) : ℚ) / (a.den : ℚ) := by
      calc 2 * a = 2 * ((a.num : ℚ) / (a.den : ℚ)) := by rw [Rat.num_div_den]
        _ = (2 * (a.num : ℚ)) / (a.den : ℚ) := (mul_div_assoc 2 _ _).symm
        _ = ((2 * a.num : ℤ) : ℚ) / (a.den : ℚ) := by push_cast; rfl
    intro hd
    have hmul : (2 * a).num * (a.den : ℤ) = (2 * a.num) * ((2 * a).den : ℤ) := by
      have h1 : ((2 * a).num : ℚ) / ((2 * a).den : ℚ) = ((2 * a.num : ℤ) : ℚ) / (a.den : ℚ) := by
        rw [Rat.num_div_den, h2eq]
      have hd1 : ((2 * a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * a).pos.ne'
      exact_mod_cast (by field_simp [hd1, ha_d0] at h1; linarith :
        ((2 * a).num : ℚ) * (a.den : ℚ) = ((2 * a.num : ℤ) : ℚ) * ((2 * a).den : ℚ))
    have hp : Prime (K : ℤ) := Nat.prime_iff_prime_int.mp hK.out
    have hdiv : (K : ℤ) ∣ (2 * a.num) * ((2 * a).den : ℤ) := hmul ▸ dvd_mul_of_dvd_left hd _
    rcases hp.dvd_or_dvd hdiv with h | h
    · rcases hp.dvd_or_dvd h with h2 | hnum
      · exact hK2 (Int.natCast_dvd_natCast.mp h2)
      · exact hK_an hnum
    · exact isLocalInt_mul (isLocalInt_natCast 2) ha (Int.natCast_dvd_natCast.mp h)
  have h4a_num : ¬ (K : ℤ) ∣ (4 * a).num := by
    have h4eq : 4 * a = ((2 * (2 * a).num : ℤ) : ℚ) / ((2 * a).den : ℚ) := by
      calc 4 * a = 2 * (2 * a) := by ring
        _ = 2 * (((2 * a).num : ℚ) / ((2 * a).den : ℚ)) := by rw [Rat.num_div_den]
        _ = (2 * ((2 * a).num : ℚ)) / ((2 * a).den : ℚ) := (mul_div_assoc 2 _ _).symm
        _ = ((2 * (2 * a).num : ℤ) : ℚ) / ((2 * a).den : ℚ) := by push_cast; rfl
    intro hd
    have hmul : (4 * a).num * ((2 * a).den : ℤ) = (2 * (2 * a).num) * ((4 * a).den : ℤ) := by
      have hd1 : ((4 * a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (4 * a).pos.ne'
      have hd2 : ((2 * a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * a).pos.ne'
      have h1 : ((4 * a).num : ℚ) / ((4 * a).den : ℚ) = ((2 * (2 * a).num : ℤ) : ℚ) / ((2 * a).den : ℚ) := by
        rw [Rat.num_div_den, h4eq]
      have hq : ((4 * a).num : ℚ) * ((2 * a).den : ℚ) = ((2 * (2 * a).num : ℤ) : ℚ) * ((4 * a).den : ℚ) := by
        calc ((4 * a).num : ℚ) * ((2 * a).den : ℚ)
            = (((4 * a).num : ℚ) / ((4 * a).den : ℚ)) * ((4 * a).den : ℚ) * ((2 * a).den : ℚ) := by
                rw [div_mul_cancel₀ _ hd1]
          _ = (((2 * (2 * a).num : ℤ) : ℚ) / ((2 * a).den : ℚ)) * ((4 * a).den : ℚ) * ((2 * a).den : ℚ) := by
                rw [h1]
          _ = ((2 * (2 * a).num : ℤ) : ℚ) * ((4 * a).den : ℚ) := by
                rw [mul_right_comm, div_mul_cancel₀ _ hd2]
      exact_mod_cast hq
    have hp : Prime (K : ℤ) := Nat.prime_iff_prime_int.mp hK.out
    have hdiv : (K : ℤ) ∣ (2 * (2 * a).num) * ((4 * a).den : ℤ) := hmul ▸ dvd_mul_of_dvd_left hd _
    rcases hp.dvd_or_dvd hdiv with h | h
    · rcases hp.dvd_or_dvd h with h2 | hnum
      · exact hK2 (Int.natCast_dvd_natCast.mp h2)
      · exact h2a_num hnum
    · exact isLocalInt_mul (isLocalInt_natCast 4) ha (Int.natCast_dvd_natCast.mp h)
  let w : ℚ := b / (2 * a)
  let f0 : ℚ := c - b ^ 2 / (4 * a)
  have hw : isLocalInt K w := isLocalInt_div hb h2a_num
  have hf0 : isLocalInt K f0 := isLocalInt_sub hc (isLocalInt_div (isLocalInt_pow hb 2) h4a_num)
  have ha0 : a ≠ 0 := fun h => hK_an (by simp [h])
  obtain ⟨s, _, hs⟩ := exists_nat_localCong' hw
  obtain ⟨t, ht_lt, ht⟩ := exists_nat_localCong' ha
  have ht_pos : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    subst ht0; exact hna (by simpa using ht)
  rw [bIntQ_zero_nat_eq_sum K (quadPoly a b c) hK.out.pos]
  have hterm : ∀ z ∈ Finset.range K,
      congPhi K (qPow ((quadPoly a b c).eval (z : ℚ)))
        (qPow f0 * qPow ((t : ℚ) * (((z + s) % K : ℕ) : ℚ) ^ 2)) := by
    intro z _
    rw [← qPow_add]
    refine congPhi_qPow_of_localCong ?_
    have hsq : (quadPoly a b c).eval (z : ℚ) = f0 + a * ((z : ℚ) + w) ^ 2 := by
      simp only [quadPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, f0, w]
      field_simp; ring
    rw [hsq]
    exact localCong_add (localCong_refl hf0)
      (localCong_mul ht (localCong_pow (by
        have h1 := localCong_add (localCong_refl (isLocalInt_natCast z)) hs
        have h2 := localCong_nat_mod (K := K) (z + s)
        push_cast at h2
        exact localCong_trans h1 h2) 2))
  have hsum := congPhi_sum (Finset.range K) _ _ hterm
  rw [← Finset.mul_sum] at hsum
  have hperm : ∑ z ∈ Finset.range K, qPow ((t : ℚ) * (((z + s) % K : ℕ) : ℚ) ^ 2) =
      ∑ r ∈ Finset.range K, qPow ((t : ℚ) * (r : ℚ) ^ 2) := by
    refine Finset.sum_bij (fun z _ => (z + s) % K)
      (fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hK.out.pos)) ?_ ?_ (fun _ _ => rfl)
    · intro z₁ hz₁ z₂ hz₂ heq
      have hzm : ((z₁ + s : ℕ) : ZMod K) = ((z₂ + s : ℕ) : ZMod K) := by
        rw [← ZMod.natCast_mod (z₁ + s), ← ZMod.natCast_mod (z₂ + s), heq]
      push_cast at hzm
      have hz := add_right_cancel hzm
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hz₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hz₂)] at hv
    · intro r hr
      let z0 : ZMod K := (r : ZMod K) - (s : ZMod K)
      refine ⟨z0.val, Finset.mem_range.mpr (ZMod.val_lt z0), ?_⟩
      have hzm : ((z0.val + s : ℕ) : ZMod K) = (r : ZMod K) := by
        push_cast; rw [ZMod.natCast_zmod_val]; simp [z0]
      have hv := congrArg ZMod.val hzm
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at hv
  rw [hperm] at hsum
  have hgs := gauss_sum_scaled hodd ht_pos ht_lt
  rw [legendreSym_local_eq ha ht] at hgs
  have hmul := congPhi_mul (congPhi_refl' (qPow_localSeries hf0)) hgs
  have hres := congPhi_trans hsum hmul
  convert hres using 1
  rw [smul_mul_assoc, mul_smul_comm]

private lemma fracPart_localInt {K : ℕ} [Fact K.Prime] {x : ℚ} (hx : isLocalInt K x) :
    isLocalInt K (fracPart x) :=
  isLocalInt_sub hx (isLocalInt_intCast' ⌊x⌋)

private lemma localCong_mul_K_zero {K : ℕ} [Fact K.Prime] {x : ℚ} (hx : isLocalInt K x) :
    localCong K ((K : ℚ) * x) 0 :=
  localCong_iff_exists.mpr ⟨isLocalInt_mul (isLocalInt_natCast K) hx, isLocalInt_zero,
    x, hx, by ring⟩

private lemma quadPoly_local {K : ℕ} [Fact K.Prime] {a b c : ℚ}
    (ha : isLocalInt K a) (hb : isLocalInt K b) (hc : isLocalInt K c) :
    ∀ i : ℕ, isLocalInt K ((quadPoly a b c).coeff i) := by
  intro i
  rw [quadPoly, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have h1 : isLocalInt K (if i = 2 then (1 : ℚ) else 0) := by
    split_ifs <;> [exact isLocalInt_one; exact isLocalInt_zero]
  have h2 : isLocalInt K (if 1 = i then (1 : ℚ) else 0) := by
    split_ifs <;> [exact isLocalInt_one; exact isLocalInt_zero]
  have h3 : isLocalInt K (if i = 0 then c else 0) := by
    split_ifs <;> [exact hc; exact isLocalInt_zero]
  exact isLocalInt_add (isLocalInt_add (isLocalInt_mul ha h1) (isLocalInt_mul hb h2)) h3

private lemma part7_1dqpt (α β a b c : ℚ) (hαβ : α < β) (ha0 : a ≠ 0)
    (K : ℕ) [hK : Fact K.Prime] (hodd : Odd K)
    (hα : isLocalInt K α) (hβ : isLocalInt K β)
    (ha : isLocalInt K a) (hb : isLocalInt K b) (hc : isLocalInt K c)
    (hna : ¬ localCong K a 0) :
    localSeries K (latticeSum K α β (quadPoly a b c)) ∧
    congPhi K (latticeSum K α β (quadPoly a b c))
      (bIntInterval ((K : ℚ) * α) ((K : ℚ) * β) (quadPoly a b c) +
        (((β - α) * (legendreSym K (a.num * (a.den : ℤ)) : ℚ)) •
          qPow (c - b ^ 2 / (4 * a))) * gaussSum K) := by
  let f := quadPoly a b c
  have hf : ∀ i : ℕ, isLocalInt K (f.coeff i) := quadPoly_local ha hb hc
  have hS_loc : localSeries K (latticeSum K α β f) :=
    localSeries_sum _ _ fun z _ => qPow_localSeries (by
      rw [Polynomial.eval_eq_sum_range]
      exact isLocalInt_sum _ _ fun i _ =>
        isLocalInt_mul (hf i) (isLocalInt_pow (isLocalInt_intCast' z) i))
  refine ⟨hS_loc, ?_⟩
  let A : ℤ := ⌈(K : ℚ) * α⌉
  let B : ℤ := ⌊(K : ℚ) * β⌋
  let L : ℚ := fracPart (-((K : ℚ) * α))
  let R : ℚ := 1 - fracPart ((K : ℚ) * β)
  have hL_eq : L = (A : ℚ) - (K : ℚ) * α := by
    simp only [L, fracPart, A]
    have : ⌊-((K : ℚ) * α)⌋ = -⌈(K : ℚ) * α⌉ := Int.floor_neg
    rw [this]; push_cast; ring
  have hR_eq : R = (B : ℚ) + 1 - (K : ℚ) * β := by
    simp only [R, fracPart, B]; push_cast; ring
  have hS_eq : latticeSum K α β f = bIntQ (A : ℚ) ((B + 1 : ℤ) : ℚ) f := by
    by_cases hAB : A ≤ B
    · rw [bIntQ_int_eq_sum A (B + 1) f (by omega), latticeSum]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext z; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    · have hAB' : B + 1 = A := by
        have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK.out.pos
        have hlt : (K : ℚ) * α < (K : ℚ) * β := mul_lt_mul_of_pos_left hαβ hKpos
        have h1 : (B : ℚ) ≤ (K : ℚ) * β := Int.floor_le _
        have h2 : (K : ℚ) * α ≤ (A : ℚ) := Int.le_ceil _
        have h3 : (A : ℚ) - 1 < (K : ℚ) * α := by linarith [Int.ceil_lt_add_one ((K : ℚ) * α)]
        have h4 : (K : ℚ) * β < (B : ℚ) + 1 := Int.lt_floor_add_one _
        have h5 : A - 1 < B + 1 := by exact_mod_cast (by linarith : (A : ℚ) - 1 < (B : ℚ) + 1)
        omega
      rw [hAB', bIntQ_self, latticeSum]
      have hempty : Finset.Icc A B = ∅ := by
        ext z; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]
  have hsplit : bIntQ (A : ℚ) ((B + 1 : ℤ) : ℚ) f =
      bIntQ L R f + (bIntQ (A : ℚ) L f + bIntQ R ((B + 1 : ℤ) : ℚ) f) := by
    have h1 := bIntQ_split (A : ℚ) L R f
    have h2 := bIntQ_split (A : ℚ) R ((B + 1 : ℤ) : ℚ) f
    rw [← h2, ← h1]; abel
  have hL_cong : localCong K (A : ℚ) L := by
    rw [localCong_iff_exists]
    exact ⟨isLocalInt_intCast' A,
      fracPart_localInt (isLocalInt_neg (isLocalInt_mul (isLocalInt_natCast K) hα)),
      α, hα, by rw [hL_eq]; ring⟩
  have hR_cong : localCong K R ((B + 1 : ℤ) : ℚ) := by
    rw [localCong_iff_exists]
    exact ⟨isLocalInt_sub isLocalInt_one (fracPart_localInt (isLocalInt_mul (isLocalInt_natCast K) hβ)),
      isLocalInt_intCast' _, -β, isLocalInt_neg hβ, by rw [hR_eq]; push_cast; ring⟩
  have hcL := carry_over_general f hf hL_cong
  have hcR := carry_over_general f hf hR_cong
  have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.out.ne_zero
  have hdL : (L - (A : ℚ)) / (K : ℚ) = -α := by rw [hL_eq]; field_simp; ring
  have hdR : (((B + 1 : ℤ) : ℚ) - R) / (K : ℚ) = β := by rw [hR_eq]; push_cast; field_simp; ring
  rw [hdL] at hcL; rw [hdR] at hcR
  have hcLR := congPhi_add hcL hcR
  rw [← add_smul, show -α + β = β - α by ring] at hcLR
  have hLR_loc : localSeries K (bIntQ L R f) :=
    bIntQ_localSeries f hf
      (fracPart_localInt (isLocalInt_neg (isLocalInt_mul (isLocalInt_natCast K) hα)))
      (isLocalInt_sub isLocalInt_one (fracPart_localInt (isLocalInt_mul (isLocalInt_natCast K) hβ)))
  have hstep1 := congPhi_add (congPhi_refl' hLR_loc) hcLR
  rw [← hsplit, ← hS_eq] at hstep1
  have hgs := congPhi_smul (isLocalInt_sub hβ hα) (bInt_easy_gauss hodd ha hb hc hna)
  have hstep2 := congPhi_add (congPhi_refl' hLR_loc) hgs
  have hres := congPhi_trans hstep1 hstep2
  convert hres using 1
  dsimp only [bIntInterval, L, R, f]
  rw [mul_smul, smul_mul_assoc]

private lemma fracPart_add_int (x : ℚ) (m : ℤ) : fracPart (x + (m : ℚ)) = fracPart x := by
  simp [fracPart, Int.floor_add_intCast]

private lemma part8_mod_lcm (α β : ℚ) (f : Polynomial ℚ) (K₁ K₂ : ℕ)
    (h : K₁ % (α.den.lcm β.den) = K₂ % (α.den.lcm β.den)) :
    bIntInterval ((K₁ : ℚ) * α) ((K₁ : ℚ) * β) f =
      bIntInterval ((K₂ : ℚ) * α) ((K₂ : ℚ) * β) f := by
  have hmod_fp : ∀ (x : ℚ), x.den ∣ α.den.lcm β.den →
      fracPart ((K₁ : ℚ) * x) = fracPart ((K₂ : ℚ) * x) ∧
      fracPart (-((K₁ : ℚ) * x)) = fracPart (-((K₂ : ℚ) * x)) := by
    intro x hx
    have hdx : (x.den : ℤ) ∣ ((K₁ : ℤ) - (K₂ : ℤ)) := by
      have hm : (α.den.lcm β.den : ℤ) ∣ ((K₁ : ℤ) - (K₂ : ℤ)) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        have : (K₁ : ZMod (α.den.lcm β.den)) = (K₂ : ZMod (α.den.lcm β.den)) := by
          rw [← ZMod.natCast_mod K₁, ← ZMod.natCast_mod K₂, h]
        exact_mod_cast this.symm
      exact (Int.natCast_dvd_natCast.mpr hx).trans hm
    obtain ⟨q, hq⟩ := hdx
    have hdq : (K₁ : ℚ) * x = (K₂ : ℚ) * x + (((q * x.num : ℤ) : ℚ)) := by
      have hd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      have hq' : (K₁ : ℚ) - (K₂ : ℚ) = (x.den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hdiff : ((K₁ : ℚ) - (K₂ : ℚ)) * x = (q : ℚ) * (x.num : ℚ) := by
        calc ((K₁ : ℚ) - (K₂ : ℚ)) * x
            = ((x.den : ℚ) * (q : ℚ)) * ((x.num : ℚ) / (x.den : ℚ)) := by
                rw [hq', Rat.num_div_den]
          _ = (q : ℚ) * (x.num : ℚ) := by field_simp [hd0]
      rw [Int.cast_mul]; linarith
    have hdqn : -((K₁ : ℚ) * x) = -((K₂ : ℚ) * x) + (((-(q * x.num) : ℤ) : ℚ)) := by
      rw [Int.cast_neg, hdq]; ring
    exact ⟨by rw [hdq, fracPart_add_int], by rw [hdqn, fracPart_add_int]⟩
  have h1 := (hmod_fp α (Nat.dvd_lcm_left _ _)).2
  have h2 := (hmod_fp β (Nat.dvd_lcm_right _ _)).1
  simp [bIntInterval, h1, h2]

private lemma part9_concat (α β γ : ℚ) (f : Polynomial ℚ) (K : ℕ) [hK : Fact K.Prime]
    (hodd : Odd K) (hαβ : α < β) (hβγ : β < γ)
    (hα : isLocalInt K α) (hβ : isLocalInt K β) (hγ : isLocalInt K γ)
    (hf : ∀ i : ℕ, isLocalInt K (f.coeff i)) :
    bIntInterval ((K : ℚ) * α) ((K : ℚ) * β) f +
        bIntInterval ((K : ℚ) * β) ((K : ℚ) * γ) f =
      bIntInterval ((K : ℚ) * α) ((K : ℚ) * γ) f +
        (if ((K : ℚ) * β).den = 1 then qPow (f.eval 0) else 0) ∧
    congPhi K (latticeSum K α β f + latticeSum K β γ f)
      (latticeSum K α γ f +
        (if ((K : ℚ) * β).den = 1 then qPow (f.eval 0) else 0)) := by
  have hloc_eval : ∀ z : ℤ, isLocalInt K (f.eval (z : ℚ)) := fun z => by
    rw [Polynomial.eval_eq_sum_range]
    exact isLocalInt_sum _ _ fun i _ =>
      isLocalInt_mul (hf i) (isLocalInt_pow (isLocalInt_intCast' z) i)
  have hS_loc : ∀ x y : ℚ, localSeries K (latticeSum K x y f) := fun x y =>
    localSeries_sum _ _ fun z _ => qPow_localSeries (hloc_eval z)
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK.out.pos
  by_cases hint : ((K : ℚ) * β).den = 1
  · rw [if_pos hint]
    let m : ℤ := ((K : ℚ) * β).num
    have hm_eq : (K : ℚ) * β = (m : ℚ) := by
      have := (Rat.num_div_den ((K : ℚ) * β)).symm
      rw [hint] at this; simpa [m] using this
    constructor
    · simp only [bIntInterval, hm_eq]
      have hf1 : fracPart (m : ℚ) = 0 := by simp [fracPart]
      have hf2 : fracPart (-(m : ℚ)) = 0 := by
        rw [show -(m : ℚ) = ((-m : ℤ) : ℚ) by simp]; simp [fracPart]
      rw [hf1, hf2, sub_zero]
      have h01 : bIntQ 0 1 f = qPow (f.eval 0) := by
        simpa using bIntQ_zero_nat_eq_sum 1 f (by decide)
      rw [← h01]
      have hs1 := bIntQ_split (fracPart (-((K : ℚ) * α))) 0 1 f
      have hs2 := bIntQ_split (fracPart (-((K : ℚ) * α))) 0 (1 - fracPart ((K : ℚ) * γ)) f
      rw [← hs1, ← hs2]; abel
    · have hceil_m : ⌈(K : ℚ) * β⌉ = m := by rw [hm_eq, Int.ceil_intCast]
      have hfloor_m : ⌊(K : ℚ) * β⌋ = m := by rw [hm_eq, Int.floor_intCast]
      have hle1 : ⌈(K : ℚ) * α⌉ ≤ m := by
        rw [← hceil_m]
        exact Int.ceil_mono (mul_lt_mul_of_pos_left hαβ hKpos).le
      have hle2 : m ≤ ⌊(K : ℚ) * γ⌋ := by
        rw [← hfloor_m]
        exact Int.floor_mono (mul_lt_mul_of_pos_left hβγ hKpos).le
      have hsum_eq : latticeSum K α β f + latticeSum K β γ f =
          latticeSum K α γ f + qPow (f.eval (m : ℚ)) := by
        simp only [latticeSum, hceil_m, hfloor_m]
        have hunion : Finset.Icc ⌈(K : ℚ) * α⌉ m ∪ Finset.Icc m ⌊(K : ℚ) * γ⌋ =
            Finset.Icc ⌈(K : ℚ) * α⌉ ⌊(K : ℚ) * γ⌋ := by
          ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hinter : Finset.Icc ⌈(K : ℚ) * α⌉ m ∩ Finset.Icc m ⌊(K : ℚ) * γ⌋ = {m} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
        have h := Finset.sum_union_inter (s₁ := Finset.Icc ⌈(K : ℚ) * α⌉ m)
          (s₂ := Finset.Icc m ⌊(K : ℚ) * γ⌋) (f := fun z : ℤ => qPow (f.eval (z : ℚ)))
        rw [hunion, hinter, Finset.sum_singleton] at h
        exact h.symm
      rw [hsum_eq]
      refine congPhi_add (congPhi_refl' (hS_loc α γ)) (congPhi_qPow_of_localCong ?_)
      refine localCong_eval_poly f hf ?_
      rw [← hm_eq]; exact localCong_mul_K_zero hβ
  · rw [if_neg hint, add_zero, add_zero]
    have hnot_int : ∀ m : ℤ, (K : ℚ) * β ≠ (m : ℚ) := fun m hm =>
      hint (by rw [hm, Rat.den_intCast])
    have hfp_sum : fracPart (-((K : ℚ) * β)) = 1 - fracPart ((K : ℚ) * β) := by
      simp only [fracPart]
      have hfloor_neg : ⌊-((K : ℚ) * β)⌋ = -⌊(K : ℚ) * β⌋ - 1 := by
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · push_cast
          have := Int.lt_floor_add_one ((K : ℚ) * β); linarith
        · push_cast
          have hle := Int.floor_le ((K : ℚ) * β)
          have hne : (K : ℚ) * β ≠ (⌊(K : ℚ) * β⌋ : ℚ) := hnot_int _
          exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
      rw [hfloor_neg]; push_cast; ring
    constructor
    · simp only [bIntInterval, hfp_sum]
      exact bIntQ_split _ _ _ _
    · have hgap : ⌈(K : ℚ) * β⌉ = ⌊(K : ℚ) * β⌋ + 1 := by
        refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
        · push_cast
          have hle := Int.floor_le ((K : ℚ) * β)
          have hne := hnot_int ⌊(K : ℚ) * β⌋
          exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
        · push_cast
          exact (Int.lt_floor_add_one ((K : ℚ) * β)).le
      have hunion : Finset.Icc ⌈(K : ℚ) * α⌉ ⌊(K : ℚ) * β⌋ ∪
          Finset.Icc ⌈(K : ℚ) * β⌉ ⌊(K : ℚ) * γ⌋ =
          Finset.Icc ⌈(K : ℚ) * α⌉ ⌊(K : ℚ) * γ⌋ := by
        have h1 : ⌈(K : ℚ) * α⌉ ≤ ⌊(K : ℚ) * β⌋ + 1 := by
          have := Int.ceil_mono (mul_lt_mul_of_pos_left hαβ hKpos).le; omega
        have h2 : ⌊(K : ℚ) * β⌋ ≤ ⌊(K : ℚ) * γ⌋ :=
          Int.floor_mono (mul_lt_mul_of_pos_left hβγ hKpos).le
        ext z; simp only [Finset.mem_union, Finset.mem_Icc, hgap]; omega
      have hdisj : Disjoint (Finset.Icc ⌈(K : ℚ) * α⌉ ⌊(K : ℚ) * β⌋)
          (Finset.Icc ⌈(K : ℚ) * β⌉ ⌊(K : ℚ) * γ⌋) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_Icc, hgap] at hz1 hz2; omega
      have heq : latticeSum K α β f + latticeSum K β γ f = latticeSum K α γ f := by
        simp only [latticeSum, ← Finset.sum_union hdisj, hunion]
      rw [heq]; exact congPhi_refl' (hS_loc α γ)

end OMA_P_2610_15234_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234_c2.main := by
  refine ⟨OMA_P_2610_15234_c2.part1_choose_local,
    OMA_P_2610_15234_c2.part2_poly_char,
    OMA_P_2610_15234_c2.part3_qpow_phiK,
    fun K _ hodd =>
      ⟨fun _ ha => OMA_P_2610_15234_c2.linear_sum_congPhi ha,
       fun _ _ _ ha hb hc hna => OMA_P_2610_15234_c2.bInt_easy_gauss hodd ha hb hc hna⟩,
    ⟨OMA_P_2610_15234_c2.bInt_int_eq_sum,
     OMA_P_2610_15234_c2.bInt_choosePoly,
     fun _ _ _ f _ _ hf ha hb =>
       ⟨OMA_P_2610_15234_c2.bIntQ_localSeries f hf ha hb,
        fun hab => OMA_P_2610_15234_c2.carry_over_general f hf hab⟩⟩,
    OMA_P_2610_15234_c2.part6_bern_mult,
    OMA_P_2610_15234_c2.part7_1dqpt,
    OMA_P_2610_15234_c2.part8_mod_lcm,
    OMA_P_2610_15234_c2.part9_concat⟩
