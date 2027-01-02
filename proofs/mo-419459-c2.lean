import OMAStatements.S_mo_419459_c2

namespace OMA.S_mo_419459_c2_Proof

open OMA.S_mo_419459_c2 Finset

/-- All base-`p` digits `d` of `m` satisfy `2 d < p` (doubling `m` has no carry). -/
private def Sm (p m : ℕ) : Prop := ∀ d ∈ Nat.digits p m, 2 * d < p

private instance (p m : ℕ) : Decidable (Sm p m) := by unfold Sm; infer_instance

private lemma Sm_zero (p : ℕ) : Sm p 0 := by simp [Sm]

private lemma Sm_step {p : ℕ} (hp : 2 ≤ p) (q r : ℕ) (hr : r < p) :
    Sm p (p * q + r) ↔ 2 * r < p ∧ Sm p q := by
  rcases Nat.eq_zero_or_pos (p * q + r) with h0 | hpos
  · have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h | h
      · exact h
      · have : p * q ≥ 2 * 1 := Nat.mul_le_mul hp h
        omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0
    simp only [mul_zero, add_zero]
    exact ⟨fun _ => ⟨by omega, Sm_zero p⟩, fun _ => Sm_zero p⟩
  · have hd := Nat.digits_def' (by omega : 1 < p) hpos
    have hmod : (p * q + r) % p = r := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
    have hdiv : (p * q + r) / p = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
    unfold Sm
    rw [hd, hmod, hdiv, List.forall_mem_cons]

private lemma Sm_mod_div {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    Sm p m ↔ 2 * (m % p) < p ∧ Sm p (m / p) := by
  have h := Sm_step hp (m / p) (m % p) (Nat.mod_lt _ (by omega))
  rwa [Nat.div_add_mod] at h

private lemma not_dvd_choose_small {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : k ≤ n) :
    ¬ p ∣ Nat.choose n k := by
  intro h
  have h1 : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  rw [hp.dvd_factorial] at h1
  omega

private lemma dvd_iff_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) : p ∣ a ↔ p ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]

/-- Kummer's criterion in digit form, from Lucas's theorem. -/
private lemma crit {p : ℕ} (hp : p.Prime) : ∀ m : ℕ, ¬ p ∣ Nat.choose (2 * m) m ↔ Sm p m := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [mul_zero, Nat.choose_self]
      exact ⟨fun _ => Sm_zero p, fun _ => hp.not_dvd_one⟩
    have hm := Nat.div_add_mod m p
    set q := m / p with hq
    set r := m % p with hr
    have hrp : r < p := Nat.mod_lt _ (by omega)
    have hqm : q < m := Nat.div_lt_self hpos (by omega)
    have hm' : p * q + r = m := hm
    have hpq1 : p * (2 * q) = 2 * (p * q) := by ring
    have hpq2 : p * (2 * q + 1) = 2 * (p * q) + p := by ring
    have hL := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := m) (p := p))
    rw [Sm_mod_div hp2 m]
    by_cases h2r : 2 * r < p
    · have e1 : 2 * m % p = 2 * r := by
        rw [show 2 * m = 2 * r + p * (2 * q) by omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt h2r
      have e2 : 2 * m / p = 2 * q := by
        rw [show 2 * m = 2 * r + p * (2 * q) by omega, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt h2r, zero_add]
      rw [e1, e2, ← hr, ← hq] at hL
      rw [dvd_iff_of_modEq hL, hp.dvd_mul, not_or, ih q hqm]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h2r, h⟩
      · rintro ⟨_, h⟩; exact ⟨not_dvd_choose_small hp (by omega) (by omega), h⟩
    · have e1 : 2 * m % p = 2 * r - p := by
        rw [show 2 * m = (2 * r - p) + p * (2 * q + 1) by omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e1, ← hr, Nat.choose_eq_zero_of_lt (by omega : 2 * r - p < r), zero_mul] at hL
      have : p ∣ Nat.choose (2 * m) m := (dvd_iff_of_modEq hL).mpr (dvd_zero p)
      exact ⟨fun h => (h this).elim, fun h => (h2r h.1).elim⟩

/-- Count of `m < Y` with no carry when doubled. -/
private def T (p Y : ℕ) : ℕ := ((range Y).filter (Sm p)).card

private lemma T_mono (p : ℕ) {Y Y' : ℕ} (h : Y ≤ Y') : T p Y ≤ T p Y' := by
  unfold T
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

private lemma T_mul {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) (Y : ℕ) :
    T p (p * Y) = (p + 1) / 2 * T p Y := by
  have hp2 : 2 ≤ p := by omega
  have hsmall : ((range p).filter (fun r => 2 * r < p)).card = (p + 1) / 2 := by
    have : (range p).filter (fun r => 2 * r < p) = range ((p + 1) / 2) := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  unfold T
  simp only [card_filter]
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [show p * (Y + 1) = p * Y + p by ring, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have : ∀ r ∈ range p, (if Sm p (p * Y + r) then 1 else 0) =
        (if Sm p Y then (if 2 * r < p then 1 else 0) else 0) := by
      intro r hr
      rw [mem_range] at hr
      have hst := Sm_step hp2 Y r hr
      by_cases h1 : Sm p Y <;> by_cases h2 : 2 * r < p <;> simp [hst, h1, h2]
    rw [sum_congr rfl this]
    by_cases h1 : Sm p Y
    · simp only [h1, if_true, mul_one]
      rw [← card_filter]; exact hsmall
    · simp [h1]

private lemma T_pow {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) (k : ℕ) :
    T p (p ^ k) = ((p + 1) / 2) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    unfold T
    rw [show (range 1).filter (Sm p) = {0} by
      ext x; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h, _⟩; omega
      · rintro rfl; exact ⟨by omega, Sm_zero p⟩]
    simp
  | succ k ih =>
    rw [pow_succ, mul_comm, T_mul hp hodd, ih, pow_succ, mul_comm]

private lemma Sm_pow_mul {p : ℕ} (hp : 2 ≤ p) (u : ℕ) : ∀ e : ℕ, Sm p (p ^ e * u) ↔ Sm p u := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show p ^ (e + 1) * u = p * (p ^ e * u) + 0 by ring, Sm_step hp _ 0 (by omega), ih]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private lemma Sm_concat {p : ℕ} (hp : 2 ≤ p) (F : ℕ) (hF : Sm p F) :
    ∀ L R : ℕ, R < p ^ L → Sm p R → Sm p (F * p ^ L + R) := by
  intro L
  induction L with
  | zero =>
    intro R hR _
    have : R = 0 := by simpa using hR
    subst this; simpa using hF
  | succ L ih =>
    intro R hR hSR
    rw [Sm_mod_div hp R] at hSR
    have hRp : R / p < p ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hR; exact hR
    have e : F * p ^ (L + 1) + R = p * (F * p ^ L + R / p) + R % p := by
      have := Nat.div_add_mod R p
      rw [pow_succ]; nlinarith [this]
    rw [e, Sm_step hp _ _ (Nat.mod_lt _ (by omega))]
    exact ⟨hSR.1, ih (R / p) hRp hSR.2⟩

/-- The residue representatives `R j = 1 + p^t + p^(2t) + ... + p^((j-1)t)`. -/
private def Rr (p t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Rr p t j * p ^ t + 1

private lemma Rr_Sm {p t : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t) : ∀ j, Sm p (Rr p t j) := by
  intro j
  induction j with
  | zero => exact Sm_zero p
  | succ j ih =>
    show Sm p (Rr p t j * p ^ t + 1)
    have h1 : 1 < p ^ t := Nat.one_lt_pow (by omega) (by omega)
    have hS1 : Sm p 1 := by
      have := Sm_step (by omega : 2 ≤ p) 0 1 (by omega)
      simp only [mul_zero, zero_add] at this
      exact this.mpr ⟨by omega, Sm_zero p⟩
    exact Sm_concat (by omega) _ ih t 1 h1 hS1

private lemma Rr_lt {p t : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t) : ∀ j, Rr p t j < p ^ (t * j) := by
  intro j
  induction j with
  | zero => simp [Rr]
  | succ j ih =>
    show Rr p t j * p ^ t + 1 < p ^ (t * (j + 1))
    have h1 : 1 < p ^ t := Nat.one_lt_pow (by omega) (by omega)
    rw [show t * (j + 1) = t * j + t by ring, pow_add]
    have : (Rr p t j + 1) * p ^ t ≤ p ^ (t * j) * p ^ t := Nat.mul_le_mul_right _ ih
    nlinarith

private lemma Rr_mod {p t m : ℕ} (hpt : p ^ t ≡ 1 [MOD m]) : ∀ j, Rr p t j ≡ j [MOD m] := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    show Rr p t j * p ^ t + 1 ≡ j + 1 [MOD m]
    have := (ih.mul hpt).add_right 1
    simpa using this

/-- Lower bound on `N` from the block construction. -/
private lemma N_lower {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    {M e m : ℕ} (hM : M = p ^ e * m) (hm : ¬ p ∣ m) (hm0 : 0 < m) (K X : ℕ)
    (hX : p ^ (K + Nat.totient m * m) ≤ m * X) :
    ((p + 1) / 2) ^ K ≤ N p M X + 1 := by
  have hp2 : 2 ≤ p := by omega
  set t := Nat.totient m with ht_def
  have ht : 1 ≤ t := Nat.totient_pos.mpr hm0
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have hpt : p ^ t ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
  set L := t * m with hL
  let j : ℕ → ℕ := fun F => (m - (F * p ^ L) % m) % m
  let u : ℕ → ℕ := fun F => F * p ^ L + Rr p t (j F)
  have hj : ∀ F, j F < m := fun F => Nat.mod_lt _ hm0
  have hRlt : ∀ F, Rr p t (j F) < p ^ L := by
    intro F
    calc Rr p t (j F) < p ^ (t * j F) := Rr_lt hp3 ht _
      _ ≤ p ^ L := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hj F).le)
  have hudvd : ∀ F, m ∣ u F := by
    intro F
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 : Rr p t (j F) % m = j F % m := Rr_mod hpt (j F)
    rw [Nat.mod_eq_of_lt (hj F)] at h1
    show (F * p ^ L + Rr p t (j F)) % m = 0
    rw [Nat.add_mod, h1]
    have ha : (F * p ^ L) % m < m := Nat.mod_lt _ hm0
    by_cases ha0 : (F * p ^ L) % m = 0
    · simp only [j, ha0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
    · have : j F = m - (F * p ^ L) % m := by
        simp only [j]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.add_sub_cancel' ha.le, Nat.mod_self]
  let nF : ℕ → ℕ := fun F => u F / m
  have hnm : ∀ F, nF F * m = u F := fun F => Nat.div_mul_cancel (hudvd F)
  have hudiv : ∀ F, u F / p ^ L = F := by
    intro F
    show (F * p ^ L + Rr p t (j F)) / p ^ L = F
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (hRlt F), zero_add]
  let A := (range (p ^ K)).filter (fun F => Sm p F ∧ F ≠ 0)
  have hA : ((p + 1) / 2) ^ K ≤ A.card + 1 := by
    rw [← T_pow hp3 hodd K]
    unfold T
    calc ((range (p ^ K)).filter (Sm p)).card ≤ (insert 0 A).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter, mem_range] at hx
          by_cases hx0 : x = 0
          · rw [hx0]; exact mem_insert_self 0 A
          · exact mem_insert_of_mem (by simp only [A, mem_filter, mem_range]; exact ⟨hx.1, hx.2, hx0⟩)
      _ ≤ A.card + 1 := card_insert_le _ _
  have hmap : ∀ F ∈ A, nF F ∈ (Ico 1 X).filter
      (fun n => ¬ p ∣ Nat.choose (2 * (n * M)) (n * M)) := by
    intro F hF
    simp only [A, mem_filter, mem_range] at hF
    obtain ⟨hFK, hSF, hF0⟩ := hF
    have hu_lt : u F < p ^ (K + L) := by
      show F * p ^ L + Rr p t (j F) < p ^ (K + L)
      have := hRlt F
      rw [pow_add]
      have : (F + 1) * p ^ L ≤ p ^ K * p ^ L := Nat.mul_le_mul_right _ hFK
      nlinarith
    have hu_pos : 0 < u F := by
      show 0 < F * p ^ L + Rr p t (j F)
      have : 0 < p ^ L := by positivity
      have : 0 < F * p ^ L := Nat.mul_pos (Nat.pos_of_ne_zero hF0) this
      omega
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos (nF F) with h | h
      · have := hnm F; rw [h, zero_mul] at this; omega
      · exact h
    · have h1 := hnm F
      have h2 : nF F * m < X * m := by rw [h1]; rw [mul_comm X]; exact lt_of_lt_of_le hu_lt hX
      exact Nat.lt_of_mul_lt_mul_right h2
    · rw [crit hp, hM, show nF F * (p ^ e * m) = p ^ e * (nF F * m) by ring, hnm F,
        Sm_pow_mul hp2]
      exact Sm_concat hp2 F hSF L _ (hRlt F) (Rr_Sm hp3 ht _)
  have hinj : Set.InjOn nF A := by
    intro F₁ _ F₂ _ h
    have h' : u F₁ = u F₂ := by rw [← hnm F₁, ← hnm F₂, h]
    rw [← hudiv F₁, ← hudiv F₂, h']
  have := card_le_card_of_injOn nF hmap hinj
  unfold N
  omega

/-- Upper bound on `N` by digit counting. -/
private lemma N_upper {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1) {M : ℕ}
    (hM : 0 < M) (X k : ℕ) (hk : M * X ≤ p ^ k) : N p M X ≤ ((p + 1) / 2) ^ k := by
  rw [← T_pow hp3 hodd k]
  calc N p M X ≤ T p (M * X) := by
        unfold N T
        apply card_le_card_of_injOn (fun n => n * M)
        · intro n hn
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hn
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
          refine ⟨?_, (crit hp _).mp hn.2⟩
          rw [mul_comm M X]
          exact Nat.mul_lt_mul_of_pos_right hn.1.2 hM
        · intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_right hM h
    _ ≤ T p (p ^ k) := T_mono p hk

private lemma rpow_pow_eq {p : ℕ} (hp : 1 < p) (j : ℕ) :
    ((p : ℝ) ^ j) ^ θ p = (((p : ℝ) + 1) / 2) ^ j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  have hh : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
  unfold θ
  rw [show Real.log p * (j * (Real.log (((p : ℝ) + 1) / 2) / Real.log p)) =
      j * Real.log (((p : ℝ) + 1) / 2) by field_simp]
  rw [Real.exp_nat_mul, Real.exp_log hh]

private lemma theta_pos_lt {p : ℕ} (hp3 : 3 ≤ p) : 0 < θ p ∧ θ p < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hh1 : (1 : ℝ) < ((p : ℝ) + 1) / 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hhp : ((p : ℝ) + 1) / 2 < p := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  unfold θ
  constructor
  · exact div_pos (Real.log_pos hh1) hlogp
  · rw [div_lt_one hlogp]
    exact Real.log_lt_log (by linarith) hhp

private lemma cast_half {p : ℕ} (hodd : p % 2 = 1) : (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega]
  push_cast; ring

private lemma part2 (p M : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c₁ * (X : ℝ) ^ θ p ≤ (N p M X : ℝ) ∧ (N p M X : ℝ) ≤ c₂ * (X : ℝ) ^ θ p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact (hp2 h).elim
    · exact h
  have hp1 : 1 < p := by omega
  obtain ⟨th0, _⟩ := theta_pos_lt hp3
  set h : ℝ := ((p : ℝ) + 1) / 2 with hh_def
  have hh2 : (2 : ℝ) ≤ h := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [hh_def]; linarith
  have hhpos : 0 < h := by linarith
  obtain ⟨e, m, hm, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' p (by omega)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hMe; omega
    · exact h0
  set L := Nat.totient m * m with hL
  refine ⟨1 / (2 * h ^ (L + 1)), h * (M : ℝ) ^ θ p, by positivity, by positivity,
    p ^ (L + 2), fun X hX => ⟨?_, ?_⟩⟩
  · -- lower bound
    have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
    have hmX : p ^ (L + 2) ≤ m * X := le_trans hX (Nat.le_mul_of_pos_left X hm0)
    set K0 := Nat.log p (m * X) with hK0
    have hK0L : L + 2 ≤ K0 := Nat.le_log_of_pow_le hp1 hmX
    have hpow : p ^ ((K0 - L) + L) ≤ m * X := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.pow_log_le_self p (by positivity)
    have hlow := N_lower hp hp3 hodd hMe hm hm0 (K0 - L) X hpow
    have hlowR : h ^ (K0 - L) ≤ (N p M X : ℝ) + 1 := by
      rw [hh_def, ← cast_half hodd]; exact_mod_cast hlow
    have hlt : m * X < p ^ (K0 + 1) := Nat.lt_pow_succ_log_self hp1 _
    have hXθ : (X : ℝ) ^ θ p ≤ h ^ (K0 + 1) := by
      rw [← rpow_pow_eq hp1]
      apply Real.rpow_le_rpow (by positivity) _ th0.le
      have : (X : ℝ) ≤ m * X := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [(Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
      have h2 : ((m * X : ℕ) : ℝ) < ((p ^ (K0 + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h2
      linarith
    have hsplit : h ^ (K0 + 1) = h ^ (K0 - L) * h ^ (L + 1) := by
      rw [← pow_add]; congr 1; omega
    have hKge : (2 : ℝ) ≤ h ^ (K0 - L) := by
      calc (2 : ℝ) ≤ h := hh2
        _ = h ^ 1 := (pow_one h).symm
        _ ≤ h ^ (K0 - L) := pow_le_pow_right₀ (by linarith) (by omega)
    have hpL : 0 < h ^ (L + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    rw [hsplit] at hXθ
    nlinarith
  · -- upper bound
    have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
    set k0 := Nat.log p (M * X) with hk0
    have hup := N_upper hp hp3 hodd hM X (k0 + 1) (Nat.lt_pow_succ_log_self hp1 _).le
    have hupR : (N p M X : ℝ) ≤ h ^ (k0 + 1) := by
      rw [hh_def, ← cast_half hodd]; exact_mod_cast hup
    have hle : ((p : ℝ) ^ k0) ≤ (M : ℝ) * X := by
      have := Nat.pow_log_le_self p (show M * X ≠ 0 by positivity)
      exact_mod_cast this
    have h1 : h ^ k0 ≤ ((M : ℝ) * X) ^ θ p := by
      rw [← rpow_pow_eq hp1]
      exact Real.rpow_le_rpow (by positivity) hle th0.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    calc (N p M X : ℝ) ≤ h ^ (k0 + 1) := hupR
      _ = h * h ^ k0 := by rw [pow_succ, mul_comm]
      _ ≤ h * ((M : ℝ) ^ θ p * (X : ℝ) ^ θ p) := by gcongr
      _ = h * (M : ℝ) ^ θ p * (X : ℝ) ^ θ p := by ring

private lemma part1 (M X : ℕ) (hM : 0 < M) : N 2 M X = 0 := by
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  intro n hn
  simp only [mem_Ico] at hn
  rw [not_not, ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.two_dvd_centralBinom_of_one_le (Nat.mul_pos (by omega) hM)

private lemma part4 (p M X : ℕ) : Ndvd p M X + N p M X = X - 1 := by
  unfold Ndvd N
  rw [card_filter_add_card_filter_not, Nat.card_Ico]

theorem proof : type_of% @OMA.S_mo_419459_c2.main :=
  ⟨part1, part2, fun p hp hp2 => theta_pos_lt (by have := hp.two_le; omega), part4⟩

end OMA.S_mo_419459_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_419459_c2.main := OMA.S_mo_419459_c2_Proof.proof
