import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1
-- Credit: @Qwert-ly

/-! Upper sieve Bonferroni bound via CRT and factorial moments. -/

noncomputable section
open Classical Finset Real

namespace Bonf

def primes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

def base (n : ℕ) := (range (n + 1)).filter Nat.Prime

def period (P : Finset ℕ) := ∏ p ∈ P, p

def u (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

def mass (P : Finset ℕ) := ∏ p ∈ P, u p

def dens (P : Finset ℕ) := ∏ p ∈ P, (1 + u p)

lemma base_mem {p n : ℕ} : p ∈ base n ↔ p ≤ n ∧ p.Prime := by
  simp [base]

lemma base_primes (n : ℕ) : primes (base n) :=
  fun _ h => (base_mem.mp h).2

lemma period_base (n : ℕ) : period (base n) = primorial n := by
  rfl

lemma per_pos {P : Finset ℕ} (h : primes P) : 0 < period P :=
  prod_pos fun p hp => (h p hp).pos

lemma u_bounds {p : ℕ} (h : p.Prime) : 0 < u p ∧ u p ≤ 1 := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
  unfold u
  exact ⟨one_div_pos.mpr (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma u_id {p : ℕ} (h : p.Prime) : (1 + u p) / p = u p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
  have h₁ : (p : ℝ) ≠ 0 := by linarith
  have h₂ : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold u
  field_simp
  ring

lemma mass_pos {P : Finset ℕ} (h : primes P) : 0 < mass P :=
  prod_pos fun p hp => (u_bounds (h p hp)).1

lemma dens_pos {P : Finset ℕ} (h : primes P) : 0 < dens P :=
  prod_pos fun p hp => by have := (u_bounds (h p hp)).1; positivity

lemma sub_primes {S P : Finset ℕ} (h : primes P) (hs : S ⊆ P) : primes S :=
  fun p hp => h p (hs hp)

lemma new_coprime {P : Finset ℕ} (h : primes P) {p : ℕ} (hp : p.Prime)
    (hn : p ∉ P) : p.Coprime (period P) := by
  unfold period
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [prod_insert hq, Nat.coprime_mul_iff_right]
    simp only [mem_insert, not_or] at hn
    refine ⟨hp.coprime_iff_not_dvd.mpr ?_, ih (fun r hr => h r (mem_insert.mpr (Or.inr hr))) hn.2⟩
    intro hd
    rcases (Nat.dvd_prime (h q (mem_insert_self ..))).mp hd with he | he
    · exact hp.ne_one he
    · exact hn.1 he

lemma phi_eq {P : Finset ℕ} (h : primes P) :
    (Nat.totient (period P) : ℝ) * dens P = period P := by
  induction P using Finset.induction_on with
  | empty => simp [period, dens]
  | @insert p S hn ih =>
    have hp := h p (mem_insert_self ..)
    have hs : primes S := fun r hr => h r (mem_insert.mpr (Or.inr hr))
    have he : period (insert p S) = p * period S := prod_insert hn
    have hd : dens (insert p S) = (1 + u p) * dens S := prod_insert hn
    rw [he, hd, Nat.totient_mul (new_coprime hs hp hn), Nat.totient_prime hp,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p from hp.pos), Nat.cast_one]
    have ha : ((p : ℝ) - 1) * (1 + u p) = p := by
      have h₂ : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
      unfold u
      field_simp
      ring
    calc
      _ = ((p : ℝ) - 1) * (1 + u p) * ((Nat.totient (period S) : ℝ) * dens S) := by ring
      _ = _ := by rw [ha, ih hs]

-- Counting a residue class in a translated interval.
def hit (p b : ℕ) : ℝ := if p ∣ b then 1 else 0

lemma count_hit (a w d : ℕ) (hd : 0 < d) :
    (∑ j ∈ range w, hit d (a + j + 1)) =
      (((a + w) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih, Nat.add_succ]
    let b := a + w
    have h₁ := Nat.mod_add_div b d
    have h₂ := Nat.mod_add_div (b + 1) d
    have h₃ := Nat.mod_lt b hd
    have h₄ := Nat.mod_lt (b + 1) hd
    have hl : b / d ≤ (b + 1) / d := Nat.div_le_div_right (by omega)
    change ((b / d : ℕ) : ℝ) - _ + hit d (b + 1) = (((b + 1) / d : ℕ) : ℝ) - _
    by_cases he : d ∣ b + 1
    · have hz := Nat.mod_eq_zero_of_dvd he
      have heq : (b + 1) / d = b / d + 1 := by
        apply Nat.eq_of_mul_eq_mul_left hd
        rw [mul_add, mul_one]
        have hh : b / d < (b + 1) / d := by
          by_contra! hh
          have := Nat.mul_le_mul_left d hh
          omega
        have := Nat.mul_le_mul_left d (show b / d + 1 ≤ (b + 1) / d from hh)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      rw [hit, if_pos he, heq, Nat.cast_add, Nat.cast_one]
      ring
    · have hz : (b + 1) % d ≠ 0 := fun heq => he (Nat.dvd_of_mod_eq_zero heq)
      have heq : (b + 1) / d = b / d := by
        by_contra hh
        have := Nat.mul_le_mul_left d (show b / d + 1 ≤ (b + 1) / d by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      rw [hit, if_neg he, heq, add_zero]

lemma div_bounds (a d : ℕ) (hd : 0 < d) :
    (((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d) ∧
    (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd', div_le_iff₀ hd']
  constructor
  · exact_mod_cast Nat.div_mul_le_self a d
  · have hm := Nat.mod_add_div a d
    have ht := Nat.mod_lt a hd
    exact_mod_cast (show a ≤ (a / d + 1) * d by rw [mul_comm, Nat.mul_add, Nat.mul_one]; omega)

lemma count_err (a w d : ℕ) (hd : 0 < d) :
    |(∑ j ∈ range w, hit d (a + j + 1)) - (w : ℝ) / d| ≤ 1 := by
  rw [count_hit a w d hd]
  obtain ⟨h₁,h₂⟩ := div_bounds a d hd
  obtain ⟨h₃,h₄⟩ := div_bounds (a+w) d hd
  rw [Nat.cast_add, add_div] at h₃ h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma log_per {S : Finset ℕ} (hs : primes S) :
    log (period S) = ∑ p ∈ S, log p := by
  unfold period
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (hs p hp).ne_zero

lemma per_dvd {S : Finset ℕ} (hs : primes S) {n : ℕ} (hn : ∀ p ∈ S, p ∣ n) :
    period S ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert p S hn' ih =>
    have ht : primes S := fun r hr => hs r (mem_insert.mpr (Or.inr hr))
    rw [show period (insert p S) = p * period S from prod_insert hn']
    exact (new_coprime ht (hs p (mem_insert_self ..)) hn').mul_dvd_of_dvd_of_dvd
      (hn p (mem_insert_self ..)) (ih ht fun r hr => hn r (mem_insert.mpr (Or.inr hr)))

lemma log_prime_sum (P : Finset ℕ) (h : primes P) (w : ℕ) (hw : 0 < w)
    (hb : ∀ p ∈ P, p ≤ w) :
    (∑ p ∈ P, log p / p) ≤ 2 * log w := by
  have aux (j : ℕ) (hj : j ∈ range w) :
      (∑ p ∈ P, log p * hit p (0 + j + 1)) ≤ log w := by
    let S := P.filter fun p => p ∣ j + 1
    have hs := sub_primes h (filter_subset (fun p => p ∣ j + 1) P)
    have he : period S ∣ j + 1 := per_dvd hs fun p hp => (mem_filter.mp hp).2
    have hl : period S ≤ w :=
      (Nat.le_of_dvd (Nat.succ_pos j) he).trans (mem_range.mp hj)
    have ht := Real.log_le_log (by exact_mod_cast per_pos hs : 0 < (period S : ℝ))
      (by exact_mod_cast hl : (period S : ℝ) ≤ w)
    rw [log_per hs] at ht
    simpa only [hit, zero_add, mul_ite, mul_one, mul_zero, sum_filter] using ht
  have ha := sum_le_sum aux
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul] at ha
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  apply le_of_mul_le_mul_left _ hw'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * (∑ j ∈ range w, log p * hit p (0 + j + 1)) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_sum, count_hit 0 w p (h p hp).pos, zero_add, Nat.zero_div,
        Nat.cast_zero, sub_zero]
      have h₁ : (1 : ℝ) ≤ ((w / p : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ w / p from Nat.div_pos (hb p hp) (h p hp).pos)
      have h₂ := (div_bounds w p (h p hp).pos).2
      have h₃ : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from (h p hp).pos))
      calc
        _ = ((w : ℝ) / p) * log p := by ring
        _ ≤ (2 * ((w / p : ℕ) : ℝ)) * log p :=
          mul_le_mul_of_nonneg_right (by linarith) h₃
        _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; linarith

-- A finite product with a marked prime gives the first logarithmic moment.
lemma power_split (P : Finset ℕ) (p : ℕ) (hn : p ∉ P) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (insert p P).powerset, f S) =
      (∑ S ∈ P.powerset, f S) + ∑ S ∈ P.powerset, f (insert p S) := by
  have hno (S : Finset ℕ) (hs : S ∈ P.powerset) : p ∉ S :=
    fun he => hn (mem_powerset.mp hs he)
  have he : (insert p P).powerset = P.powerset ∪ P.powerset.image (insert p) := by
    ext S
    rw [mem_union, mem_image, mem_powerset, mem_powerset]
    constructor
    · intro hs
      by_cases hp : p ∈ S
      · refine Or.inr ⟨S.erase p, mem_powerset.mpr ?_, insert_erase hp⟩
        intro r hr
        exact (mem_insert.mp (hs (mem_erase.mp hr).2)).resolve_left (mem_erase.mp hr).1
      · left
        intro r hr
        exact (mem_insert.mp (hs hr)).resolve_left (fun e => hp (e ▸ hr))
    · rintro (hs | ⟨T, ht, rfl⟩)
      · exact fun r hr => mem_insert.mpr (Or.inr (hs hr))
      · intro r hr
        rcases mem_insert.mp hr with hr | hr
        · exact mem_insert.mpr (Or.inl hr)
        · exact mem_insert.mpr (Or.inr (mem_powerset.mp ht hr))
  have hi : Set.InjOn (fun S : Finset ℕ => insert p S) (P.powerset : Set (Finset ℕ)) := by
    intro S hs T ht heq
    simpa [hno S hs, hno T ht] using congrArg (fun A : Finset ℕ => A.erase p) heq
  have hd : Disjoint P.powerset (P.powerset.image (insert p)) := by
    rw [disjoint_left]
    intro S hs ht
    obtain ⟨T, _, rfl⟩ := mem_image.mp ht
    exact hno _ hs (mem_insert_self ..)
  rw [he, sum_union hd, sum_image hi]

lemma weights (P : Finset ℕ) (h : primes P) :
    (∑ S ∈ P.powerset, mass S) = dens P ∧
    (∑ S ∈ P.powerset, mass S * log (period S)) =
      dens P * ∑ p ∈ P, log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [mass, period, dens]
  | @insert p P hn ih =>
    have hp := h p (mem_insert_self ..)
    have ht : primes P := fun r hr => h r (mem_insert.mpr (Or.inr hr))
    obtain ⟨ha, hb⟩ := ih ht
    have hd : dens (insert p P) = (1 + u p) * dens P := prod_insert hn
    have hno (S : Finset ℕ) (hs : S ∈ P.powerset) : p ∉ S :=
      fun he => hn (mem_powerset.mp hs he)
    have hm (S : Finset ℕ) (hs : S ∈ P.powerset) :
        mass (insert p S) = u p * mass S := prod_insert (hno S hs)
    constructor
    · rw [power_split P p hn, sum_congr rfl hm, ← mul_sum, ha, hd]
      ring
    · have hf (S : Finset ℕ) (hs : S ∈ P.powerset) :
          mass (insert p S) * log (period (insert p S)) =
            u p * log p * mass S + u p * (mass S * log (period S)) := by
        have hs' := sub_primes ht (mem_powerset.mp hs)
        rw [hm S hs, show period (insert p S) = p * period S from prod_insert (hno S hs),
          Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)
            (by exact_mod_cast (per_pos hs').ne' : (period S : ℝ) ≠ 0)]
        ring
      rw [power_split P p hn, sum_congr rfl hf, sum_add_distrib, ← mul_sum, ← mul_sum,
        ha, hb, hd, sum_insert hn]
      have hu := u_id hp
      linear_combination -dens P * log p * hu

lemma log_dens (P : Finset ℕ) (h : primes P) :
    log (dens P) ≤ ∑ p ∈ P, u p := by
  have hp (p : ℕ) (ha : p ∈ P) : 0 < 1 + u p := by
    have := (u_bounds (h p ha)).1
    positivity
  unfold dens
  rw [Real.log_prod]
  · exact sum_le_sum fun p ha => by linarith [Real.log_le_sub_one_of_pos (hp p ha)]
  · exact fun p ha => (hp p ha).ne'

lemma u_le {p : ℕ} (h : p.Prime) : u p ≤ 2 / p := by
  rw [← u_id h]
  exact div_le_div_of_nonneg_right (by linarith [(u_bounds h).2]) (by positivity)

def small (P : Finset ℕ) (w : ℕ) :=
  P.powerset.filter fun S => (period S : ℝ) ^ 4 * dens P ≤ w

def gain (P : Finset ℕ) (w : ℕ) := ∑ S ∈ small P w, mass S

lemma gain_large (P : Finset ℕ) (h : primes P) (w : ℕ) (hw : 2 ≤ w)
    (hb : ∀ p ∈ P, 32 * log p ≤ log w) :
    dens P ≤ 2 * gain P w := by
  have hl : 0 < log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hs : (∑ p ∈ P, log p / p) ≤ log w / 16 := by
    by_cases he : P.Nonempty
    · let m := P.max' he
      have hm : m ∈ P := max'_mem _ _
      have ha := log_prime_sum P h m (h m hm).pos (fun p hp => le_max' P p hp)
      linarith [hb m hm]
    · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  have hd : log (dens P) ≤ log w / 2 := by
    refine (log_dens P h).trans ?_
    calc
      _ ≤ ∑ p ∈ P, 4 * (log p / p) := by
        refine sum_le_sum fun p hp => (u_le (h p hp)).trans ?_
        rw [← mul_div_assoc]
        have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (h p hp).two_le : (2 : ℝ) ≤ p)
        exact div_le_div_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by positivity)
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hsum : (∑ S ∈ P.powerset, mass S * log w) ≤
      ∑ S ∈ P.powerset, ((if (period S : ℝ) ^ 4 * dens P ≤ w then mass S else 0) * log w +
        8 * (mass S * log (period S))) := by
    apply sum_le_sum
    intro S hS
    have ht := sub_primes h (mem_powerset.mp hS)
    have hm := mass_pos ht
    have hn := Real.log_nonneg (by exact_mod_cast (show 1 ≤ period S from per_pos ht) : (1 : ℝ) ≤ period S)
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hn'
      have he := Real.log_le_log (by exact_mod_cast (show 0 < w by omega) : (0 : ℝ) < w)
        (le_of_not_ge hn')
      have hv : 0 < (period S : ℝ) := by exact_mod_cast per_pos ht
      rw [Real.log_mul (by positivity : (period S : ℝ)^4 ≠ 0) (dens_pos h).ne', Real.log_pow] at he
      norm_num at he
      have hh : log w ≤ 8 * log (period S) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh hm.le]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, (weights P h).1,
    (weights P h).2, ← sum_filter] at hsum
  change dens P * log w ≤ gain P w * log w + _ at hsum
  apply le_of_mul_le_mul_right _ hl
  linarith only [hsum, mul_le_mul_of_nonneg_left hs (dens_pos h).le]

-- A product of two-valued local functions. The error is uniform in the shift.
def corr (a w d : ℕ) (P : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range w, hit d (a + j + 1) * ∏ p ∈ P, f p (a + j + 1)

lemma corr_bound (a w : ℕ) (P : Finset ℕ) (h : primes P)
    (f : ℕ → ℕ → ℝ) (m c : ℕ → ℝ)
    (hf : ∀ p ∈ P, ∃ A B : ℝ, (∀ b, f p b = A + B * hit p b) ∧
      m p = A + B / p ∧ |A| + |B| ≤ c p)
    (d : ℕ) (hd : 0 < d) (hc : ∀ p ∈ P, p.Coprime d) :
    |corr a w d P f - (w : ℝ) / d * ∏ p ∈ P, m p| ≤ ∏ p ∈ P, c p := by
  revert d
  induction P using Finset.induction_on with
  | empty =>
    intro d hd _
    simpa [corr] using count_err a w d hd
  | @insert p P hn ih =>
    intro d hd hc
    have hp := h p (mem_insert_self ..)
    have ht : primes P := fun q hq => h q (mem_insert.mpr (Or.inr hq))
    have ht' : ∀ q ∈ P, ∃ A B : ℝ, (∀ b, f q b = A + B * hit q b) ∧
        m q = A + B / q ∧ |A| + |B| ≤ c q :=
      fun q hq => hf q (mem_insert.mpr (Or.inr hq))
    obtain ⟨A,B,hf',hm,hab⟩ := hf p (mem_insert_self ..)
    have hcd : ∀ q ∈ P, q.Coprime d := fun q hq => hc q (mem_insert.mpr (Or.inr hq))
    have hcp := hc p (mem_insert_self ..)
    have h₁ := ih ht ht' d hd hcd
    have h₂ := ih ht ht' (p*d) (Nat.mul_pos hp.pos hd) (by
      intro q hq
      rw [Nat.coprime_mul_iff_right]
      refine ⟨(ht q hq).coprime_iff_not_dvd.mpr ?_, hcd q hq⟩
      intro he
      rcases (Nat.dvd_prime hp).mp he with he | he
      · exact (ht q hq).ne_one he
      · exact hn (he ▸ hq))
    have hhit (b : ℕ) : hit (p*d) b = hit p b * hit d b := by
      have he : p*d ∣ b ↔ p ∣ b ∧ d ∣ b :=
        ⟨fun hb => ⟨(dvd_mul_right p d).trans hb, (dvd_mul_left d p).trans hb⟩,
          fun hb => hcp.mul_dvd_of_dvd_of_dvd hb.1 hb.2⟩
      by_cases hpb : p ∣ b <;> simp [hit, he, hpb]
    have he : corr a w d (insert p P) f =
        A * corr a w d P f + B * corr a w (p*d) P f := by
      unfold corr
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [prod_insert hn, hf', hhit]
      ring
    let M := ∏ q ∈ P, m q
    let E := ∏ q ∈ P, c q
    have he' : corr a w d (insert p P) f - (w : ℝ) / d * (∏ q ∈ insert p P, m q) =
        A * (corr a w d P f - (w : ℝ) / d * M) +
        B * (corr a w (p*d) P f - (w : ℝ) / (↑(p*d : ℕ)) * M) := by
      rw [he, prod_insert hn, hm, Nat.cast_mul]
      unfold M
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he', prod_insert hn]
    have hE : 0 ≤ E := (abs_nonneg _).trans h₁
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |A| * E + |B| * E :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab hE

def factor (S : Finset ℕ) (p b : ℕ) : ℝ :=
  if p ∈ S then (if p ∣ b then -1 else u p) else 1

def fee (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then (p : ℝ)^2 * u p else 1

def avg (S T : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then (if p ∈ T then u p else 0) else (if p ∈ T then 0 else 1)

lemma local_est (S T : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ A B : ℝ, (∀ b, factor S p b * factor T p b = A + B * hit p b) ∧
      avg S T p = A + B / p ∧ |A| + |B| ≤ fee S p * fee T p := by
  obtain ⟨hu,hv⟩ := u_bounds hp
  have he := u_id hp
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hk : 1 + 2 * u p ≤ (p : ℝ)^2 * u p := by
    have ha := (div_eq_iff (by linarith : (p : ℝ) ≠ 0)).mp he
    nlinarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (p : ℝ) * u p)]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T
  · refine ⟨u p ^ 2, 1 - u p ^ 2, ?_, ?_, ?_⟩
    · intro b
      by_cases h : p ∣ b <;> simp [factor, hit, hs, ht, h]
      ring
    · simp only [avg, hs, ht, if_true]
      linear_combination (u p - 1) * he
    · simp only [fee, hs, ht, if_true, abs_of_nonneg (sq_nonneg (u p)),
        abs_of_nonneg (show 0 ≤ 1 - u p ^ 2 by nlinarith)]
      nlinarith [one_le_mul_of_one_le_of_one_le (show 1 ≤ (p : ℝ)^2 * u p by linarith)
        (show 1 ≤ (p : ℝ)^2 * u p by linarith)]
  · refine ⟨u p, -(1 + u p), ?_, ?_, ?_⟩
    · intro b
      by_cases h : p ∣ b <;> simp [factor, hit, hs, ht, h]
    · simp only [avg, hs, ht, if_true, if_false, neg_div, he, add_neg_cancel]
    · simp only [fee, hs, ht, if_true, if_false, mul_one, abs_neg,
        abs_of_pos hu, abs_of_pos (show 0 < 1 + u p by positivity)]
      linarith
  · refine ⟨u p, -(1 + u p), ?_, ?_, ?_⟩
    · intro b
      by_cases h : p ∣ b <;> simp [factor, hit, hs, ht, h]
    · simp only [avg, hs, ht, if_true, if_false, neg_div, he, add_neg_cancel]
    · simp only [fee, hs, ht, if_true, if_false, one_mul, abs_neg,
        abs_of_pos hu, abs_of_pos (show 0 < 1 + u p by positivity)]
      linarith
  · exact ⟨1, 0, by simp [factor, hs, ht], by simp [avg, hs, ht], by simp [fee, hs, ht]⟩

lemma restrict_prod {S P : Finset ℕ} (hs : S ⊆ P) (f : ℕ → ℝ) :
    (∏ p ∈ P, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
  rw [← prod_filter, show P.filter (· ∈ S) = S by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨hs hp, hp⟩⟩]

lemma prod_avg {P S T : Finset ℕ} (hs : S ⊆ P) (ht : T ⊆ P) :
    (∏ p ∈ P, avg S T p) = if S = T then mass S else 0 := by
  split
  · subst T
    unfold mass
    rw [← restrict_prod hs u]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p ∈ S <;> simp [avg, hp]
  · rename_i hne
    by_contra hn
    apply hne
    ext p
    constructor
    · intro hp
      by_contra hq
      exact hn (prod_eq_zero (hs hp) (by simp [avg, hp, hq]))
    · intro hp
      by_contra hq
      exact hn (prod_eq_zero (ht hp) (by simp [avg, hp, hq]))

lemma prod_fee {P S : Finset ℕ} (hs : S ⊆ P) :
    (∏ p ∈ P, fee S p) = (period S : ℝ)^2 * mass S := by
  unfold fee
  rw [restrict_prod hs]
  simp only [sq, prod_mul_distrib, mass, period, Nat.cast_prod]

def term (P S : Finset ℕ) (b : ℕ) := ∏ p ∈ P, factor S p b

lemma pair_bound (a w : ℕ) (P : Finset ℕ) (h : primes P)
    (S T : Finset ℕ) (hs : S ∈ small P w) (ht : T ∈ small P w) :
    (∑ j ∈ range w, term P S (a+j+1) * term P T (a+j+1)) ≤
      (w : ℝ) * (if S = T then mass S else 0) + ((w : ℝ) / dens P) * (mass S * mass T) := by
  obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
  obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht
  have hS := mem_powerset.mp hs₁
  have hT := mem_powerset.mp ht₁
  have he := corr_bound a w P h (fun p b => factor S p b * factor T p b)
    (avg S T) (fun p => fee S p * fee T p) (fun p hp => local_est S T p (h p hp))
    1 (by decide) (by simp)
  rw [prod_mul_distrib, prod_fee hS, prod_fee hT, prod_avg hS hT] at he
  simp only [corr, hit, one_dvd, if_true, one_mul, Nat.cast_one, div_one,
    prod_mul_distrib] at he
  have hv : (period S : ℝ)^2 * (period T : ℝ)^2 ≤ (w : ℝ) / dens P := by
    have h₁ := (le_div_iff₀ (dens_pos h)).mpr hs₂
    have h₂ := (le_div_iff₀ (dens_pos h)).mpr ht₂
    linarith only [h₁, h₂, sq_nonneg ((period S : ℝ)^2 - (period T : ℝ)^2)]
  have hh := mul_le_mul_of_nonneg_right hv
    (mul_pos (mass_pos (sub_primes h hS)) (mass_pos (sub_primes h hT))).le
  unfold term
  linarith only [(abs_le.mp he).2, hh]

def live (w q a : ℕ) := (range w).filter fun j => q.Coprime (a+j+1)

lemma prime_ok {P : Finset ℕ} {p b : ℕ} (h : primes P) (hp : p ∈ P)
    (hb : (period P).Coprime b) : ¬p ∣ b := by
  intro hd
  have hv : p ∣ period P := dvd_prod_of_mem (fun x : ℕ => x) hp
  have he : p ∣ 1 := by
    rw [← show Nat.gcd (period P) b = 1 from hb]
    exact Nat.dvd_gcd hv hd
  exact (h p hp).ne_one (Nat.eq_one_of_dvd_one he)

lemma moment_square (a w : ℕ) (P : Finset ℕ) (h : primes P) :
    (∑ j ∈ range w, (∑ S ∈ small P w, term P S (a+j+1))^2) ≤
      (w : ℝ) * gain P w + ((w : ℝ) / dens P) * (gain P w * gain P w) := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  unfold gain
  rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ T ∈ small P w, ((w : ℝ) * (if S = T then mass S else 0) +
          ((w : ℝ) / dens P) * (mass S * mass T)) :=
      sum_le_sum fun T ht => pair_bound a w P h S T hs ht
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      simp [hs]

lemma initial_sieve (a w : ℕ) (P : Finset ℕ) (h : primes P) (hw : 2 ≤ w)
    (hb : ∀ p ∈ P, 32 * log p ≤ log w) :
    ((live w (period P) a).card : ℝ) * dens P ≤ 4 * w := by
  have hg := gain_large P h w hw hb
  have hd := dens_pos h
  have hg₁ : gain P w ≤ dens P := by
    rw [← (weights P h).1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun S hs _ => (mass_pos (sub_primes h (mem_powerset.mp hs))).le
  have hl : ((live w (period P) a).card : ℝ) * gain P w ^ 2 ≤
      (w : ℝ) * gain P w + ((w : ℝ) / dens P) * (gain P w * gain P w) := by
    refine le_trans ?_ (moment_square a w P h)
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show live w (period P) a ⊆ range w from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun j hj => le_of_eq ?_
    congr 1
    unfold gain
    refine sum_congr rfl fun S hs => ?_
    have hs' := mem_powerset.mp (mem_filter.mp hs).1
    symm
    unfold term mass
    rw [← restrict_prod hs' u]
    refine prod_congr rfl fun p hp => ?_
    simp only [factor, if_neg (prime_ok h hp (mem_filter.mp hj).2)]
  have hp : 0 < gain P w := by linarith
  have he := mul_le_mul_of_nonneg_left hg
    (Nat.cast_nonneg (α := ℝ) (live w (period P) a).card)
  apply le_of_mul_le_mul_right _ hp
  have hx : (w : ℝ) / dens P * (gain P w * gain P w) ≤ w * gain P w := by
    rw [← mul_assoc]
    have ht : (w : ℝ) / dens P * gain P w ≤ w := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left hg₁ (by positivity)
    exact mul_le_mul_of_nonneg_right ht hp.le
  linarith only [mul_le_mul_of_nonneg_right he hp.le, hl, hx]

def K := 4 * exp 128

lemma Kpos : 0 < K := by unfold K; positivity

lemma sieve (a w : ℕ) (P : Finset ℕ) (h : primes P) (hw : 2 ≤ w)
    (hb : ∀ p ∈ P, p ≤ w) :
    ((live w (period P) a).card : ℝ) * dens P ≤ K * w := by
  let S : Finset ℕ := P.filter fun p => 32 * log p ≤ log w
  have hs : S ⊆ P := fun _ hp => (mem_filter.mp hp).1
  have ht := sub_primes h hs
  have hh := initial_sieve a w S ht hw (fun p hp => (mem_filter.mp hp).2)
  have hq : period S ∣ period P := per_dvd ht (fun p hp => dvd_prod_of_mem (fun x : ℕ => x) (hs hp))
  have hsub : live w (period P) a ⊆ live w (period S) a := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, he.of_dvd_left hq⟩
  have hv : primes (P \ S) := sub_primes h (fun _ hp => (mem_sdiff.mp hp).1)
  have hl : 0 < log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hd : dens (P \ S) ≤ exp 128 := by
    apply (Real.log_le_iff_le_exp (dens_pos hv)).mp
    refine (log_dens _ hv).trans ?_
    apply le_of_mul_le_mul_right _ hl
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ P \ S, 64 * (log p / p) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨ha,hb'⟩ := mem_sdiff.mp hp
        have he : log w ≤ 32 * log p :=
          le_of_not_ge (fun hh' => hb' (mem_filter.mpr ⟨ha,hh'⟩))
        calc
          _ ≤ 2 / (p : ℝ) * (32 * log p) :=
            mul_le_mul (u_le (h p ha)) he hl.le (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [log_prime_sum _ hv w (by omega) (fun p hp => hb p (mem_sdiff.mp hp).1)]
  have hcard : ((live w (period P) a).card : ℝ) ≤ (live w (period S) a).card :=
    by exact_mod_cast card_le_card hsub
  have he : dens (P \ S) * dens S = dens P := prod_sdiff hs
  rw [← he, mul_left_comm, ← mul_assoc]
  unfold K
  nlinarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hcard (dens_pos ht).le).trans hh) (dens_pos hv).le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * (w : ℝ) by positivity)]

-- A lower bound for the full cutoff by removing one prime from a harmonic sum.
def harmonicPart (t q : ℕ) :=
  ∑ j ∈ (range t).filter (fun j => q.Coprime (j+1)), 1 / ((j : ℝ) + 1)

lemma harmonic_step (t q p : ℕ) (hp : p.Prime) :
    harmonicPart t q ≤ (1 + u p) * harmonicPart t (p*q) := by
  let S := (range t).filter fun j => q.Coprime (j+1)
  let T := S.filter fun j => p ∣ j+1
  let f (j : ℕ) := (j+1) / p - 1
  let v (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) (hj : j ∈ T) : (f j + 1) * p = j+1 := by
    have hh := Nat.div_mul_cancel (mem_filter.mp hj).2
    have ha : 0 < (j+1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) (mem_filter.mp hj).2) hp.pos
    unfold f
    rw [Nat.sub_add_cancel ha, hh]
  have hsub : T.image f ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hj).1
    have hh : f j + 1 ∣ j + 1 := ⟨p, (he j hj).symm⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) hh).trans
      (mem_range.mp ha)), hb.of_dvd_right hh⟩
  have hi : Set.InjOn f (T : Set ℕ) := by
    intro i hi j hj hij
    have h₁ := he i hi
    rw [hij, he j hj] at h₁
    omega
  have ha : (p : ℝ) * (∑ j ∈ T, v j) ≤ harmonicPart t q := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ T.image f, v j := by
        rw [sum_image hi]
        refine sum_congr rfl fun j hj => ?_
        have hx : ((f j : ℝ) + 1) * p = (j : ℝ) + 1 := by exact_mod_cast he j hj
        have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
        unfold v
        rw [← hx]
        field_simp
      _ ≤ ∑ j ∈ S, v j := sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => by unfold v; positivity)
  have hb : harmonicPart t q = (∑ j ∈ T, v j) + harmonicPart t (p*q) := by
    have hh : S.filter (fun j => ¬p ∣ j+1) =
        (range t).filter (fun j => (p*q).Coprime (j+1)) := by
      ext j
      simp only [S, mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
      tauto
    have he' := sum_filter_add_sum_filter_not S (fun j => p ∣ j+1) v
    rw [hh] at he'
    exact he'.symm
  have hn : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold u
  rw [add_mul, one_mul, one_div, inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hn]
  linarith only [ha, hb, congrArg (fun x : ℝ => (p : ℝ) * x) hb]

lemma harmonic_bound (t : ℕ) (P : Finset ℕ) (h : primes P) :
    harmonicPart t 1 ≤ dens P * harmonicPart t (period P) := by
  induction P using Finset.induction_on with
  | empty => simp [dens, period]
  | @insert p P hn ih =>
    have ht : primes P := fun r hr => h r (mem_insert.mpr (Or.inr hr))
    have hp := h p (mem_insert_self ..)
    rw [show period (insert p P) = p * period P from prod_insert hn,
      show dens (insert p P) = (1 + u p) * dens P from prod_insert hn,
      mul_comm (1 + u p), mul_assoc]
    exact (ih ht).trans (mul_le_mul_of_nonneg_left (harmonic_step _ _ _ hp) (dens_pos ht).le)

lemma full_lower (t : ℕ) (ht : 0 < t) : log t ≤ dens (base t) := by
  have hlog (n : ℕ) : log ((n : ℝ) + 1) ≤ harmonicPart n 1 := by
    unfold harmonicPart
    simp only [Nat.coprime_one_left_iff, filter_true]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have h₀ : 0 < (n : ℝ) + 1 := by positivity
      have h₁ : 0 < (n : ℝ) + 1 + 1 := by positivity
      have he := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
      rw [Real.log_div h₁.ne' h₀.ne', add_div, div_self h₀.ne'] at he
      linarith
  have hs : ((range t).filter (fun j => (period (base t)).Coprime (j+1))) ⊆ {0} := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    rw [mem_singleton]
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show j+1 ≠ 1 by omega)
    exact prime_ok (base_primes t) (base_mem.mpr
      ⟨(Nat.le_of_dvd (by omega) hd).trans (mem_range.mp ha),hp⟩) hb hd
  have hh : harmonicPart t (period (base t)) ≤ 1 := by
    unfold harmonicPart
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
    simp
  calc
    _ ≤ log ((t : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := (hlog t).trans ((harmonic_bound t _ (base_primes t)).trans
      (mul_le_of_le_one_right (dens_pos (base_primes t)).le hh))

lemma cutoff (t : ℕ) (ht : 0 < t) :
    let z := Nat.findGreatest
      (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * log t) t
    log t ≤ 2 * dens (base z) := by
  intro z
  by_cases he : t ≤ z
  · have he' : z = t := le_antisymm (by unfold z; apply Nat.findGreatest_le) he
    rw [he']
    linarith [full_lower t ht, dens_pos (base_primes t)]
  have hf : log t ≤ dens (base (z+1)) := by
    by_contra! hh
    have ha := phi_eq (base_primes (z+1))
    rw [period_base] at ha
    have hb : (primorial (z+1) : ℝ) ≤ (Nat.totient (primorial (z+1)) : ℝ) * log t :=
      ha.symm.le.trans (mul_le_mul_of_nonneg_left hh.le (by positivity))
    have hc : z+1 ≤ z := by
      change z+1 ≤ Nat.findGreatest
        (fun r => (primorial r : ℝ) ≤ (Nat.totient (primorial r) : ℝ) * log t) t
      apply Nat.le_findGreatest <;> first | exact hb | omega
    omega
  refine hf.trans ?_
  by_cases hp : (z+1).Prime
  · have hb : base (z+1) = insert (z+1) (base z) := by
      ext p
      rw [base_mem, mem_insert, base_mem]
      by_cases hh : p = z+1
      · simp [hh, hp]
      · simp [hh, show p ≤ z+1 ↔ p ≤ z by omega]
    have hn : z+1 ∉ base z := by simp [base_mem]
    rw [hb, show dens (insert (z+1) (base z)) = (1 + u (z+1)) * dens (base z)
      from prod_insert hn]
    exact mul_le_mul_of_nonneg_right (by linarith [(u_bounds hp).2]) (dens_pos (base_primes z)).le
  · have hb : base (z+1) = base z := by
      ext p
      rw [base_mem, base_mem]
      by_cases hh : p = z+1
      · simp [hh, hp]
      · rw [show p ≤ z+1 ↔ p ≤ z by omega]
    rw [hb]
    linarith [dens_pos (base_primes z)]

-- Lifting a shift modulo q to the p shifts modulo p*q.
lemma blocks (q p : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*q), f i) = ∑ a ∈ range q, ∑ b ∈ range p, f (a+b*q) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by rw [Nat.add_comm]

lemma inj_res (p q : ℕ) (hc : p.Coprime q) :
    Set.InjOn (fun b => b*q % p) (range p : Set ℕ) := by
  have aux (b c : ℕ) (hb : b < p) (he : b*q % p = c*q % p) : b ≤ c := by
    have hd : p ∣ (b-c)*q := by
      rw [Nat.sub_mul]
      have h₁ := Nat.mod_add_div (b*q) p
      have h₂ := Nat.mod_add_div (c*q) p
      refine ⟨b*q/p - c*q/p, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hh := hc.dvd_of_dvd_mul_right hd
    by_contra! hl
    have := Nat.le_of_dvd (by omega : 0 < b-c) hh
    omega
  intro b hb c hc' he
  exact le_antisymm (aux b c (mem_range.mp hb) he) (aux c b (mem_range.mp hc') he.symm)

lemma one_hit (p q a j : ℕ) (hp : p.Prime) (hc : p.Coprime q) :
    (∑ b ∈ range p, hit p (a+b*q+j+1)) = 1 := by
  let f := fun b => b*q % p
  have him : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · exact (card_image_of_injOn (inj_res p q hc)).symm.le
  calc
    _ = ∑ b ∈ (range p).image f, hit p (a+j+b+1) := by
      rw [sum_image (inj_res p q hc)]
      refine sum_congr rfl fun b _ => ?_
      rw [show a+b*q+j+1 = (a+j+1)+b*q by omega, show a+j+f b+1 = (a+j+1)+f b by omega]
      simp only [hit, f, Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod]
    _ = 1 := by
      rw [him, count_hit _ _ _ hp.pos, Nat.add_div_right _ hp.pos, Nat.cast_add, Nat.cast_one]
      ring

lemma no_repeat (p a : ℕ) (S : Finset ℕ) (hs : S ⊆ range p) :
    (if ∀ j ∈ S, ¬p ∣ a+j+1 then (1 : ℝ) else 0) =
      1 - ∑ j ∈ S, hit p (a+j+1) := by
  have aux (i j : ℕ) (hi : i ∈ S) (h₁ : p ∣ a+i+1) (h₂ : p ∣ a+j+1) : i ≤ j := by
    have ha := mem_range.mp (hs hi)
    have hd := Nat.dvd_sub h₁ h₂
    by_contra! hh
    have := Nat.le_of_dvd (by omega : 0 < (a+i+1)-(a+j+1)) hd
    omega
  split
  · rename_i hh
    have hz : (∑ j ∈ S, hit p (a+j+1)) = 0 :=
      sum_eq_zero fun j hj => by simp [hit, hh j hj]
    rw [hz, sub_zero]
  · rename_i hh
    push Not at hh
    obtain ⟨j,hj,hd⟩ := hh
    rw [sum_eq_single_of_mem j hj]
    · simp [hit, hd]
    · intro i hi hij
      have hn : ¬p ∣ a+i+1 := fun ha =>
        hij (le_antisymm (aux i j hi ha hd) (aux j i hj hd ha))
      simp [hit, hn]

lemma bern (p k : ℕ) (hp : p.Prime) :
    (p : ℝ) - k ≤ (p : ℝ) * ((1 + u p)⁻¹)^k := by
  have hu := (u_bounds hp).1
  have hv : 0 ≤ (1 + u p)⁻¹ := by positivity
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have he : (1 + u p)⁻¹ = 1 - 1 / (p : ℝ) := by
    have hn : 1 + u p ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn, mul_sub, mul_one, ← mul_div_assoc, mul_one, u_id hp]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hv)
    rw [he]
    field_simp
    nlinarith [(Nat.cast_nonneg (α := ℝ) k)]

lemma lift_subset (p q a k : ℕ) (hp : p.Prime) (hc : p.Coprime q)
    (S : Finset ℕ) (hs : S ⊆ range p) (hk : S.card = k) :
    (∑ b ∈ range p, if ∀ j ∈ S, ¬p ∣ a+b*q+j+1 then (1 : ℝ) else 0) ≤
      (p : ℝ) * ((1 + u p)⁻¹)^k := by
  simp_rw [no_repeat p _ S hs]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [one_hit p q a _ hp hc]
  simpa [hk] using bern p k hp

lemma live_lift (p q a b w : ℕ) (hp : p.Prime) :
    live w (p*q) (a+b*q) = (live w q a).filter (fun j => ¬p ∣ a+b*q+j+1) := by
  ext j
  have he : q.Coprime (a+b*q+j+1) ↔ q.Coprime (a+j+1) := by
    rw [show a+b*q+j+1 = (a+j+1)+b*q by omega]
    change Nat.gcd q ((a+j+1)+b*q) = 1 ↔ Nat.gcd q (a+j+1) = 1
    rw [Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec]
  simp only [live, mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, he]
  tauto

def moment (w k q a : ℕ) : ℝ := ((live w q a).card.choose k : ℝ)

lemma choose_filter (U : Finset ℕ) (k : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (((U.filter f).card.choose k : ℕ) : ℝ) =
      ∑ S ∈ U.powersetCard k, if ∀ j ∈ S, f j then (1 : ℝ) else 0 := by
  have he : (U.filter f).powersetCard k =
      (U.powersetCard k).filter fun S => ∀ j ∈ S, f j := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hs,hk⟩
      exact ⟨⟨fun j hj => (mem_filter.mp (hs hj)).1,hk⟩,fun j hj => (mem_filter.mp (hs hj)).2⟩
    · rintro ⟨⟨hs,hk⟩,hf⟩
      exact ⟨fun j hj => mem_filter.mpr ⟨hs hj,hf j hj⟩,hk⟩
  rw [← card_powersetCard, he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma lift_moment (p q a k w : ℕ) (hp : p.Prime) (hc : p.Coprime q) (hw : w ≤ p) :
    (∑ b ∈ range p, moment w k (p*q) (a+b*q)) ≤
      moment w k q a * ((p : ℝ) * ((1 + u p)⁻¹)^k) := by
  unfold moment
  simp_rw [live_lift p q a _ w hp, choose_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _S ∈ (live w q a).powersetCard k, (p : ℝ) * ((1 + u p)⁻¹)^k := by
      refine sum_le_sum fun S hs => lift_subset p q a k hp hc S ?_ (mem_powersetCard.mp hs).2
      exact (mem_powersetCard.mp hs).1.trans ((filter_subset _ _).trans (range_mono hw))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

lemma choose_pow (n k : ℕ) :
    (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ)^k := by
  rw [mul_comm]
  exact_mod_cast (show k.factorial * n.choose k ≤ n^k by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    apply Nat.descFactorial_le_pow)

def total (w k : ℕ) (P : Finset ℕ) :=
  ∑ a ∈ range (period P), moment w k (period P) a

lemma total_bound (w k : ℕ) (hw : 2 ≤ w) (P : Finset ℕ) (h : primes P) :
    total w k P * (k.factorial : ℝ) * dens P ^ k ≤ (period P : ℝ) * (K * w)^k := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hb : ∀ p ∈ P, p ≤ w
    · unfold total
      rw [sum_mul, sum_mul]
      calc
        _ ≤ ∑ _a ∈ range (period P), (K * w)^k := by
          refine sum_le_sum fun a _ => ?_
          have hd := dens_pos h
          have hh := sieve a w P h hw hb
          refine (mul_le_mul_of_nonneg_right (choose_pow _ _) (pow_nonneg hd.le k)).trans ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hh k
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    push Not at hb
    obtain ⟨p,hp,hbig⟩ := hb
    have ht : primes (P.erase p) := sub_primes h (erase_subset _ _)
    have hind := ih (P.erase p) (erase_ssubset hp) ht
    have hn : p ∉ P.erase p := by simp
    have hp' := h p hp
    have hc := new_coprime ht hp' hn
    let S := P.erase p
    have hq : period P = p * period S := by
      calc
        _ = period (insert p S) := by rw [show insert p S = P from insert_erase hp]
        _ = _ := prod_insert hn
    have hd : dens P = (1 + u p) * dens S := by
      calc
        _ = dens (insert p S) := by rw [show insert p S = P from insert_erase hp]
        _ = _ := prod_insert hn
    have ht' : total w k P ≤ total w k S * ((p : ℝ) * ((1 + u p)⁻¹)^k) := by
      unfold total
      rw [hq, blocks, sum_mul]
      exact sum_le_sum fun a _ => lift_moment _ _ _ _ _ hp' hc hbig.le
    have hu := (u_bounds hp').1
    have hd' := dens_pos h
    calc
      _ ≤ total w k S * ((p : ℝ) * ((1 + u p)⁻¹)^k) * (k.factorial : ℝ) * dens P ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by positivity)) (by positivity)
      _ = (p : ℝ) * (total w k S * (k.factorial : ℝ) * dens S ^ k) := by
        rw [hd, mul_pow, inv_pow]
        have he : (1 + u p)^k ≠ 0 := by positivity
        field_simp
      _ ≤ (p : ℝ) * ((period S : ℝ) * (K * w)^k) :=
        mul_le_mul_of_nonneg_left hind (by positivity)
      _ = _ := by rw [hq, Nat.cast_mul, mul_assoc]

def remTerm (k n : ℕ) : ℝ := if n = 0 then 0 else ((n-1).choose k : ℝ)

lemma rem_le (k n : ℕ) : remTerm k n ≤ (n.choose k : ℝ) := by
  cases n with
  | zero => simp [remTerm]
  | succ n =>
    simp only [remTerm, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (n.choose k)]

lemma expectation (w k : ℕ) (hw : 2 ≤ w) (P : Finset ℕ) (h : primes P) :
    (∑ a ∈ range (period P), remTerm k (live w (period P) a).card) / period P ≤
      (K * w / dens P)^k / k.factorial := by
  have hd := dens_pos h
  have hq : (0 : ℝ) < period P := by exact_mod_cast per_pos h
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have ht : (∑ a ∈ range (period P), remTerm k (live w (period P) a).card) ≤
      total w k P := sum_le_sum fun a _ => rem_le _ _
  refine (div_le_div_of_nonneg_right ht hq.le).trans ?_
  rw [div_pow, div_le_div_iff₀ hq hk, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd k)]
  rw [mul_comm _ (period P : ℝ)]
  exact total_bound w k hw P h

lemma exp_term (v : ℝ) (hv : 0 ≤ v) (k : ℕ) :
    v^k / (k.factorial : ℝ) ≤ exp (2 * v - (k : ℝ) * log 2) := by
  have hs : (2*v)^k / (k.factorial : ℝ) ≤ exp (2*v) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show 0 ≤ 2*v by positivity) (k+1))
    exact Finset.single_le_sum (s := Finset.range (k+1))
      (f := fun i => (2*v)^i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_comm (v^k), ← mul_pow]
  exact hs

def level (t : ℕ) := Nat.findGreatest
  (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * log t) t

lemma start_bound (w k t : ℕ) (hw : 2 ≤ w) (ht : 0 < t)
    (L : ℝ) (hl : 0 < L) (ht' : L ≤ 2 * log t)
    (hw' : (w : ℝ) ≤ 2 * L^2) (hk : (16 * K + 1) * L ≤ (k : ℝ) * log 2) :
    let q := primorial (level t)
    (∑ a ∈ range q, remTerm k (live w q a).card) / q ≤ exp (-L) := by
  let P := base (level t)
  have h : primes P := base_primes _
  have hd := dens_pos h
  have hcal : log t ≤ 2 * dens P := cutoff t ht
  have hl' : L ≤ 4 * dens P := by linarith
  have hK := Kpos
  have hmain : K * w / dens P ≤ 8 * K * L := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ K * (2 * L^2) := mul_le_mul_of_nonneg_left hw' hK.le
      _ = 2 * K * L * L := by ring
      _ ≤ 2 * K * L * (4 * dens P) := mul_le_mul_of_nonneg_left hl' (by positivity)
      _ = _ := by ring
  have ha := expectation w k hw P h
  have hb := exp_term (K * w / dens P) (by positivity) k
  have hc : exp (2 * (K * w / dens P) - (k : ℝ) * log 2) ≤ exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ha.trans (hb.trans hc)

lemma finish :
    OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1.H2 := by
  intro c hc hc'
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨C₀,h₀⟩ := exists_nat_gt ((16 * K + 1) / (2 * log 2))
  refine ⟨C₀, ?_⟩
  intro C hC
  have hc₀ : 16 * K + 1 ≤ (C : ℝ) * (2 * log 2) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * log 2)).mp
    exact h₀.le.trans (by exact_mod_cast hC)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (2 / c + 2))
  refine ⟨N, ?_⟩
  intro x hx
  have he : exp (2 / c + 2) < x := hN.trans_le (by exact_mod_cast hx)
  have hx' : (0 : ℝ) < x := (Real.exp_pos _).trans he
  have hlog : 2 / c + 2 < log x := (Real.lt_log_iff_exp_lt hx').mpr he
  let L := log (2 * (x : ℝ))
  have hL : L = log 2 + log x := Real.log_mul (by norm_num) hx'.ne'
  have h₁ : 1 ≤ L := by linarith [show 0 < 2 / c by positivity]
  have hl : 0 < L := by linarith
  let w := ⌈c * L^2⌉₊
  let k := 2 * ⌈(C : ℝ) * L⌉₊ + 1
  have hw : 2 ≤ w := by
    have ha : 2 / c ≤ L := by linarith
    have hb := (div_le_iff₀ hc).mp ha
    have hh : (2 : ℝ) ≤ w := by
      refine le_trans ?_ (Nat.le_ceil (c * L^2))
      linarith only [hb, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L * c by positivity)]
    exact_mod_cast hh
  have hw' : (w : ℝ) ≤ 2 * L^2 := by
    have ha : (w : ℝ) < c * L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ha, mul_le_mul_of_nonneg_right hc'.le (sq_nonneg L),
      mul_le_mul h₁ h₁ zero_le_one hl.le]
  have hk : (16 * K + 1) * L ≤ (k : ℝ) * log 2 := by
    have ha : 2 * (C : ℝ) * L ≤ k := by
      unfold k
      push_cast
      linarith [Nat.le_ceil ((C : ℝ) * L)]
    linarith only [mul_le_mul_of_nonneg_right hc₀ hl.le, mul_le_mul_of_nonneg_right ha h₂.le]
  let q (i : ℕ) := primorial (level (x+i))
  have hs (i : ℕ) :
      (∑ a ∈ range (q i), remTerm k (live w (q i) a).card) / q i ≤ exp (-L) := by
    have ht : 0 < x+i := by
      have : 0 < x := by exact_mod_cast hx'
      omega
    have ht' : L ≤ 2 * log (x+i : ℕ) := by
      have ha : (x : ℝ) ≤ ((x+i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right x i
      linarith [Real.log_le_log hx' ha, Real.log_two_lt_d9, show 0 < 2 / c by positivity]
    exact start_bound w k (x+i) hw ht L hl ht' hw' hk
  have hsum : (∑ i ∈ range x,
      (∑ a ∈ range (q i), remTerm k (live w (q i) a).card) / q i) ≤ exp (log x / 20) := by
    calc
      _ ≤ ∑ _i ∈ range x, exp (-L) := sum_le_sum fun i _ => hs i
      _ ≤ 1 := by
        rw [sum_const, card_range, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos L), one_mul]
        unfold L
        rw [Real.exp_log (by positivity : 0 < 2 * (x : ℝ))]
        linarith
      _ ≤ _ := Real.one_le_exp_iff.mpr (by linarith [show 0 < 2 / c by positivity])
  simpa only [q, level, Nat.cast_add, w, k, L, remTerm, live] using hsum

end Bonf
end

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1.H2 := by
  exact Bonf.finish

