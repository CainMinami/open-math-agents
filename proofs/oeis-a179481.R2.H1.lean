-- Credit: @CainMinami
import OMAReductions.R_oeis_a179481_R2

open OMA.S_oeis_a179481

theorem OMA.solution : OMA.R_oeis_a179481_R2.H1 := by
  intro n hn
  set m := 2 * n - 1 with hm_def
  have hm3 : 3 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  set S : Finset ℕ := (Finset.range m).filter
    (fun y => y % 2 = 1 ∧ 2 * y < m ∧ Nat.Coprime y m) with hS_def
  have hmemS : ∀ {y : ℕ}, y ∈ S ↔ y < m ∧ y % 2 = 1 ∧ 2 * y < m ∧ Nat.Coprime y m := by
    intro y
    simp [hS_def, Finset.mem_filter, Finset.mem_range]
  have h1S : 1 ∈ S := by
    rw [hmemS]
    exact ⟨by omega, by omega, by omega, Nat.coprime_one_left m⟩
  have hpow : ∀ {k : ℕ}, 2 ^ k.factorization 2 * oddPart k = k := fun {k} =>
    Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
  have hmaps : ∀ {x : ℕ}, x ∈ S → f n x ∈ S := by
    intro x hx
    obtain ⟨hx_lt, hx_odd, hx_2lt, hx_cop⟩ := hmemS.mp hx
    set k := m - x with hk_def
    have hk0 : k ≠ 0 := by omega
    have hkeven : k % 2 = 0 := by omega
    have hfk_eq : 2 ^ k.factorization 2 * f n x = k := by
      simpa [f, hk_def] using @hpow k
    have hndvd2 : ¬ 2 ∣ f n x := by
      simpa [f, oddPart, hk_def] using Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hf_odd : f n x % 2 = 1 := by omega
    have ha_pos : 1 ≤ k.factorization 2 := by
      by_contra h
      have ha0 : k.factorization 2 = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hfk_eq
      omega
    have h2le : 2 ≤ 2 ^ k.factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha_pos
    have h2f_le : 2 * f n x ≤ k := by
      calc 2 * f n x ≤ 2 ^ k.factorization 2 * f n x := Nat.mul_le_mul_right _ h2le
        _ = k := hfk_eq
    have hkm : Nat.Coprime k m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd k m ∣ k := Nat.gcd_dvd_left k m
      have hd2 : Nat.gcd k m ∣ m := Nat.gcd_dvd_right k m
      have hd3 : Nat.gcd k m ∣ x :=
        (Nat.dvd_add_right hd1).mp (by rwa [hk_def, Nat.sub_add_cancel hx_lt.le])
      exact hx_cop.gcd_eq_one ▸ Nat.dvd_gcd hd3 hd2
    have hfdvd : f n x ∣ k := ⟨2 ^ k.factorization 2, by rw [mul_comm, hfk_eq]⟩
    rw [hmemS]
    exact ⟨by omega, hf_odd, by omega, hkm.coprime_dvd_left hfdvd⟩
  have hinj : ∀ {x₁ x₂ : ℕ}, x₁ ∈ S → x₂ ∈ S → f n x₁ = f n x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hfeq
    obtain ⟨hx₁_lt, hx₁_odd, hx₁_2lt, _⟩ := hmemS.mp hx₁
    obtain ⟨hx₂_lt, hx₂_odd, hx₂_2lt, _⟩ := hmemS.mp hx₂
    set k₁ := m - x₁ with hk₁_def
    set k₂ := m - x₂ with hk₂_def
    set a₁ := k₁.factorization 2
    set a₂ := k₂.factorization 2
    have h1 : 2 ^ a₁ * f n x₁ = k₁ := by simpa [f, hk₁_def] using @hpow k₁
    have h2 : 2 ^ a₂ * f n x₁ = k₂ := by
      rw [hfeq]
      simpa [f, hk₂_def] using @hpow k₂
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (a₁ + 1) ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by norm_num) hlt
        have hstep : 2 * k₁ ≤ k₂ := by
          calc 2 * k₁ = 2 * (2 ^ a₁ * f n x₁) := by rw [h1]
            _ = 2 ^ (a₁ + 1) * f n x₁ := by rw [Nat.pow_succ', mul_assoc]
            _ ≤ 2 ^ a₂ * f n x₁ := Nat.mul_le_mul_right _ hle
            _ = k₂ := h2
        omega
      · have hle : 2 ^ (a₂ + 1) ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by norm_num) hgt
        have hstep : 2 * k₂ ≤ k₁ := by
          calc 2 * k₂ = 2 * (2 ^ a₂ * f n x₁) := by rw [h2]
            _ = 2 ^ (a₂ + 1) * f n x₁ := by rw [Nat.pow_succ', mul_assoc]
            _ ≤ 2 ^ a₁ * f n x₁ := Nat.mul_le_mul_right _ hle
            _ = k₁ := h1
        omega
    have hk_eq : k₁ = k₂ := by rw [← h1, ← h2, ha_eq]
    omega
  have hiter : ∀ t : ℕ, (f n)^[t] 1 ∈ S := by
    intro t
    induction t with
    | zero => simpa using h1S
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps ih
  have hcancel : ∀ k a b : ℕ, a ∈ S → b ∈ S → (f n)^[k] a = (f n)^[k] b → a = b := by
    intro k
    induction k with
    | zero => intro a b _ _ h; exact h
    | succ k ih =>
      intro a b ha hb h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      exact hinj ha hb (ih (f n a) (f n b) (hmaps ha) (hmaps hb) h)
  have hpig : ∃ i ∈ Finset.range (S.card + 1), ∃ j ∈ Finset.range (S.card + 1),
      i ≠ j ∧ (f n)^[i] 1 = (f n)^[j] 1 :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp) (fun t _ => hiter t)
  obtain ⟨i, hi, j, hj, hne, heq⟩ := hpig
  rw [Finset.mem_range] at hi hj
  have hex : ∃ p : ℕ, 0 < p ∧ p ≤ S.card ∧ (f n)^[p] 1 = 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, by omega, by omega, ?_⟩
      apply hcancel i ((f n)^[j - i] 1) 1 (hiter (j - i)) h1S
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact heq.symm
    · refine ⟨i - j, by omega, by omega, ?_⟩
      apply hcancel j ((f n)^[i - j] 1) 1 (hiter (i - j)) h1S
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
      exact heq
  obtain ⟨p, hp0, hp_le, hp_eq⟩ := hex
  exact le_trans (Nat.sInf_le ⟨hp0, hp_eq⟩) hp_le
