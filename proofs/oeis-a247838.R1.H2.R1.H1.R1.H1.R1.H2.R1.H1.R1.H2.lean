import OMAReductions.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

private lemma reflectZeros (c : ℤ) (X : ℕ → ℤ)
    (h0 : X 1 + X 0 = c * X 0)
    (hr : ∀ n, X (n+2) + X n = c * X (n+1)) (m j : ℕ)
    (hd : 2*m+1 ∣ 2*j+1) : X m ∣ X j := by
  have back (i : ℕ) : X (i+1) + X (i-1) = c * X i := by
    cases i with
    | zero => exact h0
    | succ i => exact hr i
  have reflect (t : ℕ) : ∀ s, t+s=m →
      X m ∣ X (m+t) + X s ∧ X m ∣ X (m+t+1) + X (s-1) := by
    induction t with
    | zero =>
      intro s hs
      have : s = m := by omega
      subst s
      rw [add_zero, back]
      exact ⟨dvd_add (dvd_refl _) (dvd_refl _),dvd_mul_left _ _⟩
    | succ t ih =>
      intro s hs
      obtain ⟨ha,hb⟩ := ih (s+1) (by omega)
      refine ⟨hb,?_⟩
      rw [show X (m+(t+1)+1) + X (s-1) =
        c * (X (m+t+1) + X s) - (X (m+t) + X (s+1)) by
          rw [← add_assoc m t 1]
          linear_combination hr (m+t) + back s]
      exact dvd_sub (dvd_mul_of_dvd_right hb c) ha
  have shift (t : ℕ) :
      X m ∣ X (m+m+t) + X (t-1) ∧ X m ∣ X (m+m+t+1) + X t := by
    induction t with
    | zero => exact reflect m 0 (by omega)
    | succ t ih =>
      refine ⟨ih.2,?_⟩
      rw [show X (m+m+(t+1)+1) + X (t+1) =
        c * (X (m+m+t+1) + X t) - (X (m+m+t) + X (t-1)) by
          rw [← add_assoc (m+m) t 1]
          linear_combination hr (m+m+t) + back t]
      exact dvd_sub (dvd_mul_of_dvd_right ih.2 c) ih.1
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < 2*m+1
    · obtain ⟨r,hr'⟩ := hd
      have he : r = 1 := by
        obtain _|_|r := r
        · simp at hr'
        · rfl
        · nlinarith
      rw [he,mul_one] at hr'
      rw [show j=m by omega]
    let t := j-(2*m+1)
    have ht : j = m+m+t+1 := by unfold t; omega
    have ht' : 2*m+1 ∣ 2*t+1 := by
      have hsum : 2*j+1 = 2*(2*m+1) + (2*t+1) := by omega
      rw [hsum] at hd
      exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp hd
    have lo := ih t (by omega) ht'
    have hsub := dvd_sub (shift t).2 lo
    rw [add_sub_cancel_right,← ht] at hsub
    exact hsub

private lemma expansion (p : ℤ) (X : ℕ → ℤ)
    (h0 : X 0 = 1) (h1 : X 1 = 4*p-3)
    (hr : ∀ n, X (n+2) + X n = (4*p-2)*X (n+1)) (n : ℕ) :
    ∃ t : ℤ, 3*((-1:ℤ)^n*X n) =
      (2*(n:ℤ)+1)*(3-2*n*(n+1)*p) + p^2*t := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,by rw [h0]; norm_num⟩
  | one => exact ⟨0,by rw [h1]; push_cast; ring⟩
  | more n ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    refine ⟨(2-4*p)*v-u + 8*(2*((n:ℤ)+1)+1)*(n+1)*(n+2),?_⟩
    push_cast at hv ⊢
    rw [pow_succ] at hv
    rw [pow_succ,pow_succ]
    linear_combination 3*(-1:ℤ)^n * hr n + (2-4*p)*hv - hu

theorem OMA.solution : OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p hp pp X h0 h1 hr j k hk hj
  have nd : ¬p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hj' : p ∣ 2*j+1 := by
    obtain ⟨t,ht⟩ := expansion p X h0 h1 hr j
    rw [hj] at ht
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ] at ht
    have h : (p:ℤ) ∣ 3*(2*(j:ℤ)+1) := by
      refine ⟨3*(-1:ℤ)^j*(p:ℤ)^l+(2*(j:ℤ)+1)*2*j*(j+1)-p*t,?_⟩
      linear_combination -ht
    have hh : p ∣ 3*(2*j+1) := by exact_mod_cast h
    exact (pp.dvd_mul.mp hh).resolve_left nd
  obtain ⟨m,hm⟩ := pp.odd_of_ne_two (by omega)
  have hem : 2*m+1 = p := by omega
  have hd : X m ∣ (p:ℤ)^k := by
    rw [← hj]
    exact reflectZeros (4*p-2) X (by rw [h1,h0]; ring) hr m j (by rwa [hem])
  have grow (n : ℕ) : 0 < X n ∧ X n < X (n+1) := by
    induction n with
    | zero => rw [h0,h1]; omega
    | succ n ih =>
      have hpos := lt_trans ih.1 ih.2
      refine ⟨hpos,?_⟩
      have hbig := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ 4*p-2 by omega) hpos.le
      linarith only [hr n,ih.2,hpos,hbig]
  have hgt : (p:ℤ) < X m := by
    have hmono : StrictMono X := strictMono_nat_of_lt_succ (fun n => (grow n).2)
    have := hmono.monotone (show 1 ≤ m by omega)
    omega
  have ha : ((X m).toNat:ℤ) = X m := Int.toNat_of_nonneg (grow m).1.le
  have hn : (X m).toNat ∣ p^k := by
    rw [← ha] at hd
    exact_mod_cast hd
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow pp).mp hn
  have he' : X m = (p:ℤ)^e := by rw [← ha,he]; push_cast <;> rfl
  have he2 : 2 ≤ e := by
    by_contra! bad
    interval_cases e <;> norm_num at he' <;> omega
  obtain ⟨z,hz⟩ : (p:ℤ)^2 ∣ X m := by rw [he']; exact pow_dvd_pow (p:ℤ) he2
  obtain ⟨u,hu⟩ := expansion p X h0 h1 hr m
  have hem' : 2*(m:ℤ)+1 = p := by exact_mod_cast hem
  rw [hz,hem'] at hu
  have h : (p:ℤ) ∣ 3 := by
    refine ⟨3*(-1:ℤ)^m*z + 2*(m:ℤ)*(m+1)-u,?_⟩
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    linear_combination -hu
  exact nd (by exact_mod_cast h)
