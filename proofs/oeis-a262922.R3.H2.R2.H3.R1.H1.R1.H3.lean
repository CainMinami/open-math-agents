import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1
import Mathlib

/-! The comparison at an even addition cannot recur after a fixed even period.
When every odd step adds, the even terms must increase along each period.
After a late even addition, a division within the next period stays too far
below its initial peak. A geometric margin accounts for repeated halvings. -/

open OMA.S_oeis_a262922

private lemma rises {e : ℕ → ℕ} {K t : ℕ} (ht : 0 < t)
    (grow : ∀ k ≥ K, 2*k ≤ e k)
    (per : ∀ k ≥ K, (e (k+t+t) ≤ e (k+t) ↔ e (k+t) ≤ e k)) :
    ∀ k ≥ K, e k < e (k+t) := by
  intro k hk
  by_contra! h
  have aux : ∀ i : ℕ, e (k+t*i+t) ≤ e (k+t*i) ∧ e (k+t*i) ≤ e k := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ⟨(per (k+t*i) (by omega)).mpr ih.1, ih.1.trans ih.2⟩
  have h0 := (aux (e k+1)).2
  have h1 := grow (k+t*(e k+1)) (by omega)
  have h2 := Nat.mul_le_mul_right (e k+1) (show 1 ≤ t by omega)
  omega

private lemma peak {e b g : ℕ → ℕ} {R M t : ℕ} (ht : 0 < t)
    (inc : ∀ k ≥ M+1, e k < e (k+t))
    (next : ∀ k ≥ M, e (k+1) = b k + 2*k+3+R)
    (step : ∀ k ≥ M, (g k = 1 ∧ b k = e k + 2*k+2+R ∧ g (k+1) ≠ 1 ∧ b (k+t) ≤ b k) ∨
      (g k ≠ 1 ∧ e k = 2*b k))
    (many : ∀ m ≥ M, ∃ k ≥ m, g k = 1) : False := by
  have low : ∀ i ≥ M, 4*i ≤ e i + 4*M + 4 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have h := next i hi
      have h' := step i hi
      omega
  let D := 10*t + 5*R + 4*M + 50
  let S := fun j => 2^(t-j) * (2*D)
  obtain ⟨k,hk,hg⟩ := many (M+1+S 1+D) (by omega)
  have hD : D = 10*t + 5*R + 4*M + 50 := rfl
  let A := 2*(k+t)+R+6
  have hA : A = 2*(k+t)+R+6 := rfl
  obtain ⟨_,ha,hb,hc⟩ := (step k (by omega)).resolve_right (fun x => x.1 hg)
  have hlow := low k (by omega)
  have bound : ∀ j, 1 ≤ j → j ≤ t →
      b (k+j) + S j ≤ b k + D + 2*A ∧
      (g (k+j) ≠ 1 → b (k+j) + S j ≤ b k + D) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have x := next k (by omega)
      have y := ((step (k+1) (by omega)).resolve_left (fun h => hb h.1)).2
      omega
    | succ j hj ih =>
      intro hj'
      have hs : S j = 2 * S (j+1) := by
        dsimp only [S]
        rw [show t-j = t-(j+1)+1 by omega, pow_succ]
        ring
      obtain ⟨u,v⟩ := ih (by omega)
      have x := next (k+j) (by omega)
      rw [Nat.add_assoc k j 1] at x
      rcases step (k+(j+1)) (by omega) with y | y
      · have hg' : g (k+j) ≠ 1 := by
          rcases step (k+j) (by omega) with h | h
          · exact False.elim (h.2.2.1 y.1)
          · exact h.1
        have w := v hg'
        omega
      · omega
  have h0 := inc k (by omega)
  have ht' : g (k+t) ≠ 1 := by
    rcases step (k+t) (by omega) with h | h
    · omega
    · exact h.1
  have h1 := (bound t ht le_rfl).2 ht'
  have h2 := inc (k+1) (by omega)
  have h3 := next k (by omega)
  have h4 := next (k+t) (by omega)
  rw [show k+1+t = k+t+1 by omega] at h2
  have hs : S t = 2*D := by simp [S]
  omega

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1.H3 := by
  intro R u T N M _ _ hT hEven hNM per ev od small many
  obtain ⟨t, rfl⟩ := hEven
  let e := fun k => sequence R u (2*k)
  let b := fun k => sequence R u (2*k+1)
  let g := fun k => (e k).gcd (2*k+2)
  have add : ∀ k ≥ M, e (k+1) = b k + 2*k+3+R := by
    intro k hk
    dsimp [e,b]
    rw [show 2*(k+1) = 2*k+1+1 by omega,
        OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+1), if_pos (od k hk)]
    omega
  have grow : ∀ k ≥ M+1, 2*k ≤ e k := by
    intro k hk
    have h := add (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    omega
  have inc : ∀ k ≥ M+1, e k < e (k+t) := by
    apply rises (by omega) grow
    intro k hk
    have hh := per (2*(k-1)+1) (by omega)
    rw [show 2*(k-1)+1+(t+t) = 2*(k+t-1)+1 by omega,
        od (k+t-1) (by omega), od (k-1) (by omega)] at hh
    rw [show 2*(k+t-1)+1+1+(t+t) = 2*(k+t+t) by omega,
        show 2*(k+t-1)+1+1 = 2*(k+t) by omega,
        show 2*(k-1)+1+1+(t+t) = 2*(k+t) by omega,
        show 2*(k-1)+1+1 = 2*k by omega] at hh
    simpa only [ne_eq, not_true_eq_false, false_or] using hh
  refine peak (g := g) (by omega : 0 < t) inc add ?_ many
  intro k hk
  by_cases h : g k = 1
  · left
    have x : b k = e k + 2*k+2+R := by
      dsimp [b]
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_pos h]
      dsimp [e]
      omega
    have no2 : ¬ 2 ∣ e k := by
      intro he
      have hd : 2 ∣ g k := Nat.dvd_gcd he (by omega)
      omega
    have y := add k hk
    have hd : 2 ∣ g (k+1) := Nat.dvd_gcd (by omega : 2 ∣ e (k+1)) (by omega)
    refine ⟨h, x, by omega, ?_⟩
    dsimp [b]
    rw [show 2*(k+t)+1 = 2*k+1+(t+t) by omega]
    exact (ev k (by omega)).resolve_left (not_not.mpr h)
  · right
    have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle : g k ≤ 2 := small k hk
    have hg : g k = 2 := by omega
    refine ⟨h, ?_⟩
    change _ = _ * sequence R u (2*k+1)
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_neg h]
    change e k = 2 * (e k / g k)
    rw [← hg]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
