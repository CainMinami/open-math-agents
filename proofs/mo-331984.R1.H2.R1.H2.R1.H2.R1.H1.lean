import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
private lemma prime {p : ℕ} (h : 1 < p) (hu : p < 50^2)
    (hg : Nat.gcd p (Nat.factorial 50) = 1) : p.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have he := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ 50 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (hp.dvd_factorial.mpr hl)
  rw [hg] at hd
  exact hp.not_dvd_one hd

-- Thirteen possible first summands suffice, even when p is composite.
private def covers (p : ℕ) : Bool :=
  [599,523,491,457,563,241,587,139,181,263,79,359,73].any fun a =>
    decide (1 < a ∧ a < p ∧ Nat.gcd a (Nat.factorial 50) = 1 ∧
      Nat.gcd (2*p-a) (Nat.factorial 50) = 1)

set_option maxRecDepth 8192 in
private theorem table : (List.range 600).all (fun i => covers (601+i)) = true := by
  decide +kernel

private theorem split_sum (p : ℕ) (hl : 600 < p) (hu : p ≤ 1200) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 2*p = a+b := by
  have h := List.all_eq_true.mp table (p-601) (List.mem_range.mpr (by omega))
  change covers (601+(p-601)) = true at h
  rw [show 601+(p-601)=p by omega] at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  obtain ⟨ha1,hlt,ha,hb⟩ := of_decide_eq_true ha
  exact ⟨a,2*p-a,prime ha1 (by omega) ha,prime (by omega) (by omega) hb,by omega,by omega⟩

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hl hu _ h _
  obtain ⟨a,b,ha,hb,hab,he⟩ := split_sum p hl hu
  exact (h ⟨a,b,0,0,ha,hb,hab,by simp [he]⟩).elim

