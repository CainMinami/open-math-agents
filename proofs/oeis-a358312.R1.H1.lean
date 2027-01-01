import OMAReductions.R_oeis_a358312_R1

open OMA.S_oeis_a358312

theorem OMA.solution : OMA.R_oeis_a358312_R1.H1 := by
  intro p q
  have hp := p.property.1.two_le
  have hq := q.property.1.two_le
  constructor
  · rintro ⟨_,he⟩
    rw [he]
    exact Nat.gcd_dvd_left _ _
  · intro hd
    have hne : p ≠ q := by
      rintro rfl
      rw [Nat.dist_self,zero_dvd_iff] at hd
      omega
    refine ⟨hne,Nat.dvd_antisymm (Nat.dvd_gcd hd ?_) ?_⟩
    · rcases le_total p.val q.val with h|h
      · have he : q.val - 1 = p.val - 1 + Nat.dist p.val q.val := by
          unfold Nat.dist
          omega
        rw [he]
        exact dvd_add hd (dvd_refl _)
      · have he : q.val - 1 = p.val - 1 - Nat.dist p.val q.val := by
          unfold Nat.dist
          omega
        rw [he]
        exact Nat.dvd_sub hd (dvd_refl _)
    · have h1 := Nat.gcd_dvd_left (p.val-1) (q.val-1)
      have h2 := Nat.gcd_dvd_right (p.val-1) (q.val-1)
      unfold Nat.dist
      rw [show p.val-q.val = (p.val-1)-(q.val-1) by omega,
          show q.val-p.val = (q.val-1)-(p.val-1) by omega]
      exact dvd_add (Nat.dvd_sub h1 h2) (Nat.dvd_sub h2 h1)

