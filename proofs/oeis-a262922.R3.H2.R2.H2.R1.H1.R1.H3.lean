import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
@Deathtr0yer's period-four split for A262922. The assumed odd additions
must grow in each of their two residue classes. An even addition would
force two nearby divisions that violate this growth.
-/

namespace A262922Even

open OMA.S_oeis_a262922

theorem add (R u n : ℕ) (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [recurrence_step262922 R u n, if_pos h]

theorem half (R u n : ℕ) (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  have hp := Nat.gcd_pos_of_pos_right (sequence R u n) (show 0 < n+2 by omega)
  rw [recurrence_step262922 R u n, if_neg h]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ (sequence R u n).gcd (n+2) by omega)).trans
    (Nat.mul_div_le _ _)

theorem noAdd (R u N M : ℕ) (hM : N ≤ M)
    (period : ∀ n ≥ N,
      ((sequence R u (n + 4)).gcd (n + 6) ≠ 1 ∨
          sequence R u (n + 9) ≤ sequence R u (n + 5)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 5) ≤ sequence R u (n + 1)))
    (even : ∀ k ≥ N,
      (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 ∨
        sequence R u (2 * k + 5) ≤ sequence R u (2 * k + 1))
    (odd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1)
    (k : ℕ) (hk : M+10 ≤ k) : (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  -- Post-addition values grow along each odd residue class modulo four.
  have grow (i : ℕ) (hi : M ≤ i) :
      sequence R u (2*i+2) < sequence R u (2*i+6) := by
    by_contra! h
    have low (j : ℕ) : sequence R u (2*(i+2*j)+6) ≤ sequence R u (2*(i+2*j)+2) := by
      induction j with
      | zero => simpa using h
      | succ j ih =>
        let t := i+2*j
        have h1 := (period (2*t+1) (by dsimp [t];omega)).mpr (Or.inr ih)
        have h2 := odd (i+2*(j+1)) (by omega)
        rw [show 2*t+1+4 = 2*(i+2*(j+1))+1 by dsimp [t];omega,
          show 2*t+1+6 = 2*(i+2*(j+1))+3 by dsimp [t];omega,
          show 2*t+1+9 = 2*(i+2*(j+1))+6 by dsimp [t];omega,
          show 2*t+1+5 = 2*(i+2*(j+1))+2 by dsimp [t];omega] at h1
        exact h1.resolve_left (fun bad => bad h2)
    have cap (j : ℕ) : sequence R u (2*(i+2*j)+2) ≤ sequence R u (2*i+2) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2*(i+2*j.succ)+2 = 2*(i+2*j)+6 by omega]
        exact (low j).trans ih
    let j := sequence R u (2*i+2)
    have hh := cap j
    rw [add R u _ (odd (i+2*j) (by omega))] at hh
    dsimp [j] at hh
    omega
  -- An even addition forces a division two steps later by parity.
  -- It also forces a division four steps later by the first growth bound.
  intro hg
  have bound := (even k (by omega)).resolve_left (fun bad => bad hg)
  have old := grow (k-1) (by omega)
  rw [show 2*(k-1)+2=2*k by omega, show 2*(k-1)+6=2*k+4 by omega] at old
  have prior := add R u _ (odd (k-1) (by omega))
  rw [show 2*(k-1)+1+1=2*k by omega] at prior
  have first := add R u _ hg
  have second := add R u _ (odd k (by omega))
  rw [show 2*k+1+1=2*k+2 by omega] at second
  have third : 2 * sequence R u (2*k+3) ≤ sequence R u (2*k+2) := by
    refine half R u (2*k+2) ?_
    have he : ¬2 ∣ sequence R u (2*k) := by
      intro h
      have hh := Nat.dvd_gcd h (by omega : 2 ∣ 2*k+2)
      rw [hg] at hh
      omega
    have hh := Nat.dvd_gcd (by omega : 2 ∣ sequence R u (2*k+2))
      (by omega : 2 ∣ 2*k+2+2)
    omega
  have fourth := add R u _ (odd (k+1) (by omega))
  rw [show 2*(k+1)+1+1=2*k+4 by omega, show 2*(k+1)+1=2*k+3 by omega] at fourth
  have fifth : 2 * sequence R u (2*k+5) ≤ sequence R u (2*k+4) := by
    refine half R u (2*k+4) ?_
    intro h
    have hh := add R u _ h
    rw [show 2*k+4+1=2*k+5 by omega] at hh
    omega
  have sixth := add R u _ (odd (k+2) (by omega))
  rw [show 2*(k+2)+1+1=2*k+6 by omega, show 2*(k+2)+1=2*k+5 by omega] at sixth
  have newer := grow k (by omega)
  omega

end A262922Even

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1.H3 := by
  intro R u N M _ _ hM period even odd _ often
  obtain ⟨k,hk,hg⟩ := often (M+10) (by omega)
  exact A262922Even.noAdd R u N M hM period even odd k hk hg
