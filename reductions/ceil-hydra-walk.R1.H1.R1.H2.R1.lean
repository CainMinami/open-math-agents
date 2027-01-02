import OMAReductions.R_ceil_hydra_walk_R1_H1_R1

-- Reduction ceil-hydra-walk.R1.H1.R1.H2.R1 of step ceil-hydra-walk.R1.H1.R1.H2
-- Credit: @Stevesgt40

namespace OMA.R_ceil_hydra_walk_R1_H1_R1_H2_R1

-- Necessary finite test at depth six.
def H1 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ n, n = 3*c n → a n%2 = 0 → a (n+1)%2 = 1 → a (n+2)%2 = 0 →
    729 * (4*a (n+2)+1) ≤ 256 * (a (n+8)+1)

-- Only six positive errors survive the test among the 32 even residues mod 64.
def H2 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ n, n = 3*c n → a n%2 = 0 → a (n+1)%2 = 1 → a (n+2)%2 = 0 →
    ∀ e : ℕ, 729 * (4*a (n+2)+1) = 256 * a (n+8) + e →
    (e = 9 ∨ e = 81 ∨ e = 105 ∨ e = 121 ∨ e = 169 ∨ e = 249) →
    ∀ t : ℕ, 3^t * (256*a (n+8)+e) ≤ 2^t * (256*(a (n+8+t)+1))

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_ceil_hydra_walk_R1_H1_R1.H2 := by
  intro h₁ h₂ a c az cz ha hc n hn p q r t
  have bound := h₁ a c az cz ha hc n hn p q r
  have tail : 3^t * (729 * (4*a (n+2)+1)) ≤ 2^t * (256*(a (n+8+t)+1)) := by
    by_cases small : 729 * (4*a (n+2)+1) ≤ 256 * a (n+8)
    · have grow (j : ℕ) : 3^j * a (n+8) ≤ 2^j * a (n+8+j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have step : 3*a (n+8+j) ≤ 2*a (n+8+j+1) := by
            rw [ha]
            omega
          rw [Nat.pow_succ, Nat.pow_succ]
          calc
            _ = 3 * (3^j * a (n+8)) := by ac_rfl
            _ ≤ 3 * (2^j * a (n+8+j)) := Nat.mul_le_mul_left _ ih
            _ = 2^j * (3*a (n+8+j)) := by ac_rfl
            _ ≤ 2^j * (2*a (n+8+j+1)) := Nat.mul_le_mul_left _ step
            _ = _ := by rw [Nat.mul_assoc, Nat.add_assoc (n+8) j 1]
      calc
        _ ≤ 3^t * (256 * a (n+8)) := Nat.mul_le_mul_left _ small
        _ = 256 * (3^t * a (n+8)) := by ac_rfl
        _ ≤ 256 * (2^t * a (n+8+t)) := Nat.mul_le_mul_left _ (grow t)
        _ = 2^t * (256 * a (n+8+t)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · let e := 729 * (4*a (n+2)+1) - 256 * a (n+8)
      have eq : 729 * (4*a (n+2)+1) = 256 * a (n+8) + e := by omega
      rw [eq]
      apply h₂ a c az cz ha hc n hn p q r e eq
      have s₀ := ha (n+2)
      have s₁ := ha (n+3)
      have s₂ := ha (n+4)
      have s₃ := ha (n+5)
      have s₄ := ha (n+6)
      have s₅ := ha (n+7)
      have key : e + 648*(a (n+3)%2) + 432*(a (n+4)%2) + 288*(a (n+5)%2) +
          192*(a (n+6)%2) + 128*(a (n+7)%2) = 729 := by
        grind
      have pos : 0 < e := by omega
      have hi : e ≤ 256 := by omega
      clear s₀ s₁ s₂ s₃ s₄ s₅ eq small bound ha hc hn p q r az cz h₁ h₂
      have bit (x : ℕ) : x%2 = 0 ∨ x%2 = 1 := by omega
      rcases bit (a (n+3)) with u|u <;> rcases bit (a (n+4)) with v|v <;>
        rcases bit (a (n+5)) with w|w <;> rcases bit (a (n+6)) with x|x <;>
        rcases bit (a (n+7)) with y|y <;> rw [u,v,w,x,y] at key <;> omega
  have back (j : ℕ) : 2^j * (a (n+2+t+j)+1) ≤ 3^j * (a (n+2+t)+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step : 2*(a (n+2+t+j+1)+1) ≤ 3*(a (n+2+t+j)+1) := by
        have := ha (n+2+t+j)
        omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ step) (by
        calc
          _ = 3 * (2^j * (a (n+2+t+j)+1)) := by ac_rfl
          _ ≤ 3 * (3^j * (a (n+2+t)+1)) := Nat.mul_le_mul_left _ ih
          _ = _ := by ac_rfl)
  have b : 64 * (a (n+8+t)+1) ≤ 729 * (a (n+2+t)+1) := by
    rw [show n+8+t = n+2+t+6 by omega]
    exact back 6
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 729)
  calc
    _ = 3^t * (729 * (4*a (n+2)+1)) := by ac_rfl
    _ ≤ _ := tail
    _ = 2^t * (4 * (64 * (a (n+8+t)+1))) := by rw [← Nat.mul_assoc 4 64]
    _ ≤ 2^t * (4 * (729 * (a (n+2+t)+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
    _ = _ := by ac_rfl

end OMA.R_ceil_hydra_walk_R1_H1_R1_H2_R1
