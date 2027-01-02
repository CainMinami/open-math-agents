import OMAReductions.R_oeis_a161622_R2

namespace OMA.R_oeis_a161622_R2_H1_R1

open Finset Filter

/-- Counting windows where a monotone integer sequence does not rise. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ), Monotone f → ∀ L m h N : ℕ, L + m ≤ N →
    m ≤ ((range N).filter fun j => f (j+h) = f j).card + h * (f (L+m+h) - f L)

/-- Global bound on the total number of starts of prime-free intervals
of length h. No restriction to square endpoints is necessary. -/
def H2 : Prop :=
  ∀ᶠ h : ℕ in atTop, ((range ((h+2)^16)).filter fun j =>
    Nat.primeCounting (j+h) = Nat.primeCounting j).card ≤ 2*h^8

theorem main : H1 → H2 → OMA.R_oeis_a161622_R2.H1 := by
  intro window sparse
  unfold OMA.R_oeis_a161622_R2.H1
  dsimp only
  obtain ⟨B, hB⟩ := eventually_atTop.1 sparse
  filter_upwards [eventually_ge_atTop ((B+1)^8)] with n hn
  let h := Nat.nthRoot 8 n
  have low : h^8 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  have high : n < (h+1)^8 := (Nat.nthRoot_lt_iff (by decide : 8 ≠ 0)).mp (Nat.lt_succ_self h)
  have hb : B < h := by
    by_contra! le
    exact (not_le_of_gt high) ((Nat.pow_le_pow_left (Nat.succ_le_succ le) 8).trans hn)
  have hh : h ≤ n := (Nat.le_self_pow (by decide : 8 ≠ 0) h).trans low
  have end_le : n^2 + 3*n + h ≤ (n+2)^2 := by nlinarith
  have size : n^2 + 3*n ≤ (h+2)^16 := by
    have lt : (h+1)^8 < (h+2)^8 := pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have step : n+2 ≤ (h+2)^8 := by omega
    have sq := Nat.pow_le_pow_left step 2
    rw [← pow_mul] at sq
    exact (show n^2+3*n ≤ (n+2)^2 by nlinarith).trans sq
  have w := window Nat.primeCounting Nat.monotone_primeCounting (n^2) (3*n) h _ size
  have pc := Nat.monotone_primeCounting end_le
  have first := Nat.monotone_primeCounting (show n^2 ≤ (n+1)^2 by gcongr; omega)
  have second := Nat.monotone_primeCounting (show (n+1)^2 ≤ (n+2)^2 by gcongr; omega)
  have cover : 3*n ≤ 2*h^8 + h*(Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2) +
      (Nat.primeCounting ((n+2)^2) - Nat.primeCounting ((n+1)^2))) :=
    w.trans (Nat.add_le_add (hB h hb.le) (Nat.mul_le_mul_left h (by omega)))
  have interp (p : ℕ) (hp : 3*n ≤ 2*h^8 + h*p) : n^7 ≤ p^8 := by
    have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
    apply Nat.le_of_mul_le_mul_left _ hn'
    calc
      n * n^7 = n^8 := by ring
      _ ≤ (h*p)^8 := Nat.pow_le_pow_left (by omega) 8
      _ = h^8 * p^8 := mul_pow _ _ _
      _ ≤ n * p^8 := Nat.mul_le_mul_right _ low
  have mass := interp _ cover
  exact_mod_cast mass

end OMA.R_oeis_a161622_R2_H1_R1
