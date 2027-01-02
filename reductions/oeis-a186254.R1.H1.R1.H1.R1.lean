import OMAReductions.R_oeis_a186254_R1_H1_R1
import Mathlib

-- Credit: @SultanovIlnur
-- Source: Benoît Cloitre, https://oeis.org/A186254 and https://oeis.org/A186253
-- Related countdown analysis: M. F. Hasler, https://oeis.org/wiki/User:M._F._Hasler/Work_in_progress/Rowland-Cloitre_type_prime_generating_sequences
-- Related descent for m = 2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a186254.R1.H2.R1.lean (via LTS Wiki)

/-!
At index i the candidate for the next zero is C = i + u(i). A unit drop
leaves C unchanged. For composite C we track the inequality minFac C ≤ u(i).
It persists under a unit drop, since at equality the least factor would
divide both i and u(i), forcing a larger drop. A reset always restores it.
This leaves only two local tests on non-unit drops. The converse below
shows that these tests are necessary as well.
-/

namespace OMA.R_oeis_a186254_R1_H1_R1_H1_R1

open OMA.S_oeis_a186254

/-- A complete non-unit drop lands at a prime index. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ i : ℕ, K < i → 1 < u 1 i → u 1 i ∣ i → (i + 1).Prime

/-- A partial non-unit drop cannot leave a composite candidate with
residual strictly below its least prime factor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ i : ℕ, K < i →
    let d := Nat.gcd (u 1 i) i
    let r := u 1 i - d
    1 < d → d < u 1 i → ¬ (i + 1 + r).Prime → (i + 1 + r).minFac ≤ r

private lemma step {i : ℕ} (hi : 1 ≤ i) :
    u 1 (i+1) = Int.natAbs ((u 1 i : ℤ) - (Nat.gcd (u 1 i) i : ℤ)) := by
  cases i with
  | zero => omega
  | succ j => rw [u, one_mul, show j + 2 - 1 = j + 1 by omega]

private lemma drop {i : ℕ} (hi : 1 ≤ i) (h : 0 < u 1 i) :
    u 1 (i+1) = u 1 i - Nat.gcd (u 1 i) i := by
  rw [step hi, Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _))]

/-- Below the least factor the countdown runs to completion. -/
lemma countdown (i v : ℕ) (hi : 1 ≤ i) (hv : u 1 i = v) (h : v < (i+v).minFac) :
    u 1 (i+v) = 0 := by
  induction v generalizing i with
  | zero => simpa using hv
  | succ v ih =>
    have cop : Nat.gcd (v+1) i = 1 := by
      have pos := Nat.gcd_pos_of_pos_left i (Nat.succ_pos v)
      by_contra hne
      have dd : Nat.gcd (v+1) i ∣ i + (v+1) :=
        dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd (Nat.lt_of_le_of_ne pos (Ne.symm hne)) dd).trans
        (Nat.le_of_dvd (Nat.succ_pos v) (Nat.gcd_dvd_left _ _)))
    have next : u 1 (i+1) = v := by
      rw [drop hi (by omega), hv, cop, Nat.add_sub_cancel]
    have e : i + v.succ = i + 1 + v := by omega
    rw [e] at h ⊢
    exact ih (i+1) (by omega) next (by omega)

/-- The local hypotheses follow from the eventual prime-zero property. -/
lemma necessary (K : ℕ) (hz : ∀ j : ℕ, K < j → u 1 j = 0 → j.Prime) : H1 ∧ H2 := by
  constructor
  · refine ⟨K, ?_⟩
    intro i hi hp hd
    apply hz (i+1) (by omega)
    rw [drop (by omega) (by omega), Nat.gcd_eq_left hd, Nat.sub_self]
  · refine ⟨K, ?_⟩
    intro i hi d r hd hu hn
    by_contra! h
    have next : u 1 (i+1) = r := drop (by omega) (by omega)
    exact hn (hz _ (by omega) (countdown (i+1) r (by omega) next h))

private lemma unit_drop (i v : ℕ) (hi : 1 ≤ i) (hv : 0 < v) (hc : Nat.gcd v i = 1)
    (small : (i+v).minFac ≤ v) : (i+v).minFac ≤ v - 1 := by
  by_contra h
  have e : (i+v).minFac = v := by omega
  have dv := Nat.minFac_dvd (i+v)
  rw [e] at dv
  have g := Nat.gcd_eq_left ((Nat.dvd_add_left (dvd_refl v)).mp dv)
  have hp := (Nat.minFac_prime (show i + v ≠ 1 by omega)).two_le
  omega

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1_H1_R1.H1 := by
  rintro ⟨A, full⟩ ⟨B, partialDrop⟩ m _ rfl
  let L := max A B + 1
  let M := L + u 1 L
  have inv (i : ℕ) (hi : L ≤ i) :
      M < i + u 1 i → ¬ (i + u 1 i).Prime → (i + u 1 i).minFac ≤ u 1 i := by
    induction i, hi using Nat.le_induction with
    | base => exact fun h => (lt_irrefl M h).elim
    | succ i hi ih =>
      have hiA : A < i := by unfold L at hi; omega
      have hiB : B < i := by unfold L at hi; omega
      have pos : 1 ≤ i := by omega
      intro large np
      by_cases zero : u 1 i = 0
      · have reset : u 1 (i+1) = i := by simp [step pos, zero]
        rw [reset] at np ⊢
        have sq := Nat.minFac_sq_le_self (by omega) np
        by_contra! tooBig
        nlinarith
      rw [drop pos (by omega)] at large np ⊢
      have gd := Nat.gcd_dvd_left (u 1 i) i
      have bound := Nat.le_of_dvd (show 0 < u 1 i by omega) gd
      have gp := Nat.gcd_pos_of_pos_left i (show 0 < u 1 i by omega)
      by_cases unit : Nat.gcd (u 1 i) i = 1
      · rw [unit] at large np ⊢
        have e : i + 1 + (u 1 i - 1) = i + u 1 i := by omega
        rw [e] at large np ⊢
        exact unit_drop i _ pos (by omega) unit (ih large np)
      by_cases all : Nat.gcd (u 1 i) i = u 1 i
      · have dvd := Nat.gcd_dvd_right (u 1 i) i
        rw [all] at dvd
        rw [all, Nat.sub_self, Nat.add_zero] at np
        exact (np (full i hiA (by omega) dvd)).elim
      exact partialDrop i hiB (by omega) (by omega) np
  refine ⟨M, ?_⟩
  intro n hn hz
  rw [one_mul, Nat.add_sub_cancel]
  by_contra np
  have hnL : L ≤ n := by unfold M at hn; omega
  have bad := inv n hnL (by omega) (by simpa [hz] using np)
  rw [hz, Nat.add_zero] at bad
  have hn2 : n ≠ 1 := by unfold M L at hn; omega
  have := (Nat.minFac_prime hn2).two_le
  omega

end OMA.R_oeis_a186254_R1_H1_R1_H1_R1
