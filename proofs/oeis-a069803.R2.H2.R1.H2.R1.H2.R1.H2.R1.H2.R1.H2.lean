import OMAReductions.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The order of ten divides thirty. The coprimality argument follows the proof by @i-qedaudit in R2. -/

namespace OMA.P_A069803_carry

lemma cycle (x : ℕ) : 10^x ≡ 10^(x%30) [MOD 93093] := by
  have h : 10^30 ≡ 1 [MOD 93093] := by decide
  calc
    _ = 10^(x%30 + 30*(x/30)) := by rw [Nat.mod_add_div]
    _ = 10^(x%30) * (10^30)^(x/30) := by rw [pow_add,pow_mul]
    _ ≡ 10^(x%30) * 1^(x/30) [MOD 93093] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

lemma screen (p q t b m w : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : 100000 ≤ p)
    (he : q = b * 10^(2*m-t) + w) (hg : q = p+11*10^t) :
    let Q := b * 10^((2*m-t)%30) + w
    Q.Coprime 93093 ∧ (Q+93093-(11*10^(t%30))%93093).Coprime 93093 := by
  let Q := b * 10^((2*m-t)%30) + w
  let W := (11*10^(t%30))%93093
  have hqQ : q ≡ Q [MOD 93093] := by
    rw [he]
    exact ((cycle _).mul_left b).add_right w
  have hw : 11*10^t ≡ W [MOD 93093] := ((cycle _).mul_left 11).trans (Nat.mod_modEq _ _).symm
  have hpP : p ≡ Q + 93093 - W [MOD 93093] := by
    have heq : p + W ≡ Q [MOD 93093] := (hw.symm.add_left p).trans (by rwa [← hg])
    have lim : W < 93093 := Nat.mod_lt _ (by decide)
    have : (p + W)%93093 = Q%93093 := heq
    change p%93093 = (Q + 93093 - W)%93093
    omega
  have cop {u v : ℕ} (hu : u.Prime) (hlarge : 93093 < u) (hc : u ≡ v [MOD 93093]) :
      Nat.Coprime v 93093 := by
    change u%93093 = v%93093 at hc
    change Nat.gcd v 93093 = 1
    rw [Nat.gcd_comm v 93093, Nat.gcd_rec 93093 v, ← hc, ← Nat.gcd_rec 93093 u, Nat.gcd_comm]
    exact hu.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) h))
  exact ⟨cop hq (by omega) hqQ,cop hp (by omega) hpP⟩

end OMA.P_A069803_carry

theorem OMA.solution : OMA.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.P_A069803_carry.screen

