import OMAReductions.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! # Residues of decimal factors and their carry into the prefix -/

open OMA.S_oeis_a083758

private lemma threeDigits {p : ℕ} (hl : 150 < p) (hu : p ≤ 300) :
    (Nat.digits 10 p).length = 3 := by
  have ha : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by omega)
  have hb : ¬(Nat.digits 10 p).length ≤ 2 := by
    rw [Nat.digits_length_le_iff (by decide : 1 < 10)]
    omega
  omega

private lemma twoFactors {n : ℕ} (hn : 1 < n) (h : ¬n.Prime) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u%1000 ≤ v%1000 ∧ u*v = n := by
  let u := n.minFac
  let v := n/u
  have hu : 1 < u := (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
  have he : u*v = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hv : 1 < v := by
    have hs : u^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    rw [← he,sq] at hs
    exact hu.trans_le (Nat.le_of_mul_le_mul_left hs (by omega))
  rcases le_total (u%1000) (v%1000) with hl|hl
  · exact ⟨u,v,hu,hv,hl,he⟩
  · exact ⟨v,u,hv,hu,hl,(mul_comm _ _).trans he⟩

private lemma decimalPair (p X : ℕ) (hl : 150 < p) (hu : p ≤ 300)
    (h : ¬(concat10 X p).Prime) :
    ∃ r s a b : ℕ, r ≤ s ∧ s < 1000 ∧ (r*s)%1000 = p ∧
      1 < 1000*a+r ∧ 1 < 1000*b+s ∧ a ≤ X ∧ b ≤ X ∧
      X = 1000*a*b + a*s + b*r + (r*s)/1000 := by
  rw [concat10,threeDigits hl hu] at h
  change ¬ (X*1000+p).Prime at h
  obtain ⟨u,v,h1,h2,hord,he⟩ := twoFactors (by omega : 1 < X*1000+p) h
  let r := u%1000
  let s := v%1000
  let a := u/1000
  let b := v/1000
  have ha : 1000*a+r = u := by unfold a r; omega
  have hb : 1000*b+s = v := by unfold b s; omega
  have hle : u ≤ X*1000+p := he ▸ Nat.le_mul_of_pos_right u (by omega : 0 < v)
  have hge : v ≤ X*1000+p := he ▸ Nat.le_mul_of_pos_left v (by omega : 0 < u)
  have hmod : r*s % 1000 = p := by
    dsimp only [r,s]
    rw [← Nat.mul_mod,he]
    omega
  have hm : 1000*(1000*a*b+a*s+b*r)+r*s = X*1000+p := by
    rw [← he,← ha,← hb]
    ring
  exact ⟨r,s,a,b,hord,Nat.mod_lt _ (by decide),hmod,by omega,by omega,
    by omega,by omega,by omega⟩

theorem OMA.solution : OMA.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1.H1 := decimalPair
