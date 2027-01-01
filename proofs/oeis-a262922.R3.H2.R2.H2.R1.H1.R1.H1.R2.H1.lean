import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1_H1_R2
import Mathlib

open OMA.S_oeis_a262922

namespace ReturnFour

variable {R u : ℕ}

lemma pos (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

lemma advance (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

lemma halve {n : ℕ} (h : Nat.gcd (sequence R u n) (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  have hpos := Nat.gcd_pos_of_pos_right (sequence R u n) (show 0 < n+2 by omega)
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_neg h]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ Nat.gcd (sequence R u n) (n+2) by omega)).trans
    (Nat.mul_div_le _ _)

lemma oddBound {K : ℕ}
    (hd : ∀ k ≥ K, Nat.gcd (sequence R u (2*k)) (2*k+2) ≠ 1) :
    ∃ C : ℕ, R ≤ C ∧ ∀ k ≥ K, sequence R u (2*k+1) ≤ 2*k+C := by
  refine ⟨R + sequence R u (2*K+1), by omega, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h := advance R u (2*k+1)
    have hl := halve (hd (k+1) (by omega))
    rw [show 2*(k+1)=2*k+1+1 by omega] at hl ⊢
    omega

lemma primeJump {K k C : ℕ} (hu : 0 < u) (hc : R ≤ C)
    (hd : ∀ j ≥ K, Nat.gcd (sequence R u (2*j)) (2*j+2) ≠ 1)
    (hb : ∀ j ≥ K, sequence R u (2*j+1) ≤ 2*j+C)
    (hk : K ≤ k) (hs : 3*C < k)
    (hp : Nat.Prime (2*(k+2)+3))
    (hf : Nat.gcd (sequence R u (2*k+1)) (2*k+3) ≠ 1) :
    Nat.gcd (sequence R u (2*(k+2)+1)) (2*(k+2)+3) = 1 := by
  have h0 := hb k hk
  have h1 := halve (n := 2*k+1) hf
  have h2 := halve (hd (k+1) (by omega))
  have h3 := advance R u (2*(k+1)+1)
  have h4 := halve (hd (k+2) (by omega))
  have h5 := pos (R := R) hu (2*(k+2)+1)
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (sequence R u (2*(k+2)+1)) _) with h|h
  · exact h
  have h6 := Nat.le_of_dvd h5 (Nat.gcd_dvd_left _ (2*(k+2)+3))
  rw [show 2*(k+1)=2*k+1+1 by omega] at h2 h3
  rw [show 2*(k+2)=2*k+1+1+1+1 by omega] at h4 h5 h6 h
  omega


lemma oddReturn {K : ℕ} (hu : 0 < u)
    (hd : ∀ j ≥ K, Nat.gcd (sequence R u (2*j)) (2*j+2) ≠ 1)
    (he : ∀ n ≥ K, Nat.gcd (sequence R u n) (n+2) ≠ 1 →
      Nat.gcd (sequence R u (n+4)) (n+6) ≠ 1) (w : ℕ) (hw : K ≤ w)
    (hg : Nat.gcd (sequence R u (2*w+1)) (2*w+3) ≠ 1) : False := by
  obtain ⟨C,hC,hb⟩ := oddBound hd
  have chain (j : ℕ) : Nat.gcd (sequence R u (2*(w+2*j)+1)) (2*(w+2*j)+3) ≠ 1 := by
    induction j with
    | zero => simpa using hg
    | succ j ih =>
      have h := he (2*(w+2*j)+1) (by omega) ih
      rw [show 2*(w+2*(j+1))+1=2*(w+2*j)+1+4 by omega,
          show 2*(w+2*(j+1))+3=2*(w+2*j)+1+6 by omega]
      exact h
  have hc : Nat.Coprime (2*w+7) 4 := by
    have h : Nat.Coprime (2*w+7) 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
    exact h.mul_right h
  obtain ⟨p,hl,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (6*C+2*w+10) (by decide) hc
  change p % 4 = (2*w+7) % 4 at hm
  let j := (p-(2*w+7))/4
  have hpe : p = 2*(w+2*j+2)+3 := by
    have h1 := Nat.mod_add_div p 4
    have h2 := Nat.mod_add_div (2*w+7) 4
    dsimp [j]
    omega
  rw [hpe] at hp
  exact chain (j+1) (by
    have h := primeJump hu hC hd hb (k := w+2*j) (by omega) (by omega) hp (chain j)
    rwa [show w+2*(j+1)=w+2*j+2 by omega])

lemma evenBound {M : ℕ}
    (he : ∀ n ≥ M, Nat.gcd (sequence R u n) (n+2) ≠ 1 →
      Nat.gcd (sequence R u (n+4)) (n+6) ≠ 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 ∨
      sequence R u (2*k+5) ≤ sequence R u (2*k+1)) :
    ∃ K ≥ M, ∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  let D := sequence R u (2*M+1) + sequence R u (2*(M+1)+1)
  have upper (k : ℕ) (hk : M ≤ k) (ha : Nat.gcd (sequence R u (2*k)) (2*k+2) = 1) :
      sequence R u (2*k+1) ≤ D := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hc : k < M+2
      · rcases (show k=M ∨ k=M+1 by omega) with rfl|rfl <;> dsimp [D] <;> omega
      obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2, by omega⟩
      have hj : Nat.gcd (sequence R u (2*j)) (2*j+2) = 1 := by
        by_contra hn
        have := he (2*j) (by omega) hn
        rw [show 2*(j+2)=2*j+4 by omega] at ha
        exact this ha
      rw [show 2*(j+2)+1=2*j+5 by omega]
      exact ((hb j (by omega)).resolve_left (not_not.mpr hj)).trans
        (ih j (by omega) (by omega) hj)
  refine ⟨M+D, by omega, ?_⟩
  intro k hk ha
  have h := upper k (by omega) ha
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_pos ha] at h
  omega

theorem returns : ∀ R u N : ℕ, 0 < u →
    (∀ k ≥ N, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 ∨
      sequence R u (2*k+5) ≤ sequence R u (2*k+1)) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2*k+1)).gcd (2*k+3)) →
    ∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+4)).gcd (n+6) = 1 := by
  intro R u N hu hb hi M
  by_contra h
  have he (n : ℕ) (hn : M ≤ n) (hd : Nat.gcd (sequence R u n) (n+2) ≠ 1) :
      Nat.gcd (sequence R u (n+4)) (n+6) ≠ 1 := fun hc => h ⟨n,hn,hd,hc⟩
  obtain ⟨K,hK,hd⟩ := evenBound (R := R) (u := u) (M := N+M)
    (fun n hn => he n (by omega)) (fun k hk => hb k (by omega))
  obtain ⟨w,hw,hg⟩ := hi K (by omega)
  exact oddReturn hu hd (fun n hn => he n (by omega)) w hw (by omega)

end ReturnFour

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H1_R1_H1_R2.H1 :=
  ReturnFour.returns

