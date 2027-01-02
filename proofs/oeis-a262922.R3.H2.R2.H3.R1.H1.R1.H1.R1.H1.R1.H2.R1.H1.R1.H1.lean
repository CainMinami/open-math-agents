import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a262922
namespace ReturnEven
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



lemma evenBound {M t : ℕ} (ht : 0 < t)
    (he : ∀ n ≥ M, Nat.gcd (sequence R u n) (n+2) ≠ 1 →
      Nat.gcd (sequence R u (n+2*t)) (n+2*t+2) ≠ 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 ∨
      sequence R u (2*k+1+2*t) ≤ sequence R u (2*k+1)) :
    ∃ K ≥ M, ∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  let D := ∑ i ∈ Finset.range (M+t), sequence R u (2*i+1)
  have upper (k : ℕ) (hk : M ≤ k) (ha : Nat.gcd (sequence R u (2*k)) (2*k+2) = 1) :
      sequence R u (2*k+1) ≤ D := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hc : k < M+t
      · exact Finset.single_le_sum (f:=fun i => sequence R u (2*i+1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)
      obtain ⟨j,rfl⟩ : ∃ j, k=j+t := ⟨k-t, by omega⟩
      have hj : Nat.gcd (sequence R u (2*j)) (2*j+2) = 1 := by
        by_contra hn
        have := he (2*j) (by omega) hn
        rw [show 2*(j+t)=2*j+2*t by omega] at ha
        exact this ha
      rw [show 2*(j+t)+1=2*j+1+2*t by omega]
      exact ((hb j (by omega)).resolve_left (not_not.mpr hj)).trans
        (ih j (by omega) (by omega) hj)
  refine ⟨M+D, by omega, ?_⟩
  intro k hk ha
  have h := upper k (by omega) ha
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_pos ha] at h
  omega

lemma loss {K k C : ℕ}
    (hd : ∀ j ≥ K, Nat.gcd (sequence R u (2*j)) (2*j+2) ≠ 1)
    (hb : ∀ j ≥ K, sequence R u (2*j+1) ≤ 2*j+C) (hc : R ≤ C)
    (hk : K ≤ k)
    (hf : Nat.gcd (sequence R u (2*k+1)) (2*k+3) ≠ 1) (i : ℕ) :
    2*k + 2^(i+1) * sequence R u (2*(k+i+1)+1) ≤ 2^(i+1) * (2*(k+i+1)+C) := by
  induction i with
  | zero =>
    have h0 := hb k hk
    have h1 := halve (n:=2*k+1) hf
    have h2 := halve (hd (k+1) (by omega))
    rw [show 2*(k+1)=2*k+1+1 by omega] at h2
    norm_num
    rw [show 2*(k+1)=2*k+1+1 by omega]
    omega
  | succ i ih =>
    have h1 := advance R u (2*(k+i+1)+1)
    have h2 := halve (hd (k+i+1+1) (by omega))
    rw [show 2*(k+i+1+1)=2*(k+i+1)+1+1 by omega] at h2
    have hh : 2 * sequence R u (2*(k+(i+1)+1)+1) ≤
        sequence R u (2*(k+i+1)+1) + 2*(k+i+1)+C+3 := by
      rw [show 2*(k+(i+1)+1)=2*(k+i+1)+1+1 by omega]
      omega
    rw [pow_succ _ (i+1)]
    nlinarith only [ih,Nat.mul_le_mul_left (2^(i+1)) hh,Nat.zero_le (2^(i+1))]

lemma coprimeReturn {K t w : ℕ} (hu : 0 < u) (ht : 0 < t)
    (hd : ∀ j ≥ K, Nat.gcd (sequence R u (2*j)) (2*j+2) ≠ 1)
    (he : ∀ n ≥ K, Nat.gcd (sequence R u n) (n+2) ≠ 1 →
      Nat.gcd (sequence R u (n+2*t)) (n+2*t+2) ≠ 1)
    (hw : K ≤ w) (hg : Nat.gcd (sequence R u (2*w+1)) (2*w+3) ≠ 1) :
    ¬ Nat.Coprime (2*w+3) (2*t) := by
  intro hco
  obtain ⟨C,hC,hb⟩ := oddBound hd
  have chain (j : ℕ) : Nat.gcd (sequence R u (2*(w+t*j)+1)) (2*(w+t*j)+3) ≠ 1 := by
    induction j with
    | zero => simpa using hg
    | succ j ih =>
      have h := he (2*(w+t*j)+1) (by omega) ih
      rw [show 2*(w+t*(j+1))+1=2*(w+t*j)+1+2*t by ring,
          show 2*(w+t*(j+1))+3=2*(w+t*j)+1+2*t+2 by ring]
      exact h
  obtain ⟨p,hl,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2^t*C+2*w+2*t+3) (by omega) hco
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show 2*w+3 ≤ p by omega)).mp hm.symm
  have hj' : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
  let k := w+t*j
  have heq : p = 2*(k+t)+3 := by
    dsimp [k]
    rw [Nat.mul_succ,mul_assoc] at hj
    omega
  have hf := loss hd hb hC (k:=k) (by dsimp [k];omega) (chain j) (t-1)
  rw [show k+(t-1)+1 = k+t by omega, Nat.sub_add_cancel ht, mul_add (2^t) _ C] at hf
  have hl' : sequence R u (2*(k+t)+1) < 2*(k+t)+3 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (2^t) (show 2*(k+t) ≤ sequence R u (2*(k+t)+1) by omega)
    omega
  rw [heq] at hp
  have hdo := chain (j+1)
  rw [show w+t*(j+1)=k+t by dsimp [k];ring] at hdo
  have hdiv := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (sequence R u (2*(k+t)+1)) _)
  have hlb := Nat.le_of_dvd (pos (R:=R) hu (2*(k+t)+1))
    (Nat.gcd_dvd_left _ (2*(k+t)+3))
  exact hl'.not_ge ((hdiv.resolve_left hdo) ▸ hlb)

lemma below {K t w : ℕ} (ht : 0 < t)
    (hd : ∀ j ≥ K, Nat.gcd (sequence R u (2*j)) (2*j+2) ≠ 1)
    (he : ∀ n ≥ K, Nat.gcd (sequence R u n) (n+2) ≠ 1 →
      Nat.gcd (sequence R u (n+2*t)) (n+2*t+2) ≠ 1)
    (hw : K ≤ w) (hg : Nat.gcd (sequence R u (2*w+1)) (2*w+3) ≠ 1) :
    ∃ B ≥ K, ∀ n ≥ B, n + 2^t * sequence R u (2*n+1) ≤ 2^t * (2*n) := by
  obtain ⟨C,hC,hb⟩ := oddBound hd
  have chain (j : ℕ) : Nat.gcd (sequence R u (2*(w+t*j)+1)) (2*(w+t*j)+3) ≠ 1 := by
    induction j with
    | zero => simpa using hg
    | succ j ih =>
      have h := he (2*(w+t*j)+1) (by omega) ih
      rw [show 2*(w+t*(j+1))+1=2*(w+t*j)+1+2*t by ring,
          show 2*(w+t*(j+1))+3=2*(w+t*j)+1+2*t+2 by ring]
      exact h
  refine ⟨w+2*t+2^t*C, by omega, ?_⟩
  intro n hn
  let j := (n-(w+1))/t
  let i := (n-(w+1))%t
  have hi : i < t := Nat.mod_lt _ ht
  have hn' : w+t*j+i+1 = n := by
    have h : i+t*j=n-(w+1) := Nat.mod_add_div _ _
    omega
  have h := loss hd hb hC (k:=w+t*j) (by omega) (chain j) i
  rw [hn', mul_add (2^(i+1)) _ C] at h
  have hpow : 2^(i+1) ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) hi
  have hC' := Nat.mul_le_mul_right C hpow
  have hlt : sequence R u (2*n+1) ≤ 2*n := by
    by_contra! hc
    have := Nat.mul_le_mul_left (2^(i+1)) hc.le
    omega
  have hdiff := Nat.mul_le_mul_left (2^t-2^(i+1)) hlt
  rw [Nat.sub_mul,Nat.sub_mul] at hdiff
  have := Nat.mul_le_mul_right (2*n) hpow
  omega
end ReturnEven

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro R u t N hu ht heven hodd
  by_cases h : ∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+2*t)).gcd (n+2*t+2) = 1
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨M,h⟩ := h
  have he (n : ℕ) (hn : M ≤ n) (hg : (sequence R u n).gcd (n+2) ≠ 1) :
      (sequence R u (n+2*t)).gcd (n+2*t+2) ≠ 1 := h n hn hg
  obtain ⟨K,hK,hd⟩ := ReturnEven.evenBound (R:=R) (u:=u) (M:=M+N) ht
    (fun n hn => he n (by omega)) (fun k hk => heven k (by omega))
  obtain ⟨w,hw,hg⟩ := hodd K (by omega)
  obtain ⟨B,hB,hb⟩ := ReturnEven.below ht hd (fun n hn => he n (by omega)) hw (by omega)
  refine ⟨B,fun k hk => hd k (by omega),?_,hb⟩
  intro k hk hco
  by_contra hg'
  exact ReturnEven.coprimeReturn hu ht hd (fun n hn => he n (by omega))
    (show K ≤ k by omega) hg' hco

