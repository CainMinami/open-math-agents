import OMAReductions.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1
import Mathlib

/-! Pack distinct large cofactors and the product of small factors separately. -/
open Finset

private lemma power_pack7918 (m k : ℕ) :
    m.factorial ^ k ∣ (k*m).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    have h := Nat.factorial_mul_factorial_dvd_factorial (show m ≤ k*m+m by omega)
    rw [Nat.add_sub_cancel] at h
    exact (Nat.mul_dvd_mul (dvd_refl _) ih).trans h

private lemma distinct_pack7918 (s : Finset ℕ) (u : ℕ → ℕ) (M : ℕ)
    (h : ∀ i ∈ s, 0 < u i ∧ u i ≤ M) (hi : Set.InjOn u ↑s) :
    (∏ i ∈ s, u i) ∣ M.factorial := by
  have hsub : s.image u ⊆ Ico 1 (M+1) := by
    intro x hx
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨(h i hm).1,Nat.lt_succ_of_le (h i hm).2⟩
  have hd := prod_dvd_prod_of_subset _ _ (fun x => x) hsub
  rw [prod_image hi, prod_Ico_id_eq_factorial] at hd
  exact hd

private lemma pack7918 (b k R : ℕ) (hb : 1 ≤ b) (hu : b+k < R^2)
    (hm : k+2*(k*R) ≤ b) (hcomp : ∀ i ∈ range k, ¬ (b+(i+1)).Prime) :
    (b+k).factorial ∣ b.factorial ^ 2 := by
  let s := range k
  let x := fun i : ℕ => b+(i+1)
  let a := fun i => (x i).minFac
  let u := fun i => x i / a i
  have he (i : ℕ) : a i * u i = x i := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have ha (i : ℕ) (hi : i ∈ s) : 2 ≤ a i ∧ a i ≤ R := by
    have hil := mem_range.mp hi
    have hxi : 2 ≤ x i := by dsimp [x]; omega
    have hsq : (a i)^2 ≤ x i := Nat.minFac_sq_le_self (by omega) (hcomp i hi)
    refine ⟨(Nat.minFac_prime (show x i ≠ 1 by omega)).two_le, ?_⟩
    by_contra! hh
    have hpow := Nat.pow_le_pow_left hh.le 2
    dsimp only [x] at hsq
    omega
  have hlarge (i : ℕ) (hi : i ∈ s) : k < u i ∧ u i ≤ b-k*R := by
    obtain ⟨hl,hs⟩ := ha i hi
    have hil := mem_range.mp hi
    constructor
    · by_contra! h
      have hbad := (he i).symm.le.trans (Nat.mul_le_mul hs h)
      dsimp [x] at hbad
      rw [Nat.mul_comm R k] at hbad
      omega
    · have hle := (Nat.mul_le_mul_right (u i) hl).trans (he i).le
      dsimp [x] at hle
      omega
  have hdvd (i : ℕ) : u i ∣ x i := ⟨a i, by rw [mul_comm,he]⟩
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i < j) : u i ≠ u j := by
    intro heq
    have hdiv : u i ∣ x j := heq.symm ▸ hdvd j
    have hlt : 0 < x j-x i := by dsimp [x]; omega
    have hle := Nat.le_of_dvd hlt (Nat.dvd_sub hdiv (hdvd i))
    have hg := (hlarge i hi).1
    have hj' := mem_range.mp hj
    dsimp [x] at hle
    omega
  have hi : Set.InjOn u ↑s := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i hi j hj h hij).elim
    · exact h
    · exact (sep j hj i hi h hij.symm).elim
  have h1 : (∏ i ∈ s, a i) ∣ (k*R).factorial := by
    have h := prod_dvd_prod_of_dvd (s:=s) a (fun _ => R.factorial)
      (fun i hi => Nat.dvd_factorial (by have hh := (ha i hi).1; omega) (ha i hi).2)
    rw [prod_const, show s.card = k by exact card_range _] at h
    exact h.trans (power_pack7918 R k)
  have h2 := distinct_pack7918 s u (b-k*R)
    (fun i hi => ⟨lt_of_le_of_lt (Nat.zero_le k) (hlarge i hi).1, (hlarge i hi).2⟩) hi
  have h3 := Nat.factorial_mul_factorial_dvd_factorial
    (show k*R ≤ b by omega)
  have h4 := (Nat.mul_dvd_mul h1 h2).trans h3
  rw [← prod_mul_distrib] at h4
  have heq : (b+1).ascFactorial k = ∏ i ∈ s, a i * u i := by
    rw [Nat.ascFactorial_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [he]
    dsimp [x]
    omega
  rw [← Nat.factorial_mul_ascFactorial, heq, pow_two]
  exact Nat.mul_dvd_mul (dvd_refl _) h4


theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1.H2 := by
  intro b hb hu hcomp
  apply pack7918 b 1818 (10^10) (by omega) _ _ hcomp
  · norm_num
    omega
  · norm_num
    omega
