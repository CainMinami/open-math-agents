import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace ResetPlateau

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

variable {R u N T : ℕ} {d : ℕ → Fin (6*T+1)}

lemma boundedDeficit (hR : 150 < R) (hu : 0 < u)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x₀ : ℕ} (hz : (d x₀).val = 0) :
    ∀ x ≥ x₀, (d x).val * (N+x+2) ≤ T * sequence R u (N+x) + 6*T := by
  intro x hx
  induction x,hx using Nat.le_induction with
  | base => simp [hz]
  | succ x hx ih =>
    have hb : (d (x+1)).val ≤ 6*T := Nat.le_of_lt_succ (d (x+1)).isLt
    rw [show N + (x+1) = N+x+1 by omega]
    rcases lane_trichotomy hper haff hu x with ⟨g,hg⟩|hr
    · have hpos : 0 < g := by
        have h := hg 0
        rw [Nat.zero_mul, Nat.add_zero] at h
        exact h ▸ Nat.gcd_pos_of_pos_right _ (by omega)
      by_cases he : g = 1
      · subst g
        obtain ⟨h₁,h₂⟩ := lane_add hper haff hg
        have h₃ := Nat.mul_le_mul_left T (show 6 ≤ R by omega)
        rw [h₂]
        have heq : (d (x+1)).val * (N+x+1+2) =
            (d x).val * (N+x+2) + T*(N+x+2) + (d (x+1)).val := by rw [h₁]; ring
        rw [heq]
        linarith only [ih,h₃,hb]
      · have hg2 : 2 ≤ g := by omega
        obtain ⟨hd,hs⟩ := lane_div_step hper haff hg2 hg
        have hd' : g * (d (x+1)).val = (d x).val := by
          rw [hs,Nat.mul_div_cancel' hd]
        have hstep := hg 0
        rw [Nat.zero_mul,Nat.add_zero] at hstep
        have hm : g * sequence R u (N+x+1) = sequence R u (N+x) := by
          rw [OMA.S_oeis_a262922.sequence.eq_2 R u (N+x), if_neg (hstep.trans_ne he), hstep]
          apply Nat.mul_div_cancel'
          rw [← hstep]
          exact Nat.gcd_dvd_left _ _
        have hb' := Nat.le_of_lt_succ (d x).isLt
        apply le_of_mul_le_mul_left _ hpos
        rw [← hd',← hm] at ih
        rw [← hd'] at hb'
        nlinarith only [ih,hb',Nat.mul_le_mul_right T hg2]
    · rw [hr.2.1]
      simp

lemma trail (hR : 150 < R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x₀ x : ℕ} (hz : (d x₀).val = 0) (hx : x₀+24 ≤ x)
    (hp : 0 < (d x).val)
    (he : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    ∀ i ≤ 24, 2^i*(d x).val ≤ (d (x-i)).val ∧
      T * sequence R u (N+(x-i)) = (d (x-i)).val * (N+x+2) := by
  intro i hi
  induction i with
  | zero => simpa using he
  | succ i ih =>
    obtain ⟨hs,ha⟩ := ih (by omega)
    let y := x-(i+1)
    have hy : x-i = y+1 := by unfold y; omega
    have hy' : N+(y+1) = N+y+1 := by omega
    rw [hy] at hs ha
    rw [hy'] at ha
    change 2^(i+1)*(d x).val ≤ (d y).val ∧
      T * sequence R u (N+y) = (d y).val * (N+x+2)
    rcases lane_trichotomy hper haff hu y with ⟨g,hg⟩|hr
    · have hstep := hg 0
      rw [Nat.zero_mul,Nat.add_zero] at hstep
      by_cases h1 : g = 1
      · rw [h1] at hg
        obtain ⟨hd,hv⟩ := lane_add hper haff hg
        have hl := boundedDeficit hR hu hper haff hz y (by unfold y; omega)
        have hhi : (d (y+1)).val ≤ 6*T := Nat.le_of_lt_succ (d (y+1)).isLt
        have hdiff : (d (y+1)).val * (N+x+2) ≤
            (d (y+1)).val * (N+y+2+24) :=
          Nat.mul_le_mul_left _ (by unfold y; omega)
        rw [hd] at hhi hdiff ha
        rw [hv] at ha
        exfalso
        linarith only [ha,hhi,hdiff,hl,Nat.mul_le_mul_left T
          (show 151 ≤ R by omega),hT]
      · have hpos : 0 < g := hstep ▸ Nat.gcd_pos_of_pos_right _ (by omega)
        have hg2 : 2 ≤ g := by omega
        obtain ⟨hd,hs'⟩ := lane_div_step hper haff hg2 hg
        have hd' : g * (d (y+1)).val = (d y).val := by
          rw [hs',Nat.mul_div_cancel' hd]
        have hm : g * sequence R u (N+y+1) = sequence R u (N+y) := by
          rw [OMA.S_oeis_a262922.sequence.eq_2 R u (N+y), if_neg (hstep.trans_ne h1), hstep]
          apply Nat.mul_div_cancel'
          rw [← hstep]
          exact Nat.gcd_dvd_left _ _
        rw [← hd', ← hm]
        constructor
        · rw [pow_succ',mul_assoc]
          exact Nat.mul_le_mul hg2 hs
        · rw [mul_left_comm T,ha,mul_assoc]
    · have hh := hr.2.1
      have h : 0 < 2^i*(d x).val := by positivity
      omega

theorem sparseSlope (hR : 150 < R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x₀ x : ℕ} (hz : (d x₀).val = 0)
    (hp : 0 < (d x).val) (hnext : (d (x+1)).val = 0)
    (he : T * sequence R u (N+x) = (d x).val * (N+x+2)) :
    (∀ p : ℕ, p.Prime → p ≤ 24 → p ∣ T) ∧
      ∃ z b : ℕ, 0 < b ∧ 2^24*b ≤ 6*T ∧
        ∀ k : ℕ, T * sequence R u (z+k*T) = b * (z+k*T+2) := by
  let w := x + (x₀+24)*T
  have hw : x₀+24 ≤ w := by
    unfold w
    have := Nat.mul_le_mul_left (x₀+24) hT
    omega
  obtain ⟨hpw,_,hew⟩ := A262922.ResetLag.reset_add_mul_T hper haff hp hnext he (x₀+24)
  change 0 < (d w).val at hpw
  change T * sequence R u (N+w) = (d w).val * (N+w+2) at hew
  have hr := trail hR hu hT hper haff hz hw hpw hew
  constructor
  · intro p hpr hle
    obtain ⟨hbound,hval⟩ := hr p hle
    have hd : 0 < (d (w-p)).val :=
      lt_of_lt_of_le (by positivity) hbound
    have hm : 0 < p * (d (w-p)).val := Nat.mul_pos hpr.pos hd
    refine A262922.ResetLag.lane_prime_support hu hper haff (w-p) hm ?_ p hpr (dvd_mul_right _ _)
    rw [hval]
    rw [show N+w+2 = N+(w-p)+2+p by omega]
    ring
  · refine ⟨N+w,(d w).val,hpw, (hr 24 le_rfl).1.trans (Nat.le_of_lt_succ (d (w-24)).isLt),?_⟩
    intro k
    rw [affine hper haff w k]
    linear_combination hew

end ResetPlateau

theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro R u T N hr hu hT d hper haff x₀ x hz hp hn he
  exact ResetPlateau.sparseSlope hr hu hT hper haff hz hp hn he

