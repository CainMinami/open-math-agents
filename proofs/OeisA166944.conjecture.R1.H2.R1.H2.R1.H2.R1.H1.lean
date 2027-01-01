import OMAReductions.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1

/-! An upper barrier, a divisibility test for both endpoints, and continuation up to an alignment. Based on the gap lemmas in the rescue by worker w. The upper estimate also occurs in the reduction R2.H2.R2 by @yuyongsh. -/

namespace OMA.P_OeisA166944_gap

open OeisA166944 OMA.R_OeisA166944_conjecture_R1_H2_R1

lemma gap_nonneg (k : ℕ) : 2 * k ≤ a (k + 1) := by
  have := barrier k
  omega

lemma gap_parity (k : ℕ) (hk : 1 ≤ k) : (a (k + 1) - 2 * k) % 2 = (k + 1) % 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp := parity j
  have hb := gap_nonneg (j + 1)
  rw [show j + 1 + 1 = j + 2 by omega] at hb ⊢
  omega

end OMA.P_OeisA166944_gap

namespace OMA.P_OeisA166944_gap
open OeisA166944 OMA.R_OeisA166944_conjecture_R1_H2_R1

/-- The reflected barrier. The only potentially problematic odd case would
put an even value at three times an odd argument. -/
lemma upper (m : ℕ) : a (m+1) ≤ 3*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    change a (m+2) ≤ 3*(m+2)
    have hg := d_dvd_pred m
    have h : a (m+2) = a (m+1) + d (m+2) := a_succ _
    rcases Nat.mod_two_eq_zero_or_one (m+2) with he|ho
    · have hd := (d_dvd_index_even m he).mul_left 3
      have := Nat.le_of_dvd (by omega : 0 < 3*(m+2)-a (m+1)) (Nat.dvd_sub hd hg)
      omega
    · have hd := (d_dvd_index_odd m ho).mul_left 3
      have hp : a (m+1) % 2 = 0 := by
        obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
        have hh := parity j
        rw [show j+1+1=j+2 by omega] at *
        omega
      rcases lt_trichotomy (a (m+1)) (3*m) with hl|he|hu
      · have := Nat.le_of_dvd (by omega : 0 < 3*m-a (m+1)) (Nat.dvd_sub hd hg)
        omega
      · omega
      · have := Nat.le_of_dvd (by omega : 0 < a (m+1)-3*m) (Nat.dvd_sub hg hd)
        omega


lemma next_even (m p : ℕ) (hp : 0 < p) :
    ∃ j, m < j ∧ j ≤ m + 2*p ∧ j%2 = 0 ∧ p ∣ j := by
  have h := Nat.mod_add_div m (2*p)
  have ht := Nat.mod_lt m (by omega : 0 < 2*p)
  refine ⟨2*p * (m/(2*p)+1), ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]; omega
  · rw [Nat.mul_succ]; omega
  · rw [mul_assoc]; omega
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma next_odd (m p : ℕ) (hp : p.Prime) (ho : p%2=1) (hm : 2 ≤ m) :
    ∃ j, m < j ∧ j ≤ m + 2*p ∧ j%2 = 1 ∧ p ∣ j-2 := by
  have h2 := hp.two_le
  obtain ⟨i,hi,hu,he,hd⟩ := next_even (m+p-2) p hp.pos
  refine ⟨i-p+2,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel]
  exact Nat.dvd_sub hd (dvd_refl _)

lemma affine_step {c j : ℕ} (hj : 2 ≤ j) (hc : 2 ≤ c)
    (hv : a (j-1) = j-1+c) :
    d j = if j%2=0 then Nat.gcd j (c-1) else Nat.gcd (j-2) (c+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
  rw [show k+2-1=k+1 by omega] at hv
  split_ifs with h
  · rw [d_even k h,hv, show k+1+c=k+2+(c-1) by omega, Nat.gcd_self_add_right]
  · rw [d_odd k (by omega),hv, show k+1+c=k+(c+1) by omega, Nat.gcd_self_add_right,
      show k+2-2=k by omega]

lemma unit_affine {m c s : ℕ} (ha : a m = m+c)
    (h : ∀ i, m < i → i ≤ m+s → d i = 1) {j : ℕ} (hl : m ≤ j) (hu : j ≤ m+s) :
    a j = j+c := by
  have e := unit_run m (j-m) (by intro i hi hj; apply h _ hi; omega)
  rw [Nat.add_sub_of_le hl,ha] at e
  omega

lemma detect_twins {m c L : ℕ} (hm : 2 ≤ m) (hc : 5 ≤ c) (he : c%2 = 0)
    (ha : a m = m+c) (hw : c+1 < (L+1)^2)
    (h : ∀ i, m < i → i ≤ m+2*L → d i = 1) :
    (c-1).Prime ∧ (c+1).Prime := by
  have hg (j : ℕ) (hl : m < j) (hu : j ≤ m+2*L) :
      (if j%2=0 then Nat.gcd j (c-1) else Nat.gcd (j-2) (c+1)) = 1 := by
    rw [← affine_step (j:=j) (c:=c) (by omega) (by omega) (unit_affine ha h (by omega) (by omega))]
    exact h j hl hu
  have small (x : ℕ) (h1 : 2 ≤ x) (hx : x ≤ c+1) (hn : ¬ x.Prime) :
      x.minFac ≤ L := by
    have hu := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    by_contra! ht
    have hb := Nat.pow_le_pow_left (show L+1 ≤ x.minFac by omega) 2
    omega
  constructor
  · by_contra hn
    have hp := Nat.minFac_prime (by omega : c-1 ≠ 1)
    have hs := small (c-1) (by omega) (by omega) hn
    obtain ⟨j,hl,hu,hj,hd⟩ := next_even m _ hp.pos
    have hj' := hg j hl (by omega)
    rw [if_pos hj] at hj'
    have hh := Nat.dvd_gcd hd (Nat.minFac_dvd (c-1))
    rw [hj'] at hh
    exact hp.ne_one (Nat.dvd_one.mp hh)
  · by_contra hn
    have hp := Nat.minFac_prime (by omega : c+1 ≠ 1)
    have hs := small (c+1) (by omega) (by omega) hn
    have hodd := odd_dvd_of_odd (by omega : (c+1)%2=1) (Nat.minFac_dvd _)
    obtain ⟨j,hl,hu,hj,hd⟩ := next_odd m _ hp hodd hm
    have hj' := hg j hl (by omega)
    rw [if_neg (by omega)] at hj'
    have hh := Nat.dvd_gcd hd (Nat.minFac_dvd (c+1))
    rw [hj'] at hh
    exact hp.ne_one (Nat.dvd_one.mp hh)

lemma freeze {m c : ℕ} (hm : 2 ≤ m) (hc : 5 ≤ c) (ha : a m = m+c)
    (hl : m ≤ c+2) (he : c%2=0) (ht : (c-1).Prime ∧ (c+1).Prime) :
    a (c+1+1) = 2*(c+1) := by
  have all (j : ℕ) (hj : m ≤ j) (hu : j ≤ c+2) : a j = j+c := by
    induction j, hj using Nat.le_induction with
    | base => exact ha
    | succ j hj ih =>
      have hv := ih (by omega)
      have hd := affine_step (show 2 ≤ j+1 by omega) (by omega : 2 ≤ c)
        (by simpa using hv)
      have hg : d (j+1) = 1 := by
        rw [hd]
        split_ifs with h
        · have hnd : ¬(c-1) ∣ j+1 := by
            rintro ⟨u,hu'⟩
            have h2 : u < 2 := by
              by_contra! hh
              have := Nat.mul_le_mul_left (c-1) hh
              omega
            interval_cases u <;> simp at hu'
            omega
          exact (ht.1.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one
        · have hnd := Nat.not_dvd_of_pos_of_lt
            (show 0 < j+1-2 by omega) (show j+1-2 < c+1 by omega)
          exact (ht.2.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one
      rw [a_succ,hv,hg]
      omega
  rw [all (c+1+1) (by omega) (by omega)]
  omega

lemma to_next {P m : ℕ} (hp : 139 ≤ P) (hl : P+2 ≤ m) (hu : 4*m ≤ 5*P)
    (run : ∀ i, m < i → i ≤ m+2*(2*P.sqrt+3) → d i = 1) :
    ∃ t : ℕ, P < t ∧ t%2 = 1 ∧ a (t+1) = 2*t ∧ 2*t ≤ 5*P+2 := by
  obtain ⟨k,hk⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  have hb := barrier (k+1)
  have hv := upper (k+1)
  have he := parity k
  rw [show k+1+1=m by omega] at hb hv
  rw [← hk] at he
  let c := a m - m
  have hc : 5 ≤ c := by unfold c; omega
  have ha : a m = m+c := by unfold c; omega
  have hw : c+1 < (2*P.sqrt+3+1)^2 := by
    have h : P < (P.sqrt+1)^2 := Nat.lt_succ_sqrt' P
    have hcu : 2*c ≤ 5*P := by omega
    nlinarith only [h,hcu,Nat.zero_le P.sqrt]
  have hc' : c%2=0 := by omega
  have ht := detect_twins (by omega : 2 ≤ m) hc hc' ha hw run
  refine ⟨c+1,by omega,by omega,freeze (by omega) hc ha (by omega) hc' ht,by omega⟩

end OMA.P_OeisA166944_gap

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro P m hp hl hu run
  exact OMA.P_OeisA166944_gap.to_next hp hl hu run

