import OMAReductions.R_oeis_a347668_R1_H2_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 Function

/- The one-step test and visit equivalence also apply to the sibling
parity problem. Here they isolate the two odd endpoints. -/
private theorem finite_of_high {x e : ℕ} (h : (e:ℤ) ≤ L x) : ∃ j, collatz^[j] x = 1 := by
  classical
  by_contra no
  rw [L,dif_neg no] at h
  omega

private theorem positive_next {x : ℕ} (pos : 1 ≤ x) : 1 ≤ collatz x := by
  unfold collatz
  split <;> omega

private theorem next_iff (x e : ℕ) (pos : 1 ≤ x) (large : 2 ≤ e) (fin : ∃ j, collatz^[j] x = 1)
    (one : x = 1 → 3 ≤ e) :
    ((e:ℤ) ≤ L x ↔ 2^e ∣ x ∨ (e:ℤ) ≤ L (collatz x)) := by
  have h4 : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) large
  by_cases ex : x = 1
  · subst x
    have s := one rfl
    have h := power_height 0
    have j := power_height 2
    change L 1 = 0 at h
    change L 4 = 2 at j
    have nd : ¬ 2^e ∣ 1 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 1) d; omega
    rw [h,show collatz 1 = 4 by rfl,j]
    omega
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
  have odd := Nat.odd_iff.mp hu
  have t := term_iter fin k
  rw [scale_iter] at t
  have iffPow : 2^e ∣ 2^k*u ↔ e ≤ k := by
    constructor
    · intro dv
      by_contra! lt
      have h := (Nat.pow_dvd_pow 2 (show k+1 ≤ e by omega)).trans dv
      rw [pow_succ] at h
      have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h
      omega
    · intro le
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ le) _
  rw [iffPow]
  cases k with
  | zero =>
    simp only [pow_zero,one_mul] at *
    have tn := term_next fin
    rw [collatz,if_neg (by omega)] at tn ⊢
    rw [odd_height (by omega : 1 < u) odd tn]
    omega
  | succ k =>
    have step : collatz (2^(k+1)*u) = 2^k*u := by
      rw [pow_succ',mul_assoc,collatz,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [step,dyadic_height odd t,dyadic_height odd t]
    omega

private theorem visits :
  ∀ m e : ℕ, 1 ≤ m → 3 ≤ e → (∃ j, collatz^[j] m = 1) →
    ((e:ℤ) ≤ L m ↔ ∃ i, 2^e ∣ collatz^[i] m) := by
  intro m e pos high term
  constructor
  · obtain ⟨j,hj⟩ := term
    induction j generalizing m with
    | zero =>
      change m = 1 at hj
      subst m
      have h := power_height 0
      change L 1 = 0 at h
      omega
    | succ j ih =>
      have iffH := next_iff m e pos (by omega) ⟨j+1,hj⟩ (fun _ => high)
      rw [iterate_succ_apply] at hj
      intro h
      rcases iffH.mp h with dv | tail
      · exact ⟨0,dv⟩
      obtain ⟨i,hi⟩ := ih _ (positive_next pos) hj tail
      exact ⟨i+1,by rwa [iterate_succ_apply]⟩
  · rintro ⟨i,hi⟩
    induction i generalizing m with
    | zero =>
      exact (next_iff m e pos (by omega) term (fun _ => high)).mpr (Or.inl hi)
    | succ i ih =>
      rw [iterate_succ_apply] at hi
      exact (next_iff m e pos (by omega) term (fun _ => high)).mpr
        (Or.inr (ih _ (positive_next pos) (term_next term) hi))

theorem OMA.solution : OMA.R_oeis_a347668_R1_H2_R1.H3 := by
  intro m e pm high
  constructor
  · rintro ⟨odd,h⟩
    have fin := finite_of_high h
    have ex := (visits m e pm high fin).mp h
    let t := Nat.find ex
    have nz : t ≠ 0 := by
      intro z
      have dv : 2^e ∣ collatz^[t] m := Nat.find_spec ex
      rw [z,iterate_zero_apply] at dv
      have d : 2 ∣ m := (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)).trans dv
      have := Nat.odd_iff.mp odd
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have dv : 2^e ∣ collatz^[t] m := Nat.find_spec ex
    obtain ⟨u,hu⟩ := dv
    have term := term_iter (term_iter fin t) e
    rw [hu,scale_iter] at term
    refine ⟨collatz^[k] m,u,⟨k,rfl⟩,?_,term⟩
    have pre : ¬ 2^e ∣ collatz^[k] m := Nat.find_min ex (show k < t by omega)
    rw [hk,iterate_succ_apply',collatz] at hu
    split at hu
    · have eq : collatz^[k] m = 2*(2^e*u) := by omega
      exact (pre (by rw [eq,mul_left_comm];exact dvd_mul_right _ _)).elim
    · exact hu
  · rintro ⟨z,u,⟨i,hi⟩,eq,⟨t,ht⟩⟩
    have dv : 2 ∣ 3*z+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_left (show 2 ∣ 2^e from Nat.pow_dvd_pow 2 (by omega : 1 ≤ e)) _
    have step : collatz^[i+1] m = 2^e*u := by
      rw [iterate_succ_apply',hi,collatz,if_neg (by omega)]
      exact eq
    have fin : ∃ j, collatz^[j] m = 1 := by
      refine ⟨t+e+(i+1),?_⟩
      rw [iterate_add_apply,step,iterate_add_apply,scale_iter,ht]
    exact (visits m e pm high fin).mpr ⟨i+1,by rw [step];exact dvd_mul_right _ _⟩
