import OMAReductions.R_oeis_a195465_R1_H1_R2
import Mathlib
open Finset
namespace ScaledCover0

lemma cover (n L : ℕ) (hn : 2 ≤ n) :
    ∃ Q a : ℕ, 0 < Q ∧ 0 < a ∧ (∀ i ≤ L, Nat.Coprime (a+i) Q) ∧
      ∀ z : ℕ, 0 < z → ∀ r : ℕ, n*(Q*z+a) < r → r < n*(Q*z+a+L) → ¬ r.Prime := by
  let A := (n*L).factorial
  let a := A*A
  let d (j : ℕ) := n*(A/j)*A+1
  let S := (Icc 1 (n*L)).filter fun j => ¬ n ∣ j
  let Q := ∏ j ∈ S, d j
  have hA : 0 < A := Nat.factorial_pos _
  have ha : 0 < a := Nat.mul_pos hA hA
  have hQ : 0 < Q := prod_pos fun j _ => Nat.succ_pos _
  have form (j : ℕ) (hj : j ∈ S) : j*d j = n*a+j ∧ 1 < d j := by
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have hd : j ∣ A := Nat.dvd_factorial hj1 hj2
    have he : j*(A/j) = A := Nat.mul_div_cancel' hd
    have hpos : 0 < A/j := Nat.div_pos (Nat.le_of_dvd hA hd) hj1
    constructor
    · dsimp [d,a]
      calc
        _ = n*(j*(A/j))*A+j := by ring
        _ = _ := by rw [he]; ring
    · unfold d
      exact Nat.lt_add_of_pos_left (by positivity)
  refine ⟨Q,a,hQ,ha,?_,?_⟩
  · intro i hi
    refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
    obtain ⟨hj',hnd⟩ := mem_filter.mp hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj'
    apply Nat.coprime_of_dvd'
    intro p hp hp1 hp2
    have h1 := dvd_mul_of_dvd_right hp1 n
    rw [mul_add] at h1
    have h2 := dvd_mul_of_dvd_right hp2 j
    rw [(form j hj).1] at h2
    have hne : j ≠ n*i := fun he => hnd ⟨i,he⟩
    have hi' := Nat.mul_le_mul_left n hi
    have hsmall : p ≤ n*L := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact (Nat.le_of_dvd (show 0 < n*a+n*i-(n*a+j) by omega)
          (Nat.dvd_sub h1 h2)).trans (by omega)
      · exact (Nat.le_of_dvd (show 0 < n*a+j-(n*a+n*i) by omega)
          (Nat.dvd_sub h2 h1)).trans (by omega)
    have hpa : p ∣ A := Nat.dvd_factorial hp.pos hsmall
    have hpd := Nat.dvd_sub hp2 (dvd_mul_of_dvd_right hpa (n*(A/j)))
    unfold d at hpd
    rwa [Nat.add_sub_cancel_left] at hpd
  · intro z hz r hr hl hp
    let j := r-n*(Q*z+a)
    have hr' : r = n*(Q*z+a)+j := by unfold j; omega
    have hj : 1 ≤ j := by unfold j; omega
    have hj' : j ≤ n*L := by rw [mul_add] at hl; omega
    by_cases hd : n ∣ j
    · have hh : n ∣ r := hr'.symm ▸ (dvd_add (dvd_mul_right n _) hd)
      have hh' := ((Nat.dvd_prime hp).mp hh).resolve_left (by omega)
      have := Nat.mul_le_mul_left n (show 1 ≤ Q*z+a by omega)
      omega
    have hmem : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hd⟩
    obtain ⟨he,hd'⟩ := form j hmem
    have he' : r = n*(Q*z)+j*d j := by rw [he,hr',mul_add,add_assoc]
    have hdQ : d j ∣ Q := dvd_prod_of_mem d hmem
    have hdr : d j ∣ r := by
      rw [he']
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdQ _) _) (dvd_mul_left _ _)
    have hh := ((Nat.dvd_prime hp).mp hdr).resolve_left (by omega)
    have := Nat.mul_pos (show 0 < n by omega) (Nat.mul_pos hQ hz)
    have := Nat.mul_le_mul_right (d j) hj
    omega

end ScaledCover0

theorem OMA.solution : OMA.R_oeis_a195465_R1_H1_R2.H1 := ScaledCover0.cover

