import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1.H1 := by
  intro k p N hp hk pn S ok
  obtain ⟨t, eq⟩ : ∃ t, Nat.log p N = t+1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.log_pos hp.one_lt pn)).symm⟩
  let w := (p+1)/2
  let q := p^(t+1)
  let m := N/q+1
  have pp := hp.two_le
  have qp : 0 < q := pow_pos hp.pos _
  have pow_le : q ≤ N := by simp only [q, ← eq]; exact Nat.pow_log_le_self p (by omega)
  have large : N < m*q := by rw [mul_comm]; exact Nat.lt_mul_div_succ N qp
  have twice : m*q ≤ 2*N := by
    have := Nat.div_mul_le_self N q
    simp only [m, add_mul]
    omega
  have digit : ∀ x r, r < t+1 → x % q / p^r % p = x / p^r % p := by
    intro x r hr
    rw [show q = p^r * p^(t+1-r) from (pow_mul_pow_sub p hr.le).symm,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
  have size : S.card ≤ m*((k+1)*w^t) := by
    refine (card_le_card_of_injOn (fun x => (x/q, fun r : Fin (t+1) => x/p^(r:ℕ)%p))
      (t := range m ×ˢ Fintype.piFinset (Fin.cons (range (k+1)) fun _ => range w)) ?_ ?_).trans
      (by simp [Fin.prod_univ_succ])
    · intro x hx
      obtain ⟨lt,gt,⟨d,hd,a,ha⟩,no⟩ := ok x hx
      refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul qp).mpr (lt.trans large)),
        Fintype.mem_piFinset.mpr (Fin.cases ?_ fun j => ?_)⟩
      · rw [show x=d+p*a by omega]
        simp [Nat.mod_eq_of_lt (show d < p by omega), Nat.lt_succ_of_le hd]
      have rem : 2*(x%p^((j:ℕ)+2)) < p^((j:ℕ)+2) := by
        by_cases le : p^((j:ℕ)+2) ≤ 2*x
        · exact no _ (by omega) (Nat.le_log_of_pow_le hp.one_lt le)
        · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mod_le ..)) (by omega)
      rw [pow_succ p ((j:ℕ)+1), Nat.mod_mul] at rem
      have dig : 2*(x/p^((j:ℕ)+1)%p) < p := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^((j:ℕ)+1)))
        rw [mul_left_comm]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_add_left ..)) rem
      simp [w]
      omega
    · intro a _ b _ e
      obtain ⟨hd,hr⟩ := Prod.mk.inj e
      have := finFunctionFinEquiv.symm.injective (a₁ := ⟨a%q, Nat.mod_lt _ qp⟩)
        (a₂ := ⟨b%q, Nat.mod_lt _ qp⟩) (funext fun r => Fin.ext (by
          simpa [digit _ _ r.2] using congrFun hr r))
      rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hd, Fin.mk.inj this]
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have a : (S.card:ℝ) ≤ m*((k+1)*(w:ℝ)^t) := by exact_mod_cast size
  have b : (m:ℝ)*(p:ℝ)^(t+1) ≤ 2*(N:ℝ) := by exact_mod_cast twice
  have h : (w:ℝ) ≤ (3/4:ℝ)*p := by
    have d : 4*(w:ℝ) ≤ 3*p := by exact_mod_cast (show 4*w ≤ 3*p by omega)
    linarith
  rw [eq, Nat.add_sub_cancel, ← mul_div_assoc, le_div_iff₀ pos]
  calc
    _ ≤ m*((k+1)*((3/4:ℝ)*p)^t)*p := by grw [a, h]
    _ = (m*(p:ℝ)^(t+1))*((k+1)*(3/4:ℝ)^t) := by ring
    _ ≤ 2*(N:ℝ)*((k+1)*(3/4:ℝ)^t) := by gcongr
    _ = _ := by ring
