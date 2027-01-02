import OMAReductions.R_oeis_a194943_R1_H2_R1
import Mathlib

/-! A singular Gram matrix cannot sample a full set of distinct nodes. -/

open OMA.S_oeis_a194943 Filter Real Finset Matrix

theorem OMA.solution : OMA.R_oeis_a194943_R1_H2_R1.H1 := by
  intro U S x m hm hd
  let M := Matrix.of fun i j : Fin m => ∑ p ∈ S, (x p : ℚ)^(i.val+j.val)
  obtain ⟨v,hv,he⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hd
  let f := fun p : ℕ => ∑ i : Fin m, (x p : ℚ)^i.val * v i
  have hz : (∑ p ∈ S, f p ^ 2) = 0 := by
    calc
      _ = ∑ i : Fin m, v i * (M.mulVec v) i := by
        simp only [f, sq, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, sum_mul, mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
      _ = 0 := by simp [he]
  have hz' := (sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (f p))).mp hz
  by_contra! hn
  let g := fun i : Fin m => (U.orderEmbOfFin hm i : ℚ)
  have hg : Function.Injective g := by
    intro i j h
    exact (U.orderEmbOfFin hm).injective (Nat.cast_injective (R := ℚ) h)
  apply hv
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hg
  intro j
  obtain ⟨p,hp,hpj⟩ := mem_image.mp (hn _ (U.orderEmbOfFin_mem hm j))
  unfold g
  rw [← hpj]
  exact sq_eq_zero_iff.mp (hz' p hp)
