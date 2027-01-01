import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open Equiv Equiv.Perm Finset

lemma supported_cheap {n d b : ℕ} (x c : Fin n → Fin n → ℕ)
    (hout : ∀ i, (∑ j, x i j) = d) (hinc : ∀ j, (∑ i, x i j) = d)
    (hcost : 2 * (∑ i, ∑ j, c i j * x i j) < d * b) :
    ∃ p : Perm (Fin n), (∀ i, x i (p i) ≠ 0) ∧ 2 * (∑ i, c i (p i)) < b := by
  have hd : (0 : ℚ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hcost))
  let g i j := 2 * c i j + if x i j = 0 then b else 0
  have hg : ∑ i, ∑ j, g i j * x i j < d * b := by
    simpa +contextual [g, add_mul, mul_assoc, ← mul_sum] using hcost
  have hM : (Matrix.of fun i j => (x i j : ℚ) / d) ∈ doublyStochastic ℚ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩ <;>
      simp [← sum_div, ← Nat.cast_sum, hout, hinc, hd.ne'] <;> positivity
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ := ((∑ i, ∑ j, (g i j : ℚ) • Matrix.entryLinearMap ℚ ℚ i j).concaveOn
    convex_univ).exists_le_of_mem_convexHull (Set.subset_univ _)
    (doublyStochastic_eq_convexHull_permMatrix.le hM)
  simp [← mul_div_assoc, ← sum_div, le_div_iff₀ hd, PEquiv.toMatrix_apply] at h
  have : ∑ i, g i (σ i) < b := lt_of_mul_lt_mul_right (a := d)
    (by rw [mul_comm b]; exact lt_of_le_of_lt (mod_cast h) hg) (Nat.zero_le _)
  refine ⟨σ, fun i hi => ?_, ?_⟩
  · have := (single_le_sum (fun j _ => Nat.zero_le (g j (σ j))) (mem_univ i)).trans_lt this
    simp [g, hi] at this
  · rw [mul_sum]
    exact (sum_le_sum fun i _ => Nat.le_add_right _ _).trans_lt this

lemma cycle_mono {n : ℕ} (p q : Perm (Fin n))
    (hsep : ∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j)
    {x y} (hxy : p.SameCycle x y) : (q * p).SameCycle x y := by
  obtain ⟨u, hxu, h⟩ : ∃ u, p.SameCycle x u ∧ ∀ v, p.SameCycle u v → q v ≠ v → v = u := by
    by_cases hex : ∃ u, p.SameCycle x u ∧ q u ≠ u
    · obtain ⟨u, hxu, hu⟩ := hex
      exact ⟨u, hxu, fun v hv hqv => hsep v u hqv hu hv.symm⟩
    · exact ⟨x, .rfl, fun v hv hqv => (hex ⟨v, hv, hqv⟩).elim⟩
  have walk (i) (hi : p.SameCycle u i) : (q * p).SameCycle u i := by
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    clear hi
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hw : q (p ((p ^ k) u)) = p ((p ^ k) u)
      · simpa [hw] using sameCycle_apply_right.2 ih
      · rw [h _ (sameCycle_apply_right.2 (sameCycle_pow_right.2 .rfl)) hw]
  exact (walk x hxu.symm).symm.trans (walk y (hxu.symm.trans hxy))

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
by
  intro n d b x c hout hinc hdiag hcost
  obtain ⟨p₀, hs, hc⟩ := supported_cheap x c hout hinc hcost
  refine ⟨⟨p₀, hs, hc⟩, ?_⟩
  obtain ⟨p, ⟨hf, hpc⟩, hmax⟩ :=
    (Set.toFinite {p : Perm (Fin n) | (∀ i, p i ≠ i) ∧ 2 * (∑ i, c i (p i)) < b}).exists_maximalFor
      SameCycle.setoid _ ⟨p₀, fun i h => hs i (by rw [h, hdiag]), hc⟩
  refine ⟨p, hf, hpc, fun q hq hsep => ?_⟩
  by_contra! hlt
  have hle := hmax ⟨fun i h => hf i (hsep (p i) i (fun e => hf i (e.symm.trans h))
    (fun e => hf i (q.injective (h.trans e.symm))) (sameCycle_apply_left.2 .rfl)), hlt⟩
    fun _ _ => cycle_mono p q hsep
  obtain ⟨a, ha⟩ := not_forall.1 (mt Equiv.ext hq)
  have h := sameCycle_apply_right.2 (cycle_mono p q hsep (sameCycle_symm_apply_right.2 (.refl p a)))
  rw [Perm.mul_apply, p.apply_symm_apply] at h
  exact ha (hsep a (q a) ha (fun e => ha (q.injective e)) (hle h)).symm

end
