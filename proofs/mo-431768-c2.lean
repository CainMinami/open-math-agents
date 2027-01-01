import OMAStatements.S_mo_431768_c2

open Filter Topology RCLike OMA.S_mo_431768_c2
open scoped ComplexConjugate

namespace GrothendieckCriterion
noncomputable section

variable {𝕂 : Type} [RCLike 𝕂]

private def den (r : ℝ) (u : 𝕂) := 1 + r ^ 2 * ‖u‖ ^ 2

private lemma den_pos (r : ℝ) (u : 𝕂) : 0 < den r u := by
  unfold den
  positivity

private def perturb (r : ℝ) (s u : 𝕂) : Fin 2 → 𝕂 :=
  ![ofReal ((1 - r ^ 2 * ‖u‖ ^ 2) / den r u) * s, ofReal (2 * r / den r u) * u]

private lemma unit_perturb (r : ℝ) (s u : 𝕂) (hs : ‖s‖ = 1) :
    ∑ k, ‖perturb r s u k‖ ^ 2 = 1 := by
  simp only [Fin.sum_univ_two, perturb, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, hs, RCLike.norm_ofReal, mul_pow, sq_abs, one_pow, mul_one]
  have hd := (den_pos r u).ne'
  field_simp
  unfold den
  ring

private lemma scale_entry (a x y : 𝕂) (b c : ℝ) :
    entry a ((b : 𝕂) * x) ((c : 𝕂) * y) = b * c * entry a x y := by
  unfold entry
  rw [map_mul (starRingEnd 𝕂), conj_ofReal, show a * (↑b * conj x) * (↑c * y) =
    ((b * c : ℝ) : 𝕂) * (a * conj x * y) by rw [ofReal_mul]; ring, re_ofReal_mul]

private lemma gap (a s t u v : 𝕂) (r : ℝ) :
    entry a s t - (∑ k, entry a (perturb r s u k) (perturb r t v k)) =
      2 * r ^ 2 * (blockTerm a s t u v / (den r u * den r v)) := by
  simp only [Fin.sum_univ_two, perturb, Matrix.cons_val_zero, Matrix.cons_val_one,
    scale_entry, blockTerm]
  have hu := (den_pos r u).ne'
  have hv := (den_pos r v).ne'
  field_simp
  unfold den
  ring

private lemma extractPSD {m n : ℕ} (M : Fin m → Fin n → 𝕂)
    (s : Fin m → 𝕂) (t : Fin n → 𝕂) (hs : ∀ i, ‖s i‖ = 1) (ht : ∀ j, ‖t j‖ = 1)
    (h : ∀ (x : Fin m → Fin 2 → 𝕂) (y : Fin n → Fin 2 → 𝕂),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
      (∑ i, ∑ j, ∑ k, entry (M i j) (x i k) (y j k)) ≤
        ∑ i, ∑ j, entry (M i j) (s i) (t j))
    (u : Fin m → 𝕂) (v : Fin n → 𝕂) :
    0 ≤ ∑ i, ∑ j, blockTerm (M i j) (s i) (t j) (u i) (v j) := by
  let F := fun r : ℝ => ∑ i, ∑ j,
    blockTerm (M i j) (s i) (t j) (u i) (v j) / (den r (u i) * den r (v j))
  have hc : Continuous F := by
    unfold F
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.div (by unfold den; fun_prop)
      (fun r => mul_ne_zero (den_pos r _).ne' (den_pos r _).ne')
  have hz : 0 ≤ F 0 := by
    apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    have hb := sub_nonneg.mpr (h (fun i => perturb r (s i) (u i))
      (fun j => perturb r (t j) (v j)) (fun i => unit_perturb _ _ _ (hs i))
      (fun j => unit_perturb _ _ _ (ht j)))
    simp only [← Finset.sum_sub_distrib, gap] at hb
    have hm : 0 ≤ 2 * r ^ 2 * F r := by
      simpa only [F, Finset.mul_sum] using hb
    exact nonneg_of_mul_nonneg_right hm (by positivity)
  simpa [F, den] using hz

end
end GrothendieckCriterion

open GrothendieckCriterion

theorem OMA.solution : type_of% @OMA.S_mo_431768_c2.main := by
  intro 𝕂 inst m n M
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨s, t, hs, ht, extractPSD M s t hs ht (h 2)⟩
  · rintro ⟨s, t, hs, ht, h⟩
    refine ⟨s, t, hs, ht, ?_⟩
    intro d x y hx hy
    have hp : 0 ≤ ∑ i, ∑ j, ∑ k,
        blockTerm (M i j) (s i) (t j) (x i k) (y j k) := by
      conv_rhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_nonneg fun k _ => h (fun i => x i k) (fun j => y j k)
    simp only [blockTerm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, hx, hy] at hp
    simp only [← Finset.sum_mul] at hp
    linarith
