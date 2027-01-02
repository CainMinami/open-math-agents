import OMAStatements.S_mse_4934709_c2
import Mathlib

namespace GridLines

open OMA.S_mse_4934709_c2 Finset

lemma line_card (p v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Nat.card {q : Fin 3 → Fin 3 // OnLine p v q} ≤ 3 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hinj : Function.Injective (fun q : {q : Fin 3 → Fin 3 // OnLine p v q} => q.1 j) := by
    rintro ⟨q, t, ht⟩ ⟨q', t', ht'⟩ hqq
    simp only at hqq
    have htt : t = t' := by
      have e1 := ht j
      have e2 := ht' j
      rw [hqq] at e1
      have : t * v j = t' * v j := by linarith
      exact mul_right_cancel₀ hj this
    subst htt
    apply Subtype.ext
    funext i
    have e1 := ht i
    have e2 := ht' i
    have : ((q i : ℕ) : ℝ) = ((q' i : ℕ) : ℝ) := by rw [e1, e2]
    exact Fin.ext (by exact_mod_cast this)
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

lemma cover (m : ℕ) (p v : Fin m → Fin 3 → ℝ) (hv : ∀ k, v k ≠ 0)
    (hc : ∀ q : Fin 3 → Fin 3, ∃ k, OnLine (p k) (v k) q) : 9 ≤ m := by
  classical
  have hsub : (univ : Finset (Fin 3 → Fin 3)) ⊆
      univ.biUnion fun k => univ.filter fun q => OnLine (p k) (v k) q := by
    intro q _
    obtain ⟨k, hk⟩ := hc q
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨k, hk⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := (univ : Finset (Fin m)))
    (t := fun k => univ.filter fun q => OnLine (p k) (v k) q)
  have h3 : ∀ k ∈ (univ : Finset (Fin m)),
      (univ.filter fun q => OnLine (p k) (v k) q).card ≤ 3 := by
    intro k _
    have := line_card (p k) (v k) (hv k)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  have h4 := sum_le_card_nsmul (univ : Finset (Fin m)) _ 3 h3
  simp only [card_univ, Fintype.card_fin, Fintype.card_fun, smul_eq_mul] at h1 h4
  norm_num at h1
  omega

end GridLines

theorem OMA.solution : type_of% @OMA.S_mse_4934709_c2.main :=
  ⟨GridLines.line_card, GridLines.cover⟩
