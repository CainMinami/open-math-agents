import OMAStatements.S_mo_253831_c2
import Mathlib

namespace W2_253831

open OMA.S_mo_253831_c2 Matrix

lemma twin_ker {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) (h : ∀ v, G.Adj v u ↔ G.Adj v w) : G.adjMatrix ℚ *ᵥ twinVec u w = 0 := by
  funext v
  have hu := Matrix.mulVec_single (G.adjMatrix ℚ) u (1 : ℚ)
  have hw := Matrix.mulVec_single (G.adjMatrix ℚ) w (1 : ℚ)
  unfold twinVec
  rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
  have eu : (G.adjMatrix ℚ *ᵥ Pi.single u 1) v = if G.Adj v u then 1 else 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, SimpleGraph.adjMatrix_apply]
  have ew : (G.adjMatrix ℚ *ᵥ Pi.single w 1) v = if G.Adj v w then 1 else 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, SimpleGraph.adjMatrix_apply]
  rw [eu, ew]
  by_cases hv : G.Adj v u
  · rw [if_pos hv, if_pos ((h v).mp hv)]; ring
  · rw [if_neg hv, if_neg (fun hw => hv ((h v).mpr hw))]; ring

abbrev St (m : ℕ) := SimpleGraph.starGraph (none : Option (Fin (m + 1)))

lemma mulVec_none (m : ℕ) (x : Option (Fin (m + 1)) → ℚ) :
    ((St m).adjMatrix ℚ *ᵥ x) none = ∑ j, x (some j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply,
    SimpleGraph.starGraph_adj]

lemma mulVec_some (m : ℕ) (x : Option (Fin (m + 1)) → ℚ) (j : Fin (m + 1)) :
    ((St m).adjMatrix ℚ *ᵥ x) (some j) = x none := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply,
    SimpleGraph.starGraph_adj]

lemma ker_iff (m : ℕ) (x : Option (Fin (m + 1)) → ℚ) :
    (St m).adjMatrix ℚ *ᵥ x = 0 ↔ x none = 0 ∧ ∑ j, x (some j) = 0 := by
  constructor
  · intro h
    have h1 := congr_fun h none
    have h2 := congr_fun h (some 0)
    rw [mulVec_none] at h1
    rw [mulVec_some] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    funext v
    cases v with
    | none => rw [mulVec_none]; exact h2
    | some j => rw [mulVec_some]; exact h1

lemma twin_leaves (m : ℕ) (a c : Fin (m + 1)) :
    ∀ v, (St m).Adj v (some a) ↔ (St m).Adj v (some c) := by
  intro v
  cases v with
  | none => simp [SimpleGraph.starGraph_adj]
  | some j => simp [SimpleGraph.starGraph_adj]

lemma twinVec_apply {V : Type} [DecidableEq V] (u w v : V) :
    twinVec u w v = (if v = u then 1 else 0) - (if v = w then 1 else 0) := by
  simp [twinVec, Pi.single_apply]

end W2_253831

open W2_253831 OMA.S_mo_253831_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_253831_c2.main := by
  refine ⟨fun V _ _ G _ u w h => twin_ker G u w h, fun m => ?_⟩
  intro G e
  have hker : ∀ i, G.adjMatrix ℚ *ᵥ e i = 0 :=
    fun i => twin_ker (St m) _ _ (twin_leaves m _ _)
  refine ⟨ker_iff m, hker, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congr_fun hg (some i.succ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e,
      twinVec_apply] at this
    simpa [Fin.succ_ne_zero, Fin.succ_inj] using this
  · intro x hx
    obtain ⟨h1, h2⟩ := (ker_iff m x).mp hx
    rw [Fin.sum_univ_succ] at h2
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, twinVec_apply]
    cases v with
    | none => simp [h1]
    | some j =>
      refine Fin.cases ?_ (fun k => ?_) j
      · have hz : ∀ k : Fin m, ((0 : Fin (m + 1)) = k.succ) ↔ False :=
          fun k => ⟨fun h => Fin.succ_ne_zero k h.symm, False.elim⟩
        simp only [hz, if_false, if_true, Option.some.injEq]
        simp only [zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib]
        linarith
      · simp [Fin.succ_ne_zero, Fin.succ_inj]
