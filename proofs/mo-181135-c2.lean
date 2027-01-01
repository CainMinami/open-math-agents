import OMAStatements.S_mo_181135_c2

namespace OMA.S_mo_181135_c2
open Matrix Module Submodule
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}

private def L (d : Data n) : Mat n →ₗ[ℂ] Mat n where
  toFun x := ∑ j, d.A j * x * (d.B j)ᵀ
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

private def D (d : Data n) := L ⟨fun j => (d.A j)ᴴ, fun j => (d.B j)ᴴ, 0⟩

private def T (x : Mat n) : Mat n →ₗ[ℂ] ℂ :=
  traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ xᴴ

private lemma pos {x : Mat n} : T x x = 0 ↔ x = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff (A := x)

private lemma flip {x y : Mat n} (h : T x y = 0) : T y x = 0 := by
  simpa [T, ← trace_conjTranspose] using congrArg star h

private lemma adj (d : Data n) (x y : Mat n) : T (L d x) y = T x (D d y) := by
  simp [T, L, D, conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rfl

private def solveAux (d : Data n) : ℕ → Mat n → Mat n → Mat n → Mat n
  | 0, x, _, _ => x
  | k+1, x, r, p =>
    let q := op d p
    let a := dotF q r / dotF q q
    let s := r - a • q
    let t := dual d s
    let b := dotF q (op d t) / dotF q q
    solveAux d k (x + a • p) s (t - b • p)

private lemma doneAux (d : Data n) (k : ℕ) (x p : Mat n) : solveAux d k x 0 p = x := by
  induction k generalizing x p <;> simp [solveAux, dotF, *]

private lemma correct {d : Data n} (sol : ∃! y, op d y = d.F) (k : ℕ) (W : Submodule ℂ (Mat n))
    (x r p : Mat n) (res : r = d.F - L d x) (orth : ∀ w ∈ W, T r (L d w) = 0)
    (conj : ∀ w ∈ W, T (L d p) (L d w) = 0) (dir : D d r - p ∈ W)
    (closed : ∀ w ∈ W, D d (L d w) ∈ W ⊔ ℂ ∙ p) (budget : finrank ℂ (Mat n) ≤ finrank ℂ W + k) :
    op d (solveAux d k x r p) = d.F := by
  induction' k with k ih generalizing W x r p <;> obtain rfl | hr := eq_or_ne r 0
  all_goals try (rw [doneAux]; exact (sub_eq_zero.1 res.symm).symm)
  all_goals
    have h : T (L d p) r ≠ 0 := fun h => by
      have e := orth _ dir
      simp [flip h] at e
      have hz := pos.1 ((adj _ _ _).symm.trans (flip e))
      obtain ⟨y, hy, _⟩ := sol
      have eq : L d (y - x) = r := by rw [map_sub, res, ← hy]; rfl
      exact hr (pos.1 (by simpa only [eq, hz, map_zero] using adj d (y - x) r))
    have := finrank_lt_finrank_of_lt (left_lt_sup.2 fun le : ℂ ∙ p ≤ W =>
      h (flip (orth p (le (mem_span_singleton_self p)))))
  · have := (W ⊔ ℂ ∙ p).finrank_le; omega
  let q := L d p
  let a := T q r / T q q
  let s := r - a • q
  let t := D d s
  let b := T q (L d t) / T q q
  let u := t - b • p
  have hq : T q q ≠ 0 := fun e => h (flip (by rw [show L d p = 0 from pos.1 e, map_zero]))
  have c (z) : T q (z - (T q z / T q q) • q) = 0 := by simp [hq]
  have hp : p ∈ W ⊔ ℂ ∙ p := mem_sup_right (mem_span_singleton_self p)
  have hs : ∀ w ∈ W ⊔ ℂ ∙ p, T s (L d w) = 0 :=
    sup_le (c := comap (L d) (LinearMap.ker (T s)))
      (fun w hw => flip (by simp [s, q, flip (orth w hw), flip (conj w hw)]))
      ((span_singleton_le_iff_mem _ _).2 (flip (c r)))
  refine ih (W ⊔ ℂ ∙ p) (x + a • p) s u (by simp [s, q, res, sub_sub]) hs ?_
    (by change t - (t - b • p) ∈ _; rw [sub_sub_cancel]; exact smul_mem _ b hp) ?_ (by omega)
  · exact sup_le (c := comap (L d) (LinearMap.ker (T (L d u))))
      (fun w hw => flip (by
        have f : T (L d w) (L d t) = 0 :=
          flip ((adj _ _ _).trans (flip ((adj _ _ _).symm.trans (flip (hs _ (closed w hw))))))
        simp [u, f, flip (conj w hw)]))
      ((span_singleton_le_iff_mem _ _).2 (flip (by simpa only [u, q, map_sub, map_smul] using c (L d t))))
  · have hdq : D d q ∈ W ⊔ ℂ ∙ p ⊔ ℂ ∙ u := by
      refine (smul_mem_iff _ (div_ne_zero h hq : a ≠ 0)).1 ?_
      rw [show a • D d q = D d r - t by simp [t, s]]
      exact sub_mem (mem_sup_left ((sub_mem_iff_left _ hp).1 (mem_sup_left dir)))
        ((sub_mem_iff_left _ (mem_sup_left (smul_mem _ b hp))).1 (mem_sup_right (mem_span_singleton_self u)))
    exact sup_le (c := comap (D d ∘ₗ L d) (W ⊔ ℂ ∙ p ⊔ ℂ ∙ u)) (fun w hw => mem_sup_left (closed w hw))
      ((span_singleton_le_iff_mem _ _).2 hdq)

private lemma schedule (k : ℕ) : ∃ c ≤ k * (3 * denseCost n + 3 * updateCost n),
    ∀ (S : Set (Reg n)) (x r p : Reg n), x ∈ S → r ∈ S → p ∈ S →
      Program S (fun d => solveAux d k (x d) (r d) (p d)) c := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ _ hx _ _ => .ret hx⟩
  | succ k ih =>
    obtain ⟨c, hc, P⟩ := ih
    refine ⟨_, ?_, fun S x r p hx hr hp => .forward hp <| .plus (.inr hx) (.inl rfl) (.inr hr) (.inr hp) <|
      .minus (.inr (.inr hr)) (.inr (.inl rfl)) (.inr (.inr hr)) (.inr (.inl rfl)) <|
      .backward (.inl rfl) <| .forward (.inl rfl) <|
      .minus (.inr (.inl rfl)) (.inr (.inr (.inr (.inr (.inl rfl))))) (.inl rfl)
        (.inr (.inr (.inr (.inr (.inr hp))))) <|
      P _ _ _ _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inl rfl)))) (.inl rfl)⟩
    linarith

end
end OMA.S_mo_181135_c2

open OMA.S_mo_181135_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_181135_c2.main := by
  intro n
  obtain ⟨c, hc, P⟩ := schedule (n := n) (n^2)
  refine ⟨fun d => solveAux d (n^2) 0 d.F (dual d d.F), denseCost n + c,
    .backward (x := Data.F) (by simp) (P _ 0 Data.F _ (by simp) (by simp) (Set.mem_insert _ _)), ?_,
    fun d sol => ?_⟩
  · obtain rfl | hn := n.eq_zero_or_pos
    · simpa [denseCost, updateCost] using hc
    have h (m) (h : m ≤ 5 := by omega) : n^m ≤ n^5 := Nat.pow_le_pow_right hn h
    rw [denseCost, updateCost] at *
    linarith [h 2, h 3, h 4]
  · refine correct sol _ ⊥ _ _ _ ?_ ?_ ?_ ((Submodule.mem_bot ℂ).2 (sub_self _)) ?_ ?_ <;> simp [Module.finrank_matrix, sq]
