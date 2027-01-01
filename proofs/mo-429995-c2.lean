import OMAStatements.S_mo_429995_c2

open OMA.S_mo_429995_c2

namespace WordProof

variable {m n : ℕ}

private lemma repeat_eval (v : List (Fin m)) (r : ℕ) (A : Tuple m n) :
    ((List.replicate r v).flatten.map A).prod = (v.map A).prod ^ r := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, pow_succ']

private lemma root_word (w : List (Fin m)) (hw : w ≠ []) :
    ∃ v : List (Fin m), primitive v ∧ ∃ r : ℕ, r ≠ 0 ∧
      ∀ A : Tuple m n, (w.map A).prod = (v.map A).prod ^ r := by
  by_cases h : primitive w
  · exact ⟨w, h, 1, one_ne_zero, fun A => (pow_one _).symm⟩
  unfold primitive at h
  push Not at h
  obtain ⟨v, r, he, hl⟩ := h hw
  have hv : v ≠ [] := by
    rintro rfl
    apply hw
    rw [he]
    clear he hl
    induction r with
    | zero => simp
    | succ r ih => simp [List.replicate_succ, ih]
  have hr : r ≠ 0 := by
    rintro rfl
    exact hw (by simpa using he)
  obtain ⟨u, hu, t, ht, H⟩ := root_word v hv
  exact ⟨u, hu, t * r, mul_ne_zero ht hr, fun A => by
    rw [he, repeat_eval, H A, pow_mul]⟩
termination_by w.length

private lemma change_basis (s : ℂ) (hs : s ≠ 0) (w : List (Fin m))
    (S : Subalgebra ℂ (Tuple m n → ℂ)) :
    (∀ k : ℕ, newton s w (k+1) ∈ S) ↔ (∀ k : ℕ, powerSum w (k+1) ∈ S) := by
  have scale (c : ℂ) {x : Tuple m n → ℂ} (hx : x ∈ S) : c • x ∈ S := S.smul_mem hx c
  constructor
  · intro H k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h := scale ((k : ℂ) + 1) (H k)
      have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [newton, smul_inv_smul₀ hn] at h
      have tail : (∑ i : Fin k, s ^ i.val •
          (powerSum w (i.val + 1) * newton s w (k - i.val))) ∈ S := by
        apply S.sum_mem
        intro i _
        apply scale
        apply S.mul_mem (ih i.val i.isLt)
        rw [show k - i.val = (k - i.val - 1) + 1 by omega]
        exact H _
      have q := scale (s ^ k)⁻¹ (S.sub_mem h tail)
      rw [add_sub_cancel_right, inv_smul_smul₀ (pow_ne_zero k hs)] at q
      exact q
  · intro H k
    suffices ∀ j : ℕ, newton s w j ∈ S from this _
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => rw [newton]; exact S.one_mem
      | succ j =>
        rw [newton]
        apply scale
        apply S.add_mem (scale _ (H j))
        apply S.sum_mem
        intro i _
        exact scale _ (S.mul_mem (H _) (ih _ (by omega)))

lemma presentation (m n : ℕ) (s : ℂ) (hs : s ≠ 0) :
    generators m n s = traceAlgebra m n := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro f ⟨w, hw, k, rfl⟩
    apply (change_basis s hs w (traceAlgebra m n)).mpr _ k
    intro j
    apply Algebra.subset_adjoin
    refine ⟨(List.replicate (j+1) w).flatten, ?_, ?_⟩
    · simp [List.replicate_succ, hw.1]
    · funext A
      simp only [powerSum, pow_one, repeat_eval]
  · apply Algebra.adjoin_le
    rintro f ⟨w, hw, rfl⟩
    obtain ⟨v, hv, r, hr, H⟩ := root_word (n := n) w hw
    cases r with
    | zero => contradiction
    | succ r =>
      have e : (powerSum w 1 : Tuple m n → ℂ) = powerSum v (r+1) := by
        funext A
        simp only [powerSum, pow_one, H A]
      rw [e]
      apply (change_basis s hs v (generators m n s)).mp _ r
      intro j
      exact Algebra.subset_adjoin ⟨v, hv, j, rfl⟩

lemma single (w : List (Fin 1)) : primitive w ↔ w = [0] := by
  have eq : ∀ l : List (Fin 1), l = (List.replicate l.length [0]).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a = 0 := Subsingleton.elim _ _
      simp only [List.length_cons, List.replicate_succ, List.flatten_cons,
        List.singleton_append, ha]
      exact congrArg (List.cons 0) ih
  constructor
  · intro h
    have hl := h.2 [0] w.length (eq w)
    have hp := List.length_pos_iff.mpr h.1
    have he := eq w
    rw [show w.length = 1 by simp at hl; omega] at he
    exact he
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro v r he
    cases v with
    | cons a v => simp
    | nil =>
      have hz : (List.replicate r ([] : List (Fin 1))).flatten = [] := by
        clear he
        induction r with
        | zero => rfl
        | succ r ih => simp [List.replicate_succ, ih]
      rw [hz] at he
      contradiction

end WordProof

theorem OMA.solution : type_of% @OMA.S_mo_429995_c2.main := by
  refine ⟨WordProof.single, ?_⟩
  intro m n
  exact ⟨WordProof.presentation m n (-1) (by norm_num),
    WordProof.presentation m n 1 one_ne_zero⟩

