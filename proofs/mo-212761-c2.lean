import OMAStatements.S_mo_212761_c2

section
open Finset OMA.S_mo_212761_c2

/-- A sum over all permutations evaluated at two distinct points is the off-diagonal average. -/
private lemma perm_sum_pair {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → ℚ) {a b : α}
    (hab : a ≠ b) : ∑ σ : Equiv.Perm α, f (σ a) (σ b) =
      Fintype.card (Equiv.Perm α) * (∑ x, ∑ y, f x y - ∑ x, f x x) /
        (univ : Finset α).offDiag.card := by
  have h : ∀ p ∈ univ.offDiag, ∑ σ : Equiv.Perm α, f (σ p.1) (σ p.2) =
      ∑ σ : Equiv.Perm α, f (σ a) (σ b) := fun p hp => by
    obtain ⟨τ, h1, h2⟩ := MulAction.is_two_pretransitive_iff.1
      (Equiv.Perm.isMultiplyPretransitive α 2) hab (mem_offDiag.1 hp).2.2
    rw [← h1, ← h2]
    exact Equiv.sum_comp (Equiv.mulRight τ) fun σ => f (σ a) (σ b)
  rw [eq_div_iff (Nat.cast_ne_zero.2 (card_pos.2 ⟨(a, b), by simpa⟩).ne'), ← sum_product',
    ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag, add_sub_cancel_left,
    mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h, sum_comm, ← nsmul_eq_mul,
    ← card_univ, ← sum_const]
  exact sum_congr rfl fun σ _ => sum_equiv (σ.prodCongr σ) (by simp) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_212761_c2.main := by
  intro n m k e c hm
  congr 1
  have hd (h : Fin n → ℚ) : ∑ u, (degree e u : ℚ) * h u = ∑ s, h (ends e s) := by
    rw [← sum_fiberwise' univ (ends e) h]
    simp [degree]
  have hF (u v) : (if c u = c v then (degree e u : ℚ) *
        (if u = v then (degree e v : ℚ) - 1 else degree e v) / (2 * m - 1) else 0) =
      degree e u * (degree e v * (if c u = c v then 1 else 0) - if u = v then 1 else 0) /
        (2 * m - 1) := by
    split_ifs <;> simp_all [mul_sub]
  have h := fun i : Fin m => perm_sum_pair
    (fun s t => if c (ends e s) = c (ends e t) then (1 : ℚ) else 0)
    (show (i, false) ≠ (i, true) by simp)
  simp only [expected, expectedFormula, fraction, hF, ← sum_div, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, hd,
    ← sum_boole, offDiag_card] at h ⊢
  rw [sum_comm, Fintype.sum_congr _ _ h, sum_const, Nat.cast_sub (Nat.le_mul_self _)]
  simp
  field_simp

end
