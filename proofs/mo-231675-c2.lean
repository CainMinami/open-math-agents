import OMAStatements.S_mo_231675_c2
open Polynomial
namespace OMA.S_mo_231675_c2
variable {n : ℕ}
private def Q (n h t : ℕ) := {q : Fin n → ℕ // (∑ i, q i) + h ≤ t}

private def slack (h t : ℕ) (ht : h ≤ t) :
    Q n h t ≃ {f : Fin (n+1) → ℕ // ∑ i, f i = t-h} where
  toFun q := ⟨Fin.cons (t-h-∑ i, q.val i) q.val, by
    have := q.property
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega⟩
  invFun f := ⟨fun i => f.val i.succ, by
    have hf := f.property
    rw [Fin.sum_univ_succ] at hf
    dsimp only; omega⟩
  left_inv q := by apply Subtype.ext; funext i; simp
  right_inv f := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      have hf := f.property
      rw [Fin.sum_univ_succ] at hf
      simp only [Fin.cons_zero]
      omega
    | succ i => simp

private theorem fiber (n h t : ℕ) (hh : h ≤ n) :
    Finite (Q n h t) ∧ Nat.card (Q n h t) = (t+n-h).choose n := by
  classical
  by_cases ht : h ≤ t
  · let e := (slack (n := n) h t ht).trans (Sym.equivNatSumOfFintype (Fin (n+1)) (t-h)).symm
    refine ⟨Finite.of_injective e e.injective, ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
      show n+1+(t-h)-1 = t+n-h by omega, ← Nat.choose_symm (show t-h ≤ t+n-h by omega),
      show t+n-h-(t-h) = n by omega]
  · let : IsEmpty (Q n h t) := ⟨fun q => by have := q.property; omega⟩
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (show t+n-h < n by omega)]
    exact ⟨inferInstance, rfl⟩

private theorem bound (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (r : ∀ i, Fin (d i)) :
    height d r ≤ n := by
  apply Nat.ceil_le.mpr
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [div_le_iff₀ (by exact_mod_cast hd i : (0 : ℚ) < d i), one_mul]
      exact_mod_cast (r i).isLt.le
    _ = _ := by simp

private theorem count (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (t : ℕ) :
    latticeCount d t = ∑ r : (∀ i, Fin (d i)), (t+n-height d r).choose n := by
  let : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  let e : ((∀ i, Fin (d i)) × (Fin n → ℕ)) ≃ (Fin n → ℕ) := {
    toFun := fun p i => (Nat.divModEquiv (d i)).symm (p.2 i, p.1 i)
    invFun := fun x => (fun i => (Nat.divModEquiv (d i) (x i)).2,
                        fun i => (Nat.divModEquiv (d i) (x i)).1)
    left_inv := by intro p; apply Prod.ext <;> funext i <;> simp only [Equiv.apply_symm_apply]
    right_inv := by intro x; funext i; exact (Nat.divModEquiv (d i)).symm_apply_apply (x i) }
  let P := fun (r : ∀ i, Fin (d i)) (q : Fin n → ℕ) => (∑ i, q i) + height d r ≤ t
  have he : ∀ p : ((∀ i, Fin (d i)) × (Fin n → ℕ)), P p.1 p.2 ↔ ∑ i, ((e p i : ℕ) : ℚ) / d i ≤ (t : ℚ) := by
    rintro ⟨r,q⟩
    have hs : (∑ i, ((e (r,q) i : ℕ) : ℚ) / d i) =
        ((∑ i, q i : ℕ) : ℚ) + ∑ i, ((r i).val : ℚ) / d i := by
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change (((q i * d i + (r i).val : ℕ) : ℚ) / d i) = _
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ (by exact_mod_cast (hd i).ne' : (d i : ℚ) ≠ 0)]
    rw [hs]
    change (∑ i, q i) + height d r ≤ t ↔ _
    have hn : 0 ≤ ∑ i, ((r i).val : ℚ) / d i := by positivity
    by_cases hq : (∑ i, q i) ≤ t
    · rw [Nat.add_comm, ← Nat.le_sub_iff_add_le hq, height, Nat.ceil_le, Nat.cast_sub hq]
      constructor <;> intro a <;> linarith
    · have ha : (t : ℚ) < ((∑ i, q i : ℕ) : ℚ) := by exact_mod_cast lt_of_not_ge hq
      constructor
      · intro a; omega
      · intro a; linarith
  let : ∀ r : (∀ i, Fin (d i)), Finite (Q n (height d r) t) :=
    fun r => (fiber n _ t (bound d hd r)).1
  unfold latticeCount
  have E : (Σ r : (∀ i, Fin (d i)), Q n (height d r) t) ≃
      {x : Fin n → ℕ // ∑ i, (x i : ℚ) / d i ≤ (t : ℚ)} :=
    (Equiv.subtypeProdEquivSigmaSubtype P).symm.trans (e.subtypeEquiv he)
  rw [← Nat.card_congr E, Nat.card_sigma]
  exact Finset.sum_congr rfl fun r _ => (fiber n _ t (bound d hd r)).2

end OMA.S_mo_231675_c2
open OMA.S_mo_231675_c2

theorem OMA.solution : type_of% @OMA.S_mo_231675_c2.main := by
  intro n d hd
  let A : ℚ[X] := ∑ r : (∀ i, Fin (d i)),
    (descPochhammer ℚ n).comp (X + C ((n : ℚ) - height d r))
  have hp : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨C (n.factorial : ℚ)⁻¹ * A, ?_, ?_⟩
  · intro t
    rw [eval_mul, eval_C, ← div_eq_inv_mul, div_eq_iff hp.ne', mul_comm _ (n.factorial : ℚ), count d hd, Nat.cast_sum, Finset.mul_sum]
    unfold A
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro r _
    have hh := bound d hd r
    rw [eval_comp, eval_add, eval_X, eval_C,
      show (t : ℚ) + (n - (height d r : ℚ)) = ((t+n-height d r : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : height d r ≤ t+n), Nat.cast_add]; ring,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · simp only [coeff_C_mul, A, finsetSum_coeff, weight, mul_pos_iff_of_pos_left (inv_pos.mpr hp)]
