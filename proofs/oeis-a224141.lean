import OMAStatements.S_oeis_a224141

-- Sum over pairs of initial rows. Prepending a row only needs the first two.
namespace OMAA224141Helpers

open OMA.S_oeis_a224141 Finset

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 3 → Fin 2

instance (u v w : R) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

abbrev tri (r s t : R) : Prop := TriOK r s t

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

abbrev compat (r s : R) : Prop := BlockOK r s

instance (u : R) : Decidable (LineOK u) := by unfold LineOK; infer_instance

abbrev ok (r : R) : Prop := LineOK r

abbrev Walk2 {n : ℕ} (x : Fin (n + 2) → R) : Prop :=
  (∀ i, ok (x i)) ∧ (∀ i : Fin (n + 1), compat (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

theorem walk2_cons (n : ℕ) (r : R) (y : Fin (n + 2) → R) :
    Walk2 (Fin.cons r y : Fin (n + 3) → R) ↔ ok r ∧ compat r (y 0) ∧ tri r (y 0) (y 1) ∧ Walk2 y := by

  simp only [Walk2, Fin.forall_fin_succ, Fin.cons_zero, Fin.castSucc_zero,
    ← Fin.succ_castSucc, Fin.cons_succ, Fin.succ_zero_eq_one]
  tauto

lemma good2_iff (n : ℕ) (x : Fin (n + 2) → R) : Good x ↔ Walk2 x := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a, fun i => b i.castSucc i.succ rfl,
      fun i => c i.castSucc.castSucc i.succ.castSucc i.succ.succ rfl rfl⟩
  · rintro ⟨a,b,c⟩
    refine ⟨a, ?_, ?_⟩
    · intro i j h
      let u : Fin (n+1) := ⟨i,by omega⟩
      rw [show j = u.succ from Fin.ext h]
      exact b u
    · intro i j k h g
      let u : Fin n := ⟨i,by omega⟩
      rw [show j = u.succ.castSucc from Fin.ext h,
        show k = u.succ.succ from Fin.ext (by simp [g,h,u])]
      exact c u

def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk2 x then f (x 0) (x 1) else 0

def push (f : R → R → ℕ) (u v : R) :=
  ∑ r, if ok r ∧ compat r u ∧ tri r u v then f r u else 0

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+3) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk2 (Fin.cons r x : Fin (n+3) → R) then f r (x 0) else 0) = _
  by_cases h : Walk2 x
  · simp [walk2_cons,iff_true_intro h]
  · simp [walk2_cons,h]

lemma start (n : ℕ) : a (n+2) = count n (fun _ _ => 1) := by
  have e : {x : Fin (n+2) → R // Good x} ≃ {x : Fin (n+2) → R // Walk2 x} :=
    (Equiv.refl _).subtypeEquiv (fun x => good2_iff n x)
  unfold a count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

def tab : ℕ → R → R → ℕ
  | 0 => fun _ _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+2+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+2+i.succ = n+1+2+i by omega, ih, count_succ,tab]

lemma rel : ∀ u v : R, ok u → ok v → compat u v →
    tab 4 u v + 6 * tab 2 u v + tab 0 u v = 4 * tab 3 u v + 4 * tab 1 u v := by decide +kernel

lemma recN (n : ℕ) : a (n + 2 + 4) + 6 * a (n + 2 + 2) + a (n + 2 + 0) = 4 * a (n + 2 + 3) + 4 * a (n + 2 + 1) := by
  rw [tally 4, tally 3, tally 2, tally 1, tally 0]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · exact rel _ _ (h.1 0) (h.1 1) (h.2.1 0)
  · simp

lemma v1 : a 1 = 7 := by
  have e : {x : Fin 1 → R // Good x} ≃ {r : R // ok r} :=
    (Equiv.funUnique (Fin 1) R).subtypeEquiv (fun x => by
      simp [Good, Equiv.funUnique, ok])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  decide +kernel

lemma v2 : a 2 = 22 := (tally 0 0).trans (by decide +kernel)
lemma v3 : a 3 = 49 := (tally 1 0).trans (by decide +kernel)
lemma v4 : a 4 = 92 := (tally 2 0).trans (by decide +kernel)
lemma v5 : a 5 = 155 := (tally 3 0).trans (by decide +kernel)

theorem a_rec : ∀ m : ℕ, 5 ≤ m →
    (a m : ℤ) = 4 * (a (m - 1) : ℤ) - 6 * (a (m - 2) : ℤ) +
      4 * (a (m - 3) : ℤ) - (a (m - 4) : ℤ) := by
  rintro (_|_|_|_|_|_|n) h <;> try omega
  · norm_num [v1, v2, v3, v4, v5]
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 2400000 in
theorem closed0 : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = (2 / 3) * (n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + (13 / 3) * (n : ℚ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 5
    · interval_cases n <;> norm_num [v1, v2, v3, v4]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := a_rec (n+5) (by omega)
      simp at h
      qify at h
      rw [h]
      simp (disch := omega) only [ih]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 4 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := a_rec (n+5) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA224141Helpers

open OMA.S_oeis_a224141 OMAA224141Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a224141.main :=
  ⟨a_rec, gf_eq, closed0⟩
