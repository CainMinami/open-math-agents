import OMAReductions.R_oeis_a046747_R1

/-!
Elementary lower-bound ingredients for OEIS A046747. Hu, Song and Wu,
arXiv:2609.39463v2, Corollary 1.2, give the full singularity asymptotic.
Their proof of the corollary estimates overlaps by constraint rank. Here the
Boolean case uses coordinate-deletion bijections and the first Bonferroni bound.
-/
namespace BoolMatrixPairs

open Finset Filter OMA.S_oeis_a046747

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- Remove coordinate j from a function with f i = f j. The inverse copies i to j. -/
def deleteEqual {i j : ι} (h : i ≠ j) :
    {f : ι → X // f i = f j} ≃ ({t : ι // t ≠ j} → X) where
  toFun f t := f.1 t
  invFun g := ⟨fun t => if ht : t = j then g ⟨i,h⟩ else g ⟨t,ht⟩, by simp [h]⟩
  left_inv f := Subtype.ext <| funext fun t => by dsimp; split <;> simp [*, f.2]
  right_inv g := funext fun t => dif_neg t.2

theorem card_deleteEqual {i j : ι} (h : i ≠ j) :
    Fintype.card {f : ι → X // f i = f j} = Fintype.card X ^ (Fintype.card ι - 1) := by
  rw [Fintype.card_congr (deleteEqual h)]
  simp

/-- Distinct unordered pairs can share either endpoint. -/
theorem card_twoPairs {i j k l : ι} (h : i ≠ j) (g : k ≠ l)
    (hd : ¬(i = k ∧ j = l)) (hr : ¬(i = l ∧ j = k)) :
    Fintype.card {f : ι → X // f i = f j ∧ f k = f l} =
      Fintype.card X ^ (Fintype.card ι - 2) := by
  wlog hj : k ≠ j ∧ l ≠ j generalizing i j
  · exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_left' eq_comm)).trans
      (this h.symm (by grind) (by grind) (by grind))
  exact (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm.trans <|
    (Fintype.card_congr ((deleteEqual h).subtypeEquiv
      (q := fun f => f ⟨k, hj.1⟩ = f ⟨l, hj.2⟩) fun _ => Iff.rfl)).trans <|
    (card_deleteEqual (by simpa)).trans (by simp [Nat.sub_sub])

abbrev BM (n : ℕ) := Matrix (Fin n) (Fin n) Bool

def rows {n : ℕ} (i j : Fin n) : Finset (BM n) := {M | M i = M j}

def cols {n : ℕ} (i j : Fin n) : Finset (BM n) := {M | M.transpose i = M.transpose j}

def event {n : ℕ} (x : Fin n × Fin n) : Finset (BM n) :=
  if x.1 < x.2 then rows x.1 x.2 else cols x.1 x.2

theorem card_event {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (event (i,j)).card = 2 ^ (n * (n - 1)) := by
  have r : (rows i j).card = 2 ^ (n * (n - 1)) := by
    rw [rows, ← Fintype.card_subtype]
    exact (card_deleteEqual h).trans (by simp [← pow_mul])
  unfold event
  split
  · exact r
  · exact (card_equiv ⟨Matrix.transpose, Matrix.transpose, fun _ => rfl, fun _ => rfl⟩
      fun _ => by simp [rows, cols]; rfl).trans r

theorem card_mixed {n : ℕ} {i j k l : Fin n} (h : i ≠ j) (g : k ≠ l) :
    (rows i j ∩ cols k l).card = 2 ^ ((n - 1) * (n - 1)) := by
  have e : {M : BM n // M i = M j ∧ M.transpose k = M.transpose l} ≃
      {F : Fin n → {r : Fin n → Bool // r k = r l} // F i = F j} :=
    ⟨fun M => ⟨fun t => ⟨M.1 t, congrFun M.2.2 t⟩, Subtype.ext M.2.1⟩,
     fun F => ⟨fun t => (F.1 t).1, congrArg Subtype.val F.2, funext fun t => (F.1 t).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [rows, cols, ← filter_and, ← Fintype.card_subtype, Fintype.card_congr e,
    card_deleteEqual h, card_deleteEqual g]
  simp [← pow_mul]

theorem overlap_event {m : ℕ} {i j k l : Fin (m+2)} (h : i ≠ j) (g : k ≠ l)
    (hd : ¬(i = k ∧ j = l)) :
    (event (i,j) ∩ event (k,l)).card ≤ 2 ^ ((m+1) * (m+1)) := by
  have same : ∀ hr : ¬(i = l ∧ j = k), (rows i j ∩ rows k l).card ≤ 2 ^ ((m+1) * (m+1)) := by
    intro hr
    rw [rows, rows, ← filter_and, ← Fintype.card_subtype]
    refine (card_twoPairs h g hd hr).trans_le ?_
    simp [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  unfold event
  dsimp only
  split <;> split
  · exact same (by grind)
  · exact (card_mixed h g).le
  · rw [inter_comm]; exact (card_mixed g h).le
  · exact (card_equiv ⟨Matrix.transpose, Matrix.transpose, fun _ => rfl, fun _ => rfl⟩
      (t := rows i j ∩ rows k l) fun _ => by simp [rows, cols]; rfl).trans_le (same (by grind))

theorem event_singular {n : ℕ} {M : BM n} {i j : Fin n} (h : i ≠ j) (hx : M ∈ event (i,j)) :
    (M.map fun b => if b then (1 : ℝ) else 0).det = 0 := by
  have z : ∀ N : BM n, N i = N j → (N.map fun b => if b then (1 : ℝ) else 0).det = 0 :=
    fun N e => Matrix.det_zero_of_row_eq h (by ext; simp [e])
  unfold event at hx
  split at hx <;> have e := (mem_filter.1 hx).2
  · exact z _ e
  · exact (Matrix.det_transpose _).symm.trans (z _ e)

/-- The first two Bonferroni terms (overlaps counted crudely), with uniform bounds. -/
theorem bonferroni {I Y : Type*} [DecidableEq I] [DecidableEq Y]
    (e : I → Finset Y) (s : Finset I) (A B : ℕ)
    (single : ∀ i ∈ s, (e i).card = A)
    (overlap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (e i ∩ e j).card ≤ B) :
    s.card * A ≤ (s.biUnion e).card + s.card ^ 2 * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [forall_mem_insert] at single
    have prev := ih single.2 fun j hj k hk =>
      overlap j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have inter : (e i ∩ s.biUnion e).card ≤ s.card * B := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul _ _ _ fun j hj => overlap i (mem_insert_self _ _) j
        (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    have count := card_union_add_card_inter (e i) (s.biUnion e)
    rw [card_insert_of_notMem hi, biUnion_insert]
    nlinarith

/-- The lower hypothesis in the coordinator's reduction. -/
theorem lower_asymptotic : OMA.R_oeis_a046747_R1.H1 := by
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (div_pos hε four_pos),
    (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).eventually_lt_const
      (div_pos hε four_pos),
    eventually_ge_atTop 2] with n h1 h2 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have inc : ((univ : Finset (Fin (m+2))).offDiag.biUnion event).card ≤ a (m+2) := by
    refine card_le_card fun M hM => ?_
    obtain ⟨x, hx, hM⟩ := mem_biUnion.1 hM
    exact mem_filter.2 ⟨mem_univ _, event_singular (mem_offDiag.1 hx).2.2 hM⟩
  have count := (bonferroni event (univ : Finset (Fin (m+2))).offDiag _ _
    (fun x hx => card_event (mem_offDiag.1 hx).2.2)
    fun x hx y hy ne => overlap_event (mem_offDiag.1 hx).2.2 (mem_offDiag.1 hy).2.2
      fun e => ne (Prod.ext e.1 e.2)).trans (Nat.add_le_add_right inc _)
  rw [offDiag_card, card_fin, show (m+2)*(m+2) - (m+2) = (m+2)*(m+1) by simp [Nat.mul_succ],
    show m+2-1 = m+1 from rfl] at count
  rify at count
  rw [Nat.cast_choose_two]
  push_cast [add_sub_cancel_right]
  rw [div_div, le_div_iff₀ (by positivity), one_div_pow,
    show (m+2)^2 = (m+1)*(m+1)+(m+1)+(m+1)+1 by ring, pow_succ, pow_add, pow_add]
  rw [show (m+2)*(m+1) = (m+1)*(m+1)+(m+1) by ring, pow_add] at count
  push_cast [pow_succ _ (m+1), ← div_div] at h1 h2
  have hP : (0:ℝ) < 2^(m+1) := by positivity
  generalize (2:ℝ)^(m+1) = P at *
  refine (mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 - 2*(1/((m:ℝ)+2+1)) - ((m:ℝ)+2)^2/P
    by linarith) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right
    (show (((m:ℝ)+2)*((m:ℝ)+1))^2 ≤ ((m:ℝ)+2)^3*((m:ℝ)+3) by nlinarith)
    (pow_pos (two_pos (α := ℝ)) ((m+1)*(m+1))).le]

end BoolMatrixPairs

theorem OMA.solution : OMA.R_oeis_a046747_R1.H1 :=
  BoolMatrixPairs.lower_asymptotic
