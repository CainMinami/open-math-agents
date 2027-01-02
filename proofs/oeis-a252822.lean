import OMAStatements.S_oeis_a252822

namespace OMA.S_oeis_a252822

open PowerSeries Finset

abbrev Row := Fin 2 → Fin 4



/-! ## The arrays y = (city block distance) - x -/

/-- Consecutive entries of a row of y stay or increase by 1. -/
abbrev hrow (r : Row) : Prop := ∀ j j' : Fin 2, j'.val = j.val + 1 → r j' = r j ∨ (r j').val = (r j).val + 1

/-- Every entry of the row s below r stays or increases by 1. -/
abbrev ok (r s : Row) : Prop := ∀ j, s j = r j ∨ (s j).val = (r j).val + 1



/-! ## Counting by the first row -/

/-- Every row is allowed and consecutive rows are compatible. -/
abbrev Valid {n : ℕ} (g : Fin n → Row) : Prop :=
  (∀ i, hrow (g i)) ∧ ∀ i i' : Fin n, i'.val = i.val + 1 → ok (g i) (g i')


lemma x_le {R : ℕ} (x : Fin R → Fin 2 → ℕ) (h : Cond x) (i : Fin R) (j : Fin 2) : x i j ≤ i.val + j.val := by
  obtain ⟨h0, -, hh, hv⟩ := h
  cases R with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => simp [h0 0 0 rfl rfl]
      | succ j ih =>
        have := hh 0 j.castSucc j.succ rfl
        simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
        omega
    | succ i ih =>
      have := hv i.castSucc i.succ j rfl
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

/-- The arrays y: y(0,0) = 0, every row allowed, consecutive rows compatible. -/
abbrev YCond {R : ℕ} (y : Fin R → Row) : Prop :=
  Valid y ∧ ∀ i j, i.val = 0 → j.val = 0 → y i j = 0


lemma y_le {R : ℕ} (y : Fin R → Row) (hy : YCond y) (i : Fin R) (j : Fin 2) : (y i j).val ≤ i.val + j.val := by
  obtain ⟨⟨hh, hv⟩, h0⟩ := hy
  cases R with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => simp [h0 0 0 rfl rfl]
      | succ j ih =>
        have := hh 0 j.castSucc j.succ rfl
        simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
        omega
    | succ i ih =>
      have := hv i.castSucc i.succ rfl j
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

/-- x and y = i + j - x determine each other. -/
lemma card_eq (R : ℕ) : {x : Fin R → Fin 2 → ℕ | Cond x}.ncard =
    ((univ : Finset (Fin R → Row)).filter YCond).card := by
  have himg : {x : Fin R → Fin 2 → ℕ | Cond x} =
      (fun y : Fin R → Row => fun i j => i.val + j.val - (y i j).val) ''
        ↑((univ : Finset (Fin R → Row)).filter YCond) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hx
      have hle := x_le x hx
      obtain ⟨h0, hw, hh, hv⟩ := hx
      refine ⟨fun i j => ⟨i.val + j.val - x i j, by have := (hw i j).2; omega⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i j j' hj
        have := hh i j j' hj
        simp only [Fin.ext_iff]
        omega
      · intro i i' hi j
        have := hv i i' j hi
        simp only [Fin.ext_iff]
        omega
      · intro i j hi hj
        ext; simp [hi,hj]
      · funext i j
        exact Nat.sub_sub_self (hle i j)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨hh,hv⟩,h0⟩ := hy
      refine ⟨fun i j hi hj => by simp [hi,hj], fun i j => by dsimp; omega, ?_, ?_⟩
      · intro i j j' hj
        have := hh i j j' hj
        dsimp; omega
      · intro i i' j hi
        have := hv i i' hi j
        dsimp; omega
  rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro y hy z hz e
  simp at hy hz
  funext i j
  have := y_le y hy i j
  have := y_le z hz i j
  have := congrFun₂ e i j
  dsimp at this
  ext; omega


def W : ℕ → Row → ℕ
  | 0,r => if hrow r then 1 else 0
  | n+1,r => ∑ s : Row, if hrow r ∧ ok r s then W n s else 0

lemma count (n : ℕ) (r : Row) :
    (∑ x : Fin n → Row, if Valid (Fin.cons r x : Fin (n+1) → Row) then 1 else 0) = W n r := by
  induction n generalizing r with
  | zero => simp [Valid,W]
  | succ n ih =>
    have f (s : Row) (x : Fin n → Row) :
        Valid (Fin.cons r (Fin.cons s x) : Fin (n+2) → Row) ↔
        hrow r ∧ ok r s ∧ Valid (Fin.cons s x : Fin (n+1) → Row) := by
      simp [Valid,Fin.forall_fin_succ]
      tauto
    rw [← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : hrow r <;> by_cases k : ok r s <;> simp [Fin.consEquiv,f,h,k,← ih]

lemma a_eq (n : ℕ) : a (n + 1) = ∑ r : Row, if r 0 = 0 then W n r else 0 := by
  rw [a,card_eq,card_filter,← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have e (g : Fin (n+1) → Row) : YCond g ↔ Valid g ∧ g 0 0 = 0 := by
    simp [YCond, Fin.val_eq_zero_iff]
  by_cases h : r 0 = 0 <;> simp [Fin.consEquiv,e,h,← count]

lemma base : ∀ r : Row, W 7 r + 21 * W 5 r + 35 * W 3 r + 7 * W 1 r = 7 * W 6 r + 35 * W 4 r + 21 * W 2 r + W 0 r := by decide +kernel

lemma W_rec (n : ℕ) : ∀ r : Row, W (n + 7) r + 21 * W (n + 5) r + 35 * W (n + 3) r + 7 * W (n + 1) r = 7 * W (n + 6) r + 35 * W (n + 4) r + 21 * W (n + 2) r + W n r := by
  intro r
  induction n generalizing r with
  | zero => exact base r
  | succ n ih =>
    rw [W.eq_2 r (n+7),W.eq_2 r (n+6),W.eq_2 r (n+5),W.eq_2 r (n+4),W.eq_2 r (n+3),W.eq_2 r (n+2),W.eq_2 r (n+1),W.eq_2 r n]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split
    · exact ih s
    · simp

lemma a_rec (n : ℕ) : a (n + 8) + 21 * a (n + 6) + 35 * a (n + 4) + 7 * a (n + 2) = 7 * a (n + 7) + 35 * a (n + 5) + 21 * a (n + 3) + a (n + 1) := by
  simp only [a_eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun r _ => ?_)
  split_ifs
  · exact W_rec n r
  · simp

lemma values : a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 18 ∧ a 4 = 53 ∧ a 5 = 142 ∧ a 6 = 339 ∧ a 7 = 729 := by
  repeat' rw [a_eq]
  decide +kernel

end OMA.S_oeis_a252822

open PowerSeries OMA.S_oeis_a252822 in
theorem OMA.solution : type_of% @OMA.S_oeis_a252822.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,values] <;> try norm_num
    have h := a_rec m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := a_rec m
    simp [Nat.add_assoc]
    omega
