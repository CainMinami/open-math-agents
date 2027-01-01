import OMAStatements.S_oeis_a278988

/-!
Credit: @ivillar
Proof: a transfer-matrix argument. The state of a word records how often each letter occurs,
capped at 2; appending a letter to a word in standard order keeps it in standard order exactly
when the previous letter already occurs, and updates the state in a fixed way. This gives linear
recurrences for the numbers N(n, s) of standard words with state s; their exponential-polynomial
solutions (valid from n = 4, checked against the 81 words of length 4) are proved by induction,
and a(n) is the sum over the states in which no letter occurs exactly once.
-/

namespace OMAA278988Helpers

open OMA.S_oeis_a278988 Finset

instance decStd {n : ℕ} : DecidablePred (StdOrder (n := n)) := fun w => by
  unfold StdOrder
  infer_instance

/-- Number of occurrences of the letter `c`. -/
def cnt {n : ℕ} (w : Fin n → Fin 3) (c : Fin 3) : ℕ := #(univ.filter fun i => w i = c)

/-- The state of a word: the numbers of occurrences of the three letters, capped at 2. -/
def st {n : ℕ} (w : Fin n → Fin 3) : ℕ × ℕ × ℕ :=
  (min (cnt w 0) 2, min (cnt w 1) 2, min (cnt w 2) 2)

/-- Number of words of length `n` in standard order with state `s`. -/
def N (n : ℕ) (s : ℕ × ℕ × ℕ) : ℕ :=
  #(univ.filter fun w : Fin n → Fin 3 => StdOrder w ∧ st w = s)

/-- Appending the letter `x` is allowed in a standard word of state `s`. -/
def okc (s : ℕ × ℕ × ℕ) (x : ℕ) : Prop :=
  x = 0 ∨ (x = 1 ∧ 1 ≤ s.1) ∨ (x = 2 ∧ 1 ≤ s.2.1)

instance : ∀ s x, Decidable (okc s x) := fun s x => by unfold okc; infer_instance

/-- The state after appending the letter `x`. -/
def step (s : ℕ × ℕ × ℕ) (x : ℕ) : ℕ × ℕ × ℕ :=
  (if x = 0 then min (s.1 + 1) 2 else s.1, if x = 1 then min (s.2.1 + 1) 2 else s.2.1,
    if x = 2 then min (s.2.2 + 1) 2 else s.2.2)

/-- The possible states. -/
def T : Finset (ℕ × ℕ × ℕ) := range 3 ×ˢ range 3 ×ˢ range 3

theorem cnt_snoc {n : ℕ} (v : Fin n → Fin 3) (x c : Fin 3) :
    cnt (Fin.snoc v x : Fin (n + 1) → Fin 3) c = cnt v c + if x = c then 1 else 0 := by
  unfold cnt
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem cnt_pos {n : ℕ} (v : Fin n → Fin 3) (c : Fin 3) : 0 < cnt v c ↔ ∃ j, v j = c := by
  unfold cnt
  rw [card_pos, filter_nonempty_iff]
  simp

theorem std_snoc {n : ℕ} (v : Fin n → Fin 3) (x : Fin 3) :
    StdOrder (Fin.snoc v x : Fin (n + 1) → Fin 3) ↔
      StdOrder v ∧ (x ≠ 0 → ∃ j, (v j : ℕ) + 1 = x) := by
  unfold StdOrder
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  apply and_congr
  · apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.mpr (Fin.castSucc_lt_last i).le)
    · exact Or.inl
  · apply imp_congr_right
    intro _
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last, true_and,
      lt_self_iff_false, false_and, or_false]

theorem ok_iff {n : ℕ} (v : Fin n → Fin 3) (x : Fin 3) :
    (x ≠ 0 → ∃ j, (v j : ℕ) + 1 = x) ↔ okc (st v) (x : ℕ) := by
  have A : (∃ j, (v j : ℕ) + 1 = (x : ℕ)) ↔
      ((x : ℕ) = 1 ∧ 0 < cnt v 0) ∨ ((x : ℕ) = 2 ∧ 0 < cnt v 1) := by
    rw [cnt_pos, cnt_pos]
    constructor
    · rintro ⟨j, hj⟩
      have hx := x.isLt
      by_cases h : (v j : ℕ) = 0
      · exact Or.inl ⟨by omega, j, Fin.ext (by rw [h]; rfl)⟩
      · exact Or.inr ⟨by omega, j, Fin.ext (by have := (v j).isLt; simp only [Fin.val_one]; omega)⟩
    · rintro (⟨hx, j, hj⟩ | ⟨hx, j, hj⟩)
      · exact ⟨j, by rw [hj, hx]; rfl⟩
      · exact ⟨j, by rw [hj, hx]; rfl⟩
  have B : x = 0 ↔ (x : ℕ) = 0 := Fin.ext_iff
  unfold okc st
  simp only [ne_eq, A, B]
  have := x.isLt
  omega

theorem st_snoc {n : ℕ} (v : Fin n → Fin 3) (x : Fin 3) :
    st (Fin.snoc v x : Fin (n + 1) → Fin 3) = step (st v) (x : ℕ) := by
  unfold st step
  rw [cnt_snoc, cnt_snoc, cnt_snoc]
  fin_cases x <;> simp <;> omega

theorem st_mem {n : ℕ} (v : Fin n → Fin 3) : st v ∈ T := by
  unfold st T
  simp only [mem_product, mem_range]
  omega

theorem trans (n : ℕ) (s : ℕ × ℕ × ℕ) :
    N (n + 1) s = ∑ x ∈ range 3, ∑ t ∈ T, if okc t x ∧ step t x = s then N n t else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ t ∈ T, if okc t x ∧ step t x = s then N n t else 0)]
  let e : Fin 3 × (Fin n → Fin 3) ≃ (Fin (n + 1) → Fin 3) :=
    { toFun := fun p => Fin.snoc p.2 p.1
      invFun := fun w => (w (Fin.last n), Fin.init w)
      left_inv := fun p => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun w => Fin.snoc_init_self w }
  unfold N
  rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hR : ∀ t, (if okc t (x : ℕ) ∧ step t (x : ℕ) = s then
      #(univ.filter fun v : Fin n → Fin 3 => StdOrder v ∧ st v = t) else 0) =
      ∑ v : Fin n → Fin 3, if (okc t (x : ℕ) ∧ step t (x : ℕ) = s) ∧ (StdOrder v ∧ st v = t)
        then 1 else 0 := by
    intro t
    split_ifs with h
    · rw [card_filter]
      exact Finset.sum_congr rfl fun v _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun t _ => hR t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl : (e (x, v)) = (Fin.snoc v x : Fin (n + 1) → Fin 3) := rfl
  rw [hl, Finset.sum_eq_single (st v)]
  · simp only [std_snoc, ok_iff, st_snoc]
    by_cases h1 : StdOrder v <;> by_cases h2 : okc (st v) (x : ℕ) <;>
      by_cases h3 : step (st v) (x : ℕ) = s <;> simp [h1, h2, h3]
  · intro t _ ht
    rw [if_neg]
    rintro ⟨-, -, h⟩
    exact ht h.symm
  · intro h
    exact absurd (st_mem v) h

/-- The states with no letter occurring exactly once. -/
def good (s : ℕ × ℕ × ℕ) : Prop := s.1 ≠ 1 ∧ s.2.1 ≠ 1 ∧ s.2.2 ≠ 1

instance : DecidablePred good := fun s => by unfold good; infer_instance

theorem rep_iff {n : ℕ} (w : Fin n → Fin 3) : Repeated w ↔ good (st w) := by
  have h0 := cnt_pos w 0
  have h1 := cnt_pos w 1
  have h2 := cnt_pos w 2
  unfold Repeated good st
  simp only
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    rw [← h0] at e0
    rw [← h1] at e1
    rw [← h2] at e2
    unfold cnt at h0 h1 h2
    simp only [cnt] at *
    omega
  · intro h c hc
    fin_cases c
    · have := h0.mpr hc
      unfold cnt at this h
      simp only [Fin.zero_eta, Fin.isValue] at *
      omega
    · have := h1.mpr hc
      unfold cnt at this h
      simp only [Fin.mk_one, Fin.isValue] at *
      omega
    · have := h2.mpr hc
      unfold cnt at this h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      omega

theorem a_eq (n : ℕ) : a n = ∑ t ∈ T, if good t then N n t else 0 := by
  classical
  unfold a
  rw [Fintype.card_subtype]
  have e : (univ.filter fun w : Fin n → Fin 3 => StdOrder w ∧ Repeated w) =
      univ.filter fun w : Fin n → Fin 3 => StdOrder w ∧ good (st w) :=
    filter_congr fun w _ => by rw [rep_iff]
  rw [e, card_eq_sum_card_fiberwise (f := st) (t := T) (fun w _ => st_mem w)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [filter_filter]
  unfold N
  split_ifs with h
  · congr 1
    apply filter_congr
    intro w _
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ h⟩, h2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨⟨-, h1⟩, h2⟩
    exact h (h2 ▸ h1)


-- Twelve times the state counts in the basis 1, n, n², 2ⁿ, n 2ⁿ, 3ⁿ.
abbrev S := ℕ × ℕ × ℕ
def B : S → ℕ → ℤ
  | (1,1,2) | (1,2,0) | (2,0,0) => fun i => ([12,0,0,0,0,0] : List ℤ).getD i 0
  | (1,2,1) => fun i => ([-24,12,0,0,0,0] : List ℤ).getD i 0
  | (1,2,2) => fun i => ([0,-12,0,3,0,0] : List ℤ).getD i 0
  | (2,1,0) => fun i => ([-12,12,0,0,0,0] : List ℤ).getD i 0
  | (2,1,1) => fun i => ([12,-18,6,0,0,0] : List ℤ).getD i 0
  | (2,1,2) => fun i => ([-24,6,-6,6,0,0] : List ℤ).getD i 0
  | (2,2,0) => fun i => ([-12,-12,0,6,0,0] : List ℤ).getD i 0
  | (2,2,1) => fun i => ([24,6,-6,-9,3,0] : List ℤ).getD i 0
  | (2,2,2) => fun i => ([6,6,6,-6,-3,2] : List ℤ).getD i 0
  | _ => 0

def M (s : S) (i : ℕ) := ∑ x ∈ range 3, ∑ t ∈ T,
  if okc t x ∧ step t x = s then B t i else 0

lemma cert : ∀ s ∈ T,
    M s 0 = B s 0+B s 1+B s 2 ∧ M s 1 = B s 1+2*B s 2 ∧ M s 2 = B s 2 ∧
    M s 3 = 2*(B s 3+B s 4) ∧ M s 4 = 2*B s 4 ∧ M s 5 = 3*B s 5 := by
  decide +kernel

lemma counts (n) (hn : 4 ≤ n) : ∀ s ∈ T, 12*(N n s:ℤ) =
    B s 0+B s 1*n+B s 2*n^2+B s 3*2^n+B s 4*n*2^n+B s 5*3^n := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    intro s hs
    have e : 12*(N (n+1) s:ℤ) =
        M s 0+M s 1*n+M s 2*n^2+M s 3*2^n+M s 4*n*2^n+M s 5*3^n := by
      rw [trans]
      simp only [M,Nat.cast_sum,mul_sum,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun t ht => ?_
      split_ifs
      · exact ih t ht
      · simp
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := cert s hs
    rw [e,h0,h1,h2,h3,h4,h5]
    push_cast
    ring

lemma formula (n : ℕ) (hn : 4 ≤ n) : 12*(a n:ℤ) =
    2 * (3 + 3 ^ n) - 3 * (2 + 2 ^ n) * n + 6 * n ^ 2 := by
  rw [a_eq,Nat.cast_sum,mul_sum]
  simp only [T,sum_product,sum_range_succ,sum_range_zero]
  norm_num [good]
  simp (disch := decide) only [counts n hn]
  norm_num [B,List.getD]
  ring

end OMAA278988Helpers

open OMAA278988Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a278988.main := by
  constructor
  · intro n hn
    rw [← formula n hn,Int.mul_ediv_cancel_left _ (by decide)]
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m,n=m+10 := ⟨n-10,by omega⟩
    simp only [Nat.reduceSubDiff]
    apply mul_left_cancel₀ (show (12:ℤ) ≠ 0 by decide)
    linear_combination (norm := (push_cast; ring))
      formula (m+10) (by omega) - 10*formula (m+9) (by omega) + 40*formula (m+8) (by omega)
      - 82*formula (m+7) (by omega) + 91*formula (m+6) (by omega)
      - 52*formula (m+5) (by omega) + 12*formula (m+4) (by omega)
