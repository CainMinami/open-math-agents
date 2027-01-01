import OMAStatements.S_oeis_a066534_c2
import Mathlib

/-!
# Proof for `oeis-a066534-c2`

Credit: the first conjunct reuses the parent proof of Mathar's recurrence (upstream
`proofs/oeis-a066534.lean`, for the statement by @sntntHb) with only the namespace changed.

Scope: the second conjunct counts the upward walks. A walk of length `m` from `S` is `S`
followed by `m` sets, each covering the one before; there are `(n - #S).descFactorial m` of them
(choose the added elements in order). Summing over `S` by its size and over `m`, and using
`choose n j * (n - j).descFactorial m = n.descFactorial m * choose (n - m) j`, gives
`Sum_{m<n} n.descFactorial (m+1) * 2^(n-1-m)`, which is the OEIS sum read backwards.

Earlier work: none known for the count; the identity is the standard one behind the OEIS formula.
-/

namespace OMA.P_oeis_a066534_c2

open OMA.S_oeis_a066534_c2 Finset

theorem rec_thm : ∀ n : ℕ, 3 ≤ n →
    (a n : ℤ) + (-(n : ℤ) - 4) * a (n - 1) + 4 * (n : ℤ) * a (n - 2) +
      4 * (-(n : ℤ) + 2) * a (n - 3) = 0 := by
  have s (j : ℕ) : a (j+1) = (j+1)*a j + (j+1)*2^j := by
    rw [a, a, sum_range_succ, mul_sum, Nat.factorial_succ,
      Nat.mul_div_cancel _ j.factorial_pos]
    congr 1
    exact sum_congr rfl fun x hx => by
      rw [Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (mem_range.1 hx).le), mul_assoc]
  rintro (_|_|_|k) _
  repeat omega
  simp [s]
  ring

variable {n : ℕ}

open Classical

/-- Walks of length `m` after the start `S`, as lists of the sets after `S`. -/
noncomputable def TF : Finset (Fin n) → ℕ → Finset (List (Finset (Fin n)))
  | _, 0 => {[]}
  | S, m + 1 => (univ.filter fun B => S ⋖ B).biUnion fun B => (TF B m).image (List.cons B)

theorem mem_TF (m : ℕ) : ∀ (S : Finset (Fin n)) (l : List (Finset (Fin n))),
    l ∈ TF S m ↔ l.length = m ∧ (S :: l).IsChain (· ⋖ ·) := by
  induction m with
  | zero =>
    intro S l
    cases l with
    | nil => simp [TF]
    | cons B l => simp [TF]
  | succ m ih =>
    intro S l
    cases l with
    | nil => simp [TF]
    | cons B l =>
      simp only [TF, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
        List.length_cons, List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨B', hB', l', ⟨hl', hc⟩, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
        exact ⟨by omega, hB', hc⟩
      · rintro ⟨hl, hB, hc⟩
        exact ⟨B, hB, l, ⟨by omega, hc⟩, rfl⟩

theorem card_cov (S : Finset (Fin n)) :
    (univ.filter fun B => S ⋖ B).card = n - S.card := by
  have h : (univ.filter fun B => S ⋖ B) = Sᶜ.image fun x => insert x S := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_compl,
      Finset.covBy_iff_exists_insert]
  rw [h, card_image_of_injOn, card_compl, Fintype.card_fin]
  intro x hx y hy hxy
  have hx' : x ∉ S := by simpa using hx
  have hxy' : x ∈ insert y S := by
    have : x ∈ insert x S := mem_insert_self x S
    simpa [hxy] using this
  rcases mem_insert.1 hxy' with h | h
  · exact h
  · exact absurd h hx'

theorem card_TF (m : ℕ) : ∀ S : Finset (Fin n), (TF S m).card = (n - S.card).descFactorial m := by
  induction m with
  | zero => intro S; simp [TF]
  | succ m ih =>
    intro S
    rw [TF, card_biUnion]
    · have hB : ∀ B ∈ univ.filter (fun B => S ⋖ B),
          ((TF B m).image (List.cons B)).card = (n - S.card - 1).descFactorial m := by
        intro B hB
        rw [card_image_of_injective _ (List.cons_injective), ih]
        obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_insert.1 (mem_filter.1 hB).2
        rw [card_insert_of_notMem hx]
        congr 1
      rw [sum_congr rfl hB, sum_const, card_cov, smul_eq_mul]
      rcases Nat.eq_zero_or_pos (n - S.card) with h0 | hp
      · rw [h0]; simp
      · obtain ⟨r, hr⟩ : ∃ r, n - S.card = r + 1 := ⟨n - S.card - 1, by omega⟩
        rw [hr, Nat.succ_descFactorial_succ]
        congr 2
    · intro B _ C _ hBC
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨l1, _, rfl⟩ := mem_image.1 hl
      obtain ⟨l2, _, he⟩ := mem_image.1 hl'
      exact hBC (List.cons_eq_cons.1 he).1.symm

/-- All walks of positive length, as a finset. -/
noncomputable def WF (n : ℕ) : Finset (List (Finset (Fin n))) :=
  univ.biUnion fun S => (range n).biUnion fun m => (TF S (m + 1)).image (List.cons S)

theorem walks_eq : walks n = (WF n : Set (List (Finset (Fin n)))) := by
  ext l
  simp only [walks, Set.mem_ofPred_eq, WF, coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true,
    Set.mem_iUnion, coe_range, Set.mem_Iio, coe_image, Set.mem_image, mem_coe]
  constructor
  · rintro ⟨hl, hc⟩
    cases l with
    | nil => simp at hl
    | cons S l =>
      refine ⟨S, l.length - 1, ?_, l, ?_, rfl⟩
      · have hmem : l ∈ TF S l.length := (mem_TF _ S l).2 ⟨rfl, hc⟩
        have hpos : 0 < (TF S l.length).card := card_pos.2 ⟨l, hmem⟩
        rw [card_TF] at hpos
        have h1 : ¬ (n - S.card < l.length) := fun h =>
          (Nat.pos_iff_ne_zero.1 hpos) (Nat.descFactorial_eq_zero_iff_lt.2 h)
        simp at hl
        omega
      · rw [mem_TF]
        simp only [List.length_cons] at hl
        exact ⟨by omega, hc⟩
  · rintro ⟨S, m, _, l', hl', rfl⟩
    rw [mem_TF] at hl'
    exact ⟨by simp [hl'.1], hl'.2⟩

theorem card_WF : (WF n).card =
    ∑ S : Finset (Fin n), ∑ m ∈ range n, (n - S.card).descFactorial (m + 1) := by
  rw [WF, card_biUnion]
  · refine sum_congr rfl fun S _ => ?_
    rw [card_biUnion]
    · refine sum_congr rfl fun m _ => ?_
      rw [card_image_of_injective _ (List.cons_injective), card_TF]
    · intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨l1, h1, rfl⟩ := mem_image.1 hl
      obtain ⟨l2, h2, he⟩ := mem_image.1 hl'
      have e := (List.cons_eq_cons.1 he).2
      rw [mem_TF] at h1 h2
      apply hij
      have := h1.1
      have := h2.1
      subst e
      omega
  · intro S _ T _ hST
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hl
    obtain ⟨j, _, hj⟩ := mem_biUnion.1 hl'
    obtain ⟨l1, _, rfl⟩ := mem_image.1 hi
    obtain ⟨l2, _, he⟩ := mem_image.1 hj
    exact hST (List.cons_eq_cons.1 he).1.symm

theorem choose_desc (j m : ℕ) :
    n.choose j * (n - j).descFactorial m = n.descFactorial m * (n - m).choose j := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have e1 := Nat.choose_mul (n := n) (k := j + m) (s := j) (by omega)
  have e2 := Nat.choose_mul (n := n) (k := j + m) (s := m) (by omega)
  rw [Nat.add_sub_cancel_left] at e1
  rw [Nat.add_sub_cancel] at e2
  rw [Nat.choose_symm_add] at e1
  have : n.choose j * (n - j).choose m = n.choose m * (n - m).choose j := by
    rw [← e1, ← e2]
  calc n.choose j * (m.factorial * (n - j).choose m)
      = m.factorial * (n.choose j * (n - j).choose m) := by ring
    _ = m.factorial * (n.choose m * (n - m).choose j) := by rw [this]
    _ = m.factorial * n.choose m * (n - m).choose j := by ring

theorem sum_choose_le (r : ℕ) (hr : r ≤ n) :
    ∑ j ∈ range (n + 1), r.choose j = 2 ^ r := by
  rw [← Nat.sum_range_choose]
  symm
  apply sum_subset (range_subset_range.2 (by omega))
  intro j hj hj'
  simp only [mem_range] at hj hj'
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem count_eq : ∑ S : Finset (Fin n), ∑ m ∈ range n, (n - S.card).descFactorial (m + 1) =
    a n := by
  have h1 : ∑ S : Finset (Fin n), ∑ m ∈ range n, (n - S.card).descFactorial (m + 1) =
      ∑ j ∈ range (n + 1), n.choose j * ∑ m ∈ range n, (n - j).descFactorial (m + 1) := by
    rw [← Finset.powerset_univ,
      Finset.sum_powerset_apply_card (fun j => ∑ m ∈ range n, (n - j).descFactorial (m + 1)),
      card_univ, Fintype.card_fin]
    simp only [smul_eq_mul]
  rw [h1]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [choose_desc, ← mul_sum]
  have h2 : ∀ m ∈ range n, n.descFactorial (m + 1) * ∑ j ∈ range (n + 1), (n - (m + 1)).choose j =
      n.factorial / (n - 1 - m).factorial * 2 ^ (n - 1 - m) := by
    intro m hm
    rw [mem_range] at hm
    rw [sum_choose_le _ (by omega)]
    have hf := Nat.factorial_mul_descFactorial (n := n) (k := m + 1) (by omega)
    have e : n - (m + 1) = n - 1 - m := by omega
    rw [e] at hf ⊢
    rw [← hf, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  rw [sum_congr rfl h2, a]
  exact sum_range_reflect (fun k => n.factorial / k.factorial * 2 ^ k) n

theorem count_thm (n : ℕ) : (walks n).ncard = a n := by
  rw [walks_eq, Set.ncard_coe_finset, card_WF, count_eq]

theorem edition_thm :
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℤ) + (-(n : ℤ) - 4) * a (n - 1) + 4 * (n : ℤ) * a (n - 2) +
        4 * (-(n : ℤ) + 2) * a (n - 3) = 0) ∧
    ∀ n : ℕ, (walks n).ncard = a n :=
  ⟨rec_thm, count_thm⟩

end OMA.P_oeis_a066534_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a066534_c2.main := OMA.P_oeis_a066534_c2.edition_thm
