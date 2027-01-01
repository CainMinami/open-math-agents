import OMAStatements.S_oeis_a237274_c2
open Finset OMA.S_oeis_a237274_c2

private def f (n : ℕ) := (n*n + (if n%2 = 0 then 2 else 1)^2) / 2

private theorem count (n : ℕ) : A236283 n = f n := by
  by_cases hn : n = 0
  · subst n
    rfl
  letI : NeZero n := ⟨hn⟩
  let S := univ.filter fun p : Pair n => toLex p ≤ toLex (-p)
  have ms (p : Pair n) : p ∈ S ↔ toLex p ≤ toLex (-p) := by simp only [S, mem_filter, mem_univ, true_and]
  have hs : A236283 n = S.card := by
    unfold A236283
    rw [dif_neg hn]
    apply congrArg Finset.card
    ext p
    rw [mem_image, ms]
    constructor
    · rintro ⟨t, _, rfl⟩
      unfold rep
      rcases le_total (toLex (t.2.1 - t.1, t.2.2 - t.1))
          (toLex (-(t.2.1 - t.1, t.2.2 - t.1))) with h | h
      · simpa only [min_eq_left h, ofLex_toLex] using h
      · rw [min_eq_right h, ofLex_toLex, neg_neg]
        exact h
    · intro h
      exact ⟨(0,p), mem_univ _, by simp only [sub_zero, Prod.mk.eta, rep, min_eq_left h, ofLex_toLex]⟩
  let T := S.image Neg.neg
  have mt (p : Pair n) : p ∈ T ↔ toLex (-p) ≤ toLex p := by
    change p ∈ S.image Neg.neg ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [neg_neg]
      exact (ms x).mp hx
    · intro h
      exact ⟨-p, (ms _).mpr (by rwa [neg_neg]), neg_neg _⟩
  let F := univ.filter fun x : Fin n => -x = x
  have hu : S ∪ T = univ := by
    ext p
    rw [mem_union, ms, mt, iff_true_intro (mem_univ p)]
    exact iff_true_intro (le_total _ _)
  have hi : S ∩ T = F ×ˢ F := by
    ext p
    rw [mem_inter, ms, mt, ← le_antisymm_iff]
    change p = -p ↔ _
    simp [F, Prod.ext_iff, eq_comm]
  have hf : F.card = if n%2 = 0 then 2 else 1 := by
    let m : Fin n := ⟨n/2, by omega⟩
    have mf (x : Fin n) : x ∈ F ↔ -x = x := by simp [F]
    split
    · have he : F = {0,m} := by
        ext x
        rw [mf, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_neg]
        simp only [Fin.ext_iff, Fin.val_zero, m]
        split <;> omega
      rw [he, card_insert_of_notMem, card_singleton]
      simp only [mem_singleton, Fin.ext_iff, Fin.val_zero, m]
      omega
    · have he : F = {0} := by
        ext x
        rw [mf, mem_singleton, Fin.ext_iff, Fin.val_neg]
        simp only [Fin.ext_iff, Fin.val_zero]
        split <;> omega
      rw [he, card_singleton]
  have hc := card_union_add_card_inter S T
  have ht : T.card = S.card := card_image_of_injective S neg_injective
  rw [hu, hi, card_product, hf, ht, card_univ] at hc
  simp only [Pair, Fintype.card_prod, Fintype.card_fin] at hc
  rw [hs]
  unfold f
  rw [sq]
  omega

private def block (n : ℕ) :=
  ([2,1,4,5,1,4,2,7,7,5,7,7,2,4,1,5,4,1] : List ℕ).getD (n % 18) 0

private theorem tableEq (n : ℕ) : a n = block n := by
  unfold a
  rw [count]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 18
    · interval_cases n <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 18 := ⟨n-18, by omega⟩
    have step : f (k+18) = f k + 9*(2*k+18) := by
      unfold f
      rw [show (k+18)%2 = k%2 by omega,
          show (k+18)*(k+18) = k*k + 36*k + 324 by ring]
      omega
    rw [step, Nat.add_mul_mod_self_left, ih k (by omega)]
    unfold block
    rw [Nat.add_mod_right]

theorem OMA.solution : type_of% @OMA.S_oeis_a237274_c2.main := by
  refine ⟨tableEq, ?_⟩
  rw [show a = block from funext tableEq]
  decide
