import OMAStatements.S_arxiv_2408_13346

section
open Finset Nat Multiset OMA.S_arxiv_2408_13346

private lemma pre2_cons (a : ℕ) (s : Multiset ℕ) :
    pre2 (a ::ₘ s) = pre2 s + s.map (a * ·) := by
  simp [pre2, Multiset.powersetCard_one]

private lemma sum_pow_sq (s : Multiset ℕ) (r : ℕ) :
    (s.map (· ^ r)).sum ^ 2 = (s.map (· ^ (2 * r))).sum + 2 * ((pre2 s).map (· ^ r)).sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp [pre2_cons, mul_pow, sum_map_mul_left, pow_mul'] at ih ⊢
    linarith

private lemma pow_two_sum_eq (s t : Multiset ℕ) (hsum : s.sum = t.sum) (hpre : pre2 s = pre2 t)
    (m : ℕ) : (s.map (· ^ 2 ^ m)).sum = (t.map (· ^ 2 ^ m)).sum := by
  induction m with
  | zero => simpa using hsum
  | succ m ih =>
    have h1 := sum_pow_sq s (2 ^ m)
    have h2 := sum_pow_sq t (2 ^ m)
    rw [ih, hpre] at h1
    rw [pow_succ']
    omega

private lemma mem_of_pow_sum_eq (s t : Multiset ℕ) (a : ℕ) (hs : a + 1 ∈ s)
    (ht : ∀ x ∈ t, x ≤ a + 1)
    (h : ∀ m : ℕ, (s.map (· ^ 2 ^ m)).sum = (t.map (· ^ 2 ^ m)).sum) : a + 1 ∈ t := by
  by_contra hc
  have h1 := ((le_sum_of_mem (mem_map_of_mem (· ^ 2 ^ (card t * a)) hs)).trans_eq (h _)).trans
    (sum_le_card_nsmul _ (a ^ 2 ^ (card t * a)) (forall_mem_map_iff.2 fun x hx =>
      Nat.pow_le_pow_left (Nat.le_of_lt_succ ((ht x hx).lt_of_ne fun e => hc (e ▸ hx))) _))
  have h2 : card t * a < 2 ^ (card t * a) := Nat.lt_two_pow_self
  generalize 2 ^ (card t * a) = r at h1 h2
  have h3 := pow_add_mul_le_add_pow (a := a) (b := 1) bot_le bot_le r
  simp [← pow_sub_one_mul (show r ≠ 0 by omega) a] at h1 h3
  have h4 : a ^ (r - 1) ≤ 0 := by nlinarith [Nat.mul_le_mul_right (a ^ (r - 1)) h2]
  simp [nonpos_iff_eq_zero.1 h4] at h1

private lemma eq_of_pow_two_sum_eq (s t : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (h : ∀ m : ℕ, (s.map (· ^ 2 ^ m)).sum = (t.map (· ^ 2 ^ m)).sum) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | ih s ih =>
    by_cases h0 : s + t = 0
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h0
      rfl
    obtain ⟨M, hM, hmax⟩ := exists_max_image id h0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 ((mem_add.1 hM).elim (hs _) (ht _))
    have h1 : a + 1 ∈ s ∧ a + 1 ∈ t := (mem_add.1 hM).elim
      (fun k => ⟨k, mem_of_pow_sum_eq s t a k (fun x hx => hmax x (mem_add.2 (.inr hx))) h⟩)
      fun k => ⟨mem_of_pow_sum_eq t s a k (fun x hx => hmax x (mem_add.2 (.inl hx)))
        fun m => (h m).symm, k⟩
    obtain ⟨u, rfl⟩ := exists_cons_of_mem h1.1
    obtain ⟨v, rfl⟩ := exists_cons_of_mem h1.2
    rw [ih u (lt_cons_self _ _) v (fun x hx => hs x (mem_cons_of_mem hx))
      (fun x hx => ht x (mem_cons_of_mem hx)) fun m => by simpa using h m]

private lemma nodup_pre2_cases {s : Multiset ℕ} (h : (pre2 s).Nodup) :
    s.Nodup ∨ ∃ a : ℕ, s = {a, a} := by
  rw [or_iff_not_imp_left, nodup_iff_ne_cons_cons]
  push Not
  rintro ⟨a, r, rfl⟩
  induction r using Multiset.induction_on with
  | empty => exact ⟨a, rfl⟩
  | cons b r =>
    simp [pre2_cons] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_13346.main :=
  fun n => by
  have hi : Function.Injective fun l : Partition n => pre2 l.parts := fun l m h =>
    Nat.Partition.ext <| eq_of_pow_two_sum_eq _ _ (fun _ => l.parts_pos) (fun _ => m.parts_pos)
      (pow_two_sum_eq _ _ (l.parts_sum.trans m.parts_sum.symm) h)
  rw [pre2Image, filter_image, filter_image, card_image_of_injective _ hi,
    card_image_of_injective _ hi]
  have hodd : Partition.odds n ⊆ univ.filter fun l => ∀ x ∈ pre2 l.parts, Odd x := fun l hl => by
    simp [Partition.odds, Partition.restricted] at hl ⊢
    exact forall_mem_map_iff.2 fun u hu => prod_induction _ u (fun _ _ => Odd.mul) odd_one
      fun x hx => hl x (mem_of_le (mem_powersetCard.1 hu).1 hx)
  let T : Finset (Partition n) := {l | l.parts = {n / 2, n / 2}}
  have h1 : ({l : Partition n | (pre2 l.parts).Nodup} : Finset _) ⊆ Partition.distincts n ∪ T :=
    fun l hl => by
    rcases nodup_pre2_cases (mem_filter.1 hl).2 with h | ⟨a, h⟩
    · simp [Partition.distincts, h]
    · have := l.parts_sum
      simp [h] at this
      simp [T, h, show n / 2 = a by omega]
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [← Partition.card_odds_eq_card_distincts]
  rcases T.eq_empty_or_nonempty with h | ⟨l, hl⟩
  · simpa [h] using card_le_card hodd
  have hl := (mem_filter.1 hl).2
  have h0 : 0 < n / 2 := l.parts_pos (by simp [hl])
  have h2 : n / 2 + n / 2 = n := by simpa [hl] using l.parts_sum
  have hp := Partition.indiscrete_parts (show n ≠ 0 by omega)
  have h3 := card_le_card (insert_subset (a := Partition.indiscrete n)
    (mem_filter.2 ⟨mem_univ _, by simp [hp, pre2]⟩) hodd)
  rw [card_insert_of_notMem] at h3
  · have : #T ≤ 1 := card_le_one.2 fun x hx y hy =>
      Nat.Partition.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    omega
  · simp [Partition.odds, Partition.restricted, hp]
    exact ⟨_, h2.symm⟩

end
