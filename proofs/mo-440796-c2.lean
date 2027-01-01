import OMAStatements.S_mo_440796_c2
open Finset OMA.S_mo_440796_c2

private lemma twice (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  simpa using Nat.choose_succ_right_eq n 1

private lemma bound {n l} (h : l ∈ histories n) : score l ≤ n := by
  induction n generalizing l with
  | zero => simp [histories] at h; simp [h, score]
  | succ n ih =>
    rw [histories, mem_image] at h
    obtain ⟨⟨p,t⟩, hp, rfl⟩ := h
    have ht : score t ≤ n := ih (mem_product.mp hp).2
    change score (p :: t) ≤ _
    simp only [score]
    split_ifs <;> omega

private lemma localCount (n k : ℕ) (l : List (Finset ℕ)) (hl : score l ≤ n) :
    (∑ p ∈ draws n, if score (p :: l) = k then 1 else 0 : ℕ) =
    (if k = 0 then 0 else (2*n+4-k).choose 2 * (if score l = k-1 then 1 else 0)) +
    (k+1)*(2*n+3-k) * (if score l = k then 1 else 0) +
    (k+2).choose 2 * (if score l = k+1 then 1 else 0) := by
  let j := score l
  let b := range (j+1)
  let u := range (2*n+4)
  have hb : b ⊆ u := range_mono (by dsimp [j]; omega)
  have black : (∑ p ∈ draws n, if p ⊆ b then 1 else 0 : ℕ) = (j+1).choose 2 := by
    have e : (draws n).filter (fun p => p ⊆ b) = b.powersetCard 2 := by
      ext p
      rw [mem_filter, draws, mem_powersetCard, mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hb,h.2⟩,h.1⟩⟩
    rw [sum_boole, e, card_powersetCard, Nat.cast_id, card_range]
  have white : (∑ p ∈ draws n, if Disjoint p b then 1 else 0 : ℕ) =
      (2*n+3-j).choose 2 := by
    have e : (draws n).filter (fun p => Disjoint p b) = (u \ b).powersetCard 2 := by
      ext p
      rw [mem_filter, draws, mem_powersetCard, mem_powersetCard, subset_sdiff]
      tauto
    rw [sum_boole, e, card_powersetCard, Nat.cast_id, card_sdiff_of_subset hb,
      card_range, card_range, show 2*n+4-(j+1) = 2*n+3-j by omega]
  have excl (p) (hp : p ∈ draws n) (h : p ⊆ b) : ¬ Disjoint p b := by
    intro hd
    have he : p = ∅ := by simpa using (hd.mono_right h : Disjoint p p)
    have hc := (mem_powersetCard.mp hp).2
    simp [he] at hc
  have mixed : (∑ p ∈ draws n, if ¬ p ⊆ b ∧ ¬ Disjoint p b then 1 else 0 : ℕ) =
      (j+1)*(2*n+3-j) := by
    have eq : (∑ p ∈ draws n, if p ⊆ b then 1 else 0 : ℕ) +
        (∑ p ∈ draws n, if Disjoint p b then 1 else 0 : ℕ) +
        (∑ p ∈ draws n, if ¬ p ⊆ b ∧ ¬ Disjoint p b then 1 else 0 : ℕ) =
        (2*n+4).choose 2 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      trans ∑ _p ∈ draws n, (1 : ℕ)
      · apply sum_congr rfl
        intro p hp
        by_cases h : p ⊆ b
        · simp [h, excl p hp h]
        · by_cases d : Disjoint p b <;> simp [h,d]
      · simp [draws, card_powersetCard]
    rw [black, white] at eq
    have hj : j ≤ n := hl
    have hw : 2*n+3-j = (2*n+3-j-1)+1 := by omega
    have ht : 2*n+4 = (j+1)+(2*n+3-j) := by omega
    have et : 2*n+4-1 = j+(2*n+3-j) := by omega
    have aux := twice (2*n+4)
    rw [et] at aux
    conv_rhs at aux => lhs; rw [ht]
    have aw := twice (2*n+3-j)
    have ab := twice (j+1)
    rw [Nat.add_sub_cancel] at ab
    nlinarith only [eq, aux, aw, ab, congrArg (fun x => (2*n+3-j)*x) hw]
  trans (∑ p ∈ draws n, if Disjoint p b then 1 else 0 : ℕ) * (if j+1 = k then 1 else 0) +
    (∑ p ∈ draws n, if ¬ p ⊆ b ∧ ¬ Disjoint p b then 1 else 0 : ℕ) * (if j = k then 1 else 0) +
    (∑ p ∈ draws n, if p ⊆ b then 1 else 0 : ℕ) * (if j-1 = k then 1 else 0)
  · simp only [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [score]
    by_cases h : p ⊆ b
    · have d := excl p hp h
      simp only [b,j] at h d ⊢
      simp [h,d]
    · by_cases d : Disjoint p b <;> simp only [b,j] at h d ⊢ <;> simp [h,d]
  rw [white, mixed, black]
  change _ = (if k = 0 then 0 else _ * (if j = k-1 then 1 else 0)) + _ * (if j = k then 1 else 0) + _ * (if j = k+1 then 1 else 0)
  congr 1
  · congr 1
    · by_cases e : j+1 = k
      · subst k; simp [show 2*n+4-(j+1) = 2*n+3-j by omega]
      · by_cases z : k = 0
        · simp [z]
        · simp [z,e,show j ≠ k-1 by omega]
    · by_cases e : j = k <;> simp [e]
  · by_cases e : j = k+1
    · simp [e, Nat.add_assoc]
    · by_cases h : j = 0
      · simp [h]
      · simp [e, show j-1 ≠ k by omega]

private lemma lastDraw (n k : ℕ) : H (n+1) k =
      (if k = 0 then 0 else (2*n+4-k).choose 2 * H n (k-1)) +
      (k+1)*(2*n+3-k) * H n k + (k+2).choose 2 * H n (k+1) := by
  have repr (a i : ℕ) : H a i =
      ∑ l ∈ histories a, if score l = i then 1 else 0 := by simp [sum_boole,H]
  simp only [repr]
  rw [histories, sum_image, sum_product, sum_comm]
  · trans ∑ l ∈ histories n,
        ((if k = 0 then 0 else (2*n+4-k).choose 2 * (if score l = k-1 then 1 else 0)) +
        (k+1)*(2*n+3-k) * (if score l = k then 1 else 0) +
        (k+2).choose 2 * (if score l = k+1 then 1 else 0))
    · exact sum_congr rfl fun l hl => localCount n k l (bound hl)
    · simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, mul_sum]
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    simpa using h

private lemma twoQ (n : ℕ) : (n.choose 2 : ℚ) = n * ((n : ℚ)-1) / 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := twice (n+1)
    rw [Nat.add_sub_cancel] at h
    have e : (((n+1).choose 2 : ℕ) : ℚ)*2 = (n+1 : ℚ)*n := by exact_mod_cast h
    push_cast
    linarith

private lemma sameQ (n k : ℕ) (hk : k ≤ n+1) :
    (n.choose k : ℚ) = ((n+1).choose k : ℚ) * (n+1-k : ℚ) / (n+1 : ℚ) := by
  apply (eq_div_iff (by positivity : (n+1 : ℚ) ≠ 0)).2
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
  push_cast [Nat.cast_sub hk] at h
  exact h

private lemma nextQ (n k : ℕ) :
    (n.choose (k+1) : ℚ) = (n.choose k : ℚ) * (n-k : ℚ) / (k+1 : ℚ) := by
  by_cases hk : k ≤ n
  · apply (eq_div_iff (by positivity : (k+1 : ℚ) ≠ 0)).2
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.choose_eq_zero_of_lt (show n < k by omega)]

private lemma prevQ (n k : ℕ) (hk : k ≤ n+1) (hp : k ≠ 0) :
    (n.choose (k-1) : ℚ) = ((n+1).choose k : ℚ) * k / (n+1 : ℚ) := by
  have a : ((n+1).choose k : ℚ) = (n.choose (k-1) : ℚ) + n.choose k := by
    cases k with
    | zero => contradiction
    | succ k => simp [Nat.choose]
  have h := sameQ n k hk
  rw [show (n.choose (k-1) : ℚ) = ((n+1).choose k : ℚ) - n.choose k by linarith, h]
  field_simp
  ring

private lemma lower (n k : ℕ) (hk : k ≤ n+1) :
    (if k = 0 then 0 else N n (k-1)) =
      ((n+1).choose k : ℚ) * ((n+2).choose k : ℚ) * k / ((n+1 : ℚ)*(n+2)) := by
  by_cases z : k = 0
  · simp [z]
  rw [if_neg z, N, prevQ n k hk z, prevQ (n+1) k (by omega) z,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  push_cast
  have hp : (k : ℚ) ≠ 0 := by exact_mod_cast z
  rw [sub_add_cancel]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private lemma formula (n k : ℕ) (hk : k ≤ n+1) :
    ((n+3).choose 2 : ℚ) * N (n+1) k =
    ((2*n+4-k).choose 2 : ℚ) * (if k = 0 then 0 else N n (k-1)) +
    (((k+1)*(2*n+3-k) : ℕ) : ℚ) * N n k +
    ((k+2).choose 2 : ℚ) * N n (k+1) := by
  rw [lower n k hk, twoQ, twoQ, twoQ, N, N, N, nextQ n k, nextQ (n+1) k,
    sameQ n k hk]
  have e := sameQ (n+1) k (by omega)
  conv_rhs =>
    lhs; rhs; rhs; lhs; rhs; rw [e]
  conv_rhs =>
    rhs; rhs; lhs; rhs; lhs; lhs; rw [e]
  push_cast [Nat.cast_sub (by omega : k ≤ 2*n+4), Nat.cast_sub (by omega : k ≤ 2*n+3)]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_440796_c2.main := by
  refine ⟨?_, fun n k l hl => localCount n k l (bound hl), lastDraw⟩
  intro n
  induction n with
  | zero =>
    intro k
    cases k <;> simp [H, histories, filter_singleton, score, decorations, N]
  | succ n ih =>
    intro k
    by_cases hk : k ≤ n+1
    · have d : decorations (n+1) = decorations n * (n+3).choose 2 := by
        simp [decorations, prod_range_succ]
      rw [lastDraw, d, Nat.cast_mul, mul_assoc (decorations n : ℚ), formula n k hk]
      split_ifs <;> simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_mul, ih] <;> ring
    · have he : H (n+1) k = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro l h
        obtain ⟨hl,e⟩ := mem_filter.mp h
        exact hk (e ▸ bound hl)
      simp [he,N,Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]
