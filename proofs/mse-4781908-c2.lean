import OMAStatements.S_mse_4781908_c2

-- Source: https://math.stackexchange.com/questions/4781908/is-there-an-algorithm-for-this-variant-of-the-dominating-set-problem
-- Credit: C. Eyusd
-- Credit: bigdegenenergy

open Finset OMA.S_mse_4781908_c2

namespace OMA

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem pick_max (U : Finset (Fin n)) (h : U.Nonempty) (a : Fin n) :
    (hit G U a).card ≤ (hit G U (pick G U h)).card := by
  have hp : pick G U h ∈ univ.filter
      (fun u => (hit G U u).card = univ.sup (fun v => (hit G U v).card)) :=
    min'_mem _ _
  rw [(mem_filter.1 hp).2]
  exact le_sup (f := fun v => (hit G U v).card) (mem_univ a)

theorem hit_sub (U : Finset (Fin n)) (a : Fin n) : hit G U a ⊆ U :=
  filter_subset _ _

theorem hit_pos (U : Finset (Fin n)) (h : U.Nonempty) :
    0 < (hit G U (pick G U h)).card :=
  let ⟨a, ha⟩ := h
  (card_pos.2 ⟨a, mem_filter.2 ⟨ha, Or.inl rfl⟩⟩).trans_le (pick_max G U h a)

theorem covers (m : ℕ) (U : Finset (Fin n)) (hU : U.card ≤ m) :
    ∀ v ∈ U, ∃ a ∈ greedy G m U, a = v ∨ G.Adj a v := by
  induction m generalizing U with
  | zero =>
    intro v hv
    simp [card_eq_zero.1 (Nat.le_zero.1 hU)] at hv
  | succ m ih =>
    intro v hv
    have h : U.Nonempty := ⟨v, hv⟩
    simp only [greedy, dif_pos h]
    by_cases hh : v ∈ hit G U (pick G U h)
    · exact ⟨_, mem_insert_self _ _, (mem_filter.1 hh).2⟩
    · obtain ⟨b, hb, hbv⟩ := ih (U \ hit G U (pick G U h)) (by
        have := card_sdiff_add_card_eq_card (hit_sub G U (pick G U h))
        have := hit_pos G U h
        omega) v (mem_sdiff.2 ⟨hv, hh⟩)
      exact ⟨b, mem_insert_of_mem hb, hbv⟩

theorem average (A U : Finset (Fin n)) (hA : dominates G A) (h : U.Nonempty) :
    U.card ≤ A.card * (hit G U (pick G U h)).card :=
  calc U.card
    _ ≤ (A.biUnion (hit G U)).card := card_le_card fun v hv =>
        let ⟨a, ha, hav⟩ := hA v; mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hv, hav⟩⟩
    _ ≤ ∑ a ∈ A, (hit G U a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ A, (hit G U (pick G U h)).card := sum_le_sum fun a _ => pick_max G U h a
    _ = _ := by simp

theorem bound (A : Finset (Fin n)) (hA : dominates G A) (j : ℕ) :
    ∀ m (U : Finset (Fin n)), U.card < 2 ^ j → (greedy G m U).card ≤ A.card * j := by
  induction j with
  | zero =>
    intro m U hU
    have : U = ∅ := card_eq_zero.1 (Nat.lt_one_iff.1 (by simpa using hU))
    cases m <;> simp [*, greedy]
  | succ j ih =>
    intro m U hU
    by_cases hk : A.card = 0
    · have : U = ∅ := by
        by_contra hne
        have hc := average G A U hA (nonempty_iff_ne_empty.2 hne)
        rw [hk, Nat.zero_mul] at hc
        exact hne (card_eq_zero.1 (Nat.eq_zero_of_le_zero hc))
      cases m <;> simp [*, greedy]
    · let t := 2 ^ j
      let d := t ⌈/⌉ A.card
      have hk0 : 0 < A.card := Nat.pos_of_ne_zero hk
      have aux : ∀ b m (U : Finset (Fin n)), U.card < t + b * d →
          (greedy G m U).card ≤ A.card * j + b := by
        intro b
        induction b with
        | zero =>
          intro m U hu
          exact ih m U (by simpa [t] using hu)
        | succ b ib =>
          intro m U hu
          by_cases ht : U.card < t
          · exact (ih m U ht).trans (Nat.le_add_right _ _)
          · cases m with
            | zero => simp [greedy]
            | succ m =>
              have h : U.Nonempty := card_pos.1 <|
                (pow_pos (by decide : 0 < 2) j).trans_le (Nat.le_of_not_lt ht)
              have hhit : d ≤ (hit G U (pick G U h)).card :=
                (ceilDiv_le_iff_le_mul hk0).2 <|
                  (Nat.le_of_not_lt ht).trans (average G A U hA h)
              have hr : (U \ hit G U (pick G U h)).card < t + b * d := by
                have := card_sdiff_add_card_eq_card (hit_sub G U (pick G U h))
                rw [Nat.succ_mul] at hu
                omega
              simp only [greedy, dif_pos h]
              exact (card_insert_le _ _).trans (Nat.add_le_add_right (ib m _ hr) 1)
      have htd : t ≤ A.card * d := le_smul_ceilDiv hk0
      rw [pow_succ, Nat.mul_two] at hU
      exact (aux A.card m U (by omega)).trans_eq (Nat.mul_succ _ _).symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mse_4781908_c2.main := by
  intro n G _
  let S := greedy G n univ
  have hd : dominates G S := fun v => covers G n univ (by simp) v (mem_univ v)
  refine ⟨hd, hd, ?_⟩
  intro A B hA hB
  let j := Nat.log 2 n + 1
  have hn : n < 2 ^ j := Nat.lt_pow_succ_log_self (by decide) n
  have ha := bound G A hA j n univ (by simpa using hn)
  have hb := bound G B hB j n univ (by simpa using hn)
  change S.card ≤ A.card * j at ha
  change S.card ≤ B.card * j at hb
  change 2 * cost S S ≤ 3 * j * cost A B
  simp only [cost, inter_self, Nat.mul_assoc, Nat.mul_add]
  rw [Nat.mul_comm j A.card, Nat.mul_comm j B.card]
  omega
