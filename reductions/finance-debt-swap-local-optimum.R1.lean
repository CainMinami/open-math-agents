import OMAStatements.S_finance_debt_swap_local_optimum

-- Reduction finance-debt-swap-local-optimum.R1 of Can Pareto-improving debt swaps be driven to a local optimum in polynomial time?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_finance_debt_swap_local_optimum_R1

open OMA.S_finance_debt_swap_local_optimum
open Finset

/- The model and the forest viewpoint are from Froese, Hoefer and Wilhelmi,
   Dynamic Debt Swapping in Financial Networks, arXiv:2302.11250v2, sections 2-4.
   We track the binary lengths of both payments and unpaid balances. Their
   monotonicity limits the number of times a swap changes any of these lengths.
   Within a block of constant lengths the clearing equations become linear.
   The three hypotheses below are open obligations. -/

-- Compute a single swap and append its indices. Minimize the remaining budget,
-- then maximize the ordered payment gap. At a local optimum the state is fixed.
-- The second function extracts the accumulated sequence from the state.
def H1 : Prop :=
  ∃ g h : List Bool → List Bool, PolyTimeFun g ∧ PolyTimeFun h ∧
    ∀ n m (N : FinNet n m), ValidNet N → ∀ s : List (Fin m × Fin m),
      let E := fun (M : FinNet n m) (r : List (Fin m × Fin m)) =>
        encodeNet M ++ r.flatMap (fun p => true :: encodeNat p.1.val ++ encodeNat p.2.val)
      let B := fun (M : FinNet n m) (a : Fin n → ℕ) =>
        ∑ e, ((M.liab e - edgePay M a e).size +
          ((M.liab e).size - (edgePay M a e).size))
      h (E N s) = encodeSwaps s ∧
      ((¬ ∃ i j, IsSemiPositiveSwap N i j) → g (E N s) = E N s) ∧
      ((∃ i j, IsSemiPositiveSwap N i j) → ∃ i j, IsSemiPositiveSwap N i j ∧
        g (E N s) = E (applySwap N i j) (s ++ [(i,j)]) ∧
        ∀ a b, IsClearing N a → IsClearing (applySwap N i j) b →
        ∀ x y z, IsSemiPositiveSwap N x y → IsClearing (applySwap N x y) z →
          B (applySwap N i j) b ≤ B (applySwap N x y) z ∧
          (B (applySwap N i j) b = B (applySwap N x y) z →
            edgePay N a y - edgePay N a x ≤ edgePay N a j - edgePay N a i))

-- A generic bounded loop on bit strings. Its output can be arbitrary if an
-- intermediate string exceeds the stated size guard.
def H2 : Prop :=
  ∀ g h : List Bool → List Bool, PolyTimeFun g → PolyTimeFun h → ∀ c : ℕ,
    ∃ f : List Bool → List Bool, PolyTimeFun f ∧ ∀ x : List Bool,
      (∀ t ≤ (x.length + 2) ^ c, (g^[t] x).length ≤ x.length + t * (4 * x.length + 3)) →
      f x = h (g^[(x.length + 2) ^ c] x)

-- A finite forest problem with local flow constraints. A marks the strictly
-- partly paid contracts and F counts incoming payments. Each increase d passes
-- through a unique such contract if one exists. B fixes all binary lengths.
-- Bound runs in which even competing moves stay in those ranges and the chosen
-- ordered gap is maximal. No clearing or machine predicate occurs here.
def H3 : Prop :=
  ∃ c : ℕ, ∀ n m : ℕ,
    let A := fun (M : FinNet n m) (p : Fin m → ℕ) e => 0 < p e ∧ p e < M.liab e
    let F := fun (M : FinNet n m) (p : Fin m → ℕ) v =>
      ∑ e ∈ Finset.univ.filter (fun e => M.cr e = v), p e
    let B := fun (M : FinNet n m) (p q : Fin m → ℕ) =>
      ∀ e, (p e).size = (q e).size ∧ (M.liab e - p e).size = (M.liab e - q e).size
    let move := fun (M : FinNet n m) (p q : Fin m → ℕ) i j =>
      ValidSwap M i j ∧ q ≤ M.liab ∧ ∃ d : Fin n → ℕ, 0 < d (M.cr i) + d (M.cr j) ∧
        (∀ v, F (applySwap M i j) q v = F M p v + d v) ∧
        ∀ e, q e = p e + if A M p e then d (M.de e) else 0
    ∀ (N : ℕ → FinNet n m) (p : ℕ → Fin m → ℕ) (k : ℕ),
      (∀ t ≤ k, ValidNet (N t) ∧ p t ≤ (N t).liab ∧
        (∀ e f, (N t).de e = (N t).de f → A (N t) (p t) e → A (N t) (p t) f → e = f) ∧
        ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∀ e, (N t).cr e = v →
          (N t).de e ∈ S → ¬ A (N t) (p t) e) →
      (∀ t < k, ∃ i j, N (t+1) = applySwap (N t) i j ∧
        move (N t) (p t) (p (t+1)) i j ∧ B (N t) (p t) (p (t+1)) ∧
        ∀ x y q, move (N t) (p t) q x y →
          B (N t) (p t) q ∧ p t y - p t x ≤ p t j - p t i) →
      k < ((encodeNet (N 0)).length + 2) ^ c

variable {n m : ℕ}

lemma edge_bound (N : FinNet n m) (a : Fin n → ℕ) (e : Fin m) : edgePay N a e ≤ N.liab e :=
  min_le_left _ _

lemma edge_mono (N : FinNet n m) {a b : Fin n → ℕ} (h : a ≤ b) (e : Fin m) :
    edgePay N a e ≤ edgePay N b e :=
  min_le_min le_rfl (Nat.sub_le_sub_right (h _) _)

lemma upper_feasible (N : FinNet n m) (a : Fin n → ℕ) (v : Fin n) :
    N.ext v + ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N a e ≤
      N.ext v + ∑ e, N.liab e := by
  apply Nat.add_le_add_left
  exact le_trans (sum_le_sum fun e _ => edge_bound N a e)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)

lemma mon_receipts (N : FinNet n m) {a b : Fin n → ℕ} (h : a ≤ b) (v : Fin n) :
    N.ext v + ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N a e ≤
      N.ext v + ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N b e := by
  exact Nat.add_le_add_left (sum_le_sum fun e _ => edge_mono N h e) _

-- Descend from the upper bound, retaining dominance of all postfixed points.
lemma greatest_bounded (F : (Fin n → ℕ) → Fin n → ℕ) (hf : Monotone F)
    (u : Fin n → ℕ) (hu : ∀ a, F a ≤ u) :
    ∃ a, F a = a ∧ ∀ b, b ≤ F b → b ≤ a := by
  suffices aux : ∀ t : ℕ, ∀ c : Fin n → ℕ, (∑ v, c v) = t → F c ≤ c →
      (∀ b, b ≤ F b → b ≤ c) → ∃ a, F a = a ∧ ∀ b, b ≤ F b → b ≤ a from
    aux _ u rfl (hu u) fun b hb => le_trans hb (hu b)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro c hsum hc hb
    by_cases h : F c = c
    · exact ⟨c, h, hb⟩
    have hex : ∃ v, F c v < c v := by
      by_contra! hh
      exact h (le_antisymm hc hh)
    obtain ⟨v, hv⟩ := hex
    have hlt : (∑ w, F c w) < t := by
      rw [← hsum]
      exact sum_lt_sum (fun w _ => hc w) ⟨v, mem_univ _, hv⟩
    exact ih _ hlt (F c) rfl (hf hc) fun b h' => le_trans h' (hf (hb b h'))

lemma greatest_assets (N : FinNet n m) :
    ∃ a, IsClearing N a ∧
      ∀ b : Fin n → ℕ, (∀ v, b v ≤ N.ext v +
        ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N b e) → b ≤ a := by
  let F (a : Fin n → ℕ) (v : Fin n) :=
    N.ext v + ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N a e
  obtain ⟨a, ha, h⟩ := greatest_bounded F (fun _ _ h => mon_receipts N h)
    (fun v => N.ext v + ∑ e, N.liab e) (upper_feasible N)
  exact ⟨a, ⟨fun v => (congrFun ha v).symm, fun b hb => h b fun v => (hb v).le⟩, h⟩

lemma clearing_unique {N : FinNet n m} {a b : Fin n → ℕ}
    (ha : IsClearing N a) (hb : IsClearing N b) : a = b :=
  le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)

lemma dominates_postfixed {N : FinNet n m} {a b : Fin n → ℕ}
    (ha : IsClearing N a) (hb : ∀ v, b v ≤ N.ext v +
      ∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N b e) : b ≤ a := by
  obtain ⟨c, hc, h⟩ := greatest_assets N
  exact (h b hb).trans (ha.2 c hc.1)

-- The coordinatewise maximum is postfixed after the swap.
lemma swap_comparison {N : FinNet n m} {i j : Fin m} {a b : Fin n → ℕ}
    (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b)
    (hi : a (N.cr i) ≤ b (N.cr i)) (hj : a (N.cr j) ≤ b (N.cr j)) : a ≤ b := by
  have hh : a ⊔ b ≤ b := by
    apply dominates_postfixed hb
    intro v
    apply max_le
    · have hle := (hb.1 v).le.trans
        (mon_receipts (applySwap N i j) (show b ≤ a ⊔ b from le_sup_right) v)
      by_cases hv : N.cr i = v
      · exact (hv ▸ hi : a v ≤ b v).trans hle
      by_cases hw : N.cr j = v
      · exact (hw ▸ hj : a v ≤ b v).trans hle
      have he : univ.filter (fun e => (applySwap N i j).cr e = v) =
          univ.filter (fun e => N.cr e = v) := by
        ext e
        simp only [mem_filter, mem_univ, true_and]
        by_cases h : e = i
        · simp [applySwap, h, hv, hw]
        by_cases k : e = j
        · simp [applySwap, k, hw, hv, show j ≠ i from k ▸ h]
        simp [applySwap, h, k]
      rw [he]
      exact (ha.1 v).le.trans (mon_receipts N (show a ≤ a ⊔ b from le_sup_left) v)
    · exact (hb.1 v).le.trans
        (mon_receipts (applySwap N i j) (show b ≤ a ⊔ b from le_sup_right) v)
  exact le_trans le_sup_left hh

lemma swap_valid {N : FinNet n m} (hn : ValidNet N) {i j : Fin m}
    (h : ValidSwap N i j) : ValidNet (applySwap N i j) := by
  refine ⟨fun e => ⟨?_, (hn.1 e).2⟩, hn.2⟩
  change N.de e ≠ if e = i then N.cr j else if e = j then N.cr i else N.cr e
  split
  · subst e
    exact h.2.2.2.1
  split
  · subst e
    exact h.2.2.2.2.1
  exact (hn.1 e).1

lemma swap_progress {N : FinNet n m} {i j : Fin m} (h : IsSemiPositiveSwap N i j)
    {a b : Fin n → ℕ} (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b) :
    a ≤ b ∧ (∑ v, a v) < ∑ v, b v := by
  obtain ⟨_, c, d, hc, hd, hcd⟩ := h
  rw [clearing_unique hc ha, clearing_unique hd hb] at hcd
  have hle : a ≤ b := by
    apply swap_comparison ha hb <;> omega
  refine ⟨hle, sum_lt_sum (fun v _ => hle v) ?_⟩
  rcases hcd with hh | hh
  · exact ⟨N.cr i, mem_univ _, hh.1⟩
  · exact ⟨N.cr j, mem_univ _, hh.2⟩

lemma nat_bits (x : ℕ) : (encodeNat x).length = 2 * x.size + 1 := by
  unfold encodeNat
  rw [List.length_append, ← Nat.size_eq_bits_len]
  have len (l : List Bool) : (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons b l ih => simp [ih]; omega
  rw [len]
  rfl

lemma flat_size (f : Fin m → List Bool) :
    ((List.finRange m).flatMap f).length = ∑ e, (f e).length := by
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

lemma net_length (N : FinNet n m) :
    (encodeNet N).length = (encodeNat n).length + (encodeNat m).length +
      (∑ v, (encodeNat (N.ext v)).length) +
      (∑ e, (encodeNat (N.de e).val).length) +
      (∑ e, (encodeNat (N.cr e).val).length) +
      (∑ e, (encodeNat (N.liab e)).length) +
      (∑ e, (encodeNat (N.rank e)).length) := by
  simp only [encodeNet, List.length_append, flat_size, sum_add_distrib, Nat.add_assoc]

lemma net_edges (N : FinNet n m) :
    m ≤ (encodeNet N).length ∧ 2 * (∑ e, (N.liab e).size) ≤ (encodeNet N).length := by
  rw [net_length]
  have he : (∑ e, (encodeNat (N.liab e)).length) =
      2 * (∑ e, (N.liab e).size) + m := by
    simp only [nat_bits, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

lemma swap_length (N : FinNet n m) (i j : Fin m) :
    (encodeNet (applySwap N i j)).length = (encodeNet N).length := by
  have he : (∑ e, (encodeNat ((applySwap N i j).cr e).val).length) =
      ∑ e, (encodeNat (N.cr e).val).length := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap i j) (fun e => (encodeNat (N.cr e).val).length))
    refine sum_congr rfl fun e _ => ?_
    rw [Equiv.swap_apply_def]
    simp only [applySwap]
    split_ifs <;> rfl
  rw [net_length, net_length, he]
  rfl

lemma size_small (t : ℕ) : t.size ≤ t :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

lemma pair_length (i j : Fin m) :
    (true :: encodeNat i.val ++ encodeNat j.val).length ≤ 4 * m + 3 := by
  simp only [List.length_append, List.length_cons, nat_bits]
  have := size_small i.val
  have := size_small j.val
  omega

-- Each contract contributes at most twice the bit length of its liability.
lemma budget_bound (N : FinNet n m) (a : Fin n → ℕ) :
    (∑ e, ((N.liab e - edgePay N a e).size +
      ((N.liab e).size - (edgePay N a e).size))) ≤ (encodeNet N).length := by
  refine le_trans ?_ (net_edges N).2
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  have := Nat.size_le_size (Nat.sub_le (N.liab e) (edgePay N a e))
  omega

lemma band_step (L p q : Fin m → ℕ) (h : p ≤ q) (hq : q ≤ L) :
    let B := fun r : Fin m → ℕ =>
      ∑ e, ((L e - r e).size + ((L e).size - (r e).size))
    B q ≤ B p ∧ (B q = B p → ∀ e, (p e).size = (q e).size ∧
      (L e - p e).size = (L e - q e).size) := by
  intro B
  have hle (e : Fin m) : (L e - q e).size + ((L e).size - (q e).size) ≤
      (L e - p e).size + ((L e).size - (p e).size) :=
    Nat.add_le_add (Nat.size_le_size (Nat.sub_le_sub_left (h e) _))
      (Nat.sub_le_sub_left (Nat.size_le_size (h e)) _)
  refine ⟨sum_le_sum (fun e _ => hle e), ?_⟩
  intro he e
  by_contra hne
  apply he.not_lt
  refine sum_lt_sum (fun f _ => hle f) ⟨e, mem_univ _, ?_⟩
  have h₁ := Nat.size_le_size (h e)
  have h₂ := Nat.size_le_size (hq e)
  have h₃ := Nat.size_le_size (Nat.sub_le_sub_left (h e) (L e))
  omega

-- Remove the last-ranked contract to compute total spending.
lemma allocated (s : Finset (Fin m)) (r L : Fin m → ℕ) (x : ℕ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j) :
    (∑ e ∈ s, min (L e) (x - ∑ f ∈ s.filter (fun f => r f < r e), L f)) =
      min (∑ e ∈ s, L e) x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image r h
    have hf : s.filter (fun f => r f < r i) = s.erase i := by
      ext e
      simp only [mem_filter, mem_erase]
      constructor
      · exact fun ⟨he, ht⟩ => ⟨by rintro rfl; exact lt_irrefl _ ht, he⟩
      · exact fun ⟨hne, he⟩ => ⟨he, lt_of_le_of_ne (hmax e he)
          (fun heq => hne (hr _ he _ hi heq))⟩
    have sub (e : Fin m) (he : e ∈ s.erase i) :
        s.filter (fun f => r f < r e) = (s.erase i).filter (fun f => r f < r e) := by
      ext f
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hfs, ht⟩ => ⟨⟨by rintro rfl; exact (hmax e (mem_of_mem_erase he)).not_gt ht,
        hfs⟩, ht⟩, fun h => ⟨h.1.2, h.2⟩⟩
    have recs := ih (s.erase i) (erase_ssubset hi)
      (fun a ha b hb => hr a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    rw [← sum_erase_add _ _ hi, ← sum_erase_add _ L hi, hf]
    rw [sum_congr (s₁ := s.erase i) rfl (fun e he => by rw [sub e he] :
       ∀ e ∈ s.erase i, min (L e) (x - ∑ f ∈ s.filter (fun f => r f < r e), L f) =
        min (L e) (x - ∑ f ∈ (s.erase i).filter (fun f => r f < r e), L f)), recs]
    omega

lemma out_total {N : FinNet n m} (hn : ValidNet N) (a : Fin n → ℕ) (v : Fin n) :
    (∑ e ∈ univ.filter (fun e => N.de e = v), edgePay N a e) =
      min (∑ e ∈ univ.filter (fun e => N.de e = v), N.liab e) (a v) := by
  let s := univ.filter (fun e => N.de e = v)
  have hr : ∀ i ∈ s, ∀ j ∈ s, N.rank i = N.rank j → i = j := by
    intro i hi j hj
    exact hn.2 i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [← allocated s N.rank N.liab (a v) hr]
  refine sum_congr rfl (fun e he => ?_)
  have hd : N.de e = v := (mem_filter.mp he).2
  simp only [edgePay, hd, s, filter_filter]

lemma asset_total {N : FinNet n m} {a : Fin n → ℕ} (ha : IsClearing N a) :
    (∑ v, a v) = (∑ v, N.ext v) + ∑ e, edgePay N a e := by
  rw [sum_congr rfl (fun v _ => ha.1 v), sum_add_distrib, sum_fiberwise]

-- An unconditional finite bound. The sum of liabilities can be exponential
-- in the length of the input.
lemma sum_step {N : FinNet n m} {i j : Fin m} (h : IsSemiPositiveSwap N i j)
    {a b : Fin n → ℕ} (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b) :
    (∑ e, edgePay N a e) < ∑ e, edgePay (applySwap N i j) b e := by
  have hs := (swap_progress h ha hb).2
  rw [asset_total ha, asset_total hb] at hs
  exact Nat.lt_of_add_lt_add_left hs

lemma terminating (N : FinNet n m) :
    ∃ s, ValidSemiPosSeq N s ∧ s.length ≤ ∑ e, N.liab e := by
  suffices aux : ∀ t : ℕ, ∀ (M : FinNet n m) (a : Fin n → ℕ), IsClearing M a →
      (∑ e, M.liab e) - (∑ e, edgePay M a e) = t →
      ∃ s, ValidSemiPosSeq M s ∧ s.length ≤ t by
    obtain ⟨a, ha, _⟩ := greatest_assets N
    obtain ⟨s, h, hl⟩ := aux _ N a ha rfl
    exact ⟨s, h, hl.trans (Nat.sub_le _ _)⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro M a ha ht
    by_cases h : ∃ i j, IsSemiPositiveSwap M i j
    · obtain ⟨i, j, h⟩ := h
      obtain ⟨b, hb, _⟩ := greatest_assets (applySwap M i j)
      have hlt := sum_step h ha hb
      have hup : (∑ e, edgePay (applySwap M i j) b e) ≤ ∑ e, M.liab e :=
        sum_le_sum (fun e _ => edge_bound (applySwap M i j) b e)
      have hdec : (∑ e, M.liab e) - (∑ e, edgePay (applySwap M i j) b e) < t := by omega
      obtain ⟨s, hs, hl⟩ := ih _ hdec (applySwap M i j) b hb rfl
      exact ⟨(i,j) :: s, by rw [ValidSemiPosSeq]; exact ⟨h, hs⟩, by simp only [List.length_cons]; omega⟩
    · exact ⟨[], by rwa [ValidSemiPosSeq], Nat.zero_le _⟩

-- Summing assets over all banks shows that no improved bank retains a surplus.
lemma full_use {N : FinNet n m} {i j : Fin m} {a b : Fin n → ℕ}
    (hn : ValidNet N) (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b)
    (hab : a ≤ b) (v : Fin n) (hv : a v < b v) :
    a v < ∑ e ∈ univ.filter (fun e => N.de e = v), N.liab e := by
  let L := fun w => ∑ e ∈ univ.filter (fun e => N.de e = w), N.liab e
  have hout (c : Fin n → ℕ) : (∑ w, min (L w) (c w)) = ∑ e, edgePay N c e := by
    simp_rw [show ∀ w, min (L w) (c w) =
      ∑ e ∈ univ.filter (fun e => N.de e = w), edgePay N c e from
        fun w => (out_total hn c w).symm]
    rw [sum_fiberwise]
  have he : (∑ w, (b w + min (L w) (a w))) = ∑ w, (a w + min (L w) (b w)) := by
    rw [sum_add_distrib, sum_add_distrib, asset_total ha, asset_total hb, hout, hout]
    change (∑ w, N.ext w) + (∑ e, edgePay N b e) + (∑ e, edgePay N a e) =
      (∑ w, N.ext w) + (∑ e, edgePay N a e) + (∑ e, edgePay N b e)
    exact add_right_comm _ _ _
  change a v < L v
  by_contra! h
  apply he.symm.not_lt
  exact sum_lt_sum (fun w _ => by have hw : a w ≤ b w := hab w; omega) ⟨v, mem_univ _, by omega⟩

-- A set in which everyone receives a marginal unit from inside could raise
-- its assets by one unit, contradicting maximality.
lemma no_internal {N : FinNet n m} {a : Fin n → ℕ} (ha : IsClearing N a)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ e, N.cr e = v → N.de e ∈ S →
      edgePay N (fun w => a w + 1) e ≤ edgePay N a e := by
  by_contra! h
  let c := fun w => a w + if w ∈ S then 1 else 0
  have hac : a ≤ c := fun w => Nat.le_add_right _ _
  have hca : c ≤ a := by
    apply dominates_postfixed ha
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨e, he, hd, hlt⟩ := h w hw
      have heq : edgePay N (fun w => a w + 1) e = edgePay N c e := by
        simp only [edgePay, c, if_pos hd]
      rw [heq] at hlt
      have hsum : (∑ f ∈ univ.filter (fun f => N.cr f = w), edgePay N a f) <
          ∑ f ∈ univ.filter (fun f => N.cr f = w), edgePay N c f :=
        sum_lt_sum (fun f _ => edge_mono N hac f)
          ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, hlt⟩
      simp only [c, if_pos hw] at *
      have hu := ha.1 w
      omega
    · have hh := (ha.1 w).le.trans (mon_receipts N hac w)
      simpa only [c, if_neg hw, add_zero] using hh
  obtain ⟨w, hw⟩ := hS
  have := hca w
  simp [c, hw] at this

lemma no_closed {N : FinNet n m} {a : Fin n → ℕ} (ha : IsClearing N a)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hout : ∀ v ∈ S, ∃ e, N.de e = v ∧ N.cr e ∈ S ∧
      edgePay N a e < edgePay N (fun w => a w + 1) e) : False := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨v, hv, hh⟩ := no_internal ha S hS
    have aux : ∀ w ∈ S, ∃ e, N.de e = w ∧ N.cr e ∈ S.erase v ∧
        edgePay N a e < edgePay N (fun w => a w + 1) e := by
      intro w hw
      obtain ⟨e, he, hc, hp⟩ := hout w hw
      exact ⟨e, he, mem_erase.mpr ⟨fun h => hp.not_ge (hh e h (he ▸ hw)), hc⟩, hp⟩
    obtain ⟨e, _, hc, _⟩ := aux v hv
    exact ih _ (erase_ssubset hv) ⟨N.cr e, hc⟩ (fun w hw => aux w (mem_of_mem_erase hw))

-- If both creditors strictly gained, the improved banks would form a nonempty
-- set closed under the next unit of outgoing payment in the original network.
lemma no_positive {N : FinNet n m} (hn : ValidNet N) {i j : Fin m} {a b : Fin n → ℕ}
    (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b)
    (hi : a (N.cr i) < b (N.cr i)) (hj : a (N.cr j) < b (N.cr j)) : False := by
  have hab := swap_comparison ha hb hi.le hj.le
  let S := univ.filter fun v => a v < b v
  refine no_closed ha S ⟨N.cr i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ ?_
  intro v hv
  have hlt := (mem_filter.mp hv).2
  have huse := full_use hn ha hb hab v hlt
  let c := fun w => a w + 1
  have hs : (∑ e ∈ univ.filter (fun e => N.de e = v), edgePay N a e) <
      ∑ e ∈ univ.filter (fun e => N.de e = v), edgePay N c e := by
    rw [out_total hn, out_total hn]
    dsimp only [c]
    omega
  obtain ⟨e, he, hpay⟩ := exists_lt_of_sum_lt hs
  have hd := (mem_filter.mp he).2
  refine ⟨e, hd, mem_filter.mpr ⟨mem_univ _, ?_⟩, hpay⟩
  by_cases hw : N.cr i = N.cr e
  · exact hw ▸ hi
  by_cases hz : N.cr j = N.cr e
  · exact hz ▸ hj
  have hset : univ.filter (fun f => (applySwap N i j).cr f = N.cr e) =
      univ.filter (fun f => N.cr f = N.cr e) := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    by_cases h : f = i
    · simp [applySwap, h, hw, hz]
    by_cases k : f = j
    · simp [applySwap, k, hw, hz, show j ≠ i from k ▸ h]
    simp [applySwap, h, k]
  have hp : edgePay N c e ≤ edgePay N b e := by
    simp only [edgePay, c, hd]
    exact min_le_min le_rfl (Nat.sub_le_sub_right hlt _)
  rw [ha.1 (N.cr e), hb.1 (N.cr e), hset]
  apply Nat.add_lt_add_left
  exact sum_lt_sum (fun f _ => edge_mono N hab f)
    ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, hpay.trans_le hp⟩

lemma unique_partial {N : FinNet n m} (hn : ValidNet N) (a : Fin n → ℕ) {i j : Fin m}
    (hd : N.de i = N.de j) (hi : 0 < edgePay N a i) (hj : 0 < edgePay N a j)
    (hpi : edgePay N a i < N.liab i) (hpj : edgePay N a j < N.liab j) : i = j := by
  have aux (e f : Fin m) (h : N.de e = N.de f) (hp : 0 < edgePay N a f)
      (hu : edgePay N a e < N.liab e) : N.rank f ≤ N.rank e := by
    by_contra! hlt
    let s := univ.filter fun g => N.de g = N.de f ∧ N.rank g < N.rank f
    have he : e ∈ s := mem_filter.mpr ⟨mem_univ _, h, hlt⟩
    have sub : univ.filter (fun g => N.de g = N.de e ∧ N.rank g < N.rank e) ⊆ s.erase e := by
      intro g hg
      obtain ⟨hg₁, hg₂⟩ := (mem_filter.mp hg).2
      exact mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ hg₂,
        mem_filter.mpr ⟨mem_univ _, hg₁.trans h, hg₂.trans hlt⟩⟩
    have ht := sum_le_sum_of_subset_of_nonneg (f := N.liab) sub (fun _ _ _ => Nat.zero_le _)
    have heq := sum_erase_add s N.liab he
    change 0 < min (N.liab f) (a (N.de f) - ∑ g ∈ s, N.liab g) at hp
    simp only [edgePay] at hu
    have heq' := congrArg a h
    omega
  exact hn.2 i j hd (le_antisymm (aux j i hd.symm hi hpj) (aux i j hd hj hpi))

lemma partial_forest {N : FinNet n m} {a : Fin n → ℕ} (ha : IsClearing N a)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ v ∈ S, ∀ e, N.cr e = v → N.de e ∈ S →
      ¬ (0 < edgePay N a e ∧ edgePay N a e < N.liab e) := by
  obtain ⟨v, hv, hh⟩ := no_internal ha S hs
  refine ⟨v, hv, fun e he hd h => ?_⟩
  have := hh e he hd
  simp only [edgePay] at this h
  omega

lemma linear_update {L x y u : ℕ} (hxy : x ≤ y)
    (hsize : (min L (x-u)).size = (min L (y-u)).size ∧
      (L - min L (x-u)).size = (L - min L (y-u)).size) :
    min L (y-u) = min L (x-u) + if 0 < min L (x-u) ∧ min L (x-u) < L then y-x else 0 := by
  have ha : min L (x-u) = 0 ↔ min L (y-u) = 0 := by
    rw [← Nat.size_eq_zero, ← Nat.size_eq_zero (n := min L (y-u)), hsize.1]
  have hb : L - min L (x-u) = 0 ↔ L - min L (y-u) = 0 := by
    rw [← Nat.size_eq_zero, ← Nat.size_eq_zero (n := L - min L (y-u)), hsize.2]
  split <;> omega

-- Inside a block, an actual step yields a linear flow witness.
lemma flow_witness {N : FinNet n m} {i j : Fin m} {a b : Fin n → ℕ}
    (ha : IsClearing N a) (hb : IsClearing (applySwap N i j) b)
    (hs : IsSemiPositiveSwap N i j)
    (hsize : ∀ e, (edgePay N a e).size = (edgePay N b e).size ∧
      (N.liab e - edgePay N a e).size = (N.liab e - edgePay N b e).size) :
    let p := edgePay N a
    let q := edgePay N b
    ∃ d : Fin n → ℕ, 0 < d (N.cr i) + d (N.cr j) ∧
      (∀ v, (∑ e ∈ univ.filter (fun e => (applySwap N i j).cr e = v), q e) =
        (∑ e ∈ univ.filter (fun e => N.cr e = v), p e) + d v) ∧
      ∀ e, q e = p e + if 0 < p e ∧ p e < N.liab e then d (N.de e) else 0 := by
  have hle := (swap_progress hs ha hb).1
  obtain ⟨_, c, u, hc, hu, hh⟩ := hs
  rw [clearing_unique hc ha, clearing_unique hu hb] at hh
  refine ⟨fun v => b v - a v, by dsimp only; omega, ?_, ?_⟩
  · intro v
    have h₁ := ha.1 v
    have h₂ := hb.1 v
    change b v = N.ext v + ∑ e ∈ univ.filter (fun e => (applySwap N i j).cr e = v),
      edgePay N b e at h₂
    have hv : a v ≤ b v := hle v
    dsimp only
    omega
  · intro e
    unfold edgePay at hsize ⊢
    exact linear_update (hle (N.de e)) (hsize e)

-- Conversely, a competitor need only certify lower bounds on the new payments.
-- The new greatest clearing state dominates this witness, and both creditors
-- cannot strictly gain. Thus the competitor is eligible for the greedy rule.
lemma flow_eligible {N : FinNet n m} (hn : ValidNet N) {a : Fin n → ℕ}
    (ha : IsClearing N a) {i j : Fin m} {q : Fin m → ℕ}
    (hvalid : ValidSwap N i j) (hq : q ≤ N.liab)
    (d : Fin n → ℕ) (hd : 0 < d (N.cr i) + d (N.cr j))
    (hinc : ∀ v, (∑ e ∈ univ.filter (fun e => (applySwap N i j).cr e = v), q e) =
        (∑ e ∈ univ.filter (fun e => N.cr e = v), edgePay N a e) + d v)
    (hp : ∀ e, q e = edgePay N a e +
      if 0 < edgePay N a e ∧ edgePay N a e < N.liab e then d (N.de e) else 0)
    {b : Fin n → ℕ} (hb : IsClearing (applySwap N i j) b) :
    IsSemiPositiveSwap N i j ∧ edgePay N a ≤ q ∧ q ≤ edgePay N b := by
  let c := fun v => a v + d v
  have hpay : q ≤ edgePay N c := by
    intro e
    have he : q e ≤ N.liab e := hq e
    have h := hp e
    by_cases h₁ : 0 < edgePay N a e ∧ edgePay N a e < N.liab e
    · rw [if_pos h₁] at h
      simp only [edgePay, c] at h₁ h ⊢
      omega
    · rw [if_neg h₁, add_zero] at h
      rw [h]
      exact edge_mono N (show a ≤ c from fun v => Nat.le_add_right _ _) e
  have hcb : c ≤ b := by
    apply dominates_postfixed hb
    intro v
    change a v + d v ≤ N.ext v +
      ∑ e ∈ univ.filter (fun e => (applySwap N i j).cr e = v), edgePay N c e
    rw [ha.1 v, add_assoc, ← hinc v]
    exact Nat.add_le_add_left (sum_le_sum fun e _ => hpay e) _
  refine ⟨⟨hvalid, a, b, ha, hb, ?_⟩,
    fun e => (hp e).symm ▸ Nat.le_add_right _ _, hpay.trans (edge_mono N hcb)⟩
  have hi : a (N.cr i) + d (N.cr i) ≤ b (N.cr i) := hcb _
  have hj : a (N.cr j) + d (N.cr j) ≤ b (N.cr j) := hcb _
  by_cases h : a (N.cr i) < b (N.cr i)
  · exact Or.inl ⟨h, le_antisymm (by omega) (le_of_not_gt (no_positive hn ha hb h))⟩
  exact Or.inr ⟨by omega, by omega⟩

-- A long trajectory with boundedly many strict drops contains a flat block.
lemma flat_block (b : ℕ → ℕ) (w k : ℕ) (hk : (b 0 + 1) * w ≤ k)
    (hd : ∀ t < k, b (t+1) ≤ b t) :
    ∃ u, u + w ≤ k ∧ ∀ t < w, b (u+t+1) = b (u+t) := by
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : b j ≤ b i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hd j hj).trans (ih (by omega))
  by_contra! hh
  have hdrop (r : ℕ) (hr : r * w ≤ k) : b (r * w) + r ≤ b 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul] at hr ⊢
      obtain ⟨t, ht, ht'⟩ := hh (r * w) hr
      have h₁ := hmono (r * w) (r * w + t) (by omega) (by omega)
      have h₂ := hd (r * w + t) (by omega)
      have h₃ := hmono (r * w + t + 1) (r * w + w) (by omega) hr
      have h₄ := ih (by omega)
      omega
  have := hdrop (b 0 + 1) hk
  omega

lemma grow_word (N : FinNet n m) (i j : Fin m) (s : List (Fin m × Fin m)) :
    let E := fun (M : FinNet n m) (r : List (Fin m × Fin m)) =>
      encodeNet M ++ r.flatMap (fun p => true :: encodeNat p.1.val ++ encodeNat p.2.val)
    (E (applySwap N i j) (s ++ [(i,j)])).length ≤ (E N s).length + (4*m + 3) := by
  intro E
  have h := pair_length i j
  simp only [E, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, swap_length] at *
  omega

-- Track valid prefixes and state size through the iteration, including the
-- case where the initial network already admits no swap.
lemma simulate (M : FinNet n m) (hm : ValidNet M) (T : ℕ)
    (g h : List Bool → List Bool) (P : FinNet n m → Fin m → Fin m → Prop)
    (advance : ∀ N : FinNet n m, ValidNet N → ∀ s : List (Fin m × Fin m),
      let E := fun (K : FinNet n m) (r : List (Fin m × Fin m)) =>
        encodeNet K ++ r.flatMap (fun p => true :: encodeNat p.1.val ++ encodeNat p.2.val)
      h (E N s) = encodeSwaps s ∧
      ((¬ ∃ i j, IsSemiPositiveSwap N i j) → g (E N s) = E N s) ∧
      ((∃ i j, IsSemiPositiveSwap N i j) → ∃ i j, IsSemiPositiveSwap N i j ∧
        g (E N s) = E (applySwap N i j) (s ++ [(i,j)]) ∧ P N i j))
    (hlimit : ∀ N : ℕ → FinNet n m, N 0 = M → (∀ t, ValidNet (N t)) →
      (∀ t < T, ∃ i j, IsSemiPositiveSwap (N t) i j ∧
        N (t+1) = applySwap (N t) i j ∧ P (N t) i j) → False) :
    (∀ t : ℕ, (g^[t] (encodeNet M)).length ≤ (encodeNet M).length +
      t * (4 * (encodeNet M).length + 3)) ∧
    ∃ s, h (g^[T] (encodeNet M)) = encodeSwaps s ∧ ValidSemiPosSeq M s := by
  classical
  let E := fun (N : FinNet n m) (r : List (Fin m × Fin m)) =>
    encodeNet N ++ r.flatMap (fun p => true :: encodeNat p.1.val ++ encodeNat p.2.val)
  let can := fun N : FinNet n m => ∃ i j, IsSemiPositiveSwap N i j
  let St := {N : FinNet n m // ValidNet N} × List (Fin m × Fin m)
  have next (x : St) : ∃ y : St,
      g (E x.1.val x.2) = E y.1.val y.2 ∧
      (E y.1.val y.2).length ≤ (E x.1.val x.2).length + (4*m+3) ∧
      (∀ r, ValidSemiPosSeq y.1.val r → ValidSemiPosSeq x.1.val ((y.2.drop x.2.length) ++ r)) ∧
      (x.2 ++ y.2.drop x.2.length = y.2) ∧
      (¬ can x.1.val → ¬ can y.1.val) ∧
      (can x.1.val → ∃ i j, IsSemiPositiveSwap x.1.val i j ∧
        y.1.val = applySwap x.1.val i j ∧ P x.1.val i j) := by
    have hx := advance _ x.1.property x.2
    by_cases hc : can x.1.val
    · obtain ⟨i,j,hs,hg,hp⟩ := hx.2.2 hc
      refine ⟨(⟨_, swap_valid x.1.property hs.1⟩, x.2 ++ [(i,j)]), hg,
        grow_word _ _ _ _, ?_, ?_, fun h' => (h' hc).elim,
        fun _ => ⟨i,j,hs,rfl,hp⟩⟩
      · intro r hr
        simpa [ValidSemiPosSeq] using
          (show IsSemiPositiveSwap x.1.val i j ∧ ValidSemiPosSeq (applySwap x.1.val i j) r
            from ⟨hs, hr⟩)
      · simp
    · exact ⟨x, hx.2.1 hc, Nat.le_add_right _ _, by simp, by simp, fun h' => h',
        fun h' => (hc h').elim⟩
  choose step hstep using next
  let start : St := (⟨M, hm⟩, [])
  let z := fun t : ℕ => step^[t] start
  have hz (t : ℕ) : z (t+1) = step (z t) := Function.iterate_succ_apply' _ _ _
  have it (t : ℕ) : g^[t] (encodeNet M) = E (z t).1.val (z t).2 ∧
      (E (z t).1.val (z t).2).length ≤ (encodeNet M).length + t * (4 * (encodeNet M).length + 3) ∧
      ∀ r, ValidSemiPosSeq (z t).1.val r → ValidSemiPosSeq M ((z t).2 ++ r) := by
    induction t with
    | zero => simp [z, start, E]
    | succ t ih =>
      rw [hz, Function.iterate_succ_apply', ih.1, Nat.succ_mul]
      obtain ⟨he, hl, hr, hs, _⟩ := hstep (z t)
      refine ⟨he, ?_, ?_⟩
      · have := ih.2.1
        have := (net_edges M).1
        omega
      · intro r h'
        have hh := ih.2.2 _ (hr r h')
        simpa only [← List.append_assoc, hs] using hh
  have stop : ¬ can (z T).1.val := by
    intro hT
    have hall (t : ℕ) (ht : t ≤ T) : can (z t).1.val := by
      by_contra hn
      have later (u : ℕ) (hu : t ≤ u) : ¬ can (z u).1.val := by
        induction u, hu using Nat.le_induction with
        | base => exact hn
        | succ i _ ih =>
          rw [hz]
          exact (hstep (z i)).2.2.2.2.1 ih
      exact later T ht hT
    apply hlimit (fun t => (z t).1.val) rfl (fun t => (z t).1.property)
    intro t ht
    rw [hz]
    exact (hstep (z t)).2.2.2.2.2 (hall t ht.le)
  refine ⟨fun t => (it t).1.symm ▸ (it t).2.1, (z T).2, ?_, ?_⟩
  · rw [(it T).1]
    exact (advance _ (z T).1.property (z T).2).1
  · simpa only [List.append_nil] using
      (it T).2.2 [] (by rw [ValidSemiPosSeq]; exact stop)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_finance_debt_swap_local_optimum.main := by
  intro h1 h2 h3
  obtain ⟨g, h, hg, hh, hstep⟩ := h1
  obtain ⟨c, hc⟩ := h3
  obtain ⟨f, hf, hiter⟩ := h2 g h hg hh (c+1)
  refine ⟨f, hf, ?_⟩
  intro n m M hm
  let B := fun (K : FinNet n m) (a : Fin n → ℕ) =>
    ∑ e, ((K.liab e - edgePay K a e).size +
      ((K.liab e).size - (edgePay K a e).size))
  let P := fun (K : FinNet n m) (i j : Fin m) =>
    ∀ a b, IsClearing K a → IsClearing (applySwap K i j) b →
      ∀ x y z, IsSemiPositiveSwap K x y → IsClearing (applySwap K x y) z →
        B (applySwap K i j) b ≤ B (applySwap K x y) z ∧
        (B (applySwap K i j) b = B (applySwap K x y) z →
          edgePay K a y - edgePay K a x ≤ edgePay K a j - edgePay K a i)
  let l := (encodeNet M).length + 2
  let w := l ^ c
  let T := l ^ (c+1)
  suffices hlim : ∀ N : ℕ → FinNet n m, N 0 = M → (∀ t, ValidNet (N t)) →
      (∀ t < T, ∃ i j, IsSemiPositiveSwap (N t) i j ∧
        N (t+1) = applySwap (N t) i j ∧ P (N t) i j) → False by
    obtain ⟨hlen, hs⟩ := simulate M hm T g h P (hstep n m) hlim
    rw [hiter (encodeNet M) (fun t _ => hlen t)]
    exact hs
  intro N hzero hv hr
  choose a ha _hx using fun t => greatest_assets (N t)
  let p := fun t => edgePay (N t) (a t)
  let b := fun t => B (N t) (a t)
  have hlen (t : ℕ) (ht : t ≤ T) : (encodeNet (N t)).length = (encodeNet M).length := by
    induction t with
    | zero => rw [hzero]
    | succ t ih =>
      obtain ⟨i,j,_,he,_⟩ := hr t ht
      rw [he, swap_length, ih (by omega)]
  have hmono (t : ℕ) (ht : t < T) : b (t+1) ≤ b t := by
    obtain ⟨i,j,hs,he,_⟩ := hr t ht
    have hb := ha (t+1)
    rw [he] at hb
    have hab := (swap_progress hs (ha t) hb).1
    unfold b
    rw [he]
    exact (band_step (N t).liab (p t) (edgePay (N t) (a (t+1)))
      (edge_mono _ hab) (edge_bound _ _)).1
  have hcount : (b 0 + 1) * w ≤ T := by
    have hu : b 0 ≤ (encodeNet (N 0)).length := budget_bound _ _
    rw [hzero] at hu
    have hle : b 0 + 1 ≤ l := by unfold l; omega
    unfold T
    rw [pow_succ, Nat.mul_comm (l ^ c) l]
    exact Nat.mul_le_mul_right w hle
  -- If no stop occurred, this block would violate the forest bound.
  obtain ⟨u, hu, hflat⟩ := flat_block b w T hcount hmono
  have hcontra : ¬ w < ((encodeNet (N (u+0))).length + 2) ^ c := by
    rw [hlen _ (by omega)]
    exact lt_irrefl _
  apply hcontra
  refine hc n m (fun t => N (u+t)) (fun t => p (u+t)) w ?_ ?_
  · intro t _
    refine ⟨hv _, edge_bound _ _, ?_, partial_forest (ha _)⟩
    intro e f he he' hf'
    exact unique_partial (hv _) (a _) he he'.1 hf'.1 he'.2 hf'.2
  · intro t ht
    have ht' : u+t < T := by omega
    obtain ⟨i,j,hs,he,hbest⟩ := hr _ ht'
    have hb := ha (u+t+1)
    rw [he] at hb
    have hab := (swap_progress hs (ha _) hb).1
    have heq := hflat t ht
    unfold b at heq
    rw [he] at heq
    have hband := (band_step (N (u+t)).liab (p (u+t)) (edgePay (N (u+t)) (a (u+t+1)))
      (edge_mono _ hab) (edge_bound _ _)).2 heq
    refine ⟨i,j,he,?_,?_,?_⟩
    · change ValidSwap (N (u+t)) i j ∧ p (u+t+1) ≤ (N (u+t)).liab ∧ _
      unfold p
      simp only [← Nat.add_assoc u t 1, he]
      exact ⟨hs.1, edge_bound _ _, flow_witness (ha _) hb hs hband⟩
    · intro e
      dsimp only [p]
      simp only [← Nat.add_assoc u t 1, he]
      exact hband e
    · rintro x y q ⟨hxy,hq,d,hd,hi,hp⟩
      obtain ⟨z,hz,_⟩ := greatest_assets (applySwap (N (u+t)) x y)
      obtain ⟨hel,hpq,hqz⟩ := flow_eligible (hv _) (ha _) hxy hq d hd hi hp hz
      obtain ⟨hbb,hgain⟩ := hbest _ _ (ha _) hb x y z hel hz
      have h₁ := band_step (N (u+t)).liab (p (u+t)) q hpq hq
      have h₂ := band_step (N (u+t)).liab q (edgePay (N (u+t)) z) hqz (edge_bound _ _)
      have hbn : B (N (u+t)) (a (u+t)) ≤ B (applySwap (N (u+t)) x y) z := heq ▸ hbb
      have heq' := le_antisymm h₁.1 (hbn.trans h₂.1)
      exact ⟨h₁.2 heq', hgain (le_antisymm hbb ((h₂.1.trans h₁.1).trans heq.ge))⟩

end OMA.R_finance_debt_swap_local_optimum_R1
