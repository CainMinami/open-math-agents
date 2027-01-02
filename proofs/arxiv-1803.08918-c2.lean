import OMAStatements.S_arxiv_1803_08918_c2

namespace OMA.S_arxiv_1803_08918_c2.Proof

open scoped BigOperators
open OMA.S_arxiv_1803_08918_c2

/-- Step displacement in `ℤ`. -/
private def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Pair displacement in `ℤ` for two consecutive steps. -/
private def psgn (p : Bool × Bool) : ℤ := sgn p.1 + sgn p.2

/-- Number of `h`-step paths from `x` to `w` staying inside `[0, w]`. -/
private def rdp (w : ℕ) : ℕ → ℤ → ℕ
  | 0, x => if x = (w : ℤ) then 1 else 0
  | h + 1, x =>
      if 0 ≤ x ∧ x ≤ (w : ℤ) then
        rdp w h (x + 1) + rdp w h (x - 1)
      else 0

/-- Number of `k`-pair paths from `x` to `w` staying inside `[0, w]` with steps in
`{-1, 0, 0, +1}`. -/
private def pdp (w : ℕ) : ℕ → ℤ → ℕ
  | 0, x => if x = (w : ℤ) then 1 else 0
  | k + 1, x =>
      if 0 ≤ x ∧ x ≤ (w : ℤ) then
        2 * pdp w k x + pdp w k (x + 1) + pdp w k (x - 1)
      else 0

/-- Partial sum of the first `t` entries of a function `Fin h → α`. -/
private def psum {h : ℕ} (f : Fin h → ℤ) (t : ℕ) : ℤ :=
  ∑ j : Fin h, if j.val < t then f j else 0

private lemma psum_zero {h : ℕ} (f : Fin h → ℤ) : psum f 0 = 0 := by
  simp [psum]

private lemma psum_succ {h : ℕ} (f : Fin h → ℤ) (t : ℕ) (ht : t < h) :
    psum f (t + 1) = psum f t + f ⟨t, ht⟩ := by
  unfold psum
  have hsplit : ∀ j : Fin h,
      (if j.val < t + 1 then f j else 0) =
      (if j.val < t then f j else 0) + (if j = ⟨t, ht⟩ then f j else 0) := by
    intro j
    by_cases hj : j.val < t
    · have hne : j ≠ ⟨t, ht⟩ := by intro heq; simp [heq] at hj
      have hlt : j.val < t + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hlt, hne]
    · by_cases heq : j.val = t
      · have hjeq : j = ⟨t, ht⟩ := Fin.ext heq
        have hlt : j.val < t + 1 := by omega
        simp [hj, hlt, hjeq]
      · have hne : j ≠ ⟨t, ht⟩ := by intro h; exact heq (congrArg Fin.val h)
        have hnlt : ¬ j.val < t + 1 := by omega
        simp [hj, hnlt, hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private lemma psum_full {h : ℕ} (f : Fin h → ℤ) : psum f h = ∑ j : Fin h, f j := by
  unfold psum
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]

private lemma psum_cons {h : ℕ} (a0 : ℤ) (g : Fin h → ℤ) (t : ℕ) :
    psum (Fin.cons a0 g) (t + 1) = a0 + psum g t := by
  unfold psum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero,
    Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]

private lemma psum_cons_comp {α : Type} {h : ℕ} (f : α → ℤ) (a0 : α) (g : Fin h → α) (t : ℕ) :
    psum (fun j => f (Fin.cons (α := fun _ => α) a0 g j)) (t + 1) =
      f a0 + psum (fun j => f (g j)) t := by
  have heq : (fun j : Fin (h + 1) => f (Fin.cons (α := fun _ => α) a0 g j)) =
      Fin.cons (α := fun _ => ℤ) (f a0) (fun j => f (g j)) := by
    funext j; cases j using Fin.cases <;> simp
  rw [heq, psum_cons]

private def consEmb {α : Type} {h : ℕ} (c : α) : (Fin h → α) ↪ (Fin (h + 1) → α) :=
  ⟨fun t => Fin.cons (α := fun _ => α) c t, fun _ _ heq => by
    funext i; exact congrFun heq i.succ⟩

/-- Cardinality of valid `h`-step paths starting at `x` equals `rdp w h x`. -/
private def rSet (w h : ℕ) (x : ℤ) : Finset (Fin h → Bool) :=
  Finset.univ.filter fun steps =>
    (∀ t : Fin (h + 1),
      0 ≤ x + psum (fun j => sgn (steps j)) t.val ∧
      x + psum (fun j => sgn (steps j)) t.val ≤ (w : ℤ)) ∧
    x + psum (fun j => sgn (steps j)) h = (w : ℤ)

private lemma card_rSet (w : ℕ) : ∀ (h : ℕ) (x : ℤ), (rSet w h x).card = rdp w h x
  | 0, x => by
      simp only [rSet, rdp]
      by_cases hx : x = (w : ℤ)
      · subst hx
        have hEq : (Finset.univ.filter fun steps : Fin 0 → Bool =>
            (∀ t : Fin 1, 0 ≤ (w : ℤ) + psum (fun j => sgn (steps j)) t.val ∧
              (w : ℤ) + psum (fun j => sgn (steps j)) t.val ≤ (w : ℤ)) ∧
            (w : ℤ) + psum (fun j => sgn (steps j)) 0 = (w : ℤ)) = Finset.univ := by
          ext s; simp [Fin.forall_fin_one, psum_zero]
        rw [hEq]; simp
      · have hEq : (Finset.univ.filter fun steps : Fin 0 → Bool =>
            (∀ t : Fin 1, 0 ≤ x + psum (fun j => sgn (steps j)) t.val ∧
              x + psum (fun j => sgn (steps j)) t.val ≤ (w : ℤ)) ∧
            x + psum (fun j => sgn (steps j)) 0 = (w : ℤ)) = ∅ := by
          ext s; simp [psum_zero, hx]
        rw [hEq]; simp [hx]
  | h + 1, x => by
      simp only [rdp]
      by_cases hx : 0 ≤ x ∧ x ≤ (w : ℤ)
      · rw [if_pos hx]
        have hdisj : Disjoint
            ((rSet w h (x + 1)).map (consEmb true))
            ((rSet w h (x - 1)).map (consEmb false)) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_map, consEmb, Function.Embedding.coeFn_mk] at hs1 hs2
          rcases hs1 with ⟨t1, _, rfl⟩
          rcases hs2 with ⟨t2, _, h2⟩
          have hc := congrFun h2 0
          change false = true at hc
          exact Bool.noConfusion hc
        have hEq : rSet w (h + 1) x =
            (rSet w h (x + 1)).map (consEmb true) ∪
            (rSet w h (x - 1)).map (consEmb false) := by
          ext s
          simp only [Finset.mem_union, Finset.mem_map, consEmb, Function.Embedding.coeFn_mk,
            rSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hs_eq : Fin.cons (α := fun _ => Bool) (s 0) (Fin.tail s) = s := by
            funext i; cases i using Fin.cases <;> simp [Fin.tail]
          constructor
          · intro ⟨hall, hend⟩
            have hstep : ∀ (t : ℕ), psum (fun j => sgn (s j)) (t + 1) =
                sgn (s 0) + psum (fun j => sgn (Fin.tail s j)) t := by
              intro t
              conv_lhs => rw [← hs_eq]
              exact psum_cons_comp sgn (s 0) (Fin.tail s) t
            cases h0 : s 0 with
            | true =>
              left
              refine ⟨Fin.tail s, ⟨?_, ?_⟩, by rw [← h0]; exact hs_eq⟩
              · intro t
                have h := hall ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
                dsimp only at h
                have hs := hstep t.val
                rw [h0, show sgn true = 1 from rfl] at hs
                constructor <;> linarith
              · have hs := hstep h
                rw [h0, show sgn true = 1 from rfl] at hs
                linarith
            | false =>
              right
              refine ⟨Fin.tail s, ⟨?_, ?_⟩, by rw [← h0]; exact hs_eq⟩
              · intro t
                have h := hall ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
                dsimp only at h
                have hs := hstep t.val
                rw [h0, show sgn false = -1 from rfl] at hs
                constructor <;> linarith
              · have hs := hstep h
                rw [h0, show sgn false = -1 from rfl] at hs
                linarith
          · intro hor
            rcases hor with ⟨t, ⟨hall, hend⟩, rfl⟩ | ⟨t, ⟨hall, hend⟩, rfl⟩
            · constructor
              · intro i
                cases i using Fin.cases with
                | zero => simp [psum_zero, hx]
                | succ i' =>
                  have hi := hall i'
                  have hp : psum (fun j => sgn (Fin.cons (α := fun _ => Bool) true t j)) (i'.val + 1) =
                      1 + psum (fun j => sgn (t j)) i'.val := by
                    simpa [sgn] using psum_cons_comp sgn true t i'.val
                  change 0 ≤ x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) true t j)) (i'.val + 1) ∧
                    x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) true t j)) (i'.val + 1) ≤ (w : ℤ)
                  rw [hp]
                  constructor <;> linarith
              · have hp : psum (fun j => sgn (Fin.cons (α := fun _ => Bool) true t j)) (h + 1) =
                    1 + psum (fun j => sgn (t j)) h := by
                  simpa [sgn] using psum_cons_comp sgn true t h
                change x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) true t j)) (h + 1) = (w : ℤ)
                linarith
            · constructor
              · intro i
                cases i using Fin.cases with
                | zero => simp [psum_zero, hx]
                | succ i' =>
                  have hi := hall i'
                  have hp : psum (fun j => sgn (Fin.cons (α := fun _ => Bool) false t j)) (i'.val + 1) =
                      (-1) + psum (fun j => sgn (t j)) i'.val := by
                    simpa [sgn] using psum_cons_comp sgn false t i'.val
                  change 0 ≤ x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) false t j)) (i'.val + 1) ∧
                    x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) false t j)) (i'.val + 1) ≤ (w : ℤ)
                  rw [hp]
                  constructor <;> linarith
              · have hp : psum (fun j => sgn (Fin.cons (α := fun _ => Bool) false t j)) (h + 1) =
                    (-1) + psum (fun j => sgn (t j)) h := by
                  simpa [sgn] using psum_cons_comp sgn false t h
                change x + psum (fun j => sgn (Fin.cons (α := fun _ => Bool) false t j)) (h + 1) = (w : ℤ)
                linarith
        rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          card_rSet w h (x + 1), card_rSet w h (x - 1)]
      · rw [if_neg hx]
        unfold rSet
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro s _ hmem
        have h0 := hmem.1 ⟨0, Nat.zero_lt_succ _⟩
        simp [psum_zero] at h0
        exact hx h0

/-- Cardinality of valid `k`-pair paths starting at `x` equals `pdp w k x`. -/
private def pSet (w k : ℕ) (x : ℤ) : Finset (Fin k → Bool × Bool) :=
  Finset.univ.filter fun ps =>
    (∀ t : Fin (k + 1),
      0 ≤ x + psum (fun j => psgn (ps j) / 2) t.val ∧
      x + psum (fun j => psgn (ps j) / 2) t.val ≤ (w : ℤ)) ∧
    x + psum (fun j => psgn (ps j) / 2) k = (w : ℤ)

private lemma psgn_div_two (p : Bool × Bool) :
    psgn p / 2 = match p with
      | (true, true) => 1
      | (false, false) => -1
      | _ => 0 := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

private lemma card_pSet (w : ℕ) : ∀ (k : ℕ) (x : ℤ), (pSet w k x).card = pdp w k x
  | 0, x => by
      simp only [pSet, pdp]
      by_cases hx : x = (w : ℤ)
      · subst hx
        have hEq : (Finset.univ.filter fun ps : Fin 0 → Bool × Bool =>
            (∀ t : Fin 1, 0 ≤ (w : ℤ) + psum (fun j => psgn (ps j) / 2) t.val ∧
              (w : ℤ) + psum (fun j => psgn (ps j) / 2) t.val ≤ (w : ℤ)) ∧
            (w : ℤ) + psum (fun j => psgn (ps j) / 2) 0 = (w : ℤ)) = Finset.univ := by
          ext s; simp [Fin.forall_fin_one, psum_zero]
        rw [hEq]; simp
      · have hEq : (Finset.univ.filter fun ps : Fin 0 → Bool × Bool =>
            (∀ t : Fin 1, 0 ≤ x + psum (fun j => psgn (ps j) / 2) t.val ∧
              x + psum (fun j => psgn (ps j) / 2) t.val ≤ (w : ℤ)) ∧
            x + psum (fun j => psgn (ps j) / 2) 0 = (w : ℤ)) = ∅ := by
          ext s; simp [psum_zero, hx]
        rw [hEq]; simp [hx]
  | k + 1, x => by
      simp only [pdp]
      by_cases hx : 0 ≤ x ∧ x ≤ (w : ℤ)
      · rw [if_pos hx]
        let S1 := (pSet w k (x + 1)).map (consEmb (true, true))
        let S2 := (pSet w k (x - 1)).map (consEmb (false, false))
        let S3 := (pSet w k x).map (consEmb (true, false))
        let S4 := (pSet w k x).map (consEmb (false, true))
        have hdisj : ∀ c1 c2 : Bool × Bool, c1 ≠ c2 →
            ∀ A B : Finset (Fin k → Bool × Bool), Disjoint (A.map (consEmb c1)) (B.map (consEmb c2)) := by
          intro c1 c2 hne A B
          rw [Finset.disjoint_left]
          intro s h1 h2
          simp only [Finset.mem_map, consEmb, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨t1, _, rfl⟩
          rcases h2 with ⟨t2, _, h2⟩
          have hc := congrFun h2 0
          change c2 = c1 at hc
          exact hne hc.symm
        have hEq : pSet w (k + 1) x = ((S1 ∪ S2) ∪ S3) ∪ S4 := by
          ext s
          have hs_eq : Fin.cons (α := fun _ => Bool × Bool) (s 0) (Fin.tail s) = s := by
            funext i; cases i using Fin.cases <;> simp [Fin.tail]
          have hstep : ∀ t : ℕ, psum (fun j => psgn (s j) / 2) (t + 1) =
              psgn (s 0) / 2 + psum (fun j => psgn (Fin.tail s j) / 2) t := by
            intro t
            conv_lhs => rw [← hs_eq]
            exact psum_cons_comp (fun p => psgn p / 2) (s 0) (Fin.tail s) t
          simp only [Finset.mem_union, Finset.mem_map, consEmb, Function.Embedding.coeFn_mk,
            pSet, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3, S4]
          constructor
          · intro ⟨hall, hend⟩
            have hmem : ∀ (dx : ℤ), psgn (s 0) / 2 = dx →
                (∀ t : Fin (k + 1),
                  0 ≤ (x + dx) + psum (fun j => psgn (Fin.tail s j) / 2) t.val ∧
                  (x + dx) + psum (fun j => psgn (Fin.tail s j) / 2) t.val ≤ (w : ℤ)) ∧
                (x + dx) + psum (fun j => psgn (Fin.tail s j) / 2) k = (w : ℤ) := by
              intro dx hdx
              constructor
              · intro t
                have h := hall ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
                have hs := hstep t.val
                rw [hdx] at hs
                constructor <;> linarith
              · have hs := hstep k
                rw [hdx] at hs
                linarith
            cases h0 : s 0 with
            | mk a b =>
              cases a <;> cases b
              · left; left; right
                refine ⟨Fin.tail s, ?_, by rw [← h0]; exact hs_eq⟩
                have := hmem (-1) (by rw [h0, psgn_div_two])
                simpa [sub_eq_add_neg] using this
              · right
                refine ⟨Fin.tail s, ?_, by rw [← h0]; exact hs_eq⟩
                have := hmem 0 (by rw [h0, psgn_div_two])
                simpa using this
              · left; right
                refine ⟨Fin.tail s, ?_, by rw [← h0]; exact hs_eq⟩
                have := hmem 0 (by rw [h0, psgn_div_two])
                simpa using this
              · left; left; left
                refine ⟨Fin.tail s, ?_, by rw [← h0]; exact hs_eq⟩
                exact hmem 1 (by rw [h0, psgn_div_two])
          · intro hor
            have hback : ∀ (c : Bool × Bool) (t : Fin k → Bool × Bool),
                ((∀ i : Fin (k + 1),
                  0 ≤ (x + psgn c / 2) + psum (fun j => psgn (t j) / 2) i.val ∧
                  (x + psgn c / 2) + psum (fun j => psgn (t j) / 2) i.val ≤ (w : ℤ)) ∧
                 (x + psgn c / 2) + psum (fun j => psgn (t j) / 2) k = (w : ℤ)) →
                ((∀ i : Fin (k + 2),
                  0 ≤ x + psum (fun j => psgn (Fin.cons (α := fun _ => Bool × Bool) c t j) / 2) i.val ∧
                  x + psum (fun j => psgn (Fin.cons (α := fun _ => Bool × Bool) c t j) / 2) i.val ≤ (w : ℤ)) ∧
                 x + psum (fun j => psgn (Fin.cons (α := fun _ => Bool × Bool) c t j) / 2) (k + 1) = (w : ℤ)) := by
              intro c t ⟨hall, hend⟩
              constructor
              · intro i
                cases i using Fin.cases with
                | zero => simp [psum_zero, hx]
                | succ i' =>
                  have hi := hall i'
                  have hp : psum (fun j => psgn (Fin.cons (α := fun _ => Bool × Bool) c t j) / 2) (i'.val + 1) =
                      psgn c / 2 + psum (fun j => psgn (t j) / 2) i'.val :=
                    psum_cons_comp (fun p => psgn p / 2) c t i'.val
                  simp only [Fin.val_succ, hp]
                  constructor <;> linarith
              · have hp : psum (fun j => psgn (Fin.cons (α := fun _ => Bool × Bool) c t j) / 2) (k + 1) =
                    psgn c / 2 + psum (fun j => psgn (t j) / 2) k :=
                  psum_cons_comp (fun p => psgn p / 2) c t k
                linarith
            rcases hor with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
            · exact hback (true, true) t (by simpa [psgn_div_two] using ht)
            · exact hback (false, false) t (by simpa [psgn_div_two, sub_eq_add_neg] using ht)
            · exact hback (true, false) t (by simpa [psgn_div_two] using ht)
            · exact hback (false, true) t (by simpa [psgn_div_two] using ht)
        rw [hEq,
          Finset.card_union_of_disjoint,
          Finset.card_union_of_disjoint,
          Finset.card_union_of_disjoint]
        · simp only [S1, S2, S3, S4, Finset.card_map, card_pSet]
          ring
        · exact hdisj _ _ (by decide) _ _
        · rw [Finset.disjoint_union_left]
          exact ⟨hdisj _ _ (by decide) _ _, hdisj _ _ (by decide) _ _⟩
        · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
          exact ⟨⟨hdisj _ _ (by decide) _ _, hdisj _ _ (by decide) _ _⟩,
            hdisj _ _ (by decide) _ _⟩
      · rw [if_neg hx]
        unfold pSet
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro s _ hmem
        have h0 := hmem.1 ⟨0, Nat.zero_lt_succ _⟩
        simp [psum_zero] at h0
        exact hx h0

/-- Pascal identity linking `pdp` and `rdp`. -/
private lemma pdp_eq_sum_rdp (w : ℕ) : ∀ (k : ℕ) (x : ℤ),
    pdp w k x = ∑ r ∈ Finset.range (k + 1), 2 ^ r * k.choose r * rdp w (k - r) x
  | 0, x => by simp [pdp, rdp]
  | k + 1, x => by
      simp only [pdp]
      by_cases hx : 0 ≤ x ∧ x ≤ (w : ℤ)
      · rw [if_pos hx, pdp_eq_sum_rdp w k x, pdp_eq_sum_rdp w k (x + 1), pdp_eq_sum_rdp w k (x - 1)]
        have hsum1 :
            ∑ r ∈ Finset.range (k + 1), 2 ^ r * k.choose r * rdp w (k - r) (x + 1) +
            ∑ r ∈ Finset.range (k + 1), 2 ^ r * k.choose r * rdp w (k - r) (x - 1) =
            ∑ r ∈ Finset.range (k + 1), 2 ^ r * k.choose r * rdp w (k + 1 - r) x := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r hr
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : k + 1 - r = (k - r) + 1 := by omega
          rw [hsub, rdp, if_pos hx]
          ring
        have hsum2 :
            2 * ∑ r ∈ Finset.range (k + 1), 2 ^ r * k.choose r * rdp w (k - r) x =
            ∑ r ∈ Finset.range (k + 1), 2 ^ (r + 1) * k.choose r * rdp w (k - r) x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
        rw [add_assoc, hsum1, hsum2]
        conv_rhs => rw [Finset.sum_range_succ' _ (k + 1)]
        simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        rw [Finset.sum_range_succ _ k,
            Finset.sum_range_succ' (fun r => 2 ^ r * k.choose r * rdp w (k + 1 - r) x) k,
            Finset.sum_range_succ (fun r => 2 ^ (r + 1) * (k + 1).choose (r + 1) * rdp w (k - r) x) k]
        simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero,
          Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
        have hmid :
            ∑ r ∈ Finset.range k, 2 ^ (r + 1) * k.choose r * rdp w (k - r) x +
            ∑ r ∈ Finset.range k, 2 ^ (r + 1) * k.choose (r + 1) * rdp w (k - r) x =
            ∑ r ∈ Finset.range k, 2 ^ (r + 1) * (k + 1).choose (r + 1) * rdp w (k - r) x := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro r _
          rw [Nat.choose_succ_succ]
          ring
        linarith
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero
        intro r hr
        have hrk : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hz : rdp w (k + 1 - r) x = 0 := by
          cases hkr : k + 1 - r with
          | zero =>
              simp only [rdp]
              rw [if_neg]
              intro hxw
              exact hx ⟨by omega, by omega⟩
          | succ m =>
              simp only [rdp, if_neg hx]
        simp [hz]

/-- Parity and reachability vanishing of `rdp w h x`. -/
private lemma rdp_eq_zero_of_parity (w : ℕ) : ∀ (h : ℕ) (x : ℤ),
    ¬ (2 : ℤ) ∣ ((w : ℤ) - x - (h : ℤ)) → rdp w h x = 0
  | 0, x, hpar => by
      simp only [rdp]
      rw [if_neg]
      intro hx; apply hpar; simp [hx]
  | h + 1, x, hpar => by
      simp only [rdp]
      split_ifs with hx
      · rw [rdp_eq_zero_of_parity w h (x + 1), rdp_eq_zero_of_parity w h (x - 1)]
        · intro hd; apply hpar
          have : (w : ℤ) - x - ↑(h + 1) = (w : ℤ) - (x - 1) - ↑h - 2 := by push_cast; ring
          omega
        · intro hd; apply hpar
          have : (w : ℤ) - x - ↑(h + 1) = (w : ℤ) - (x + 1) - ↑h := by push_cast; ring
          omega
      · rfl

private lemma rdp_eq_zero_of_far (w : ℕ) : ∀ (h : ℕ) (x : ℤ),
    (h : ℤ) < (w : ℤ) - x → rdp w h x = 0
  | 0, x, hfar => by
      simp only [rdp]
      rw [if_neg]
      omega
  | h + 1, x, hfar => by
      simp only [rdp]
      split_ifs with hx
      · rw [rdp_eq_zero_of_far w h (x + 1) (by push_cast at hfar; omega),
            rdp_eq_zero_of_far w h (x - 1) (by push_cast at hfar; omega)]
      · rfl

private lemma rectPaths_eq_rdp (w h : ℕ) : rectPaths (w : ℤ) (h : ℤ) = rdp w h 0 := by
  have hw : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have hh : (0 : ℤ) ≤ h := Nat.cast_nonneg h
  unfold rectPaths
  rw [if_pos hw, if_pos hh, ← card_rSet w h 0]
  simp only [Int.toNat_natCast, rSet, zero_add]
  congr 1
  apply Finset.filter_congr
  intro s _
  simp only [psum, sgn, psum_full, Fin.isLt, ↓reduceIte]

/-- Bijection between `2k+2`-step paths in `[0, 2d+2]` and `k`-pair paths in `[0, d]`. -/
private lemma rectPaths_even_eq_pdp (d k : ℕ) :
    rectPaths (2 * (d : ℤ) + 2) (2 * (k : ℤ) + 2) = pdp d k 0 := by
  have hcast1 : (2 * d + 2 : ℕ) = (2 * (d : ℤ) + 2 : ℤ) := by push_cast; ring
  have hcast2 : (2 * k + 2 : ℕ) = (2 * (k : ℤ) + 2 : ℤ) := by push_cast; ring
  rw [← hcast1, ← hcast2, rectPaths_eq_rdp, ← card_pSet d k 0]
  -- Define injection from pSet d k 0 to rSet (2*d+2) (2*k+2) 0
  let mkSteps (ps : Fin k → Bool × Bool) : Fin (2 * k + 2) → Bool := fun j =>
    if j.val = 0 then true
    else if hj : j.val - 1 < 2 * k then
      if (j.val - 1) % 2 = 0 then (ps ⟨(j.val - 1) / 2, by omega⟩).1
      else (ps ⟨(j.val - 1) / 2, by omega⟩).2
    else true
  have hmk_sum : ∀ (ps : Fin k → Bool × Bool) (t : ℕ) (ht : t ≤ k),
      psum (fun j => sgn (mkSteps ps j)) (2 * t + 1) =
        1 + 2 * psum (fun i => psgn (ps i) / 2) t := by
    intro ps t
    induction t with
    | zero =>
      intro _
      rw [psum_succ _ 0 (by omega), psum_zero, psum_zero]
      simp [mkSteps, sgn]
    | succ t ih =>
      intro ht
      rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega,
          psum_succ _ (2 * t + 2) (by omega),
          psum_succ _ (2 * t + 1) (by omega),
          ih (by omega),
          psum_succ _ t (by omega)]
      have h1 : mkSteps ps ⟨2 * t + 1, by omega⟩ = (ps ⟨t, by omega⟩).1 := by
        simp only [mkSteps]
        rw [if_neg (by omega), dif_pos (by omega), if_pos (by omega)]
        congr 1; apply congrArg ps; ext; dsimp; omega
      have h2 : mkSteps ps ⟨2 * t + 2, by omega⟩ = (ps ⟨t, by omega⟩).2 := by
        simp only [mkSteps]
        rw [if_neg (by omega), dif_pos (by omega), if_neg (by omega)]
        congr 1; apply congrArg ps; ext; dsimp; omega
      rw [h1, h2]
      have hp : sgn (ps ⟨t, by omega⟩).1 + sgn (ps ⟨t, by omega⟩).2 =
          2 * (psgn (ps ⟨t, by omega⟩) / 2) := by
        cases ps ⟨t, by omega⟩ with
        | mk a b => cases a <;> cases b <;> decide
      linarith
  have hmk_end : ∀ (ps : Fin k → Bool × Bool),
      psum (fun j => sgn (mkSteps ps j)) (2 * k + 2) =
        2 + 2 * psum (fun i => psgn (ps i) / 2) k := by
    intro ps
    rw [psum_succ _ (2 * k + 1) (by omega), hmk_sum ps k le_rfl]
    have hlast : mkSteps ps ⟨2 * k + 1, by omega⟩ = true := by
      simp only [mkSteps]
      rw [if_neg (by omega), dif_neg (by omega)]
    rw [hlast]; simp [sgn]; ring
  rw [← card_rSet (2 * d + 2) (2 * k + 2) 0]
  symm
  refine Finset.card_bij (fun ps _ => mkSteps ps) ?_ ?_ ?_
  · intro ps hps
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_add] at hps
    simp only [rSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    constructor
    · intro t
      by_cases ht0 : t.val = 0
      · rw [ht0, psum_zero]; omega
      · by_cases htl : t.val = 2 * k + 2
        · rw [htl, hmk_end ps, hps.2]; push_cast; omega
        · by_cases hodd : t.val % 2 = 1
          · have hteq : t.val = 2 * (t.val / 2) + 1 := by omega
            have hle : t.val / 2 ≤ k := by omega
            rw [hteq, hmk_sum ps (t.val / 2) hle]
            have hb := hps.1 ⟨t.val / 2, Nat.lt_succ_of_le hle⟩
            push_cast at *; omega
          · have hteq : t.val = (2 * ((t.val - 1) / 2) + 1) + 1 := by omega
            have hlt : (t.val - 1) / 2 < k := by omega
            rw [hteq, psum_succ _ _ (by omega), hmk_sum ps ((t.val - 1) / 2) (le_of_lt hlt)]
            have hb := hps.1 ⟨(t.val - 1) / 2, by omega⟩
            have hs : sgn (mkSteps ps ⟨2 * ((t.val - 1) / 2) + 1, by omega⟩) = 1 ∨
                sgn (mkSteps ps ⟨2 * ((t.val - 1) / 2) + 1, by omega⟩) = -1 := by
              cases mkSteps ps ⟨2 * ((t.val - 1) / 2) + 1, by omega⟩ <;> simp [sgn]
            push_cast at *
            rcases hs with hs | hs <;> rw [hs] <;> omega
    · rw [hmk_end ps, hps.2]; push_cast; ring
  · intro ps1 _ ps2 _ heq
    funext i
    have h1 := congrFun heq ⟨2 * i.val + 1, by omega⟩
    have h2 := congrFun heq ⟨2 * i.val + 2, by omega⟩
    simp only [mkSteps] at h1 h2
    rw [if_neg (by omega), dif_pos (by omega), if_pos (by omega),
        if_neg (by omega), dif_pos (by omega), if_pos (by omega)] at h1
    rw [if_neg (by omega), dif_pos (by omega), if_neg (by omega),
        if_neg (by omega), dif_pos (by omega), if_neg (by omega)] at h2
    have hi1 : (⟨(2 * i.val + 1 - 1) / 2, by omega⟩ : Fin k) = i := by ext; dsimp; omega
    have hi2 : (⟨(2 * i.val + 2 - 1) / 2, by omega⟩ : Fin k) = i := by ext; dsimp; omega
    simp only [hi1] at h1
    simp only [hi2] at h2
    exact Prod.ext h1 h2
  · intro s hs
    simp only [rSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_add] at hs
    let ps : Fin k → Bool × Bool := fun i =>
      (s ⟨2 * i.val + 1, by omega⟩, s ⟨2 * i.val + 2, by omega⟩)
    have h0 : s ⟨0, by omega⟩ = true := by
      have hb := hs.1 ⟨1, by omega⟩
      rw [psum_succ _ 0 (by omega), psum_zero, zero_add] at hb
      cases hc : s ⟨0, by omega⟩
      · change 0 ≤ sgn (s ⟨0, by omega⟩) ∧ _ at hb
        rw [hc] at hb; simp [sgn] at hb
      · rfl
    have hlast : s ⟨2 * k + 1, by omega⟩ = true := by
      have hb := hs.1 ⟨2 * k + 1, by omega⟩
      dsimp only at hb
      have hend := hs.2
      rw [psum_succ _ (2 * k + 1) (by omega)] at hend
      cases hc : s ⟨2 * k + 1, by omega⟩
      · rw [hc, show sgn false = -1 from rfl] at hend; push_cast at hb hend; omega
      · rfl
    have hmk_eq : mkSteps ps = s := by
      funext j
      simp only [mkSteps]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]
        have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this, h0]
      · rw [if_neg hj0]
        by_cases hjm : j.val - 1 < 2 * k
        · rw [dif_pos hjm]
          by_cases hev : (j.val - 1) % 2 = 0
          · rw [if_pos hev]; simp only [ps]; exact congrArg s (Fin.ext (by dsimp; omega))
          · rw [if_neg hev]; simp only [ps]; exact congrArg s (Fin.ext (by dsimp; omega))
        · rw [dif_neg hjm]
          have : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hlast]
    refine ⟨ps, ?_, hmk_eq⟩
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    constructor
    · intro t
      have hle : t.val ≤ k := Nat.lt_succ_iff.mp t.isLt
      have hb := hs.1 ⟨2 * t.val + 1, by omega⟩
      have hp := hmk_sum ps t.val hle
      rw [hmk_eq] at hp
      push_cast at hb; omega
    · have hp := hmk_end ps
      rw [hmk_eq] at hp
      have hend := hs.2
      push_cast at hend; omega

end OMA.S_arxiv_1803_08918_c2.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918_c2.main := by
  intro k s hk hs
  open OMA.S_arxiv_1803_08918_c2 OMA.S_arxiv_1803_08918_c2.Proof in
  by_cases hsk : s ≤ k
  · set d : ℕ := k - s
    have hw : (2 * (k : ℤ) + 2 - 2 * (s : ℤ)) = 2 * (d : ℤ) + 2 := by omega
    unfold OMA.S_arxiv_1803_08918_c2.a
    rw [hw, rectPaths_even_eq_pdp d k, pdp_eq_sum_rdp d k 0]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hcond : r ≤ s ∧ (s - r) % 2 = 0
    · rw [if_pos hcond]
      have hw2 : ((k : ℤ) - (r : ℤ) - 2) + 2 - 2 * (((s - r) / 2 : ℕ) : ℤ) = (d : ℤ) := by omega
      have hh2 : ((k : ℤ) - (r : ℤ) - 2) + 2 = ((k - r : ℕ) : ℤ) := by omega
      rw [hw2, hh2, rectPaths_eq_rdp]
    · rw [if_neg hcond]
      by_cases hrs : r ≤ s
      · have hodd : (s - r) % 2 ≠ 0 := fun h => hcond ⟨hrs, h⟩
        rw [rdp_eq_zero_of_parity d (k - r) 0 (by omega), mul_zero]
      · have hfar : ((k - r : ℕ) : ℤ) < (d : ℤ) - 0 := by omega
        rw [rdp_eq_zero_of_far d (k - r) 0 hfar, mul_zero]
  · have hlt : k < s := Nat.lt_of_not_ge hsk
    unfold OMA.S_arxiv_1803_08918_c2.a
    have hL : rectPaths (2 * (k : ℤ) + 2 - 2 * (s : ℤ)) (2 * (k : ℤ) + 2) = 0 := by
      by_cases hw : 0 ≤ 2 * (k : ℤ) + 2 - 2 * (s : ℤ)
      · have hw0 : 2 * (k : ℤ) + 2 - 2 * (s : ℤ) = 0 := by omega
        rw [hw0]
        have hh_eq : (2 * (k : ℤ) + 2) = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hh_eq, rectPaths_eq_rdp]
        have hsucc : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        rw [hsucc, rdp, if_pos (by omega), show 2 * k + 1 = (2 * k) + 1 by omega, rdp, rdp]
        simp
      · unfold rectPaths; rw [if_neg hw]
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hneg : ¬ 0 ≤ ((k : ℤ) - (r : ℤ) - 2) + 2 - 2 * (((s - r) / 2 : ℕ) : ℤ) := by omega
    unfold rectPaths
    rw [if_neg hneg, mul_zero]
