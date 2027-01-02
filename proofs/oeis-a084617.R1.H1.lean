import OMAReductions.R_oeis_a084617_R1
import Mathlib

namespace A084617H1

private def rowPts (n : ℕ) (isShort : Bool) (y : ℤ) : Finset (ℤ × ℤ) :=
  if isShort then
    (Finset.range (n - 1)).image (fun j : ℕ => (30 * (j : ℤ) + 15, y))
  else
    (Finset.range n).image (fun j : ℕ => (30 * (j : ℤ), y))

private def rowCount (n : ℕ) : List (Bool × ℤ) → ℕ
  | [] => 0
  | (b, _) :: rest => (if b then n - 1 else n) + rowCount n rest

private def rowsSet (n : ℕ) : List (Bool × ℤ) → Finset (ℤ × ℤ)
  | [] => ∅
  | (b, y) :: rest => rowPts n b y ∪ rowsSet n rest

private def validRows (maxY : ℤ) : List (Bool × ℤ) → Bool
  | [] => true
  | [(_, y)] => decide (0 ≤ y ∧ y ≤ maxY)
  | (b1, y1) :: (b2, y2) :: rest =>
      decide (0 ≤ y1 ∧ y1 ≤ maxY ∧ (if b1 == b2 then 30 ≤ y2 - y1 else 26 ≤ y2 - y1)) &&
        validRows maxY ((b2, y2) :: rest)

private theorem card_rowPts (n : ℕ) (b : Bool) (y : ℤ) :
    (rowPts n b y).card = if b then n - 1 else n := by
  cases b
  · simp only [rowPts, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a c h
      simp only [Prod.mk.injEq] at h
      omega
  · simp only [rowPts, ↓reduceIte]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (n - 1)
    · intro a c h
      simp only [Prod.mk.injEq] at h
      omega

private theorem mem_rowPts_props {n : ℕ} (hn : 1 ≤ n) {b : Bool} {y : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ rowPts n b y) :
    p.2 = y ∧ 0 ≤ p.1 ∧ p.1 ≤ 30 * ((n : ℤ) - 1) ∧
      ∃ j : ℕ, p.1 = if b then 30 * (j : ℤ) + 15 else 30 * (j : ℤ) := by
  cases b
  · simp only [rowPts, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    refine ⟨rfl, by omega, by omega, j, rfl⟩
  · simp only [rowPts, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    refine ⟨rfl, by omega, by omega, j, rfl⟩

private theorem rowPts_same_sep {n : ℕ} (hn : 1 ≤ n) {b : Bool} {y : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ rowPts n b y) (hq : q ∈ rowPts n b y) (hpq : p ≠ q) :
    (30 : ℤ) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  obtain ⟨hpy, _, _, j1, hpx⟩ := mem_rowPts_props hn hp
  obtain ⟨hqy, _, _, j2, hqx⟩ := mem_rowPts_props hn hq
  have hj : j1 ≠ j2 := by
    intro h
    apply hpq
    apply Prod.ext
    · rw [hpx, hqx, h]
    · rw [hpy, hqy]
  have hdx : p.1 - q.1 ≤ -30 ∨ 30 ≤ p.1 - q.1 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpx hqx <;> omega
  rcases hdx with h | h <;> nlinarith

private theorem rowPts_cross_sep {n : ℕ} (hn : 1 ≤ n) {b1 b2 : Bool} {y1 y2 : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ rowPts n b1 y1) (hq : q ∈ rowPts n b2 y2)
    (hgap : if b1 == b2 then 30 ≤ y2 - y1 else 26 ≤ y2 - y1) :
    (30 : ℤ) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  obtain ⟨hpy, _, _, j1, hpx⟩ := mem_rowPts_props hn hp
  obtain ⟨hqy, _, _, j2, hqx⟩ := mem_rowPts_props hn hq
  cases b1 <;> cases b2
  · simp only [beq_self_eq_true, ↓reduceIte] at hgap
    nlinarith
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpx hqx hgap
    have hdx : p.1 - q.1 ≤ -15 ∨ 15 ≤ p.1 - q.1 := by omega
    rcases hdx with h | h <;> nlinarith
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.true_eq_false] at hpx hqx hgap
    have hdx : p.1 - q.1 ≤ -15 ∨ 15 ≤ p.1 - q.1 := by omega
    rcases hdx with h | h <;> nlinarith
  · simp only [beq_self_eq_true, ↓reduceIte] at hgap
    nlinarith

private theorem rowsSet_y_ge {n : ℕ} (hn : 1 ≤ n) {maxY : ℤ} :
    ∀ (b0 : Bool) (y0 : ℤ) (rest : List (Bool × ℤ)),
      validRows maxY ((b0, y0) :: rest) = true →
      ∀ p ∈ rowsSet n ((b0, y0) :: rest), y0 ≤ p.2 := by
  intro b0 y0 rest
  induction rest generalizing b0 y0 with
  | nil =>
    intro _ p hp
    simp only [rowsSet, Finset.union_empty] at hp
    have := (mem_rowPts_props hn hp).1
    omega
  | cons hd tl ih =>
    rcases hd with ⟨b1, y1⟩
    intro hv p hp
    simp only [validRows, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨_, _, hgap⟩, hv'⟩ := hv
    have h26 : 26 ≤ y1 - y0 := by
      cases b0 <;> cases b1 <;> simp at hgap <;> omega
    rw [rowsSet, Finset.mem_union] at hp
    rcases hp with hp | hp
    · have := (mem_rowPts_props hn hp).1
      omega
    · have := ih b1 y1 hv' p hp
      omega

private theorem rowsSet_spec {n : ℕ} (hn : 1 ≤ n) :
    ∀ (rows : List (Bool × ℤ)),
      validRows (30 * ((n : ℤ) - 1)) rows = true →
      (rowsSet n rows).card = rowCount n rows ∧
      (∀ p ∈ rowsSet n rows,
        0 ≤ p.1 ∧ p.1 ≤ 30 * ((n : ℤ) - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 30 * ((n : ℤ) - 1)) ∧
      (∀ p ∈ rowsSet n rows, ∀ q ∈ rowsSet n rows, p ≠ q →
        (30 : ℤ) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  intro rows
  induction rows with
  | nil =>
    intro _
    simp [rowsSet, rowCount]
  | cons hd tl ih =>
    rcases hd with ⟨b0, y0⟩
    intro hv
    cases tl with
    | nil =>
      simp only [validRows, decide_eq_true_eq] at hv
      refine ⟨?_, ?_, ?_⟩
      · simp [rowsSet, rowCount, card_rowPts]
      · intro p hp
        simp only [rowsSet, Finset.union_empty] at hp
        obtain ⟨hpy, hx0, hx1, _⟩ := mem_rowPts_props hn hp
        exact ⟨hx0, hx1, by omega, by omega⟩
      · intro p hp q hq hpq
        simp only [rowsSet, Finset.union_empty] at hp hq
        exact rowPts_same_sep hn hp hq hpq
    | cons hd2 tl2 =>
      rcases hd2 with ⟨b1, y1⟩
      simp only [validRows, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hy0lo, hy0hi, hgap⟩, hv'⟩ := hv
      obtain ⟨hcard', hbox', hsep'⟩ := ih hv'
      have h26 : 26 ≤ y1 - y0 := by
        cases b0 <;> cases b1 <;> simp at hgap <;> omega
      have hdisj : Disjoint (rowPts n b0 y0) (rowsSet n ((b1, y1) :: tl2)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hpy := (mem_rowPts_props hn hp1).1
        have hge := rowsSet_y_ge hn b1 y1 tl2 hv' p hp2
        omega
      have hcross : ∀ p ∈ rowPts n b0 y0, ∀ q ∈ rowsSet n ((b1, y1) :: tl2),
          (30 : ℤ) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
        intro p hp q hq
        rw [rowsSet, Finset.mem_union] at hq
        rcases hq with hq | hq
        · exact rowPts_cross_sep hn hp hq hgap
        · cases tl2 with
          | nil => simp [rowsSet] at hq
          | cons hd3 tl3 =>
            rcases hd3 with ⟨b2, y2⟩
            simp only [validRows, Bool.and_eq_true, decide_eq_true_eq] at hv'
            obtain ⟨⟨_, _, hgap2⟩, hv''⟩ := hv'
            have h26' : 26 ≤ y2 - y1 := by
              cases b1 <;> cases b2 <;> simp at hgap2 <;> omega
            have hge := rowsSet_y_ge hn b2 y2 tl3 hv'' q hq
            have hpy := (mem_rowPts_props hn hp).1
            nlinarith
      refine ⟨?_, ?_, ?_⟩
      · rw [rowsSet, rowCount, Finset.card_union_of_disjoint hdisj, card_rowPts, hcard']
      · intro p hp
        rw [rowsSet, Finset.mem_union] at hp
        rcases hp with hp | hp
        · obtain ⟨hpy, hx0, hx1, _⟩ := mem_rowPts_props hn hp
          exact ⟨hx0, hx1, by omega, by omega⟩
        · exact hbox' p hp
      · intro p hp q hq hpq
        rw [rowsSet, Finset.mem_union] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact rowPts_same_sep hn hp hq hpq
        · exact hcross p hp q hq
        · have h := hcross q hq p hp
          nlinarith
        · exact hsep' p hp q hq hpq

private theorem row_packing (n : ℕ) (hn : 1 ≤ n) (rows : List (Bool × ℤ))
    (hvalid : validRows (30 * ((n : ℤ) - 1)) rows = true)
    (hcnt : rowCount n rows = OMA.S_oeis_a084617.data.getD (n - 1) 0) :
    ∃ (m : ℤ) (T : Finset (ℤ × ℤ)), 0 < m ∧ T.card = OMA.S_oeis_a084617.data.getD (n - 1) 0 ∧
      (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * ((n : ℤ) - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * ((n : ℤ) - 1)) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → m ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  obtain ⟨hc, hb, hs⟩ := rowsSet_spec hn rows hvalid
  exact ⟨30, rowsSet n rows, by omega, hc.trans hcnt, hb, hs⟩

private def checkBoxSorted (hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [p] => Nat.ble p.1 hi && Nat.ble p.2 hi
  | p :: q :: rest =>
      if Nat.ble p.1 hi && Nat.ble p.2 hi &&
          (Nat.blt p.1 q.1 || (Nat.beq p.1 q.1 && Nat.blt p.2 q.2)) then
        checkBoxSorted hi (q :: rest)
      else false

private def absDiff (a b : ℕ) : ℕ :=
  if Nat.ble a b then b - a else a - b

private theorem absDiff_sq (a b : ℕ) :
    ((absDiff a b : ℕ) : ℤ) ^ 2 = ((a : ℤ) - (b : ℤ)) ^ 2 := by
  unfold absDiff
  split_ifs with h
  · rw [Nat.ble_eq] at h
    have : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by omega
    rw [this]; ring
  · rw [Nat.ble_eq] at h
    have : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
    rw [this]

private def checkSepFrom (m m2 : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: rest =>
      if Nat.ble m (q.1 - p.1) then true
      else
        let dx := q.1 - p.1
        let dy := absDiff p.2 q.2
        if Nat.ble m2 (dx * dx + dy * dy) then checkSepFrom m m2 p rest else false

private def checkAllSep (m m2 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: rest => if checkSepFrom m m2 p rest then checkAllSep m m2 rest else false

private theorem checkBoxSorted_cons {hi : ℕ} {p q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (h : checkBoxSorted hi (p :: q :: rest) = true) :
    p.1 ≤ hi ∧ p.2 ≤ hi ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧
      checkBoxSorted hi (q :: rest) = true := by
  unfold checkBoxSorted at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
  · cases h

private theorem checkBoxSorted_lt {hi : ℕ} :
    ∀ (p : ℕ × ℕ) (rest : List (ℕ × ℕ)),
      checkBoxSorted hi (p :: rest) = true →
      ∀ q ∈ rest, p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  intro p rest
  induction rest generalizing p with
  | nil =>
    intro _ q hq
    simp at hq
  | cons r tl ih =>
    intro h q hq
    obtain ⟨_, _, hpr, htl⟩ := checkBoxSorted_cons h
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hpr
    · have hrq := ih r htl q hq
      omega

private theorem checkBoxSorted_nodup {hi : ℕ} :
    ∀ (l : List (ℕ × ℕ)), checkBoxSorted hi l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons p rest ih =>
    intro h
    have hlt := checkBoxSorted_lt p rest h
    have htail : checkBoxSorted hi rest = true := by
      cases rest with
      | nil => rfl
      | cons r tl => exact (checkBoxSorted_cons h).2.2.2
    refine List.nodup_cons.mpr ⟨?_, ih htail⟩
    intro hp
    have := hlt p hp
    omega

private theorem checkBoxSorted_box {hi : ℕ} :
    ∀ (l : List (ℕ × ℕ)), checkBoxSorted hi l = true →
      ∀ p ∈ l, p.1 ≤ hi ∧ p.2 ≤ hi := by
  intro l
  induction l with
  | nil => intro _ p hp; simp at hp
  | cons p rest ih =>
    intro h q hq
    cases rest with
    | nil =>
      simp only [checkBoxSorted, Bool.and_eq_true, Nat.ble_eq] at h
      simp only [List.mem_singleton] at hq
      subst hq
      exact h
    | cons r tl =>
      obtain ⟨h1, h2, _, htl⟩ := checkBoxSorted_cons h
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨h1, h2⟩
      · exact ih htl q hq

private theorem checkSepFrom_spec {hi m : ℕ} :
    ∀ (p : ℕ × ℕ) (l : List (ℕ × ℕ)),
      checkBoxSorted hi (p :: l) = true →
      checkSepFrom m (m * m) p l = true →
      ∀ q ∈ l, ((m : ℤ) ^ 2) ≤ ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 := by
  intro p l
  induction l with
  | nil => intro _ _ q hq; simp at hq
  | cons r tl ih =>
    intro hbox hsep q hq
    obtain ⟨hp1, hp2, hpr, hbox_r⟩ := checkBoxSorted_cons hbox
    have hlt_pr := checkBoxSorted_lt p (r :: tl) hbox
    unfold checkSepFrom at hsep
    split at hsep
    · rename_i hge
      rw [Nat.ble_eq] at hge
      have hr_le_q : r.1 ≤ q.1 := by
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact le_rfl
        · have := checkBoxSorted_lt r tl hbox_r q hq
          omega
      have hdiff : (m : ℤ) ≤ (q.1 : ℤ) - (p.1 : ℤ) := by omega
      nlinarith
    · dsimp only at hsep
      split at hsep
      · rename_i _ hd2
        rw [Nat.ble_eq] at hd2
        rw [List.mem_cons] at hq
        rcases hq with hqr | hq
        · subst hqr
          have hdx : ((q.1 - p.1 : ℕ) : ℤ) = (q.1 : ℤ) - (p.1 : ℤ) := by omega
          have hdy := absDiff_sq p.2 q.2
          have hcast : ((m * m : ℕ) : ℤ) ≤
              (((q.1 - p.1) * (q.1 - p.1) + absDiff p.2 q.2 * absDiff p.2 q.2 : ℕ) : ℤ) := by
            exact_mod_cast hd2
          push_cast at hcast
          nlinarith [hdx, hdy]
        · have hbox_ptl : checkBoxSorted hi (p :: tl) = true := by
            cases tl with
            | nil =>
              simp only [checkBoxSorted, Bool.and_eq_true, Nat.ble_eq]
              exact ⟨hp1, hp2⟩
            | cons s tl' =>
              have hps := hlt_pr s (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hbox_s := (checkBoxSorted_cons hbox_r).2.2.2
              unfold checkBoxSorted
              rw [if_pos]
              · exact hbox_s
              · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq]
                exact ⟨⟨hp1, hp2⟩, hps⟩
          exact ih hbox_ptl hsep q hq
      · cases hsep

private theorem checkAllSep_spec {hi m : ℕ} :
    ∀ (l : List (ℕ × ℕ)),
      checkBoxSorted hi l = true →
      checkAllSep m (m * m) l = true →
      ∀ p ∈ l, ∀ q ∈ l, p ≠ q →
        ((m : ℤ) ^ 2) ≤ ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 := by
  intro l
  induction l with
  | nil => intro _ _ p hp; simp at hp
  | cons a rest ih =>
    intro hbox hall p hp q hq hpq
    unfold checkAllSep at hall
    split at hall
    · rename_i hfrom
      have hbox' : checkBoxSorted hi rest = true := by
        cases rest with
        | nil => rfl
        | cons r tl => exact (checkBoxSorted_cons hbox).2.2.2
      rw [List.mem_cons] at hp hq
      rcases hp with hpa | hp <;> rcases hq with hqa | hq
      · subst hpa hqa; exact absurd rfl hpq
      · subst hpa; exact checkSepFrom_spec p rest hbox hfrom q hq
      · subst hqa
        have h := checkSepFrom_spec q rest hbox hfrom p hp
        nlinarith
      · exact ih hbox' hall p hp q hq hpq
    · cases hall

private theorem list_packing (n m : ℕ) (hm : 0 < m) (l : List (ℕ × ℕ))
    (hcard : l.length = OMA.S_oeis_a084617.data.getD (n - 1) 0)
    (hbox : checkBoxSorted (m * (n - 1)) l = true)
    (hsep : checkAllSep m (m * m) l = true)
    (hn : 1 ≤ n) :
    ∃ (m' : ℤ) (T : Finset (ℤ × ℤ)), 0 < m' ∧ T.card = OMA.S_oeis_a084617.data.getD (n - 1) 0 ∧
      (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m' * ((n : ℤ) - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m' * ((n : ℤ) - 1)) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → m' ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  let f : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ), (p.2 : ℤ))
  have hf : Function.Injective f := by
    intro a b h
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨(m : ℤ), l.toFinset.image f, by omega, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, List.toFinset_card_of_nodup (checkBoxSorted_nodup l hbox),
      hcard]
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2⟩ := checkBoxSorted_box l hbox u (List.mem_toFinset.mp hu)
    have hhi : ((m * (n - 1) : ℕ) : ℤ) = (m : ℤ) * ((n : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    dsimp only [f]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro p hp q hq hpq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact checkAllSep_spec l hbox hsep u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
      (fun h => hpq (congrArg f h))

private def pts13a : List (ℕ × ℕ) :=
  [(0, 0), (0, 3470), (0, 6938), (0, 10406), (0, 13874), (0, 17341), (0, 20809), (0, 24000),
  (999, 1735), (1000, 5204), (1001, 8672), (1001, 12140), (1001, 15608), (1001, 19075), (1372, 22266), (2000, 0),
  (2002, 3470), (2002, 6938), (2002, 10406), (2002, 13874), (2002, 17341), (2373, 20533), (2373, 24000), (3001, 1735),
  (3002, 5204), (3003, 8673), (3003, 12140), (3003, 15608), (3374, 18799), (3374, 22266), (4000, 0), (4004, 3471),
  (4004, 6939), (4004, 10407), (4004, 13874), (4375, 17065), (4375, 20533), (4375, 24000), (5003, 1736), (5004, 5205),
  (5005, 8673), (5005, 12140), (5376, 15331), (5376, 18799), (5376, 22266)]

private def pts13b : List (ℕ × ℕ) :=
  [(6000, 0), (6006, 3471), (6006, 6939),
  (6006, 10407), (6377, 13598), (6377, 17065), (6377, 20533), (6377, 24000), (7005, 1737), (7006, 5206), (7007, 8673),
  (7378, 11864), (7378, 15332), (7378, 18799), (7378, 22266), (8000, 0), (8007, 3472), (8008, 6940), (8379, 10130),
  (8379, 13598), (8379, 17065), (8379, 20533), (8379, 24000), (9007, 1738), (9008, 5206), (9380, 8397), (9380, 11864),
  (9380, 15332), (9380, 18799), (9380, 22266), (10000, 0), (10009, 3473), (10381, 6663), (10381, 10131), (10381, 13598),
  (10381, 17065), (10381, 20533), (10381, 24000), (11009, 1739), (11382, 4929), (11382, 8397), (11382, 11864), (11382, 15332),
  (11382, 22266), (11383, 18799)]

private def pts13c : List (ℕ × ℕ) :=
  [(12000, 0), (12383, 3195), (12383, 6663), (12383, 10131), (12383, 13598), (12383, 17065),
  (12383, 24000), (12384, 20533), (13384, 4929), (13384, 8397), (13384, 11864), (13384, 15332), (13385, 18799), (13385, 22267),
  (13990, 2002), (14000, 0), (14385, 6663), (14385, 10131), (14385, 13598), (14385, 17065), (14386, 20533), (14386, 24000),
  (14991, 3736), (15386, 8397), (15386, 11864), (15386, 15332), (15387, 22266), (15411, 18813), (15992, 2002), (15992, 5469),
  (16000, 0), (16387, 10131), (16387, 13598), (16387, 17066), (16388, 24000), (16412, 20547), (16993, 3736), (16993, 7203),
  (17388, 11864), (17388, 15332), (17413, 22280), (17448, 18833), (17994, 2002), (17994, 5469), (17994, 8937)]

private def pts13d : List (ℕ × ℕ) :=
  [(18000, 0),
  (18389, 13598), (18389, 17066), (18438, 24000), (18470, 20580), (18995, 3736), (18995, 7203), (18995, 10671), (19390, 15333),
  (19450, 18834), (19495, 22299), (19996, 2002), (19996, 5469), (19996, 8937), (19996, 12404), (20000, 0), (20391, 17067),
  (20475, 20554), (20551, 24000), (20997, 3736), (20997, 7203), (20997, 10671), (20997, 14139), (21454, 18807), (21998, 2002),
  (21998, 5469), (21998, 8937), (21998, 12405), (21998, 15873), (22000, 0), (22086, 22715), (22468, 20745), (22999, 3736),
  (22999, 7203), (22999, 10671), (23005, 14142), (23100, 17668), (23622, 24000), (24000, 0), (24000, 2002), (24000, 5469),
  (24000, 8937), (24000, 12405), (24000, 15880), (24000, 19456), (24000, 22034)]

private def pts13 : List (ℕ × ℕ) :=
  pts13a ++ pts13b ++ pts13c ++ pts13d

private def rows8 : List (Bool × ℤ) :=
  [(false, 0), (true, 26), (false, 52), (true, 78), (false, 104),
   (true, 130), (false, 156), (true, 182), (false, 208)]

private def rows9 : List (Bool × ℤ) :=
  [(false, 0), (false, 30), (true, 56), (false, 82), (true, 108),
   (false, 134), (true, 160), (false, 186), (true, 212), (false, 238)]

private def rows10 : List (Bool × ℤ) :=
  [(false, 0), (false, 30), (false, 60), (true, 86), (false, 112), (true, 138),
   (false, 164), (true, 190), (false, 216), (true, 242), (false, 268)]

private def rows11 : List (Bool × ℤ) :=
  [(false, 0), (false, 30), (false, 60), (false, 90), (true, 116), (false, 142),
   (true, 168), (false, 194), (true, 220), (false, 246), (true, 272), (false, 298)]

private def rows12 : List (Bool × ℤ) :=
  [(false, 0), (false, 30), (false, 60), (false, 90), (false, 120), (true, 146), (false, 172),
   (true, 198), (false, 224), (true, 250), (false, 276), (true, 302), (false, 328)]

private def rows14 : List (Bool × ℤ) :=
  [(false, 0), (true, 26), (false, 52), (true, 78), (false, 104), (true, 130),
   (false, 156), (true, 182), (false, 208), (true, 234), (false, 260), (true, 286),
   (false, 312), (true, 338), (false, 364), (true, 390)]

private def rows15 : List (Bool × ℤ) :=
  [(false, 0), (true, 26), (false, 52), (true, 78), (false, 104), (true, 130),
   (false, 156), (true, 182), (false, 208), (true, 234), (false, 260), (true, 286),
   (false, 312), (true, 338), (false, 364), (true, 390), (false, 416)]

private def rows16 : List (Bool × ℤ) :=
  [(false, 0), (false, 30), (true, 56), (false, 82), (true, 108), (false, 134),
   (true, 160), (false, 186), (true, 212), (false, 238), (true, 264), (false, 290),
   (true, 316), (false, 342), (true, 368), (false, 394), (true, 420), (false, 446)]

private theorem pts13_len : pts13.length = OMA.S_oeis_a084617.data.getD (13 - 1) 0 := by
  simp only [pts13, List.length_append]
  decide

private theorem pts13_box : checkBoxSorted (2000 * (13 - 1)) pts13 = true := by
  decide

private theorem pts13_sep : checkAllSep 2000 (2000 * 2000) pts13 = true := by
  decide

private theorem solve_H1 : OMA.R_oeis_a084617_R1.H1 := by
  intro n hn8 hn16
  interval_cases n
  · exact row_packing 8 (by decide) rows8 (by decide) (by decide)
  · exact row_packing 9 (by decide) rows9 (by decide) (by decide)
  · exact row_packing 10 (by decide) rows10 (by decide) (by decide)
  · exact row_packing 11 (by decide) rows11 (by decide) (by decide)
  · exact row_packing 12 (by decide) rows12 (by decide) (by decide)
  · exact list_packing 13 2000 (by decide) pts13 pts13_len pts13_box pts13_sep (by decide)
  · exact row_packing 14 (by decide) rows14 (by decide) (by decide)
  · exact row_packing 15 (by decide) rows15 (by decide) (by decide)
  · exact row_packing 16 (by decide) rows16 (by decide) (by decide)

end A084617H1

theorem OMA.solution : OMA.R_oeis_a084617_R1.H1 := by
  exact A084617H1.solve_H1
