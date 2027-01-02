import OMAStatements.S_oeis_a121752_c2
import Mathlib

/-!
Proof for A121752 on deco polyominoes.

Plan. Every deco polyomino of height n + 2 is obtained exactly once either by putting a first
column of l cells (1 <= l <= n + 1) in front of a deco polyomino of height n + 1 (when the second
column starts in row 0), or by adding one cell at the bottom of the first column of a deco
polyomino of height n + 1 and moving its other columns up by one row (when the second column, if
any, starts higher). The Finset `E n` lists them along this decomposition (`mem_E`, `sum_E`), so
there are n! of them (`card_E`). In the first case the columns keep their rows; in the second the first
column and all the others end one level higher, so every end level changes parity. With Nc(n)
the total number of columns (`Nc_rec`) and Ee(n) the number of columns ending at an even level
(`Ee_rec`, `Ee_rec2`), the odd-ending columns number Nc(n) - Ee(n) (`odd_eq`), and eliminating
gives the entry's recurrence (`O_rec2`). Mathar's recurrence then follows as in the former
edition's proof (by @caa1982, shortened by @VashaTS), reused for the sequence `pa`.
-/

namespace OMA.P_oeis_a121752_c2

open OMA.S_oeis_a121752_c2

/-- Shift all columns up by `b` rows. -/
def tr (b : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map (fun c => (c.1 + b, c.2))

/-- Add a cell at the bottom of the first column and shift the other columns up by one row. -/
def lift : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: t => (c.1, c.2 + 1) :: tr 1 t

/-- The deco polyominoes of height `n`, listed by the first-column decomposition. -/
def E : ℕ → Finset (List (ℕ × ℕ))
  | 0 => ∅
  | 1 => {[(0, 1)]}
  | n + 2 => ((Finset.Icc 1 (n + 1)) ×ˢ E (n + 1)).image (fun p => (0, p.1) :: p.2) ∪
      (E (n + 1)).image lift

lemma diagTops_succ (i : ℕ) (P : List (ℕ × ℕ)) :
    diagTops (i + 1) P = (diagTops i P).map (· + 1) := by
  induction P generalizing i with
  | nil => simp [diagTops]
  | cons c t ih => simp only [diagTops, List.map_cons, ih]; congr 1; ring

lemma diagTops_tr (i b : ℕ) (P : List (ℕ × ℕ)) :
    diagTops i (tr b P) = (diagTops i P).map (· + b) := by
  induction P generalizing i with
  | nil => simp [diagTops, tr]
  | cons c t ih =>
    have : tr b (c :: t) = (c.1 + b, c.2) :: tr b t := rfl
    rw [this]; simp only [diagTops, List.map_cons, ih]; congr 1; ring

lemma linked_tr (b : ℕ) : ∀ P : List (ℕ × ℕ), Linked (tr b P) ↔ Linked P
  | [] => by simp [tr, Linked]
  | [c] => by simp [tr, Linked]
  | c :: d :: t => by
    have h := linked_tr b (d :: t)
    have e1 : tr b (c :: d :: t) = (c.1 + b, c.2) :: tr b (d :: t) := rfl
    have e2 : tr b (d :: t) = (d.1 + b, d.2) :: tr b t := rfl
    rw [e1, e2, Linked, ← e2, h, Linked]
    simp only
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩

lemma linked_mono : ∀ (d : ℕ × ℕ) (t : List (ℕ × ℕ)), Linked (d :: t) → ∀ e ∈ t, d.1 ≤ e.1
  | _, [], _ => by simp
  | d, e :: t, h => by
    simp only [Linked] at h
    obtain ⟨⟨h1, _⟩, h3⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact le_trans h1 (linked_mono e t h3 x hx)

lemma tops_map_succ (m : ℕ) (l : List ℕ) :
    ((l.map (· + 1)).getLast? = some (m + 1) ∧ ∀ h ∈ (l.map (· + 1)).dropLast, h < m + 1) ↔
      (l.getLast? = some m ∧ ∀ h ∈ l.dropLast, h < m) := by
  rw [List.getLast?_map, ← List.map_dropLast]
  simp only [List.mem_map, Option.map_eq_some_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, add_lt_add_iff_right, Nat.add_right_cancel_iff, exists_eq_right]

lemma tops_cons_cons (m x y : ℕ) (r : List ℕ) :
    ((x :: y :: r).getLast? = some m ∧ ∀ h ∈ (x :: y :: r).dropLast, h < m) ↔
      x < m ∧ ((y :: r).getLast? = some m ∧ ∀ h ∈ (y :: r).dropLast, h < m) := by
  rw [List.getLast?_cons_cons, List.dropLast_cons_cons]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

lemma diagTops_cons (i : ℕ) (c : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    diagTops i (c :: t) = (i + c.1 + c.2) :: diagTops (i + 1) t := rfl

lemma diagTops_ne_nil (i : ℕ) (d : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    ∃ y r, diagTops i (d :: t) = y :: r := ⟨_, _, rfl⟩

/-- Prepending a first column of `ℓ` cells to a deco polyomino with source column bottom 0. -/
lemma deco_cons (m ℓ : ℕ) (d : ℕ × ℕ) (t : List (ℕ × ℕ)) (hd : d.1 = 0) (hℓ : 1 ≤ ℓ) :
    IsDeco (m + 1) ((0, ℓ) :: d :: t) ↔ ℓ ≤ m ∧ IsDeco m (d :: t) := by
  unfold IsDeco IsDCC
  rw [diagTops_cons, diagTops_succ]
  obtain ⟨y, r, hyr⟩ := diagTops_ne_nil 0 d t
  have hm : (y + 1) :: List.map (· + 1) r = (y :: r).map (· + 1) := rfl
  rw [hyr, List.map_cons, tops_cons_cons, hm, tops_map_succ]
  simp only [Linked, List.head?_cons, Option.map_some, List.mem_cons, forall_eq_or_imp, hd]
  constructor
  · rintro ⟨⟨-, ⟨-, h2, h3⟩, ⟨-, -⟩, h5⟩, h6, h7⟩
    exact ⟨by omega, ⟨trivial, ⟨h2, h3⟩, h5⟩, h7⟩
  · rintro ⟨h1, ⟨-, ⟨h2, h3⟩, h5⟩, h7⟩
    exact ⟨⟨trivial, ⟨hℓ, h2, h3⟩, ⟨le_refl _, by omega⟩, h5⟩, by omega, h7⟩

/-- Adding a cell at the bottom of the first column. -/
lemma deco_lift (m ℓ : ℕ) (t : List (ℕ × ℕ)) (hℓ : 1 ≤ ℓ) :
    IsDeco (m + 1) (lift ((0, ℓ) :: t)) ↔ IsDeco m ((0, ℓ) :: t) := by
  unfold IsDeco IsDCC
  have hd : diagTops 0 (lift ((0, ℓ) :: t)) = (diagTops 0 ((0, ℓ) :: t)).map (· + 1) := by
    simp only [lift, diagTops_cons, diagTops_tr, List.map_cons]
    rw [diagTops_succ]; simp only [List.map_map]; congr 1
  rw [hd, tops_map_succ]
  have hl : Linked (lift ((0, ℓ) :: t)) ↔ Linked ((0, ℓ) :: t) := by
    cases t with
    | nil => simp [lift, tr, Linked]
    | cons d t =>
      have e : lift ((0, ℓ) :: d :: t) = (0, ℓ + 1) :: (d.1 + 1, d.2) :: tr 1 t := rfl
      have e2 : tr 1 (d :: t) = (d.1 + 1, d.2) :: tr 1 t := rfl
      rw [e, Linked, ← e2, linked_tr, Linked]
      simp only
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hlen : (∀ c ∈ lift ((0, ℓ) :: t), 1 ≤ c.2) ↔ (∀ c ∈ (0, ℓ) :: t, 1 ≤ c.2) := by
    simp only [lift, tr, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨-, h⟩; exact ⟨hℓ, h⟩
    · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
  have hh : (lift ((0, ℓ) :: t)).head?.map Prod.fst = some 0 := rfl
  have hh' : ((0, ℓ) :: t).head?.map Prod.fst = some 0 := rfl
  rw [hl, hlen, hh, hh']

lemma tops_pos : ∀ (i : ℕ) (P : List (ℕ × ℕ)), (∀ c ∈ P, 1 ≤ c.2) → ∀ h ∈ diagTops i P, 1 ≤ h
  | _, [], _ => by simp [diagTops]
  | i, c :: t, hP => by
    intro h hh
    rw [diagTops_cons] at hh
    rcases List.mem_cons.mp hh with rfl | hh
    · have := hP c (by simp); omega
    · exact tops_pos (i + 1) t (fun c hc => hP c (by simp [hc])) h hh

lemma not_deco_zero (P : List (ℕ × ℕ)) : ¬ IsDeco 0 P := by
  rintro ⟨⟨-, h2, -⟩, h4, -⟩
  have := tops_pos 0 P h2 0 (List.mem_of_getLast? h4)
  omega

lemma deco_one (P : List (ℕ × ℕ)) : IsDeco 1 P ↔ P = [(0, 1)] := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    match P, h1, h2, h4, h5 with
    | [c], h1, h2, h4, _ =>
      obtain ⟨c1, c2⟩ := c
      simp [diagTops] at h1 h4 ⊢
      omega
    | c :: d :: t, _, h2, h4, h5 =>
      have hc := h2 c (by simp)
      have := h5 (0 + c.1 + c.2) (by
        rw [diagTops_cons]
        obtain ⟨y, r, hyr⟩ := diagTops_ne_nil (0 + 1) d t
        rw [hyr, List.dropLast_cons_cons]; simp)
      omega
  · rintro rfl
    refine ⟨⟨rfl, by simp, by simp [Linked]⟩, by simp [diagTops], by simp [diagTops]⟩

lemma deco_succ_succ (m : ℕ) (P : List (ℕ × ℕ)) :
    IsDeco (m + 2) P ↔ (∃ ℓ Q, (1 ≤ ℓ ∧ ℓ ≤ m + 1) ∧ IsDeco (m + 1) Q ∧ (0, ℓ) :: Q = P) ∨
      ∃ R, IsDeco (m + 1) R ∧ lift R = P := by
  constructor
  · intro hP
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := id hP
    match P, h1, h2, h3, hP with
    | c :: t, h1, h2, h3, hP =>
      have hc0 : c.1 = 0 := by simpa using h1
      have hc : 1 ≤ c.2 := h2 c (by simp)
      obtain ⟨c1, c2⟩ := c
      simp only at hc0 hc; subst hc0
      match t, h3, hP with
      | [], _, hP =>
        right
        obtain ⟨-, h4, -⟩ := hP
        simp [diagTops] at h4
        subst h4
        refine ⟨[(0, m + 1)], ?_, by simp [lift, tr]⟩
        refine ⟨⟨rfl, by simp, by simp [Linked]⟩, by simp [diagTops], by simp [diagTops]⟩
      | d :: t, h3, hP =>
        simp only [Linked] at h3
        obtain ⟨⟨-, hdl⟩, h3'⟩ := h3
        by_cases hd : d.1 = 0
        · left
          have := (deco_cons (m + 1) c2 d t hd hc).mp hP
          exact ⟨c2, d :: t, ⟨hc, this.1⟩, this.2, rfl⟩
        · right
          have hmono := linked_mono d t h3'
          refine ⟨(0, c2 - 1) :: (d :: t).map (fun e => (e.1 - 1, e.2)), ?_, ?_⟩
          · have hl : lift ((0, c2 - 1) :: (d :: t).map (fun e => (e.1 - 1, e.2))) =
                (0, c2) :: d :: t := by
              simp only [lift, tr, List.map_map, List.map_cons]
              congr 1
              · ext <;> simp; omega
              · congr 1
                · ext <;> simp; omega
                · conv_rhs => rw [← List.map_id t]
                  apply List.map_congr_left
                  intro e he
                  have := hmono e he
                  ext <;> simp; omega
            rw [← deco_lift (m + 1) (c2 - 1) _ (by simp at hdl; omega), hl]
            exact hP
          · simp only [lift, tr, List.map_map, List.map_cons]
            congr 1
            · ext <;> simp; simp at hdl; omega
            · congr 1
              · ext <;> simp; omega
              · conv_rhs => rw [← List.map_id t]
                apply List.map_congr_left
                intro e he
                have := hmono e he
                ext <;> simp; omega
  · rintro (⟨ℓ, Q, ⟨hℓ1, hℓ2⟩, hQ, rfl⟩ | ⟨R, hR, rfl⟩)
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := id hQ
      match Q, h1, hQ with
      | [], h1, _ => simp at h1
      | d :: t, h1, hQ =>
        have hd : d.1 = 0 := by simpa using h1
        exact (deco_cons (m + 1) ℓ d t hd hℓ1).mpr ⟨hℓ2, hQ⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := id hR
      match R, h1, h2, hR with
      | [], h1, _, _ => simp at h1
      | c :: t, h1, h2, hR =>
        have hc0 : c.1 = 0 := by simpa using h1
        have hc : 1 ≤ c.2 := h2 c (by simp)
        obtain ⟨c1, c2⟩ := c
        simp only at hc0 hc; subst hc0
        exact (deco_lift (m + 1) c2 t hc).mpr hR

lemma mem_E : ∀ (n : ℕ) (P : List (ℕ × ℕ)), P ∈ E n ↔ IsDeco n P
  | 0, P => by simp [E, not_deco_zero]
  | 1, P => by simp [E, deco_one]
  | n + 2, P => by
    rw [deco_succ_succ, E, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_product, Finset.mem_Icc, mem_E (n + 1), Prod.exists]
    constructor
    · rintro (⟨ℓ, Q, ⟨h1, h2⟩, h3⟩ | ⟨R, h1, h2⟩)
      · exact Or.inl ⟨ℓ, Q, h1, h2, h3⟩
      · exact Or.inr ⟨R, h1, h2⟩
    · rintro (⟨ℓ, Q, h1, h2, h3⟩ | ⟨R, h1, h2⟩)
      · exact Or.inl ⟨ℓ, Q, ⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨R, h1, h2⟩

lemma deco_head (n : ℕ) (P : List (ℕ × ℕ)) (h : IsDeco n P) :
    ∃ ℓ t, P = (0, ℓ) :: t ∧ 1 ≤ ℓ := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h
  match P, h1, h2 with
  | [], h1, _ => simp at h1
  | c :: t, h1, h2 =>
    have hc0 : c.1 = 0 := by simpa using h1
    refine ⟨c.2, t, ?_, h2 c (by simp)⟩
    obtain ⟨c1, c2⟩ := c
    simp only at hc0; subst hc0; rfl

lemma lift_inj : Function.Injective lift := by
  intro P Q h
  match P, Q, h with
  | [], [], _ => rfl
  | [], _ :: _, h => simp [lift] at h
  | _ :: _, [], h => simp [lift] at h
  | c :: t, d :: s, h =>
    simp only [lift, tr, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have : t = s := by
      apply List.map_injective_iff.mpr _ h3
      intro x y hxy; simp only [Prod.mk.injEq] at hxy; ext <;> omega
    subst this
    congr 1; ext <;> omega

lemma sum_E (f : List (ℕ × ℕ) → ℚ) (n : ℕ) :
    ∑ P ∈ E (n + 2), f P = (∑ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E (n + 1), f ((0, ℓ) :: Q)) +
      ∑ R ∈ E (n + 1), f (lift R) := by
  rw [E, Finset.sum_union, Finset.sum_image, Finset.sum_product, Finset.sum_image]
  · intro x _ y _ h; exact lift_inj h
  · intro x _ y _ h
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_product] at hx hx'
    obtain ⟨⟨ℓ, Q⟩, ⟨-, hQ⟩, rfl⟩ := hx
    obtain ⟨R, hR, hRe⟩ := hx'
    obtain ⟨ℓ', t', rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    obtain ⟨ℓ'', t'', rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hQ)
    simp only [lift, tr, List.cons.injEq] at hRe
    obtain ⟨-, h2⟩ := hRe
    match t', h2 with
    | [], h2 => simp at h2
    | e :: _, h2 =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2
      omega

lemma card_E : ∀ n : ℕ, ((E (n + 1)).card : ℚ) = (n + 1).factorial
  | 0 => by simp [E]
  | n + 1 => by
    have h := sum_E (fun _ => (1 : ℚ)) n
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [h, card_E n, Nat.factorial_succ (n + 1)]
    push_cast; ring

lemma finsum_eq (n : ℕ) (g : List (ℕ × ℕ) → ℕ) :
    ∑ᶠ P ∈ {P : List (ℕ × ℕ) | IsDeco n P}, g P = ∑ P ∈ E n, g P := by
  have : {P : List (ℕ × ℕ) | IsDeco n P} = ↑(E n) := by
    ext P; simp [mem_E]
  rw [this, finsum_mem_coe_finset]

/-- Cells in the first column. -/
def col1 (P : List (ℕ × ℕ)) : ℕ := (P.head?.map Prod.snd).getD 0

lemma col1_cons (ℓ : ℕ) (Q : List (ℕ × ℕ)) : col1 ((0, ℓ) :: Q) = ℓ := rfl

lemma col1_lift (R : List (ℕ × ℕ)) (hR : R ≠ []) : col1 (lift R) = col1 R + 1 := by
  match R, hR with
  | c :: t, _ => simp [col1, lift]

lemma ncard_eq (n : ℕ) (p : List (ℕ × ℕ) → Prop) [DecidablePred p] :
    Set.ncard {P : List (ℕ × ℕ) | IsDeco n P ∧ p P} = ((E n).filter p).card := by
  have : {P : List (ℕ × ℕ) | IsDeco n P ∧ p P} = ↑((E n).filter p) := by
    ext P; simp [mem_E]
  rw [this, Set.ncard_coe_finset]

lemma sum_even (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (if Even ℓ then (1 : ℚ) else 0) = ((n / 2 : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [this]; push_cast; ring
    · rw [Nat.not_even_iff_odd] at h
      obtain ⟨k, hk⟩ := h
      have : (n + 1) / 2 = n / 2 := by omega
      rw [this]; ring

/-- The number of deco polyominoes of height `n` with an even first column. -/
noncomputable def Ev (n : ℕ) : ℚ := ∑ P ∈ E n, (if Even (col1 P) then (1 : ℚ) else 0)

lemma Ev_rec (n : ℕ) : Ev (n + 2) + Ev (n + 1) =
    ((n + 1).factorial : ℚ) * ((((n + 1) / 2 : ℕ) : ℚ) + 1) := by
  unfold Ev
  rw [sum_E]
  have h1 : ∀ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E (n + 1),
      (if Even (col1 ((0, ℓ) :: Q)) then (1 : ℚ) else 0) =
      (if Even ℓ then (1 : ℚ) else 0) * (n + 1).factorial := by
    intro ℓ _
    rw [← card_E n, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    by_cases h : Even ℓ
    · simp [col1_cons, h]
    · simp [col1_cons, h]
  have h2 : ∑ R ∈ E (n + 1), (if Even (col1 (lift R)) then (1 : ℚ) else 0) =
      (n + 1).factorial - ∑ P ∈ E (n + 1), (if Even (col1 P) then (1 : ℚ) else 0) := by
    rw [← card_E n, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro R hR
    obtain ⟨ℓ, t, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    rw [col1_lift _ (by simp)]
    simp only [Nat.even_add_one]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_even, h2]
  ring

/-- The number of columns. -/
noncomputable def Nc (n : ℕ) : ℚ := ∑ P ∈ E n, (P.length : ℚ)

lemma Nc_rec (n : ℕ) : Nc (n + 2) = ((n : ℚ) + 1) * (n + 1).factorial + ((n : ℚ) + 2) * Nc (n + 1) := by
  unfold Nc
  rw [sum_E]
  have h1 : ∀ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E (n + 1), (((0, ℓ) :: Q).length : ℚ) =
      (n + 1).factorial + ∑ Q ∈ E (n + 1), (Q.length : ℚ) := by
    intro ℓ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← card_E n]; ring
  have h2 : ∑ R ∈ E (n + 1), ((lift R).length : ℚ) = ∑ R ∈ E (n + 1), (R.length : ℚ) := by
    apply Finset.sum_congr rfl
    intro R _
    match R with
    | [] => rfl
    | c :: t => simp [lift, tr]
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast; ring

/-- The number of columns ending at an even level: the column `(b, l)` ends at level `b + l`. -/
def evEnd (P : List (ℕ × ℕ)) : ℕ := P.countP (fun c => Even (c.1 + c.2))

lemma evEnd_cons (ℓ : ℕ) (Q : List (ℕ × ℕ)) :
    (evEnd ((0, ℓ) :: Q) : ℚ) = (if Even ℓ then 1 else 0) + evEnd Q := by
  simp only [evEnd, List.countP_cons, zero_add]
  by_cases h : Even ℓ <;> simp [h, add_comm]

lemma evEnd_lift (ℓ : ℕ) (t : List (ℕ × ℕ)) :
    (evEnd (lift ((0, ℓ) :: t)) : ℚ) = (((0, ℓ) :: t).length : ℚ) - evEnd ((0, ℓ) :: t) := by
  have ht : ∀ t : List (ℕ × ℕ), (evEnd (tr 1 t) : ℚ) = t.length - evEnd t := by
    intro t
    induction t with
    | nil => simp [evEnd, tr]
    | cons c t ih =>
      have e : tr 1 (c :: t) = (c.1 + 1, c.2) :: tr 1 t := rfl
      rw [e]
      simp only [evEnd, List.countP_cons, List.length_cons] at ih ⊢
      push_cast
      rw [ih]
      have : c.1 + 1 + c.2 = c.1 + c.2 + 1 := by ring
      simp only [this]
      by_cases h : Even (c.1 + c.2)
      · have h' : ¬ Even (c.1 + c.2 + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
        simp [h, h'] <;> ring
      · have h' : Even (c.1 + c.2 + 1) := Odd.add_one (Nat.not_even_iff_odd.mp h)
        simp [h, h'] <;> ring
  have e1 : evEnd (lift ((0, ℓ) :: t)) = (if Even (ℓ + 1) then 1 else 0) + evEnd (tr 1 t) := by
    simp only [lift, evEnd, List.countP_cons, zero_add]
    split_ifs <;> simp_all [add_comm]
  rw [e1, evEnd_cons]
  push_cast
  rw [ht t]
  rcases Nat.even_or_odd ℓ with h | h
  · have h'' : ¬ Even (ℓ + 1) := Nat.not_even_iff_odd.mpr (Even.add_one h)
    simp [h, h''] <;> ring
  · have h' : ¬ Even ℓ := Nat.not_even_iff_odd.mpr h
    have h'' : Even (ℓ + 1) := Odd.add_one h
    simp [h', h''] <;> ring

noncomputable def Ee (n : ℕ) : ℚ := ∑ P ∈ E n, (evEnd P : ℚ)

lemma Ee_rec (n : ℕ) : Ee (n + 2) = (((n + 1) / 2 : ℕ) : ℚ) * (n + 1).factorial +
    (n : ℚ) * Ee (n + 1) + Nc (n + 1) := by
  unfold Ee Nc
  rw [sum_E]
  have h1 : ∀ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E (n + 1), (evEnd ((0, ℓ) :: Q) : ℚ) =
      (if Even ℓ then (1 : ℚ) else 0) * (n + 1).factorial + ∑ Q ∈ E (n + 1), (evEnd Q : ℚ) := by
    intro ℓ _
    simp only [evEnd_cons, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← card_E n]; ring
  have h2 : ∑ R ∈ E (n + 1), (evEnd (lift R) : ℚ) =
      ∑ R ∈ E (n + 1), (R.length : ℚ) - ∑ R ∈ E (n + 1), (evEnd R : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro R hR
    obtain ⟨ℓ, t, rfl, -⟩ := deco_head _ _ ((mem_E _ _).mp hR)
    rw [evEnd_lift]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_even, h2]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast; ring

/-- The second-order recurrence of the entry, for the even-ending columns. -/
lemma Ee_rec2 (n : ℕ) : Ee (n + 3) = (2 * (n : ℚ) + 3) * Ee (n + 2) - ((n : ℚ) + 2) * n * Ee (n + 1) +
    ((n + 1).factorial : ℚ) * ((n : ℚ) + 1 + (1 / 2) * (1 + (-1 : ℚ) ^ (n + 2)) * ((n : ℚ) + 2)) := by
  have h1 := Ee_rec (n + 1)
  have h2 := Ee_rec n
  have h3 := Nc_rec n
  have hp : (((n + 2) / 2 : ℕ) : ℚ) - (((n + 1) / 2 : ℕ) : ℚ) =
      (1 / 2) * (1 + (-1 : ℚ) ^ (n + 2)) := by
    rcases Nat.even_or_odd n with h | h
    · have e : (n + 2) / 2 = (n + 1) / 2 + 1 := by obtain ⟨k, hk⟩ := h; omega
      rw [e, pow_add, h.neg_one_pow]; push_cast; ring
    · have e : (n + 2) / 2 = (n + 1) / 2 := by obtain ⟨k, hk⟩ := h; omega
      rw [e, pow_add, h.neg_one_pow]; ring
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h1
  rw [Nat.factorial_succ (n + 1)] at h1
  push_cast at h1
  generalize (((n + 2) / 2 : ℕ) : ℚ) = q2 at h1 hp
  generalize (((n + 1) / 2 : ℕ) : ℚ) = q1 at h2 hp
  rw [← hp]
  linear_combination h1 + h3 - ((n : ℚ) + 2) * h2

lemma odd_eq (P : List (ℕ × ℕ)) :
    (P.countP (fun c => Odd (c.1 + c.2)) : ℚ) = P.length - evEnd P := by
  induction P with
  | nil => simp [evEnd]
  | cons c t ih =>
    simp only [evEnd, List.countP_cons, List.length_cons] at ih ⊢
    push_cast
    rw [ih]
    by_cases h : Even (c.1 + c.2)
    · have h' : ¬ Odd (c.1 + c.2) := Nat.not_odd_iff_even.mpr h
      simp [h, h'] <;> ring
    · have h' : Odd (c.1 + c.2) := Nat.not_even_iff_odd.mp h
      simp [h, h'] <;> ring

lemma a_eq (n : ℕ) : (a n : ℚ) = Nc n - Ee n := by
  rw [a, finsum_eq, Nat.cast_sum]
  unfold Nc Ee
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  exact odd_eq P

lemma O_rec2 (k : ℕ) : (a (k + 3) : ℚ) = (2 * (k : ℚ) + 3) * a (k + 2) - ((k : ℚ) + 2) * k * a (k + 1) +
    ((k + 1).factorial : ℚ) * (((k : ℚ) + 3) * (((k + 3) / 2 : ℕ) : ℚ) -
      ((k : ℚ) + 1) * (((k + 2) / 2 : ℕ) : ℚ) - 1) := by
  have hE := Ee_rec2 k
  have hN1 := Nc_rec (k + 1)
  have hN0 := Nc_rec k
  have hp : ((k : ℚ) + 3) * (((k + 3) / 2 : ℕ) : ℚ) - ((k : ℚ) + 1) * (((k + 2) / 2 : ℕ) : ℚ) - 1 =
      2 * (k : ℚ) + 3 - (1 / 2) * (1 + (-1 : ℚ) ^ (k + 2)) * ((k : ℚ) + 2) := by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [show (2 * j + 3) / 2 = j + 1 by omega, show (2 * j + 2) / 2 = j + 1 by omega,
        show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
      norm_num; ring
    · rw [show (2 * j + 1 + 3) / 2 = j + 2 by omega, show (2 * j + 1 + 2) / 2 = j + 1 by omega,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, pow_succ, pow_mul]
      norm_num; ring
  rw [hp, a_eq, a_eq, a_eq]
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl,
    Nat.factorial_succ (k + 1)] at hN1
  push_cast at hN1
  linear_combination hN1 - (k : ℚ) * hN0 - hE

/-- The sequence of the former edition, defined by the entry's recurrence. -/
def pa : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | (n + 3) => (2 * ((n : ℚ) + 3) - 3) * pa (n + 2) - ((n : ℚ) + 3 - 1) * ((n : ℚ) + 3 - 3) * pa (n + 1) +
      ((n + 1).factorial : ℚ) * (((n : ℚ) + 3) * (((n + 3) / 2 : ℕ) : ℚ) -
        ((n : ℚ) + 3 - 2) * (((n + 2) / 2 : ℕ) : ℚ) - 1)

/-- The former edition's first-order relation (proof by @caa1982, shortened by @VashaTS). -/
lemma step (m : ℕ) : pa (m+3) = ((m:ℚ)+3)*pa (m+2) + m.factorial *
    (if m%2=0 then ((m:ℚ)+2)^2*(2*m+1) else ((m:ℚ)+1)*(2*(m:ℚ)^2+9*m+11))/4 := by
  induction m with
  | zero => norm_num [pa,Nat.factorial]
  | succ m ih =>
    rw [pa,ih]
    simp only [Nat.factorial_succ,Nat.add_assoc,Nat.reduceAdd]
    obtain ⟨k,r,h,rfl⟩ : ∃ k r, r<2 ∧ m=r+2*k := ⟨m/2,m%2,by omega,by omega⟩
    have d (j : ℕ) : (r+2*k+j)/2 = k+(r+j)/2 := by omega
    simp only [d]
    split_ifs <;> interval_cases r <;> first | omega | push_cast; ring

set_option maxHeartbeats 1600000 in
/-- The former edition's theorem. -/
lemma pa_mathar : ∀ n : ℕ, 6 ≤ n →
    (1223 - 460 * (n : ℚ)) * pa n + (-5569 + 460 * (n : ℚ) + 460 * (n : ℚ) ^ 2) * pa (n - 1) +
        (1313 + 7853 * (n : ℚ) - 3826 * (n : ℚ) ^ 2 + 460 * (n : ℚ) ^ 3) * pa (n - 2) +
        (31726 - 31045 * (n : ℚ) + 5501 * (n : ℚ) ^ 2 + 1840 * (n : ℚ) ^ 3 - 460 * (n : ℚ) ^ 4) * pa (n - 3) +
        (558 - 51389 * (n : ℚ) + 45787 * (n : ℚ) ^ 2 - 13205 * (n : ℚ) ^ 3 + 1223 * (n : ℚ) ^ 4) * pa (n - 4) +
        (-213312 + 224000 * (n : ℚ) - 85636 * (n : ℚ) ^ 2 + 14150 * (n : ℚ) ^ 3 - 852 * (n : ℚ) ^ 4) * pa (n - 5) = 0 := by
  intro n hn
  by_cases h : n = 6
  · subst n
    norm_num [pa,Nat.factorial]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+7 := ⟨n-7,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [step (m+4),step (m+3),step (m+2),step (m+1),step m]
  simp only [Nat.factorial_succ]
  by_cases h : m%2 = 0 <;> simp (disch := omega) only [if_pos,if_neg] <;> push_cast <;> ring

lemma Nc_one : Nc 1 = 1 := by simp [Nc, E]

lemma a_pa : ∀ n : ℕ, (a (n + 1) : ℚ) = pa (n + 1)
  | 0 => by rw [a_eq, Nc_one]; simp [Ee, E, evEnd, pa]
  | 1 => by rw [a_eq, Ee_rec 0, Nc_rec 0, Nc_one]; simp [pa, Ee, E, evEnd]
  | k + 2 => by
    rw [O_rec2 k, a_pa (k + 1), a_pa k, pa]
    push_cast; ring

theorem core_result : type_of% @main := by
  refine ⟨by rw [a_pa 0]; simp [pa], by rw [a_pa 1]; simp [pa], ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show k + 3 - 1 = k + 2 from rfl, show k + 3 - 2 = k + 1 from rfl, a_pa (k + 2),
      a_pa (k + 1), a_pa k, pa]
    push_cast; ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := pa_mathar (k + 1) hn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    simp only [show j + 5 + 1 - 1 = j + 4 + 1 from rfl, show j + 5 + 1 - 2 = j + 3 + 1 from rfl,
      show j + 5 + 1 - 3 = j + 2 + 1 from rfl, show j + 5 + 1 - 4 = j + 1 + 1 from rfl,
      show j + 5 + 1 - 5 = j + 0 + 1 from rfl] at this ⊢
    rw [a_pa, a_pa, a_pa, a_pa, a_pa, a_pa]
    exact this

end OMA.P_oeis_a121752_c2

open OMA.P_oeis_a121752_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121752_c2.main := core_result
