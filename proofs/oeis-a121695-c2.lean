import OMAStatements.S_oeis_a121695_c2
import Mathlib

/-!
Proof for A121695 on deco polyominoes.

Plan. Every deco polyomino of height n + 2 is obtained exactly once either by putting a first
column of l cells (1 <= l <= n + 1) in front of a deco polyomino of height n + 1 (when the second
column starts in row 0), or by adding one cell at the bottom of the first column of a deco
polyomino of height n + 1 and moving its other columns up by one row (when the second column, if
any, starts higher). The Finset `E n` lists them along this decomposition (`mem_E`, `sum_E`), so
there are n! of them (`card_E`). For the first columns of even length this gives
Ev(n + 2) + Ev(n + 1) = (n + 1)! (floor((n + 1)/2) + 1) (`Ev_rec`); the odd ones number
n! - Ev(n). The former edition's sequence n! - pa(n), with pa given by the recurrence of A121696,
is therefore the count, and the former edition's proof of Mathar's recurrence (by
@landvaluetaxfan, shortened by @jacksundaynature) is reused for it.
-/

namespace OMA.P_oeis_a121695_c2

open OMA.S_oeis_a121695_c2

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

/-- The sequence of the former edition, defined by the entry's recurrence. -/
def pa : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => pa (n + 1) + ((n : ℤ) + 3) * (n + 1).factorial * ↑((n + 2) / 2)

/-- The former edition's relation (proof by @ivillar, shortened by @jacksundaynature). -/
lemma pa_T (m : ℕ) : pa (m+2) + pa (m+1) = (m+1).factorial * (((m+1)/2 : ℕ) + 1) := by
  induction m with
  | zero => simp [pa]
  | succ m ih =>
    have e : (((m+1)/2 : ℕ) : ℤ) + ((m+2)/2 : ℕ) = m+1 := by omega
    rw [pa]
    simp [Nat.factorial_succ, Nat.add_assoc] at e ih ⊢
    grind

/-- The former edition's sequence. -/
def pb (n : ℕ) : ℤ := (n.factorial : ℤ) - pa n

/-- The former edition's theorem, Mathar's recurrence for `pb` (proof by @landvaluetaxfan,
shortened by @jacksundaynature). -/
lemma pb_mathar : ∀ n : ℕ, 5 ≤ n →
    pb n + pb (n - 1) - (n : ℤ) * ((n : ℤ) - 2) * pb (n - 2) -
      (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * pb (n - 3) -
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * pb (n - 4) = 0 := by
  have S (i : ℕ) : pa (2*i+1) + pa (2*i+2) = (2*i).factorial * ((2*i+1)*(i+1)) := by
    induction i with
    | zero => simp [pa]
    | succ i ih =>
      simp [pa, mul_add, add_assoc, Nat.factorial_succ, show ∀ c, (2*i+c)/2 = i+c/2 by omega] at ih ⊢
      linear_combination ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp [pb, pa, add_assoc, Nat.factorial_succ, show ∀ c, (2*i+c)/2 = i+c/2 by omega]
  · linear_combination (8*i^2+26*i+20:ℤ) * S i
  · linear_combination (8*i^2+34*i+35:ℤ) * S i

lemma ev_pa : ∀ n : ℕ, 1 ≤ n → Ev n = ((pa n : ℤ) : ℚ)
  | 0, h => by omega
  | 1, _ => by simp [Ev, E, col1, pa]
  | m + 2, _ => by
    have ih := ev_pa (m + 1) (by omega)
    have h1 := Ev_rec m
    have h2 := pa_T m
    generalize (m + 1) / 2 = q at h1 h2
    have h3 := congrArg (fun z : ℤ => (z : ℚ)) h2
    push_cast at h3 ih ⊢
    linarith

lemma a_eq (m : ℕ) : (a (m + 1) : ℚ) = (((m + 1).factorial : ℕ) : ℚ) - Ev (m + 1) := by
  rw [a, ncard_eq (m + 1) (fun P => Odd ((P.head?.map Prod.snd).getD 0)), Finset.card_filter,
    Nat.cast_sum]
  · rw [← card_E m, Finset.card_eq_sum_ones, Nat.cast_sum]
    unfold Ev
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : Even ((P.head?.map Prod.snd).getD 0)
    · have h' : ¬ Odd ((P.head?.map Prod.snd).getD 0) := Nat.not_odd_iff_even.mpr h
      simp only [col1, h, h', if_true, if_false]; norm_num
    · have h' : Odd ((P.head?.map Prod.snd).getD 0) := Nat.not_even_iff_odd.mp h
      simp only [col1, h, h', if_true, if_false]; norm_num

lemma a_pb (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = pb n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply @Int.cast_injective ℚ
  have := a_eq m
  rw [ev_pa (m + 1) hn] at this
  simp only [pb]; push_cast at this ⊢; linarith

theorem core_result : type_of% @main := by
  have h1 := a_pb 1 (le_refl _)
  have h2 := a_pb 2 (by omega)
  have h1' : a 1 = 1 := by simp [pb, pa] at h1; exact_mod_cast h1
  have h2' : a 2 = 1 := by simp [pb, pa, Nat.factorial] at h2; exact_mod_cast h2
  refine ⟨h1', h2', ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show k + 3 - 2 = k + 1 from rfl, a_pb _ (by omega), a_pb _ (by omega)]
    simp only [pb, pa]
    have e : (k + 2) / 2 + (k + 3) / 2 = k + 2 := by omega
    generalize (k + 2) / 2 = q at e ⊢
    generalize (k + 3) / 2 = r at e ⊢
    have e' : (q : ℤ) + r = k + 2 := by exact_mod_cast e
    rw [show (k + 3).factorial = (k + 3) * ((k + 2) * (k + 1).factorial) from by
      simp only [Nat.factorial_succ]]
    push_cast
    linear_combination (-(((k : ℤ) + 3) * (k + 1).factorial)) * e'
  · intro n hn
    have := pb_mathar n hn
    rw [a_pb n (by omega), a_pb (n - 1) (by omega), a_pb (n - 2) (by omega),
      a_pb (n - 3) (by omega), a_pb (n - 4) (by omega)]
    exact this

end OMA.P_oeis_a121695_c2

open OMA.P_oeis_a121695_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121695_c2.main := core_result
