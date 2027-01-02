import OMAStatements.S_oeis_a007808_c2
import Mathlib

/-!
Proof for A007808 on directed column-convex polyominoes.

Credit: completing edition by @pankajarm (former edition by @Volkopat).

Plan. `Low n P` says that `P` is a directed column-convex polyomino (nonempty) all of whose
columns meet only diagonals up to the n-th. Such a polyomino with at least two columns and
height at most n + 1 is obtained exactly once either by putting a first column of l cells
(1 <= l <= n + 1) in front of a nonempty polyomino of height at most n (when the second column
starts in row 0), or by adding one cell at the bottom of the first column of a polyomino of height
at most n with at least two columns and moving its other columns up by one row (when the second
column starts higher). The Finsets `S n` (one column) and `M n` (at least two columns) list them
(`mem_S`, `mem_M`), so their number f(n) satisfies f(0) = 0 and f(n + 1) = (n + 2) f(n) + 1
(`card_M`, `f_succ`). The count of height exactly n + 1 is f(n + 1) - f(n) (`count_succ`), and
the empty polyomino alone has height 0 (`count_zero`). From this the count satisfies the
recurrence of the name (`rec_a`) and equals the former edition's recursive sequence `pa`
(`pa_eq`); the former edition's proof of Plouffe's conjectures for `pa`, kept below word for word
up to the renaming, then gives them for the count.
-/

namespace P808
open OMA.S_oeis_a007808_c2

/-- Shift all columns up by `b` rows. -/
def tr (b : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map (fun c => (c.1 + b, c.2))

/-- Add a cell at the bottom of the first column and shift the other columns up by one row. -/
def lift : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: t => (c.1, c.2 + 1) :: tr 1 t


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

lemma diagTops_cons (i : ℕ) (c : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    diagTops i (c :: t) = (i + c.1 + c.2) :: diagTops (i + 1) t := rfl

lemma tops_pos : ∀ (i : ℕ) (P : List (ℕ × ℕ)), (∀ c ∈ P, 1 ≤ c.2) → ∀ h ∈ diagTops i P, 1 ≤ h
  | _, [], _ => by simp [diagTops]
  | i, c :: t, hP => by
    intro h hh
    rw [diagTops_cons] at hh
    rcases List.mem_cons.mp hh with rfl | hh
    · have := hP c (by simp); omega
    · exact tops_pos (i + 1) t (fun c hc => hP c (by simp [hc])) h hh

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

/-- `Low n P`: `P` is a directed column-convex polyomino whose columns meet only diagonals up to
the `n`-th. -/
def Low (n : ℕ) (P : List (ℕ × ℕ)) : Prop := IsDCC P ∧ ∀ h ∈ diagTops 0 P, h ≤ n

lemma low_cons (m ℓ : ℕ) (d : ℕ × ℕ) (t : List (ℕ × ℕ)) (hd : d.1 = 0) (hℓ : 1 ≤ ℓ) :
    Low (m + 1) ((0, ℓ) :: d :: t) ↔ ℓ ≤ m + 1 ∧ Low m (d :: t) := by
  unfold Low IsDCC
  rw [diagTops_cons, diagTops_succ]
  simp only [Linked, List.head?_cons, Option.map_some, List.mem_cons, forall_eq_or_imp, hd,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨-, ⟨-, h2, h3⟩, ⟨-, -⟩, h5⟩, h6, h8⟩
    exact ⟨by omega, ⟨trivial, ⟨h2, h3⟩, h5⟩, fun x hx => by have := h8 x hx; omega⟩
  · rintro ⟨h1, ⟨-, ⟨h2, h3⟩, h5⟩, h8⟩
    exact ⟨⟨trivial, ⟨hℓ, h2, h3⟩, ⟨le_refl _, by omega⟩, h5⟩, by omega,
      fun x hx => by have := h8 x hx; omega⟩

lemma diagTops_lift (P : List (ℕ × ℕ)) :
    diagTops 0 (lift P) = (diagTops 0 P).map (· + 1) := by
  cases P with
  | nil => simp [lift, diagTops]
  | cons c t =>
    simp only [lift, diagTops_cons, diagTops_tr, List.map_cons]
    rw [diagTops_succ]; simp only [List.map_map]; congr 1

lemma length_lift (P : List (ℕ × ℕ)) : (lift P).length = P.length := by
  cases P with
  | nil => rfl
  | cons c t => simp [lift, tr]

/-- Adding a cell at the bottom of the first column. -/
lemma low_lift (m ℓ : ℕ) (t : List (ℕ × ℕ)) (hℓ : 1 ≤ ℓ) :
    Low (m + 1) (lift ((0, ℓ) :: t)) ↔ Low m ((0, ℓ) :: t) := by
  unfold Low IsDCC
  rw [diagTops_lift]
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
  have ht : (∀ h ∈ (diagTops 0 ((0, ℓ) :: t)).map (· + 1), h ≤ m + 1) ↔
      ∀ h ∈ diagTops 0 ((0, ℓ) :: t), h ≤ m := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      add_le_add_iff_right]
  rw [hl, hlen, hh, hh', ht]

lemma dcc_head (P : List (ℕ × ℕ)) (h : IsDCC P) : ∃ ℓ t, P = (0, ℓ) :: t ∧ 1 ≤ ℓ := by
  obtain ⟨h1, h2, -⟩ := h
  match P, h1, h2 with
  | [], h1, _ => simp at h1
  | c :: t, h1, h2 =>
    have hc0 : c.1 = 0 := by simpa using h1
    refine ⟨c.2, t, ?_, h2 c (by simp)⟩
    obtain ⟨c1, c2⟩ := c
    simp only at hc0; subst hc0; rfl

lemma low_zero (P : List (ℕ × ℕ)) : ¬ Low 0 P := by
  rintro ⟨hP, h⟩
  obtain ⟨ℓ, t, rfl, hℓ⟩ := dcc_head P hP
  have := h (0 + 0 + ℓ) (by rw [diagTops_cons]; simp)
  omega

lemma low_single (n ℓ : ℕ) : Low n [(0, ℓ)] ↔ 1 ≤ ℓ ∧ ℓ ≤ n := by
  unfold Low IsDCC
  simp [diagTops, Linked]

lemma low_mono {m n : ℕ} (h : m ≤ n) (P : List (ℕ × ℕ)) : Low m P → Low n P :=
  fun ⟨h1, h2⟩ => ⟨h1, fun x hx => le_trans (h2 x hx) h⟩

/-- The one-column polyominoes of height at most `n`. -/
def S (n : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.Icc 1 n).image (fun ℓ => [(0, ℓ)])

/-- The polyominoes with at least two columns and of height at most `n`, listed by the
first-column decomposition. -/
def M : ℕ → Finset (List (ℕ × ℕ))
  | 0 => ∅
  | n + 1 => ((Finset.Icc 1 (n + 1)) ×ˢ (S n ∪ M n)).image (fun p => (0, p.1) :: p.2) ∪
      (M n).image lift

lemma mem_S (n : ℕ) (P : List (ℕ × ℕ)) : P ∈ S n ↔ Low n P ∧ P.length = 1 := by
  unfold S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    rw [Finset.mem_Icc] at hℓ
    exact ⟨(low_single n ℓ).mpr hℓ, rfl⟩
  · rintro ⟨hP, hl⟩
    obtain ⟨ℓ, t, rfl, hℓ⟩ := dcc_head P hP.1
    have ht : t = [] := by simpa using hl
    subst ht
    exact ⟨ℓ, Finset.mem_Icc.mpr ((low_single n ℓ).mp hP), rfl⟩

lemma low_len (n : ℕ) (P : List (ℕ × ℕ)) (h : Low n P) : 1 ≤ P.length := by
  obtain ⟨ℓ, t, rfl, -⟩ := dcc_head P h.1
  simp

lemma mem_M : ∀ (n : ℕ) (P : List (ℕ × ℕ)), P ∈ M n ↔ Low n P ∧ 2 ≤ P.length
  | 0, P => by simp [M, low_zero]
  | n + 1, P => by
    have hF : ∀ Q : List (ℕ × ℕ), Q ∈ S n ∪ M n ↔ Low n Q := by
      intro Q
      rw [Finset.mem_union, mem_S, mem_M n]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        have := low_len n Q h
        by_cases hq : Q.length = 1
        · exact Or.inl ⟨h, hq⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [M, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_product, Finset.mem_Icc, hF, mem_M n, Prod.exists]
    constructor
    · rintro (⟨ℓ, Q, ⟨⟨h1, h2⟩, hQ⟩, rfl⟩ | ⟨R, ⟨hR, hRl⟩, rfl⟩)
      · obtain ⟨ℓ', t, rfl, hℓ'⟩ := dcc_head Q hQ.1
        refine ⟨(low_cons n ℓ (0, ℓ') t rfl h1).mpr ⟨h2, hQ⟩, by simp⟩
      · obtain ⟨ℓ', t, rfl, hℓ'⟩ := dcc_head R hR.1
        exact ⟨(low_lift n ℓ' t hℓ').mpr hR, by rw [length_lift]; exact hRl⟩
    · rintro ⟨hP, hl⟩
      obtain ⟨c2, t, rfl, hc⟩ := dcc_head P hP.1
      match t, hP, hl with
      | d :: t, hP, _ =>
        have h3 := hP.1.2.2
        simp only [Linked] at h3
        obtain ⟨⟨-, hdl⟩, h3'⟩ := h3
        by_cases hd : d.1 = 0
        · left
          have := (low_cons n c2 d t hd hc).mp hP
          exact ⟨c2, d :: t, ⟨⟨hc, this.1⟩, this.2⟩, rfl⟩
        · right
          have hmono := linked_mono d t h3'
          have hl : lift ((0, c2 - 1) :: (d :: t).map (fun e => (e.1 - 1, e.2))) =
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
          refine ⟨(0, c2 - 1) :: (d :: t).map (fun e => (e.1 - 1, e.2)), ⟨?_, by simp⟩, hl⟩
          rw [← low_lift n (c2 - 1) _ (by simp at hdl; omega), hl]
          exact hP

lemma mem_F (n : ℕ) (P : List (ℕ × ℕ)) : P ∈ S n ∪ M n ↔ Low n P := by
  rw [Finset.mem_union, mem_S, mem_M n]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    have := low_len n P h
    by_cases hq : P.length = 1
    · exact Or.inl ⟨h, hq⟩
    · exact Or.inr ⟨h, by omega⟩

lemma card_S (n : ℕ) : (S n).card = n := by
  unfold S
  rw [Finset.card_image_of_injective, Nat.card_Icc, Nat.add_sub_cancel]
  intro x y h
  simpa using h

lemma disj_SM (n : ℕ) : Disjoint (S n) (M n) := by
  rw [Finset.disjoint_left]
  intro P h1 h2
  have := ((mem_S n P).mp h1).2
  have := ((mem_M n P).mp h2).2
  omega

lemma card_M (n : ℕ) : (M (n + 1)).card = (n + 1) * (n + (M n).card) + (M n).card := by
  rw [M, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_product,
    Finset.card_image_of_injective, Finset.card_union_of_disjoint (disj_SM n), card_S,
    Nat.card_Icc, Nat.add_sub_cancel]
  · exact lift_inj
  · intro x y h
    simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_product] at hx hx'
    obtain ⟨⟨ℓ, Q⟩, ⟨-, hQ⟩, rfl⟩ := hx
    obtain ⟨R, hR, hRe⟩ := hx'
    have hR' := (mem_M n R).mp hR
    obtain ⟨ℓ', t', rfl, -⟩ := dcc_head _ hR'.1.1
    obtain ⟨ℓ'', t'', rfl, -⟩ := dcc_head _ ((mem_F n Q).mp hQ).1
    simp only [lift, tr, List.cons.injEq] at hRe
    obtain ⟨-, h2⟩ := hRe
    match t', h2 with
    | [], h2 => simp at h2
    | e :: _, h2 =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2
      omega

/-- The number of nonempty polyominoes of height at most `n`. -/
def f (n : ℕ) : ℕ := (S n ∪ M n).card

lemma f_eq (n : ℕ) : f n = n + (M n).card := by
  rw [f, Finset.card_union_of_disjoint (disj_SM n), card_S]

lemma f_zero : f 0 = 0 := by simp [f_eq, M]

lemma f_succ (n : ℕ) : f (n + 1) = (n + 2) * f n + 1 := by
  rw [f_eq, f_eq, card_M]; ring

lemma dh_le (l : List ℕ) (n : ℕ) : l.foldr max 0 ≤ n ↔ ∀ h ∈ l, h ≤ n := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

lemma count_zero : a 0 = 1 := by
  have : {P : List (ℕ × ℕ) | (P = [] ∨ IsDCC P) ∧ dheight P = 0} = {[]} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · exfalso
        apply low_zero P
        refine ⟨h, (dh_le _ 0).mp (le_of_eq h2)⟩
    · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
  rw [a, this, Set.ncard_singleton]

lemma count_succ (n : ℕ) : (a (n + 1) : ℤ) = f (n + 1) - f n := by
  have hsub : S n ∪ M n ⊆ S (n + 1) ∪ M (n + 1) := by
    intro P hP
    rw [mem_F] at hP ⊢
    exact low_mono (by omega) P hP
  have : {P : List (ℕ × ℕ) | (P = [] ∨ IsDCC P) ∧ dheight P = n + 1} =
      ↑((S (n + 1) ∪ M (n + 1)) \ (S n ∪ M n)) := by
    ext P
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_F]
    unfold Low
    have e1 := dh_le (diagTops 0 P) (n + 1)
    have e2 := dh_le (diagTops 0 P) n
    unfold dheight
    constructor
    · rintro ⟨h | h, h2⟩
      · subst h; simp [diagTops] at h2
      · exact ⟨⟨h, e1.mp (le_of_eq h2)⟩, fun ⟨_, h3⟩ => by have := e2.mpr h3; omega⟩
    · rintro ⟨⟨h, h2⟩, h3⟩
      refine ⟨Or.inr h, ?_⟩
      have := e1.mpr h2
      have : ¬ (diagTops 0 P).foldr max 0 ≤ n := fun h4 => h3 ⟨h, e2.mp h4⟩
      omega
  rw [a, this, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub]
  unfold f
  have := Finset.card_le_card hsub
  push_cast [this]
  ring

/-- The former edition's recursive definition of A007808. -/
def pa : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + 2) * pa (k + 1) + ∑ j : Fin (k + 1), pa (j.val + 1)
termination_by n => n
decreasing_by
  · omega
  · have := j.isLt; omega

lemma pa_f : ∀ k : ℕ, (pa (k + 1) : ℤ) = f (k + 1) - f k ∧
    ∑ j ∈ Finset.range (k + 1), (pa (j + 1) : ℤ) = f (k + 1)
  | 0 => by simp [pa, f_succ, f_zero]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := pa_f k
    have hf1 := f_succ k
    have hf2 := f_succ (k + 1)
    have hp : (pa (k + 2) : ℤ) = f (k + 2) - f (k + 1) := by
      rw [pa, Fin.sum_univ_eq_sum_range (fun j => pa (j + 1))]
      push_cast
      rw [h2, h1, hf2]
      push_cast [hf1]
      ring
    refine ⟨hp, ?_⟩
    rw [Finset.sum_range_succ, h2, hp]
    ring

lemma pa_eq (n : ℕ) : pa n = a n := by
  cases n with
  | zero => rw [count_zero, pa]
  | succ k =>
    have h := (pa_f k).1
    rw [← count_succ] at h
    exact_mod_cast h

lemma sum_a (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, (a j : ℤ) = f k := by
  induction k with
  | zero => simp [f_zero]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, count_succ]
    ring

lemma rec_a (k : ℕ) : a (k + 1) = (k + 1) * a k + ∑ j ∈ Finset.Icc 1 k, a j := by
  have h : (a (k + 1) : ℤ) = (k + 1) * a k + ∑ j ∈ Finset.Icc 1 k, (a j : ℤ) := by
    rw [sum_a, count_succ]
    cases k with
    | zero => simp [count_zero, f_succ, f_zero]
    | succ k =>
      rw [count_succ]
      have hf1 := f_succ k
      have hf2 := f_succ (k + 1)
      push_cast [hf1, hf2]
      ring
  exact_mod_cast h

/-! ### The former edition's proof of Plouffe's conjectures, for `pa`

The rest of this namespace is the former edition's proof (by @Volkopat, site PR 24437, shortened by
@matheusjunior, PR 135424, and @Pierren393, PR 234413, as merged on main), with `a007808` renamed `pa`. -/

/-! ### Exact closed-form formula `a(n) / n! = n * (∑_{k=0}^n 1/k! - 2) + 1/n!` for `n ≥ 1` -/

noncomputable def partialExp (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)

lemma partialExp_succ (n : ℕ) :
    partialExp (n + 1) = partialExp n + 1 / ((n + 1).factorial : ℝ) := by
  unfold partialExp
  rw [Finset.sum_range_succ]

lemma pa_closed_form :
    ∀ n : ℕ, 1 ≤ n →
      (pa n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 := by
  have hboth : ∀ n : ℕ, 1 ≤ n →
      (pa n : ℝ) = (n.factorial : ℝ) * (n : ℝ) * (partialExp n - 2) + 1 ∧
      (∑ j ∈ Finset.range n, (pa (j + 1) : ℝ)) =
        ((n + 1).factorial : ℝ) * (partialExp n - 2) + 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => norm_num [pa, partialExp, Finset.sum_range_succ]
      | succ m =>
        obtain ⟨iha, ihs⟩ := ih (by omega)
        have ha_new : (pa (m + 2) : ℝ) =
            ((m + 2).factorial : ℝ) * ((m + 2 : ℕ) : ℝ) * (partialExp (m + 2) - 2) + 1 := by
          rw [pa, Fin.sum_univ_eq_sum_range (fun j => pa (j + 1))]
          push_cast
          rw [iha, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 1)]
          push_cast
          field_simp
          ring
        refine ⟨ha_new, ?_⟩
        rw [Finset.sum_range_succ, ha_new, ihs, partialExp_succ (m + 1), Nat.factorial_succ (m + 2),
          Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
        ring
  exact fun n hn => (hboth n hn).1

/-! ### Part 1: `round(n! * n * (e - 2)) = a(n)` for `n ≥ 1`, from the standard two-sided bounds
`1/(n+1)! ≤ e - partialExp n ≤ (n+2)/((n+1)! (n+1))`. -/

lemma round_formula (n : ℕ) (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) * (n : ℝ) * (Real.exp 1 - 2)) = (pa n : ℤ) := by
  have h1 := Real.sum_le_exp_of_nonneg zero_le_one (n + 2)
  have h2 := Real.exp_bound' zero_le_one le_rfl n.succ_pos
  simp only [one_pow, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ] at h1 h2
  rw [round_eq, Int.floor_eq_iff]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [pa_closed_form n hn, partialExp] at *
  field_simp at h1 h2
  constructor <;> nlinarith [Real.exp_pos 1, Nat.factorial_pos n]


open Finset

lemma shift (n : ℕ) :
    ∑ k ∈ range (n+1), (k : ℝ) / k.factorial = partialExp n - 1 / n.factorial := by
  rw [sum_range_succ',partialExp,sum_range_succ]
  simp only [Nat.cast_zero,zero_div,add_zero,add_sub_cancel_right]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

open Finset in
/-- The former edition's proof of the exponential generating function (the e.g.f. part of its
`OMA.solution`, with `a007808` renamed `pa`). -/
lemma egf (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (pa n : ℝ) / (n.factorial : ℝ) * x ^ n)
      (1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2) := by
  have h : ‖x‖ < 1 := by simpa using hx
  have ne : 1-x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne'
  have e : HasSum (fun k : ℕ => x^k / (k.factorial:ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℝ) x
  have q : HasSum (fun k : ℕ => ((k:ℝ)+1)*x^k) (1/(1-x)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 h
  have t := hasSum_sum_range_mul_of_summable_norm e.summable.norm q.summable.norm
  rw [e.tsum_eq,q.tsum_eq] at t
  -- The numerator simplifies to exp(x)-2x, so only one Cauchy product is needed.
  rw [show 1 + (-(x^2+1)*Real.exp (-x)+1)*Real.exp x/(-1+x)^2 =
      Real.exp x*(1/(1-x)^2)-2*(x/(1-x)^2) by
    rw [Real.exp_neg,show (-1+x)^2=(1-x)^2 by ring]
    field_simp;ring]
  refine (t.sub ((hasSum_coe_mul_geometric_of_norm_lt_one h).mul_left 2)).congr_fun fun n => ?_
  have a : (pa n:ℝ) = n.factorial*(n:ℝ)*(partialExp n-2)+1 := by
    cases n with
    | zero => simp [pa]
    | succ n => exact pa_closed_form _ (by omega)
  have c : (∑ k ∈ range (n+1), x^k/(k.factorial:ℝ)*((((n-k:ℕ):ℝ)+1)*x^(n-k))) =
      ((n+1:ℝ)*partialExp n-(partialExp n-1/n.factorial))*x^n := by
    rw [← shift,partialExp,mul_sum,← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.cast_sub hk',show x^n=x^k*x^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk']]
    ring
  rw [c,a]
  field_simp
  ring

end P808

open P808 OMA.S_oeis_a007808_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007808_c2.main := by
  refine ⟨count_zero, ?_, rec_a, ?_, ?_⟩
  · rw [← pa_eq, pa]
  · intro n hn
    rw [← pa_eq]
    exact round_formula n hn
  · intro x hx
    simp only [← pa_eq]
    exact egf x hx
