import OMAStatements.S_mo_279527_c2

/-!
The candidate-set adversary follows the idea of Oh, Procaccia and Suksompong,
Fairly Allocating Many Goods with Few Queries. The upper bound is inspired by
the scaling method in arXiv:2608.16109. Here only the removable sets need
to be halved, and all four piles are nonempty from the start.
-/
open OMA.S_mo_279527_c2 Finset
namespace Coins
variable {n q : ℕ} {P : Weights n → Prop}

noncomputable def two (x y : Fin n) : Weights n :=
  fun z => (if z = x then 1 else 0) + (if z = y then 1 else 0)

lemma eval (x y : Fin n) (s : Finset (Fin n)) :
    mass (two x y) s = (if x ∈ s then 1 else 0) + (if y ∈ s then 1 else 0) := by
  simp [mass, two, sum_add_distrib]

lemma lower (h : Can q P) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P (two x y)) : s.card ≤ 4 * 2^q := by
  induction h generalizing s with
  | @done q P f part ok =>
    choose g hg hu using fun x => show ∃ i, x ∈ f i ∧ ∀ j, x ∈ f j → j = i from part.2 x
    suffices s.card ≤ 4 by
      exact this.trans (by simpa using Nat.mul_le_mul_left 4 (show 1 ≤ 2^q from Nat.one_le_pow q 2 (by decide)))
    by_contra! h
    obtain ⟨x, hx, y, hy, ne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (t := univ) (f := g) (s := s) (by simpa using h) (fun _ _ => mem_univ _)
    obtain ⟨a, ha⟩ := exists_ne (g x)
    have ax : x ∉ f a := fun m => ha (hu x a m)
    have ay : y ∉ f a := fun m => ha ((hu y a m).trans he.symm)
    obtain ⟨c, _, hc⟩ := ok _ (hs x hx y hy ne) a (g x)
    have my : y ∈ f (g x) := he.symm ▸ hg y
    rw [eval, eval] at hc
    simp only [mem_erase, hg x, my, and_true, if_neg ax, if_neg ay] at hc
    split_ifs at hc <;> norm_num at hc; grind
  | @ask q P t next ih =>
    have h₁ := ih 2 (s.filter (· ∈ t)) (by
      intro x hx y hy ne
      simp only [mem_filter] at hx hy
      exact ⟨hs x hx.1 y hy.1 ne, by norm_num [eval, hx.2, hy.2]⟩)
    have h₂ := ih 0 (s.filter (· ∉ t)) (by
      intro x hx y hy ne
      simp only [mem_filter] at hx hy
      exact ⟨hs x hx.1 y hy.1 ne, by simp [eval, hx.2, hy.2]⟩)
    have := card_filter_add_card_filter_not (s := s) (· ∈ t)
    rw [pow_succ]
    omega

lemma monoMass {w : Weights n} (hw : ∀ x, 0 ≤ w x)
    {s t : Finset (Fin n)} (h : s ⊆ t) : mass w s ≤ mass w t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)

def Good (P : Weights n → Prop) (f : Piles n) (B : Fin 4 → ℕ) : Prop :=
  Partition f ∧ ∀ i, ∃ s ⊆ f i, s.card ≤ B i ∧
    ∀ w, P w → ∀ j, mass w (f i \ s) ≤ mass w (f j)

def move (f : Piles n) (i a : Fin 4) (t : Finset (Fin n)) : Piles n :=
  fun j => if j = i then f i \ t else if j = a then f a ∪ t else f j

lemma partitionMove {f : Piles n} (hf : Partition f) {i a : Fin 4} (ne : a ≠ i)
    {t : Finset (Fin n)} (ht : t ⊆ f i) (hr : (f i \ t).Nonempty) :
    Partition (move f i a t) := by
  constructor
  · intro j
    unfold move
    split
    · exact hr
    split
    · exact (hf.1 a).mono subset_union_left
    exact hf.1 j
  intro x
  obtain ⟨b,hb,hu⟩ := hf.2 x
  by_cases hx : x ∈ t
  · have hi := hu i (ht hx)
    refine ⟨a, by simp [move, ne, hx], ?_⟩
    intro j hj
    simp only [move, mem_ite, mem_sdiff, mem_union] at hj
    grind
  · have e : ∀ j, x ∈ move f i a t j ↔ x ∈ f j := by
      intro j
      unfold move
      split_ifs <;> simp_all only [mem_sdiff, mem_union, not_false_eq_true, and_true,
        or_false]
    exact ⟨b, (e b).mpr hb, fun j hj => hu j ((e j).mp hj)⟩

lemma learn (f : Piles n) (t : Finset (Fin n))
    (cont : ∀ (Q : Weights n → Prop), (∀ w, Q w → P w) →
      ∀ a : Fin 4, (∀ w, Q w → ∀ j, mass w (f a) ≤ mass w (f j)) →
      ((∀ w, Q w → mass w t ≤ mass w (f a)) ∨
       (∀ w, Q w → mass w (f a) < mass w t)) → Can q Q) :
    Can (q+5) P := by
  refine Can.ask (f 0) fun x => Can.ask (f 1) fun y => Can.ask (f 2) fun z =>
    Can.ask (f 3) fun u => Can.ask t fun v => ?_
  let r : Fin 4 → ℝ := ![x,y,z,u]
  obtain ⟨a,_,ha⟩ := exists_min_image univ r univ_nonempty
  have eqs (w : Weights n) (h : (((P w ∧ mass w (f 0) = x) ∧ mass w (f 1) = y) ∧
      mass w (f 2) = z) ∧ mass w (f 3) = u) (j : Fin 4) : mass w (f j) = r j := by
    fin_cases j
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  refine cont _ (fun w h => h.1.1.1.1.1) a (fun w h j => ?_) ?_
  · rw [eqs w h.1 a, eqs w h.1 j]
    exact ha j (mem_univ j)
  rcases le_or_gt v (r a) with hv|hv
  · exact Or.inl fun w h => by rw [h.2, eqs w h.1 a]; exact hv
  · exact Or.inr fun w h => by rw [h.2, eqs w h.1 a]; exact hv

/- Halve a removable set. If the remainder is too heavy, move the
removed half to a lightest pile. The old minimum remains a lower bound. -/
lemma shrink {f : Piles n} {B D : Fin 4 → ℕ} {m : ℕ}
    (hp : ∀ w, P w → ∀ x, 0 ≤ w x) (h : Good P f B)
    (i : Fin 4) (hi : B i ≤ m * 2) (hd : ∀ j, m ≤ D j)
    (hb : ∀ j, j ≠ i → B j ≤ D j)
    (cont : ∀ (Q : Weights n → Prop) (g : Piles n),
      (∀ w, Q w → ∀ x, 0 ≤ w x) → Good Q g D → Can q Q) :
    Can (q+5) P := by
  obtain ⟨s, hs, cs, small⟩ := h.2 i
  obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
  have ti := ht.trans hs
  have tm : t.card ≤ m := by omega
  apply learn f (f i \ t)
  intro Q sub a least test
  have pos := fun w hw => hp w (sub w hw)
  rcases test with good | heavy
  · refine cont Q f pos ⟨h.1, ?_⟩
    intro j
    by_cases ji : j = i
    · subst j
      exact ⟨t, ti, tm.trans (hd i), fun w hw b => (good w hw).trans (least w hw b)⟩
    obtain ⟨u, hu, cu, su⟩ := h.2 j
    exact ⟨u, hu, cu.trans (hb j ji), fun w hw => su w (sub w hw)⟩
  by_cases ex : ∃ w, Q w
  case neg => exact Can.done f h.1 fun w hw => False.elim (ex ⟨w, hw⟩)
  obtain ⟨w₀,hw₀⟩ := ex
  have big := heavy w₀ hw₀
  have ne : a ≠ i := by
    intro e
    rw [e] at big
    exact big.not_ge (monoMass (pos w₀ hw₀) sdiff_subset)
  have hr : (f i \ t).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at big
    exact big.not_ge (monoMass (pos w₀ hw₀) (empty_subset _))
  let g := move f i a t
  have gi : g i = f i \ t := by simp [g, move]
  have ga : g a = f a ∪ t := by simp [g, move, ne]
  have floor' (w) (hw : Q w) (b) : mass w (f a) ≤ mass w (g b) := by
    by_cases bi : b = i
    · rw [bi, gi]
      exact (heavy w hw).le
    by_cases ba : b = a
    · rw [ba, ga]
      exact monoMass (pos w hw) subset_union_left
    simpa [g, move, bi, ba] using least w hw b
  refine cont Q g pos ⟨partitionMove h.1 ne ti hr, ?_⟩
  intro j
  by_cases ji : j = i
  · subst j
    rw [gi]
    refine ⟨s \ t, sdiff_subset_sdiff hs (Subset.refl _), ?_, ?_⟩
    · rw [card_sdiff_of_subset ht]
      have := hd i
      omega
    intro w hw b
    exact (monoMass (pos w hw) (show (f i \ t) \ (s \ t) ⊆ f i \ s by
      intro x; simp only [mem_sdiff]; tauto)).trans
        ((small w (sub w hw) a).trans (floor' w hw b))
  by_cases ja : j = a
  · subst j
    rw [ga]
    refine ⟨t, subset_union_right, tm.trans (hd a), fun w hw b => ?_⟩
    exact (monoMass (pos w hw) (show (f a ∪ t) \ t ⊆ f a by
      intro x; simp only [mem_sdiff, mem_union]; tauto)).trans (floor' w hw b)
  obtain ⟨u, hu, cu, su⟩ := h.2 j
  rw [show g j = f j by simp [g, move, ji, ja]]
  exact ⟨u, hu, cu.trans (hb j ji), fun w hw b =>
    (su w (sub w hw) a).trans (floor' w hw b)⟩

lemma roundFour {m : ℕ} (d : ℕ) (hd : d ≤ 4) (f : Piles n)
    (hp : ∀ w, P w → ∀ x, 0 ≤ w x)
    (h : Good P f (fun j => if j.val < d then m * 2 else m))
    (cont : ∀ (Q : Weights n → Prop) (g : Piles n),
      (∀ w, Q w → ∀ x, 0 ≤ w x) → Good Q g (fun _ => m) → Can q Q) :
    Can (q + 5*d) P := by
  induction d generalizing P f with
  | zero => exact cont P f hp (by simpa using h)
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine shrink (m := m) (D := fun j => if j.val < d then m * 2 else m)
      hp h ⟨d, by omega⟩ (by simp) ?_ ?_ ?_
    · intro j
      split <;> omega
    · intro j hj
      have : j.val ≠ d := fun e => hj (Fin.ext e)
      split_ifs <;> omega
    · intro Q g hQ hg
      exact ih (by omega) g hQ hg

lemma upper (k : ℕ) (f : Piles n) (hp : ∀ w, P w → ∀ x, 0 ≤ w x)
    (h : Good P f (fun _ => 2^k)) : Can (20*k) P := by
  induction k generalizing P f with
  | zero =>
    refine Can.done f h.1 ?_
    intro w hw a b
    obtain ⟨s, hs, cs, small⟩ := h.2 b
    have one : s.card ≤ 1 := by simpa using cs
    obtain ⟨c,hc,cover⟩ : ∃ c ∈ f b, ∀ x ∈ s, x = c := by
      by_cases he : s.Nonempty
      · obtain ⟨c,hc⟩ := he
        exact ⟨c, hs hc, fun x hx => card_le_one.mp one x hx c hc⟩
      obtain ⟨c,hc⟩ := h.1.1 b
      exact ⟨c,hc, fun x hx => False.elim (he ⟨x,hx⟩)⟩
    refine ⟨c, hc, le_trans (monoMass (hp w hw) ?_) (small w hw a)⟩
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨hx, fun hxs => ne (cover x hxs)⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    refine roundFour (q := 20*k) (m := 2^k) 4 le_rfl f hp ?_ ?_
    · simpa [pow_succ, Fin.isLt] using h
    · intro Q g hQ hg
      exact ih g hQ hg

end Coins

theorem OMA.solution : type_of% @OMA.S_mo_279527_c2.main := by
  intro n hn k lo hi
  constructor
  · let idx : Fin n → Fin 4 := fun x => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
    let f : Piles n := fun j => univ.filter (fun x => idx x = j)
    apply Coins.upper (k+1) f (fun _ h => h)
    constructor
    · constructor
      · intro j
        refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩⟩
        exact Nat.mod_eq_of_lt j.isLt
      intro x
      exact ⟨idx x, mem_filter.mpr ⟨mem_univ _, rfl⟩,
        fun j hj => (mem_filter.mp hj).2.symm⟩
    intro i
    refine ⟨f i, Subset.rfl, ?_, ?_⟩
    · exact (card_le_univ _).trans (by simpa using hi.le)
    intro w hw j
    rw [sdiff_self]
    exact Coins.monoMass hw (empty_subset _)
  intro q h
  have b := Coins.lower h univ (by
    intro x _ y _ _ z
    unfold Coins.two
    split_ifs <;> norm_num)
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [pow_add, Nat.mul_comm]
  exact lo.trans (by simpa using b)
