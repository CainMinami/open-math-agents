import OMAStatements.S_arxiv_1903_08984
import Mathlib

-- Propositions 3.1 and 3.2 of arXiv:1903.08984 for the system C_{n,n+1} on ZMod n, n odd.
-- Transversal number: a transversal with at most n points cannot contain p or q (pigeonhole on
-- the rows, the columns or the diagonals), so it is a set of n grid points meeting every column
-- and every diagonal once; summing coordinates shows the second coordinates add up to twice the
-- sum of the group, which is 0, while meeting all rows forces that sum to be a nonzero element.
-- 2-packing number: at most two lines through p, two through q, and the sumset of the columns and
-- diagonals used excludes rows; Cauchy-Davenport bounds that sumset from below.

namespace OMA.Proof_arxiv_1903_08984

open OMA.S_arxiv_1903_08984 Finset
open scoped Pointwise

variable {n : ℕ} {a b g g' : ZMod n} {c : Bool}

theorem L_inl : (Sum.inl (a, b) : Pt n) ∈ lineL n g ↔ b = g := by simp [lineL]

theorem L_inr : (Sum.inr c : Pt n) ∈ lineL n g ↔ False := by simp [lineL]

theorem P_inl : (Sum.inl (a, b) : Pt n) ∈ lineP n g ↔ a = g ∧ b ≠ 0 := by simp [lineP, and_comm]

theorem P_inr : (Sum.inr c : Pt n) ∈ lineP n g ↔ c = false := by simp [lineP]

theorem Q_inl : (Sum.inl (a, b) : Pt n) ∈ lineQ n g ↔ b = a + g ∧ b ≠ 0 := by
  simp [lineQ]; grind

theorem Q_inr : (Sum.inr c : Pt n) ∈ lineQ n g ↔ c = true := by simp [lineQ]

theorem L_ne_P (g a : ZMod n) : lineL n g ≠ lineP n a := fun h => L_inr.1 (h ▸ P_inr.2 rfl)

theorem L_ne_Q (g a : ZMod n) : lineL n g ≠ lineQ n a := fun h => L_inr.1 (h ▸ Q_inr.2 rfl)

theorem P_ne_Q (g a : ZMod n) : lineP n g ≠ lineQ n a := fun h =>
  nomatch P_inr.1 (h ▸ Q_inr.2 rfl : .inr true ∈ lineP n g)

theorem L_inj : Function.Injective (lineL n) := fun _ _ h =>
  L_inl.1 (h ▸ L_inl.2 rfl : .inl (0, _) ∈ lineL n _)

theorem P_inj (h1 : (1 : ZMod n) ≠ 0) : Function.Injective (lineP n) := fun _ _ h =>
  (P_inl.1 (h ▸ P_inl.2 ⟨rfl, h1⟩ : .inl (_, 1) ∈ lineP n _)).1

theorem Q_inj (h1 : (1 : ZMod n) ≠ 0) : Function.Injective (lineQ n) := fun g g' h => by
  have := (Q_inl.1 (h ▸ Q_inl.2 ⟨by ring, h1⟩ : .inl (1 - g, 1) ∈ lineQ n g')).1
  linear_combination this

/-- The linear system property. -/
theorem part_linear (n : ℕ) :
    (∀ l ∈ lines n, l ⊆ points n) ∧
      ∀ l ∈ lines n, ∀ l' ∈ lines n, l ≠ l' → ∀ x ∈ l ∩ l', ∀ y ∈ l ∩ l', x = y := by
  constructor
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) x hx h b rfl
    exacts [L_inl.1 hx ▸ hg, (P_inl.1 hx).2, (Q_inl.1 hx).2]
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩) l' (⟨g', hg', rfl⟩ | ⟨g', rfl⟩ | ⟨g', rfl⟩)
      hne (⟨a, b⟩ | c) ⟨hx, hx'⟩ (⟨a', b'⟩ | c') ⟨hy, hy'⟩ <;>
    simp only [L_inl, L_inr, P_inl, P_inr, Q_inl, Q_inr] at hx hx' hy hy' <;>
    grind

/-- A transversal with n + 1 points. -/
theorem part_tau_le (n : ℕ) (h3 : 3 ≤ n) :
    ∃ T : Finset (Pt n), IsTransversal n T ∧ T.card = n + 1 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨((univ.erase (0 : ZMod n)).image (Prod.mk 0)).disjSum univ, ⟨?_, ?_⟩, ?_⟩
  · rintro x hx h g rfl
    simp at hx
    exact hx.1
  · rintro l (⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩)
    exacts [⟨.inl (0, g), by simpa, 0, rfl⟩, ⟨.inr false, by simp, .inl rfl⟩,
      ⟨.inr true, by simp, .inl rfl⟩]
  · simp [card_image_of_injective _ (Prod.mk_right_injective (0 : ZMod n))]; omega

theorem sum_cover {α} {U : Finset α} {t : Finset (ZMod n)} (f : α → ZMod n)
    (h : ∀ b ∈ t, ∃ y ∈ U, f y = b) (hU : U.card ≤ t.card) : ∑ y ∈ U, f y = ∑ b ∈ t, b := by
  have e : t = U.image f :=
    eq_of_subset_of_card_le (fun b hb => mem_image.2 (h b hb)) (card_image_le.trans hU)
  rw [e, sum_image (card_image_iff.1 (card_image_le.antisymm (e ▸ hU)))]

/-- No transversal has at most n points. -/
theorem part_tau_ge (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (T : Finset (Pt n))
    (hT : IsTransversal n T) : n + 1 ≤ T.card := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hTp, hT⟩ := hT
  by_contra! hlt
  rw [← card_toLeft_add_card_toRight] at hlt
  set U := T.toLeft
  have hU0 : ∀ y ∈ U, y.2 ≠ 0 := fun y hy => hTp (mem_toLeft.1 hy) _ _ rfl
  have ha : ∀ g : ZMod n, g ≠ 0 → ∃ y ∈ U, y.2 = g := fun g hg => by
    obtain ⟨y | c, h, hx⟩ := hT _ (.inl ⟨g, hg, rfl⟩)
    exacts [⟨y, mem_toLeft.2 h, L_inl.1 hx⟩, (L_inr.1 hx).elim]
  have hb : .inr false ∉ T → ∀ a : ZMod n, ∃ y ∈ U, y.1 = a := fun hp a => by
    obtain ⟨y | c, h, hx⟩ := hT _ (.inr (.inl ⟨a, rfl⟩))
    exacts [⟨y, mem_toLeft.2 h, (P_inl.1 hx).1⟩, (hp (P_inr.1 hx ▸ h)).elim]
  have hc : .inr true ∉ T → ∀ c : ZMod n, ∃ y ∈ U, y.2 - y.1 = c := fun hq c => by
    obtain ⟨y | c', h, hx⟩ := hT _ (.inr (.inr ⟨c, rfl⟩))
    exacts [⟨y, mem_toLeft.2 h, by rw [(Q_inl.1 hx).1, add_sub_cancel_left]⟩,
      (hq (Q_inr.1 hx ▸ h)).elim]
  have surj1 (hp : .inr false ∉ T) : n ≤ U.card := by
    simpa using card_le_card_of_surjOn (s := U) (t := univ) Prod.fst fun a _ => hb hp a
  have surj2 (hq : .inr true ∉ T) : n ≤ U.card := by
    simpa using card_le_card_of_surjOn (s := U) (t := univ) (fun y => y.2 - y.1) fun a _ => hc hq a
  have surj0 : n - 1 ≤ U.card := by
    simpa using card_le_card_of_surjOn (s := U) (t := univ.erase 0) Prod.snd
      fun g hg => ha g (mem_erase.1 hg).1
  by_cases hp : .inr false ∈ T <;> by_cases hq : .inr true ∈ T
  · have : 1 < T.toRight.card :=
      one_lt_card.2 ⟨_, mem_toRight.2 hp, _, mem_toRight.2 hq, nofun⟩
    omega
  · have : 0 < T.toRight.card := card_pos.2 ⟨_, mem_toRight.2 hp⟩
    have := surj2 hq
    omega
  · have : 0 < T.toRight.card := card_pos.2 ⟨_, mem_toRight.2 hq⟩
    have := surj1 hp
    omega
  · have := surj1 hp
    have sum1 := sum_cover (t := univ) Prod.fst (fun a _ => hb hp a) (by simp; omega)
    have sum2 := sum_cover (U := U) (t := univ) (fun y => y.2 - y.1) (fun a _ => hc hq a) (by simp; omega)
    obtain ⟨y1, hy1, y2, hy2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := U)
      (t := univ.erase 0) (f := Prod.snd) (by simp; omega) fun y hy => by simpa using hU0 y hy
    have sum3 := sum_cover (U := U.erase y1) (t := univ.erase 0) Prod.snd (fun g hg => by
        obtain ⟨y, hy, rfl⟩ := ha g (mem_erase.1 hg).1
        obtain rfl | h := eq_or_ne y y1
        exacts [⟨y2, mem_erase.2 ⟨hne.symm, hy2⟩, heq.symm⟩, ⟨y, mem_erase.2 ⟨h, hy⟩, rfl⟩])
      (by simp [card_erase_of_mem hy1]; omega)
    have hS : ∑ a : ZMod n, a = 0 := sum_involution (fun a _ => -a) (fun a _ => add_neg_cancel a)
      (fun _ _ h => (ZMod.ne_neg_self hn h).symm) (fun _ _ => mem_univ _) fun a _ => neg_neg a
    have sum4 := add_sum_erase U Prod.snd hy1
    rw [sum_sub_distrib, sum1] at sum2
    rw [sum3, sum_erase (f := fun x => x) univ rfl] at sum4
    exact (hU0 y1 hy1 (by linear_combination sum4 + sum2 + hS)).elim

/-- A 2-packing with n + 1 lines. -/
theorem part_nu_ge (n : ℕ) (h3 : 3 ≤ n) :
    ∃ R : Finset (Set (Pt n)), IsTwoPacking n R ∧ R.card = n + 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  refine ⟨((univ.erase 0).disjSum {0, 1}).image (Sum.elim (lineL n) (lineP n)), ⟨?_, ?_⟩, ?_⟩
  · rw [coe_image]
    rintro _ ⟨g | a, h, rfl⟩
    exacts [.inl ⟨g, by simpa using h, rfl⟩, .inr (.inl ⟨a, rfl⟩)]
  · intro a ha b hb c hc hab hac hbc x ⟨hxa, hxb, hxc⟩
    obtain ⟨u, v, key⟩ : ∃ u v, ∀ l ∈ ((univ.erase 0).disjSum {0, 1}).image
        (Sum.elim (lineL n) (lineP n)), x ∈ l → l = u ∨ l = v := by
      obtain ⟨b, d⟩ | c := x
      · refine ⟨lineL n d, lineP n b, fun l hl hx => ?_⟩
        obtain ⟨g | a, -, rfl⟩ := mem_image.1 hl
        exacts [.inl (by rw [L_inl.1 hx]; rfl), .inr (by rw [(P_inl.1 hx).1]; rfl)]
      · refine ⟨lineP n 0, lineP n 1, fun l hl hx => ?_⟩
        obtain ⟨g | a, h, rfl⟩ := mem_image.1 hl
        · exact (L_inr.1 hx).elim
        · simp at h
          obtain rfl | rfl := h <;> simp
    have := key a ha hxa
    have := key b hb hxb
    have := key c hc hxc
    grind
  · rw [card_image_of_injective _ (L_inj.sumElim (P_inj h10) L_ne_P), card_disjSum,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_pair h10.symm]
    omega

/-- No 2-packing has more than n + 1 lines. -/
theorem part_nu_le (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (R : Finset (Set (Pt n)))
    (hR : IsTwoPacking n R) : R.card ≤ n + 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  obtain ⟨hRl, hR⟩ := hR
  let A : Finset (ZMod n) := univ.filter (fun g => g ≠ 0 ∧ lineL n g ∈ R)
  let P : Finset (ZMod n) := univ.filter (lineP n · ∈ R)
  let Q : Finset (ZMod n) := univ.filter (lineQ n · ∈ R)
  have hsub : R ⊆ (A.disjSum (P.disjSum Q)).image
      (Sum.elim (lineL n) (Sum.elim (lineP n) (lineQ n))) := by
    intro l hl
    rcases hRl hl with ⟨g, hg, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
    exacts [mem_image.2 ⟨.inl g, by simp [A, *], rfl⟩,
      mem_image.2 ⟨.inr (.inl g), by simp [P, *], rfl⟩,
      mem_image.2 ⟨.inr (.inr g), by simp [Q, *], rfl⟩]
  have hcard : R.card ≤ A.card + (P.card + Q.card) := by
    simpa using (card_le_card hsub).trans card_image_le
  -- at most two lines of R through each of p and q
  have two : ∀ f : ZMod n → Set (Pt n), f.Injective → ∀ x, (∀ g, x ∈ f g) →
      (univ.filter (f · ∈ R)).card ≤ 2 := by
    intro f hf x hx
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h
    simp at ha hb hc
    exact hR _ ha _ hb _ hc (hf.ne hab) (hf.ne hac) (hf.ne hbc) x ⟨hx a, hx b, hx c⟩
  have hP2 : P.card ≤ 2 := two _ (P_inj h10) (.inr false) fun _ => .inl rfl
  have hQ2 : Q.card ≤ 2 := two _ (Q_inj h10) (.inr true) fun _ => .inl rfl
  -- a column a and a diagonal c exclude the row a + c
  have hd : Disjoint A (insert 0 (P + Q)) := by
    refine disjoint_left.2 fun k hk h => ?_
    simp [A] at hk
    obtain rfl | h := mem_insert.1 h
    · exact hk.1 rfl
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.1 h
    simp [P, Q] at ha hc
    exact hR _ hk.2 _ ha _ hc (L_ne_P _ _) (L_ne_Q _ _) (P_ne_Q _ _)
      (.inl (a, a + c)) ⟨L_inl.2 rfl, P_inl.2 ⟨rfl, hk.1⟩, Q_inl.2 ⟨rfl, hk.1⟩⟩
  have hsize := card_le_univ (A ∪ insert 0 (P + Q))
  rw [card_union_of_disjoint hd, ZMod.card] at hsize
  have := card_pos.2 (insert_nonempty 0 (P + Q))
  have := card_le_card (subset_insert 0 (P + Q))
  by_cases h : P.card = 0 ∨ Q.card = 0
  · omega
  rw [not_or] at h
  have hCD := cauchy_davenport_minOrder_add (card_ne_zero.1 h.1) (card_ne_zero.1 h.2)
  rw [ZMod.minOrder (by omega) (by omega)] at hCD
  simp only [min_le_iff, Nat.cast_le] at hCD
  have : 3 ≤ n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le.lt_of_ne
    (mt (fun h => n.minFac_eq_two_iff.1 h.symm) hn.not_two_dvd_nat)
  omega

end OMA.Proof_arxiv_1903_08984

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08984.main := fun n hn h3 =>
  ⟨OMA.Proof_arxiv_1903_08984.part_linear n,
    ⟨OMA.Proof_arxiv_1903_08984.part_tau_le n h3, fun _ ⟨T, hT, h⟩ =>
      h ▸ OMA.Proof_arxiv_1903_08984.part_tau_ge n hn h3 T hT⟩,
    OMA.Proof_arxiv_1903_08984.part_nu_ge n h3, fun _ ⟨R, hR, h⟩ =>
      h ▸ OMA.Proof_arxiv_1903_08984.part_nu_le n hn h3 R hR⟩
