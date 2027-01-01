import OMAStatements.S_arxiv_2610_05838_c2
import Mathlib

namespace W2610
open OMA.S_arxiv_2610_05838_c2 Set

lemma squeeze (U : Finset ℝ) : ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧
    ∀ u ∈ U, ∃ j : ℕ, j < U.card ∧ f u = j := by
  induction U using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, continuous_id, by simp⟩
  | insert a U ha ih =>
    have haU : a ∉ U := fun h => lt_irrefl _ (ha a h)
    obtain ⟨f, hf, hfc, hj⟩ := ih
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun x => x - a, fun x y h => by simpa using h, by fun_prop, by simp⟩
    obtain ⟨j0, hj0, hfj0⟩ := hj _ (U.max'_mem hne)
    have hlt : (j0 : ℝ) < f a := hfj0 ▸ hf (ha _ (U.max'_mem hne))
    set s : ℝ := 1 / (f a - j0) with hs
    have hs0 : 0 < s := by rw [hs]; exact one_div_pos.2 (by linarith)
    have hm : StrictMono (fun x : ℝ => min x j0 + max (x - j0) 0 * s) := by
      intro x y h
      show min x j0 + max (x - j0) 0 * s < min y j0 + max (y - j0) 0 * s
      have h2 := mul_lt_mul_of_pos_right h hs0
      rcases le_total x (j0 : ℝ) with hx | hx <;> rcases le_total y (j0 : ℝ) with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith
      · rw [min_eq_left hx, min_eq_right hy, max_eq_right (by linarith), max_eq_left (by linarith)]
        have h3 : 0 ≤ (y - j0) * s := mul_nonneg (by linarith) hs0.le
        rcases hx.eq_or_lt with h4 | h4
        · have : 0 < (y - j0) * s := mul_pos (by linarith) hs0
          linarith
        · linarith
      · linarith
      · rw [min_eq_right hx, min_eq_right hy, max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith
    refine ⟨fun x => min (f x) j0 + max (f x - j0) 0 * s, hm.comp hf, by fun_prop, ?_⟩
    intro u hu
    rw [Finset.card_insert_of_notMem haU]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨j0 + 1, by omega, ?_⟩
      show min (f u) j0 + max (f u - j0) 0 * s = _
      rw [min_eq_right hlt.le, max_eq_left (by linarith), hs, mul_one_div_cancel (by linarith)]
      push_cast; ring
    · obtain ⟨j, hjU, hfu⟩ := hj u hu
      refine ⟨j, by omega, ?_⟩
      have hle : f u ≤ j0 := hfj0 ▸ hf.monotone (U.le_max' u hu)
      show min (f u) j0 + max (f u - j0) 0 * s = _
      rw [min_eq_left hle, max_eq_right (by linarith), hfu]; ring

lemma image_uIcc' {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f) (a b : ℝ) :
    f '' uIcc a b = uIcc (f a) (f b) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_uIcc] at hx ⊢
    exact hx.imp (fun h => ⟨hf.monotone h.1, hf.monotone h.2⟩)
      (fun h => ⟨hf.monotone h.1, hf.monotone h.2⟩)
  · exact intermediate_value_uIcc hc.continuousOn

variable {f g : ℝ → ℝ}

def F (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.1, g p.2)

lemma F_inj (hf : StrictMono f) (hg : StrictMono g) : Function.Injective (F f g) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [F, Prod.mk.injEq] at h
  rw [hf.injective h.1, hg.injective h.2]

lemma F_seg (hf : StrictMono f) (hfc : Continuous f) (hg : StrictMono g) (hgc : Continuous g)
    (a b : ℝ × ℝ) (h : a.1 = b.1 ∨ a.2 = b.2) :
    F f g '' segment ℝ a b = segment ℝ (F f g a) (F f g b) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  rcases h with h | h <;> simp only at h <;> subst h
  · simp only [F]
    rw [← Prod.image_mk_segment_right, ← Prod.image_mk_segment_right, segment_eq_uIcc,
      segment_eq_uIcc, ← image_uIcc' hg hgc, image_image, image_image]
    rfl
  · simp only [F]
    rw [← Prod.image_mk_segment_left, ← Prod.image_mk_segment_left, segment_eq_uIcc,
      segment_eq_uIcc, ← image_uIcc' hf hfc, image_image, image_image]
    rfl

lemma transport (hf : StrictMono f) (hfc : Continuous f) (hg : StrictMono g) (hgc : Continuous g)
    {k n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n → ℕ}
    {c : (v : Fin n) → Fin (m v + 1) → ℝ × ℝ} (h : IsRep k G m c) :
    IsRep k G m (fun v i => F f g (c v i)) := by
  have hi := F_inj hf hg
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ v i, seg (fun i => F f g (c v i)) i = F f g '' seg (c v) i := fun v i =>
    (F_seg hf hfc hg hgc _ _ ((h1 v).2.2.2.1 i)).symm
  have hp : ∀ v, pts (fun i => F f g (c v i)) = F f g '' pts (c v) := fun v => by
    simp only [pts, hs, image_iUnion]
  have hn : ∀ v, inside (fun i => F f g (c v i)) = F f g '' inside (c v) := fun v => by
    simp only [inside, hp, image_sdiff hi, image_pair]
  refine ⟨fun v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h1 v
    refine ⟨a1, a2, fun i e => a3 i (hi e), fun i => ?_, fun i j hij p hpp => ?_⟩
    · exact (a4 i).imp (fun e => congrArg f e) (fun e => congrArg g e)
    · rw [hs, hs, ← image_inter hi] at hpp
      obtain ⟨q, hq, rfl⟩ := hpp
      obtain ⟨b1, b2⟩ := a5 i j hij q hq
      exact ⟨b1, congrArg _ b2⟩
  · rw [hn, hn]
    exact (disjoint_image_iff hi).2 (h2 u v huv)
  · rw [hp, hp, ← image_inter hi, image_nonempty]
    exact h3 u v huv

lemma small {k n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n → ℕ}
    {c : (v : Fin n) → Fin (m v + 1) → ℝ × ℝ} (h : IsRep k G m c) :
    ∃ m c, IsRep k G m c ∧
      ∀ v i, ∃ x y : ℕ, x < n * (k + 2) ∧ y < n * (k + 2) ∧ c v i = ((x : ℝ), (y : ℝ)) := by
  classical
  have key : ∀ π : ℝ × ℝ → ℝ, ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧
      ∀ v i, ∃ j : ℕ, j < n * (k + 2) ∧ f (π (c v i)) = j := by
    intro π
    obtain ⟨f, h1, h2, h3⟩ := squeeze
      (Finset.univ.image fun q : (v : Fin n) × Fin (m v + 1) => π (c q.1 q.2))
    refine ⟨f, h1, h2, fun v i => ?_⟩
    obtain ⟨j, hj, hj'⟩ := h3 (π (c v i)) (Finset.mem_image.2 ⟨⟨v, i⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨j, hj.trans_le (Finset.card_image_le.trans ?_), hj'⟩
    rw [Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc _ ≤ ∑ _v : Fin n, (k + 2) := Finset.sum_le_sum fun v _ => by
          have := (h.1 v).2.1; omega
      _ = _ := by simp
  obtain ⟨f, hf, hfc, h1⟩ := key Prod.fst
  obtain ⟨g, hg, hgc, h2⟩ := key Prod.snd
  refine ⟨m, _, transport hf hfc hg hgc h, fun v i => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h1 v i
  obtain ⟨y, hy, hy'⟩ := h2 v i
  exact ⟨x, y, hx, hy, by simp only [F, hx', hy']⟩

end W2610

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838_c2.main := by
  intro k n G
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨m, c, h, -⟩
    exact W2610.small h
  · rintro ⟨m, c, h, h'⟩
    refine ⟨m, c, h, fun v i => ?_⟩
    obtain ⟨x, y, -, -, e⟩ := h' v i
    exact ⟨x, y, by simpa using e⟩
  · rintro ⟨m, c, h, -⟩
    exact ⟨m, c, h⟩
  · rintro ⟨m, c, h⟩
    obtain ⟨m, c, h, h'⟩ := W2610.small h
    refine ⟨m, c, h, fun v i => ?_⟩
    obtain ⟨x, y, -, -, e⟩ := h' v i
    exact ⟨x, y, by simpa using e⟩
