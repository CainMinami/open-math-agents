import OMAStatements.S_mo_117370
import Mathlib
open OMA.S_mo_117370

/-!
Take a pair p of orders maximizing the endpoint distance and let alpha be the argument of its
endpoint; all headings lie in [0, S] with S the total turn, and so does alpha. Then take a pair q
maximizing the projection f = sum of len_i cos (heading_i - alpha). Since f q >= f p = |R p| and
|R q| >= f q, the pair q is also a maximizer of the distance. Exchanging two lengths that are in
the wrong order for the projection, or exchanging two adjacent turns at an ascent or at a later
descent of the turn sequence, would strictly increase f: one of the two exchanges moves a heading
strictly closer to alpha, because the two midpoints satisfy m_a < m_b (all turns are positive).
-/

open OMA.S_mo_117370 renaming heading → hd, orderedLength → ℓ, endpointSquared → E
open Real Finset Equiv
open Equiv renaming swap_apply_left → swL, swap_apply_right → swR, swap_apply_of_ne_of_ne → swN

theorem OMA.solution : type_of% @OMA.S_mo_117370.main := λ n turn hpos hsum ↦ by
  -- general facts
  have hE : ∀ (len : Fin (n + 1) → ℝ) (s : Fin n → ℝ),
      E len s =
        (∑ i, len i * cos (hd s i)) ^ 2 +
          (∑ i, len i * sin (hd s i)) ^ 2 := by
    intro len s
    rw [E, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    ring
  let D (s : Fin n → ℝ) (l : ℕ) := if h : l < n then s ⟨l, h⟩ else 0
  have hhead : ∀ (s : Fin n → ℝ) (m : ℕ) (hm : m < n + 1),
      hd s ⟨m, hm⟩ = ∑ l ∈ range m, D s l := by
    intro s m hm
    rw [hd]
    calc ∑ j ∈ univ.filter (λ j : Fin n => j.val < m), s j
        = ∑ j : Fin n, (if j.val < m then D s j.val else 0) := by
          rw [sum_filter]
          refine sum_congr rfl λ j _ ↦ ?_
          simp only [D, dif_pos j.isLt]
      _ = ∑ l ∈ range n, (if l < m then D s l else 0) :=
          Fin.sum_univ_eq_sum_range (λ l ↦ if l < m then D s l else 0) n
      _ = ∑ l ∈ range m, D s l := by
          rw [← sum_filter]
          congr 1
          ext l
          simp only [mem_filter, mem_range]
          omega
  have hrange : ∀ (T : Perm (Fin n)) (i : Fin (n + 1)),
      0 ≤ hd (turn ∘ T) i ∧
        hd (turn ∘ T) i ≤ ∑ j, turn j := by
    intro T i
    rw [hd]
    constructor
    · exact sum_nonneg λ j _ ↦ (hpos _).le
    · calc ∑ j ∈ univ.filter (λ j : Fin n => j.val < i.val), (turn ∘ T) j
          ≤ ∑ j, (turn ∘ T) j :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (λ j _ _ ↦ (hpos _).le)
        _ = ∑ j, turn j := sum_comp T turn
  have hS0 : 0 ≤ ∑ j, turn j := sum_nonneg λ j _ ↦ (hpos j).le
  have hlen : ∀ (L : Perm (Fin (n + 1))) i, 1 ≤ ℓ L i := by
    intro L i
    rw [ℓ]
    have := Nat.cast_nonneg (α := ℝ) (L i).val
    linarith
  -- the maximizer of the distance
  obtain ⟨p, hp⟩ := Finite.exists_max (λ p : Perm (Fin (n + 1)) × Perm (Fin n) =>
    E (ℓ p.1) (turn ∘ p.2))
  let X (q : Perm (Fin (n + 1)) × Perm (Fin n)) :=
      ∑ i, ℓ q.1 i *
        cos (hd (turn ∘ q.2) i)
  let Y (q : Perm (Fin (n + 1)) × Perm (Fin n)) :=
      ∑ i, ℓ q.1 i *
        sin (hd (turn ∘ q.2) i)
  have hEXY : ∀ q : Perm (Fin (n + 1)) × Perm (Fin n),
      E (ℓ q.1) (turn ∘ q.2) =
        X q ^ 2 + Y q ^ 2 := by
    intro q
    exact hE _ _
  have hX0 : 0 < X p := by
    have hterm : ∀ i, 0 ≤ ℓ p.1 i *
        cos (hd (turn ∘ p.2) i) := λ i ↦
      mul_nonneg (by linarith [hlen p.1 i])
        (cos_nonneg_of_mem_Icc ⟨by linarith [(hrange p.2 i).1, pi_pos],
          by linarith [(hrange p.2 i).2]⟩)
    have h0 : ℓ p.1 ⟨0, by omega⟩ *
        cos (hd (turn ∘ p.2) ⟨0, by omega⟩) ≤ X p := by
      unfold X
      exact single_le_sum (f := λ i ↦ ℓ p.1 i *
        cos (hd (turn ∘ p.2) i)) (λ i _ ↦ hterm i)
        (mem_univ _)
    rw [hhead, sum_range_zero, cos_zero, mul_one] at h0
    linarith [hlen p.1 ⟨0, by omega⟩]
  have hY0 : 0 ≤ Y p := by
    unfold Y
    exact sum_nonneg λ i _ ↦ mul_nonneg (by linarith [hlen p.1 i])
      (sin_nonneg_of_nonneg_of_le_pi (hrange p.2 i).1
        (by linarith [(hrange p.2 i).2, pi_pos]))
  let z : ℂ := ⟨X p, Y p⟩
  have hzre : z.re = X p := rfl
  have hzim : z.im = Y p := rfl
  have hz : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcr : cos z.arg * ‖z‖ = X p := by
    rw [Complex.cos_arg hz, hzre, div_mul_cancel₀ _ hr.ne']
  have hsr : sin z.arg * ‖z‖ = Y p := by
    rw [Complex.sin_arg, hzim, div_mul_cancel₀ _ hr.ne']
  have hnorm : ‖z‖ ^ 2 = X p ^ 2 + Y p ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hα0 : 0 ≤ z.arg := by
    rw [Complex.arg_nonneg_iff, hzim]
    exact hY0
  have hαpi : z.arg ≤ π / 2 := by
    rw [Complex.arg_le_pi_div_two_iff, hzre]
    exact Or.inl hX0.le
  have hαS : z.arg ≤ ∑ j, turn j := by
    by_contra hlt
    rw [not_le] at hlt
    have hsinneg : sin ((∑ j, turn j) - z.arg) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
    have key : sin (∑ j, turn j) * X p - cos (∑ j, turn j) * Y p =
        ∑ i, ℓ p.1 i *
          sin ((∑ j, turn j) - hd (turn ∘ p.2) i) := by
      unfold X Y
      rw [ mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl λ i _ ↦ ?_
      rw [sin_sub]
      ring
    have hnn : 0 ≤ ∑ i, ℓ p.1 i *
        sin ((∑ j, turn j) - hd (turn ∘ p.2) i) :=
      sum_nonneg λ i _ ↦ mul_nonneg (by linarith [hlen p.1 i])
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [(hrange p.2 i).2])
          (by linarith [(hrange p.2 i).1, pi_pos]))
    have hprod : sin ((∑ j, turn j) - z.arg) * ‖z‖ =
        sin (∑ j, turn j) * X p - cos (∑ j, turn j) * Y p := by
      rw [sin_sub, ← hcr, ← hsr]
      ring
    have := mul_neg_of_neg_of_pos hsinneg hr
    linarith
  -- the projection
  let f (q : Perm (Fin (n + 1)) × Perm (Fin n)) :=
      ∑ i, ℓ q.1 i *
        cos (hd (turn ∘ q.2) i - z.arg)
  have hfXY : ∀ q, f q = X q * cos z.arg + Y q * sin z.arg := by
    intro q
    unfold f X Y
    rw [ sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl λ i _ ↦ ?_
    rw [cos_sub]
    ring
  have hfp : f p = ‖z‖ := by
    have h1 : f p * ‖z‖ = ‖z‖ * ‖z‖ := by
      rw [hfXY]
      linear_combination X p * hcr + Y p * hsr - hnorm
    exact mul_right_cancel₀ hr.ne' h1
  obtain ⟨q, hq⟩ := Finite.exists_max f
  have hfq : ‖z‖ ≤ f q := hfp ▸ hq p
  have hEq : ∀ y : Perm (Fin (n + 1)) × Perm (Fin n),
      E (ℓ y.1) (turn ∘ y.2) ≤
        E (ℓ q.1) (turn ∘ q.2) := by
    intro y
    refine le_trans (hp y) ?_
    show E (ℓ p.1) (turn ∘ p.2) ≤ _
    rw [hEXY, hEXY]
    have hsc := sin_sq_add_cos_sq z.arg
    have e : (X q * cos z.arg + Y q * sin z.arg) ^ 2 +
        (X q * sin z.arg - Y q * cos z.arg) ^ 2 =
        (X q ^ 2 + Y q ^ 2) * (sin z.arg ^ 2 + cos z.arg ^ 2) := by
      ring
    rw [hsc, mul_one, ← hfXY] at e
    nlinarith [mul_self_le_mul_self hr.le hfq,
      sq_nonneg (X q * sin z.arg - Y q * cos z.arg)]
  have hcoslt : ∀ x y : ℝ, |x - z.arg| < |y - z.arg| →
      |y - z.arg| ≤ π → cos (y - z.arg) < cos (x - z.arg) := by
    intro x y h1 h2
    rw [← cos_abs (x - z.arg), ← cos_abs (y - z.arg)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h2 h1
  refine ⟨q.1, q.2, ?_, ⟨z.arg, ⟨hα0, hαS⟩, ?_⟩, λ L T ↦ hEq (L, T)⟩
  · -- the turns decrease then increase
    intro i j k hij hjk
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨hji, hjk'⟩ := hcon
    have hDv : ∀ x : Fin n, D (turn ∘ q.2) x.val = (turn ∘ q.2) x := by
      intro x
      simp only [D, dif_pos x.isLt]
    have hDpos : ∀ m, m < n → 0 < D (turn ∘ q.2) m := by
      intro m hm
      simp only [D, dif_pos hm]
      exact hpos _
    have hDnn : ∀ m, 0 ≤ D (turn ∘ q.2) m := by
      intro m
      unfold D
      split_ifs
      · exact (hpos _).le
      · exact le_rfl
    have hasc : ∀ (g : ℕ → ℝ) (x y : ℕ), x ≤ y → g x < g y →
        ∃ a, x ≤ a ∧ a < y ∧ g a < g (a + 1) := by
      intro g x y hxy
      induction y, hxy using Nat.le_induction with
      | base => simp
      | succ y hy ih =>
        intro h
        by_cases t : g y < g (y + 1)
        · exact ⟨y, hy, by omega, t⟩
        obtain ⟨a, ha, hb, hc⟩ := ih (lt_of_lt_of_le h (le_of_not_gt t))
        exact ⟨a, ha, by omega, hc⟩
    obtain ⟨a, ha1, ha2, ha3⟩ := hasc (D (turn ∘ q.2)) i.val j.val (le_of_lt hij)
      (by rw [hDv, hDv]; exact hji)
    obtain ⟨b, hb1, hb2, hb3⟩ := hasc (λ m ↦ -D (turn ∘ q.2) m) j.val k.val (le_of_lt hjk)
      (by simp only [hDv]; linarith)
    simp only [neg_lt_neg_iff] at hb3
    have hkn := k.isLt
    have hjn := j.isLt
    obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ m, H m = ∑ l ∈ range m, D (turn ∘ q.2) l :=
      ⟨_, λ _ ↦ rfl⟩
    have hHsucc : ∀ m, H (m + 1) = H m + D (turn ∘ q.2) m := by
      intro m
      rw [hH, hH, sum_range_succ]
    have hHmono : ∀ x y, x ≤ y → H x ≤ H y := by
      intro x y hxy
      rw [hH, hH]
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hxy)
        (λ l _ _ ↦ hDnn l)
    have hHb : ∀ m (hm : m < n + 1), 0 ≤ H m ∧ H m ≤ ∑ j, turn j := by
      intro m hm
      rw [hH, ← hhead (turn ∘ q.2) m hm]
      exact hrange q.2 ⟨m, hm⟩
    have hHswap : ∀ c (hc : c + 1 < n) m,
        ∑ l ∈ range m,
          D (turn ∘ ((swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) l =
          H m + if m = c + 1 then D (turn ∘ q.2) (c + 1) - D (turn ∘ q.2) c else 0 := by
      intro c hc m
      have hv1 : D (turn ∘ ((swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) c =
          D (turn ∘ q.2) (c + 1) := by
        unfold D
        rw [ dif_pos (by omega : c < n), dif_pos hc]
        simp only [Function.comp_apply, trans_apply, swL]
      have hv2 : D (turn ∘ ((swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2))
          (c + 1) = D (turn ∘ q.2) c := by
        unfold D
        rw [ dif_pos (by omega : c < n), dif_pos hc]
        simp only [Function.comp_apply, trans_apply, swR]
      have hv3 : ∀ l, l ≠ c → l ≠ c + 1 →
          D (turn ∘ ((swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) l =
            D (turn ∘ q.2) l := by
        intro l h1 h2
        unfold D
        by_cases hl : l < n
        · rw [dif_pos hl, dif_pos hl]
          have hne1 : (⟨l, hl⟩ : Fin n) ≠ ⟨c, by omega⟩ := λ h ↦ h1 (congrArg Fin.val h)
          have hne2 : (⟨l, hl⟩ : Fin n) ≠ ⟨c + 1, hc⟩ := λ h ↦ h2 (congrArg Fin.val h)
          simp only [Function.comp_apply, trans_apply]
          rw [swN hne1 hne2]
        · rw [dif_neg hl, dif_neg hl]
      induction m with
      | zero =>
        rw [sum_range_zero, hH, sum_range_zero,
          if_neg (show ¬ (0 = c + 1) by omega), add_zero]
      | succ m ih =>
        rw [sum_range_succ, ih, hHsucc]
        by_cases h1 : m = c
        · rw [h1, hv1, if_neg (show ¬ (c = c + 1) by omega), if_pos rfl]
          ring
        · by_cases h2 : m = c + 1
          · rw [h2, hv2, if_pos rfl, if_neg (show ¬ (c + 1 + 1 = c + 1) by omega)]
            ring
          · rw [hv3 m h1 h2, if_neg h2, if_neg (show ¬ (m + 1 = c + 1) by omega)]
            ring
    have hswapf : ∀ c (hc : c + 1 < n),
        f (q.1, (swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2) - f q =
          ℓ q.1 ⟨c + 1, by omega⟩ *
            (cos (H c + D (turn ∘ q.2) (c + 1) - z.arg) -
              cos (H c + D (turn ∘ q.2) c - z.arg)) := by
      intro c hc
      unfold f
      rw [ ← sum_sub_distrib,
        Fintype.sum_eq_single (⟨c + 1, by omega⟩ : Fin (n + 1))]
      · rw [hhead, hhead, hHswap c hc, if_pos rfl, ← hH, hHsucc]
        rw [show H c + D (turn ∘ q.2) c + (D (turn ∘ q.2) (c + 1) - D (turn ∘ q.2) c) -
          z.arg = H c + D (turn ∘ q.2) (c + 1) - z.arg by ring]
        ring
      · intro x hx
        obtain ⟨m, hm⟩ := x
        have hne : m ≠ c + 1 := λ h ↦ hx (Fin.ext h)
        rw [hhead, hhead, hHswap c hc, if_neg hne, ← hH, add_zero, sub_self]
    have hab : a + 1 ≤ b := by omega
    have hmid : H a + (D (turn ∘ q.2) a + D (turn ∘ q.2) (a + 1)) / 2 <
        H b + (D (turn ∘ q.2) b + D (turn ∘ q.2) (b + 1)) / 2 := by
      have hDa := hDpos a (by omega)
      have hDb1 := hDnn (b + 1)
      rcases (show b = a + 1 ∨ a + 2 ≤ b by omega) with h | h
      · rw [h, hHsucc]
        linarith [hDpos (a + 1 + 1) (by omega)]
      · have h3 := hHmono (a + 1 + 1) b (by omega)
        rw [hHsucc, hHsucc] at h3
        linarith [hDnn b, hDnn (a + 1)]
    -- Swapping either pair cannot move its intermediate heading closer to the maximizing angle.
    have bound (c : ℕ) (hc : c + 1 < n) :
        |H c + D (turn ∘ q.2) c - z.arg| ≤
        |H c + D (turn ∘ q.2) (c + 1) - z.arg| := by
      obtain ⟨lo, hi⟩ := hHb (c + 1) (by omega)
      rw [hHsucc] at lo hi
      by_contra! h
      have he := hcoslt _ _ h (by rw [abs_le]; constructor <;> linarith [pi_pos])
      have e := hswapf c hc
      have hm := hq (q.1, (swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)
      exact (sub_nonpos.mpr hm).not_gt (e.symm ▸
        mul_pos (lt_of_lt_of_le one_pos (hlen q.1 ⟨c + 1, by omega⟩)) (sub_pos.2 he))
    have u := bound a (by omega)
    have v := bound b (by omega)
    simp only [abs_eq_max_neg, max_le_iff, le_max_iff] at u v
    rcases u with h | h <;> rcases v with g | g <;> linarith [h.2, g.1]
  · -- the lengths are ordered by projection
    intro i j hc
    by_contra hl
    rw [not_le] at hl
    have hij : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hc
    have hdiff : f ((swap i j).trans q.1, q.2) - f q =
        (ℓ q.1 i - ℓ q.1 j) *
          (cos (hd (turn ∘ q.2) j - z.arg) -
            cos (hd (turn ∘ q.2) i - z.arg)) := by
      unfold f
      rw [ ← sum_sub_distrib, Fintype.sum_eq_add i j hij]
      · simp only [ℓ, trans_apply, swL,
          swR]
        ring
      · intro x hx
        simp only [ℓ, trans_apply,
          swN hx.1 hx.2, sub_self]
    have hqq := hq ((swap i j).trans q.1, q.2)
    have := mul_pos (sub_pos.2 hl) (sub_pos.2 hc)
    linarith
