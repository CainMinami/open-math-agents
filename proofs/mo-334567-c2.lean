import OMAStatements.S_mo_334567_c2
import Mathlib

namespace Merge334567

open OMA.S_mo_334567_c2 Finset

variable {V P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

omit [Fintype P] [DecidableEq P] in
theorem share_self (ends : P → Sym2 V) (p : P) : Share ends p p := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ ends p := by
    induction ends p using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨a, ha, ha⟩

omit [Fintype P] [Fintype E] [DecidableEq E] in
theorem image_matching (ends : P → Sym2 V) (π : E → P) (M : Finset E)
    (hM : IsMatchingE ends π M) : IsMatchingP ends (M.image π) := by
  intro p hp q hq hpq
  obtain ⟨e, he, rfl⟩ := mem_image.mp hp
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hq
  exact hM e he f hf (fun h => hpq (by rw [h]))

omit [Fintype E] in
theorem card_fibre_le (ends : P → Sym2 V) (π : E → P) (M : Finset E)
    (hM : IsMatchingE ends π M) (p : P) : (M.filter fun e => π e = p).card ≤ 1 := by
  rw [card_le_one]
  intro e he f hf
  rw [mem_filter] at he hf
  by_contra hne
  apply hM e he.1 f hf.1 hne
  rw [he.2, hf.2]; exact share_self ends p


/-- The choice weight at `p`: pick the edge `e` over `p` with probability `w e / W p`. -/
noncomputable def lam (π : E → P) (w : E → ℝ) (p : P) : Option E → ℝ
  | none => if ∑ e ∈ univ.filter (fun e => π e = p), w e = 0 then 1 else 0
  | some e => if π e = p then w e / ∑ e ∈ univ.filter (fun e => π e = p), w e else 0

omit [Fintype P] in
theorem lam_nonneg (π : E → P) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (p : P) (o : Option E) :
    0 ≤ lam π w p o := by
  cases o with
  | none => simp only [lam]; split_ifs <;> norm_num
  | some e =>
    simp only [lam]
    split_ifs
    · exact div_nonneg (hw e) (sum_nonneg fun _ _ => hw _)
    · exact le_rfl

omit [Fintype P] in
theorem lam_sum (π : E → P) (w : E → ℝ) (p : P) : ∑ o, lam π w p o = 1 := by
  rw [Fintype.sum_option]
  simp only [lam]
  rw [← sum_filter, ← sum_div]
  by_cases h : ∑ e ∈ univ.filter (fun e => π e = p), w e = 0
  · simp [h]
  · rw [if_neg h, div_self h, zero_add]

theorem total (π : E → P) (w : E → ℝ) :
    ∑ σ : P → Option E, ∏ p, lam π w p (σ p) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun p _ => lam_sum π w p

theorem marginal (π : E → P) (w : E → ℝ) (q : P) (o : Option E) :
    ∑ σ : P → Option E, (if σ q = o then ∏ p, lam π w p (σ p) else 0) = lam π w q o := by
  have h : ∀ σ : P → Option E, (if σ q = o then ∏ p, lam π w p (σ p) else 0) =
      ∏ p, (if p = q then (if σ p = o then lam π w p (σ p) else 0) else lam π w p (σ p)) := by
    intro σ
    split_ifs with h
    · apply prod_congr rfl; intro p _
      by_cases hp : p = q
      · subst hp; simp [h]
      · simp [hp]
    · symm; apply prod_eq_zero (mem_univ q); simp [h]
  rw [sum_congr rfl fun σ _ => h σ,
    ← Fintype.prod_sum (fun p o' => if p = q then (if o' = o then lam π w p o' else 0) else lam π w p o'),
    prod_eq_single q]
  · simp
  · intro p _ hp; simp only [if_neg hp]; exact lam_sum π w p
  · intro h; exact absurd (mem_univ q) h

/-- The edge set selected by the matching `N` and the choice `σ`. -/
def sel (π : E → P) (N : Finset P) (σ : P → Option E) : Finset E :=
  univ.filter fun e => π e ∈ N ∧ σ (π e) = some e

omit [Fintype P] in
theorem sel_matching (ends : P → Sym2 V) (π : E → P) (N : Finset P) (σ : P → Option E)
    (hN : IsMatchingP ends N) : IsMatchingE ends π (sel π N σ) := by
  intro e he f hf hne
  simp only [sel, mem_filter, mem_univ, true_and] at he hf
  apply hN _ he.1 _ hf.1
  intro h
  rw [h] at he
  exact hne (Option.some.inj (he.2.symm.trans hf.2))

/-- Splitting a fractional colouring of the merged graph over the parallel edges. -/
theorem split (ends : P → Sym2 V) (π : E → P) (w : E → ℝ) (t : ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : FracColouring (IsMatchingP ends)
      (fun p => ∑ e ∈ univ.filter (fun e => π e = p), w e) t) :
    FracColouring (IsMatchingE ends π) w t := by
  classical
  obtain ⟨y, hy0, hym, hyc, hyt⟩ := h
  have hmu : ∀ σ : P → Option E, 0 ≤ ∏ p, lam π w p (σ p) :=
    fun σ => prod_nonneg fun p _ => lam_nonneg π w hw p _
  refine ⟨fun M => ∑ c : Finset P × (P → Option E),
    if sel π c.1 c.2 = M then y c.1 * ∏ p, lam π w p (c.2 p) else 0, ?_, ?_, ?_, ?_⟩
  · intro M
    refine sum_nonneg fun c _ => ?_
    split_ifs
    · exact mul_nonneg (hy0 _) (hmu _)
    · exact le_rfl
  · intro M hM
    refine sum_eq_zero fun c _ => ?_
    split_ifs with hc
    · rw [hym c.1, zero_mul]
      intro hN; exact hM (hc ▸ sel_matching ends π c.1 c.2 hN)
    · rfl
  · intro e
    rw [sum_comm]
    have h1 : ∀ c : Finset P × (P → Option E),
        (∑ M ∈ univ.filter (fun M : Finset E => e ∈ M),
          if sel π c.1 c.2 = M then y c.1 * ∏ p, lam π w p (c.2 p) else 0) =
        (if π e ∈ c.1 then y c.1 else 0) *
          (if c.2 (π e) = some e then ∏ p, lam π w p (c.2 p) else 0) := by
      intro c
      rw [sum_ite_eq]
      simp only [sel, mem_filter, mem_univ, true_and]
      by_cases a : π e ∈ c.1 <;> by_cases b : c.2 (π e) = some e <;> simp [a, b]
    rw [sum_congr rfl fun c _ => h1 c, Fintype.sum_prod_type]
    simp only
    rw [← sum_mul_sum, marginal, ← sum_filter]
    have h2 := hyc (π e)
    have hW : 0 ≤ ∑ f ∈ univ.filter (fun f => π f = π e), w f := sum_nonneg fun _ _ => hw _
    have hle : w e ≤ ∑ f ∈ univ.filter (fun f => π f = π e), w f :=
      single_le_sum (fun f _ => hw f) (by simp)
    simp only [lam, if_true]
    rcases hW.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, mul_zero, h0]; exact hle
    · calc w e = (∑ f ∈ univ.filter (fun f => π f = π e), w f) *
            (w e / ∑ f ∈ univ.filter (fun f => π f = π e), w f) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (div_nonneg (hw e) hW)
  · rw [sum_comm]
    have h1 : ∀ c : Finset P × (P → Option E), (∑ M : Finset E,
          if sel π c.1 c.2 = M then y c.1 * ∏ p, lam π w p (c.2 p) else 0) =
        y c.1 * ∏ p, lam π w p (c.2 p) := by
      intro c; rw [sum_ite_eq]; simp
    rw [sum_congr rfl fun c _ => h1 c, Fintype.sum_prod_type]
    simp only
    rw [← sum_mul_sum, total, mul_one]
    exact hyt

end Merge334567

open Merge334567 OMA.S_mo_334567_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_334567_c2.main := by
  intro V P E _ _ _ _ ends π w t hw
  refine ⟨?_, split ends π w t hw⟩
  rintro ⟨x, hx0, hxm, hxc, hxt⟩
  classical
  refine ⟨fun N => ∑ M ∈ univ.filter (fun M => M.image π = N), x M, ?_, ?_, ?_, ?_⟩
  · intro N; exact sum_nonneg fun M _ => hx0 M
  · intro N hN
    apply sum_eq_zero
    intro M hM
    rw [mem_filter] at hM
    apply hxm
    intro hMm
    apply hN; rw [← hM.2]; exact image_matching ends π M hMm
  · intro p
    -- left side: sum over the fibre
    have h1 : ∑ e ∈ univ.filter (fun e => π e = p), w e ≤
        ∑ e ∈ univ.filter (fun e => π e = p), ∑ M ∈ univ.filter (fun M => e ∈ M), x M :=
      sum_le_sum fun e _ => hxc e
    have h2 : ∑ e ∈ univ.filter (fun e => π e = p), ∑ M ∈ univ.filter (fun M => e ∈ M), x M =
        ∑ M : Finset E, ((M.filter fun e => π e = p).card : ℝ) * x M := by
      rw [sum_comm' (t' := univ) (s' := fun M => M.filter fun e => π e = p)]
      · apply sum_congr rfl; intro M _
        rw [sum_const, nsmul_eq_mul]
      · intro e M; simp [and_comm]
    have h3 : ∀ M : Finset E, ((M.filter fun e => π e = p).card : ℝ) * x M ≤
        if p ∈ M.image π then x M else 0 := by
      intro M
      by_cases hm : IsMatchingE ends π M
      · have hc := card_fibre_le ends π M hm p
        split_ifs with hp
        · have : ((M.filter fun e => π e = p).card : ℝ) ≤ 1 := by exact_mod_cast hc
          nlinarith [hx0 M]
        · have : (M.filter fun e => π e = p) = ∅ := by
            rw [filter_eq_empty_iff]
            intro e he hpe; exact hp (mem_image.mpr ⟨e, he, hpe⟩)
          rw [this, card_empty]; simp
      · rw [hxm M hm]; simp
    have h4 : ∑ M : Finset E, (if p ∈ M.image π then x M else 0) =
        ∑ N ∈ univ.filter (fun N => p ∈ N), ∑ M ∈ univ.filter (fun M => M.image π = N), x M := by
      rw [sum_filter]
      rw [← sum_fiberwise (univ : Finset (Finset E)) (fun M => M.image π)
        (fun M => if p ∈ M.image π then x M else 0)]
      apply sum_congr rfl; intro N _
      split_ifs with hp
      · apply sum_congr rfl; intro M hM
        rw [mem_filter] at hM; rw [hM.2, if_pos hp]
      · apply sum_eq_zero; intro M hM
        rw [mem_filter] at hM; rw [hM.2, if_neg hp]
    calc ∑ e ∈ univ.filter (fun e => π e = p), w e ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := sum_le_sum fun M _ => h3 M
      _ = _ := h4
  · calc ∑ N : Finset P, ∑ M ∈ univ.filter (fun M => M.image π = N), x M = ∑ M, x M :=
          sum_fiberwise _ _ _
      _ ≤ t := hxt
