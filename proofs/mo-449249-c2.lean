import OMAStatements.S_mo_449249_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_449249_c2

namespace TraceGap

private lemma incompatible {v : FieldValue} {T x r : ℝ} (hr : 0 < r)
    (h : gap v T x r) : ¬ separateAt v T x := by
  rintro ⟨hy,ht⟩
  obtain ⟨a,ha,H⟩ := hy r hr
  obtain ⟨b,hb,J⟩ := ht r hr
  obtain ⟨t,y,ht₀,ht₁,ht₂,hy₀,hy₁,hbad⟩ := h (min a b) (lt_min ha hb)
  rcases hbad with bad|bad
  · exact (not_lt.mpr bad) (H y hy₀ (hy₁.trans_le (min_le_left _ _)))
  · exact (not_lt.mpr bad) (J t ht₀ ht₁ (ht₂.trans_le (min_le_right _ _)))

private lemma jump {v : FieldValue} {T x r : ℝ} (hT : 0 < T)
    (hx : 0 < x) (hr : 0 < r) (h : terminal v T)
    (hb : ∀ t : ℝ, 0 < t → t < T → v t x 0 ≤ 2 - 2*r) :
    gap v T x r ∧ ¬ separateAt v T x := by
  suffices hg : gap v T x r from ⟨hg, incompatible hr hg⟩
  intro δ hd
  let s := min T δ / 2
  have hs : 0 < s := half_pos (lt_min hT hd)
  have ht : s < T := (half_lt_self (lt_min hT hd)).trans_le (min_le_left _ _)
  have hu : s < δ := (half_lt_self (lt_min hT hd)).trans_le (min_le_right _ _)
  have ht₀ := sub_pos.mpr ht
  have ht₁ := sub_lt_self T hs
  refine ⟨T-s,s,ht₀,ht₁,by linarith,hs,hu,?_⟩
  rw [h x s hx hs]
  by_cases he : v T x 0 ≤ 2-r
  · exact Or.inl (le_trans (by linarith) (le_abs_self _))
  · exact Or.inr (le_trans (by linarith [hb (T-s) ht₀ ht₁]) (neg_le_abs _))

end TraceGap

open TraceGap

theorem OMA.solution : type_of% @OMA.S_mo_449249_c2.main := by
  intro T v hT h
  constructor
  · intro b hf hb x hx
    apply jump hT hx (by norm_num) h
    intro t ht ht'
    rw [hf t x ht ht' hx]
    linarith [hb t x ht ht' hx]
  · intro c f _ hf x hx hxc
    apply jump hT hx zero_lt_one h
    intro t ht ht'
    rw [hf t x ht ht' hx]
    norm_num [not_lt.mpr hxc]
