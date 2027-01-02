import OMAStatements.S_mo_255022_c2

open OMA.S_mo_255022_c2
namespace Scattering
noncomputable section
variable {n : ℕ} (p q : ℂ) (ξ : Fin n → ℂ)

def factor (a b : Fin n) : ℂ :=
  if a < b then D p q (ξ b) (ξ a) else -D p q (ξ b) (ξ a)

def amp : List (Fin n) → ℂ
  | [] => 1
  | a :: t => (t.map (factor p q ξ a)).prod * amp t

variable (h : ∀ i j, i ≠ j → D p q (ξ i) (ξ j) ≠ 0)
include h

lemma nz (l : List (Fin n)) (hl : l.Nodup) : amp p q ξ l ≠ 0 := by
  induction l with
  | nil => simp [amp]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [amp]
    refine mul_ne_zero (List.prod_ne_zero ?_) (ih ht)
    intro he
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
    have d := h b a (by rintro rfl; contradiction)
    by_cases e : a < b <;> simp [factor, e, d] at eq

lemma exchange (u v : List (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    amp p q ξ (u ++ b :: a :: v) =
      amp p q ξ (u ++ a :: b :: v) * S p q (ξ b) (ξ a) := by
  induction u with
  | nil =>
    have e : factor p q ξ b a = factor p q ξ a b * S p q (ξ b) (ξ a) := by
      have d := h b a hab.symm
      rcases lt_or_gt_of_ne hab with lt | gt
      · simp only [factor, lt, if_true, not_lt_of_ge lt.le, if_false, S]
        field_simp
      · simp only [factor, gt, if_true, not_lt_of_ge gt.le, if_false, S]
        field_simp
    simp only [List.nil_append, amp, List.map_cons, List.prod_cons, e]
    ring
  | cons x u ih =>
    simp only [List.cons_append, amp, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]
    ring

lemma invariant {l r : List (Fin n)} {w : ℂ} (hw : History p q ξ l r w)
    (hl : l.Nodup) : r.Nodup ∧ amp p q ξ r = amp p q ξ l * w := by
  induction hw with
  | start => exact ⟨hl, by simp⟩
  | @step u v a b w prev ih =>
    obtain ⟨nd,eq⟩ := ih
    have hab : a ≠ b := by
      have t := (List.nodup_append.mp nd).2.1
      exact fun e => (List.nodup_cons.mp t).1 (by simp [e])
    exact ⟨((List.Perm.swap b a v).append_left u).nodup_iff.mp nd,
      by rw [exchange p q ξ h u v a b hab, eq, mul_assoc]⟩
end
end Scattering

open Scattering
theorem OMA.solution : type_of% @OMA.S_mo_255022_c2.main := by
  intro n p q ξ h
  have unique : ∀ (l r : List (Fin n)) (w w' : ℂ), l.Nodup →
      History p q ξ l r w → History p q ξ l r w' → w = w' := by
    intro l r w w' hl hw hw'
    exact mul_left_cancel₀ (nz p q ξ h l hl)
      ((invariant p q ξ h hw hl).2.symm.trans (invariant p q ξ h hw' hl).2)
  refine ⟨unique, ?_⟩
  intro u v a b c nd L R f left right
  have s := History.start (p := p) (q := q) (ξ := ξ) L
  have hl : History p q ξ L R left := by
    have t := History.step (u := u) (a := a) (b := b) (v := c :: v) s
    have t' := History.step (u := u ++ [b]) (a := a) (b := c) (v := v)
      (by simpa using t : History p q ξ L ((u ++ [b]) ++ a :: c :: v) (1 * f a b))
    simp only [List.append_assoc, List.cons_append, List.nil_append, one_mul] at t'
    exact History.step (u := u) (v := a :: v) (a := b) (b := c) t'
  have hr : History p q ξ L R right := by
    have t := History.step (u := u ++ [a]) (a := b) (b := c) (v := v)
      (by simpa [L] using s : History p q ξ L ((u ++ [a]) ++ b :: c :: v) 1)
    simp only [List.append_assoc, List.cons_append, List.nil_append, one_mul] at t
    have t' := History.step (u := u) (v := b :: v) (a := a) (b := c) t
    have t'' := History.step (u := u ++ [c]) (a := a) (b := b) (v := v)
      (by simpa using t' : History p q ξ L ((u ++ [c]) ++ a :: b :: v) (f b c * f a c))
    simpa [R, right, f] using t''
  exact ⟨hl, hr, unique L R left right nd hl hr⟩
