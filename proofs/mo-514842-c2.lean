import OMAStatements.S_mo_514842_c2
import Mathlib.Init

open OMA.S_mo_514842_c2

private theorem localBound (t h y : Rat) (ht : 0 < t) (hy : 0 < y) (hh : y ≤ h) :
    cap h t - y ≤ t*t*(1/y - 1/(cap h t)) := by
  have cy : 1/y*y = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hy)
  have iy : 0 ≤ 1/y := Rat.le_of_lt (by simpa [Rat.div_def] using Rat.inv_pos.mpr hy)
  rw [Rat.le_iff_sub_nonneg]
  unfold cap
  split
  · next hle =>
      have hh' : 0 < h := by grind
      have ch : 1/h*h = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hh')
      have ih : 0 ≤ 1/h := Rat.le_of_lt (by simpa [Rat.div_def] using Rat.inv_pos.mpr hh')
      have hyh := (Rat.le_iff_sub_nonneg _ _).mp hh
      have hu := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hh hle) (Rat.le_of_lt hh')
      have hv := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt ht)
      have hn := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_trans hu hv)
      have e : t*t*(1/y - 1/h) - (h-y) =
          (h-y)*(t*t-y*h)*(1/h)*(1/y) := by grind
      rw [e]
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hyh hn) ih) iy
  · have ct : 1/t*t = 1 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
    have e : t*t*(1/y - 1/t) - (t-y) = (t-y)*(t-y)*(1/y) := by grind
    rw [e]
    apply Rat.mul_nonneg _ iy
    rcases Rat.nonneg_total (t-y) with hp|hn
    · exact Rat.mul_nonneg hp hp
    · simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg hn hn

theorem OMA.solution : type_of% @OMA.S_mo_514842_c2.main := by
  intro t xs ht h
  have bound : score competitor xs - score (plan t) xs ≤
      t*t*(cost competitor xs - cost (plan t) xs) := by
    induction xs with
    | nil => simp only [score, cost]; grind
    | cons z xs ih =>
      obtain ⟨a,b⟩ := z
      have h1 := h (a,b) (by simp)
      have h2 := localBound t a b ht h1.1 h1.2
      have h3 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [score, cost]
      change (a-b + _) - (a - cap a t + _) ≤ t*t*((1/b-1/a + _) - (1/(cap a t)-1/a + _))
      grind
  refine ⟨bound, ?_⟩
  intro hc
  have hd := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos ht ht))
  grind
