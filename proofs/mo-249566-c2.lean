import OMAStatements.S_mo_249566_c2
open OMA.S_mo_249566_c2
namespace MO249566
variable {n : ℕ} {A : Fin n → Fin n → ℝ} {x u v : V n}

lemma bound (hA : ∀ i k, 0 ≤ A i k) (hu : u ∈ P n) (hv : v ∈ P n)
    (lo : ∀ k, u k ^ 2 ≤ rhs A x u k) (hi : ∀ k, rhs A x v k ≤ v k ^ 2)
    (j : Fin n) : u j ≤ v j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i)
    ⟨j, Finset.mem_univ _⟩
  let t := u k / v k
  have ht : 0 < t := div_pos (hu k) (hv k)
  have hm (i) : u i ≤ t * v i := (div_le_iff₀ (hv i)).mp (hk i (Finset.mem_univ _))
  have h : u k ^ 2 ≤ t * v k ^ 2 := calc
    _ ≤ rhs A x u k := lo k
    _ ≤ x k ^ 2 * ∑ i, A i k * (t * v i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i) (hA i k)) (sq_nonneg _)
    _ = t * rhs A x v k := by
      unfold rhs
      simp only [mul_left_comm (A _ k) t, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hi k) ht.le
  have eq : t * v k = u k := div_mul_cancel₀ _ (hv k).ne'
  rw [← eq, mul_pow] at h
  have h' := le_of_mul_le_mul_right h (pow_pos (hv k) 2)
  exact (hm j).trans (mul_le_of_le_one_left (hv j).le (by nlinarith))

lemma scaleLo (lo : ∀ k, u k ^ 2 ≤ rhs A x u k) (c : ℝ) (k : Fin n) :
    ((c ^ 2 • u) k) ^ 2 ≤ rhs A (c • x) (c ^ 2 • u) k := by
  have h := mul_le_mul_of_nonneg_left (lo k) (show 0 ≤ c ^ 4 by positivity)
  unfold rhs at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (A _ k) (c ^ 2), ← Finset.mul_sum]
  calc
    _ = c ^ 4 * u k ^ 2 := by ring
    _ ≤ c ^ 4 * (x k ^ 2 * ∑ i, A i k * u i) := h
    _ = _ := by ring

lemma cv : Convex ℝ (P n) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa [show b = 1 by linarith] using hy i
  exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

lemma posScale (hx : x ∈ P n) {c : ℝ} (hc : 0 < c) : c • x ∈ P n :=
  fun i => mul_pos hc (hx i)
end MO249566
open MO249566

theorem OMA.solution : type_of% @OMA.S_mo_249566_c2.main := by
  intro n A hA f hp he j
  have LQ : ConcaveOn ℝ (P n) (fun x => Real.log (f x j)) →
      QuasiconcaveOn ℝ (P n) (fun x => f x j) := by
    intro hl t x hx y hy a b ha hb hab
    have hz := cv hx.1 hy.1 ha hb hab
    refine ⟨hz, ?_⟩
    by_cases ht : 0 < t
    · apply (Real.log_le_log_iff ht (hp _ hz j)).mp
      refine le_trans ?_ (hl.2 hx.1 hy.1 ha hb hab)
      simp only [smul_eq_mul]
      calc
        _ = a * Real.log t + b * Real.log t := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log ht hx.2) ha)
          (mul_le_mul_of_nonneg_left (Real.log_le_log ht hy.2) hb)
    exact (le_of_not_gt ht).trans (hp _ hz j).le
  have QT : QuasiconcaveOn ℝ (P n) (fun x => f x j) → Test A j := by
    intro hq x hx y hy u hu v hv w hw lu lv a b ha hb hab hi r s hr hs ru sv
    let d := a * r + b * s
    have hd : 0 < d := by
      unfold d
      rcases ha.eq_or_lt with h|h
      · subst a
        simpa [show b = 1 by linarith] using hs
      exact add_pos_of_pos_of_nonneg (mul_pos h hr) (mul_nonneg hb hs.le)
    have aux (z p : V n) (hz : z ∈ P n) (hpos : p ∈ P n)
        (lo : ∀ k, p k ^ 2 ≤ rhs A z p k) (t : ℝ) (ht : 0 < t) (htp : t ^ 2 ≤ p j) :
        (d / t) • z ∈ {q | q ∈ P n ∧ d ^ 2 ≤ f q j} := by
      have hc := div_pos hd ht
      have hqz := posScale hz hc
      refine ⟨hqz, le_trans ?_ (bound hA (posScale hpos (pow_pos hc 2)) (hp _ hqz)
        (scaleLo lo _) (fun k => (he _ hqz k).ge) j)⟩
      change d ^ 2 ≤ (d / t) ^ 2 * p j
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht 2)]
      exact mul_le_mul_of_nonneg_left htp (sq_nonneg _)
    have hh := hq (d ^ 2) (aux x u hx hu lu r hr ru) (aux y v hy hv lv s hs sv)
      (div_nonneg (mul_nonneg ha hr.le) hd.le) (div_nonneg (mul_nonneg hb hs.le) hd.le)
      (by rw [← add_div]; exact div_self hd.ne')
    rw [smul_smul, smul_smul, show a * r / d * (d / r) = a by field_simp,
      show b * s / d * (d / s) = b by field_simp] at hh
    have hz := cv hx hy ha hb hab
    exact hh.2.trans (bound hA (hp _ hz) hw (fun k => (he _ hz k).le) hi j)
  have TL : Test A j → ConcaveOn ℝ (P n) (fun x => Real.log (f x j)) := by
    intro test
    refine ⟨cv, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := cv hx hy ha hb hab
    have px := hp x hx j
    have py := hp y hy j
    have hr := Real.sqrt_pos.2 px
    have hs := Real.sqrt_pos.2 py
    have h := test x hx y hy _ (hp _ hx) _ (hp _ hy) _ (hp _ hz)
      (fun k => (he _ hx k).le) (fun k => (he _ hy k).le) a b ha hb hab
      (fun k => (he _ hz k).ge) _ _ hr hs (Real.sq_sqrt px.le).le (Real.sq_sqrt py.le).le
    have hc := strictConcaveOn_log_Ioi.concaveOn
    have hlog := hc.2 (show Real.sqrt (f x j) ∈ Set.Ioi (0:ℝ) from hr)
      (show Real.sqrt (f y j) ∈ Set.Ioi (0:ℝ) from hs) ha hb hab
    have hd : 0 < a * Real.sqrt (f x j) + b * Real.sqrt (f y j) :=
      hc.1 hr hs ha hb hab
    have hh := Real.log_le_log (pow_pos hd 2) h
    rw [Real.log_pow] at hh
    simp only [smul_eq_mul, Real.log_sqrt px.le, Real.log_sqrt py.le] at hlog
    simp only [smul_eq_mul]
    norm_num at hh
    linarith
  exact ⟨⟨QT ∘ LQ, TL⟩, ⟨QT, LQ ∘ TL⟩⟩
