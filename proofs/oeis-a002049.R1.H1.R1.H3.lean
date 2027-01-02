import OMAReductions.R_oeis_a002049_R1_H1_R1
import Mathlib

/-! Summation of the asymptotic in @thatoneguy006's formulation.
Apply the mean value theorem to the proposed main term. Its increments
have the same scale as the summands. Eventual comparisons telescope
with a constant error from the finitely many initial terms. -/

open Filter Real Asymptotics Finset
open scoped Topology

namespace RankSum
noncomputable section

def A (x : ℝ) := 1/2 * x^2 * log x / log (log x)
def D (x : ℝ) := (x * log x / log (log x)) *
  (1 + 1 / (2 * log x) - 1 / (2 * log x * log (log x)))

lemma slope {x : ℝ} (h : 1 < log x) : HasDerivAt A (D x) x := by
  have hx : x ≠ 0 := by rintro rfl; norm_num at h
  have hl : 0 < log x := by linarith
  have hll := log_pos h
  have l := (hasDerivAt_id' x).log hx
  unfold A D
  convert (((((hasDerivAt_id' x).pow 2).const_mul (1/2 : ℝ)).mul l).div
    (l.log hl.ne') hll.ne') using 1
  all_goals try rfl
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

lemma sample : ∃ c : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
    ((n:ℝ) < c n ∧ c n < n+1) ∧ D (c n) = A (n+1) - A n := by
  have h : ∀ n : ℕ, ∃ y : ℝ, 1 < log n →
      ((n:ℝ) < y ∧ y < n+1) ∧ D y = A (n+1) - A n := by
    intro n
    by_cases hn : 1 < log n
    · have hp : (0:ℝ) < n := by
        by_contra! h
        rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hn
        norm_num at hn
      have d (x : ℝ) (hx : (n:ℝ) ≤ x) := slope (hn.trans_le (log_le_log hp hx))
      obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope A D (show (n:ℝ) < n+1 by linarith)
        (fun x hx => (d x hx.1).continuousAt.continuousWithinAt) (fun x hx => d x hx.1.le)
      exact ⟨y,fun _ => ⟨hy,by simpa using he⟩⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose c hc using h
  exact ⟨c, ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop 1)).mono hc⟩

lemma increments : Tendsto (fun n : ℕ =>
    (A (n+1) - A n) * log (log n) / (n * log n)) atTop (𝓝 1) := by
  obtain ⟨c,hc⟩ := sample
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc' : Tendsto c atTop atTop :=
    tendsto_atTop_mono' _ (hc.mono fun _ h => h.1.1.le) hn
  have l := tendsto_log_atTop.comp hn
  have l' := tendsto_log_atTop.comp hc'
  have ll := tendsto_log_atTop.comp l
  have ll' := tendsto_log_atTop.comp l'
  have one : Tendsto (fun n : ℕ => c n / n) atTop (𝓝 1) := by
    have ub := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
    rw [add_zero] at ub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub ?_ ?_
    · filter_upwards [hc,hn.eventually (eventually_gt_atTop 0)] with n h hn'
      exact (le_div_iff₀ hn').mpr (by simpa using h.1.1.le)
    · filter_upwards [hc,hn.eventually (eventually_gt_atTop 0)] with n h hn'
      rw [div_le_iff₀ hn', add_mul, one_mul, div_mul_cancel₀ _ hn'.ne'] 
      exact h.1.2.le
  have eq : c ~[atTop] (fun n : ℕ => (n:ℝ)) :=
    (isEquivalent_iff_tendsto_one (hn.eventually (eventually_ne_atTop 0))).mpr one
  have logR := (isEquivalent_iff_tendsto_one (l.eventually (eventually_ne_atTop 0))).mp (eq.log hn)
  have logL := (isEquivalent_iff_tendsto_one (ll'.eventually (eventually_ne_atTop 0))).mp
    (((eq.log hn).log l).symm)
  have L := l'.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have corr := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop L)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (L.atTop_mul_atTop₀ ll'))
  have H := ((one.mul logR).mul logL).mul corr
  simp only [one_mul, add_zero, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [hc] with n h
  simp only [Pi.div_apply,Function.comp_apply,← h.2,D,div_eq_mul_inv,mul_inv]
  ring

lemma grows : Tendsto (fun n : ℕ => A n) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (hn.atTop_mul_atTop₀ hn).const_mul_atTop (show (0:ℝ) < 1/2 by norm_num)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [(tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop 1)] with n hl
  change 1 < log (n:ℝ) at hl
  unfold A
  rw [le_div_iff₀ (log_pos hl), sq]
  exact mul_le_mul_of_nonneg_left (log_le_self (by linarith)) (by positivity)

lemma compare (f g : ℕ → ℝ) (h : ∀ᶠ n in atTop, f (n+1)-f n ≤ g (n+1)-g n) :
    ∃ B : ℝ, ∀ᶠ n in atTop, f n ≤ g n + B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨f N - g N, eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => linarith
  | succ n hn ih => linarith [hN n hn]

end
end RankSum

open RankSum in
theorem OMA.solution : OMA.R_oeis_a002049_R1_H1_R1.H3 := by
  intro s hs
  let F := fun n : ℕ => ((∑ k ∈ range n, s k : ℕ) : ℝ)
  have step (n : ℕ) : F (n+1) - F n = s n := by simp [F, sum_range_succ]
  let w := fun n : ℕ => log (log n) / (n * log n)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hw : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop 1)] with n hp hl
    change 1 < log (n:ℝ) at hl
    exact div_pos (log_pos hl) (mul_pos hp (by linarith))
  change Tendsto (fun n : ℕ => F n / A n) atTop (𝓝 1)
  have h₁ : Tendsto (fun n => (F (n+1)-F n)*w n) atTop (𝓝 1) := by
    simpa only [step,w,← mul_div_assoc] using hs
  have h₂ : Tendsto (fun n : ℕ => (A (n+1)-A n)*w n) atTop (𝓝 1) := by
    simpa only [w,← mul_div_assoc] using increments
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨B,hB⟩ := compare (fun n => b*A n) F (by
      filter_upwards [hw, Tendsto.eventually_lt
        (h₂.const_mul b) h₁ (by simpa using hb)] with n hp h
      rw [← mul_sub]
      exact le_of_mul_le_mul_right (by rw [mul_assoc]; simpa only [Nat.cast_add, Nat.cast_one] using h.le) hp)
    have ht := (tendsto_const_nhds (x := b)).sub
      ((tendsto_const_nhds (x := B)).div_atTop grows)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (Ioi_mem_nhds hab), hB,
      grows.eventually (eventually_gt_atTop 0)] with n h hn' hp
    apply lt_of_lt_of_le h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    exact hn'
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨B,hB⟩ := compare F (fun n => b*A n) (by
      filter_upwards [hw, Tendsto.eventually_lt
        h₁ (h₂.const_mul b) (by simpa using hb)] with n hp h
      rw [← mul_sub]
      exact le_of_mul_le_mul_right (by rw [mul_assoc b]; simpa only [Nat.cast_add, Nat.cast_one] using h.le) hp)
    have ht := (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := B)).div_atTop grows)
    rw [add_zero] at ht
    filter_upwards [ht.eventually (Iio_mem_nhds hba), hB,
      grows.eventually (eventually_gt_atTop 0)] with n h hn' hp
    apply lt_of_le_of_lt _ h
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    exact hn'

