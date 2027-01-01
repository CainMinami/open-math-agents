import OMAStatements.S_arxiv_2510_11015_c2
import Mathlib

namespace P2510
open OMA.S_arxiv_2510_11015_c2

/-- unnormalised weights -/
noncomputable def w (n : ℕ) (lam mu : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => lam / (mu * (min (k + 1) n : ℕ)) * w n lam mu k

variable {n : ℕ} {lam mu : ℝ}

lemma minpos (hn : 1 ≤ n) (hm : 0 < mu) (k : ℕ) : 0 < mu * (min (k + 1) n : ℕ) := by
  have : 0 < min (k + 1) n := by omega
  have : (0:ℝ) < (min (k + 1) n : ℕ) := by exact_mod_cast this
  positivity

lemma wpos (hn : 1 ≤ n) (hl : 0 < lam) (hm : 0 < mu) (k : ℕ) : 0 < w n lam mu k := by
  induction k with
  | zero => simp [w]
  | succ k ih => rw [w]; have := minpos hn hm k; positivity

lemma wrec (hn : 1 ≤ n) (hm : 0 < mu) (k : ℕ) :
    lam * w n lam mu k = mu * (min (k + 1) n : ℕ) * w n lam mu (k + 1) := by
  rw [w]; have := (minpos hn hm k).ne'; field_simp

/-- detailed balance -/
lemma det {p : ℕ → ℝ} (h : Stat n lam mu p) (k : ℕ) :
    lam * p k = mu * (min (k + 1) n : ℕ) * p (k + 1) := by
  induction k with
  | zero => exact h.2.2.1
  | succ k ih => have := h.2.2.2 k; linarith

lemma prop {p : ℕ → ℝ} (hn : 1 ≤ n) (hm : 0 < mu) (h : ∀ k, lam * p k = mu * (min (k + 1) n : ℕ) * p (k + 1))
    (k : ℕ) : p k = p 0 * w n lam mu k := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    have h1 := h k
    have h2 := wrec (lam := lam) hn hm k
    have h3 := (minpos hn hm k).ne'
    apply mul_left_cancel₀ h3
    rw [← h1, ih]; linear_combination p 0 * h2

lemma geo {p : ℕ → ℝ} (hn : 1 ≤ n) (hm : 0 < mu) (h : ∀ k, lam * p k = mu * (min (k + 1) n : ℕ) * p (k + 1))
    (j : ℕ) : p (n + j) = p n * (lam / (n * mu)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (n + j)
    rw [show min (n + j + 1) n = n by omega] at h1
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [pow_succ, ← mul_assoc, ← ih, ← add_assoc]
    field_simp; linarith

lemma summ (hn : 1 ≤ n) (hl : 0 < lam) (hm : 0 < mu) (hr : lam / (n * mu) < 1) : Summable (w n lam mu) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← summable_nat_add_iff n]
  have : (fun k => w n lam mu (k + n)) = fun k => w n lam mu n * (lam / (n * mu)) ^ k := by
    ext k; rw [add_comm]; exact geo hn hm (wrec hn hm) k
  rw [this]
  exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _

lemma ex (hn : 1 ≤ n) (hl : 0 < lam) (hm : 0 < mu) (hr : lam / (n * mu) < 1) : ∃! p, Stat n lam mu p := by
  have hs := summ hn hl hm hr
  have hS : 0 < ∑' k, w n lam mu k := hs.tsum_pos (fun k => (wpos hn hl hm k).le) 0 (wpos hn hl hm 0)
  refine ⟨fun k => w n lam mu k / ∑' k, w n lam mu k, ⟨fun k => (div_pos (wpos hn hl hm k) hS).le, ?_, ?_, ?_⟩, ?_⟩
  · simpa [hS.ne'] using hs.hasSum.div_const (∑' k, w n lam mu k)
  · have := wrec (lam := lam) hn hm 0
    simp only [zero_add] at this
    rw [← mul_div_assoc, this, mul_div_assoc]
  · intro k
    have h1 := wrec (lam := lam) hn hm k
    have h2 := wrec (lam := lam) hn hm (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl] at h2
    field_simp; linarith
  · intro q hq
    have h1 := prop hn hm (det hq)
    have h2 : q 0 * ∑' k, w n lam mu k = 1 := by
      rw [← tsum_mul_left, ← hq.2.1.tsum_eq]; exact tsum_congr fun k => (h1 k).symm
    ext k
    rw [h1 k]; field_simp; linear_combination w n lam mu k * h2

lemma mean {p : ℕ → ℝ} (hn : 1 ≤ n) (hl : 0 < lam) (hm : 0 < mu) (hr : lam / (n * mu) < 1)
    (h : Stat n lam mu p) :
    HasSum (fun k => ((k - n : ℕ) : ℝ) * p k) ((∑' k, p (n + k)) * ((lam / (n * mu)) / (1 - lam / (n * mu)))) := by
  have hg := geo hn hm (det h)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < lam / (n * mu) := by positivity
  set r := lam / (n * mu)
  have h1r : 1 - r ≠ 0 := by linarith
  have e : ∑' k, p (n + k) = p n * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0.le hr, ← tsum_mul_left]; exact tsum_congr hg
  rw [← hasSum_nat_add_iff' n]
  have z : ∑ i ∈ Finset.range n, ((i - n : ℕ) : ℝ) * p i = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have := Finset.mem_range.1 hi
    simp [show i - n = 0 by omega]
  rw [z, sub_zero, e]
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_of_nonneg hr0.le])).mul_left (p n)
  have e2 : (fun k => ((k + n - n : ℕ) : ℝ) * p (k + n)) = fun k : ℕ => p n * ((k : ℝ) * r ^ k) := by
    funext k
    rw [show k + n - n = k by omega, add_comm k n, hg]; ring
  have e3 : p n * (1 - r)⁻¹ * (r / (1 - r)) = p n * (r / (1 - r) ^ 2) := by field_simp
  rw [e2, e3]; exact h2

end P2510

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015_c2.main := by
  intro n lam mu hn hl hm hr
  refine ⟨P2510.ex hn hl hm hr, fun p h => ?_⟩
  have h1 := P2510.mean hn hl hm hr h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < lam / (n * mu) := by positivity
  have hle : ∑' k, p (n + k) ≤ 1 := by
    have h2 := h.2.1.summable.sum_add_tsum_nat_add n
    rw [h.2.1.tsum_eq] at h2
    have h3 : 0 ≤ ∑ i ∈ Finset.range n, p i := Finset.sum_nonneg fun i _ => h.1 i
    simp only [add_comm n]; linarith
  have hb : ∑' k, ((k - n : ℕ) : ℝ) * p k ≤ (lam / (n * mu)) / (1 - lam / (n * mu)) := by
    rw [h1.tsum_eq]
    exact mul_le_of_le_one_left (div_nonneg hr0.le (by linarith)) hle
  refine ⟨h1, hb, lt_of_le_of_lt hb ?_⟩
  exact div_lt_div_of_pos_right hr (by linarith)
