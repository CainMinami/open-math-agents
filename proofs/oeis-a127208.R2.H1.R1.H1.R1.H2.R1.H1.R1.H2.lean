import OMAReductions.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a127208 (lucas)
open NoePostLucasReduction
open Finset

/- A positive average for the trace error. The shift and propagation
identities also apply to the companion Fibonacci recurrence. -/
private def W (z : ℝ) (m : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range m, z^(i+1)*f (n+i)

private lemma shift {x z : ℝ} (hx : x*z=1) (m : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    x * W z m f n + z^m*f (n+m) = W z m f (n+1) + f n := by
  unfold W
  rw [mul_sum]
  have h (i : ℕ) : x*(z^(i+1)*f (n+i)) = z^i*f (n+i) := by
    rw [pow_succ',← mul_assoc,← mul_assoc,hx,one_mul]
  simp_rw [h]
  rw [← sum_range_succ (fun i => z^i*f (n+i)),sum_range_succ']
  simp only [pow_zero,one_mul,add_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show n+(i+1)=n+1+i by omega]

private lemma averaged {x z : ℝ} {m : ℕ} (hx : x*z=1) (hz : z^m=2-x)
    (f : ℕ → ℝ) (start : f m = W z m f 0)
    (step : ∀ n, f (n+m+1) + f n = 2*f (n+m)) (n : ℕ) :
    f (n+m) = W z m f n := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have h := shift hx m f n
    rw [hz, ← ih] at h
    rw [show n+1+m = n+m+1 by omega]
    linarith [step n]

private lemma w_one {x z : ℝ} {m : ℕ} (hx : x*z=1) (hz : z^m=2-x) (hx1 : 1 < x) :
    (∑ i ∈ range m, z^(i+1)) = 1 := by
  have h := shift hx m (fun _ => 1) 0
  simp only [W,mul_one,hz] at h
  apply mul_left_cancel₀ (show x-1 ≠ 0 by linarith)
  linarith

private lemma w_two {x z : ℝ} {m : ℕ} (hx : x*z=1) (hz : z^m=2-x)
    (hu : x < 2) (hr : (2-x)*x^m=1) :
    (∑ i ∈ range m, z^(i+1)*(2:ℝ)^i) = 2^m-x^m := by
  have h := shift hx m (fun i => 2^i) 0
  have hs : W z m (fun i => 2^i) 1 = 2 * W z m (fun i => 2^i) 0 := by
    unfold W
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Nat.zero_add,Nat.one_add,Nat.succ_eq_add_one,pow_succ (2:ℝ)]
    ring
  rw [hs] at h
  simp only [W, Nat.zero_add,pow_zero,hz] at h
  apply mul_left_cancel₀ (show 2-x ≠ 0 by linarith)
  linarith only [h,hr]

private lemma start_error {n : ℕ} (hn : 2 ≤ n) {x z : ℝ} (hx : x*z=1)
    (hz : z^n=2-x) (hx1 : 1 < x) (hu : x < 2) (hr : (2-x)*x^n=1) :
    (lucas n n : ℝ) - x^n = W z n (fun i => (lucas n i : ℝ) - x^i) 0 := by
  have aux (i : ℕ) (hi : i ∈ range n) :
      z^(i+1)*((lucas n (0+i) : ℝ) - x^(0+i)) =
        (z^(i+1)*(2:ℝ)^i - z^(i+1) - z) + (if i=0 then z*n else 0) := by
    by_cases h0 : i = 0
    · subst i
      simp [lucas_zero]
      ring
    have hl : (lucas n i : ℝ) = 2^i-1 := by
      exact_mod_cast prefix_eq (show 1 ≤ i by omega) (mem_range.mp hi).le
    have hzx : z^(i+1)*x^i = z := by
      rw [pow_succ',mul_assoc,← mul_pow,mul_comm z x,hx,one_pow,mul_one]
    rw [Nat.zero_add,if_neg h0,hl]
    linarith only [hzx]
  have hl : (lucas n n : ℝ) = 2^n-1 := by
    exact_mod_cast prefix_eq (show 1 ≤ n by omega) le_rfl
  unfold W
  rw [sum_congr rfl aux,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    w_two hx hz hu hr,w_one hx hz hx1,hl]
  simp [show 0 < n by omega]
  ring

private lemma defect_mono {x : ℝ} (hx : 1 < x) (hu : x < 2) :
    StrictMono (fun i : ℕ => (2:ℝ)^i - x^i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pow_succ,pow_succ]
  have h₁ : x^i ≤ (2:ℝ)^i := pow_le_pow_left₀ (by linarith) hu.le _
  have h₂ := mul_lt_mul_of_pos_left hu (by positivity : 0 < x^i)
  linarith only [h₁,h₂]

private lemma trace_interval {n : ℕ} (hn : 2 ≤ n) {x z : ℝ} (hx : x*z=1)
    (hz : z^n=2-x) (hx1 : 1 < x) (hu : x < 2) (hr : (2-x)*x^n=1) (hp : 0 < z)
    (k : ℕ) : -1 ≤ (lucas n k : ℝ) - x^k ∧ (lucas n k : ℝ) - x^k ≤ (n:ℝ)-1 := by
  let f := fun i : ℕ => (lucas n i : ℝ) - x^i
  have start : f n = W z n f 0 := start_error hn hx hz hx1 hu hr
  have hw := w_one hx hz hx1
  have step (i : ℕ) : f (i+n+1) + f i = 2*f (i+n) := by
    have h := late hn (show n ≤ i+n by omega)
    rw [Nat.add_sub_cancel] at h
    have hh : (lucas n (i+n+1) : ℝ) = 2*(lucas n (i+n) : ℝ) - lucas n i := by
      exact_mod_cast h
    unfold f
    rw [hh,pow_succ x (i+n),pow_add]
    linarith only [congrArg (fun t => x^i*t) hr]
  have hf (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      f i = (2:ℝ)^i - x^i - 1 := by
    have h : (lucas n i : ℝ) = 2^i-1 := by exact_mod_cast prefix_eq hi hin
    unfold f
    rw [h]
    ring
  have h0 : f 0 = (n:ℝ)-1 := by simp [f,lucas_zero]
  have hsmall (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : f i < f n := by
    rw [hf i hi hin.le,hf n (by omega) le_rfl]
    exact sub_lt_sub_right (defect_mono hx1 hu hin) _
  have htop : f n ≤ (n:ℝ)-1 := by
    by_contra! hh
    have ht : W z n f 0 < ∑ i ∈ range n, z^(i+1)*f n := by
      apply sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      intro i hi
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [Nat.zero_add]
      by_cases he : i = 0
      · rwa [he,h0]
      exact hsmall i (by omega) (mem_range.mp hi)
    rw [← sum_mul, hw,one_mul,← start] at ht
    exact (lt_irrefl _ ht)
  change -1 ≤ f k ∧ f k ≤ (n:ℝ)-1
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k<n
    · by_cases hh : k=0
      · rw [hh,h0]
        constructor <;> linarith [show (0:ℝ) ≤ n by positivity]
      have hk : 1 ≤ k := by omega
      refine ⟨?_,(hsmall k hk h).le.trans htop⟩
      rw [hf k hk h.le]
      linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ x) hu.le k]
    let j := k-n
    have ej : k = j+n := by unfold j; omega
    rw [ej,averaged hx hz f start step]
    unfold W
    constructor
    · calc
        (-1:ℝ) = ∑ i ∈ range n, z^(i+1)*(-1) := by rw [← sum_mul,hw,one_mul]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have := mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (ih (j+i) (by omega)).1 (by positivity)
    · calc
        _ ≤ ∑ i ∈ range n, z^(i+1)*((n:ℝ)-1) := by
          apply sum_le_sum
          intro i hi
          have := mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (ih (j+i) (by omega)).2 (by positivity)
        _ = _ := by rw [← sum_mul,hw,one_mul]

theorem OMA.solution : OMA.R_oeis_a127208_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn x hx hu hr k
  have hx0 : 0 < x := by linarith
  have inv : x*x⁻¹=1 := mul_inv_cancel₀ hx0.ne'
  have h : (x⁻¹)^n=2-x := by
    apply mul_right_cancel₀ (show x^n ≠ 0 by positivity)
    rw [← mul_pow,mul_comm x⁻¹ x,inv,one_pow,hr]
  exact trace_interval hn inv h hx hu hr (by positivity) k
