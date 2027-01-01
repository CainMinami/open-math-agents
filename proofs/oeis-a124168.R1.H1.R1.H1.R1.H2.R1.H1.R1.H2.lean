import OMAReductions.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a124168 Finset

/-!
A positive averaging proof of the nearest integer estimate. For the error E
measured starting at index zero, the functional

  E(n+m) - ∑_{i<m} x^(-i-1) E(n+i)

is multiplied by x at each step. Choosing the leading coefficient to
annihilate it initially turns the error into a weighted average forever.
-/
namespace AverageError

/- Initial values and two-step relation from A124168.R1. -/
private lemma nb_zero_of_lt {n k : ℕ} (h : k + 1 < n) : nb n k = 0 := by
  rw [nb]
  simp [h]

private lemma nb_init {n : ℕ} (hn : 1 ≤ n) : nb n (n - 1) = 1 := by
  rw [nb]
  have h2 : (n - 1) + 1 = n := by omega
  simp [h2]

private lemma nb_rec {n k : ℕ} (hk : n ≤ k) :
    nb n k = ∑ i ∈ Finset.range n, nb n (k - 1 - i) := by
  rw [nb]
  have h1 : ¬ (k + 1 < n) := by omega
  have h2 : ¬ (k + 1 = n) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i => nb n (k - 1 - i))]

private lemma nb_step_two {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    nb n (k + 1) + nb n (k - n) = 2 * nb n k := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  have h1 : nb n (k + 1) = nb n k + ∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i) := by
    rw [nb_rec (by omega), hrange, Finset.sum_range_succ']
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    have hidx : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [hidx]
  have h2 : nb n k = (∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i)) + nb n (k - n) := by
    rw [nb_rec hk, hrange, Finset.sum_range_succ]
    have hlast : k - 1 - (n - 1) = k - n := by omega
    rw [hlast]
  omega

/-! ### Part 2: Exact Regime-I & Regime-II Closed Forms -/

private lemma nb_self {n : ℕ} (hn : 2 ≤ n) : nb n n = 1 := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  rw [nb_rec (le_refl n), hrange, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range (n - 1), nb n (n - 1 - (i + 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact nb_zero_of_lt (by omega)
  rw [hzero, zero_add]
  simpa using nb_init (by omega : 1 ≤ n)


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

private lemma remain {x z : ℝ} {m : ℕ} (hm : 0 < m) (hx : x*z=1)
    (hz : z^m=2-x) (hx1 : 1 < x) (hz0 : 0 < z)
    (f : ℕ → ℝ) (start : f m = W z m f 0)
    (step : ∀ n, f (n+m+1) + f n = 2*f (n+m))
    (init : ∀ i < m, |f i| < 1/2) (n : ℕ) : |f n| < 1/2 := by
  have weights : (∑ i ∈ range m, z^(i+1)) = 1 := by
    have h := shift hx m (fun _ => 1) 0
    simp only [W,mul_one,hz] at h
    apply mul_left_cancel₀ (show x-1 ≠ 0 by linarith)
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < m
    · exact init n h
    let k := n-m
    have e : n = k+m := by unfold k; omega
    rw [e,averaged hx hz f start step]
    unfold W
    calc
      _ ≤ ∑ i ∈ range m, |z^(i+1)*f (k+i)| := abs_sum_le_sum_abs _ _
      _ < ∑ i ∈ range m, z^(i+1)*(1/2) := by
        apply sum_lt_sum_of_nonempty (show (range m).Nonempty from ⟨0,mem_range.mpr hm⟩)
        intro i hi
        rw [abs_mul, abs_of_pos (by positivity : 0 < z^(i+1))]
        have hi' := mem_range.mp hi
        exact mul_lt_mul_of_pos_left (ih (k+i) (by omega)) (by positivity)
      _ = 1/2 := by rw [← sum_mul,weights,one_mul]

private lemma rounded {x : ℝ} {m : ℕ} (ml : 150 < m) (mu : m ≤ 300)
    (xl : 19999/10000 ≤ x) (xu : x < 2) (root : (2-x)*x^m=1)
    (d : ℝ) (hd : d * (x - m*(2-x)) = x-1) (n : ℕ) :
    |(nb m n : ℝ) - (2-x)*d*x*x^n| < 1/2 := by
  let z := x⁻¹
  have hx : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by unfold z; positivity
  have hinv : x*z=1 := mul_inv_cancel₀ hx0.ne'
  have hz : z^m=2-x := by
    apply mul_right_cancel₀ (show x^m ≠ 0 by positivity)
    rw [← mul_pow,mul_comm z x,hinv,one_pow,root]
  have hml : 150 < (m : ℝ) := by exact_mod_cast ml
  have hmu : (m : ℝ) ≤ 300 := by exact_mod_cast mu
  have hl : (19:ℝ)/10 < x - m*(2-x) := by
    nlinarith [mul_le_mul_of_nonneg_right hmu (show 0 ≤ 2-x by linarith)]
  have hu : x - m*(2-x) < 2*(x-1) := by
    nlinarith [mul_pos (show (0:ℝ) < m-1 by linarith) (show 0 < 2-x by linarith)]
  have lower : 1/2 < d := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x - m*(2-x) by linarith)
    linarith
  have upper : d < 3/4 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x - m*(2-x) by linarith)
    linarith
  have d0 : 0 < d := by linarith
  have hx2 : 0 < 2-x := by linarith
  let f := fun k => (nb m k : ℝ) - (2-x)*d*x*x^k
  have start : f m = W z m f 0 := by
    have a0 : (∑ i ∈ range m, z^(i+1)*(nb m i : ℝ)) = z^m := by
      rw [sum_eq_single (m-1)]
      · rw [nb_init (by omega),Nat.sub_add_cancel (by omega : 1 ≤ m)]
        simp
      · intro i hi hi'
        have := mem_range.mp hi
        rw [nb_zero_of_lt (by omega)]
        simp
      · intro h
        exact False.elim (h (mem_range.mpr (by omega)))
    have a1 (i : ℕ) : z^(i+1)*((2-x)*d*x*x^i) = (2-x)*d := by
      calc
        _ = (2-x)*d*(x*z)^(i+1) := by rw [mul_pow,pow_succ x i]; ring
        _ = _ := by rw [hinv,one_pow,mul_one]
    have form : W z m f 0 = ∑ i ∈ range m, (z^(i+1)*(nb m i : ℝ) - (2-x)*d) := by
      unfold W
      apply sum_congr rfl
      intro i _
      rw [zero_add]
      dsimp only [f]
      rw [mul_sub,a1]
    rw [form]
    dsimp only [f]
    rw [sum_sub_distrib,a0,hz,sum_const,card_range,nsmul_eq_mul,nb_self (by omega)]
    push_cast
    linear_combination -d*x*root - hd
  have step (k : ℕ) : f (k+m+1) + f k = 2 * f (k+m) := by
    have h := nb_step_two (n := m) (k := k+m) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    have he : (nb m (k+m+1) : ℝ) + nb m k = 2 * nb m (k+m) := by exact_mod_cast h
    dsimp only [f]
    rw [pow_succ x (k+m),pow_add x k m]
    linear_combination he + ((2-x)*d*x*x^k)*root
  have init (i : ℕ) (hi : i < m) : |f i| < 1/2 := by
    dsimp only [f]
    by_cases last : i+1=m
    · rw [show i = m-1 by omega,nb_init (by omega)]
      have h : (2-x)*d*x*x^(m-1) = d := by
        calc
          _ = (2-x)*x^((m-1)+1)*d := by rw [pow_succ]; ring
          _ = d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m),root,one_mul]
      rw [h,Nat.cast_one,abs_lt]
      constructor <;> linarith
    rw [nb_zero_of_lt (by omega),Nat.cast_zero,zero_sub,abs_neg,abs_of_pos (by positivity)]
    have hle := pow_le_pow_right₀ hx.le (show i+1+1 ≤ m by omega)
    have htop : (2-x)*d*x*x^i*x ≤ d := by
      calc
        _ = (2-x)*x^(i+1+1)*d := by rw [pow_succ,pow_succ]; ring
        _ ≤ (2-x)*x^m*d := by gcongr
        _ = d := by rw [root,one_mul]
    apply lt_of_mul_lt_mul_right _ hx0.le
    linarith
  exact remain (by omega) hinv hz hx hz0 f start step init n

end AverageError

theorem OMA.solution : OMA.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m ml mu x xl xu root c r
  let D := x - (m:ℝ)*(2-x)
  have hmu : (m : ℝ) ≤ 300 := by exact_mod_cast mu
  have hD : D ≠ 0 := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_right hmu (show 0 ≤ 2-x by linarith)]
  have h := AverageError.rounded ml mu xl xu root ((x-1)/D) (div_mul_cancel₀ _ hD) (m+r)
  have e : (2-x)*((x-1)/D)*x*x^(m+r) = c*x^r := by
    unfold c
    change _ = (x-1)*x/D*x^r
    rw [pow_add]
    linear_combination (x-1)/D*x*x^r*root
  rwa [e] at h
