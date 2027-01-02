import OMAStatements.S_oeis_a278897

/-!
# Positive Hankel determinants of Bell numbers at squares

Source: Karol A. Penson, OEIS A278897. Credit: @connoranderson.
P. Błasiak, K. A. Penson, and A. I. Solomon constructed the underlying
positive moment measure using log-normal distributions in “Dobiński-type
relations and the log-normal distribution”, J. Phys. A 36 (2003), L273,
arXiv:quant-ph/0303030.

Expand the quadratic form twice, first by Dobiński's formula and then
by the exponential series. Every coefficient is a nonnegative multiple
of a square. At r=2 one of these squares is positive by Vandermonde.
-/

namespace OMA.S_oeis_a278897
noncomputable section
open Finset Matrix Real

lemma series (t : ℝ) : HasSum (fun k : ℕ => t^k / k.factorial) (exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

lemma bell (m : ℕ) :
    HasSum (fun r : ℕ => (r:ℝ)^m / r.factorial) (exp 1 * m.bell) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using series 1
    | succ m =>
      have hs := hasSum_sum (s:=range (m+1)) fun i _ =>
        (ih (m-i) (by omega)).mul_left (m.choose i : ℝ)
      rw [Nat.bell_succ,← Nat.range_succ_eq_Iic,Nat.cast_sum,mul_sum]
      apply (hasSum_nat_add_iff' 1).mp
      simp only [sum_range_one,Nat.cast_zero,zero_pow (Nat.succ_ne_zero _),zero_div,sub_zero]
      convert hs using 1 <;> try rfl
      · funext r
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ',
          add_comm (r:ℝ),mul_div_mul_left _ _ (by positivity : 1+(r:ℝ) ≠ 0)]
        rw [add_pow,sum_div]
        exact sum_congr rfl fun i _ => by simp; ring
      exact sum_congr rfl fun i _ => by push_cast; ring

def W {n} (x : Fin n → ℝ) (r : ℕ) i := x i * (r:ℝ)^(i.val^2)

lemma squares {n} (x : Fin n → ℝ) (r : ℕ) :
    HasSum (fun k : ℕ => (2*log r)^k / k.factorial / r.factorial *
        (∑ i, W x r i * (i.val:ℝ)^k)^2)
      (∑ i, ∑ j, x i * ((r:ℝ)^((i.val+j.val)^2) / r.factorial) * x j) := by
  have e (i j : ℕ) :
      (r:ℝ)^((i+j)^2) = (r:ℝ)^(i^2)*exp (2*log r*i*j)*r^(j^2) := by
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj,Nat.add_eq_zero_iff]
    rw [show 2*log r*i*j=((2*i*j : ℕ):ℝ)*log r by push_cast; ring,
      exp_nat_mul,exp_log (by exact_mod_cast hr),← pow_add,← pow_add]
    ring_nf
  simp_rw [e]
  have h := hasSum_sum (s:=univ) fun i : Fin n => fun _ =>
    hasSum_sum (s:=univ) fun j : Fin n => fun _ =>
      ((((series (2*log r*i.val*j.val)).mul_left ((r:ℝ)^(i.val^2))).mul_right
        ((r:ℝ)^(j.val^2))).div_const r.factorial |>.mul_left (x i) |>.mul_right (x j))
  apply h.congr_fun
  intro k
  rw [pow_two,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by simp only [W,mul_pow]; ring

lemma positive (n : ℕ) : 0 < (hankel n).det := by
  let A := (hankel n).map (Int.castRingHom ℝ)
  suffices h : A.PosDef by
    have e := h.det_pos
    rw [show A.det = ((hankel n).det:ℝ) from ((Int.castRingHom ℝ).map_det _).symm] at e
    exact_mod_cast e
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j; simp [A,hankel,add_comm j.val i.val]
  intro x hx
  have h := hasSum_sum (s:=univ) fun i _ => hasSum_sum (s:=univ) fun j _ =>
    ((bell ((i.val+j.val)^2)).mul_left (x i)).mul_right (x j)
  have nn (r : ℕ) : 0 ≤ log (r:ℝ) := by
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · simp
    exact log_nonneg (by exact_mod_cast hr)
  have hp := h.summable.tsum_pos (fun r => (squares x r).nonneg (fun k => by
    have := nn r; positivity)) 2
  have h2 : W x 2 ≠ 0 := by
    intro he
    apply hx
    funext i
    simpa [W] using congrFun he i
  obtain ⟨k,hk⟩ : ∃ k : Fin n, ∑ i, W x 2 i * (i.val:ℝ)^k.val ≠ 0 := by
    by_contra! e
    exact h2 (eq_zero_of_forall_pow_sum_mul_pow_eq_zero (fun i j hij =>
      Fin.ext (by exact_mod_cast hij)) e)
  have s := squares x 2
  rw [h.tsum_eq,← s.tsum_eq] at hp
  have ht : 0 < log ((2:ℕ):ℝ) := log_pos (by norm_num)
  specialize hp (s.summable.tsum_pos (fun _ => by positivity) k.val
    (mul_pos (by positivity) (sq_pos_of_ne_zero hk)))
  apply pos_of_mul_pos_right _ (exp_pos 1).le
  convert hp using 1
  simp only [A,hankel,dotProduct,mulVec,of_apply,Pi.star_apply,star_trivial,
    Matrix.map_apply,Int.coe_castRingHom,Int.cast_natCast]
  simp_rw [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end
end OMA.S_oeis_a278897

theorem OMA.solution : type_of% @OMA.S_oeis_a278897.main :=
  OMA.S_oeis_a278897.positive
