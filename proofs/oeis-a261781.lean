import OMAStatements.S_oeis_a261781
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
Marked compositions (OEIS A261781). For alphabet size `j` the poles in `1 - x` are the `j` roots `zu j r`
of `1/2`, and the exponential modes are `zy j r = (1 - zu j r)⁻¹`.
-/
noncomputable section
open Finset Complex Filter Topology OMA.S_oeis_a261781

def zu (j r : ℕ) : ℂ := radius j * exp (2*Real.pi*I/j)^r
def zy (j r : ℕ) : ℂ := (1 - zu j r)⁻¹

theorem zrp (j : ℕ) : 0 < radius j := Real.rpow_pos_of_pos (by norm_num) _

theorem znu (j r : ℕ) : ‖zu j r‖ = radius j := by
  simp [zu, norm_exp, (zrp j).le]

theorem zrl {j : ℕ} (hj : 0 < j) : radius j < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem zne {j : ℕ} (hj : 0 < j) (r : ℕ) : 1 - zu j r ≠ 0 :=
  sub_ne_zero.2 fun h => (zrl hj).ne (by rw [← znu j r, ← h, norm_one])

theorem zup {j : ℕ} (hj : 0 < j) (r : ℕ) : zu j r^j = 1/2 := by
  rw [zu, mul_pow, pow_right_comm, (isPrimitiveRoot_exp j hj.ne').pow_eq_one, ← ofReal_pow, radius,
    one_div (j:ℝ), Real.rpow_inv_natCast_pow (by norm_num) hj.ne']
  simp

theorem zst {j r : ℕ} (hr : r < j) (h0 : r ≠ 0) : 1 - radius j < ‖1 - zu j r‖ := by
  have hj : 0 < j := by omega
  refine lt_of_le_of_ne (by simpa [znu] using norm_sub_norm_le 1 (zu j r)) fun e => ?_
  have h := ((sameRay_iff_norm_sub (x := (1:ℂ)) (y := zu j r)).2
    (by rw [← e, norm_one, znu, abs_of_pos (sub_pos.2 (zrl hj))])).norm_smul_eq
  rw [norm_one, one_smul, znu, real_smul] at h
  exact (isPrimitiveRoot_exp j hj.ne').pow_ne_one_of_pos_of_lt h0 hr
    (mul_left_cancel₀ (ofReal_ne_zero.2 (zrp j).ne') h)

section
open PowerSeries

def zB (j : ℕ) : ℂ⟦X⟧ := .mk fun n => unrestricted j n
def zg (j r : ℕ) : ℂ⟦X⟧ := .mk fun n => zy j r^(n+1)

theorem zkey (j n : ℕ) (hn : 0 < n) :
    (unrestricted j n : ℂ) = ∑ r ∈ range j, zu j r * zy j r^(n+1) / (2*j) := by
  rcases j.eq_zero_or_pos with rfl | hj
  · cases n <;> simp_all [unrestricted, marks]
  have w : (invOneSubPow ℂ j).val * (1-X)^j = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]; exact (invOneSubPow ℂ j).val_inv
  have c d : coeff d (invOneSubPow ℂ j).val = marks j d := by
    cases j <;> simp [marks, invOneSubPow_val_succ_eq_mk_add_choose, coeff_one, invOneSubPow_zero]
  have h : (2 - (invOneSubPow ℂ j).val) * zB j = 1 := by
    have c0 : marks j 0 = 1 := by simp [marks, hj.ne']
    ext (_|n)
    · norm_num [coeff_mul, map_ofNat, c, c0, zB, unrestricted]
    · rw [sub_mul, two_mul, map_sub, map_add, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
      simp [zB, c, c0, unrestricted, Fin.sum_univ_eq_sum_range fun i => marks j (i+1) * unrestricted j (n-i)]
  have q : (2*(1-X)^j - 1) * zB j = (1-X)^j := by
    linear_combination (1-X)^j * h + zB j * w
  have gs r : (1 - X - C (zu j r)) * zg j r = 1 := by
    have h : (1 - zu j r) * zy j r = 1 := mul_inv_cancel₀ (zne hj r)
    rw [sub_right_comm, ← map_one C, ← map_sub]
    ext (_|n)
    · simpa [zg] using h
    · simp [zg, sub_mul, coeff_succ_X_mul, pow_succ' _ (n+1)]
      linear_combination zy j r^(n+1) * h
  have p r : 2 * C (zu j r)^j = 1 := by
    rw [← map_pow, zup hj, ← map_ofNat C 2, ← map_mul]; simp
  have e r : (2*(1-X)^j - 1) * (C (zu j r) * zg j r) = 2 * ∑ i ∈ range j, (1-X)^i * C (zu j r^(j-i)) := by
    have t : ∑ i ∈ range j, (1-X)^i * C (zu j r^(j-i)) = ((1-X)^j - C (zu j r)^j) * zg j r * C (zu j r) := by
      rw [← geom_sum₂_mul, mul_assoc _ _ (zg j r), gs, mul_one, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_succ, map_pow]
      congr 2
      have := mem_range.1 hi
      omega
    rw [t]; linear_combination C (zu j r) * zg j r * p r
  have k : (2*(1-X)^j - 1) * ∑ r ∈ range j, C (zu j r) * zg j r = (j:ℂ⟦X⟧) := by
    rw [mul_sum]; simp_rw [e, ← mul_sum]
    rw [sum_comm]; simp_rw [← mul_sum, ← map_sum]
    rw [sum_eq_single 0]
    · simp [mul_sum, p]
    · intro i hi h
      have := mem_range.1 hi
      have hz := isPrimitiveRoot_exp j hj.ne'
      simp_rw [zu, mul_pow, pow_right_comm _ _ (j-i), ← mul_sum]
      rw [geom_sum_eq (hz.pow_ne_one_of_pos_of_lt (by omega : j-i ≠ 0) (by omega)), pow_right_comm, hz.pow_eq_one]
      simp
    · simp [hj.ne']
  have h2 : C (2*j : ℂ) * zB j = C (j:ℂ) + ∑ r ∈ range j, C (zu j r) * zg j r := by
    simp only [map_mul, map_ofNat, map_natCast]
    apply mul_left_cancel₀ (a := 2*(1-X)^j - 1) fun h => by
      have := congrArg constantCoeff h; norm_num [map_ofNat] at this
    linear_combination 2*(j:ℂ⟦X⟧)*q - k
  have := congrArg (coeff n) h2
  simp only [coeff_C_mul, map_add, coeff_C, hn.ne', ite_false, zero_add, map_sum, zB, zg, coeff_mk] at this
  rw [← sum_div, ← this, mul_div_cancel_left₀ _ (by simp [hj.ne'] : (2*j:ℂ) ≠ 0)]
end

abbrev ZI (k : ℕ) := Σ j : Fin (k+1), Fin j
def zx {k : ℕ} (i : ZI k) : ℂ := zy i.1 i.2
def zw {k : ℕ} (i : ZI k) : ℂ := (-1)^(k-i.1) * k.choose i.1 * (zu i.1 i.2 * zx i / (2*i.1))

theorem zxi (k : ℕ) : Function.Injective (@zx k) := by
  rintro ⟨⟨j, _⟩, r, hr⟩ ⟨⟨l, _⟩, s, hs⟩ h
  have e : zu j r = zu l s := by simpa [zx, zy] using h
  have hj : 0 < j := r.zero_le.trans_lt hr
  obtain rfl : j = l := pow_right_injective₀ (zrp j) (zrl hj).ne
    (show radius j^j = radius j^l by rw [← znu j r, ← norm_pow, ← norm_pow, zup hj, e, zup (s.zero_le.trans_lt hs)])
  obtain rfl : r = s := (isPrimitiveRoot_exp j hj.ne').pow_inj hr hs
    (mul_left_cancel₀ (ofReal_ne_zero.2 (zrp j).ne') e)
  rfl

theorem zxne {k : ℕ} (i : ZI k) : zx i ≠ 0 := inv_ne_zero (zne i.2.pos _)

theorem zwne {k : ℕ} (i : ZI k) : zw i ≠ 0 := by
  have hj := i.2.pos
  have h : zu i.1 i.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [znu]; exact (zrp _).ne')
  have hc : k.choose i.1 ≠ 0 := (Nat.choose_pos (Nat.le_of_lt_succ i.1.isLt)).ne'
  simp [zw, h, hc, hj.ne', zxne]

theorem zcm (k n : ℕ) (hn : 0 < n) : (column k n : ℂ) = ∑ i : ZI k, zw i * zx i^n := by
  simp only [column, Fintype.sum_sigma, zw, zx]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [zkey j n hn, ← Fin.sum_univ_eq_sum_range, mul_sum]
  exact sum_congr rfl fun r _ => by ring

section
open Polynomial

theorem zcomb (k : ℕ) (p : ℂ[X]) (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ range (p.natDegree+1), p.coeff r * (column k (n+r) : ℂ) = ∑ i : ZI k, zw i * zx i^n * p.eval (zx i) := by
  have e r := zcm k (n+r) (by omega)
  simp_rw [e, eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => by rw [pow_add]; ring

theorem zord (k : ℕ) : (∃ p : ℤ[X], p.Monic ∧ p.natDegree = k*(k+1)/2 ∧
      annihilates (column k) (p.map (Int.castRingHom ℂ))) ∧
     ∀ p : ℂ[X], p ≠ 0 → annihilates (column k) p → k*(k+1)/2 ≤ p.natDegree := by
  have hd : ∑ j ∈ range (k+1), j = k*(k+1)/2 := by rw [sum_range_id, mul_comm]; rfl
  have f (j : ℕ) : (2*(X + C (-1))^j - X^j : ℤ[X]).Monic ∧ (2*(X + C (-1))^j - X^j : ℤ[X]).natDegree = j := by
    have c : (2*(X + C (-1))^j - X^j : ℤ[X]).coeff j = 1 := by
      rw [two_mul, coeff_sub, coeff_add, coeff_X_add_C_pow]; simp
    have h : (2*(X + C (-1))^j - X^j : ℤ[X]).natDegree ≤ j := by compute_degree
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one j h c, natDegree_eq_of_le_of_coeff_ne_zero h (by omega)⟩
  refine ⟨⟨∏ j ∈ range (k+1), (2*(X + C (-1))^j - X^j), monic_prod_of_monic _ _ fun j _ => (f j).1, ?_, 1,
    fun n hn => ?_⟩, fun p hp ⟨N, h⟩ => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun j _ => (f j).1, ← hd]; exact sum_congr rfl fun j _ => (f j).2
  · rw [zcomb k _ n hn]
    refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    rw [Polynomial.map_prod, eval_prod]
    refine prod_eq_zero (mem_range.2 i.1.isLt) ?_
    have h1 : (1 - zu i.1 i.2) * zx i = 1 := mul_inv_cancel₀ (zne i.2.pos _)
    replace h1 : zx i + -1 = zu i.1 i.2 * zx i := by linear_combination h1
    simp [h1, mul_pow, zup i.2.pos]
  · by_contra hl
    have c : Fintype.card (ZI k) = k*(k+1)/2 := by simp [Fin.sum_univ_eq_sum_range fun j => j, hd]
    refine hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (zxi k) (fun i => ?_) (by omega))
    have e := (Fintype.equivFin (ZI k)).symm
    have v := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ((zxi k).comp e.injective)
      (v := fun t => zw (e t) * zx (e t)^(N+1) * p.eval (zx (e t))) fun m => by
        rw [← h (N+1+m) (by omega), zcomb k p _ (by omega), ← e.sum_comp]
        exact sum_congr rfl fun t _ => by simp [pow_add]; ring
    have := congrFun v (e.symm i)
    simpa [zwne, zxne] using this
end

theorem zlim (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => (column k n:ℝ)/(leading k*growth k^n)) atTop (𝓝 1) := by
  let d : ZI k := ⟨Fin.last k, 0, hk⟩
  have hg : 0 < growth k := inv_pos.2 (sub_pos.2 (zrl hk))
  have hx : zx d = growth k := by simp [d, zx, zy, zu, growth]
  have hw : zw d = leading k := by
    rw [zw, hx]; simp [d, zu, leading, mul_div_assoc]
  have hl : (leading k:ℂ) ≠ 0 := hw ▸ zwne d
  have t : Tendsto (fun n => ∑ i, zw i * (zx i / growth k)^n) atTop (𝓝 (∑ i, if i = d then zw i else 0)) :=
    tendsto_finsetSum _ fun i _ => by
      split_ifs with h
      · simp [h, hx, hg.ne']
      rw [← mul_zero (zw i)]
      refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).const_mul _
      rw [norm_div, norm_real, Real.norm_of_nonneg hg.le, div_lt_one hg, zx, zy, norm_inv]
      refine inv_strictAnti₀ (sub_pos.2 (zrl hk)) ?_
      obtain ⟨⟨j, hj⟩, r, hr⟩ := i
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with h' | rfl
      · exact (sub_lt_sub_left (show radius j < radius k from Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
          (one_div_lt_one_div_of_lt (Nat.cast_pos.2 (r.zero_le.trans_lt hr)) (Nat.cast_lt.2 h'))) 1).trans_le
          (by simpa [znu] using norm_sub_norm_le 1 (zu j r))
      · exact zst hr fun h0 => h (by subst h0; rfl)
  rw [sum_ite_eq', if_pos (mem_univ d), hw] at t
  rw [← tendsto_ofReal_iff, ofReal_one, ← div_self hl]
  refine (t.div_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ofReal_div, ofReal_intCast, ofReal_mul, ofReal_pow, zcm k n hn]
  simp only [div_pow, mul_div_assoc', ← sum_div]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a261781.main := fun k hk => ⟨zord k, zlim k hk⟩
end
