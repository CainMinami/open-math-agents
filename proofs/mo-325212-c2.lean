import OMAStatements.S_mo_325212_c2

namespace OMA.S_mo_325212_c2
open MvPolynomial
noncomputable section

variable {k l : ℕ} {R S : Type} [CommRing R] [CommRing S]

private lemma map_row (f : R →+* S) (y : R) :
    PowerSeries.map f (rowFactor y) = rowFactor (f y) := by
  apply PowerSeries.ext
  intro n
  simp [PowerSeries.coeff_map, rowFactor, apply_ite f]

private lemma map_cycle (f : R →+* S) (x : Fin k → R) (a : ℕ) :
    PowerSeries.map f (cycleSeries x a) = cycleSeries (fun i => f (x i)) a := by
  simp only [cycleSeries, hSeries, map_prod, map_mul, map_add, map_one,
    PowerSeries.map_X, map_sub, map_natCast, map_row]

private lemma perm_cycle (x : Fin k → R) (τ : Equiv.Perm (Fin k)) (a : ℕ) :
    cycleSeries (fun i => x (τ i)) a = cycleSeries x a := by
  unfold cycleSeries
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold hSeries
  exact congrArg (_ * ·) (Equiv.prod_comp τ (fun i => rowFactor (x i + j)))

/-- 增添零行后，新行的分母与 H 的线性前因子抵消。 -/
private lemma cancel_row (b : R) :
    (1 + PowerSeries.C b * PowerSeries.X) * rowFactor (-b) =
      1 + PowerSeries.C (b-1) * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [add_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [rowFactor]
  | succ n =>
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_add, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [rowFactor, PowerSeries.coeff_one]; ring
    | succ n =>
      simp [rowFactor, PowerSeries.coeff_one, PowerSeries.coeff_X, pow_succ]
      ring

private lemma pad_cycle (x : Fin (k+1) → R) (y : Fin k → R)
    (hx : ∀ i : Fin k, x i.castSucc = y i)
    (hz : x (Fin.last k) = -((k : R) + 1)) (a : ℕ) :
    cycleSeries x a = cycleSeries y a := by
  unfold cycleSeries
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold hSeries
  rw [Fin.prod_univ_castSucc, mul_comm (∏ i : Fin k, _), ← mul_assoc, hz,
    Nat.cast_succ, show -((k : R) + 1) + j = -((k : R) + 1 - j) by ring,
    cancel_row, show (k : R) + 1 - j - 1 = k - (j : R) by ring]
  simp only [hx]

private abbrev P (k : ℕ) := MvPolynomial (Fin k) ℂ

/-- t 的每个正次项所含移位变量的总次数至少比 t 次数小一。 -/
private def bounded (A : PowerSeries (P k)) : Prop :=
  ∀ n, (PowerSeries.coeff n A).totalDegree ≤ n - 1

private lemma bounded_one : bounded (1 : PowerSeries (P k)) := by
  intro n
  rw [PowerSeries.coeff_one]
  split <;> simp

private lemma bounded_mul {A B : PowerSeries (P k)} (ha : bounded A) (hb : bounded B) :
    bounded (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply totalDegree_finsetSum_le
  intro u hu
  have hu' : u.1 + u.2 = n := by simpa using hu
  refine (totalDegree_mul _ _).trans ?_
  have := ha u.1
  have := hb u.2
  omega

private lemma bounded_prod {ι : Type} (s : Finset ι) (f : ι → PowerSeries (P k))
    (hf : ∀ i, bounded (f i)) : bounded (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bounded_one (k := k))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact bounded_mul (hf i) ih

private lemma bounded_h (k j : ℕ) :
    bounded (hSeries (X : Fin k → P k) j) := by
  unfold hSeries
  apply bounded_mul
  · intro n
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    have hc : ((k : P k) - (j : P k)).totalDegree = 0 := by
      rw [← show C ((k : ℂ) - j) = (k : P k) - (j : P k) by simp, totalDegree_C]
    split_ifs <;> simp [hc]
    omega
  · apply bounded_prod
    intro i n
    rw [rowFactor, PowerSeries.coeff_mk]
    split
    · simp
    · have h : (X i + (j : P k)).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [← show C (j : ℂ) = (j : P k) by simp, totalDegree_C]
        decide
      rw [← neg_one_mul]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (-1 : P k).totalDegree = 0 := by
        rw [← show C (-1 : ℂ) = (-1 : P k) by simp, totalDegree_C]
      rw [h1, zero_add]
      exact (totalDegree_pow _ _).trans (by nlinarith)

private lemma bounded_cycle (k a : ℕ) :
    bounded (cycleSeries (X : Fin k → P k) a) := by
  exact bounded_prod _ _ (bounded_h k)

private lemma gain_le_loss {D : ℕ} (u : Term D) : gain u ≤ loss u := by
  rcases u with _ | ⟨e,g⟩ <;> simp [gain, loss]
  omega

/-- 取二元因子的非常数项时，后一个变量损失的阶数比前一个变量
获得的阶数至少多二。即使后一个级数取常数项，仍可省一次。 -/
private lemma strict_local (r : Fin l → ℕ) (w : Choices r) (hw : valid r w)
    (i j : Fin l) (hj : w j i ≠ none) :
    orderAt r w i - 1 + (∑ t, gain (w t i)) < r i + outgoing r w i := by
  have h : (∑ t, gain (w t i)) + 2 ≤ incoming r w i := by
    unfold incoming
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun t => loss (w t i)) (Finset.mem_univ j)]
    have h1 : gain (w j i) + 2 ≤ loss (w j i) := by
      cases he : w j i with
      | none => contradiction
      | some p => simp [gain, loss]
    have h2 := Finset.sum_le_sum (s := Finset.univ.erase j) (fun t _ => gain_le_loss (w t i))
    omega
  have := hw.2 i
  unfold orderAt
  omega

private lemma localBound (r : Fin l → ℕ) (w : Choices r) (hw : valid r w) (i : Fin l) :
    orderAt r w i - 1 + (∑ j, gain (w j i)) ≤ r i + outgoing r w i := by
  by_cases h : ∀ j, w j i = none
  · simp [orderAt, incoming, h, gain, loss]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact (strict_local r w hw i j hj).le

private lemma strict_budget (r : Fin l → ℕ) (w : Choices r) (hw : valid r w)
    (hne : w ≠ fun _ _ => none) :
    (∑ i, (orderAt r w i - 1)) < ∑ i, r i := by
  have hsome : ∃ j i, w j i ≠ none := by
    by_contra! h
    exact hne (funext fun j => funext fun i => h j i)
  obtain ⟨j,i,hji⟩ := hsome
  have h := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => localBound r w hw t)
    ⟨i, Finset.mem_univ _, strict_local r w hw i j hji⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => gain (w j i))] at h
  exact Nat.lt_of_add_lt_add_right h

private lemma degree_budget (r : Fin l → ℕ) (w : Choices r) (hw : valid r w) :
    (∑ i, (orderAt r w i - 1)) ≤ ∑ i, r i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound r w hw i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => gain (w j i))] at h
  exact Nat.le_of_add_le_add_right h

/-- 在任意系数环中组合单循环级数，以便对换元和求值统一处理。 -/
private def build (r : Fin l → ℕ) (c : ℂ →+* R) (A : Fin l → PowerSeries R) : R := by
  classical
  exact c ((signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹) *
    ∑ w : Choices r, if valid r w then
      c (weight r w) * ∏ i, PowerSeries.coeff (orderAt r w i) (A i) else 0

private def family (r : Fin l → ℕ) (k : ℕ) : P k :=
  build r C (fun i => cycleSeries X (r i))

private lemma map_family (r : Fin l → ℕ) (f : P k →+* R) (c : ℂ →+* R)
    (hc : ∀ z, f (C z) = c z) :
    f (family r k) = build r c (fun i => cycleSeries (fun t => f (X t)) (r i)) := by
  classical
  simp only [family, build, map_mul, map_sum, map_prod, apply_ite f, map_zero, hc,
    ← PowerSeries.coeff_map, map_cycle]

private lemma bound_family (r : Fin l → ℕ) (k : ℕ) :
    (family r k).totalDegree ≤ ∑ i, r i := by
  classical
  unfold family build
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro w _
  split
  next hw =>
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (degree_budget r w hw))
    exact Finset.sum_le_sum fun i _ => bounded_cycle k (r i) (orderAt r w i)
  next => simp

private lemma symmetric_family (r : Fin l → ℕ) (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    rename τ (family r k) = family r k := by
  refine (map_family r (rename τ).toRingHom C (rename_C τ)).trans ?_
  have h (t : Fin k) : (rename τ : P k →ₐ[ℂ] P k).toRingHom (X t) = X (τ t) :=
    rename_X τ t
  simp only [h, perm_cycle, family]

private lemma stable_family (r : Fin l → ℕ) (k : ℕ) :
    restrictShifted (family r (k+1)) = family r k := by
  let g : Fin (k+1) → P k := Fin.lastCases (C (-((k : ℂ) + 1))) X
  refine (map_family r (bind₁ g).toRingHom C (bind₁_C_right g)).trans ?_
  have h (a : ℕ) : cycleSeries g a = cycleSeries (X : Fin k → P k) a := by
    apply pad_cycle
    · intro i
      exact Fin.lastCases_castSucc i
    · simp [g]
  have hg (t : Fin (k+1)) : (bind₁ g).toRingHom (X t) = g t := bind₁_X_right g t
  simp only [hg, h, family]

private lemma pad_shape {m : ℕ} (shape : Nat.Partition m) (hk : shape.parts.card ≤ k)
    (a : ℕ) : cycleSeries (shifted shape k) a =
      cycleSeries (shifted shape shape.parts.card) a := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans (pad_cycle (shifted shape (k+1)) (shifted shape k) (fun i => rfl) ?_ a) ih
    have hzero : rowLength shape k = 0 := by
      unfold rowLength
      rw [List.getElem?_eq_none (by simpa using hk)]
      rfl
    simp [shifted, hzero]

private abbrev monoIdx (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

private lemma lower_zero (p : P 1) {n : ℕ} (h : p.totalDegree < n) :
    coeff (monoIdx n) p = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hn : n ≠ 0 := by omega
  simpa [monoIdx, Finsupp.support_single _ hn] using h

private lemma shift_degree (j n : ℕ) :
    ((X 0 + (j : P 1)) ^ n).totalDegree ≤ n := by
  have h : (X 0 + (j : P 1)).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [← show C (j : ℂ) = (j : P 1) by simp, totalDegree_C]
    decide
  exact (totalDegree_pow _ _).trans (by nlinarith)

private lemma shift_top (j n : ℕ) :
    coeff (monoIdx n) ((X 0 + (j : P 1)) ^ n) = 1 := by
  induction n with
  | zero => simp [monoIdx]
  | succ n ih =>
    rw [pow_succ, mul_add, coeff_add]
    have h : ((X 0 + (j : P 1)) ^ n * (j : P 1)).totalDegree < n+1 := by
      refine (totalDegree_mul _ _).trans_lt ?_
      have hj : (j : P 1).totalDegree = 0 := by
        rw [← show C (j : ℂ) = (j : P 1) by simp, totalDegree_C]
      rw [hj, add_zero]
      exact Nat.lt_succ_of_le (shift_degree j n)
    rw [lower_zero _ h, add_zero, show monoIdx (n+1) = monoIdx n + Finsupp.single 0 1
      from Finsupp.single_add _ _ _, coeff_mul_X, ih]

private def top (A : PowerSeries (P 1)) (n : ℕ) : ℂ :=
  coeff (monoIdx n) (PowerSeries.coeff (n+1) A)

/-- 两个级数都取正次项时，次数至少降低二，故对首项没有贡献。 -/
private lemma top_mul {A B : PowerSeries (P 1)} (ha : bounded A) (hb : bounded B)
    (hA : PowerSeries.coeff 0 A = 1) (hB : PowerSeries.coeff 0 B = 1)
    {n : ℕ} (hn : 0 < n) : top (A * B) n = top A n + top B n := by
  cases n with
  | zero => omega
  | succ n =>
    unfold top
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ']
    simp only [hA, hB, one_mul, mul_one, coeff_add, coeff_sum]
    have hz (u : ℕ × ℕ) (hu : u.1 + u.2 = n) :
        coeff (monoIdx (n+1)) (PowerSeries.coeff (u.1+1) A * PowerSeries.coeff (u.2+1) B) = 0 := by
      apply lower_zero
      refine (totalDegree_mul _ _).trans_lt ?_
      have := ha (u.1+1)
      have := hb (u.2+1)
      omega
    rw [Finset.sum_eq_zero (fun u hu => hz u (by simpa using hu)), add_zero, add_comm]

private lemma top_h (j n : ℕ) (hn : 0 < n) :
    top (hSeries (X : Fin 1 → P 1) j) n = -1 := by
  let b : P 1 := ((1 : ℕ) : P 1) - (j : P 1)
  have hb : b.totalDegree = 0 := by
    rw [show b = C (1 - (j : ℂ)) by simp [b], totalDegree_C]
  unfold top hSeries
  rw [Fin.prod_univ_one, add_mul, one_mul, mul_assoc, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_add]
  have h : (b * PowerSeries.coeff n (rowFactor (X 0 + (j : P 1)))).totalDegree < n := by
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [hb, zero_add, rowFactor, PowerSeries.coeff_mk, if_neg hn.ne', totalDegree_neg]
    exact (shift_degree j (n-1)).trans_lt (by omega)
  rw [lower_zero _ h, add_zero, rowFactor, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, coeff_neg, shift_top]

private lemma top_cycle (a n : ℕ) (hn : 0 < n) :
    top (cycleSeries (X : Fin 1 → P 1) a) n = -(a : ℂ) := by
  induction a with
  | zero => simp [top, cycleSeries, PowerSeries.coeff_one]
  | succ a ih =>
    rw [cycleSeries, Finset.prod_range_succ]
    change top (cycleSeries X a * hSeries X a) n = _
    have h₀ : PowerSeries.coeff 0 (cycleSeries (X : Fin 1 → P 1) a) = 1 := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, cycleSeries, hSeries, rowFactor]
    have h₁ : PowerSeries.coeff 0 (hSeries (X : Fin 1 → P 1) a) = 1 := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hSeries, rowFactor]
    rw [top_mul (bounded_cycle 1 a) (bounded_h 1 a) h₀ h₁ hn, top_h a n hn,
      ih, Nat.cast_succ]
    ring

private lemma exact_cycle (a : ℕ) (ha : 0 < a) :
    (PowerSeries.coeff (a+1) (cycleSeries (X : Fin 1 → P 1) a)).totalDegree = a := by
  apply le_antisymm (by simpa using bounded_cycle 1 a (a+1))
  by_contra! h
  have htop := top_cycle a a ha
  unfold top at htop
  rw [lower_zero _ h] at htop
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [this] at htop

private lemma degree_prod {ι : Type} (s : Finset ι) (f : ι → P 1) (hf : ∀ i, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      totalDegree_mul_of_isDomain (hf i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)), ih]

private lemma exact_prod (r : Fin l → ℕ) (hr : ∀ i, 2 ≤ r i) :
    (∏ i, PowerSeries.coeff (r i + 1) (cycleSeries (X : Fin 1 → P 1) (r i))).totalDegree =
      ∑ i, r i := by
  have h (i : Fin l) := exact_cycle (r i) (by have := hr i; omega)
  rw [degree_prod]
  · exact Finset.sum_congr rfl (fun i _ => h i)
  · intro i hi
    have h' := h i
    rw [hi, totalDegree_zero] at h'
    have := hr i
    omega

private def piece (r : Fin l → ℕ) (w : Choices r) : P 1 := by
  classical
  exact if valid r w then C (weight r w) * ∏ i,
    PowerSeries.coeff (orderAt r w i) (cycleSeries X (r i)) else 0

private lemma degree_main_piece (r : Fin l → ℕ) (hr : ∀ i, 2 ≤ r i) :
    (piece r (fun _ _ => none)).totalDegree = ∑ i, r i := by
  simpa [piece, valid, weight, interaction, orderAt, incoming, outgoing, gain, loss] using
    exact_prod r hr

private lemma degree_other_piece (r : Fin l → ℕ) (w : Choices r)
    (hn : w ≠ fun _ _ => none) (hp : 0 < ∑ i, r i) :
    (piece r w).totalDegree < ∑ i, r i := by
  classical
  unfold piece
  split
  next hw =>
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans_lt (lt_of_le_of_lt ?_ (strict_budget r w hw hn))
    exact Finset.sum_le_sum fun i _ => bounded_cycle 1 (r i) (orderAt r w i)
  next => rwa [totalDegree_zero]

/-- 只有所有二元因子都取常数项才达到次数上界。 -/
private lemma exact_family (r : Fin l → ℕ) (hr : ∀ i, 2 ≤ r i) :
    (family r 1).totalDegree = ∑ i, r i := by
  classical
  by_cases hp : 0 < ∑ i, r i
  · have hsum : (∑ w : Choices r, piece r w).totalDegree = ∑ i, r i := by
      let w₀ : Choices r := fun _ _ => none
      have hmain : (piece r w₀).totalDegree = ∑ i, r i := degree_main_piece r hr
      have hlt : (∑ w ∈ Finset.univ.erase w₀, piece r w).totalDegree < (piece r w₀).totalDegree := by
        rw [hmain]
        apply lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0 < 1))
        apply totalDegree_finsetSum_le
        intro w hw
        have := degree_other_piece r w (Finset.mem_erase.mp hw).1 hp
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
        totalDegree_add_eq_left_of_totalDegree_lt hlt, hmain]
    have hz : zFactor r ≠ 0 := by
      unfold zFactor
      apply mul_ne_zero
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => by have := hr i; omega
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    have hs : signedLengths r ≠ 0 := by
      unfold signedLengths
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      have hi : r i ≠ 0 := by have := hr i; omega
      simp [hi]
    have hc : (C ((signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹) : P 1) ≠ 0 := by
      simp [hs, hz]
    have hn : (∑ w : Choices r, piece r w) ≠ 0 := by
      intro h
      rw [h, totalDegree_zero] at hsum
      omega
    change (C ((signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹) * ∑ w : Choices r, piece r w).totalDegree = _
    rw [totalDegree_mul_of_isDomain hc hn, totalDegree_C, zero_add, hsum]
  · exact le_antisymm (bound_family r 1) (by omega)

private lemma eval_family (r : Fin l → ℕ) (m : ℕ) (hm : (∑ i, r i) ≤ m)
    (shape : Nat.Partition m) (k : ℕ) (hk : shape.parts.card ≤ k) :
    eval (shifted shape k) (family r k) = classSize m r * characterRatio shape r := by
  refine (map_family r (eval (shifted shape k)) (RingHom.id ℂ) (fun z => eval_C z)).trans ?_
  simp only [eval_X, pad_shape shape hk]
  have hn : (m.descFactorial (∑ i, r i) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hm).ne'
  change ((signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹) *
    residue r (shifted shape shape.parts.card) = _
  unfold classSize characterRatio
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

end
end OMA.S_mo_325212_c2

open OMA.S_mo_325212_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_325212_c2.main := by
  intro l r hr
  exact ⟨family r, bound_family r, exact_family r hr, symmetric_family r, stable_family r, eval_family r⟩
