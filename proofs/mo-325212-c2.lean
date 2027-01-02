import OMAStatements.S_mo_325212_c2

namespace OMA.S_mo_325212_c2
open MvPolynomial
noncomputable section

variable {k l : ℕ} {R S : Type} [CommRing R] [CommRing S]

private lemma map_row (f : R →+* S) (y : R) :
    PowerSeries.map f (rowFactor y) = rowFactor (f y) := by
  ext
  simp [rowFactor, apply_ite f]

private lemma map_cycle (f : R →+* S) (x : Fin k → R) (a : ℕ) :
    PowerSeries.map f (cycleSeries x a) = cycleSeries (fun i => f (x i)) a := by
  simp only [cycleSeries, hSeries, map_prod, map_mul, map_add, map_one,
    PowerSeries.map_X, map_sub, map_natCast, map_row]

/-- 增添零行后，新行的分母与 H 的线性前因子抵消。 -/
private lemma cancel_row (b : R) :
    (1 + PowerSeries.C b * PowerSeries.X) * rowFactor (-b) =
      1 + PowerSeries.C (b-1) * PowerSeries.X := by
  ext (_ | _ | n) <;>
    simp [rowFactor, add_mul, mul_assoc, PowerSeries.coeff_one, pow_succ] <;> ring

private lemma pad_cycle (x : Fin (k+1) → R) (y : Fin k → R)
    (hx : ∀ i : Fin k, x i.castSucc = y i)
    (hz : x (Fin.last k) = -((k : R) + 1)) (a : ℕ) :
    cycleSeries x a = cycleSeries y a := by
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [hSeries, Fin.prod_univ_castSucc, hx, hz, Nat.cast_succ]
  rw [show (k : R) - j = k + 1 - j - 1 by ring, ← cancel_row, neg_sub']
  ring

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
  refine totalDegree_finsetSum_le fun u hu => (totalDegree_mul _ _).trans ?_
  simp at hu
  have := ha u.1
  have := hb u.2
  omega

private lemma bounded_row (i : Fin k) (j : ℕ) : bounded (rowFactor (X i + (j : P k))) := by
  intro n
  rw [rowFactor, PowerSeries.coeff_mk]
  split
  · simp
  · refine (totalDegree_neg _).trans_le <| (totalDegree_pow _ _).trans <| mul_le_of_le_one_right' ?_
    exact (totalDegree_add _ _).trans <| max_le (by simp) <| by simp only [← C_eq_coe_nat, totalDegree_C, zero_le]

private lemma bounded_h (k j : ℕ) :
    bounded (hSeries (X : Fin k → P k) j) := by
  refine bounded_mul (fun n => ?_) <| Finset.prod_induction _ _ (fun _ _ => bounded_mul) bounded_one
    fun i _ => bounded_row i j
  have hc : ((k : P k) - j).totalDegree = 0 := by
    simp only [← C_eq_coe_nat, ← map_sub, totalDegree_C]
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp [hc]
  omega

private lemma bounded_cycle (k a : ℕ) :
    bounded (cycleSeries (X : Fin k → P k) a) :=
  Finset.prod_induction _ _ (fun _ _ => bounded_mul) bounded_one fun _ _ => bounded_h k _

private lemma gain_le_loss {D : ℕ} (u : Term D) : gain u ≤ loss u := by
  rcases u with _ | ⟨e,g⟩ <;> simp [gain, loss]
  omega

/-- 取二元因子的非常数项时，后一个变量损失的阶数比前一个变量
获得的阶数至少多二。即使后一个级数取常数项，仍可省一次。 -/
private lemma strict_local (r : Fin l → ℕ) (w : Choices r) (hw : valid r w)
    (i j : Fin l) (hj : w j i ≠ none) :
    orderAt r w i - 1 + (∑ t, gain (w t i)) < r i + outgoing r w i := by
  have h := Finset.single_le_sum (f := fun t => loss (w t i) - gain (w t i)) (by simp)
    (Finset.mem_univ j)
  rw [Finset.sum_tsub_distrib _ fun _ _ => gain_le_loss _] at h
  have h1 : gain (w j i) + 2 ≤ loss (w j i) := by
    cases he : w j i with
    | none => contradiction
    | some p => simp [gain, loss]
  have := hw.2 i
  unfold orderAt incoming at *
  omega

private lemma strict_budget (r : Fin l → ℕ) (w : Choices r) (hw : valid r w)
    (hne : w ≠ fun _ _ => none) :
    (∑ i, (orderAt r w i - 1)) < ∑ i, r i := by
  obtain ⟨j,i,hji⟩ : ∃ j i, w j i ≠ none := by simpa [funext_iff] using hne
  have h := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => orderAt r w i - 1 + ∑ j, gain (w j i)) (g := fun i => r i + outgoing r w i)
    (fun t _ => by
      by_cases h : ∃ j, w j t ≠ none
      · exact (strict_local r w hw t _ h.choose_spec).le
      · simp_all [orderAt, incoming, gain, loss])
    ⟨i, Finset.mem_univ _, strict_local r w hw i j hji⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h
  exact Nat.lt_of_add_lt_add_right h

private lemma degree_budget (r : Fin l → ℕ) (w : Choices r) (hw : valid r w) :
    (∑ i, (orderAt r w i - 1)) ≤ ∑ i, r i := by
  by_cases h : w = fun _ _ => none
  · simp [h, orderAt, incoming, outgoing, gain, loss]
  · exact (strict_budget r w hw h).le

/-- 在任意系数环中组合单循环级数，以便对换元和求值统一处理。 -/
private def build (r : Fin l → ℕ) (c : ℂ →+* R) (A : Fin l → PowerSeries R) : R :=
  open Classical in
  c ((signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹) *
    ∑ w : Choices r, if valid r w then
      c (weight r w) * ∏ i, PowerSeries.coeff (orderAt r w i) (A i) else 0

private def family (r : Fin l → ℕ) (k : ℕ) : P k :=
  build r C (fun i => cycleSeries X (r i))

private def piece (r : Fin l → ℕ) (k : ℕ) (w : Choices r) : P k :=
  open Classical in
  if valid r w then C (weight r w) * ∏ i,
    PowerSeries.coeff (orderAt r w i) (cycleSeries X (r i)) else 0

private lemma map_family (r : Fin l → ℕ) (f : P k →+* R) (c : ℂ →+* R)
    (hc : ∀ z, f (C z) = c z) :
    f (family r k) = build r c (fun i => cycleSeries (fun t => f (X t)) (r i)) := by
  classical
  simp only [family, build, map_mul, map_sum, map_prod, apply_ite f, map_zero, hc,
    ← PowerSeries.coeff_map, map_cycle]

private lemma degree_piece (r : Fin l → ℕ) (k : ℕ) (w : Choices r) (hw : valid r w) :
    (piece r k w).totalDegree ≤ ∑ i, (orderAt r w i - 1) := by
  rw [piece, if_pos hw]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun i _ => bounded_cycle k _ _

private lemma bound_family (r : Fin l → ℕ) (k : ℕ) :
    (family r k).totalDegree ≤ ∑ i, r i := by
  classical
  change (C _ * ∑ w, piece r k w).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun w _ => ?_
  by_cases hw : valid r w
  · exact (degree_piece r k w hw).trans (degree_budget r w hw)
  · simp [piece, hw]

private lemma stable_family (r : Fin l → ℕ) (k : ℕ) :
    restrictShifted (family r (k+1)) = family r k := by
  let g : Fin (k+1) → P k := Fin.lastCases (C (-((k : ℂ) + 1))) X
  refine (map_family r (bind₁ g).toRingHom C (bind₁_C_right g)).trans ?_
  have h (a : ℕ) : cycleSeries g a = cycleSeries (X : Fin k → P k) a :=
    pad_cycle _ _ (fun i => Fin.lastCases_castSucc i) (by simp [g]) a
  have hg (t : Fin (k+1)) : (bind₁ g).toRingHom (X t) = g t := bind₁_X_right g t
  simp only [hg, h, family]

private lemma pad_shape {m : ℕ} (shape : Nat.Partition m) (hk : shape.parts.card ≤ k)
    (a : ℕ) : cycleSeries (shifted shape k) a =
      cycleSeries (shifted shape shape.parts.card) a := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine (pad_cycle _ (shifted shape k) (fun _ => rfl) ?_ a).trans ih
    simp [shifted, rowLength, hk]

private abbrev monoIdx (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

private lemma lower_zero (p : P 1) {n : ℕ} (h : p.totalDegree < n) :
    coeff (monoIdx n) p = 0 :=
  coeff_eq_zero_of_totalDegree_lt <| h.trans_eq (Finsupp.sum_single_index (h := fun _ e => e) rfl).symm

private lemma shift_top (j n : ℕ) :
    coeff (monoIdx n) ((X 0 + (j : P 1)) ^ n) = 1 := by
  simp only [add_pow, coeff_sum, ← C_eq_coe_nat, ← map_pow, mul_assoc,
    mul_comm (X (0 : Fin 1) ^ _), coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp

private def top (A : PowerSeries (P 1)) (n : ℕ) : ℂ :=
  coeff (monoIdx n) (PowerSeries.coeff (n+1) A)

/-- 两个级数都取正次项时，次数至少降低二，故对首项没有贡献。 -/
private lemma top_mul {A B : PowerSeries (P 1)} (ha : bounded A) (hb : bounded B)
    (hA : PowerSeries.coeff 0 A = 1) (hB : PowerSeries.coeff 0 B = 1)
    (n : ℕ) : top (A * B) (n+1) = top A (n+1) + top B (n+1) := by
  unfold top
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ']
  simp only [hA, hB, one_mul, mul_one, coeff_add, coeff_sum]
  rw [Finset.sum_eq_zero, add_zero, add_comm]
  intro u hu
  simp at hu
  refine lower_zero _ <| (totalDegree_mul _ _).trans_lt ?_
  have := ha (u.1+1)
  have := hb (u.2+1)
  omega

private lemma top_h (j n : ℕ) :
    top (hSeries (X : Fin 1 → P 1) j) (n+1) = -1 := by
  have hb : (((1 : ℕ) : P 1) - j).totalDegree = 0 := by
    simp only [← C_eq_coe_nat, ← map_sub, totalDegree_C]
  unfold top hSeries
  rw [Fin.prod_univ_one, add_mul, one_mul, mul_assoc, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_add, lower_zero (_ * _), add_zero]
  · rw [rowFactor, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero _), coeff_neg]
    exact congrArg _ (shift_top j (n+1))
  · have := bounded_row (0 : Fin 1) j (n+1)
    refine (totalDegree_mul _ _).trans_lt ?_
    omega

private lemma top_cycle (a n : ℕ) :
    top (cycleSeries (X : Fin 1 → P 1) a) (n+1) = -(a : ℂ) := by
  induction a with
  | zero => simp [top, cycleSeries, PowerSeries.coeff_one]
  | succ a ih =>
    rw [cycleSeries, Finset.prod_range_succ]
    refine (top_mul (bounded_cycle 1 a) (bounded_h 1 a) (by simp [cycleSeries, hSeries, rowFactor])
      (by simp [hSeries, rowFactor]) n).trans ?_
    rw [top_h, ih, Nat.cast_succ]
    ring

private lemma exact_cycle (a : ℕ) (ha : a ≠ 0) :
    (PowerSeries.coeff (a+1) (cycleSeries (X : Fin 1 → P 1) a)).totalDegree = a := by
  refine le_antisymm (by simpa using bounded_cycle 1 a (a+1)) ?_
  by_contra! h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha
  have htop := top_cycle (b+1) b
  rw [top, lower_zero _ h] at htop
  exact ha (Nat.cast_eq_zero.mp (neg_eq_zero.mp htop.symm))

private lemma exact_prod (r : Fin l → ℕ) (hr : ∀ i, r i ≠ 0) (s : Finset (Fin l)) :
    (∏ i ∈ s, PowerSeries.coeff (r i + 1) (cycleSeries (X : Fin 1 → P 1) (r i))).totalDegree =
      ∑ i ∈ s, r i := by
  have h i := exact_cycle (r i) (hr i)
  have h0 i : PowerSeries.coeff (r i + 1) (cycleSeries (X : Fin 1 → P 1) (r i)) ≠ 0 :=
    fun e => hr i <| by rw [← h i, e, totalDegree_zero]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      totalDegree_mul_of_isDomain (h0 i) (Finset.prod_ne_zero_iff.mpr fun j _ => h0 j), ih, h]

/-- 只有所有二元因子都取常数项才达到次数上界。 -/
private lemma exact_family (r : Fin l → ℕ) (hr : ∀ i, 2 ≤ r i) :
    (family r 1).totalDegree = ∑ i, r i := by
  classical
  refine le_antisymm (bound_family r 1) ?_
  have hn i : r i ≠ 0 := by have := hr i; omega
  have hc : (signedLengths r)⁻¹ * (zFactor r : ℂ)⁻¹ ≠ 0 := by
    simp [signedLengths, zFactor, Finset.prod_eq_zero_iff, hn, Nat.factorial_ne_zero]
  let w₀ : Choices r := fun _ _ => none
  have hmain : (piece r 1 w₀).totalDegree = ∑ i, r i := by
    simpa [w₀, piece, valid, weight, interaction, orderAt, incoming, outgoing, gain, loss] using
      exact_prod r hn Finset.univ
  have hlt : (∑ w ∈ Finset.univ.erase w₀, piece r 1 w).totalDegree ≤ ∑ i, r i - 1 := by
    refine totalDegree_finsetSum_le fun w hw => ?_
    by_cases hv : valid r w
    · have := degree_piece r 1 w hv
      have := strict_budget r w hv (Finset.ne_of_mem_erase hw)
      omega
    · simp [piece, hv]
  have h := totalDegree_sub (∑ w, piece r 1 w) (∑ w ∈ Finset.univ.erase w₀, piece r 1 w)
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ w₀), sub_sub_cancel] at h hlt
  change _ ≤ (C _ * ∑ w, piece r 1 w).totalDegree
  rw [C_mul', totalDegree, support_smul_eq hc, ← totalDegree]
  omega

private lemma eval_family (r : Fin l → ℕ) (m : ℕ) (hm : (∑ i, r i) ≤ m)
    (shape : Nat.Partition m) (k : ℕ) (hk : shape.parts.card ≤ k) :
    eval (shifted shape k) (family r k) = classSize m r * characterRatio shape r := by
  refine (map_family r (eval (shifted shape k)) (RingHom.id ℂ) (fun z => eval_C z)).trans ?_
  simp only [eval_X, pad_shape shape hk]
  have hn : (m.descFactorial (∑ i, r i) : ℂ) ≠ 0 := by
    simpa [Nat.descFactorial_eq_zero_iff_lt] using hm
  change _⁻¹ * _⁻¹ * residue r (shifted shape _) = _
  unfold classSize characterRatio
  field_simp

end
end OMA.S_mo_325212_c2

open MvPolynomial OMA.S_mo_325212_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_325212_c2.main := by
  intro l r hr
  refine ⟨family r, bound_family r, exact_family r hr, fun k τ => ?_, stable_family r, eval_family r⟩
  refine (map_family r (rename τ).toRingHom C (rename_C τ)).trans ?_
  have h (t : Fin k) : (rename τ : P k →ₐ[ℂ] P k).toRingHom (X t) = X (τ t) := rename_X τ t
  simp only [h, cycleSeries, hSeries, fun j : ℕ => Equiv.prod_comp τ fun i => rowFactor (X i + (j : P k)),
    family, build]
