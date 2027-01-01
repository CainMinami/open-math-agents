import OMAStatements.S_mo_127043_c2
-- mo-127043-c2 2027-01-01T15:33:09Z 141f8d2a4082ca9e63d729975616076c31384d72
-- Model: GPT-6
open OMA.S_mo_127043_c2 Finset PowerSeries

private lemma OMA.convolutionCoeff {N : ℕ} (x : Fin N → ℚ) (n : ℕ) :
    (n.factorial : ℚ) * coeff n (rescale (-complete x 1) (exp ℚ) * completeSeries x) =
      ∑ k ∈ range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
        (complete x 1)^(n-k) * complete x k := by
  rw [mul_comm (rescale _ _), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro k hk
  have h := Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ (mem_range.mp hk))
  simp only [completeSeries, coeff_mk, coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply]
  rw [← h, Nat.cast_mul, neg_eq_neg_one_mul (complete x 1), mul_pow]
  field_simp

private lemma OMA.series_iff_convolution {N : ℕ} (x : Fin N → ℚ) :
    charSeries x = rescale (-complete x 1) (exp ℚ) * completeSeries x ↔
    ∀ n : ℕ, (∑ a ∈ shapes n N, d a * schur x a) =
      ∑ k ∈ range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
        (complete x 1)^(n-k) * complete x k := by
  simp_rw [← OMA.convolutionCoeff]
  constructor
  · intro h n
    rw [← h, charSeries, coeff_mk, mul_div_cancel₀ _ (by positivity)]
  · intro h
    ext n
    rw [charSeries, coeff_mk, h, mul_div_cancel_left₀ _ (by positivity)]

private lemma OMA.exponential_iff_recurrence {N : ℕ} (x : Fin N → ℚ) (s : PowerSeries ℚ) :
    s = formalExp (powerExponent x) ↔
    coeff 0 s = 1 ∧ ∀ n : ℕ, (n+1:ℚ) * coeff (n+1) s =
      ∑ i ∈ range (n+1), coeff i s *
        (if i < n then ∑ j, x j ^ (n-i+1) else 0) := by
  let g := powerExponent x
  have hg : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [g, powerExponent]
  have hs := HasSubst.of_constantCoeff_zero hg
  have hz : coeff 0 (formalExp g) = 1 := by
    rw [formalExp, coeff_subst' hs, finsum_eq_single _ 0]
    · simp [coeff_exp]
    · intro i hi
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hi, smul_zero]
  have hd (m : ℕ) : coeff m (derivative ℚ g) =
      if 0 < m then ∑ j, x j ^ (m+1) else 0 := by
    rw [coeff_derivative]
    simp only [g, powerExponent, coeff_mk, Nat.cast_add, Nat.cast_one]
    split_ifs <;> first | omega | simp | field_simp
  have hr (n : ℕ) : (n+1:ℚ) * coeff (n+1) (formalExp g) =
      ∑ i ∈ range (n+1), coeff i (formalExp g) *
        (if i < n then ∑ j, x j ^ (n-i+1) else 0) := by
    have h := congrArg (coeff n) (derivative_subst (f:=exp ℚ) hs)
    rw [derivative_exp, coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa [formalExp, hd, Nat.sub_pos_iff_lt, mul_comm] using h
  constructor
  · rintro rfl
    exact ⟨hz, hr⟩
  · rintro ⟨h0,h⟩
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0.trans hz.symm
      | succ n =>
        apply mul_left_cancel₀ (show (n+1:ℚ) ≠ 0 by positivity)
        rw [h, hr]
        exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]

open scoped Classical
noncomputable section
namespace OMA
/-- Generating function of weakly increasing words with letters at least r. -/
private def tailH {N : ℕ} (x : Fin N → ℚ) (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ∑ f : Fin k → Fin N,
    if Monotone f ∧ ∀ j, r ≤ (f j).val then ∏ j, x (f j) else 0

private def geomQ (a : ℚ) : PowerSeries ℚ := PowerSeries.mk (fun n => a^n)

private lemma tailH_step {N : ℕ} (x : Fin N → ℚ) (r : Fin N) :
    tailH x r.val = tailH x (r.val+1) * geomQ (x r) := by
  have inv : geomQ (x r) * (1 - C (x r) * X) = 1 := by
    rw [mul_sub, mul_one, ← mul_assoc]
    ext n
    cases n with
    | zero => simp [geomQ]
    | succ n => simp [coeff_succ_mul_X, coeff_mul_C, geomQ, pow_succ]
  suffices h : tailH x r.val * (1 - C (x r) * X) = tailH x (r.val+1) by
    rw [← h, mul_assoc, mul_comm _ (geomQ _), inv, mul_one]
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_iff_eq_add]
  ext n
  cases n with
  | zero => simp [tailH]
  | succ n =>
    rw [map_add, coeff_succ_mul_X, coeff_mul_C]
    simp only [tailH, coeff_mk]
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin N)), Fintype.sum_prod_type,
      sum_comm, sum_mul]
    apply sum_congr rfl
    intro f _
    have mono (i : Fin N) :
        Monotone (Fin.cons (α:=fun _ : Fin (n+1) => Fin N) i f) ↔
          Monotone f ∧ ∀ j, i ≤ f j := by
      constructor
      · intro h
        exact ⟨fun a b hab => by simpa using h (Fin.succ_le_succ_iff.mpr hab),
          fun j => by simpa using h (Fin.zero_le j.succ)⟩
      · rintro ⟨h,h'⟩ a b hab
        cases a using Fin.cases <;> cases b using Fin.cases <;> simp at hab ⊢
        · exact h' _
        · exact h hab
    have low (i : Fin N) (t : ℕ) :
        (∀ j, t ≤ (Fin.cons (α:=fun _ : Fin (n+1) => Fin N) i f j).val) ↔
          t ≤ i.val ∧ ∀ j, t ≤ (f j).val := by
      rw [Fin.forall_fin_succ]; simp
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, mono, low]
    rw [sum_eq_single r]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.le_def, le_refl, true_and,
        Nat.not_succ_le_self, false_and, and_false, if_false, sub_zero, and_assoc, and_self]
      split <;> ring
    · intro i _ hi
      have hh : i.val ≠ r.val := fun e => hi (Fin.ext e)
      by_cases hl : r.val ≤ i.val
      · have hl' : r.val+1 ≤ i.val := by omega
        have hiff : (Monotone f ∧ ∀ j, i ≤ f j) ∧ r.val ≤ i.val ∧ (∀ j, r.val ≤ (f j).val) ↔
            (Monotone f ∧ ∀ j, i ≤ f j) ∧ r.val+1 ≤ i.val ∧ (∀ j, r.val+1 ≤ (f j).val) := by
          exact ⟨fun h => ⟨h.1, hl', fun j => hl'.trans (h.1.2 j)⟩,
            fun h => ⟨h.1, hl, fun j => hl.trans (h.1.2 j)⟩⟩
        simp only [hiff, sub_self]
      · simp [hl, show ¬r.val+1 ≤ i.val by omega]
    · simp

private lemma complete_derivative {N : ℕ} (x : Fin N → ℚ) :
    derivative ℚ (completeSeries x) = completeSeries x *
      PowerSeries.mk (fun n => ∑ j, x j ^ (n+1)) := by
  let P (r : ℕ) := PowerSeries.mk fun n => ∑ j : Fin N, if r ≤ j.val then x j ^ (n+1) else 0
  have H (r : ℕ) (hr : r ≤ N) : derivative ℚ (tailH x r) = tailH x r * P r := by
    induction hr using Nat.decreasingInduction with
    | self =>
      have he : tailH x N = 1 := by
        ext n
        cases n with
        | zero => simp [tailH, Monotone]
        | succ n =>
          have hf (f : Fin (n+1) → Fin N) : ¬∀ j, N ≤ (f j).val :=
            fun h => (f 0).isLt.not_ge (h 0)
          simp [tailH, hf]
      have hp : P N = 0 := by
        ext n
        simp [P, show ∀ i : Fin N, ¬N ≤ i.val from fun i => i.isLt.not_ge]
      simp [he, hp]
    | of_succ r hr ih =>
      let i : Fin N := ⟨r, hr⟩
      have hp : P r = P (r+1) + C (x i) * geomQ (x i) := by
        ext n
        simp only [P, coeff_mk, map_add, coeff_C_mul, geomQ]
        rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single i]
        · simp [i, pow_succ, mul_comm]
        · intro j _ hj
          have h : j.val ≠ r := fun e => hj (Fin.ext e)
          split_ifs <;> first | exact sub_self _ | omega
        · simp
      have hd : derivative ℚ (geomQ (x i)) = geomQ (x i) * (C (x i) * geomQ (x i)) := by
        ext n
        rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [geomQ, coeff_mk, coeff_C_mul]
        trans ∑ _k ∈ range (n+1), (x i)^(n+1)
        · simp [mul_comm]
        · apply sum_congr rfl
          intro k hk
          rw [← mul_assoc, ← pow_succ, ← pow_add, show k+1+(n-k) = n+1 by simp at hk; omega]
      rw [tailH_step x i, Derivation.leibniz, hd, hp]
      change derivative ℚ (tailH x (i.val+1)) = _ at ih
      rw [ih, smul_eq_mul, smul_eq_mul]
      ring
  have h0 : tailH x 0 = completeSeries x := by ext n; simp [tailH, completeSeries, complete]
  simpa [h0, P] using H 0 (Nat.zero_le _)

private lemma product_eq_formalExp {N : ℕ} (x : Fin N → ℚ) :
    rescale (-complete x 1) (exp ℚ) * completeSeries x = formalExp (powerExponent x) := by
  let a := complete x 1
  let E := rescale (-a) (exp ℚ)
  let H := completeSeries x
  let P := PowerSeries.mk (fun n => ∑ j, x j ^ (n+1))
  have ha : a = ∑ j, x j := by
    have hm (f : Fin 1 → Fin N) : Monotone f := fun i j _ => by rw [Subsingleton.elim i j]
    simp only [a, complete, hm, if_true, Fin.prod_univ_one]
    exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)) x
  have he : derivative ℚ E = C (-a) * E := by
    ext n
    rw [coeff_derivative, coeff_C_mul]
    simp only [E, coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have hp (m : ℕ) : coeff m (P + C (-a)) =
      if 0 < m then ∑ j, x j ^ (m+1) else 0 := by
    cases m <;> simp [P, ha]
  have hd : derivative ℚ (E * H) = E * H * (P + C (-a)) := by
    have hh : derivative ℚ H = H * P := complete_derivative x
    rw [Derivation.leibniz, hh, he, smul_eq_mul, smul_eq_mul]
    ring
  apply (exponential_iff_recurrence x _).mpr
  constructor
  · rw [coeff_mul]
    simp [coeff_rescale, coeff_exp, completeSeries, complete, Monotone]
  · intro n
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, coeff_mul n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [hp, Nat.sub_pos_iff_lt, mul_comm (coeff (n+1) (E*H))] using h

end OMA
end

open Equiv
namespace OMA
private lemma chi_permute {n N : ℕ} (a : Exponents n N) (p : Perm (Fin n)) (τ : Perm (Fin N)) :
    chi (n:=n) (a ∘ τ) p = eps τ * chi a p := by
  unfold chi
  rw [← Equiv.sum_comp (Equiv.mulRight τ) _, mul_sum]
  apply sum_congr rfl
  intro σ _
  change eps (σ * τ) * _ = _
  have he : eps (σ * τ) = eps τ * eps σ := by simp [eps, mul_comm]
  rw [he, mul_assoc]
  congr 2
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) τ.symm) _]
  apply sum_congr rfl
  intro f _
  have hc (i : Fin N) : count (τ.symm ∘ f) i = count f (τ i) := by
    simp [count, Equiv.symm_apply_eq]
  have hf : (τ.symm ∘ f) ∘ p = τ.symm ∘ f ↔ f ∘ p = f := by
    rw [Function.comp_assoc]; exact τ.symm.injective.comp_left.eq_iff
  change (if (τ.symm ∘ f) ∘ p = τ.symm ∘ f ∧ _ then _ else _) = _
  simp only [hf, show (Equiv.arrowCongr (Equiv.refl (Fin n)) τ.symm) f = τ.symm ∘ f from rfl,
    hc, Function.comp_apply]
  apply if_congr _ rfl rfl
  exact and_congr_right fun _ => (τ.surjective.forall (p:=fun i => count f i + (σ i : ℕ) = (a i : ℕ))).symm

private lemma chi_zero_collision {n N : ℕ} (b : Exponents n N) (p : Perm (Fin n))
    (hb : ¬Function.Injective b) : chi b p = 0 := by
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨i,j,h,ne⟩ := hb
  have he : b ∘ swap i j = b := by
    funext k
    by_cases hi : k = i
    · simp [hi,h]
    by_cases hj : k = j
    · simp [hj,h]
    simp [swap_apply_of_ne_of_ne hi hj]
  have hh := chi_permute b p (swap i j)
  rw [he, show eps (swap i j) = -1 by simp [eps, Perm.sign_swap ne]] at hh
  linarith

private lemma chi_degree {n N : ℕ} (b : Exponents n N) (p : Perm (Fin n)) (h : chi b p ≠ 0) :
    (∑ i, (b i : ℕ)) = n + ∑ i : Fin N, (i : ℕ) := by
  by_contra hn
  apply h
  unfold chi
  apply sum_eq_zero
  intro σ _
  suffices hh : ∀ f : Fin n → Fin N, ¬∀ i, count f i + (σ i : ℕ) = (b i : ℕ) by simp [hh]
  intro f hf
  apply hn
  simp_rw [← hf]
  rw [sum_add_distrib, Equiv.sum_comp σ (fun i => (i : ℕ))]
  simp [count, sum_card_fiberwise_eq_card_filter]

/-- Sort distinct exponent tuples. Repeated entries contribute zero by antisymmetry. -/
private lemma sum_sorted_alternants {n N : ℕ} (x : Fin N → ℚ) (p : Perm (Fin n)) :
    (∑ a ∈ shapes n N, chi a p * alt x a) =
      ∑ b : Exponents n N, chi b p * ∏ i, x i ^ (b i : ℕ) := by
  let S := (univ : Finset (Exponents n N)).filter fun b : Exponents n N =>
    Function.Injective b ∧ (∑ i, (b i : ℕ)) = n + ∑ i : Fin N, (i : ℕ)
  have he (a : Exponents n N) (ha : StrictMono a) (τ : Perm (Fin N)) :
      τ⁻¹ = Tuple.sort (a ∘ τ) := by
    apply Tuple.eq_sort_iff.mpr
    simp [ha.monotone, Function.comp_def, ha.injective.eq_iff]
    exact fun i j h e => False.elim (h.ne e)
  unfold alt
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (by
    intro b hb hh
    have hz : chi b p = 0 := by
      by_contra h
      exact hh (mem_filter.mpr ⟨hb, Classical.byContradiction fun hn => h (chi_zero_collision b p hn), chi_degree b p h⟩)
    rw [hz, zero_mul])]
  symm
  apply sum_bij (fun z _ => z.1 ∘ z.2)
  · rintro ⟨a,τ⟩ hz
    obtain ⟨_,ha,hs⟩ := mem_filter.mp (mem_product.mp hz).1
    exact mem_filter.mpr ⟨mem_univ _, ha.injective.comp τ.injective,
      (Equiv.sum_comp τ (fun i => (a i : ℕ))).trans hs⟩
  · rintro ⟨a,τ⟩ ha ⟨b,σ⟩ hb h
    change a ∘ τ = b ∘ σ at h
    have ht := he a (mem_filter.mp (mem_product.mp ha).1).2.1 τ
    rw [h, ← he b (mem_filter.mp (mem_product.mp hb).1).2.1 σ] at ht
    have := inv_injective ht
    subst σ
    exact Prod.ext (funext fun i => by simpa using congrFun h (τ.symm i)) rfl
  · intro b hb
    obtain ⟨_,hi,hs⟩ := mem_filter.mp hb
    let τ := Tuple.sort b
    refine ⟨(b ∘ τ, τ⁻¹), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, mem_univ _⟩, ?_⟩
    · exact (Tuple.monotone_sort b).strictMono_of_injective (hi.comp τ.injective)
    · exact (Equiv.sum_comp τ (fun i => (b i : ℕ))).trans hs
    · funext i; simp
  · rintro ⟨a,τ⟩ _
    dsimp only
    rw [chi_permute]
    simp only [Function.comp_apply]
    ring

private lemma frobenius_coloring {n N : ℕ} (x : Fin N → ℚ) (hx : Function.Injective x) (p : Perm (Fin n)) :
    (∑ a ∈ shapes n N, chi a p * schur x a) =
      ∑ f : Fin n → Fin N, if f ∘ p = f then ∏ i, x i ^ count f i else 0 := by
  simp only [schur, ← mul_div_assoc, ← sum_div, sum_sorted_alternants]
  apply (div_eq_iff (Matrix.det_vandermonde_ne_zero_iff.mpr hx)).mpr
  have det : (Matrix.vandermonde x).det = ∑ σ : Perm (Fin N), eps σ * ∏ i, x i ^ (σ i : ℕ) := by
    rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Perm (Fin N))) (fun σ => eps σ * ∏ i, x i ^ (σ i : ℕ))]
    apply sum_congr rfl
    intro σ _
    simp only [Equiv.inv_apply, eps, Perm.sign_inv, Matrix.vandermonde_apply]
    congr 1
    rw [← Equiv.prod_comp σ (fun i => x i ^ (σ⁻¹ i : ℕ))]
    simp
  rw [det, mul_sum]
  simp only [chi, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  let b : Exponents n N := fun i => ⟨count f i + (σ i).val, Nat.add_lt_add_of_le_of_lt
    (by simpa [count] using card_filter_le univ (fun j => f j = i)) (σ i).isLt⟩
  rw [sum_eq_single b]
  · have hb (i : Fin N) : count f i + (σ i).val = (b i).val := rfl
    by_cases h : f ∘ p = f
    · simp only [h, hb, implies_true, and_self, if_true]
      simp only [b, pow_add, prod_mul_distrib]
      ring
    · simp [h]
  · intro a _ ha
    have hh : ¬∀ i, count f i + (σ i : ℕ) = (a i : ℕ) :=
      fun h => ha (funext fun i => Fin.ext (h i).symm)
    simp [hh]
  · simp

private lemma derangement_sum {n N : ℕ} (x : Fin N → ℚ) (hx : Function.Injective x) :
    (∑ a ∈ shapes n N, d a * schur x a) =
      ∑ f : Fin n → Fin N,
        (Fintype.card {p : derangements (Fin n) // f ∘ p.val = f} : ℚ) *
          ∏ i, x i ^ count f i := by
  simp only [d, sum_mul]
  rw [sum_comm]
  simp_rw [frobenius_coloring x hx]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul]

private lemma fiber_derangements {n N : ℕ} (f : Fin n → Fin N) :
    Fintype.card {p : derangements (Fin n) // f ∘ p.val = f} =
      ∏ i, numDerangements (count f i) := by
  let A := {p : derangements (Fin n) // f ∘ p.val = f}
  let B := ∀ i, derangements {j // f j = i}
  let R : A → B := fun p i =>
    ⟨p.val.val.subtypePerm (p:=fun j => f j = i) (fun j => by
      rw [show f (p.val.val j) = f j from congrFun p.property j]),
     fun j h => p.val.property j.val (congrArg Subtype.val h)⟩
  have hb : Function.Bijective R := by
    constructor
    · intro p q h
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro j
      exact congrArg (fun z : derangements {k // f k = f j} => (z.val ⟨j,rfl⟩).val) (congrFun h (f j))
    · intro g
      let e := sigmaFiberEquiv f
      let p := (e.symm.trans (Equiv.sigmaCongrRight fun i => (g i).val)).trans e
      have hp (i) (j : {k // f k = i}) : p j.val = ((g i).val j).val := by
        obtain ⟨j,rfl⟩ := j
        rfl
      have hne : p ∈ derangements (Fin n) := by
        intro j h
        exact (g (f j)).property ⟨j,rfl⟩ (Subtype.ext h)
      have hf : f ∘ p = f := funext fun j => ((g (f j)).val ⟨j,rfl⟩).property
      refine ⟨⟨⟨p,hne⟩,hf⟩, funext fun i => Subtype.ext (Equiv.ext fun j => Subtype.ext ?_)⟩
      exact hp i j
  rw [Fintype.card_congr (Equiv.ofBijective R hb)]
  simp only [B, Fintype.card_pi, card_derangements_eq_numDerangements]
  simp [Fintype.card_subtype, count]

/-- Ordering every color class is equivalent to labeling the disjoint union of the classes. -/
private lemma coloring_multiplicity {n N : ℕ} (c : Fin N → ℕ) (hc : ∑ i, c i = n) :
    (univ.filter fun f : Fin n → Fin N => count f = c).card * (∏ i, (c i).factorial) =
      n.factorial := by
  let D := Σ i, Fin (c i)
  let A := {f : Fin n → Fin N // count f = c}
  let B := fun f : A => ∀ i, {j // f.val j = i} ≃ Fin (c i)
  let R : (Σ f : A, B f) → (Fin n ≃ D) := fun z =>
    (sigmaFiberEquiv z.1.val).symm.trans (Equiv.sigmaCongrRight z.2)
  have hb : Function.Bijective R := by
    constructor
    · rintro ⟨f,g⟩ ⟨f',g'⟩ h
      have hf : f = f' := Subtype.ext (funext fun j => congrArg Sigma.fst (DFunLike.congr_fun h j))
      subst f'
      congr 1
      funext i
      apply Equiv.ext
      rintro ⟨j,rfl⟩
      exact eq_of_heq (Sigma.mk.inj (DFunLike.congr_fun h j)).2
    · intro e
      let f := fun j => (e j).1
      let g (i) : {j // f j = i} ≃ Fin (c i) :=
        { toFun := fun j => j.property ▸ (e j.val).2
          invFun := fun k => ⟨e.symm ⟨i,k⟩, by simp [f]⟩
          left_inv := by
            rintro ⟨j,rfl⟩
            apply Subtype.ext
            exact e.symm_apply_apply j
          right_inv := by
            intro k
            have aux (z : D) (hz : z = ⟨i,k⟩) (hh : z.1 = i) : (hh ▸ z.2 : Fin (c i)) = k := by subst z; rfl
            exact aux _ (e.apply_symm_apply ⟨i,k⟩) _ }
      have hf : count f = c := by
        funext i
        simpa [Fintype.card_subtype, count] using Fintype.card_congr (g i)
      exact ⟨⟨⟨f,hf⟩,g⟩, Equiv.ext fun j => rfl⟩
  have hD : Fintype.card D = n := by simp [D, Fintype.card_sigma, hc]
  let e := Fintype.equivOfCardEq (α:=Fin n) (β:=D) (by simp [hD])
  have h := Fintype.card_congr ((Equiv.ofBijective R hb).trans (Equiv.equivCongr (Equiv.refl _) e.symm))
  have hB (f : A) : Fintype.card (B f) = ∏ i, (c i).factorial := by
    unfold B
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    let u := Fintype.equivOfCardEq (α:={j // f.val j = i}) (β:=Fin (c i))
      (by simpa [Fintype.card_subtype, count] using congrFun f.property i)
    rw [Fintype.card_congr (Equiv.equivCongr u (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_sigma] at h
  simp_rw [hB] at h
  simpa [A, Fintype.card_subtype, Fintype.card_perm] using h

private lemma single_color_coeff (a : ℚ) (n : ℕ) :
    coeff n (rescale (-a) (exp ℚ) * geomQ a) =
      (numDerangements n : ℚ) * a^n / n.factorial := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (numDerangements n : ℚ) =
      ∑ k ∈ range (n+1), (-1:ℚ)^k * (Nat.ascFactorial (k+1) (n-k) : ℚ) := by
    exact_mod_cast numDerangements_sum n
  rw [h, sum_mul, sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (k.factorial : ℚ) * (Nat.ascFactorial (k+1) (n-k) : ℚ) = n.factorial := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (n-k)).trans (by rw [Nat.add_sub_of_le hkn])
  simp only [coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, geomQ, coeff_mk]
  rw [neg_eq_neg_one_mul a, mul_pow, show a^n = a^k * a^(n-k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  field_simp
  linear_combination a^k * a^(n-k) * (-he)

private lemma product_colors {N : ℕ} (x : Fin N → ℚ) :
    (∏ i, rescale (-x i) (exp ℚ) * geomQ (x i)) =
    rescale (-complete x 1) (exp ℚ) * completeSeries x := by
  have ha : complete x 1 = ∑ j, x j := by
    have hm (f : Fin 1 → Fin N) : Monotone f := fun i j _ => by rw [Subsingleton.elim i j]
    simp only [complete, hm, if_true, Fin.prod_univ_one]
    exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)) x
  have he (s : Finset (Fin N)) :
      (∏ i ∈ s, rescale (-x i) (exp ℚ)) = rescale (-(∑ i ∈ s, x i)) (exp ℚ) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty, sum_empty, neg_zero]
      ext n
      cases n <;> simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, ih, exp_mul_exp_eq_exp_add, neg_add]
  have hh (r : ℕ) (hr : r ≤ N) : tailH x r = ∏ i : Fin N with r ≤ i.val, geomQ (x i) := by
    induction hr using Nat.decreasingInduction with
    | self =>
      simp only [show ∀ i : Fin N, ¬N ≤ i.val from fun i => i.isLt.not_ge, filter_false, prod_empty]
      ext n
      cases n with
      | zero => simp [tailH, Monotone]
      | succ n =>
        have hf (f : Fin (n+1) → Fin N) : ¬∀ j, N ≤ (f j).val :=
          fun h => (f 0).isLt.not_ge (h 0)
        simp [tailH, hf]
    | of_succ r hr ih =>
      let i : Fin N := ⟨r, hr⟩
      have hs : (univ.filter fun j : Fin N => r ≤ j.val) =
          insert i (univ.filter fun j : Fin N => r+1 ≤ j.val) := by
        ext j; simp [i, Fin.ext_iff]; omega
      rw [hs, prod_insert (by simp [i]), ← ih, mul_comm, tailH_step x i]
  rw [prod_mul_distrib, he, ha]
  congr 1
  simpa [show tailH x 0 = completeSeries x by ext n; simp [tailH, completeSeries, complete]] using (hh 0 (Nat.zero_le _)).symm

/-- Group colorings by their multiplicities and extract a coefficient of the product. -/
private lemma character_product {N : ℕ} (x : Fin N → ℚ) (hx : Function.Injective x) :
    charSeries x = rescale (-complete x 1) (exp ℚ) * completeSeries x := by
  rw [← product_colors]
  ext n
  rw [charSeries, coeff_mk, derangement_sum x hx, coeff_prod]
  simp_rw [fiber_derangements, single_color_coeff]
  let g := fun f : Fin n → Fin N => Finsupp.equivFunOnFinite.symm (count f)
  have hg (f : Fin n → Fin N) (_ : f ∈ univ) : g f ∈ finsuppAntidiag univ n := by
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    change (∑ i, count f i) = n
    simp [count, sum_card_fiberwise_eq_card_filter]
  rw [← sum_fiberwise_of_maps_to hg, sum_div]
  apply sum_congr rfl
  intro c hc
  let S := univ.filter fun f : Fin n → Fin N => count f = ⇑c
  have he : (univ.filter fun f => g f = c) = S := by
    ext f
    simp [S, g, Equiv.symm_apply_eq]
    rfl
  rw [he]
  have hs : (S.card : ℚ) * (∏ i, ((c i).factorial : ℚ)) = n.factorial := by
    exact_mod_cast coloring_multiplicity (n:=n) (⇑c) (mem_finsuppAntidiag.mp hc).1
  have ht (f : Fin n → Fin N) (hf : f ∈ S) : count f = ⇑c := (mem_filter.mp hf).2
  rw [sum_congr rfl (fun f hf => by
    show ((∏ i, numDerangements (count f i) : ℕ) : ℚ) * (∏ i, x i ^ count f i) =
      ((∏ i, numDerangements (c i) : ℕ) : ℚ) * (∏ i, x i ^ c i)
    rw [ht f hf]), sum_const, nsmul_eq_mul, Nat.cast_prod, prod_div_distrib, prod_mul_distrib]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← hs]
  ring

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_127043_c2.main := by
  constructor
  · intro n N _ x hx
    exact (series_iff_convolution x).mp (character_product x hx) n
  · intro N x hx
    exact ⟨character_product x hx, (character_product x hx).trans (product_eq_formalExp x)⟩
