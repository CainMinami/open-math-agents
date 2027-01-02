import OMAStatements.S_arxiv_2108_00226_c2
import Mathlib

namespace StringBound
open OMA.S_arxiv_2108_00226_c2 MvPolynomial Finset

/-- substitute the elementary symmetric polynomials -/
noncomputable def E (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1))

lemma E_inj (n : ℕ) : Function.Injective (E n) := by
  intro p q h
  apply esymmAlgHom_fin_injective ℚ (le_refl n)
  apply Subtype.ext
  rw [esymmAlgHom_apply, esymmAlgHom_apply]; exact h

lemma E_surj {n : ℕ} {A : MvPolynomial (Fin n) ℚ} (h : A.IsSymmetric) : ∃ q, E n q = A := by
  obtain ⟨q, hq⟩ := esymmAlgHom_fin_surjective ℚ (le_refl n) ⟨A, h⟩
  refine ⟨q, ?_⟩
  have := congrArg Subtype.val hq
  rw [esymmAlgHom_apply] at this; exact this

/-- weight of a monomial: `e_i` has weight `i` -/
def wt {n : ℕ} (μ : Fin n →₀ ℕ) : ℕ := ∑ i, (i.val + 1) * μ i

lemma esymm_hom (n k : ℕ) : (esymm (Fin n) ℚ k).IsHomogeneous k := by
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ _)
  simpa [(mem_powersetCard.1 ht).2] using h

lemma E_monomial_hom {n : ℕ} (μ : Fin n →₀ ℕ) (a : ℚ) : (E n (monomial μ a)).IsHomogeneous (wt μ) := by
  unfold E
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h := (isHomogeneous_C (Fin n) a).mul (IsHomogeneous.prod univ
    (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1) ^ μ i) (fun i => (i.val + 1) * μ i)
    (fun i _ => (esymm_hom n _).pow _))
  rw [zero_add] at h
  exact h

lemma E_comp {n : ℕ} (m : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    homogeneousComponent m (E n p) = E n (∑ μ ∈ p.support with wt μ = m, monomial μ (coeff μ p)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  rw [homogeneousComponent_of_mem (E_monomial_hom μ _)]
  simp only [eq_comm]

lemma wt_eq {n D : ℕ} {q : MvPolynomial (Fin n) ℚ} (h : (E n q).IsHomogeneous D) {μ : Fin n →₀ ℕ}
    (hμ : μ ∈ q.support) : wt μ = D := by
  by_contra hne
  have h1 := E_comp (wt μ) q
  rw [homogeneousComponent_of_mem h, if_neg hne, eq_comm,
    map_eq_zero_iff _ (E_inj n)] at h1
  have h2 := congrArg (coeff μ) h1
  rw [coeff_sum, sum_eq_single μ, coeff_monomial, if_pos rfl, coeff_zero] at h2
  · exact mem_support_iff.1 hμ h2
  · intro ν _ hν; rw [coeff_monomial, if_neg hν]
  · intro h; exact absurd (by simpa using mem_support_iff.1 hμ) h

/-- set the last of the variables `e_1, ..., e_{n+1}` to zero -/
noncomputable def cut (n : ℕ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℚ) X 0)

lemma coeff_cut (n : ℕ) (q : MvPolynomial (Fin (n + 1)) ℚ) (ν : Fin n →₀ ℕ) :
    coeff ν (cut n q) = coeff (ν.mapDomain Fin.castSucc) q := by
  have hinj : Function.Injective (Finsupp.mapDomain (M := ℕ) (Fin.castSucc (n := n))) :=
    Finsupp.mapDomain_injective (Fin.castSucc_injective n)
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
  | monomial μ a =>
    unfold cut
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [coeff_monomial]
    by_cases h : μ (Fin.last n) = 0
    · have hμ : μ = (Finsupp.equivFunOnFinite.symm fun i : Fin n => μ i.castSucc).mapDomain Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [h, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
        · rw [Finsupp.mapDomain_apply (Fin.castSucc_injective n)]; rfl
      have hp : ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℚ) ^ μ i.castSucc =
          monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n => μ i.castSucc) 1 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]; simp
      rw [h, pow_zero, mul_one, hp, algebraMap_eq, coeff_C_mul, coeff_monomial]
      conv_rhs => rw [hμ]
      by_cases h' : (Finsupp.equivFunOnFinite.symm fun i : Fin n => μ i.castSucc) = ν
      · rw [if_pos h', if_pos (by rw [h']), mul_one]
      · rw [if_neg h', if_neg (fun h => h' (hinj h)), mul_zero]
    · rw [zero_pow h, mul_zero, mul_zero, coeff_zero, if_neg]
      intro h'
      apply h
      rw [h', Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj

/-- set the first variable `x_1` to zero -/
noncomputable def drop (n : ℕ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  aeval (Fin.cons (α := fun _ => MvPolynomial (Fin n) ℚ) 0 X)

lemma coeff_drop (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℚ) (m : Fin n →₀ ℕ) :
    coeff m (drop n p) = coeff (m.cons 0) p := by
  rw [← finSuccEquiv_coeff_coeff]
  congr 1
  have : drop n = ((Polynomial.aeval (0 : MvPolynomial (Fin n) ℚ)).restrictScalars ℚ).comp
      (finSuccEquiv ℚ n).toAlgHom := by
    apply algHom_ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [drop, finSuccEquiv_X_zero]
    · simp [drop, finSuccEquiv_X_succ]
  rw [this]
  simp [Polynomial.coeff_zero_eq_aeval_zero]

lemma drop_esymm (n k : ℕ) : drop n (esymm (Fin (n + 1)) ℚ (k + 1)) = esymm (Fin n) ℚ (k + 1) := by
  unfold drop
  rw [aeval_esymm_eq_multiset_esymm]
  have h1 : (univ : Finset (Fin (n + 1))).val.map (Fin.cons (α := fun _ => MvPolynomial (Fin n) ℚ) 0 X) =
      0 ::ₘ (univ : Finset (Fin n)).val.map X := by
    rw [Fin.univ_succ]; simp
  rw [h1, esymm_eq_multiset_esymm]
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  simp

lemma esymm_big (n : ℕ) : esymm (Fin n) ℚ (n + 1) = 0 := by
  unfold esymm
  rw [powersetCard_eq_empty.2 (by simp)]; simp

lemma drop_E (n : ℕ) (q : MvPolynomial (Fin (n + 1)) ℚ) : drop n (E (n + 1) q) = E n (cut n q) := by
  have : (drop n).comp (E (n + 1)) = (E n).comp (cut n) := by
    apply algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [AlgHom.comp_apply, E, cut, aeval_X, Fin.snoc_last, map_zero]
      rw [drop_esymm]; exact esymm_big n
    · simp only [AlgHom.comp_apply, E, cut, aeval_X, Fin.snoc_castSucc]
      rw [drop_esymm]; rfl
  exact DFunLike.congr_fun this q

section Amp
variable {g : ℕ} {c : (n : ℕ) → (Fin n → ℕ) → ℚ}

lemma coeff_amp (n : ℕ) (m : Fin n →₀ ℕ) :
    coeff m (amplitude g c n) = if ∑ i, m i = 3 * g + n - 3 then c n m else 0 := by
  unfold amplitude
  rw [coeff_sum]
  have h : ∀ d : Fin n → ℕ, coeff m (C (c n d) * ∏ i, (X i : MvPolynomial (Fin n) ℚ) ^ d i) =
      if d = m then c n m else 0 := by
    intro d
    have hp : ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℚ) ^ d i =
        monomial (Finsupp.equivFunOnFinite.symm d) 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]; simp
    rw [hp, coeff_C_mul, coeff_monomial]
    by_cases h : d = m
    · subst h; simp
    · rw [if_neg h, if_neg, mul_zero]
      rintro rfl; exact h rfl
  simp_rw [h]
  rw [sum_ite_eq']
  simp

lemma amp_hom (n : ℕ) : (amplitude g c n).IsHomogeneous (3 * g + n - 3) := by
  intro m hm
  rw [coeff_amp] at hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  by_contra h
  rw [if_neg (by simpa using h)] at hm
  exact hm rfl

lemma amp_symm (hc : IsStringSystem g c) (n : ℕ) : (amplitude g c n).IsSymmetric := by
  intro σ
  ext m
  obtain ⟨m', rfl⟩ : ∃ m' : Fin n →₀ ℕ, m'.mapDomain σ = m :=
    ⟨m.mapDomain σ.symm, by rw [← Finsupp.mapDomain_comp]; simp⟩
  rw [coeff_rename_mapDomain _ σ.injective, coeff_amp, coeff_amp]
  have h1 : ∀ i, (m'.mapDomain σ) (σ i) = m' i := fun i => Finsupp.mapDomain_apply σ.injective _ _
  have h2 : ∑ i, (m'.mapDomain σ) i = ∑ i, m' i := by
    rw [← Equiv.sum_comp σ]; exact sum_congr rfl fun i _ => h1 i
  have h3 : c n (m'.mapDomain σ) = c n m' := by
    rw [← hc.symm n σ]; congr 1; funext i; exact h1 i
  rw [h2, h3]

lemma string_amp (hc : IsStringSystem g c) (n : ℕ) (hn : 3 ≤ 2 * g + n) :
    drop n (amplitude g c (n + 1)) = esymm (Fin n) ℚ 1 * amplitude g c n := by
  ext m
  rw [coeff_drop, coeff_amp, esymm_one, sum_mul, coeff_sum]
  have h1 : (⇑(m.cons 0) : Fin (n + 1) → ℕ) = Fin.cons 0 ⇑m := rfl
  rw [h1, Fin.sum_univ_succ, hc.string n m hn]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
  have h2 : ∀ i, coeff m (X i * amplitude g c n) =
      if ∑ x, m x = 3 * g + (n + 1) - 3 then
        (if m i = 0 then 0 else c n (Function.update m i (m i - 1))) else 0 := by
    intro i
    rw [coeff_X_mul']
    by_cases hi : m i = 0
    · rw [if_neg (by simpa using hi), if_pos hi]; simp
    · rw [if_pos (by simpa using hi), if_neg hi, coeff_amp]
      have h3 : (⇑(m - Finsupp.single i 1 : Fin n →₀ ℕ) : Fin n → ℕ) = Function.update m i (m i - 1) := by
        funext x
        by_cases hx : x = i
        · subst hx; simp
        · simp [hx, Finsupp.single_apply, Ne.symm hx]
      have h4 : ∑ x, m x = ∑ x, (m - Finsupp.single i 1 : Fin n →₀ ℕ) x + 1 := by
        rw [h3, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) univ (Function.update (⇑m) i (m i - 1)) (mem_univ i)]
        have : ∑ x ∈ univ.erase i, Function.update (⇑m) i (m i - 1) x = ∑ x ∈ univ.erase i, m x :=
          sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
        rw [this]; simp; omega
      rw [h3] at h4 ⊢
      by_cases h5 : ∑ x, m x = 3 * g + (n + 1) - 3
      · rw [if_pos h5, if_pos (by omega)]
      · rw [if_neg h5, if_neg (by omega)]
  simp_rw [h2]
  split_ifs <;> simp

/-- weight of the factors `e_i`, `i > 1` -/
def wh {n : ℕ} (μ : Fin n →₀ ℕ) : ℕ := ∑ i, if i.val = 0 then 0 else (i.val + 1) * μ i

lemma wh_le {n : ℕ} (μ : Fin n →₀ ℕ) : wh μ ≤ wt μ :=
  sum_le_sum fun i _ => by split_ifs <;> simp

/-- the bound of Lemma 3.1 of the paper: the weight of the higher factors without the largest one
is at most `3g - 3` -/
def Good (g : ℕ) {n : ℕ} (μ : Fin n →₀ ℕ) : Prop :=
  higherFactors μ = 0 ∨ ∃ j : Fin n, j.val ≠ 0 ∧ 0 < μ j ∧ wh μ + 3 ≤ 3 * g + (j.val + 1)

lemma good_all (hc : IsStringSystem g c) : ∀ n : ℕ, 3 ≤ 2 * g + n → ∀ q : MvPolynomial (Fin n) ℚ,
    E n q = amplitude g c n → ∀ μ ∈ q.support, Good g μ := by
  intro n
  induction n with
  | zero => intro _ q _ μ _; left; simp [higherFactors]
  | succ n ih =>
    intro hn q hq μ hμ
    have hw : wt μ = 3 * g + (n + 1) - 3 := wt_eq (D := 3 * g + (n + 1) - 3) (by rw [hq]; exact amp_hom _) hμ
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; left
      unfold higherFactors
      refine sum_eq_zero fun i _ => ?_
      rw [if_pos (by omega)]
    by_cases hst : 3 ≤ 2 * g + n
    swap
    · left
      have hg : g = 0 := by omega
      have hw0 : wt μ = 0 := by omega
      unfold wt at hw0
      unfold higherFactors
      refine sum_eq_zero fun i hi => ?_
      have := (sum_eq_zero_iff.1 hw0) i hi
      have h2 : μ i = 0 := by simpa using this
      simp [h2]
    by_cases hl : μ (Fin.last n) = 0
    swap
    · right
      refine ⟨Fin.last n, by simpa using hpos.ne', Nat.pos_of_ne_zero hl, ?_⟩
      have := wh_le μ
      simp only [Fin.val_last]; omega
    obtain ⟨p, hp⟩ := E_surj (amp_symm hc n)
    have hcut : cut n q = X (⟨0, hpos⟩ : Fin n) * p := by
      apply E_inj
      rw [← drop_E, hq, string_amp hc n hst, map_mul, hp]
      congr 1
      simp [E]
    let ν : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n => μ i.castSucc
    have hμν : μ = ν.mapDomain Fin.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hl, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
      · rw [Finsupp.mapDomain_apply (Fin.castSucc_injective n)]; rfl
    have hν : coeff ν (X (⟨0, hpos⟩ : Fin n) * p) ≠ 0 := by
      rw [← hcut, coeff_cut, ← hμν]; exact mem_support_iff.1 hμ
    rw [coeff_X_mul'] at hν
    have hν0 : (⟨0, hpos⟩ : Fin n) ∈ ν.support := by
      by_contra h; rw [if_neg h] at hν; exact hν rfl
    rw [if_pos hν0] at hν
    have hG := ih hst p hp _ (mem_support_iff.2 hν)
    have hval : ∀ i : Fin n, i.val ≠ 0 → (ν - Finsupp.single (⟨0, hpos⟩ : Fin n) 1 : Fin n →₀ ℕ) i = μ i.castSucc := by
      intro i hi
      have : (⟨0, hpos⟩ : Fin n) ≠ i := fun h => hi (by rw [← h])
      simp [Finsupp.single_apply, this, ν]
    have e1 : higherFactors (ν - Finsupp.single (⟨0, hpos⟩ : Fin n) 1 : Fin n →₀ ℕ) = higherFactors μ := by
      unfold higherFactors
      rw [Fin.sum_univ_castSucc, hl]
      simp only [ite_self, add_zero, Fin.val_castSucc]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact hval i h
    have e2 : wh (ν - Finsupp.single (⟨0, hpos⟩ : Fin n) 1 : Fin n →₀ ℕ) = wh μ := by
      unfold wh
      rw [Fin.sum_univ_castSucc, hl]
      simp only [mul_zero, ite_self, add_zero, Fin.val_castSucc]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hval i h]
    unfold Good at hG ⊢
    rw [e1, e2] at hG
    rcases hG with h | ⟨j, hj, hj1, hj2⟩
    · exact Or.inl h
    · exact Or.inr ⟨j.castSucc, hj, by rwa [hval j hj] at hj1, hj2⟩

lemma good_bound {n : ℕ} {μ : Fin n →₀ ℕ} (h : Good g μ) :
    higherFactors μ = 0 ∨ 2 * higherFactors μ + 1 ≤ 3 * g := by
  rcases h with h | ⟨j, hj, hj1, hj2⟩
  · exact Or.inl h
  right
  have h1 : 2 * higherFactors μ + (j.val - 1) ≤ wh μ := by
    unfold higherFactors wh
    rw [mul_sum, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase (a := j) univ
      (fun i : Fin n => if i.val = 0 then 0 else (i.val + 1) * μ i) (mem_univ j)]
    have h2 : ∑ x ∈ univ.erase j, 2 * (if x.val = 0 then 0 else μ x) ≤
        ∑ x ∈ univ.erase j, if x.val = 0 then 0 else (x.val + 1) * μ x := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · simp
      · exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * μ j + (j.val - 1) ≤ (j.val + 1) * μ j := by
      obtain ⟨t, ht⟩ : ∃ t, j.val = t + 1 := ⟨j.val - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel]
      nlinarith
    simp only [if_neg hj]
    omega
  omega
end Amp

end StringBound

open StringBound in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226_c2.main := by
  intro g c hc n hn
  refine ⟨E_surj (amp_symm hc n), fun q hq μ hμ => ?_⟩
  have h := good_bound (good_all hc n hn q hq μ hμ)
  constructor <;> intro hg <;> omega
