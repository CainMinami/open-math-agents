import OMAStatements.S_mo_373147_c2
import Mathlib

/-!
Vertices and edges of the complete graph on n = 2k+1 points are indexed by unordered pairs,
the pair (i,i) being the vertex i. The product of the Vandermonde determinants of the n stars
and of the vertex set is nonzero exactly at proper total colourings. We exhibit a monomial of
degree at most n in each variable which arises from exactly one choice of permutations, so its
coefficient is a sign, and apply the Combinatorial Nullstellensatz.
-/

namespace OMA_Helpers
open MvPolynomial

/-! ### The combinatorial uniqueness statement -/

def D (k i j : ℕ) : ℕ := if i + j + 2 ≤ 2 * k + 1 then 2 * k else 2 * k + 1

def f (k s : ℕ) : ℕ :=
  if s ≤ 2 * k + 1 then (if s % 2 = 1 then k + (s - 1) / 2 else k - s / 2)
  else (if s % 2 = 1 then k + (s - (2 * k + 1)) / 2 else k - (s - (2 * k + 1) - 1) / 2)

def A0 (k i j : ℕ) : ℕ := if i ≤ j then f k (i + j + 2) else D k i j - f k (i + j + 2)

lemma A0_lt (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) : A0 k i j < 2 * k + 1 := by
  unfold A0 f D
  split_ifs <;> omega

lemma A0_add (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (h : i ≠ j) :
    A0 k i j + A0 k j i = D k i j := by
  unfold A0 f D
  split_ifs <;> omega

lemma A0_diag1 (k i : ℕ) (hi : i < k) : A0 k i i = k - 1 - i := by
  unfold A0 f D
  split_ifs <;> omega

lemma A0_diag2 (k i : ℕ) (hi : k ≤ i) (hi' : i < 2 * k + 1) : A0 k i i = 2 * k - i := by
  unfold A0 f D
  split_ifs <;> omega

lemma A0_inj (k i j l : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (hl : l < 2 * k + 1)
    (h : A0 k i j = A0 k i l) : j = l := by
  unfold A0 f D at h
  split_ifs at h <;> omega

lemma A0_spec (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) : ∃ p,
    (i + j + 2 ≤ 2 * k + 1 ∧ D k i j = 2 * k ∧
      ((i ≤ j ∧ i + j + 2 = 2 * p + 1 ∧ A0 k i j = k + p) ∨
       (i ≤ j ∧ i + j + 2 = 2 * p ∧ A0 k i j + p = k) ∨
       (j < i ∧ i + j + 2 = 2 * p + 1 ∧ A0 k i j + p = k) ∨
       (j < i ∧ i + j + 2 = 2 * p ∧ A0 k i j = k + p))) ∨
    (2 * k + 1 < i + j + 2 ∧ D k i j = 2 * k + 1 ∧
      ((i ≤ j ∧ i + j + 2 = 2 * k + 1 + 2 * p ∧ A0 k i j = k + p) ∨
       (i ≤ j ∧ i + j + 2 = 2 * k + 2 + 2 * p ∧ A0 k i j + p = k) ∨
       (j < i ∧ i + j + 2 = 2 * k + 1 + 2 * p ∧ A0 k i j + p = k + 1) ∨
       (j < i ∧ i + j + 2 = 2 * k + 2 + 2 * p ∧ A0 k i j = k + 1 + p))) := by
  by_cases hs : i + j + 2 ≤ 2 * k + 1
  · refine ⟨(i + j + 2) / 2, Or.inl ⟨hs, ?_, ?_⟩⟩
    · rw [D, if_pos hs]
    · unfold A0 f D
      split_ifs <;> omega
  · refine ⟨(i + j + 2 - (2 * k + 1)) / 2, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · rw [D, if_neg hs]
    · unfold A0 f D
      split_ifs <;> omega

lemma known (k i j l v : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (hl : l < 2 * k + 1)
    (hij : i ≠ j) (hv : v < A0 k i j) (hb : A0 k j l + v = D k i j)
    (hji : ¬ (A0 k j i < v ∨ (A0 k j i = v ∧ i < j))) :
    (A0 k j l < v ∨ (A0 k j l = v ∧ i < j)) ∨
      (l ≠ j ∧ (A0 k l j < v ∨ (A0 k l j = v ∧ i < l))) := by
  have h3 : l ≠ j → A0 k j l + A0 k l j = D k j l := fun h => A0_add k j l hj hl h.symm
  have h6 := A0_add k i j hi hj hij
  obtain ⟨p, hp⟩ := A0_spec k i j hi hj
  obtain ⟨q, hq⟩ := A0_spec k j l hj hl
  generalize A0 k i j = a at *
  generalize A0 k j l = b at *
  generalize A0 k l j = c at *
  generalize A0 k j i = a' at *
  generalize D k i j = d at *
  generalize D k j l = e at *
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  by_cases hlj : l = j
  · subst hlj
    clear h3 hc2
    rcases hp with ⟨h1, h2, hp | hp | hp | hp⟩ | ⟨h1, h2, hp | hp | hp | hp⟩ <;>
    rcases hq with ⟨h4, h5, hq | hq | hq | hq⟩ | ⟨h4, h5, hq | hq | hq | hq⟩ <;> omega
  · have h3 := h3 hlj
    have hc3 : ¬ (c < v ∨ (c = v ∧ i < l)) := fun h => hc2 ⟨hlj, h⟩
    clear hc2
    rcases hp with ⟨h1, h2, hp | hp | hp | hp⟩ | ⟨h1, h2, hp | hp | hp | hp⟩ <;>
    rcases hq with ⟨h4, h5, hq | hq | hq | hq⟩ | ⟨h4, h5, hq | hq | hq | hq⟩ <;> omega

lemma unique (k : ℕ) (A : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin (2 * k + 1))
    (T : Fin (2 * k + 1) → Fin (2 * k + 1))
    (hA : ∀ i, Function.Bijective (A i)) (hT : Function.Injective T)
    (hD : ∀ i j, i ≠ j → (A i j : ℕ) + A j i = D k i j)
    (hd : ∀ i : Fin (2 * k + 1), (T i : ℕ) + A i i = i + A0 k i i) :
    ∀ i j, (A i j : ℕ) = A0 k i j := by
  have hdi : ∀ i l : Fin (2 * k + 1), A i i = A l l → ((i : ℕ) < k ↔ (l : ℕ) < k) → i = l := by
    intro i l h hc
    apply hT
    have h1 := hd i
    have h2 := hd l
    have h3 : (A i i : ℕ) = A l l := by rw [h]
    ext
    by_cases hk : (i : ℕ) < k
    · rw [A0_diag1 k i hk] at h1
      rw [A0_diag1 k l (hc.1 hk)] at h2
      omega
    · rw [A0_diag2 k i (by omega) i.2] at h1
      rw [A0_diag2 k l (by omega) l.2] at h2
      omega
  have hs0 : ∀ (i : Fin (2 * k + 1)) (b : ℕ), b < 2 * k + 1 →
      ∃ l : Fin (2 * k + 1), A0 k i l = b := by
    intro i b hb
    have hinj : Function.Injective
        (fun l : Fin (2 * k + 1) => (⟨A0 k i l, A0_lt k i l i.2 l.2⟩ : Fin (2 * k + 1))) := by
      intro a b h
      have := congrArg Fin.val h
      exact Fin.ext (A0_inj k i a b i.2 a.2 b.2 this)
    obtain ⟨l, hl⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨b, hb⟩
    exact ⟨l, congrArg Fin.val hl⟩
  have key : ∀ v : ℕ, ∀ r : ℕ, ∀ i j : Fin (2 * k + 1), 2 * k - i = r → A0 k i j = v →
      (A i j : ℕ) = v := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ihv =>
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
    intro i j0 hir hj0
    have hvn : v < 2 * k + 1 := hj0 ▸ A0_lt k i j0 i.2 j0.2
    have kn : ∀ a b : Fin (2 * k + 1),
        (A0 k a b < v ∨ (A0 k a b = v ∧ (i : ℕ) < a)) → (A a b : ℕ) = A0 k a b := by
      rintro a b (h | ⟨h, h'⟩)
      · exact ihv _ h _ a b rfl rfl
      · rw [h]
        exact ihr (2 * k - a) (by have := a.2; omega) a b rfl h
    obtain ⟨j, hj⟩ := (hA i).2 ⟨v, hvn⟩
    have hj' : (A i j : ℕ) = v := by rw [hj]
    rcases lt_trichotomy (A0 k i j) v with h | h | h
    · have := kn i j (Or.inl h)
      omega
    · have : j = j0 := Fin.ext (A0_inj k i j j0 i.2 j.2 j0.2 (h.trans hj0.symm))
      rw [← this]; exact hj'
    · exfalso
      by_cases hij : i = j
      · subst hij
        by_cases hk : (i : ℕ) < k
        · rw [A0_diag1 k i hk] at h
          have hl : k - 1 - v < 2 * k + 1 := by omega
          have e : A0 k (k - 1 - v) (k - 1 - v) = v := by
            rw [A0_diag1 k _ (by omega)]; omega
          have h1 := kn ⟨k - 1 - v, hl⟩ ⟨k - 1 - v, hl⟩ (Or.inr ⟨e, by simp only; omega⟩)
          have h2 := hdi i ⟨k - 1 - v, hl⟩ (Fin.ext (by rw [h1, hj']; exact e.symm))
            (by simp only; omega)
          have := congrArg Fin.val h2
          simp only at this
          omega
        · rw [A0_diag2 k i (by omega) i.2] at h
          have hl : 2 * k - v < 2 * k + 1 := by omega
          have e : A0 k (2 * k - v) (2 * k - v) = v := by
            rw [A0_diag2 k _ (by omega) (by omega)]; omega
          have h1 := kn ⟨2 * k - v, hl⟩ ⟨2 * k - v, hl⟩ (Or.inr ⟨e, by simp only; omega⟩)
          have h2 := hdi i ⟨2 * k - v, hl⟩ (Fin.ext (by rw [h1, hj']; exact e.symm))
            (by simp only; omega)
          have := congrArg Fin.val h2
          simp only at this
          omega
      · have hDij := hD i j hij
        obtain ⟨l, hl⟩ := hs0 j (A j i) (A j i).2
        have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        have hadd := A0_add k i j i.2 j.2 hne
        have hji : ¬ (A0 k j i < v ∨ (A0 k j i = v ∧ (i : ℕ) < j)) := by
          intro h1
          have := kn j i h1
          omega
        have hb : A0 k j l + v = D k i j := by omega
        have hjl : (A j l : ℕ) = A0 k j l := by
          rcases known k i j l v i.2 j.2 l.2 hne h hb hji with h1 | ⟨h0, h1⟩
          · exact kn j l h1
          · have h2 := kn l j h1
            have h3 := hD j l (fun h => h0 (by rw [h]))
            have h4 := A0_add k j l j.2 l.2 (fun h => h0 h.symm)
            omega
        have : l = i := (hA j).1 (Fin.ext (hjl.trans hl))
        subst this
        omega
  intro i j
  exact key _ _ i j rfl rfl

/-! ### The polynomial -/

def cell {n : ℕ} : Option (Fin n) → Fin n → Sym2 (Fin n)
  | none, j => s(j, j)
  | some i, j => s(i, j)

noncomputable def Ex {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) : Sym2 (Fin n) →₀ ℕ :=
  ∑ r, ∑ j, Finsupp.single (cell r j) (τ r j : ℕ)

noncomputable def P (n : ℕ) : MvPolynomial (Sym2 (Fin n)) ℚ :=
  ∏ r : Option (Fin n),
    (Matrix.vandermonde (fun j => (X (cell r j) : MvPolynomial (Sym2 (Fin n)) ℚ))).det

lemma prod_monomial {σ ι : Type*} (s : Finset ι) (g : ι → σ →₀ ℕ) (c : ι → ℚ) :
    ∏ r ∈ s, monomial (g r) (c r) = monomial (∑ r ∈ s, g r) (∏ r ∈ s, c r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, monomial_mul, Finset.sum_insert ha, Finset.prod_insert ha]

lemma P_eq (n : ℕ) : P n = ∑ τ : Option (Fin n) → Equiv.Perm (Fin n),
    monomial (Ex τ) (∏ r, ((Equiv.Perm.sign (τ r) : ℤ) : ℚ)) := by
  have h : ∀ r : Option (Fin n),
      (Matrix.vandermonde (fun j => (X (cell r j) : MvPolynomial (Sym2 (Fin n)) ℚ))).det =
      ∑ σ : Equiv.Perm (Fin n), monomial (∑ j, Finsupp.single (cell r j) (σ j : ℕ))
        ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    intro r
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [monomial_sum_index]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, Matrix.vandermonde_apply, X_pow_eq_monomial]
  unfold P
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [prod_monomial]
  rfl

lemma Ex_diag {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) (i : Fin n) :
    Ex τ s(i, i) = (τ none i : ℕ) + τ (some i) i := by
  simp only [Ex, Fintype.sum_option, Finsupp.add_apply, Finsupp.finset_sum_apply,
    Finsupp.single_apply, cell, Sym2.eq_iff, or_self, and_self]
  congr 1
  · simp
  · simp [ite_and]

lemma Ex_off {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    Ex τ s(i, j) = (τ (some i) j : ℕ) + τ (some j) i := by
  simp only [Ex, Fintype.sum_option, Finsupp.add_apply, Finsupp.finset_sum_apply,
    Finsupp.single_apply, cell, Sym2.eq_iff]
  have h1 : ∀ a l : Fin n, (if (a = i ∧ l = j ∨ a = j ∧ l = i) then (τ (some a) l : ℕ) else 0) =
      (if a = i then (if l = j then (τ (some a) l : ℕ) else 0) else 0) +
      (if a = j then (if l = i then (τ (some a) l : ℕ) else 0) else 0) := by
    intro a l
    split_ifs <;> simp_all
  have h2 : ∀ a : Fin n, (if (a = i ∧ a = j ∨ a = j ∧ a = i) then (τ none a : ℕ) else 0) = 0 := by
    intro a
    rw [if_neg]
    rintro (⟨rfl, h'⟩ | ⟨rfl, h'⟩)
    · exact h h'
    · exact h h'.symm
  simp_rw [h1, h2, Finset.sum_add_distrib]
  simp

lemma Ex_degree {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) :
    (Ex τ).degree = ∑ _r : Option (Fin n), ∑ j : Fin n, (j : ℕ) := by
  unfold Ex
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  simp only [Finsupp.degree_single]
  exact Equiv.sum_comp (τ r) (fun j : Fin n => (j : ℕ))

noncomputable def row (k : ℕ) (i : Fin (2 * k + 1)) : Equiv.Perm (Fin (2 * k + 1)) :=
  Equiv.ofBijective (fun j => ⟨A0 k i j, A0_lt k i j i.2 j.2⟩)
    (Finite.injective_iff_bijective.1 fun a b h =>
      Fin.ext (A0_inj k i a b i.2 a.2 b.2 (congrArg Fin.val h)))

lemma exists_τ (k : ℕ) : ∃ τ0 : Option (Fin (2 * k + 1)) → Equiv.Perm (Fin (2 * k + 1)),
    (∀ z, Ex τ0 z < 2 * k + 2) ∧ ∀ τ, Ex τ = Ex τ0 → τ = τ0 := by
  let τ0 : Option (Fin (2 * k + 1)) → Equiv.Perm (Fin (2 * k + 1)) :=
    fun r => r.elim (Equiv.refl _) (row k)
  have hdiag : ∀ i, Ex τ0 s(i, i) = (i : ℕ) + A0 k i i := fun i => Ex_diag τ0 i
  have hoff : ∀ i j, i ≠ j → Ex τ0 s(i, j) = D k i j := fun i j h => by
    rw [Ex_off τ0 i j h]
    exact A0_add k i j i.2 j.2 (fun e => h (Fin.ext e))
  refine ⟨τ0, ?_, ?_⟩
  · intro z
    induction z using Sym2.ind with
    | _ i j =>
    by_cases h : i = j
    · subst h
      rw [hdiag]
      have := i.2
      by_cases hk : (i : ℕ) < k
      · rw [A0_diag1 k i hk]; omega
      · rw [A0_diag2 k i (by omega) i.2]; omega
    · rw [hoff i j h]
      unfold D
      split_ifs <;> omega
  · intro τ h
    have hA := unique k (fun i j => τ (some i) j) (fun i => τ none i)
      (fun i => (τ (some i)).bijective) (τ none).injective
      (fun i j hij => by rw [← hoff i j hij, ← h, Ex_off τ i j hij])
      (fun i => by rw [← hdiag i, ← h, Ex_diag τ i])
    funext r
    cases r with
    | none =>
      refine Equiv.ext fun i => Fin.ext ?_
      have h1 := Ex_diag τ i
      rw [h, hdiag i] at h1
      have h2 : (τ (some i) i : ℕ) = A0 k i i := hA i i
      have h3 : (τ0 none i : ℕ) = i := rfl
      omega
    | some i =>
      exact Equiv.ext fun j => Fin.ext (hA i j)

lemma coeff_P (n : ℕ) (τ0 : Option (Fin n) → Equiv.Perm (Fin n))
    (h : ∀ τ, Ex τ = Ex τ0 → τ = τ0) : (P n).coeff (Ex τ0) ≠ 0 := by
  classical
  rw [P_eq, coeff_sum, Finset.sum_eq_single τ0]
  · rw [coeff_monomial, if_pos rfl, Finset.prod_ne_zero_iff]
    intro r _
    exact_mod_cast (Equiv.Perm.sign (τ0 r)).ne_zero
  · intro τ _ hne
    rw [coeff_monomial, if_neg (fun e => hne (h τ e))]
  · simp

lemma totalDegree_P (n : ℕ) (τ0 : Option (Fin n) → Equiv.Perm (Fin n))
    (h : (P n).coeff (Ex τ0) ≠ 0) : (P n).totalDegree = (Ex τ0).degree := by
  apply le_antisymm
  · rw [P_eq]
    refine totalDegree_finsetSum_le fun τ _ => ?_
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Ex_degree, ← Ex_degree τ]
    exact le_of_eq rfl
  · exact le_totalDegree (mem_support_iff.2 h)

lemma exists_inj {C : Type} (U : Finset C) : ∃ φ : C → ℚ, Set.InjOn φ U := by
  classical
  refine ⟨fun c => if h : c ∈ U then ((U.equivFin ⟨c, h⟩ : ℕ) : ℚ) else 0, ?_⟩
  intro a ha b hb hab
  have ha' : a ∈ U := ha
  have hb' : b ∈ U := hb
  simp only [ha', hb', dif_pos] at hab
  have h1 : U.equivFin ⟨a, ha'⟩ = U.equivFin ⟨b, hb'⟩ := Fin.ext (by exact_mod_cast hab)
  exact congrArg Subtype.val (U.equivFin.injective h1)

lemma main_list (k : ℕ) (C : Type) (L : Sym2 (Fin (2 * k + 1)) → Finset C)
    (hL : ∀ z, 2 * k + 2 ≤ (L z).card) :
    ∃ c : Sym2 (Fin (2 * k + 1)) → C, (∀ z, c z ∈ L z) ∧
      ∀ r, Function.Injective (fun j => c (cell r j)) := by
  classical
  obtain ⟨τ0, hlt, huniq⟩ := exists_τ k
  have hc := coeff_P _ τ0 huniq
  obtain ⟨φ, hφ⟩ := exists_inj (Finset.univ.biUnion L)
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (P (2 * k + 1))
    (Ex τ0) hc (totalDegree_P _ τ0 hc) (fun z => (L z).image φ) (by
      intro z
      rw [Finset.card_image_of_injOn]
      · exact lt_of_lt_of_le (hlt z) (hL z)
      · intro a ha b hb hab
        exact hφ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, ha⟩))
          (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, hb⟩)) hab)
  have hs' : ∀ z, ∃ c ∈ L z, φ c = s z := fun z => Finset.mem_image.1 (hs z)
  choose c hcL hcs using hs'
  refine ⟨c, hcL, fun r => ?_⟩
  unfold P at hne
  rw [map_prod, Finset.prod_ne_zero_iff] at hne
  have h1 := hne r (Finset.mem_univ _)
  rw [Matrix.det_vandermonde] at h1
  simp only [map_prod, map_sub, eval_X] at h1
  rw [← Matrix.det_vandermonde (fun j => s (cell r j)), Matrix.det_vandermonde_ne_zero_iff] at h1
  intro a b hab
  apply h1
  simp only at hab ⊢
  rw [← hcs, ← hcs, hab]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_373147_c2.main := by
  classical
  rintro n ⟨k, rfl⟩ C V E hE hV hEc
  let L : Sym2 (Fin (2 * k + 1)) → Finset C :=
    Sym2.lift ⟨fun i j => if i = j then V i else E i j, by
      intro i j
      by_cases h : i = j
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h), hE i j]⟩
  have hLd : ∀ i, L s(i, i) = V i := fun i => by simp [L]
  have hLo : ∀ i j, i ≠ j → L s(i, j) = E i j := fun i j h => by simp [L, h]
  obtain ⟨c, hc, hinj⟩ := main_list k C L (by
    intro z
    induction z using Sym2.ind with
    | _ i j =>
    by_cases h : i = j
    · subst h; rw [hLd]; exact hV i
    · rw [hLo i j h]; exact hEc i j h)
  refine ⟨fun i => c s(i, i), fun i j _ => c s(i, j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [← hLd]; exact hc _
  · intro i j h; rw [← hLo i j h]; exact hc _
  · intro i j h; simp only [Sym2.eq_swap]
  · exact hinj none
  · intro i j h e
    exact h ((hinj (some i) e).symm)
  · intro i j l _ _ hjl e
    exact hjl (hinj (some i) e)
