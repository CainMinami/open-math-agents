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

def D (k i j : ℕ) : ℕ := if i + j < 2 * k then 2 * k else 2 * k + 1

def A0 (k i j : ℕ) : ℕ :=
  if i ≤ j ↔ (i + j) % 2 = 1 then (if i + j < 2 * k then k else 0) + (i + j) / 2 + 1
  else (if i + j < 2 * k then k else 2 * k + 1) - (i + j) / 2 - 1

lemma A0_add (k i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (h : i ≠ j) :
    A0 k i j + A0 k j i = D k i j := by
  unfold A0 D
  split_ifs <;> omega

lemma A0_diag (k i : ℕ) : A0 k i i = if i < k then k - 1 - i else 2 * k - i := by
  unfold A0
  split_ifs <;> omega

noncomputable def row (k : ℕ) (i : Fin (2 * k + 1)) : Equiv.Perm (Fin (2 * k + 1)) :=
  Equiv.ofBijective (fun j => ⟨A0 k i j, by unfold A0; split_ifs <;> omega⟩)
    (Finite.injective_iff_bijective.1 fun a b h => Fin.ext (by
      replace h : A0 k i a = A0 k i b := congrArg Fin.val h
      unfold A0 at h
      split_ifs at h <;> omega))

lemma known (k i j l v : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 1) (hl : l < 2 * k + 1)
    (hij : i ≠ j) (hv : v < A0 k i j) (hb : A0 k j l + v = D k i j)
    (hji : ¬ (A0 k j i < v ∨ A0 k j i = v ∧ i < j)) :
    (A0 k j l < v ∨ A0 k j l = v ∧ i < j) ∨
      l ≠ j ∧ (A0 k l j < v ∨ A0 k l j = v ∧ i < l) := by
  have h3 : l ≠ j → A0 k j l + A0 k l j = D k j l := fun h => A0_add k j l hj hl h.symm
  have h6 := A0_add k i j hi hj hij
  generalize A0 k j i = a at *
  generalize A0 k l j = c at *
  unfold A0 D at *
  split_ifs at * <;> omega

lemma unique (k : ℕ) (A : Fin (2 * k + 1) → Fin (2 * k + 1) → Fin (2 * k + 1))
    (T : Fin (2 * k + 1) → Fin (2 * k + 1))
    (hA : ∀ i, Function.Bijective (A i)) (hT : Function.Injective T)
    (hD : ∀ i j, i ≠ j → (A i j : ℕ) + A j i = D k i j)
    (hd : ∀ i : Fin (2 * k + 1), (T i : ℕ) + A i i = i + A0 k i i)
    (i j0 : Fin (2 * k + 1)) : (A i j0 : ℕ) = A0 k i j0 := by
  have kn : ∀ a b : Fin (2 * k + 1),
      A0 k a b < A0 k i j0 ∨ A0 k a b = A0 k i j0 ∧ (i : ℕ) < a → (A a b : ℕ) = A0 k a b :=
    fun a b _ => unique k A T hA hT hD hd a b
  obtain ⟨j, hj⟩ := (hA i).2 (row k i j0)
  replace hj : (A i j : ℕ) = A0 k i j0 := congrArg Fin.val hj
  rcases lt_trichotomy (A0 k i j) (A0 k i j0) with h | h | h
  · have := kn i j (.inl h)
    omega
  · rw [← (row k i).injective (Fin.ext h : row k i j = row k i j0)]
    omega
  · exfalso
    by_cases hij : i = j
    · subst hij
      obtain ⟨l, hl⟩ : ∃ l : Fin (2 * k + 1), (l : ℕ) = i + (A0 k i i - A0 k i j0) :=
        ⟨⟨_, by rw [A0_diag]; split_ifs <;> omega⟩, rfl⟩
      have e : A0 k l l = A0 k i j0 ∧ i + A0 k i i = l + A0 k l l := by
        rw [A0_diag k i] at h hl ⊢
        rw [A0_diag]
        split_ifs at * <;> omega
      have := kn l l (.inr ⟨e.1, by omega⟩)
      have := hd i
      have := hd l
      have := congrArg Fin.val (hT (Fin.ext (show (T i : ℕ) = T l by omega)))
      omega
    · have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      have hDij := hD i j hij
      have hadd := A0_add k i j i.2 j.2 hne
      obtain ⟨l, hl⟩ : ∃ l : Fin (2 * k + 1), A0 k j l = A j i :=
        ⟨_, congrArg Fin.val ((row k j).apply_symm_apply (A j i))⟩
      have hjl : (A j l : ℕ) = A0 k j l := by
        rcases known k i j l _ i.2 j.2 l.2 hne h (by omega) (fun h1 => by have := kn j i h1; omega)
          with h1 | ⟨h0, h1⟩
        · exact kn j l h1
        · have := kn l j h1
          have := hD j l (fun h => h0 (h ▸ rfl))
          have := A0_add k j l j.2 l.2 h0.symm
          omega
      have : l = i := (hA j).1 (Fin.ext (hjl.trans hl))
      subst this
      omega
termination_by (A0 k i j0, 2 * k - (i : ℕ))
decreasing_by
  have := a.2
  exact Prod.lex_def.2 (by omega)

/-! ### The polynomial -/

def cell {n : ℕ} (r : Option (Fin n)) (j : Fin n) : Sym2 (Fin n) := s(r.getD j, j)

noncomputable def Ex {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) : Sym2 (Fin n) →₀ ℕ :=
  ∑ r, ∑ j, Finsupp.single (cell r j) (τ r j : ℕ)

noncomputable def P (n : ℕ) : MvPolynomial (Sym2 (Fin n)) ℚ :=
  ∏ r : Option (Fin n), (Matrix.vandermonde fun j => X (cell r j)).det

lemma P_eq (n : ℕ) : P n = ∑ τ : Option (Fin n) → Equiv.Perm (Fin n),
    monomial (Ex τ) (∏ r, ((Equiv.Perm.sign (τ r) : ℤ) : ℚ)) := by
  simp_rw [P, ← Matrix.det_transpose (Matrix.vandermonde _), Matrix.det_apply', Matrix.transpose_apply,
    Matrix.vandermonde_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [Ex, monomial_sum_prod, monomial_sum_index, X_pow_eq_monomial, map_intCast]

lemma Ex_diag {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) (i : Fin n) :
    Ex τ s(i, i) = (τ none i : ℕ) + τ (some i) i := by
  simp [Ex, Fintype.sum_option, Finsupp.single_apply, cell, ite_and]

lemma Ex_off {n : ℕ} (τ : Option (Fin n) → Equiv.Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    Ex τ s(i, j) = (τ (some i) j : ℕ) + τ (some j) i := by
  have hz : ∀ x : Option (Fin n) × Fin n,
      cell x.1 x.2 = s(i, j) ↔ x = (some i, j) ∨ x = (some j, i) := by
    rintro ⟨_ | a, l⟩ <;> simp [cell] <;> grind
  simp only [Ex, ← Fintype.sum_prod_type', Finsupp.finsetSum_apply, Finsupp.single_apply, hz]
  rw [Fintype.sum_eq_add (some i, j) (some j, i) (by simp [h]) fun x hx => if_neg (not_or.2 hx),
    if_pos (.inl rfl), if_pos (.inr rfl)]

lemma main_list (k : ℕ) (C : Type) (L : Sym2 (Fin (2 * k + 1)) → Finset C)
    (hL : ∀ z, 2 * k + 2 ≤ (L z).card) :
    ∃ c : Sym2 (Fin (2 * k + 1)) → C, (∀ z, c z ∈ L z) ∧
      ∀ r, Function.Injective (fun j => c (cell r j)) := by
  classical
  let τ0 : Option (Fin (2 * k + 1)) → Equiv.Perm (Fin (2 * k + 1)) :=
    fun r => r.elim (Equiv.refl _) (row k)
  have hdiag : ∀ i, Ex τ0 s(i, i) = (i : ℕ) + A0 k i i := fun i => Ex_diag τ0 i
  have hoff : ∀ i j, i ≠ j → Ex τ0 s(i, j) = D k i j := fun i j h => by
    rw [Ex_off τ0 i j h]
    exact A0_add k i j i.2 j.2 (Fin.val_ne_of_ne h)
  have hlt : ∀ z, Ex τ0 z < 2 * k + 2 := Sym2.ind fun i j => by
    by_cases h : i = j
    · subst h
      rw [hdiag, A0_diag]
      split_ifs <;> omega
    · rw [hoff i j h, D]
      split_ifs <;> omega
  have hc : (P _).coeff (Ex τ0) ≠ 0 := by
    rw [P_eq, coeff_sum, Finset.sum_eq_single τ0]
    · simp [Finset.prod_eq_zero_iff]
    · intro τ _ hne
      refine (coeff_monomial _ _ _).trans (if_neg fun h => hne ?_)
      have hA := unique k (fun i j => τ (some i) j) (τ none) (fun i => (τ (some i)).bijective)
        (τ none).injective (fun i j hij => by rw [← hoff i j hij, ← h, Ex_off τ i j hij])
        (fun i => by rw [← hdiag i, ← h, Ex_diag τ i])
      refine funext (Option.rec (Equiv.ext fun i => Fin.ext ?_)
        fun i => Equiv.ext fun j => Fin.ext (hA i j))
      have h1 := Ex_diag τ i
      rw [h, hdiag, hA i i] at h1
      exact (Nat.add_right_cancel h1).symm
    · simp
  obtain ⟨φ, -, hφ⟩ := (Finset.univ.biUnion L).finite_toSet.exists_injOn_of_encard_le
    (t := (⊤ : Set ℚ)) (by simp)
  have hh : (P (2 * k + 1)).IsHomogeneous (Ex τ0).degree := by
    rw [P_eq]
    exact IsHomogeneous.sum _ _ _ fun τ _ => isHomogeneous_monomial _ (by
      simp only [Ex, map_sum, Finsupp.degree_single, Equiv.sum_comp _ Fin.val])
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (P (2 * k + 1))
    (Ex τ0) hc (hh.totalDegree fun h => hc (by rw [h, coeff_zero])) (fun z => (L z).image φ) fun z => by
      rw [Finset.card_image_of_injOn (hφ.mono (Finset.coe_subset.2
        (Finset.subset_biUnion_of_mem L (Finset.mem_univ z))))]
      exact (hlt z).trans_le (hL z)
  choose c hcL hcs using fun z => Finset.mem_image.1 (hs z)
  refine ⟨c, hcL, fun r a b hab => by_contra fun h => hne ?_⟩
  rw [P, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq h (funext fun j => ?_)
  simp [Matrix.vandermonde_apply, ← hcs, hab]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_373147_c2.main := by
  rintro n ⟨k, rfl⟩ C V E hE hV hEc
  let L : Sym2 (Fin (2 * k + 1)) → Finset C :=
    Sym2.lift ⟨fun i j => if i = j then V i else E i j, fun i j => by grind⟩
  have hLd : ∀ i, L s(i, i) = V i := fun i => if_pos rfl
  have hLo : ∀ i j, i ≠ j → L s(i, j) = E i j := fun i j h => if_neg h
  obtain ⟨c, hc, hinj⟩ := main_list k C L (Sym2.ind fun i j => by
    by_cases h : i = j
    · subst h; rw [hLd]; exact hV i
    · rw [hLo i j h]; exact hEc i j h)
  exact ⟨fun i => c s(i, i), fun i j _ => c s(i, j), fun i => hLd i ▸ hc _,
    fun i j h => hLo i j h ▸ hc _, fun i j _ => congrArg c Sym2.eq_swap, hinj none,
    fun i j h e => h (hinj (some i) e).symm, fun i j l _ _ h e => h (hinj (some i) e)⟩
