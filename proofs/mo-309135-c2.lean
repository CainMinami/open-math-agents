import OMAStatements.S_mo_309135_c2

open Matrix Module Polynomial Finset OMA.S_mo_309135_c2

noncomputable section
namespace Intermediate
open scoped Classical

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Below (n : ℕ) := Σ i : Fin n, Fin i.val

variable {n k : ℕ}

lemma below_card : Fintype.card (Below n) = n.choose 2 := by
  simp only [Below, Fintype.card_sigma, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans
    ((sum_range_id n).trans (Nat.choose_two_right n).symm)

lemma count_split {A : Mat n} (d : Fin n → ℝ)
    (h : A.charpoly = ∏ i, (X - C (d i))) :
    nonzeroCount A = #{i | d i ≠ 0} := by
  have hr : (A.charpoly.map (algebraMap ℝ ℂ)).roots =
      Multiset.map (fun i => (d i : ℂ)) univ.val := by
    rw [h, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  unfold nonzeroCount
  rw [hr, Multiset.filter_map, Multiset.card_map]
  simp [Finset.card, Finset.filter_val]

lemma zeros_add (d : Fin n → ℝ) :
    #{i | d i = 0} + #{i | d i ≠ 0} = n := by
  simpa using (card_filter_add_card_filter_not (s := univ) (fun i => d i = 0))

-- A matrix in the kernel is triangular with at least n-k+1 zero diagonal entries.
lemma upper (hk : 1 < k) (hn : k < n) {r : ℕ} (hr : r ∈ dimensions n k) :
    r ≤ n.choose 2 + (n - k + 1) := by
  obtain ⟨V, hV, rfl⟩ := hr
  let m := n - k + 1
  let e : Fin m → Fin n := Fin.castLE (by unfold m; omega)
  let f : V →ₗ[ℝ] (Below n → ℝ) × (Fin m → ℝ) :=
    { toFun := fun A => (fun p => A.val p.1 (Fin.castLT p.2 (by omega)),
        fun i => A.val (e i) (e i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro A h
    by_contra ha
    have ht : A.val.IsUpperTriangular := by
      intro i j hji
      change j.val < i.val at hji
      exact congrFun (congrArg Prod.fst h) ⟨i, ⟨j.val, hji⟩⟩
    let d := fun i => A.val i i
    have hc := hV A.val A.property (fun he => ha (Subtype.ext he))
    rw [count_split (A := A.val) d (charpoly_of_isUpperTriangular A.val ht)] at hc
    have hz : m ≤ #{i | d i = 0} := by
      have he : Function.Injective e := fun i j hij => Fin.ext (congrArg (fun a : Fin n => a.val) hij)
      calc
        m = #(univ.image e) := by rw [card_image_of_injective _ he]; simp
        _ ≤ _ := card_le_card (by
          intro i hi
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi
          exact mem_filter.mpr ⟨mem_univ _, congrFun (congrArg Prod.snd h) j⟩)
    have := zeros_add d
    unfold m at hz
    omega
  simpa only [finrank_prod, finrank_pi, below_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hf

-- Evaluate polynomials of degree at most n-k at n distinct real points.
lemma lower (hk : 1 < k) (hn : k < n) : n - k + 1 ∈ dimensions n k := by
  let m := n - k + 1
  let x : Fin n → ℝ := fun i => i.val
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from h)
  let d := fun p : degreeLT ℝ m => fun i => p.val.eval (x i)
  let f : degreeLT ℝ m →ₗ[ℝ] Mat n :=
    { toFun := fun p => diagonal (d p)
      map_add' := by intros; ext i j; by_cases h : i = j <;> simp [d, h]
      map_smul' := by intros; ext i j; by_cases h : i = j <;> simp [d, h] }
  have good (p : degreeLT ℝ m) (hp : p ≠ 0) : k ≤ nonzeroCount (f p) := by
    have hp' : p.val ≠ 0 := fun h => hp (Subtype.ext h)
    have hd := (natDegree_lt_iff_degree_lt hp').2 (mem_degreeLT.mp p.property)
    have hz : #{i | d p i = 0} ≤ p.val.natDegree := by
      rw [← card_image_of_injective _ hx]
      apply card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (Finset.mem_val.mp hy)
      exact (mem_roots hp').mpr (mem_filter.mp hi).2
    rw [count_split (A := f p) (d p) (charpoly_diagonal (d p))]
    have := zeros_add (d p)
    unfold m at hd
    omega
  refine ⟨f.range, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ h
    exact good p (fun hp => h (by rw [hp, map_zero]))
  · have hf : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).2
      intro p h
      by_contra hp
      have hc := good p hp
      rw [count_split (A := f p) (d p) (charpoly_diagonal (d p))] at hc
      have hz (i) : d p i = 0 := by simpa [f] using congrFun (congrFun h i) i
      simp [hz] at hc
      omega
    rw [LinearMap.finrank_range_of_inj hf, (degreeLTEquiv ℝ m).finrank_eq, finrank_pi,
      Fintype.card_fin]

lemma two_eigs {A : Mat n} (hs : A.IsHermitian) (ht : A.trace = 0) (ha : A ≠ 0) :
    2 ≤ nonzeroCount A := by
  let d := hs.eigenvalues
  have hpoly : A.charpoly = ∏ i, (X - C (d i)) := by
    simpa [d] using hs.charpoly_eq
  have hsum : ∑ i, d i = 0 := by
    simpa [d] using hs.trace_eq_sum_eigenvalues.symm.trans ht
  rw [count_split d hpoly]
  by_contra! h
  have hu := Finset.card_le_one.mp (show #{i | d i ≠ 0} ≤ 1 by omega)
  apply ha
  apply hs.eigenvalues_eq_zero_iff.mp
  funext i
  change d i = 0
  by_contra hi
  have he : ∑ j, d j = d i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j hj hji
    by_contra hj'
    exact hji (hu j (mem_filter.mpr ⟨hj, hj'⟩) i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  exact hi (he.symm.trans hsum)

-- Symmetry and vanishing trace impose at most choose(n,2)+1 conditions.
lemma sharp (hn : 2 < n) :
    ∃ r ∈ dimensions n 2, n.choose 2 + (n - 1) ≤ r := by
  let g : Mat n →ₗ[ℝ] (Below n → ℝ) :=
    { toFun := fun A p => A p.1 (Fin.castLT p.2 (by omega)) -
          A (Fin.castLT p.2 (by omega)) p.1
      map_add' := by intros; funext; simp only [Matrix.add_apply, Pi.add_apply]; ring
      map_smul' := by intros; funext; simp [mul_sub] }
  let f := g.prod (traceLinearMap (Fin n) ℝ ℝ)
  refine ⟨_, ⟨f.ker, ?_, rfl⟩, ?_⟩
  · intro A hA ha
    change f A = 0 at hA
    have ht : A.trace = 0 := congrArg Prod.snd hA
    have h (i j : Fin n) (hji : j < i) : A i j = A j i :=
      sub_eq_zero.mp (congrFun (show g A = 0 from congrArg Prod.fst hA)
        ⟨i, ⟨j.val, hji⟩⟩)
    apply two_eigs _ ht ha
    apply isHermitian_iff_isSymm.mpr
    ext i j
    change A j i = A i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h j i hij
    · rw [hij]
    · exact (h i j hij).symm
  · have he := f.finrank_range_add_finrank_ker
    have hb := f.range.finrank_le
    simp only [Mat, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at he
    simp only [finrank_prod, finrank_pi, below_card, finrank_self] at hb
    rw [Nat.choose_two_right] at hb ⊢
    have hh : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_succ, (show (n - 1).succ = n by omega)]
    omega

end Intermediate

open Intermediate in
theorem OMA.solution : type_of% @OMA.S_mo_309135_c2.main := by
  intro n k hk hn
  have hl := lower hk hn
  have hb : BddAbove (dimensions n k) := ⟨_, fun _ h => upper hk hn h⟩
  have hm := Nat.sSup_mem ⟨_, hl⟩ hb
  refine ⟨_, ⟨hm, fun _ h => le_csSup hb h⟩, le_csSup hb hl, upper hk hn hm, ?_⟩
  rintro rfl
  obtain ⟨r, hr, h⟩ := sharp hn
  exact le_antisymm (by have := upper hk hn hm; omega) (h.trans (le_csSup hb hr))
