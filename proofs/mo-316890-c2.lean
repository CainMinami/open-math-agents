import OMAStatements.S_mo_316890_c2

open OMA.S_mo_316890_c2 Matrix Finset Module
open scoped Matrix
noncomputable section
namespace Bounds
variable {n : ℕ} {tri : Bool} {A : Mat n}

lemma one_ok (n : ℕ) (tri : Bool) : admissible tri (1 : Mat n) := by
  refine ⟨fun i j => ?_, by simp, fun _ i j h => ?_⟩
  · by_cases e : i = j <;> simp [one_apply, e]
  · simp [one_apply, h.ne']

lemma finite_ok (n : ℕ) (tri : Bool) : {A : Mat n | admissible tri A}.Finite := by
  have rows : {r : Row n | binary r}.Finite := by
    apply (Set.Finite.pi (κ := fun _ : Fin n => ℝ)
      (t := fun _ => {0, 1}) (fun _ => by simp)).subset
    intro r hr j _
    exact hr j
  have h := Set.Finite.pi (κ := fun _ : Fin n => Row n)
    (t := fun _ => {r : Row n | binary r}) (fun _ => rows)
  apply (h.image (Matrix.of : (Fin n → Row n) → Mat n)).subset
  intro A hA
  exact ⟨fun i => A i, fun i _ => hA.1 i, rfl⟩

def total (w : Row n → ℝ) (A : Mat n) := ∑ i, w (A i)

def Optimal (tri : Bool) (w : Row n → ℝ) (A : Mat n) : Prop :=
  ∀ B : Mat n, admissible tri B → total w A ≤ total w B

variable {w : Row n → ℝ}

lemma exchange (opt : Optimal tri w A) (i : Fin n) (r : Row n)
    (ok : admissible tri (A.updateRow i r)) : w (A i) ≤ w r := by
  have h := opt _ ok
  unfold total at h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j =>
    w (A.updateRow i r j)) (mem_univ i), updateRow_self] at h
  have e : ∑ j ∈ univ.erase i, w (A.updateRow i r j) = ∑ j ∈ univ.erase i, w (A j) := by
    exact sum_congr rfl fun j hj => by rw [updateRow_ne (mem_erase.mp hj).1]
  rw [e] at h
  exact le_of_add_le_add_right h

lemma replace_binary (ha : ∀ i, binary (A i)) {r : Row n} (hr : binary r) (i : Fin n) :
    ∀ j, binary (A.updateRow i r j) := by
  intro j
  by_cases e : j = i
  · subst j
    rwa [updateRow_self]
  · rw [updateRow_ne e]
    exact ha j

lemma pivot_eq (ha : admissible true A) (opt : Optimal true w A) (i : Fin n) :
    pivotCost w i = w (A i) := by
  have up : A.IsUpperTriangular := fun j k h => ha.2.2 rfl j k h
  have diag : ∀ j, A j j = 1 := by
    intro j
    refine (ha.1 j j).resolve_left fun hz => ha.2.1 ?_
    rw [det_of_isUpperTriangular up]
    exact prod_eq_zero (mem_univ j) hz
  apply IsLeast.csInf_eq
  refine ⟨⟨A i, ha.1 i, diag i, ha.2.2 rfl i, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, hi, hj, rfl⟩
  have hu : ∀ j k, k < j → A.updateRow i r j k = 0 := by
    intro j k h
    by_cases e : j = i
    · subst j
      rw [updateRow_self]
      exact hj k h
    · rw [updateRow_ne e]
      exact ha.2.2 rfl j k h
  apply exchange opt i r
  refine ⟨replace_binary ha.1 hr i, ?_, fun _ => hu⟩
  have d : ∀ j, A.updateRow i r j j = 1 := by
    intro j
    by_cases e : j = i
    · subst j
      rwa [updateRow_self]
    · rw [updateRow_ne e, diag]
  rw [det_of_isUpperTriangular (show (A.updateRow i r).IsUpperTriangular from hu)]
  simp [d]

/- An optimal basis spans every cost sublevel using just its own rows in that
sublevel. A nonzero coordinate outside it would allow a cheaper exchange. -/
lemma rank_eq (ha : admissible false A) (opt : Optimal false w A) (t : ℝ) :
    finrank ℝ (Submodule.span ℝ {r : Row n | binary r ∧ w r ≤ t}) =
      #{i | w (A i) ≤ t} := by
  let S := univ.filter fun i => w (A i) ≤ t
  let b : S → Row n := fun i => A i.val
  have li : LinearIndependent ℝ b :=
    (linearIndependent_rows_of_det_ne_zero ha.2.1).comp _ (Subtype.val_injective)
  have eq : Submodule.span ℝ {r : Row n | binary r ∧ w r ≤ t} =
      Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro r ⟨hr, ht⟩
      let c := r ᵥ* A⁻¹
      have hsum : ∑ j, c j • A j = r := by
        rw [← vecMul_eq_sum]
        dsimp [c]
        rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.2.1), vecMul_one]
      rw [← hsum]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : c i = 0
      · rw [hi, zero_smul]
        exact Submodule.zero_mem _
      have hd : (A.updateRow i r).det ≠ 0 := by
        rw [← hsum, det_updateRow_sum, smul_eq_mul]
        exact mul_ne_zero hi ha.2.1
      have hw := exchange opt i r ⟨replace_binary ha.1 hr i, hd, by simp⟩
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hw.trans ht⟩⟩, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨ha.1 _, (mem_filter.mp i.property).2⟩
  rw [eq, finrank_span_eq_card li, Fintype.card_coe]

lemma threshold_eq (ha : admissible false A) (opt : Optimal false w A) (k : Fin n) :
    threshold w k = w (A (Tuple.sort (fun i => w (A i)) k)) := by
  let f := fun i => w (A i)
  let e := Tuple.sort f
  have hp (t : ℝ) : #{i | f i ≤ t} = #{i | (f ∘ e) i ≤ t} := by
    symm
    apply card_bij' (fun i _ => e i) (fun j _ => e.symm j)
    · simp
    · simp
    · simp
    · simp
  unfold threshold
  simp_rw [rank_eq ha opt]
  change sInf {t : ℝ | k.val < #{i | f i ≤ t}} = (f ∘ e) k
  have hs : {t : ℝ | k.val < #{i | f i ≤ t}} = Set.Ici ((f ∘ e) k) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, hp]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort f)
  rw [hs, csInf_Ici]

def sweep (tri : Bool) (w : Row n → ℝ) :=
  ∑ i, if tri then pivotCost w i else threshold w i

lemma sweep_spec (tri : Bool) (w : Row n → ℝ) :
    ∃ A : Mat n, admissible tri A ∧ Optimal tri w A ∧ sweep tri w = total w A := by
  obtain ⟨A, ha, ho⟩ := Set.exists_min_image _ (total w) (finite_ok n tri) ⟨1, one_ok _ _⟩
  refine ⟨A, ha, ho, ?_⟩
  cases tri
  · simp only [sweep, Bool.false_eq_true, ↓reduceIte, threshold_eq ha ho, total]
    exact Equiv.sum_comp (Tuple.sort fun i => w (A i)) (fun i => w (A i))
  · simp only [sweep, ↓reduceIte, pivot_eq ha ho, total]

lemma energy (s : ℝ) (x : E n) (A : Mat n) :
    total (cost s x) A = s * ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
  rfl

lemma dimE (n : ℕ) : finrank ℝ (E n) = n := by simp [E]

lemma sv_nn (A : Mat n) (i : Fin n) : 0 ≤ sv A i :=
  A.toEuclideanLin.singularValues_nonneg _

lemma witness (A : Mat n) (i : Fin n) :
    ∃ x : E n, ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ ^ 2 = sv A i ^ 2 := by
  let T := A.toEuclideanLin
  let h := T.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis (dimE n)
  have hx := b.orthonormal.1 i
  refine ⟨b i, hx, ?_⟩
  change ‖T (b i)‖ ^ 2 = T.singularValues i.val ^ 2
  rw [T.sq_singularValues_fin (dimE n), ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_left]
  have he : T.adjoint (T (b i)) = h.eigenvalues (dimE n) i • b i := by
    simpa only [LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using! h.apply_eigenvectorBasis (dimE n) i
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]

lemma rayleigh (A : Mat n) (s a : ℝ) (hmin : ∀ i, a ≤ s * sv A i ^ 2) (x : E n) :
    a * ‖x‖ ^ 2 ≤ s * ‖A.toEuclideanLin x‖ ^ 2 := by
  let T := A.toEuclideanLin
  let h := T.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis (dimE n)
  change a * ‖x‖ ^ 2 ≤ s * ‖T x‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_left, ← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner
        (T.adjoint (T x)) x, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : inner ℝ (T.adjoint (T x)) (b i) =
      sv A i ^ 2 * inner ℝ (b i) x := by
    rw [real_inner_comm]
    simpa only [OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      sv, T.sq_singularValues_fin (dimE n), T, b, h] using!
      h.eigenvectorBasis_apply_self_apply (dimE n) x i
  rw [he, real_inner_comm (b i) x]
  convert mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg (inner ℝ (b i) x)) using 1 <;> ring

lemma finite_values (n : ℕ) (tri : Bool) : (values n tri).Finite := by
  apply (((finite_ok n tri).prod (Set.finite_univ (α := Fin n))).image
    (fun p => sv p.1 p.2)).subset
  rintro _ ⟨A, ha, i, rfl⟩
  exact ⟨(A, i), ⟨ha, Set.mem_univ i⟩, rfl⟩

lemma endpoint (hn : 0 < n) (tri : Bool) (s : ℝ) :
    ∃ v ∈ values n tri, edge n tri s = s * v ^ 2 ∧
      ∀ u ∈ values n tri, s * v ^ 2 ≤ s * u ^ 2 := by
  obtain ⟨v, hv, hm⟩ := Set.exists_min_image _ (fun u => s * u ^ 2) (finite_values n tri)
    ⟨_, 1, one_ok _ _, ⟨0, hn⟩, rfl⟩
  refine ⟨v, hv, ?_, hm⟩
  have lower (x : E n) (hx : ‖x‖ = 1) : s * v ^ 2 ≤ sweep tri (cost s x) := by
    obtain ⟨B, hb, _, he⟩ := sweep_spec tri (cost s x)
    rw [he, energy]
    simpa only [hx, one_pow, mul_one] using
      rayleigh B s (s * v ^ 2) (fun i => hm _ ⟨B, hb, i, rfl⟩) x
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨A, ha, i, rfl⟩ := hv
    obtain ⟨x, hx, hax⟩ := witness A i
    obtain ⟨B, _, opt, he⟩ := sweep_spec tri (cost s x)
    refine ⟨x, hx, le_antisymm ?_ (lower x hx)⟩
    change sweep tri (cost s x) ≤ _
    rw [he, ← hax, ← energy]
    exact opt A ha
  · rintro _ ⟨x, hx, rfl⟩
    exact lower x hx

lemma top_bound (ha : admissible tri A) (i : Fin n) : sv A i ≤ (n : ℝ) := by
  obtain ⟨x, hx, he⟩ := witness A i
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [← he, EuclideanSpace.real_norm_sq_eq]
  have hnorm : ∑ j, (x j) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  calc
    _ ≤ ∑ _j : Fin n, (n : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      refine (sum_mul_sq_le_sq_mul_sq univ (A j) (WithLp.ofLp x)).trans ?_
      rw [hnorm, mul_one]
      calc
        _ ≤ ∑ _k : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          rcases ha.1 j k with h | h <;> simp [h]
        _ = _ := by simp
    _ = _ := by simp [sq]

lemma integral_det (ha : admissible tri A) : 1 ≤ |A.det| := by
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if A i j = 0 then 0 else 1
  have e : (Int.castRingHom ℝ).mapMatrix B = A := by
    ext i j
    change ((if A i j = 0 then 0 else 1 : ℤ) : ℝ) = A i j
    rcases ha.1 i j with h | h <;> simp [h]
  have he : (B.det : ℝ) = A.det := by
    change (Int.castRingHom ℝ) B.det = _
    rw [RingHom.map_det, e]
  have hz : B.det ≠ 0 := by
    intro h
    exact ha.2.1 (by rw [← he, h, Int.cast_zero])
  rw [← he]
  exact_mod_cast Int.one_le_abs hz

lemma sv_product (A : Mat n) : ∏ i, sv A i = |A.det| := by
  have he := A.toEuclideanLin.isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues (dimE n)
  simp only [← A.toEuclideanLin.sq_singularValues_fin (dimE n),
    RCLike.ofReal_real_eq_id, id_eq] at he
  rw [LinearMap.det_comp, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at he
  have hd (B : Mat n) : LinearMap.det B.toEuclideanLin = B.det := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  rw [hd, hd, det_conjTranspose, star_trivial] at he
  have hsq : (∏ i, sv A i) ^ 2 = |A.det| ^ 2 := by
    rw [← prod_pow, sq_abs, sq A.det]
    exact he.symm
  exact (sq_eq_sq₀ (prod_nonneg fun i _ => sv_nn A i) (abs_nonneg _)).mp hsq

lemma bottom_bound (ha : admissible tri A) (i : Fin n) :
    1 ≤ (n : ℝ) ^ (n - 1) * sv A i := by
  have h := integral_det ha
  rw [← sv_product, ← prod_erase_mul _ _ (mem_univ i)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sv_nn A i)
  calc
    _ ≤ ∏ _j ∈ univ.erase i, (n : ℝ) :=
      prod_le_prod (fun j _ => sv_nn _ j) (fun j _ => top_bound ha j)
    _ = _ := by simp [card_erase_of_mem]

lemma nonneg_value {v : ℝ} (h : v ∈ values n tri) : 0 ≤ v := by
  obtain ⟨A, _, i, rfl⟩ := h
  exact sv_nn A i

lemma both_edges (hn : 0 < n) (tri : Bool) :
    IsLeast (values n tri) (Real.sqrt (edge n tri 1)) ∧
    IsGreatest (values n tri) (Real.sqrt (-edge n tri (-1))) := by
  obtain ⟨v, hv, he, hlo⟩ := endpoint hn tri 1
  obtain ⟨u, hu, hf, hhi⟩ := endpoint hn tri (-1)
  rw [he, hf, one_mul, neg_one_mul, neg_neg, Real.sqrt_sq (nonneg_value hv),
    Real.sqrt_sq (nonneg_value hu)]
  refine ⟨⟨hv, fun y hy => le_of_sq_le_sq ?_ (nonneg_value hy)⟩,
          ⟨hu, fun y hy => le_of_sq_le_sq ?_ (nonneg_value hu)⟩⟩
  · simpa using hlo y hy
  · simpa using hhi y hy

/- Two equal coordinates per level. Adding both entries of the next pair
cancels the current entry, since consecutive levels have ratio -2. -/
def unitRow (i : Fin n) : Row n := Pi.single i 1

def pairRow (k : ℕ) (i : Fin (2*k)) : Row (2*k) :=
  let a := 2 * (i.val / 2 + 1)
  if h : a + 1 < 2*k then
    unitRow i + unitRow (⟨a, by omega⟩ : Fin (2*k)) +
      unitRow (⟨a+1, h⟩ : Fin (2*k))
  else unitRow i

def exampleMat (k : ℕ) : Mat (2*k) := Matrix.of (pairRow k)

def testVec (k : ℕ) : E (2*k) :=
  WithLp.toLp 2 fun i : Fin (2*k) => (-2 : ℝ) ^ (k - i.val / 2)

lemma row_spec (k : ℕ) (i : Fin (2*k)) :
    binary (pairRow k i) ∧ pairRow k i i = 1 ∧
      (∀ j, j < i → pairRow k i j = 0) := by
  unfold pairRow
  dsimp only
  split
  · rename_i h
    let a : Fin (2*k) := ⟨2 * (i.val / 2 + 1), by omega⟩
    let b : Fin (2*k) := ⟨2 * (i.val / 2 + 1) + 1, h⟩
    have hia : i < a := by
      change i.val < 2 * (i.val / 2 + 1)
      omega
    have hab : a < b := Nat.lt_succ_self (2 * (i.val / 2 + 1))
    change binary (unitRow i + unitRow a + unitRow b) ∧
      (unitRow i + unitRow a + unitRow b) i = 1 ∧
      (∀ j, j < i → (unitRow i + unitRow a + unitRow b) j = 0)
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · by_cases hji : j = i
      · subst j
        simp [unitRow, hia.ne, (hia.trans hab).ne]
      by_cases hja : j = a
      · subst j
        simp [unitRow, hji, hab.ne]
      by_cases hjb : j = b
      · subst j
        simp [unitRow, hji, hja]
      · simp [unitRow, hji, hja, hjb]
    · simp [unitRow, hia.ne, (hia.trans hab).ne]
    · simp [unitRow, hj.ne, (hj.trans hia).ne, ((hj.trans hia).trans hab).ne]
  · refine ⟨fun j => ?_, by simp [unitRow], fun j hj => ?_⟩
    · by_cases hj : j = i <;> simp [unitRow, hj]
    · simp [unitRow, hj.ne]

lemma example_ok (k : ℕ) : admissible true (exampleMat k) := by
  have h : (exampleMat k).IsUpperTriangular := fun i => (row_spec k i).2.2
  refine ⟨fun i => (row_spec k i).1, ?_, fun _ i => (row_spec k i).2.2⟩
  rw [det_of_isUpperTriangular h]
  have hd (i : Fin (2*k)) : exampleMat k i i = 1 := (row_spec k i).2.1
  simp [hd]

lemma small_image (k : ℕ) (i : Fin (2*k)) :
    (((exampleMat k).toEuclideanLin (testVec k)) i) ^ 2 ≤ 4 := by
  change (pairRow k i ⬝ᵥ (fun j : Fin (2*k) => (-2 : ℝ) ^ (k - j.val / 2))) ^ 2 ≤ 4
  unfold pairRow
  dsimp only
  split
  · simp only [unitRow, add_dotProduct, single_dotProduct, one_mul]
    have e : k - i.val / 2 = k - (i.val / 2 + 1) + 1 := by omega
    have e₁ : 2 * (i.val / 2 + 1) / 2 = i.val / 2 + 1 := by omega
    have e₂ : (2 * (i.val / 2 + 1) + 1) / 2 = i.val / 2 + 1 := by omega
    rw [e₁, e₂, e, pow_succ]
    ring_nf
    norm_num
  · have e : k - i.val / 2 = 1 := by omega
    norm_num [unitRow, single_dotProduct, e]

lemma small_last (k : ℕ) (hk : 0 < k) :
    (exampleMat k).toEuclideanLin.singularValues (2*k-1) * (2 : ℝ) ^ k ≤ 4 * k := by
  let A := exampleMat k
  let x := testVec k
  let v := A.toEuclideanLin.singularValues (2*k-1)
  have hv : 0 ≤ v := A.toEuclideanLin.singularValues_nonneg _
  have hx : ((2 : ℝ) ^ k) ^ 2 ≤ ‖x‖ ^ 2 := by
    let j : Fin (2*k) := ⟨0, by omega⟩
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = (x j) ^ 2 := by
        change _ = ((-2 : ℝ) ^ (k - 0 / 2)) ^ 2
        simp only [Nat.zero_div, Nat.sub_zero]
        rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2, pow_mul, pow_mul]
        norm_num
      _ ≤ _ := single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hy : ‖A.toEuclideanLin x‖ ^ 2 ≤ (4 * (k : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin (2*k), (4 : ℝ) := sum_le_sum fun i _ => small_image k i
      _ ≤ _ := by
        have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith
  have hvle (i : Fin (2*k)) : v ^ 2 ≤ 1 * sv A i ^ 2 := by
    rw [one_mul]
    exact pow_le_pow_left₀ hv (A.toEuclideanLin.singularValues_antitone
      (show i.val ≤ 2*k-1 by omega)) 2
  have hl := rayleigh A 1 (v ^ 2) hvle x
  rw [one_mul] at hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg v)).trans (hl.trans hy)

open Filter

lemma no_polynomial (d : ℕ) (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ A : Mat n, admissible true A ∧
      (n : ℝ) ^ d * A.toEuclideanLin.singularValues (n - 1) < c := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (d+1) (r := 2) (by norm_num)
  have h := ht.const_mul ((2 : ℝ) ^ d * 4)
  rw [mul_zero] at h
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop N).and
    (h.eventually (gt_mem_nhds hc))).exists
  refine ⟨2*k, by omega, exampleMat k, example_ok k, ?_⟩
  change 2 ^ d * 4 * ((k : ℝ) ^ (d+1) / 2 ^ k) < c at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hsmall
  apply (mul_lt_mul_iff_left₀ (show 0 < (2 : ℝ) ^ k by positivity)).mp
  push_cast
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (small_last k (by omega))
    (show 0 ≤ (2 * (k : ℝ)) ^ d by positivity)).trans_lt ?_
  convert hsmall using 1
  ring

end Bounds
end

theorem OMA.solution : type_of% @OMA.S_mo_316890_c2.main := by
  refine ⟨?_, Bounds.no_polynomial⟩
  intro n hn tri
  obtain ⟨hl, hu⟩ := Bounds.both_edges hn tri
  refine ⟨hl, hu, ?_⟩
  rintro _ ⟨A, ha, i, rfl⟩
  exact ⟨Bounds.bottom_bound ha i, Bounds.top_bound ha i⟩

