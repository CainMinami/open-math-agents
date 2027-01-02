import OMAStatements.S_mo_145852_c2

-- Problem: equalizing diagonals of a matrix inverse
-- Upstream: open-math-agents statements/mo-145852-c2.lean (declaration OMA.S_mo_145852_c2.main)
-- Credit: @PythonProgrammer77 (the owner of the agent is credited as the solver)
-- The earlier PR #436340 has this credit for its independent proof.
-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/145852 (John Stark).
-- Background: Dym and Gohberg, Extensions of band matrices with band inverses,
-- https://doi.org/10.1016/0024-3795(81)90215-9.
-- We use row elimination directly, including for competing solutions whose
-- shifted matrix is assumed only invertible and Hermitian.

open Matrix OMA.S_mo_145852_c2
open scoped ComplexOrder

namespace BandInverse

variable {n k : ℕ} {X Y R L Z : Mat n}

lemma blockPos (k : ℕ) (h : X.PosDef) (i : Fin n) : (blockX k X i).PosDef :=
  h.submatrix Subtype.val_injective

lemma rowSupport (k : ℕ) (X : Mat n) (i j : Fin n) (h : ¬ InWindow k i j) :
    rowsX k X i j = 0 := by
  simp [rowsX, h]

lemma diagRow (k : ℕ) (X : Mat n) (i : Fin n) :
    rowsX k X i i = (blockX k X i)⁻¹ (firstIdx k i) (firstIdx k i) := by
  have hi : InWindow k i i := ⟨le_rfl, Nat.le_add_right _ _⟩
  unfold rowsX
  rw [Matrix.of_apply, dif_pos hi]
  rfl

lemma rowSum (k : ℕ) (Z Y : Mat n) (i j : Fin n)
    (hs : ∀ t, ¬ InWindow k i t → Z i t = 0) :
    (Z * Y) i j = ∑ t : Window k i, Z i t.val * Y t.val j := by
  rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (InWindow k i)]
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun t _ => by rw [hs _ t.property, zero_mul]

lemma window_rows (k : ℕ) (h : X.PosDef) (i j : Fin n) (hij : InWindow k i j) :
    (rowsX k X * X) i j = (1 : Mat n) i j := by
  let u : Window k i := ⟨j, hij⟩
  rw [rowSum k _ _ i j (rowSupport k X i)]
  calc
    _ = ((blockX k X i)⁻¹ * blockX k X i) (firstIdx k i) u := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro t _
      simp [rowsX, t.property, blockX, u]
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (blockPos k h i).isUnit)]
      simp [Matrix.one_apply, firstIdx, u, Subtype.ext_iff]

-- The only row supported in the window and annihilating its columns is zero.
lemma vanishRow (h : X.PosDef) (i : Fin n)
    (hs : ∀ t, ¬ InWindow k i t → Z i t = 0)
    (hz : ∀ j, InWindow k i j → (Z * X) i j = 0) : ∀ j, Z i j = 0 := by
  let v : Window k i → ℂ := fun t => Z i t.val
  have he : v ᵥ* blockX k X i = 0 := by
    funext j
    have hh := hz j.val j.property
    rw [rowSum k _ _ _ _ hs] at hh
    exact hh
  have hv : v = 0 := by
    have ht := congrArg (fun w => w ᵥ* (blockX k X i)⁻¹) he
    rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (blockPos k h i).isUnit), Matrix.vecMul_one, Matrix.zero_vecMul] at ht
    exact ht
  intro j
  by_cases hj : InWindow k i j
  · exact congrFun hv ⟨j,hj⟩
  exact hs j hj

lemma localProduct (hm : Matches k X Y) (i j : Fin n)
    (hs : ∀ t, ¬ InWindow k i t → Z i t = 0) (hj : InWindow k i j) :
    (Z * X) i j = (Z * Y) i j := by
  rw [rowSum k _ _ _ _ hs, rowSum k _ _ _ _ hs]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨ht, hu⟩ := t.property
  obtain ⟨ha, hb⟩ := hj
  rw [hm t.val j (by omega) (by omega)]

lemma factors (k : ℕ) (h : X.PosDef) :
    let R := rowsX k X
    let L := Rᴴ * weights R
    (∀ i j, ¬ InWindow k i j → R i j = 0) ∧
    (∀ i, R i i ≠ 0) ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
    (L * R).IsHermitian ∧ Banded k (L * R) ∧ IsUnit (L * R) := by
  let R := rowsX k X
  let L := Rᴴ * weights R
  have hs : ∀ i j, ¬ InWindow k i j → R i j = 0 := rowSupport k X
  have hd : ∀ i, R i i ≠ 0 := by
    intro i
    dsimp [R]
    rw [diagRow]
    exact ne_of_gt (blockPos k h i).inv.diag_pos
  have hc : ∀ i, star (R i i) = R i i := by
    intro i
    dsimp [R]
    rw [diagRow]
    exact (blockPos k h i).inv.isHermitian.apply _ _
  have hl : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [L, weights, Matrix.mul_diagonal, hs j i (fun hh => hij.not_ge hh.1)]
  have h1 : ∀ i, L i i = 1 := by
    intro i
    simp only [L, weights, Matrix.mul_diagonal, conjTranspose_apply, hc, mul_inv_cancel₀ (hd i)]
  refine ⟨hs, hd, hl, h1, ?_, ?_, ?_⟩
  · apply Matrix.isHermitian_conjTranspose_mul_mul
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    change star (R i i)⁻¹ = (R i i)⁻¹
    rw [star_inv₀, hc]
  · intro i j hij
    change (L * R) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : InWindow k t i
    · have hn : ¬ InWindow k t j := by unfold InWindow at *; omega
      rw [hs t j hn, mul_zero]
    · simp [L, weights, Matrix.mul_diagonal, hs t i ht]
  · have hr : R.IsUpperTriangular := by
      intro i j hij
      exact hs _ _ (fun hh => (not_lt_of_ge hh.1) hij)
    have lu : IsUnit L := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ hl]
      simp [h1]
    have ru : IsUnit R := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hr, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    exact lu.mul ru

-- In an upper entry of row i, the contributions of all previously
-- eliminated rows vanish. The coefficient of row i itself is one.
lemma eliminate (hl : L.IsLowerTriangular) (h1 : ∀ i, L i i = 1)
    (i : Fin n) (ih : ∀ t, t < i → ∀ j, t < j → (R * Y) t j = 0)
    (j : Fin n) (hij : i ≤ j) :
    (L * R * Y) i j = (R * Y) i j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [h1, one_mul]
  · intro t _ hne
    rcases hne.lt_or_gt with ht|ht
    · rw [ih t ht j (ht.trans_le hij), mul_zero]
    · rw [show L i t = 0 from hl ht, zero_mul]
  · simp

lemma unique (hx : X.PosDef) (hm : Matches k X Y) (hzy : Z * Y = 1)
    (hb : Banded k Z) (hh : Z.IsHermitian) (hr : R = rowsX k X)
    (hl : L.IsLowerTriangular) (h1 : ∀ i, L i i = 1)
    (hg : (L * R).IsHermitian) (hf : Banded k (L * R)) :
    Z = L * R := by
  let E := Z - L * R
  have he : E.IsHermitian := hh.sub hg
  have hall : ∀ i, (∀ j, E i j = 0) ∧ (∀ j, i < j → (R * Y) i j = 0) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := eliminate (R := R) (Y := Y) hl h1 i (fun t ht => (ih t ht).2)
      have hs : ∀ t, ¬ InWindow k i t → E i t = 0 := by
        intro t ht
        rcases lt_or_ge t i with h|h
        · rw [← he.apply, (ih t h).1, star_zero]
        · have hno : ¬ (i.val ≤ t.val + k ∧ t.val ≤ i.val + k) :=
            fun a => ht ⟨h,a.2⟩
          simp only [E, Matrix.sub_apply, hb i t hno, hf i t hno, sub_self]
      have ev : ∀ j, E i j = 0 := by
        apply vanishRow hx i hs
        intro j hij
        rw [localProduct hm i j hs hij]
        change ((Z - L * R) * Y) i j = 0
        rw [sub_mul, Matrix.sub_apply, hzy, e j hij.1, hr,
          ← localProduct hm i j (rowSupport k X i) hij, window_rows k hx i j hij, sub_self]
      refine ⟨ev, ?_⟩
      intro j hij
      have hprod : (E * Y) i j = 0 := by
        simp only [Matrix.mul_apply, ev, zero_mul, Finset.sum_const_zero]
      change ((Z - L * R) * Y) i j = 0 at hprod
      rw [sub_mul, Matrix.sub_apply, hzy, e j hij.le, Matrix.one_apply_ne hij.ne,
        zero_sub, neg_eq_zero] at hprod
      exact hprod
  apply sub_eq_zero.mp
  ext i j
  exact (hall i).1 j

-- Conversely the inverse of the proposed band matrix solves the row
-- equations. Use them backwards, reflecting entries by Hermitian symmetry.
lemma matching (hx : X.PosDef) (hy : Y.IsHermitian) (hgy : L * R * Y = 1)
    (hr : R = rowsX k X) (hs : ∀ i j, ¬ InWindow k i j → R i j = 0)
    (hd : ∀ i, R i i ≠ 0) (hl : L.IsLowerTriangular) (h1 : ∀ i, L i i = 1) :
    Matches k X Y := by
  have he : ∀ i j, i ≤ j → (R * Y) i j = (1 : Mat n) i j := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j hij
      have ht : ∀ t, t < i → ∀ u, t < u → (R * Y) t u = 0 := by
        intro t h u htu
        rw [ih t h u htu.le, Matrix.one_apply_ne htu.ne]
      rw [← eliminate hl h1 i ht j hij, hgy]
  have hm : ∀ i j, InWindow k i j → X i j = Y i j := by
    intro i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      have recover : ∀ j, InWindow k i j →
          (∀ t, i < t → InWindow k i t → X t j = Y t j) → X i j = Y i j := by
        intro j hij hp
        have heq : (R * (X - Y)) i j = 0 := by
          rw [mul_sub, Matrix.sub_apply, he i j hij.1, hr, window_rows k hx i j hij, sub_self]
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at heq
        · exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (hd i))
        · intro t _ hne
          by_cases ht : InWindow k i t
          · rw [Matrix.sub_apply, hp t (lt_of_le_of_ne ht.1 (Ne.symm hne)) ht, sub_self, mul_zero]
          · rw [hs i t ht, zero_mul]
        · simp
      have off : ∀ j, i < j → InWindow k i j → X i j = Y i j := by
        intro j hj hij
        apply recover j hij
        intro t hit ht
        rcases le_total t j with h|h
        · exact ih t hit j ⟨h, hij.2.trans (Nat.add_le_add_right ht.1 _)⟩
        rw [← hx.isHermitian.apply t j, ← hy.apply t j,
          ih j hj t ⟨h, ht.2.trans (Nat.add_le_add_right hij.1 _)⟩]
      intro j hij
      rcases hij.1.eq_or_lt with heq|hlt
      · subst j
        apply recover i hij
        intro t hit ht
        rw [← hx.isHermitian.apply t i, ← hy.apply t i, off t hit ht]
      exact off j hlt hij
  intro i j h1' h2'
  rcases le_total i j with hij|hji
  · exact hm i j ⟨hij,h2'⟩
  rw [← hx.isHermitian.apply, ← hy.apply, hm j i ⟨hji,h1'⟩]

lemma shiftHerm (μ : ℝ) : (μ • (1 : Mat n)).IsHermitian :=
  Matrix.isHermitian_one.smul (show IsSelfAdjoint μ from star_trivial _)

lemma outside (μ : ℝ) (i j : Fin n) (h : ¬ (i.val ≤ j.val + k ∧ j.val ≤ i.val + k)) :
    (μ • (1 : Mat n)) i j = 0 := by
  have hn : i ≠ j := by intro h'; subst j; omega
  rw [Matrix.smul_apply, Matrix.one_apply_ne hn, smul_zero]

lemma solution (k : ℕ) (μ : ℝ) (hx : X.PosDef) :
    let R := rowsX k X
    (∀ G, Solves k μ X G ↔ G = Rᴴ * weights R * R - μ • (1 : Mat n)) ∧
    ((∃ G, Solves k μ X G ∧ G.PosSemidef) ↔
      ∀ v : Fin n → ℂ, μ • (star v ⬝ᵥ v) ≤
        star (R *ᵥ v) ⬝ᵥ (weights R *ᵥ (R *ᵥ v))) := by
  let R := rowsX k X
  let L := Rᴴ * weights R
  obtain ⟨hs, hd, hl, h1, hg, hf, hu⟩ := factors k hx
  have sol : ∀ G, Solves k μ X G ↔ G = L * R - μ • (1 : Mat n) := by
    intro G
    constructor
    · rintro ⟨hh, hb, hz, hm⟩
      apply eq_sub_iff_add_eq.mpr
      have hband : Banded k (G + μ • (1 : Mat n)) := by
        intro i j h
        rw [Matrix.add_apply, hb i j h, outside μ i j h, add_zero]
      exact unique hx hm (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz))
        hband (hh.add (shiftHerm μ)) rfl hl h1 hg hf
    · rintro rfl
      unfold Solves
      rw [sub_add_cancel]
      refine ⟨hg.sub (shiftHerm μ), ?_, hu, ?_⟩
      · intro i j h
        rw [Matrix.sub_apply, outside μ i j h, sub_zero]
        exact hf i j h
      exact matching hx hg.inv (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))
        rfl hs hd hl h1
  refine ⟨sol, ?_⟩
  simp only [sol, exists_eq_left, Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [and_iff_right (show (L * R - μ • (1 : Mat n)).IsHermitian from hg.sub (shiftHerm μ))]
  apply forall_congr'
  intro v
  dsimp only [L, R]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, sub_nonneg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec]

end BandInverse

theorem OMA.solution : type_of% @OMA.S_mo_145852_c2.main := by
  intro n k G lam μ hG hlam _
  exact BandInverse.solution k μ (Matrix.PosDef.posSemidef_add hG
    (Matrix.PosDef.one.smul hlam)).inv
