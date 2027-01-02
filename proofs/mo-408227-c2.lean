import OMAStatements.S_mo_408227_c2

open OMA.S_mo_408227_c2

namespace OMA.P_mo_408227_c2

/-! Additive closure of a semigroup ideal is closed under multiplication. -/

private lemma closure_mul_left {R : Type} [Ring R] {B : Set R} (hB : IsSemigroupIdeal B)
    (r : R) {x : R} (hx : x ∈ AddSubgroup.closure B) : r * x ∈ AddSubgroup.closure B := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact AddSubgroup.subset_closure (hB r y hy).1
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | neg y _ hy => rw [mul_neg]; exact neg_mem hy

private lemma closure_mul_right {R : Type} [Ring R] {B : Set R} (hB : IsSemigroupIdeal B)
    (r : R) {x : R} (hx : x ∈ AddSubgroup.closure B) : x * r ∈ AddSubgroup.closure B := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact AddSubgroup.subset_closure (hB r y hy).2
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | neg y _ hy => rw [neg_mul]; exact neg_mem hy

private lemma part1 (R : Type) [Ring R] [IsSimpleRing R] (B : Set R) (hB : IsSemigroupIdeal B)
    (hne : ∃ b ∈ B, b ≠ 0) : AddSubgroup.closure B = ⊤ := by
  obtain ⟨b, hb, hb0⟩ := hne
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' (AddSubgroup.closure B : Set R)
    (zero_mem _) (fun hx hy => add_mem hx hy) (fun hx => neg_mem hx)
    (fun {x y} hy => closure_mul_left hB x hy) (fun {x y} hx => closure_mul_right hB y hx)
  have hmem : ∀ x, x ∈ I ↔ x ∈ AddSubgroup.closure B := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  rcases IsSimpleOrder.eq_bot_or_eq_top I with h | h
  · exfalso
    have : b ∈ I := (hmem b).mpr (AddSubgroup.subset_closure hb)
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact hb0 this
  · rw [eq_top_iff]
    intro x _
    have : x ∈ I := by rw [h]; trivial
    exact (hmem x).mp this

private lemma part2 (D : Type) [DivisionRing D] (B : Set D) (hB : IsSemigroupIdeal B)
    (hne : ∃ b ∈ B, b ≠ 0) : B = Set.univ := by
  obtain ⟨b, hb, hb0⟩ := hne
  rw [Set.eq_univ_iff_forall]
  intro x
  have h := (hB (x * b⁻¹) b hb).1
  rwa [mul_assoc, inv_mul_cancel₀ hb0, mul_one] at h

/-! Matrices. -/

variable {K : Type} [Field K] {n : ℕ}

/-- If every column of `C` is in the range of `H`, then `C = H * Q`. -/
private lemma lift_cols (H C : Matrix (Fin n) (Fin n) K)
    (h : ∀ j, ∃ q : Fin n → K, H.mulVec q = fun i => C i j) : ∃ Q, C = H * Q := by
  choose q hq using h
  refine ⟨Matrix.of fun i j => q j i, ?_⟩
  ext i j
  have := congrFun (hq j) i
  rw [← this]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma exists_P (A C : Matrix (Fin n) (Fin n) K) (hrk : C.rank ≤ A.rank) :
    ∃ P : Matrix (Fin n) (Fin n) K, ∀ w ∈ LinearMap.range C.mulVecLin,
      ∃ v, (P * A).mulVec v = w := by
  set U := LinearMap.range A.mulVecLin with hU
  set W := LinearMap.range C.mulVecLin with hW
  have hsr : Module.finrank K W ≤ Module.finrank K U := hrk
  let bU := Module.finBasis K U
  let bW := Module.finBasis K W
  let T : U →ₗ[K] W := bU.constr K fun i =>
    if h : (i : ℕ) < Module.finrank K W then bW ⟨i, h⟩ else 0
  have hT : LinearMap.range T = ⊤ := by
    rw [eq_top_iff, ← bW.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨bU ⟨j, lt_of_lt_of_le j.2 hsr⟩, ?_⟩
    simp only [T, Module.Basis.constr_basis]
    rw [dif_pos j.2]
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (W.subtype ∘ₗ T)
  refine ⟨LinearMap.toMatrix' g, fun w hw => ?_⟩
  have hw' : (⟨w, hw⟩ : W) ∈ LinearMap.range T := by rw [hT]; trivial
  obtain ⟨u, hu⟩ := hw'
  obtain ⟨v, hv⟩ := u.2
  refine ⟨v, ?_⟩
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have h1 : A.mulVec v = (u : Fin n → K) := hv
  rw [h1]
  have h2 := LinearMap.congr_fun hg u
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h2
  rw [h2, hu]

private lemma factor (A C : Matrix (Fin n) (Fin n) K) (hrk : C.rank ≤ A.rank) :
    ∃ P Q : Matrix (Fin n) (Fin n) K, C = P * A * Q := by
  obtain ⟨P, hP⟩ := exists_P A C hrk
  obtain ⟨Q, hQ⟩ := lift_cols (P * A) C (fun j => by
    have hmem : (fun i => C i j) ∈ LinearMap.range C.mulVecLin :=
      ⟨Pi.single j 1, by
        ext i
        simp [Matrix.mulVec_single]⟩
    exact hP _ hmem)
  exact ⟨P, Q, hQ⟩

private lemma part4 (n r : ℕ) :
    IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ r} := by
  intro X A hA
  exact ⟨le_trans (Matrix.rank_mul_le_right X A) hA, le_trans (Matrix.rank_mul_le_left A X) hA⟩

private lemma part3 (n : ℕ) (B : Set (Matrix (Fin n) (Fin n) K)) (hB : IsSemigroupIdeal B)
    (hne : B.Nonempty) : ∃ r ≤ n, B = {A | A.rank ≤ r} := by
  classical
  let S : Set ℕ := {k | ∃ A ∈ B, A.rank = k}
  have hSne : S.Nonempty := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨A.rank, A, hA, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro k ⟨A, -, rfl⟩
    exact Matrix.rank_le_width A
  obtain ⟨A0, hA0, hr⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨sSup S, ?_, ?_⟩
  · rw [← hr]; exact Matrix.rank_le_width A0
  · ext C
    constructor
    · intro hC
      exact le_csSup hSbdd ⟨C, hC, rfl⟩
    · intro hC
      have hC' : C.rank ≤ A0.rank := by rw [hr]; exact hC
      obtain ⟨P, Q, rfl⟩ := factor A0 C hC'
      exact (hB Q (P * A0) (hB P A0 hA0).1).2

private lemma part5 (n : ℕ) (hn : 2 ≤ n) :
    IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ∧
      AddSubgroup.closure {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} = ⊤ ∧
      {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ≠ Set.univ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨part4 n (n - 1), ?_, ?_⟩
  · apply part1 _ _ (part4 n (n - 1))
    refine ⟨Matrix.diagonal (Pi.single (0 : Fin n) (1 : K) : Fin n → K), ?_, ?_⟩
    · show (Matrix.diagonal (Pi.single (0 : Fin n) (1 : K) : Fin n → K)).rank ≤ n - 1
      rw [Matrix.rank_diagonal]
      have : Fintype.card {i : Fin n // (Pi.single (0 : Fin n) (1 : K) : Fin n → K) i ≠ 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, by simp⟩, ?_⟩
        rintro ⟨i, hi⟩
        apply Subtype.ext
        show i = 0
        by_contra h
        exact hi (Pi.single_eq_of_ne h 1)
      rw [this]; omega
    · intro h
      have := congrFun (congrFun h 0) 0
      simp at this
  · intro h
    have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} := by
      rw [h]; trivial
    have h2 : (1 : Matrix (Fin n) (Fin n) K).rank = n := by
      rw [Matrix.rank_one, Fintype.card_fin]
    simp only [Set.mem_ofPred_eq, h2] at h1
    omega

end OMA.P_mo_408227_c2

open OMA.P_mo_408227_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_408227_c2.main :=
  ⟨fun R _ _ B hB hne => part1 R B hB hne, fun D _ B hB hne => part2 D B hB hne,
    fun _ _ n B hB hne => part3 n B hB hne, fun _ _ n r => part4 n r,
    fun _ _ n hn => part5 n hn⟩
