import OMAStatements.S_mo_368498_c2

open Matrix OMA.S_mo_368498_c2
namespace TripleProof

variable {I J : Type} [Fintype I] [Fintype J]

private abbrev q : ℤ →+* ℚ := Int.castRingHom ℚ

/-- Select a row basis. Its integer determinant is a unit by TU. -/
private lemma integral (B : Matrix I J ℤ) (tu : B.IsTotallyUnimodular)
    (x : J → ℚ) (b : I → ℤ) (hx : B.map q *ᵥ x = q ∘ b)
    (inj : Function.Injective (B.map q).mulVec) :
    ∃ z : J → ℤ, q ∘ z = x := by
  classical
  let C := B.map q
  obtain ⟨K, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ C.row
  let : Fintype K := Fintype.ofInjective f hf
  have hr : C.rank = Fintype.card J := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := C.mulVecLin) inj, Module.finrank_pi]
  have hc : Fintype.card K = Fintype.card J := by
    rw [← hr, C.rank_eq_finrank_span_row, ← hs]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := Fintype.equivOfCardEq hc.symm
  let D := B.submatrix (f ∘ e) id
  have hu : IsUnit (D.map q) :=
    linearIndependent_rows_iff_isUnit.mp (hi.comp e e.injective)
  have hn : D.det ≠ 0 := by
    intro h
    have hq : IsUnit (q D.det) := by
      rw [RingHom.map_det]
      exact (isUnit_iff_isUnit_det _).mp hu
    exact hq.ne_zero (by rw [h, map_zero])
  have hd : IsUnit D.det := by
    obtain ⟨s, he⟩ := ((isTotallyUnimodular_iff_fintype B).mp tu) J (f ∘ e) id
    change (s : ℤ) = D.det at he
    rw [← he] at hn ⊢
    cases s <;> simp at hn ⊢
  let y := b ∘ f ∘ e
  refine ⟨D⁻¹ *ᵥ y, mulVec_injective_of_isUnit hu ?_⟩
  funext i
  rw [← RingHom.map_mulVec, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  exact (congrFun hx (f (e i))).symm

omit [Fintype I] in
/-- Move along a null direction until one more coordinate vanishes. -/
private lemma reduceSupport (C : Matrix I J ℚ) (x d : J → ℚ)
    (pos : ∀ i, 0 ≤ x i) (ker : C *ᵥ d = 0)
    (fix : ∀ i, x i = 0 → d i = 0) (hd : ∃ i, 0 < d i) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ C *ᵥ y = C *ᵥ x ∧
      (∀ i, x i = 0 → y i = 0) ∧ ∃ i, y i = 0 ∧ x i ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => 0 < d i)
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hd
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun i => x i / d i) hS
  have hj' := (Finset.mem_filter.mp hj).2
  let t := x j / d j
  have ht : 0 ≤ t := div_nonneg (pos j) hj'.le
  refine ⟨x - t • d, ?_, by rw [mulVec_sub, mulVec_smul, ker, smul_zero, sub_zero],
    fun i h => by simp [h, fix i h], j, ?_, fun h => hj'.ne' (fix j h)⟩
  · intro i
    change 0 ≤ x i - t * d i
    apply sub_nonneg.mpr
    by_cases h : 0 < d i
    · exact (le_div_iff₀ h).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)).trans (pos i)
  · exact sub_eq_zero.mpr (div_mul_cancel₀ (x j) hj'.ne').symm

/-- Nonnegative integral feasibility, preserving all prescribed zero coordinates. -/
private lemma roundTU (B : Matrix I J ℤ) (tu : B.IsTotallyUnimodular)
    (u : J → ℚ) (pos : ∀ i, 0 ≤ u i) (hu : B.map q *ᵥ u = 1) :
    ∃ z : J → ℤ, (∀ i, 0 ≤ z i) ∧ B *ᵥ z = 1 ∧ ∀ i, u i = 0 → z i = 0 := by
  classical
  let C := B.map q
  let S : Set (Set J) := {s | ∃ x : J → ℚ, (∀ i, 0 ≤ x i) ∧ C *ᵥ x = 1 ∧
    (∀ i, u i = 0 → x i = 0) ∧ s = {i | x i = 0}}
  obtain ⟨s, ⟨x, px, hx, ux, rfl⟩, mx⟩ := Set.Finite.exists_maximalFor id S
    (Set.toFinite _) ⟨_, u, pos, hu, fun _ h => h, rfl⟩
  have noDir (d : J → ℚ) (hd : C *ᵥ d = 0) (hz : ∀ i, x i = 0 → d i = 0) :
      ¬ ∃ i, 0 < d i := by
    intro hp
    obtain ⟨y, py, hy, xy, i, yi, xi⟩ := reduceSupport C x d px hd hz hp
    have hmem : {i | y i = 0} ∈ S :=
      ⟨y, py, hy.trans hx, fun i h => xy i (ux i h), rfl⟩
    exact xi (mx hmem (fun {i} h => xy i h) yi)
  let Z := {i // x i = 0}
  let D := (B.fromRows (1 : Matrix J J ℤ)).submatrix
    (Sum.map id (Subtype.val : Z → J)) id
  have td : D.IsTotallyUnimodular :=
    ((fromRows_one_isTotallyUnimodular_iff B).mpr tu).submatrix _ _
  have right (v : J → ℚ) (i : Z) : (D.map q *ᵥ v) (.inr i) = v i := by
    simp [D, mulVec, dotProduct, Matrix.one_apply]
  have inj : Function.Injective (D.map q).mulVec := by
    intro v w h
    have he : D.map q *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
    have hk : C *ᵥ (v - w) = 0 := funext fun i => congrFun he (.inl i)
    have hz (i) (hi : x i = 0) : (v - w) i = 0 :=
      (right _ ⟨i, hi⟩).symm.trans (congrFun he (.inr ⟨i, hi⟩))
    have hn := noDir _ hk hz
    have hp := noDir (-(v-w)) (by rw [mulVec_neg, hk, neg_zero]) (fun i h => by rw [Pi.neg_apply, hz i h, neg_zero])
    funext i
    exact sub_eq_zero.mp (le_antisymm (le_of_not_gt (fun h => hn ⟨i,h⟩))
      (le_of_not_gt (fun h => hp ⟨i, neg_pos.mpr h⟩)))
  obtain ⟨z, rfl⟩ := integral D td x (Sum.elim (fun _ => 1) (fun _ => 0)) (by
    funext i
    cases i with
    | inl i => exact (congrFun hx i).trans (map_one q).symm
    | inr i => exact (right x i).trans (i.property.trans (map_zero q).symm)) inj
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    simpa [q] using px i
  · funext i
    apply Int.cast_injective (α := ℚ)
    change q ((B *ᵥ z) i) = q 1
    rw [RingHom.map_mulVec, map_one]
    exact congrFun hx i
  · intro i h
    simpa [q] using ux i h

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}

private lemma edgeSum {e : Fin m} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ i, A i e = if i = a ∨ i = b ∨ i = c then 1 else 0)
    (x : Fin n → ℤ) : (Aᵀ *ᵥ x) e = x a + x b + x c := by
  have he (i) : A i e * x i = if i ∈ ({a,b,c} : Finset _) then x i else 0 := by
    simp [h, ite_mul]
  simp only [mulVec, dotProduct, transpose_apply, he, Finset.sum_ite_mem,
    Finset.univ_inter]
  simp [ab, ac, bc, add_assoc]

private lemma gram (x : Fin n → ℤ) :
    x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = 0 ↔ Aᵀ *ᵥ x = 0 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dotProduct_self_eq_zero]

private def weight : Fin 3 → ℤ := ![-3, 1, 2]

private lemma distinct : ∀ a b c : Fin 3,
    weight a + weight b + weight c = 0 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide

private lemma criterion (ha : TripleMatrix A) : Tripartite A ↔ GramTest A := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨weight ∘ f, fun i => ?_, (gram _).mpr ?_⟩
    · change weight (f i) = -3 ∨ weight (f i) = 1 ∨ weight (f i) = 2
      generalize f i = j
      fin_cases j <;> decide
    funext e
    obtain ⟨a,b,c,ab,ac,bc,h⟩ := ha e
    rw [edgeSum ab ac bc h]
    exact (distinct _ _ _).mpr ⟨hf e a b (by simp [h]) (by simp [h]) ab,
      hf e a c (by simp [h]) (by simp [h]) ac, hf e b c (by simp [h]) (by simp [h]) bc⟩
  · rintro ⟨x, hx, hg⟩
    have hex (i) : ∃ j, weight j = x i := by
      rcases hx i with h|h|h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
    choose f hf using hex
    refine ⟨f, ?_⟩
    intro e i j hi hj hij
    obtain ⟨a,b,c,ab,ac,bc,h⟩ := ha e
    have hs := congrFun ((gram _).mp hg) e
    rw [edgeSum ab ac bc h, ← hf, ← hf, ← hf, Pi.zero_apply, distinct] at hs
    rw [h] at hi hj
    split at hi <;> [skip; contradiction]
    split at hj <;> [skip; contradiction]
    rename_i hi' hj'
    grind

private lemma edgeRat {e : Fin m} {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ i, A i e = if i = a ∨ i = b ∨ i = c then 1 else 0)
    (x : Fin n → ℚ) : (Aᵀ.map q *ᵥ x) e = x a + x b + x c := by
  have he (i) : q (A i e) * x i = if i ∈ ({a,b,c} : Finset _) then x i else 0 := by
    simp [h, ite_mul, apply_ite q]
  simp only [mulVec, dotProduct, map_apply, transpose_apply, he, Finset.sum_ite_mem,
    Finset.univ_inter]
  simp [ab, ac, bc, add_assoc]

private lemma sufficient (ha : TripleMatrix A) (tu : A.IsTotallyUnimodular) :
    GramTest A := by
  obtain ⟨z, pz, hz, -⟩ := roundTU Aᵀ tu.transpose (fun _ => 1/3) (by intros; norm_num)
    (by
      funext e
      obtain ⟨a,b,c,ab,ac,bc,h⟩ := ha e
      rw [edgeRat ab ac bc h]
      norm_num)
  let u : Fin n → ℚ := fun i => if z i = 0 then 1/2 else 0
  have hu : Aᵀ.map q *ᵥ u = 1 := by
    funext e
    obtain ⟨a,b,c,ab,ac,bc,h⟩ := ha e
    have eq := congrFun hz e
    rw [edgeSum ab ac bc h, Pi.one_apply] at eq
    rw [edgeRat ab ac bc h, Pi.one_apply]
    have pa := pz a
    have pb := pz b
    have pc := pz c
    unfold u
    split_ifs <;> first | norm_num; done | omega
  obtain ⟨w, pw, hw, dis⟩ := roundTU Aᵀ tu.transpose u
    (by intro i; unfold u; split <;> norm_num) hu
  let x := fun i => if z i = 0 then (if w i = 0 then (2 : ℤ) else 1) else -3
  refine ⟨x, fun i => by unfold x; split_ifs <;> simp, (gram _).mpr ?_⟩
  funext e
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := ha e
  have ez := congrFun hz e
  have ew := congrFun hw e
  rw [edgeSum ab ac bc h, Pi.one_apply] at ez ew
  rw [edgeSum ab ac bc h, Pi.zero_apply]
  have val (i) (hi : z i ≤ 1) (hj : w i ≤ 1) : x i = 2 - 5 * z i - w i := by
    have pi := pz i
    have pj := pw i
    have di : z i ≠ 0 → w i = 0 := fun h => dis i (if_neg h)
    unfold x
    split_ifs <;> omega
  have za := pz a
  have zb := pz b
  have zc := pz c
  have wa := pw a
  have wb := pw b
  have wc := pw c
  rw [val a (by omega) (by omega), val b (by omega) (by omega), val c (by omega) (by omega)]
  omega

private def ex : Matrix (Fin 6) (Fin 3) ℤ :=
  !![0,0,1; 0,1,0; 1,0,0; 1,1,0; 1,0,1; 0,1,1]

private lemma triples : TripleMatrix ex := by
  intro e
  fin_cases e
  · exact ⟨2,3,4, by decide⟩
  · exact ⟨1,3,5, by decide⟩
  · exact ⟨0,4,5, by decide⟩

private lemma strict : ¬ ex.IsTotallyUnimodular := by
  intro h
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff ex).mp h 3 ![3,4,5] id
  have hd : (ex.submatrix ![3,4,5] id).det = -2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [hd] at hs
  cases s <;> contradiction

end TripleProof

open TripleProof in
theorem OMA.solution : type_of% @OMA.S_mo_368498_c2.main := by
  refine ⟨fun _ _ _ h => ⟨criterion h, sufficient h⟩,
    6, 3, ex, triples, (criterion triples).mp ?_, strict⟩
  exact ⟨![0,1,2,0,1,2], by decide⟩
