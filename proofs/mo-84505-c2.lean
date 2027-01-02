import OMAStatements.S_mo_84505_c2
open Matrix Set
open Filter Relation OMA.S_mo_84505_c2
open scoped Topology
namespace RowProof
variable {n k : ℕ} {m : Fin k → Minor n} {A B : Mat n}

private def mix (A B : Mat n) (s : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if i ∈ s then B i j else A i j

private lemma nearby (hA : A ∈ region m) :
    ∀ᶠ B in 𝓝[region m] A, ReflTransGen (step (region m)) A B := by
  have h : ∀ᶠ B in 𝓝 A, ∀ s, signs m (mix A B s) := by
    simp only [signs, eventually_all]
    intro s t
    have hc : Continuous (fun B =>
        (mix A B s).submatrix (m t).rows (m t).cols) := by
      apply continuous_matrix
      intro i j
      simp only [submatrix_apply, mix, of_apply]
      split <;> fun_prop
    have he : mix A A s = A := by ext; simp [mix]
    apply (isOpen_lt (continuous_const.mul hc.matrix_det) continuous_const).eventually_mem
    simpa only [mem_ofPred_eq, Pi.mul_apply, he] using hA.2 t
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with B hs hB
  have hm (s) : mix A B s ∈ region m := by
    refine ⟨?_, hs s⟩
    intro i j
    simp only [mix, of_apply]
    split
    · exact hB.1 i j
    · exact hA.1 i j
  have reach (s) : ReflTransGen (step (region m)) A (mix A B s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mix A B ∅ = A := by ext; simp [mix]
      rw [he]
    | @insert r s _ ih =>
      refine ih.tail ⟨hm s, hm _, r, ?_⟩
      intro i hi
      funext j
      simp [mix, hi]
  have he : mix A B Finset.univ = B := by ext; simp [mix]
  exact he ▸ reach Finset.univ


private lemma affineDet (d : Minor n) (r : Fin n)
    (hr : ∀ i, i ≠ r → A i = B i) (a b : ℝ) (hab : a + b = 1) :
    ((a • A + b • B).submatrix d.rows d.cols).det =
      a * (A.submatrix d.rows d.cols).det + b * (B.submatrix d.rows d.cols).det := by
  let X := A.submatrix d.rows d.cols
  let Y := B.submatrix d.rows d.cols
  let Z := (a • A + b • B).submatrix d.rows d.cols
  have same (i) (hi : d.rows i ≠ r) (j) : X i j = Y i j :=
    congrFun (hr _ hi) (d.cols j)
  have fixed (i) (hi : d.rows i ≠ r) (j) : Z i j = X i j := by
    change a * X i j + b * Y i j = X i j
    rw [← same i hi j, ← add_mul, hab, one_mul]
  change Z.det = a * X.det + b * Y.det
  by_cases h : ∃ i, d.rows i = r
  · obtain ⟨i, hi⟩ := h
    have hn (l) (hl : l ≠ i) : d.rows l ≠ r := hi ▸ d.rows.injective.ne hl
    have hz : Z = X.updateRow i (a • X i + b • Y i) := by
      ext l j
      by_cases hl : l = i
      · subst l
        rw [updateRow_self]
        rfl
      rw [updateRow_ne hl]
      exact fixed l (hn l hl) j
    have hy : X.updateRow i (Y i) = Y := by
      ext l j
      by_cases hl : l = i
      · subst l
        rw [updateRow_self]
      rw [updateRow_ne hl]
      exact same l (hn l hl) j
    rw [hz, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, hy]
    simp
  · push Not at h
    have he : X = Y := by ext i j; exact same i (h i) j
    have hz : Z = X := by ext i j; exact fixed i (h i) j
    rw [hz, ← he, ← add_mul, hab, one_mul]

private lemma edge (h : step (region m) A B) : JoinedIn (region m) A B := by
  obtain ⟨ha, hb, r, hr⟩ := h
  have hc := (convex_segment A B).isPathConnected ⟨A, left_mem_segment ℝ A B⟩
  apply (hc.joinedIn A (left_mem_segment ℝ A B) B (right_mem_segment ℝ A B)).mono
  rintro _ ⟨a,b,ha',hb',hab,rfl⟩
  constructor
  · intro i j
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha' (ha.1 i j))
      (mul_nonpos_of_nonneg_of_nonpos hb' (hb.1 i j))
  intro t
  rw [affineDet (m t) r hr a b hab]
  have neg (x y c : ℝ) (hx : c * x < 0) (hy : c * y < 0) :
      c * (a * x + b * y) < 0 := by
    rw [show c * (a * x + b * y) = a * (c*x) + b * (c*y) by ring]
    rcases ha'.eq_or_lt with h | h
    · subst a
      simp only [zero_add, zero_mul] at hab ⊢
      rw [hab, one_mul]; exact hy
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx)
      (mul_nonpos_of_nonneg_of_nonpos hb' hy.le)
  exact neg _ _ _ (ha.2 t) (hb.2 t)

theorem criterion : IsPathConnected (region m) ↔
    (region m).Nonempty ∧ ∀ A ∈ region m, ∀ B ∈ region m,
      ReflTransGen (step (region m)) A B := by
  constructor
  · intro h
    refine ⟨h.isConnected.1, ?_⟩
    intro A ha B hb
    let : Std.Symm (step (region m)) := ⟨by
      rintro X Y ⟨hx,hy,r,hr⟩
      exact ⟨hy,hx,r,fun i hi => (hr i hi).symm⟩⟩
    exact h.isConnected.2.induction₂ (ReflTransGen (step (region m)))
      (fun _ hx => nearby hx) (fun _ _ _ _ _ _ => ReflTransGen.trans)
      (fun x y _ _ => ReflTransGen.stdSymm.symm x y) ha hb
  rintro ⟨⟨A,ha⟩,h⟩
  refine ⟨A,ha,?_⟩
  intro B hb
  have chain := h A ha B hb
  clear hb
  induction chain with
  | refl => exact JoinedIn.refl ha
  | tail _ e ih => exact ih.trans (edge e)

end RowProof

theorem OMA.solution : type_of% @OMA.S_mo_84505_c2.main :=
  fun _ _ _ => RowProof.criterion
