import OMAStatements.S_arxiv_2302_10378_c2

namespace OMA.P_arxiv_2302_10378_c2

private def restrictVec {k : ℕ} (a : Fin (k + 1) → Bool) : Fin k → Bool :=
  fun i => a i.castSucc

private def pencil : ∀ k : ℕ, (Fin (k + 1) → ℝ) → Matrix (Fin k → Bool) (Fin k → Bool) ℝ
  | 0, z, _, _ => z 0
  | k + 1, z, a, b =>
    let z' : Fin (k + 1) → ℝ := fun i => z i.castSucc
    let a' := restrictVec a
    let b' := restrictVec b
    match a (Fin.last k), b (Fin.last k) with
    | false, false => pencil k z' a' b'
    | true, true => -(pencil k z' a' b')
    | false, true => if a' = b' then z (Fin.last (k + 1)) else 0
    | true, false => if a' = b' then z (Fin.last (k + 1)) else 0

private lemma pencil_isSymm : ∀ (k : ℕ) (z : Fin (k + 1) → ℝ), (pencil k z).IsSymm := by
  intro k
  induction k with
  | zero =>
    intro z
    ext a b
    rfl
  | succ k ih =>
    intro z
    rw [Matrix.IsSymm]
    ext a b
    rw [Matrix.transpose_apply]
    simp only [pencil]
    have hih := congr_fun (congr_fun (ih (fun i => z i.castSucc)) (restrictVec a)) (restrictVec b)
    simp only [Matrix.transpose_apply] at hih
    cases ha : a (Fin.last k) <;> cases hb : b (Fin.last k) <;> simp [hih, eq_comm]

private lemma pencil_entries : ∀ (k : ℕ) (z : Fin (k + 1) → ℝ) (i j : Fin k → Bool),
    pencil k z i j = 0 ∨ ∃ v : Fin (k + 1), pencil k z i j = z v ∨ pencil k z i j = -z v := by
  intro k
  induction k with
  | zero =>
    intro z i j
    right
    exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    intro z i j
    simp only [pencil]
    cases hi : i (Fin.last k) <;> cases hj : j (Fin.last k)
    · rcases ih (fun v => z v.castSucc) (restrictVec i) (restrictVec j) with h0 | ⟨v, hv | hv⟩
      · exact Or.inl h0
      · exact Or.inr ⟨v.castSucc, Or.inl hv⟩
      · exact Or.inr ⟨v.castSucc, Or.inr hv⟩
    · split_ifs
      · exact Or.inr ⟨Fin.last (k + 1), Or.inl rfl⟩
      · exact Or.inl rfl
    · split_ifs
      · exact Or.inr ⟨Fin.last (k + 1), Or.inl rfl⟩
      · exact Or.inl rfl
    · rcases ih (fun v => z v.castSucc) (restrictVec i) (restrictVec j) with h0 | ⟨v, hv | hv⟩
      · exact Or.inl (by simp [h0])
      · exact Or.inr ⟨v.castSucc, Or.inr (by simp [hv])⟩
      · exact Or.inr ⟨v.castSucc, Or.inl (by simp [hv])⟩

private def splitEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun a := (a (Fin.last k), restrictVec a)
  invFun p := Fin.snoc p.2 p.1
  left_inv a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, restrictVec]
  right_inv p := by
    ext
    · simp [Fin.snoc_last]
    · simp [restrictVec, Fin.snoc_castSucc]

private lemma pencil_mul_self : ∀ (k : ℕ) (z : Fin (k + 1) → ℝ),
    pencil k z * pencil k z =
      (∑ v : Fin (k + 1), z v ^ 2) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ) := by
  intro k
  induction k with
  | zero =>
    intro z
    ext a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    rw [Matrix.mul_apply]
    simp [pencil, sq]
  | succ k ih =>
    intro z
    let z' : Fin (k + 1) → ℝ := fun v => z v.castSucc
    have hih := ih z'
    ext a b
    rw [Matrix.mul_apply]
    have hsum : ∑ c : Fin (k + 1) → Bool, pencil (k + 1) z a c * pencil (k + 1) z c b =
        ∑ p : Bool × (Fin k → Bool),
          pencil (k + 1) z a ((splitEquiv k).symm p) *
          pencil (k + 1) z ((splitEquiv k).symm p) b := by
      exact Fintype.sum_equiv (splitEquiv k) _ _ (fun c => by simp)
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
    have hrestrict_snoc : ∀ (t : Bool) (c : Fin k → Bool),
        restrictVec ((splitEquiv k).symm (t, c)) = c := by
      intro t c; funext j; simp [splitEquiv, restrictVec, Fin.snoc_castSucc]
    have hlast_snoc : ∀ (t : Bool) (c : Fin k → Bool),
        ((splitEquiv k).symm (t, c)) (Fin.last k) = t := by
      intro t c; simp [splitEquiv, Fin.snoc_last]
    have hEntry : ∀ (a' b' : Fin k → Bool),
        ∑ c : Fin k → Bool, pencil k z' a' c * pencil k z' c b' =
        if a' = b' then ∑ v : Fin (k + 1), z' v ^ 2 else 0 := by
      intro a' b'
      have h := congr_fun (congr_fun hih a') b'
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hsplit_eq : (a = b) ↔ (a (Fin.last k) = b (Fin.last k) ∧ restrictVec a = restrictVec b) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.lastCases h1 (fun j => congr_fun h2 j) i
    simp only [pencil, hlast_snoc, hrestrict_snoc]
    cases ha : a (Fin.last k) <;> cases hb : b (Fin.last k)
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hsplit_eq, ha, hb, true_and]
      have h1 : ∑ c : Fin k → Bool,
          (if restrictVec a = c then z (Fin.last (k + 1)) else 0) *
          (if c = restrictVec b then z (Fin.last (k + 1)) else 0) =
          if restrictVec a = restrictVec b then z (Fin.last (k + 1)) ^ 2 else 0 := by
        rw [Finset.sum_eq_single (restrictVec a)]
        · simp only [↓reduceIte]; split_ifs <;> ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hEntry (restrictVec a) (restrictVec b)]
      split_ifs
      · conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [z', mul_one, add_comm]
      · simp
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsplit_eq, ha, hb,
        Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
      have h1 : ∑ c : Fin k → Bool,
          (if restrictVec a = c then z (Fin.last (k + 1)) else 0) *
          (-pencil k z' c (restrictVec b)) =
          -(z (Fin.last (k + 1)) * pencil k z' (restrictVec a) (restrictVec b)) := by
        rw [Finset.sum_eq_single (restrictVec a)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ c : Fin k → Bool,
          pencil k z' (restrictVec a) c *
          (if c = restrictVec b then z (Fin.last (k + 1)) else 0) =
          pencil k z' (restrictVec a) (restrictVec b) * z (Fin.last (k + 1)) := by
        rw [Finset.sum_eq_single (restrictVec b)]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsplit_eq, ha, hb,
        Bool.true_eq_false, false_and, ↓reduceIte, mul_zero]
      have h1 : ∑ c : Fin k → Bool,
          (-pencil k z' (restrictVec a) c) *
          (if c = restrictVec b then z (Fin.last (k + 1)) else 0) =
          -(pencil k z' (restrictVec a) (restrictVec b) * z (Fin.last (k + 1))) := by
        rw [Finset.sum_eq_single (restrictVec b)]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ c : Fin k → Bool,
          (if restrictVec a = c then z (Fin.last (k + 1)) else 0) *
          pencil k z' c (restrictVec b) =
          z (Fin.last (k + 1)) * pencil k z' (restrictVec a) (restrictVec b) := by
        rw [Finset.sum_eq_single (restrictVec a)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hsplit_eq, ha, hb, true_and]
      have h1 : ∑ c : Fin k → Bool,
          (-pencil k z' (restrictVec a) c) * (-pencil k z' c (restrictVec b)) =
          ∑ c : Fin k → Bool, pencil k z' (restrictVec a) c * pencil k z' c (restrictVec b) := by
        refine Finset.sum_congr rfl fun c _ => by ring
      have h2 : ∑ c : Fin k → Bool,
          (if restrictVec a = c then z (Fin.last (k + 1)) else 0) *
          (if c = restrictVec b then z (Fin.last (k + 1)) else 0) =
          if restrictVec a = restrictVec b then z (Fin.last (k + 1)) ^ 2 else 0 := by
        rw [Finset.sum_eq_single (restrictVec a)]
        · simp only [↓reduceIte]; split_ifs <;> ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, hEntry (restrictVec a) (restrictVec b)]
      split_ifs
      · conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [z', mul_one, add_comm]
      · simp

private lemma pencil_det_ne_zero (k : ℕ) (z : Fin (k + 1) → ℝ) (hz : z ≠ 0) :
    (pencil k z).det ≠ 0 := by
  have hsum_pos : 0 < ∑ v : Fin (k + 1), z v ^ 2 := by
    have hex : ∃ v : Fin (k + 1), z v ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    rcases hex with ⟨v₀, hv₀⟩
    exact Finset.sum_pos' (fun v _ => sq_nonneg (z v))
      ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
  have hdet_sq : (pencil k z).det * (pencil k z).det =
      (∑ v : Fin (k + 1), z v ^ 2) ^ Fintype.card (Fin k → Bool) := by
    rw [← Matrix.det_mul, pencil_mul_self, Matrix.det_smul, Matrix.det_one, mul_one]
  intro h0
  rw [h0, zero_mul] at hdet_sq
  have hpos : 0 < (∑ v : Fin (k + 1), z v ^ 2) ^ Fintype.card (Fin k → Bool) :=
    pow_pos hsum_pos _
  linarith

theorem main :
    ∀ k : ℕ, ∃ M : (Fin (k + 1) → ℝ) → Matrix (Fin k → Bool) (Fin k → Bool) ℝ,
      ∀ z : Fin (k + 1) → ℝ,
        (M z).IsSymm ∧
        (∀ i j, M z i j = 0 ∨ ∃ v : Fin (k + 1), M z i j = z v ∨ M z i j = -z v) ∧
        M z * M z = (∑ v : Fin (k + 1), z v ^ 2) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ) ∧
        (z ≠ 0 → (M z).det ≠ 0) :=
  fun k => ⟨pencil k, fun z =>
    ⟨pencil_isSymm k z, pencil_entries k z, pencil_mul_self k z, pencil_det_ne_zero k z⟩⟩

end OMA.P_arxiv_2302_10378_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378_c2.main :=
  OMA.P_arxiv_2302_10378_c2.main
