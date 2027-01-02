import OMAStatements.S_mo_4672_c2

namespace OMA.P_mo_4672_c2
open OMA.S_mo_4672_c2 MvPolynomial MeasureTheory

def g {R : Type*} [CommRing R] (m : ℕ) (u : R) : R :=
  ∏ k ∈ Finset.range m, (u ^ 2 - ((2 * k + 2) ^ 2 : ℕ))

noncomputable def l {n : ℕ} (m : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  C (4 * m : ℝ) * X i - C (2 * m : ℝ)

noncomputable def p {n : ℕ} (m : ℕ) (a b : Fin n) : MvPolynomial (Fin n) ℝ :=
  (g m (l m a) ^ 2 + g m (l m b) ^ 2) * l m a

lemma eval_p {n : ℕ} (m : ℕ) (a b : Fin n) (x : Fin n → ℝ) :
    eval x (p m a b) = (g m (eval x (l m a)) ^ 2 + g m (eval x (l m b)) ^ 2) * eval x (l m a) := by
  simp [p, g, map_prod]

lemma deg_p {n : ℕ} (m : ℕ) (a b : Fin n) : (p m a b).totalDegree ≤ 4 * m + 1 := by
  have h : ∀ i : Fin n, (l m i).totalDegree ≤ 1 := fun i =>
    (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
  have h2 : ∀ i : Fin n, (g m (l m i)).totalDegree ≤ 2 * m := fun i => by
    refine (totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ 2 fun k _ => ?_).trans (by simp [mul_comm])
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans (by linarith [h i])) ?_)
    rw [← map_natCast C, totalDegree_C]; omega
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_add _ _).trans (max_le ?_ ?_)) (h a))
  all_goals exact (totalDegree_pow _ _).trans (by linarith [h2 a, h2 b])

lemma g_sep (m j : ℕ) : 1 ≤ g m (-(2 * j + 1) : ℝ) ^ 2 := by
  have h : g m (-(2 * j + 1) : ℤ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => by
    push_cast; ring_nf; omega
  have h' := sq_pos_of_ne_zero h
  unfold g at h' ⊢
  exact_mod_cast h'

lemma mean_zero {n : ℕ} (m : ℕ) (a b : Fin n) : ∫ x in unitCube n, eval x (p m a b) = 0 := by
  have hc : unitCube n = Set.Icc 0 1 := by
    ext x; simp [unitCube, Pi.le_def, forall_and]
  have hl : ∀ (x : Fin n → ℝ) i, eval (1 - x) (l m i) = -eval x (l m i) := fun x i => by
    simp [l]; ring
  have hp : ∀ x, eval (1 - x) (p m a b) = -eval x (p m a b) := fun x => by simp [eval_p, hl, g]
  have h := (Measure.measurePreserving_sub_left volume (1 : Fin n → ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_subLeft 1) (fun x => eval x (p m a b)) (Set.Icc 0 1)
  simp only [hp, integral_neg, Set.preimage_const_sub_Icc, sub_self, sub_zero] at h
  rw [hc]; linarith

lemma avoid {n m : ℕ} (a b : Fin n) (x : Fin n → ℝ) (hx : x ∈ sublevel (p m a b) (1 / 2))
    (hl : eval x (l m a) ≤ -1) (j : ℕ)
    (hj : eval x (l m a) = -(2 * j + 1) ∨ eval x (l m b) = -(2 * j + 1)) : False := by
  have h := (abs_le.1 hx.2).1
  rw [eval_p] at h
  have h1 : 1 ≤ g m (eval x (l m a)) ^ 2 + g m (eval x (l m b)) ^ 2 := by
    rcases hj with hj | hj <;> rw [hj] <;>
      linarith [g_sep m j, sq_nonneg (g m (eval x (l m a))), sq_nonneg (g m (eval x (l m b)))]
  nlinarith

lemma same {n m : ℕ} (a b c : Fin n) (hc : c = a ∨ c = b)
    (K : Set (sublevel (p m a b) (1 / 2))) (hK : IsPreconnected K)
    (u v : sublevel (p m a b) (1 / 2)) (hu : u ∈ K) (hv : v ∈ K) (i i' : ℕ)
    (ua : eval u.1 (l m a) ≤ -2)
    (uc : eval u.1 (l m c) = -(2 * i + 2)) (vc : eval v.1 (l m c) = -(2 * i' + 2)) : i' ≤ i := by
  have cont : ∀ c : Fin n, ContinuousOn (fun z : sublevel (p m a b) (1 / 2) => eval z.1 (l m c)) K :=
    fun c => ((continuous_eval _).comp continuous_subtype_val).continuousOn
  have left : ∀ z ∈ K, eval z.1 (l m a) ≤ -1 := fun z hz => by
    by_contra h
    obtain ⟨w, _, hw⟩ := hK.intermediate_value hu hz (cont a) ⟨by linarith, (not_le.1 h).le⟩
    exact avoid a b w.1 w.2 hw.le 0 (Or.inl (by simpa using hw))
  by_contra! h
  have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
  obtain ⟨z, hz, hz'⟩ := hK.intermediate_value hv hu (cont c)
    (show (-(2 * (i + 1 : ℕ) + 1) : ℝ) ∈ Set.Icc _ _ by push_cast; constructor <;> linarith)
  refine avoid a b z.1 z.2 (left z hz) (i + 1) ?_
  rcases hc with rfl | rfl
  exacts [.inl hz', .inr hz']

theorem many {n m : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ((m * m : ℕ) : ℕ∞) ≤ ENat.card (ConnectedComponents (sublevel (p m a b) (1 / 2))) := by
  let pt : Fin m × Fin m → Fin n → ℝ := fun q k =>
    if k = a then (m - 1 - (q.1 : ℕ)) / (2 * m) else
      if k = b then (m - 1 - (q.2 : ℕ)) / (2 * m) else 0
  have val : ∀ k : Fin m, 4 * (m : ℝ) * ((m - 1 - (k : ℕ)) / (2 * m)) - 2 * m = -(2 * (k : ℕ) + 2)
      ∧ 0 ≤ ((m : ℝ) - 1 - (k : ℕ)) / (2 * m) ∧ ((m : ℝ) - 1 - (k : ℕ)) / (2 * m) ≤ 1 := fun k => by
    have : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.2
    have : (0 : ℝ) ≤ (k : ℕ) := by positivity
    have : (m : ℝ) ≠ 0 := by linarith
    exact ⟨by field_simp; ring, div_nonneg (by linarith) (by positivity),
      div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have pa : ∀ q, eval (pt q) (l m a) = -(2 * (q.1 : ℕ) + 2) := fun q => by simp [l, pt, val]
  have pb : ∀ q, eval (pt q) (l m b) = -(2 * (q.2 : ℕ) + 2) := fun q => by simp [l, pt, val, hab.symm]
  have mem : ∀ q, pt q ∈ sublevel (p m a b) (1 / 2) := by
    refine fun q => ⟨fun k => ?_, ?_⟩
    · simp only [pt]
      split_ifs
      exacts [(val _).2, (val _).2, by simp]
    · have root : ∀ k < m, g m (-(2 * k + 2) : ℝ) = 0 := fun k hk =>
        Finset.prod_eq_zero (Finset.mem_range.2 hk) (by push_cast; ring)
      rw [eval_p, pa, pb, root _ q.1.2, root _ q.2.2]
      norm_num
  let F q : ConnectedComponents (sublevel (p m a b) (1 / 2)) := .mk ⟨pt q, mem q⟩
  have key : ∀ q r, F q = F r → r.1 ≤ q.1 ∧ r.2 ≤ q.2 := fun q r h => by
    have hr := ConnectedComponents.coe_eq_coe'.1 h.symm
    have ua : eval (pt q) (l m a) ≤ -2 := by
      rw [pa]; linarith [(q.1 : ℕ).cast_nonneg (α := ℝ)]
    exact ⟨same a b a (.inl rfl) _ isPreconnected_connectedComponent _ _ mem_connectedComponent
        hr _ _ ua (pa q) (pa r),
      same a b b (.inr rfl) _ isPreconnected_connectedComponent _ _ mem_connectedComponent
        hr _ _ ua (pb q) (pb r)⟩
  have := ENat.card_le_card_of_injective (f := F) fun q r h =>
    Prod.ext (le_antisymm (key r q h.symm).1 (key q r h).1) (le_antisymm (key r q h.symm).2 (key q r h).2)
  simpa [ENat.card_eq_coe_fintype_card] using this

end OMA.P_mo_4672_c2

open OMA.P_mo_4672_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_4672_c2.main := by
  rintro n hn ⟨C, hC⟩
  have h := hC (5 * (5 * C + 1)) (p (5 * C + 1) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
    (1 / 2) (by omega) ((deg_p _ _ _).trans (by omega)) (mean_zero _ _ _) (by norm_num)
  have h2 := (many (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp)).trans h
  have h3 : (5 * C + 1) * (5 * C + 1) ≤ C * (5 * (5 * C + 1)) := by exact_mod_cast h2
  nlinarith
