import OMAStatements.S_arxiv_2307_03570

/-! Let multiplication by `x` on `ℚ(x)` be the pencil: a basis gives a right eigenvector and the
trace-dual basis a left eigenvector. Write both as mixtures of nearby rational vectors. This makes
the absorption probabilities strictly positive while preserving the zero matrix-game residual at
the prescribed value. -/

section

open Finset Matrix OMA.S_arxiv_2307_03570

theorem mixed_ne {I : Type} [Fintype I] (p : Mixed I) : Nonempty I :=
  not_isEmpty_iff.1 fun _ => by simpa using p.2.2

theorem guaranteed_bdd {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (a : I → J → ℝ) : BddAbove {v | Guaranteed a v} := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨c, hc⟩ := (Set.finite_range (a · j)).bddAbove
  exact ⟨c, fun v ⟨p,hp⟩ => (hp j).trans <| (convex_Iic c).sum_mem (fun i _ => p.2.1 i) p.2.2
    fun i _ => hc ⟨i,rfl⟩⟩

theorem matrixValue_le_add {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {a b : I → J → ℝ} {ε : ℝ} (h : ∀ i j, a i j ≤ b i j + ε) :
    matrixValue a ≤ matrixValue b + ε := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c,hc⟩ := (Set.finite_range (a i)).bddBelow
  refine csSup_le (s := {v | Guaranteed a v})
    ⟨c, ⟨_, single_mem_stdSimplex ℝ i⟩, fun j => ?_⟩ fun v ⟨p,hp⟩ =>
    sub_le_iff_le_add.1 <| le_csSup (guaranteed_bdd b) ⟨p, fun j => ?_⟩
  · simpa [Pi.single_apply] using hc ⟨j,rfl⟩
  · have he := (hp j).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i j) (p.2.1 i))
    simp only [mul_add, sum_add_distrib, ← sum_mul, p.2.2, one_mul] at he
    linarith

theorem matrixValue_cert {I J : Type} [Fintype I] [Fintype J]
    {a : I → J → ℝ} {v : ℝ} (p : Mixed I) (q : Mixed J)
    (hp : ∀ j, ∑ i, p.1 i * a i j = v)
    (hq : ∀ i, ∑ j, q.1 j * a i j = v) : matrixValue a = v := by
  have := mixed_ne q
  have hv : Guaranteed a v := ⟨p, fun j => (hp j).ge⟩
  refine le_antisymm (csSup_le ⟨v,hv⟩ fun w ⟨p',hp'⟩ => ?_) (le_csSup (guaranteed_bdd a) hv)
  calc
    w ≤ ∑ j, q.1 j * (∑ i, p'.1 i * a i j) :=
      (convex_Ici w).sum_mem (fun i _ => q.2.1 i) q.2.2 fun i _ => hp' i
    _ = ∑ i, p'.1 i * (∑ j, q.1 j * a i j) := by
      simp only [mul_sum, mul_left_comm (q.1 _)]
      exact sum_comm
    _ = v := by simp only [hq, ← sum_mul, p'.2.2, one_mul]

theorem rat_mix {I : Type} [Fintype I] (u : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (X : Fin n → I → ℚ) (p : Mixed (Fin n)),
      (∀ k, dist (fun i => (X k i : ℝ)) u < ε) ∧ ∑ k, p.1 k • (fun i => (X k i : ℝ)) = u := by
  have h : u ∈ convexHull ℝ (Set.univ.pi fun i =>
      Set.range ((↑) : ℚ → ℝ) ∩ Metric.ball (u i) ε) := by
    rw [convexHull_pi]
    intro i _
    obtain ⟨L, hL, hl⟩ := exists_rat_btwn (sub_lt_self (u i) hε)
    obtain ⟨R, hr, hR⟩ := exists_rat_btwn (lt_add_of_pos_right (u i) hε)
    simp only [Real.ball_eq_Ioo]
    refine segment_subset_convexHull (x := (L:ℝ)) (y := R) ?_ ?_
      (Icc_subset_segment ⟨hl.le, hr.le⟩)
    exacts [⟨⟨L, rfl⟩, hL, by linarith⟩, ⟨⟨R, rfl⟩, by linarith, hR⟩]
  obtain ⟨K, _, w, z, hw, hw1, hz, hs⟩ := mem_convexHull_iff_exists_fintype.1 h
  let e := (Fintype.equivFin K).symm
  choose X hX using fun k i => (hz (e k) i trivial).1
  refine ⟨_, X, ⟨fun k => w (e k), fun k => hw _, (e.sum_comp w).trans hw1⟩, fun k => ?_, ?_⟩
  · simpa only [hX] using (dist_pi_lt_iff hε).2 fun i => (hz (e k) i trivial).2
  · simpa only [hX] using (e.sum_comp fun k => w k • z k).trans hs

theorem limit_from_certificate {I J : Type} [Fintype I] [Fintype J]
    (G : Game I J) (a : ℝ) (p : Mixed I) (q : Mixed J)
    (hρ : ∀ i j, 0 < G.chance i j) (hg : ∀ i j, G.active i j = 0)
    (hp : ∀ j, ∑ i, p.1 i * ((G.chance i j : ℝ) * ((G.terminal i j : ℝ)-a)) = 0)
    (hq : ∀ i, ∑ j, q.1 j * ((G.chance i j : ℝ) * ((G.terminal i j : ℝ)-a)) = 0) :
    LimitValue G a := by
  have := mixed_ne p
  have := mixed_ne q
  obtain ⟨k,hk⟩ := Finite.exists_min fun k : I × J => (G.chance k.1 k.2 : ℝ)
  let ρ : ℝ := G.chance k.1 k.2
  have hρpos : 0 < ρ := Rat.cast_pos.2 (hρ k.1 k.2)
  have hρ1 : 0 ≤ 1-ρ := sub_nonneg.2
    (show (G.chance k.1 k.2 : ℝ) ≤ 1 by exact_mod_cast (G.chance_mem k.1 k.2).2)
  have hc (δ : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
      ContractingWith ⟨1-ρ,hρ1⟩ (operator G δ) := by
    refine ⟨by exact_mod_cast sub_lt_self _ hρpos, LipschitzWith.of_le_add_mul _ fun x y =>
      matrixValue_le_add fun i j => ?_⟩
    have hc : 0 ≤ 1-(G.chance i j : ℝ) :=
      sub_nonneg.2 (by exact_mod_cast (G.chance_mem i j).2)
    have hn : (1-δ) * (1-(G.chance i j : ℝ)) ≤ 1-ρ :=
      (mul_le_of_le_one_left hc (by linarith [hδ.1])).trans
        (by linarith [show ρ ≤ G.chance i j from hk (i,j)])
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (x-y))
      (mul_nonneg (sub_nonneg.2 hδ.2) hc)
    have h2 := mul_le_mul_of_nonneg_right hn (abs_nonneg (x-y))
    change _ ≤ _ + (1-ρ) * |x-y|
    linarith
  let v (δ : ℝ) := if hδ : δ ∈ Set.Icc (0:ℝ) 1 then (hc δ hδ).fixedPoint else a
  refine ⟨v, fun δ hδ => ?_, ?_⟩
  · have hd := Set.Ioo_subset_Icc_self hδ
    rw [show v δ = (hc δ hd).fixedPoint from dif_pos hd]
    exact (hc δ hd).fixedPoint_isFixedPt
  · have hop (δ : ℝ) : operator G δ a = (1-δ)*a := by
      have he (i j) : δ * (G.active i j : ℝ) + (1-δ) *
          (G.chance i j * G.terminal i j + (1-(G.chance i j : ℝ))*a) =
          (1-δ) * ((G.chance i j : ℝ)*((G.terminal i j : ℝ)-a)) + (1-δ)*a := by
        rw [hg]; push_cast; ring
      unfold operator
      simp only [he]
      apply matrixValue_cert p q <;> intro <;>
        simp only [mul_add, sum_add_distrib, mul_left_comm _ (1-δ), ← mul_sum, ← sum_mul,
          p.2.2, q.2.2, hp, hq, mul_zero, zero_add, one_mul]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun δ => δ*|a|/ρ)
      (.of_forall fun _ => dist_nonneg) ?_ ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hd
      have hδ := Set.Ioo_subset_Icc_self hd
      rw [show v δ = (hc δ hδ).fixedPoint from dif_pos hδ, dist_comm]
      refine ((hc δ hδ).dist_fixedPoint_le a).trans_eq ?_
      rw [hop, Real.dist_eq, show a-(1-δ)*a = δ*a by ring, abs_mul, abs_of_pos hd.1]
      exact congrArg (δ*|a| / ·) (sub_sub_cancel 1 ρ)
    · exact ((by fun_prop : Continuous fun δ : ℝ => δ*|a|/ρ).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03570.main := by
  intro x hx
  have := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let g := IntermediateField.AdjoinSimple.gen ℚ x
  let σ := (IntermediateField.adjoin ℚ {x}).val
  let b := Module.finBasis ℚ (IntermediateField.adjoin ℚ {x})
  let c := b.traceDual
  let s := ∑ i, c i * b i
  have hs : σ s ≠ 0 := (_root_.map_ne_zero σ).2 fun h => by
    simpa [s, c, Module.finrank_pos.ne'] using congrArg (Algebra.trace ℚ _) h
  have h (i j) : b.repr (g * b i) j = c.repr (g * c j) i := by
    simpa [c, mul_right_comm] using c.traceDual_repr_apply (g * b i) j
  have hr (e : type_of% b) (y) : ∑ i, (e.repr y i : ℝ) * σ (e i) = σ y := by
    simpa [Rat.smul_def] using congrArg σ (e.sum_repr y)
  let A : Matrix _ _ ℚ := fun i j => b.repr (g * b i) j
  let u i := σ (b i)
  let v i := σ s * σ (c i)
  let M : Matrix _ _ ℝ := A.map (↑) - x • 1
  have hMu : M *ᵥ u = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, one_mulVec]
    exact funext fun i => sub_eq_zero.2 <| (hr b _).trans (map_mul σ g _)
  have hvM : v ᵥ* M = 0 := by
    simp only [M, vecMul_sub, vecMul_smul, vecMul_one]
    refine funext fun j => sub_eq_zero.2 ?_
    change ∑ i, σ s * σ (c i) * (b.repr (g * b i) j : ℝ) = x * (σ s * σ (c j))
    simp only [h, mul_assoc, ← mul_sum, mul_comm (σ (c _)), hr, map_mul]
    exact mul_left_comm _ x _
  have hpos : 0 < v ⬝ᵥ u := (mul_self_pos.2 hs).trans_eq <| by
    simp only [dotProduct, u, v, mul_assoc, ← mul_sum, s, map_sum, map_mul]
  have ho : Continuous fun p : (type_of% u) × (type_of% u) => p.1 ⬝ᵥ p.2 :=
    continuous_fst.dotProduct continuous_snd
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const ho) (v,u) hpos
  obtain ⟨m,L,p,hL,hp⟩ := rat_mix v hε
  obtain ⟨n,R,q,hR,hq⟩ := rat_mix u hε
  let Q (i j) := L i ⬝ᵥ R j
  let C (i j) := L i ⬝ᵥ A *ᵥ R j
  have hQ i j : 0 < Q i j := Rat.cast_pos.1 <|
    (hball (a := (fun k => (L i k : ℝ), fun k => (R j k : ℝ))) (max_lt (hL i) (hR j))).trans_eq
      ((Rat.castHom ℝ).map_dotProduct _ _).symm
  have hC i j : (C i j : ℝ) - x * Q i j =
      (fun k => (L i k : ℝ)) ⬝ᵥ M *ᵥ fun k => (R j k : ℝ) := by
    simp only [M, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul]
    simp [C, Q, dotProduct, mulVec]
  obtain ⟨B,hB⟩ := (Set.finite_range fun k : Fin m × Fin n => Q k.1 k.2).bddAbove
  have hB1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  let G : Game (Fin m) (Fin n) := {
    active := 0
    chance := fun i j => Q i j / max B 1
    terminal := fun i j => C i j / Q i j
    chance_mem := fun i j => ⟨(div_pos (hQ i j) hB1).le,
      (div_le_one hB1).2 ((hB ⟨(i,j),rfl⟩).trans (le_max_left ..))⟩ }
  have he (i j) : (G.chance i j : ℝ) * ((G.terminal i j : ℝ)-x) =
      ((C i j : ℝ) - x * Q i j) / (max B 1 : ℚ) := by
    have : (Q i j : ℝ) ≠ 0 := by exact_mod_cast (hQ i j).ne'
    simp only [G, Rat.cast_div]
    field_simp
  refine ⟨m, n, Fin.pos_iff_nonempty.2 (mixed_ne p), Fin.pos_iff_nonempty.2 (mixed_ne q), G,
    limit_from_certificate G x p q (fun i j => div_pos (hQ i j) hB1) (fun _ _ => rfl)
      (fun j => ?_) fun i => ?_⟩
  all_goals simp only [he, hC, ← mul_div_assoc, ← sum_div]
  · simp only [← smul_eq_mul, ← smul_dotProduct, ← sum_dotProduct, hp]
    simp [dotProduct_mulVec, hvM]
  · simp only [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sum, ← mulVec_smul, ← mulVec_sum, hq]
    simp [hMu]

end
