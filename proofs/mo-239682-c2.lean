import OMAStatements.S_mo_239682_c2

open Matrix Filter Topology
open scoped ComplexConjugate
namespace OMA.S_mo_239682_c2
noncomputable section

variable {G : Type} [Group G] {n m : ℕ}

private lemma entry_bound (U : Irrep G n) (g : G) (i j : Fin n) :
    ‖U.ρ g i j‖ ≤ 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j) (U.unitary g)
  simp only [Matrix.mul_apply, conjTranspose_apply,
    Matrix.one_apply_eq] at h
  have hs : ∑ k, ‖U.ρ g k j‖ ^ 2 = (1 : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; rfl
  have hi : ‖U.ρ g i j‖ ^ 2 ≤ 1 :=
    hs ▸ Finset.single_le_sum (f := fun k => ‖U.ρ g k j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

private lemma shift [DecidableEq G] {F : ℕ → Finset G} (h : FolnerExhaustion F)
    (a : G) (f : G → ℂ) (hf : ∀ g, ‖f g‖ ≤ 1) :
    Tendsto (fun k => ((F k).card : ℂ)⁻¹ *
      ((∑ g ∈ F k, f (a * g)) - ∑ g ∈ F k, f g)) atTop (𝓝 0) := by
  have bound (s : Finset G) : ‖∑ g ∈ s, f g‖ ≤ (s.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := s) (fun g _ => hf g)
  refine squeeze_zero_norm ?_ (h.2.2 a)
  intro k
  let s := (F k).map (Equiv.mulLeft a).toEmbedding
  have he : (∑ g ∈ F k, f (a * g)) = ∑ g ∈ s, f g := by
    rw [Finset.sum_map]; rfl
  rw [he, ← Finset.sum_sdiff_sub_sum_sdiff, norm_mul, norm_inv, Complex.norm_natCast,
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (bound _) (bound _))) (by positivity)

private def orbit (U : Irrep G n) (V : Irrep G m) (j : Fin n) (s : Fin m) (g : G) :=
  U.ρ g * (Matrix.single j s (1 : ℂ)) * (V.ρ g)ᴴ

private lemma orbit_apply (U : Irrep G n) (V : Irrep G m) (j : Fin n) (s : Fin m)
    (g : G) (i : Fin n) (r : Fin m) :
    orbit U V j s g i r = U.ρ g i j * conj (V.ρ g r s) := by
  simp [orbit, Matrix.mul_apply, Matrix.single_apply, ite_and]

private def avg (F : ℕ → Finset G) (U : Irrep G n) (V : Irrep G m)
    (j : Fin n) (s : Fin m) (k : ℕ) :=
  ((F k).card : ℂ)⁻¹ • ∑ g ∈ F k, orbit U V j s g

/- The first component measures failure of invariance under left translation.
   The second records the trace in the equal-representation case. -/
private def testMap (U : Irrep G n) (V : Irrep G m)
    (t : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] ℂ) :
    Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (G → Fin n → Fin m → ℂ) × ℂ where
  toFun X := (fun a i r => (U.ρ a * X * (V.ρ a)ᴴ - X) i r, t X)
  map_add' X Y := by
    ext <;> simp [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  map_smul' c X := by
    ext <;> simp [Matrix.mul_smul, Matrix.smul_mul, mul_sub]


private lemma average_limit [DecidableEq G] {F : ℕ → Finset G} (h : FolnerExhaustion F)
    (U : Irrep G n) (V : Irrep G m) (j : Fin n) (s : Fin m)
    (t : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] ℂ)
    (ht : ∀ X, (∀ a, U.ρ a * X = X * V.ρ a) → t X = 0 → X = 0)
    (L : Matrix (Fin n) (Fin m) ℂ)
    (hL : ∀ a, U.ρ a * L * (V.ρ a)ᴴ = L)
    (he : ∀ᶠ k in atTop, t (avg F U V j s k) = t L) :
    Tendsto (avg F U V j s) atTop (𝓝 L) := by
  have hk : (testMap U V t).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    apply ht X _ (congrArg Prod.snd hx)
    intro a
    have eq : U.ρ a * X * (V.ρ a)ᴴ = X := by
      apply sub_eq_zero.mp
      ext i r
      exact congrFun (congrFun (congrFun (congrArg Prod.fst hx) a) i) r
    calc
      U.ρ a * X = U.ρ a * X * (V.ρ a)ᴴ * V.ρ a := by
        rw [Matrix.mul_assoc _ _ (V.ρ a), V.unitary, Matrix.mul_one]
      _ = X * V.ρ a := by rw [eq]
  -- Finite dimensionality lets us recover convergence from all the tests.
  apply (LinearMap.isClosedEmbedding_of_injective hk).isEmbedding.tendsto_nhds_iff.mpr
  simp only [Function.comp_def, testMap, LinearMap.coe_mk, AddHom.coe_mk, hL, sub_self]
  refine Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.congr' (he.mono fun _ e => e.symm))
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro r
  have ho (g : G) : U.ρ a * orbit U V j s g * (V.ρ a)ᴴ = orbit U V j s (a * g) := by
    simp only [orbit, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hb (g : G) : ‖orbit U V j s g i r‖ ≤ 1 := by
    rw [orbit_apply, norm_mul, RCLike.norm_conj]
    exact mul_le_one₀ (entry_bound U g i j) (norm_nonneg _) (entry_bound V g r s)
  simpa only [avg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    ho, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, mul_sub,
    Matrix.zero_apply] using shift h a (fun g => orbit U V j s g i r) hb

private lemma coeff_limit {F : ℕ → Finset G} {U : Irrep G n} {V : Irrep G m}
    {j : Fin n} {s : Fin m} {L : Matrix (Fin n) (Fin m) ℂ}
    (h : Tendsto (avg F U V j s) atTop (𝓝 L)) (i : Fin n) (r : Fin m) :
    Tendsto (pairing F (fun g => U.ρ g i j) (fun g => V.ρ g r s)) atTop (𝓝 (L i r)) := by
  unfold pairing
  have hc : Continuous (fun X : Matrix (Fin n) (Fin m) ℂ => X i r) := by fun_prop
  simpa only [Function.comp_def, avg, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    orbit_apply] using (hc.tendsto L).comp h

end
end OMA.S_mo_239682_c2

open OMA.S_mo_239682_c2

theorem OMA.solution : type_of% @OMA.S_mo_239682_c2.main := by
  intro G _ _ _ F h n U
  constructor
  · intro i j r s
    let c : ℂ := if j = s then (n : ℂ)⁻¹ else 0
    let L : Matrix (Fin n) (Fin n) ℂ := c • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.pos.ne'
    have hentry : L i r = if i = r ∧ j = s then (n : ℂ)⁻¹ else 0 := by
      simp only [L, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hi : i = r <;> simp [c, hi]
    rw [← hentry]
    apply coeff_limit (L := L)
    apply average_limit h U U j s (Matrix.traceLinearMap (Fin n) ℂ ℂ)
    · intro X hx hz
      obtain ⟨z, rfl⟩ := U.irreducible X hx
      simp [hn] at hz
      simp [hz]
    · intro a
      have hu : U.ρ a * (U.ρ a)ᴴ = 1 := mul_eq_one_comm.mp (U.unitary a)
      simp only [L, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
    · obtain ⟨k, hk⟩ := h.2.1 1
      filter_upwards [eventually_ge_atTop k] with l hl
      have hcard : ((F l).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h.1 hl hk⟩).ne'
      have tr (g : G) : (orbit U U j s g).trace = if j = s then 1 else 0 := by
        rw [orbit, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.unitary, Matrix.one_mul]
        by_cases e : j = s
        · subst s
          simp [Matrix.trace]
        · simp [Matrix.trace, e]
      simp only [Matrix.traceLinearMap_apply, avg, Matrix.trace_smul, Matrix.trace_sum,
        tr, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, L, Matrix.trace_one, Fintype.card_fin]
      by_cases e : j = s <;> simp [c, e, hn, hcard]
  · intro m V hV i j r s
    have ht := average_limit h U V j s 0 (fun X hx _ => hV X hx) 0
      (by intro a; simp) (by simp)
    exact coeff_limit ht i r
