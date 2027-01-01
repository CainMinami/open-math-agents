import OMAStatements.S_mo_187652_c2
open OMA.S_mo_187652_c2 MvPolynomial

noncomputable section
namespace DegreeProof
variable {n m : ℕ} (f : Fin m → Poly n) (d : Fin m → ℕ)

def response (x : Point n) : Space n d →ₗ[ℝ] ℝ where
  toFun g := value f (fun i => (g i).val) x
  map_add' g h := by simp [value, mul_add, Finset.sum_add_distrib]
  map_smul' a g := by
    simp [value, smul_eq_C_mul, Finset.mul_sum, mul_left_comm]

lemma cont (g : Fin m → Poly n) : Continuous (value f g) :=
  (MvPolynomial.continuous_eval (∑ i, f i * g i)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))

lemma separate :
    ¬ obstruction f d ↔
      ∃ g : Space n d, ∀ x ∈ sphere n, 0 < response f d x g := by
  classical
  let b := Module.finBasis ℝ (Space n d)
  constructor
  · intro h
    obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (feature f d '' sphere n)).closure isClosed_closure h
    rw [map_zero] at hu
    refine ⟨∑ j, L (Pi.single j 1) • b j, fun x hx => ?_⟩
    have ht := hu.trans (hL (feature f d x)
      (subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)))
    have he : feature f d x = ∑ j, response f d x (b j) •
        (Pi.single j 1 : Idx n d → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, feature, response, b]
    rw [he, map_sum] at ht
    rw [map_sum]
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht
  · rintro ⟨g, hg⟩ h
    let L : (Idx n d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ j, b.repr g j * y j
        map_add' := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by simp [Finset.mul_sum, mul_left_comm] }
    have he (x : Point n) : L (feature f d x) = response f d x g := by
      have hh := congrArg (response f d x) (b.sum_repr g)
      rw [map_sum] at hh
      change (∑ j, b.repr g j * response f d x (b j)) = _
      simpa only [map_smul, smul_eq_mul] using hh
    have hc : Continuous (response f d · g) := cont f (fun i => (g i).val)
    have hne : (sphere n).Nonempty := by
      by_contra hn
      simp [obstruction, Set.not_nonempty_iff_eq_empty.mp hn] at h
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne hc.continuousOn
    have hs : closure (convexHull ℝ (feature f d '' sphere n)) ⊆
        {y | response f d z g ≤ L y} := by
      apply closure_minimal _ (isClosed_le continuous_const L.continuous_of_finiteDimensional)
      apply convexHull_min _ (convex_halfSpace_ge L.isLinear _)
      rintro _ ⟨x, hx, rfl⟩
      change response f d z g ≤ L (feature f d x)
      rw [he]
      exact hmin hx
    have hz' : response f d z g ≤ L 0 := hs h
    rw [map_zero] at hz'
    exact (hg z hz).not_ge hz'

lemma squares (x : Point n) (hx : ∃ i, eval (fun j => x j) (f i) ≠ 0) :
    0 < value f f x := by
  obtain ⟨i, hi⟩ := hx
  simp only [value, map_sum, map_mul]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma endpoints (x : Point 1) (hx : x ∈ sphere 1) :
    x.ofLp = (fun _ => 0) ∨ x.ofLp = (fun _ => 1) := by
  rw [sphere, Metric.mem_sphere] at hx
  have h := congrArg (fun r : ℝ => r ^ 2) hx
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, Real.sq_sqrt] at h
  have he : x 0 * (x 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h0 | h1
  · left
    funext i
    fin_cases i
    exact h0
  · right
    funext i
    fin_cases i
    exact sub_eq_zero.mp h1


lemma necessary (hf : feasible f d) (x : Point n) (hx : x ∈ sphere n) :
    ∃ i, eval (fun j => x j) (f i) ≠ 0 := by
  obtain ⟨g, _, hg⟩ := hf
  by_contra! h
  apply hg x hx
  simp [value, h]

lemma criterion (hn : 0 < n)
    (hi : ∀ i, ∃ x ∈ sphere n, eval (fun j => x j) (f i) = 0) :
    feasible f d ↔ ¬ obstruction f d := by
  rw [separate]
  constructor
  · intro hf
    by_cases hn1 : n = 1
    · subst n
      let a : Fin 1 → ℝ := fun _ => 0
      let b : Fin 1 → ℝ := fun _ => 1
      let w (i : Fin m) : Poly 1 := C (eval a (f i) + eval b (f i))
      refine ⟨fun i => ⟨w i, (mem_restrictTotalDegree _ _ _).mpr (by unfold w; rw [totalDegree_C]; exact Nat.zero_le _)⟩, ?_⟩
      intro x hx
      have he : value f w x = value f f x := by
        simp only [value, map_sum, map_mul, w, eval_C]
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨y, hy, hh⟩ := hi i
        change eval y.ofLp (f i) = 0 at hh
        have hz : eval a (f i) = 0 ∨ eval b (f i) = 0 := by
          rcases endpoints y hy with e | e <;> rw [e] at hh
          · exact Or.inl hh
          · exact Or.inr hh
        change eval x.ofLp (f i) * _ = eval x.ofLp (f i) * eval x.ofLp (f i)
        rcases endpoints x hx with e | e <;> rw [e] <;>
          rcases hz with h | h <;> simp [a, b] at h ⊢ <;> simp [h]
      change 0 < value f w x
      rw [he]
      exact squares f x (necessary f d hf x hx)
    obtain ⟨g, hd, hg⟩ := hf
    let v : Space n d := fun i => ⟨g i, (mem_restrictTotalDegree _ _ _).mpr (hd i)⟩
    have hr : 1 < Module.rank ℝ (Point n) := by
      rw [← Module.finrank_eq_rank]
      simp only [Point, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (show 1 < n by omega)
    have hc : IsPreconnected (sphere n) := isPreconnected_sphere hr _ _
    by_cases hp : ∀ x ∈ sphere n, 0 < value f g x
    · exact ⟨v, hp⟩
    push Not at hp
    obtain ⟨x, hx, hx'⟩ := hp
    refine ⟨-v, fun y hy => ?_⟩
    rw [map_neg, neg_pos]
    change value f g y < 0
    by_contra! h
    obtain ⟨z, hz, he⟩ := hc.intermediate_value hx hy
      (cont f g).continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hx', h⟩)
    exact hg z hz he
  · rintro ⟨g, hg⟩
    exact ⟨fun i => (g i).val, fun i => (mem_restrictTotalDegree _ _ _).mp (g i).property,
      fun x hx => (hg x hx).ne'⟩


end DegreeProof
end

open DegreeProof

theorem OMA.solution : type_of% @OMA.S_mo_187652_c2.main := by
  classical
  intro n m hn _ f hi
  refine ⟨fun d => criterion f d hn hi, ?_, ?_⟩
  · intro ha
    have hs : ∀ x ∈ sphere n, value f f x ≠ 0 :=
      fun x hx => (squares f x (ha x hx)).ne'
    refine ⟨⟨f, fun _ => le_rfl, hs⟩, ?_⟩
    let M := Finset.univ.sup (fun i => (f i).totalDegree)
    have hM : feasible f (fun _ => M) :=
      ⟨f, fun i => Finset.le_sup (f := fun j => (f j).totalDegree)
        (Finset.mem_univ i), hs⟩
    have hex : ∃ k : ℕ, feasible f (fun _ => k) := ⟨M, hM⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩,
      Nat.find_min' hex hM, fun k => ?_⟩
    rw [← not_le]
    have he : Nat.find hex ≤ k ↔ feasible f (fun _ => k) := by
      refine ⟨fun h => ?_, fun hk => Nat.find_min' hex hk⟩
      obtain ⟨g, hd, hg⟩ := Nat.find_spec hex
      exact ⟨g, fun i => (hd i).trans h, hg⟩
    rw [he, criterion f _ hn hi, not_not]
  · rintro ⟨x, hx, hz⟩ d hf
    obtain ⟨i, h⟩ := necessary f d hf x hx
    exact h (hz i)
