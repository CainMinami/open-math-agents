import OMAStatements.S_mo_476567_c2
-- Problem: mo-476567-c2
-- Upstream: open-math-agents statements/mo-476567-c2.lean (declaration OMA.S_mo_476567_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
(←) If the points affinely span `E` and `x`, `y` have equal distances to every `p i`, expanding `‖p i - x‖² = ‖p i - y‖²` (`norm_sub_sq_real`) and subtracting two such identities gives `⟪x - y, p i - p j⟫ = 0`; these differences span `vectorSpan = ⊤`, so `⟪x - y, x - y⟫ = 0`. (→) If the affine span is not `⊤`: for `m = 0` the map is constant on a nontrivial space; otherwise `vectorSpan ≠ ⊤`, so its orthogonal complement contains `v ≠ 0` (`Submodule.orthogonal_eq_bot_iff`), and `p 0 ± v` have equal distances to every `p i` (`norm_sub_eq_norm_add`). The bound: `finrank_vectorSpan_range_le` with `vectorSpan = ⊤`; `m = 0` is impossible since `affineSpan ∅ = ⊥ ≠ ⊤`.
-/

namespace OMA.P476

lemma inj_of_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (p : Fin m → E)
    (h : affineSpan ℝ (Set.range p) = ⊤) :
    Function.Injective (fun x : E => fun i => dist (p i) x) := by
  intro x y hxy
  have hd : ∀ i, ‖p i - x‖ ^ 2 = ‖p i - y‖ ^ 2 := fun i => by
    have := congrFun hxy i
    simp only [dist_eq_norm] at this
    rw [this]
  have hV : vectorSpan ℝ (Set.range p) = ⊤ := by
    rw [← direction_affineSpan, h, AffineSubspace.direction_top]
  have hle : vectorSpan ℝ (Set.range p) ≤ LinearMap.ker (innerₛₗ ℝ (x - y)) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.2
    rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub]
    change inner ℝ (x - y) (p i - p j) = 0
    have hi := hd i
    have hj := hd j
    rw [norm_sub_sq_real, norm_sub_sq_real] at hi hj
    rw [inner_sub_right, inner_sub_left, inner_sub_left, real_inner_comm x (p i),
      real_inner_comm y (p i), real_inner_comm x (p j), real_inner_comm y (p j)] at *
    linarith
  rw [hV] at hle
  have : inner ℝ (x - y) (x - y) = 0 := LinearMap.mem_ker.1 (hle Submodule.mem_top)
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

theorem sol_aux :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (m : ℕ) (p : Fin m → E),
      (Function.Injective (fun x : E => fun i => dist (p i) x) ↔
        affineSpan ℝ (Set.range p) = ⊤) ∧
      (Function.Injective (fun x : E => fun i => dist (p i) x) →
        Module.finrank ℝ E + 1 ≤ m) := by
  intro E _ _ _ _ m p
  have key : Function.Injective (fun x : E => fun i => dist (p i) x) ↔
      affineSpan ℝ (Set.range p) = ⊤ := by
    refine ⟨fun hinj => ?_, inj_of_span p⟩
    by_contra hne
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      obtain ⟨x, y, hxy⟩ := exists_pair_ne E
      exact hxy (hinj (funext fun i => i.elim0))
    · have hV : vectorSpan ℝ (Set.range p) ≠ ⊤ := by
        intro hV
        apply hne
        rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
          ((affineSpan_nonempty ℝ).2 (Set.range_nonempty_iff_nonempty.2 ⟨⟨0, hm⟩⟩)),
          direction_affineSpan, hV]
      have hO : (vectorSpan ℝ (Set.range p))ᗮ ≠ ⊥ := by
        rw [Ne, Submodule.orthogonal_eq_bot_iff]; exact hV
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO
      set q := p ⟨0, hm⟩
      have hxy : q + v ≠ q - v := by
        intro h
        apply hv0
        have : (2 : ℝ) • v = 0 := by rw [two_smul]; linear_combination (norm := abel_nf) h
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      apply hxy (hinj (funext fun i => ?_))
      have hw : inner ℝ v (p i - q) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self _)) hv
      simp only [dist_eq_norm]
      rw [show p i - (q + v) = (p i - q) - v by abel, show p i - (q - v) = (p i - q) + v by abel]
      exact norm_sub_eq_norm_add hw
  refine ⟨key, fun hinj => ?_⟩
  have h := key.1 hinj
  rcases m with _ | k
  · exfalso
    have : Set.range p = ∅ := Set.range_eq_empty p
    rw [this, AffineSubspace.span_empty] at h
    exact AffineSubspace.bot_ne_top ℝ E E h
  · have hV : vectorSpan ℝ (Set.range p) = ⊤ := by
      rw [← direction_affineSpan, h, AffineSubspace.direction_top]
    have := finrank_vectorSpan_range_le ℝ p (n := k) (by simp)
    rw [hV, finrank_top] at this
    omega

end OMA.P476

theorem OMA.solution : type_of% @OMA.S_mo_476567_c2.main := OMA.P476.sol_aux
