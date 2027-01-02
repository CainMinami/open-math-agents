import OMAStatements.S_mo_337751_c2

open OMA.S_mo_337751_c2 RootPairing
open scoped commutatorElement

namespace HighestRoot

private theorem generators {G : Type} [Group G] (x : ℤ → G)
    (inj : Function.Injective x) (add : ∀ m n, x (m + n) = x m * x n) :
    TwoGenerators x := by
  have zero : x 0 = 1 := by
    apply mul_left_cancel (a := x 0)
    rw [← add, add_zero, mul_one]
  have pow (m k : ℤ) : x m ^ k = x (m * k) := by
    induction k using Int.induction_on with
    | zero => simp [zero]
    | succ k ih => rw [zpow_add, zpow_one, ih, mul_add, mul_one, add]
    | pred k ih =>
      apply mul_right_cancel (b := x m)
      rw [← zpow_add_one, sub_add_cancel, ih, ← add, mul_sub, mul_one, sub_add_cancel]
  have gen (m : ℤ) (hm : m * m = 1) :
      (↑(Subgroup.zpowers (x m)) : Set G) = Set.range x := by
    ext g
    change g ∈ Subgroup.zpowers (x m) ↔ _
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨m * k, (pow m k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨m * k, by rw [pow, ← mul_assoc, hm, one_mul]⟩
  refine ⟨fun h => absurd (inj h) (by decide), fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨m, rfl⟩ : g ∈ Set.range x := by
      rw [← hg]; exact Subgroup.mem_zpowers g
    have h : x 1 ∈ Subgroup.zpowers (x m) := by
      change x 1 ∈ (↑(Subgroup.zpowers (x m)) : Set G)
      rw [hg]
      exact ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [pow] at hk
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (inj hk) with h | h
    · exact Or.inl (congrArg x h)
    · exact Or.inr (congrArg x h)
  · rintro (rfl | rfl) <;> exact gen _ (by decide)

variable {I V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W}

/-- Roots not perpendicular to a fixed root span the whole irreducible space.
Reflecting such a root in a perpendicular one preserves the nonzero pairing. -/
private theorem common [P.IsIrreducible] (a b : I) :
    ∃ k, P.pairing k a ≠ 0 ∧ P.pairing k b ≠ 0 := by
  let s : Set I := {i | P.pairing i a ≠ 0}
  let L := Submodule.span ℚ (P.root '' s)
  have mem (i : I) (hi : P.pairing i a ≠ 0) : P.root i ∈ L :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have top : L = ⊤ := by
    apply P.span_root_image_eq_top_of_forall_orthogonal s ⟨a, by simp [s]⟩
    intro j hj i hi
    have hj0 : P.pairing j a = 0 := by
      by_contra h
      exact hj (mem j h)
    have href : P.root (P.reflectionPerm j i) ∈ L := by
      apply mem
      rw [← P.pairing_reflectionPerm, reflectionPerm_eq_of_pairing_eq_zero' hj0]
      exact hi
    rw [P.root_reflectionPerm, P.reflection_apply_root] at href
    rw [isOrthogonal_iff_pairing_eq_zero, pairing_eq_zero_iff]
    by_contra h
    apply hj
    apply (L.smul_mem_iff h).mp
    simpa only [sub_sub_cancel] using L.sub_mem (mem i hi) href
  by_contra! h
  have le : L ≤ LinearMap.ker (P.coroot' b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  have hb : P.root b ∈ L := by rw [top]; exact Submodule.mem_top
  have bad : P.pairing b b = 0 := le hb
  simp at bad

private theorem notOpposite (B : P.Base) {i j : I} (hi : B.IsPos i) (hj : B.IsPos j) :
    P.root i ≠ -P.root j := by
  intro h
  rw [P.root_eq_neg_iff] at h
  subst i
  have e : B.height (P.reflectionPerm j j) = -B.height j := B.height_reflectionPerm_self j
  unfold Base.IsPos at hi hj
  omega

variable [Finite I] [P.IsCrystallographic]

private theorem dominant (B : P.Base) {a k : I} (ha : B.IsPos a)
    (ma : ∀ i, B.height i ≤ B.height a) (hk : B.IsPos k) :
    0 ≤ P.pairingIn ℤ k a := by
  by_contra! h
  obtain ⟨l, hl⟩ := P.root_add_root_mem_of_pairingIn_neg h (notOpposite B hk ha)
  have := ma l
  rw [B.height_add hl] at this
  exact (not_lt.mpr this) (lt_add_of_pos_left _ hk)

/-- Two maxima would be orthogonal. A positive root pairing nontrivially
with both could then be subtracted from one, contradicting dominance of the other. -/
private theorem unique [P.IsIrreducible] (B : P.Base) {a b : I}
    (ha : B.IsPos a) (hb : B.IsPos b) (ma : ∀ i, B.height i ≤ B.height a)
    (mb : ∀ i, B.height i ≤ B.height b) : a = b := by
  by_contra hab
  have ab : P.pairingIn ℤ a b = 0 := by
    have h := dominant B hb mb ha
    by_contra hn
    obtain ⟨l, hl⟩ := P.root_sub_root_mem_of_pairingIn_pos (lt_of_le_of_ne h (Ne.symm hn)) hab
    exact B.height_ne_zero l ((B.height_sub hl).trans (sub_eq_zero.mpr (le_antisymm (mb a) (ma b))))
  obtain ⟨j, hja, hjb⟩ := common (P := P) a b
  have nz (i : I) (hi : P.pairing j i ≠ 0) : P.pairingIn ℤ j i ≠ 0 := by
    intro h
    apply hi
    rw [← P.algebraMap_pairingIn ℤ j i, h, map_zero]
  obtain ⟨k, hk, hka, hkb⟩ : ∃ k, B.IsPos k ∧ P.pairingIn ℤ k a ≠ 0 ∧
      P.pairingIn ℤ k b ≠ 0 := by
    by_cases h : B.IsPos j
    · exact ⟨j, h, nz a hja, nz b hjb⟩
    · exact ⟨P.reflectionPerm j j, (Base.IsPos.neg_iff_not (b := B) j).mpr h,
        by simpa using nz a hja, by simpa using nz b hjb⟩
  have ka := lt_of_le_of_ne (dominant B ha ma hk) (Ne.symm hka)
  have kb := lt_of_le_of_ne (dominant B hb mb hk) (Ne.symm hkb)
  have kne : k ≠ a := by intro e; subst k; exact hkb ab
  obtain ⟨l, hl⟩ := P.root_sub_root_mem_of_pairingIn_pos ka kne
  have neg : P.root (P.reflectionPerm l l) = P.root a - P.root k := by
    rw [P.root_reflectionPerm, P.reflection_apply_self, hl, neg_sub]
  have pos : B.IsPos (P.reflectionPerm l l) := by
    rw [Base.isPos_iff', B.height_sub neg]
    exact sub_nonneg.mpr (ma k)
  have h := dominant B hb mb pos
  have eq : P.root a = P.root (P.reflectionPerm l l) + P.root k := by
    rw [neg, sub_add_cancel]
  rw [pairingIn_eq_add_of_root_eq_add eq] at ab
  omega

omit [Finite I] [P.IsCrystallographic] in
private theorem linearHeight (B : P.Base) {a j k : I} {r s : ℤ}
    (eq : P.root k = r • P.root a + s • P.root j) :
    B.height k = r * B.height a + s * B.height j := by
  obtain ⟨f, -, -, hf⟩ := B.exists_root_eq_sum_int a
  obtain ⟨g, -, -, hg⟩ := B.exists_root_eq_sum_int j
  have h : P.root k = ∑ i ∈ B.support, (r * f i + s * g i) • P.root i := by
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hf, ← hg, eq]
  rw [Base.height_eq_sum h, Base.height_eq_sum hf, Base.height_eq_sum hg,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

omit [Finite I] [P.IsCrystallographic] in
private theorem central {G : Type} [Group G] (B : P.Base) {θ : I} (hθ : B.IsPos θ)
    (maxθ : ∀ i, B.height i ≤ B.height θ) {x : I → ℤ → G} (hx : IntegralRootMaps P x)
    (m : ℤ) : ∀ u ∈ positiveU B x, Commute (x θ m) u := by
  have le : positiveU B x ≤ Subgroup.centralizer {x θ m} := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, hj, n, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    by_cases e : θ = j
    · subst j
      rw [← hx.add, ← hx.add, add_comm]
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply Subgroup.mem_bot.mp
    refine Subgroup.mem_closure.mp (hx.comm θ j e (notOpposite B hθ hj) m n) ⊥ ?_
    rintro _ ⟨k, r, s, hr, hs, eq, -⟩
    have bound := maxθ k
    rw [linearHeight B eq] at bound
    have lo := le_mul_of_one_le_left (show 0 ≤ B.height θ from le_of_lt hθ)
      (show 1 ≤ r by omega)
    have pos := mul_pos hs (show 0 < B.height j from hj)
    omega
  intro u hu
  exact Subgroup.mem_centralizer_iff.mp (le hu) _ (Set.mem_singleton _)

end HighestRoot

open HighestRoot Matrix

theorem OMA.solution : type_of% @OMA.S_mo_337751_c2.main := by
  constructor
  · intro I V W _ _ _ _ _ _ P _ _ _ B
    obtain ⟨θ, hθ⟩ := Finite.exists_max B.height
    obtain ⟨j, hj⟩ := B.support_nonempty
    have pos : B.IsPos θ := lt_of_lt_of_le (Base.isPos_of_mem_support hj) (hθ j)
    refine ⟨θ, pos, ?_, ?_⟩
    · intro i hi
      by_contra! h
      exact hi (HighestRoot.unique B (lt_of_lt_of_le pos h) pos
        (fun k => le_trans (hθ k) h) hθ)
    · intro H _ x hx
      exact ⟨generators _ (hx.injective θ) (hx.add θ), fun m =>
        ⟨Subgroup.subset_closure ⟨θ, pos, m, rfl⟩, central B pos hθ hx m⟩⟩
  · intro n hn
    dsimp only
    constructor
    · intro i j hij
      constructor
      · intro h
        have h' := h ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
        dsimp at h'
        constructor <;> apply Fin.ext <;> dsimp <;> omega
      · rintro ⟨rfl, rfl⟩ a b _
        dsimp
        omega
    · apply generators
      · intro m k h
        have he := congrArg (fun A : SpecialLinearGroup (Fin n) ℤ =>
          A.1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩) h
        simpa [SpecialLinearGroup.transvection_coe] using he
      · exact SpecialLinearGroup.transvection_add _

