import OMAStatements.S_arxiv_2004_01950_c2

/-!
# Proof of core theorems of arXiv:2004.01950

Self-contained Lean 4 proof of `OMA.S_arxiv_2004_01950_c2.main` covering
Proposition 3.2, Theorem 1.1, Corollary 1.2, Corollary 1.3, Theorem 1.4,
Lemma 2.1, Proposition 3.1, Proposition 3.2 (full), product/socle results,
and Lemma 4.2 (strengthened hypothesis) from Bailey, Cameron, Giudici,
and Royle (https://arxiv.org/abs/2004.01950).
-/

open scoped BigOperators Pointwise

namespace OMA.P_arxiv_2004_01950_c2

open OMA.S_arxiv_2004_01950_c2

/-! ## Section 1: Proposition 3.2 (`fixedPointGenerators`) -/

private lemma prop32_fixedPointGenerators (G X : Type) [Group G] [Finite G] [Finite X]
    [MulAction G X] :
    let R := fixedPointGenerators G X
    R.Normal ∧
      (∀ x : X, R.index ≤ (MulAction.orbit G x).ncard) ∧
      (∀ (g : G) (x : X), g • x ∈ MulAction.orbit R x ↔ g ∈ R) := by
  intro R
  have hnorm : R.Normal := by
    refine ⟨fun r hr g => ?_⟩
    refine Subgroup.closure_induction (p := fun a _ => g * a * g⁻¹ ∈ R) ?_ ?_ ?_ ?_ hr
    · rintro a ⟨x, hx⟩
      refine Subgroup.subset_closure ⟨g • x, ?_⟩
      simp [mul_smul, hx]
    · simp
    · intro a b _ _ ha hb
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact R.mul_mem ha hb
    · intro a _ ha
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact R.inv_mem ha
  have hiff : ∀ (g : G) (x : X), g • x ∈ MulAction.orbit R x ↔ g ∈ R := by
    intro g x
    constructor
    · rintro ⟨⟨r, hr⟩, hrx⟩
      have hfix : (r⁻¹ * g) • x = x := by
        have : r • x = g • x := hrx
        rw [mul_smul, ← this, inv_smul_smul]
      have hmem : r⁻¹ * g ∈ R := Subgroup.subset_closure ⟨x, hfix⟩
      have : g = r * (r⁻¹ * g) := by group
      rw [this]; exact R.mul_mem hr hmem
    · intro hg
      exact ⟨⟨g, hg⟩, rfl⟩
  have hidx : ∀ x : X, R.index ≤ (MulAction.orbit G x).ncard := by
    intro x
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Fintype X := Fintype.ofFinite X
    letI : MulAction R X := MulAction.compHom X R.subtype
    let Q := MulAction.orbitRel.Quotient R (MulAction.orbit G x)
    let f : G ⧸ R → Q := Quotient.lift
      (fun g => Quotient.mk (MulAction.orbitRel R (MulAction.orbit G x)) ⟨g • x, g, rfl⟩)
      (by
        intro g1 g2 hrel
        have hmem : g1⁻¹ * g2 ∈ R := QuotientGroup.leftRel_apply.mp hrel
        have hmem' : g1 * g2⁻¹ ∈ R := by
          have : g1 * g2⁻¹ = g1 * (g1⁻¹ * g2)⁻¹ * g1⁻¹ := by group
          rw [this]; exact hnorm.conj_mem _ (R.inv_mem hmem) g1
        apply Quotient.sound
        exact ⟨⟨g1 * g2⁻¹, hmem'⟩, Subtype.ext (by
          show (g1 * g2⁻¹) • (g2 • x) = g1 • x; simp [mul_smul])⟩)
    have hf_inj : Function.Injective f := by
      intro q1 q2 heq
      induction q1 using QuotientGroup.induction_on with | H g1 =>
      induction q2 using QuotientGroup.induction_on with | H g2 =>
      obtain ⟨⟨r, hr⟩, hrx⟩ := Quotient.exact heq
      have hfix : (g1⁻¹ * r * g2) • x = x := by
        have h1 : r • (g2 • x) = g1 • x := congrArg Subtype.val hrx
        rw [mul_smul, mul_smul, h1, inv_smul_smul]
      have hmem1 : g1⁻¹ * r * g2 ∈ R := Subgroup.subset_closure ⟨x, hfix⟩
      have hmem2 : g1⁻¹ * r⁻¹ * g1 ∈ R := hnorm.conj_mem' r⁻¹ (R.inv_mem hr) g1
      have hprod : g1⁻¹ * g2 ∈ R := by
        have : g1⁻¹ * g2 = (g1⁻¹ * r⁻¹ * g1) * (g1⁻¹ * r * g2) := by group
        rw [this]; exact R.mul_mem hmem2 hmem1
      exact QuotientGroup.eq.mpr hprod
    have hsurj : Function.Surjective (Quotient.mk (MulAction.orbitRel R (MulAction.orbit G x))) :=
      Quot.mk_surjective
    calc R.index = Nat.card (G ⧸ R) := rfl
      _ ≤ Nat.card Q := Nat.card_le_card_of_injective f hf_inj
      _ ≤ Nat.card (MulAction.orbit G x) := Nat.card_le_card_of_surjective _ hsurj
      _ = (MulAction.orbit G x).ncard := Nat.card_coe_set_eq _
  exact ⟨hnorm, hidx, hiff⟩

/-! ## Section 2: Lemma 2.1 (`l:coset`) and Theorem 1.1 (`t:basic`) -/

private lemma card_stab_eq_div {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω]
    [MulAction G Ω] (htr : MulAction.IsPretransitive G Ω) (x : Ω) :
    Nat.card (MulAction.stabilizer G x) * Fintype.card Ω = Fintype.card G := by
  classical
  have horb : MulAction.orbit G x = Set.univ := MulAction.orbit_eq_univ G x
  have h1 : Fintype.card (MulAction.orbit G x) = Fintype.card Ω := by
    rw [horb]; simp
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [Nat.card_eq_fintype_card, mul_comm, ← h1]
  exact hmul

private lemma lemma21_coset (G Ω : Type) [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω]
    [MulAction G Ω] (htr : MulAction.IsPretransitive G Ω) (t : Equiv.Perm Ω) :
    ∑ g : G, ({x : Ω | t (g • x) = x} : Set Ω).ncard = Fintype.card G := by
  classical
  have hnc : ∀ g : G, ({x : Ω | t (g • x) = x} : Set Ω).ncard =
      (Finset.univ.filter fun x : Ω => t (g • x) = x).card := by
    intro g
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp
  simp_rw [hnc]
  have hswap : ∑ g : G, (Finset.univ.filter fun x : Ω => t (g • x) = x).card =
      ∑ x : Ω, (Finset.univ.filter fun g : G => t (g • x) = x).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber : ∀ x : Ω, (Finset.univ.filter fun g : G => t (g • x) = x).card =
      Nat.card (MulAction.stabilizer G x) := by
    intro x
    haveI : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    obtain ⟨g0, hg0⟩ := MulAction.exists_smul_eq G x (t⁻¹ x)
    refine Finset.card_bij (fun g hg => ⟨g0⁻¹ * g, ?_⟩) ?_ ?_ ?_
    · have hgx : t (g • x) = x := (Finset.mem_filter.mp hg).2
      have hgx' : g • x = t⁻¹ x :=
        calc g • x = t⁻¹ (t (g • x)) := (t.symm_apply_apply (g • x)).symm
          _ = t⁻¹ x := by rw [hgx]
      change (g0⁻¹ * g) • x = x
      rw [mul_smul, hgx', ← hg0, inv_smul_smul]
    · intro _ _; exact Finset.mem_univ _
    · intro g1 _ g2 _ h
      exact mul_left_cancel (congrArg Subtype.val h)
    · rintro ⟨s, hs⟩ _
      refine ⟨g0 * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change t ((g0 * s) • x) = x
        rw [mul_smul, show s • x = x from hs, hg0]; simp
      · ext; simp
  calc ∑ x : Ω, (Finset.univ.filter fun g : G => t (g • x) = x).card
      = ∑ x : Ω, Nat.card (MulAction.stabilizer G x) := Finset.sum_congr rfl fun x _ => hfiber x
    _ = ∑ _x : Ω, Nat.card (MulAction.stabilizer G (Classical.arbitrary Ω)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 := card_stab_eq_div htr x
        have h2 := card_stab_eq_div htr (Classical.arbitrary Ω)
        exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (h1.trans h2.symm)
    _ = Nat.card (MulAction.stabilizer G (Classical.arbitrary Ω)) * Fintype.card Ω := by
        simp [mul_comm]
    _ = Fintype.card G := card_stab_eq_div htr _

private lemma derangementSubgroup_normal (G Ω : Type) [Group G] [MulAction G Ω] :
    (derangementSubgroup G Ω).Normal := by
  refine ⟨fun d hd g => ?_⟩
  refine Subgroup.closure_induction (p := fun a _ => g * a * g⁻¹ ∈ derangementSubgroup G Ω)
    ?_ ?_ ?_ ?_ hd
  · intro a ha
    refine Subgroup.subset_closure fun x hx => ?_
    apply ha (g⁻¹ • x)
    have := congrArg (g⁻¹ • ·) hx
    simpa [mul_smul] using this
  · simp
  · intro a b _ _ ha hb
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [this]; exact (derangementSubgroup G Ω).mul_mem ha hb
  · intro a _ ha
    have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [this]; exact (derangementSubgroup G Ω).inv_mem ha

private lemma burnside_sum_fix {H Ω : Type} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [MulAction H Ω] :
    ∑ h : H, (Finset.univ.filter fun x : Ω => h • x = x).card =
      Nat.card (MulAction.orbitRel.Quotient H Ω) * Fintype.card H := by
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H Ω
  have hfix : ∀ h : H, (MulAction.fixedBy Ω h).toFinset =
      Finset.univ.filter fun x : Ω => h • x = x := by
    intro h; ext x; simp [MulAction.mem_fixedBy]
  have hcard : ∀ h : H, Fintype.card (MulAction.fixedBy Ω h) =
      (Finset.univ.filter fun x : Ω => h • x = x).card := by
    intro h
    rw [← Set.toFinset_card, hfix h]
  rw [← Finset.sum_congr rfl fun h _ => hcard h]
  simpa [Nat.card_eq_fintype_card] using h

private lemma burnside_sum_sq_fix {H Ω : Type} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [MulAction H Ω] :
    ∑ h : H, ((Finset.univ.filter fun x : Ω => h • x = x).card) ^ 2 =
      permRank H Ω * Fintype.card H := by
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (Ω × Ω)
  have hcard : ∀ h : H, Fintype.card (MulAction.fixedBy (Ω × Ω) h) =
      ((Finset.univ.filter fun x : Ω => h • x = x).card) ^ 2 := by
    intro h
    rw [← Set.toFinset_card]
    have hset : (MulAction.fixedBy (Ω × Ω) h).toFinset =
        (Finset.univ.filter fun x : Ω => h • x = x) ×ˢ
        (Finset.univ.filter fun x : Ω => h • x = x) := by
      ext ⟨x, y⟩; simp [MulAction.mem_fixedBy, Prod.smul_mk]
    rw [hset, Finset.card_product, sq]
  rw [← Finset.sum_congr rfl fun h _ => hcard h]
  simpa [permRank, Nat.card_eq_fintype_card] using h

private lemma theorem11_basic (G Ω : Type) [Group G] [Finite G] [Fintype Ω] [Nonempty Ω]
    [MulAction G Ω] (htr : MulAction.IsPretransitive G Ω) :
    let N := derangementSubgroup G Ω
    N.Normal ∧
    MulAction.IsPretransitive N Ω ∧
    (∀ g : G, ({x : Ω | g • x = x} : Set Ω).ncard ≠ 1 → g ∈ N) ∧
    permRank N Ω - 1 = (permRank G Ω - 1) * N.index ∧
    (∀ (α β : Ω) (g : G), g • α = α → β ≠ α →
      g • β ∈ MulAction.orbit (N ⊓ MulAction.stabilizer G α : Subgroup G) β → g ∈ N) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  intro N
  have hnorm : N.Normal := derangementSubgroup_normal G Ω
  let fix : G → ℕ := fun g => (Finset.univ.filter fun x : Ω => g • x = x).card
  have hsumG : ∑ g : G, ((fix g : ℤ) - 1) = 0 := by
    have hb := burnside_sum_fix (H := G) (Ω := Ω)
    have h1 : Nat.card (MulAction.orbitRel.Quotient G Ω) = 1 := by
      haveI : Subsingleton (MulAction.orbitRel.Quotient G Ω) := by
        refine ⟨fun a b => ?_⟩
        induction a using Quotient.inductionOn with | h x =>
        induction b using Quotient.inductionOn with | h y =>
        exact Quotient.sound (MulAction.exists_smul_eq G y x)
      haveI : Nonempty (MulAction.orbitRel.Quotient G Ω) :=
        ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
      exact Nat.card_unique
    rw [h1, one_mul] at hb
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcast : ∑ g : G, (fix g : ℤ) = (Fintype.card G : ℤ) := by exact_mod_cast hb
    linarith
  let k : ℕ := Nat.card (MulAction.orbitRel.Quotient N Ω)
  have hk_pos : 1 ≤ k := by
    haveI : Nonempty (MulAction.orbitRel.Quotient N Ω) :=
      ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
    exact Nat.card_pos
  have hsumN : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), ((fix g : ℤ) - 1) =
      ((k : ℤ) - 1) * (Fintype.card N : ℤ) := by
    have hb := burnside_sum_fix (H := N) (Ω := Ω)
    have hbij : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), fix g =
        ∑ h : N, (Finset.univ.filter fun x : Ω => h • x = x).card := by
      refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · rintro ⟨g, hg⟩ _; exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
      · intro _ _; rfl
    have hcard_f : (Finset.univ.filter (fun g : G => g ∈ N)).card = Fintype.card N := by
      rw [← Fintype.card_subtype]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_f]
    have hcast : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g : ℤ) =
        (k : ℤ) * (Fintype.card N : ℤ) := by
      rw [show (∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g : ℤ)) =
        ((∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), fix g : ℕ) : ℤ) by push_cast; rfl, hbij]
      exact_mod_cast hb
    linarith
  have hsum_compl : ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ N), ((fix g : ℤ) - 1) =
      -(((k : ℤ) - 1) * (Fintype.card N : ℤ)) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
      (p := fun g : G => g ∈ N) (f := fun g : G => (fix g : ℤ) - 1)
    linarith
  have hnn_term : ∀ g ∈ Finset.univ.filter (fun g : G => g ∉ N), 0 ≤ (fix g : ℤ) - 1 := by
    intro g hg
    have hgN : g ∉ N := (Finset.mem_filter.mp hg).2
    have hpos : 0 < fix g := by
      by_contra h0
      have hemp : (Finset.univ.filter fun x : Ω => g • x = x) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      apply hgN
      refine Subgroup.subset_closure fun x hx => ?_
      have : x ∈ Finset.univ.filter fun x : Ω => g • x = x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    have : (1 : ℤ) ≤ (fix g : ℤ) := by exact_mod_cast hpos
    linarith
  have hsum_compl_nn : 0 ≤ ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ N), ((fix g : ℤ) - 1) :=
    Finset.sum_nonneg hnn_term
  have hsum_compl_np : ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ N), ((fix g : ℤ) - 1) ≤ 0 := by
    have h1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
      linarith
    have h2 : (0 : ℤ) ≤ (Fintype.card N : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hsum_compl_zero : ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ N), ((fix g : ℤ) - 1) = 0 :=
    le_antisymm hsum_compl_np hsum_compl_nn
  have hk_eq1 : k = 1 := by
    have hmul0 : ((k : ℤ) - 1) * (Fintype.card N : ℤ) = 0 := by linarith
    have hN_ne : (Fintype.card N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
    have : (k : ℤ) - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hN_ne
    omega
  have htrN : MulAction.IsPretransitive N Ω := by
    haveI : Subsingleton (MulAction.orbitRel.Quotient N Ω) :=
      Nat.card_eq_one_iff_exists.mp hk_eq1 |> fun ⟨a, ha⟩ =>
        ⟨fun x y => (ha x).trans (ha y).symm⟩
    refine ⟨fun x y => ?_⟩
    have heq : (Quotient.mk (MulAction.orbitRel N Ω) y) =
        Quotient.mk (MulAction.orbitRel N Ω) x := Subsingleton.elim _ _
    exact Quotient.exact heq
  have hfix1 : ∀ g : G, g ∉ N → fix g = 1 := by
    intro g hgN
    have hmem : g ∈ Finset.univ.filter (fun g : G => g ∉ N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgN⟩
    have hz : (fix g : ℤ) - 1 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hsum_compl_zero g hmem
    omega
  have hpartb_fin : ∀ g : G, fix g ≠ 1 → g ∈ N := fun g hne => by
    by_contra hgN; exact hne (hfix1 g hgN)
  have hpartb : ∀ g : G, ({x : Ω | g • x = x} : Set Ω).ncard ≠ 1 → g ∈ N := by
    intro g hne
    apply hpartb_fin g
    rwa [Set.ncard_eq_toFinset_card', show ({x : Ω | g • x = x} : Set Ω).toFinset =
      Finset.univ.filter (fun x : Ω => g • x = x) by ext x; simp] at hne
  have hpartc : permRank N Ω - 1 = (permRank G Ω - 1) * N.index := by
    have hsqG := burnside_sum_sq_fix (H := G) (Ω := Ω)
    have hsqN := burnside_sum_sq_fix (H := N) (Ω := Ω)
    have hrG_pos : 1 ≤ permRank G Ω := by
      haveI : Nonempty (MulAction.orbitRel.Quotient G (Ω × Ω)) :=
        ⟨Quotient.mk _ (Classical.arbitrary Ω, Classical.arbitrary Ω)⟩
      exact Nat.card_pos
    have hrN_pos : 1 ≤ permRank N Ω := by
      haveI : Nonempty (MulAction.orbitRel.Quotient N (Ω × Ω)) :=
        ⟨Quotient.mk _ (Classical.arbitrary Ω, Classical.arbitrary Ω)⟩
      exact Nat.card_pos
    have hbij : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g) ^ 2 =
        ∑ h : N, ((Finset.univ.filter fun x : Ω => h • x = x).card) ^ 2 := by
      refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · rintro ⟨g, hg⟩ _; exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
      · intro _ _; rfl
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
      (p := fun g : G => g ∈ N) (f := fun g : G => ((fix g : ℤ) ^ 2 - 1))
    have hcompl0 : ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ N), ((fix g : ℤ) ^ 2 - 1) = 0 := by
      refine Finset.sum_eq_zero fun g hg => ?_
      have := hfix1 g (Finset.mem_filter.mp hg).2
      simp [this]
    have hsumG_z : ∑ g : G, ((fix g : ℤ) ^ 2 - 1) =
        ((permRank G Ω : ℤ) - 1) * (Fintype.card G : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hc : ∑ g : G, (fix g : ℤ) ^ 2 = (permRank G Ω : ℤ) * (Fintype.card G : ℤ) := by
        exact_mod_cast hsqG
      linarith
    have hsumN_z : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), ((fix g : ℤ) ^ 2 - 1) =
        ((permRank N Ω : ℤ) - 1) * (Fintype.card N : ℤ) := by
      have hcard_f : (Finset.univ.filter (fun g : G => g ∈ N)).card = Fintype.card N := by
        rw [← Fintype.card_subtype]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_f]
      have hc : ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g : ℤ) ^ 2 =
          (permRank N Ω : ℤ) * (Fintype.card N : ℤ) := by
        rw [show (∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g : ℤ) ^ 2) =
          ((∑ g ∈ Finset.univ.filter (fun g : G => g ∈ N), (fix g) ^ 2 : ℕ) : ℤ) by push_cast; rfl, hbij]
        exact_mod_cast hsqN
      linarith
    have hidx : (Fintype.card G : ℤ) = (Fintype.card N : ℤ) * (N.index : ℤ) := by
      have := N.card_mul_index
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
      exact_mod_cast this.symm
    have hmul_eq : ((permRank N Ω : ℤ) - 1) * (Fintype.card N : ℤ) =
        ((permRank G Ω : ℤ) - 1) * (N.index : ℤ) * (Fintype.card N : ℤ) := by
      rw [hidx] at hsumG_z
      linarith [hsplit, hcompl0, hsumG_z, hsumN_z]
    have hN_ne : (Fintype.card N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
    have heq_z : (permRank N Ω : ℤ) - 1 = ((permRank G Ω : ℤ) - 1) * (N.index : ℤ) :=
      mul_right_cancel₀ hN_ne hmul_eq
    have h1 : ((permRank N Ω - 1 : ℕ) : ℤ) = (permRank N Ω : ℤ) - 1 := by
      rw [Nat.cast_sub hrN_pos]; simp
    have h2 : (((permRank G Ω - 1) * N.index : ℕ) : ℤ) =
        ((permRank G Ω : ℤ) - 1) * (N.index : ℤ) := by
      push_cast [Nat.cast_sub hrG_pos]; ring
    exact_mod_cast h1.trans (heq_z.trans h2.symm)
  have hpartd : ∀ (α β : Ω) (g : G), g • α = α → β ≠ α →
      g • β ∈ MulAction.orbit (N ⊓ MulAction.stabilizer G α : Subgroup G) β → g ∈ N := by
    intro α β g hα hne ⟨⟨n, hnN, hnα⟩, hnb⟩
    have hn_inv_α : n⁻¹ • α = α := inv_smul_eq_iff.mpr hnα.symm
    have hng_α : (n⁻¹ * g) • α = α := by rw [mul_smul, hα, hn_inv_α]
    have hng_β : (n⁻¹ * g) • β = β := by
      rw [mul_smul, show g • β = n • β from hnb.symm, inv_smul_smul]
    have hge2 : 2 ≤ fix (n⁻¹ * g) := by
      have hsub : ({α, β} : Finset Ω) ⊆ Finset.univ.filter fun x : Ω => (n⁻¹ * g) • x = x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl
        · exact hng_α
        · exact hng_β
      calc 2 = ({α, β} : Finset Ω).card := (Finset.card_pair hne.symm).symm
        _ ≤ fix (n⁻¹ * g) := Finset.card_le_card hsub
    have hmem : n⁻¹ * g ∈ N := hpartb_fin (n⁻¹ * g) (by omega)
    have : g = n * (n⁻¹ * g) := by group
    rw [this]; exact N.mul_mem hnN hmem
  exact ⟨hnorm, htrN, hpartb, hpartc, hpartd⟩

/-! ## Section 3: Helper on `G_α / N_α` semiregular action on subset of `Ω \ {α}` -/

private lemma index_dvd_inv_subset {G Ω : Type} [Group G] [Finite G] [Fintype Ω] [Nonempty Ω]
    [MulAction G Ω] (htr : MulAction.IsPretransitive G Ω) (α : Ω) (B : Set Ω)
    (hαB : α ∈ B)
    (hinv : ∀ g : G, g • α = α → ∀ x ∈ B, g • x ∈ B) :
    (derangementSubgroup G Ω).index ∣ B.ncard - 1 := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let N := derangementSubgroup G Ω
  have ⟨hnorm, htrN, hpartb, _, hpartd⟩ := theorem11_basic G Ω htr
  let S := MulAction.stabilizer G α
  let S_N : Subgroup S := N.subgroupOf S
  have hS_N_norm : S_N.Normal := hnorm.subgroupOf S
  have hidx_eq : S_N.index = N.index := by
    let φ : S →* G ⧸ N := (QuotientGroup.mk' N).comp S.subtype
    have hker : φ.ker = S_N := by
      ext s
      simp [φ, S_N, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    have hsurj : Function.Surjective φ := by
      intro q
      induction q using QuotientGroup.induction_on with | H g =>
      obtain ⟨⟨n, hnN⟩, hnx⟩ := MulAction.exists_smul_eq N α (g • α)
      have hs : n⁻¹ * g ∈ S := by
        change (n⁻¹ * g) • α = α
        rw [mul_smul, show g • α = n • α from hnx.symm, inv_smul_smul]
      refine ⟨⟨n⁻¹ * g, hs⟩, ?_⟩
      change QuotientGroup.mk (n⁻¹ * g) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      have : (n⁻¹ * g)⁻¹ * g = g⁻¹ * n * g := by group
      rw [this]
      exact hnorm.conj_mem' n hnN g
    have e : (S ⧸ S_N) ≃* (G ⧸ N) :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    rw [Subgroup.index, Subgroup.index]
    exact Nat.card_congr e.toEquiv
  -- S / S_N acts freely on the set of S_N-orbits inside B \ {α}
  let T : Set Ω := B \ {α}
  have hT_card : T.ncard = B.ncard - 1 := by
    change (B \ {α}).ncard = B.ncard - 1
    exact Set.ncard_diff_singleton_of_mem hαB
  let S_act : MulAction S T :=
    { smul := fun s x => ⟨s.1 • x.1, hinv s.1 s.2 x.1 x.2.1, fun heq =>
        x.2.2 (by
          have hsα : s.1⁻¹ • α = α := inv_smul_eq_iff.mpr s.2.symm
          have := congrArg (s.1⁻¹ • ·) heq
          simpa [hsα] using this)⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun s1 s2 x => Subtype.ext (mul_smul s1.1 s2.1 x.1) }
  letI : MulAction S T := S_act
  -- Direct fiberwise sum over S-orbits on T:
  have hS_orb_dvd : ∀ x : T, S_N.index ∣ (MulAction.orbit S x).ncard := by
    intro x
    let K := MulAction.stabilizer S x
    have hK_le : K ≤ S_N := by
      rintro ⟨g, hgα⟩ hgx
      change g ∈ N
      have hgβ : g • x.1 = x.1 := congrArg Subtype.val hgx
      exact hpartd α x.1 g hgα x.2.2 ⟨1, by simpa using hgβ.symm⟩
    have hmul : K.index = S_N.index * (K.subgroupOf S_N).index := by
      haveI : Fintype S := Fintype.ofFinite S
      have h1 : Nat.card K * K.index = Nat.card S := K.card_mul_index
      have h2 : Nat.card S_N * S_N.index = Nat.card S := S_N.card_mul_index
      have h3 : Nat.card (K.subgroupOf S_N) * (K.subgroupOf S_N).index = Nat.card S_N :=
        (K.subgroupOf S_N).card_mul_index
      have h4 : Nat.card (K.subgroupOf S_N) = Nat.card K :=
        Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun a => ⟨⟨a.1, hK_le a.2⟩, a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h4] at h3
      have hpos : 0 < Nat.card K := Nat.card_pos
      refine Nat.eq_of_mul_eq_mul_left hpos ?_
      rw [h1, ← h2, ← h3]; ring
    have hcard_orb : (MulAction.orbit S x).ncard = K.index := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S x)
    rw [hcard_orb, hmul]
    exact dvd_mul_right _ _
  -- Sum over S-orbits partitioning T:
  rw [← hidx_eq, ← hT_card]
  haveI : Fintype T := Fintype.ofFinite T
  letI : Fintype (MulAction.orbitRel.Quotient S T) := Fintype.ofFinite _
  have hpart : T.ncard = ∑ o : MulAction.orbitRel.Quotient S T,
      (Finset.univ.filter fun x : T => Quotient.mk (MulAction.orbitRel S T) x = o).card := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset T))
      (t := Finset.univ) (f := fun x : T => Quotient.mk (MulAction.orbitRel S T) x)
      (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_coe] using h1
  rw [hpart]
  refine Finset.dvd_sum fun o _ => ?_
  induction o using Quotient.inductionOn with | h x =>
  have heq : (Finset.univ.filter fun y : T =>
      Quotient.mk (MulAction.orbitRel S T) y = Quotient.mk (MulAction.orbitRel S T) x).card =
      (MulAction.orbit S x).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      MulAction.mem_orbit_iff]
    constructor
    · intro h; exact Quotient.exact h
    · intro h; exact Quotient.sound h
  rw [heq]
  exact hS_orb_dvd x

private lemma cor1_index_dvd (G Ω : Type) [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    (hcard : 1 < Fintype.card Ω) (htr : MulAction.IsPretransitive G Ω) :
    (derangementSubgroup G Ω).index ∣ Fintype.card Ω - 1 := by
  haveI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have h := index_dvd_inv_subset htr (Classical.arbitrary Ω) Set.univ (Set.mem_univ _)
    (fun _ _ _ _ => Set.mem_univ _)
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h

private lemma cor1_primePow_of_eq (G Ω : Type) [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    (hcard : 1 < Fintype.card Ω) (htr : MulAction.IsPretransitive G Ω)
    (heq : (derangementSubgroup G Ω).index = Fintype.card Ω - 1) :
    IsPrimePow (Fintype.card Ω) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  set N := derangementSubgroup G Ω
  set n := Fintype.card Ω
  obtain ⟨hnorm, htrN, hpartb, hrank, hpartd⟩ := theorem11_basic G Ω htr
  -- Step 1: r_G ≥ 2 and r_N ≤ n, so r_G = 2 and r_N = n, hence N is regular!
  have hrG_ge2 : 2 ≤ permRank G Ω := by
    let α := Classical.arbitrary Ω
    obtain ⟨β, hβα⟩ : ∃ β : Ω, β ≠ α := by
      by_contra hall; push Not at hall
      have : Fintype.card Ω ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
      omega
    have hne : Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, α) ≠
        Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, β) := by
      intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      have h1 : g • α = α := congrArg Prod.fst hg
      have h2 : g • β = α := congrArg Prod.snd hg
      exact hβα (smul_left_cancel g (h2.trans h1.symm))
    have h2 : 2 ≤ Fintype.card (MulAction.orbitRel.Quotient G (Ω × Ω)) := by
      have := Fintype.card_le_of_injective (fun b : Bool =>
        if b then Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, α)
        else Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, β)) (by
          intro b1 b2 h; cases b1 <;> cases b2 <;> simp_all [hne, hne.symm])
      simpa using this
    simpa [permRank, Nat.card_eq_fintype_card] using h2
  have hrN_le_n : permRank N Ω ≤ n := by
    let α := Classical.arbitrary Ω
    have hsurj : Function.Surjective (fun β : Ω =>
        Quotient.mk (MulAction.orbitRel N (Ω × Ω)) (α, β)) := by
      intro q
      induction q using Quotient.inductionOn with | h p =>
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N p.1 α
      refine ⟨g • p.2, Quotient.sound ⟨g, ?_⟩⟩
      ext
      · exact hg
      · rfl
    have := Fintype.card_le_of_surjective _ hsurj
    simpa [permRank, Nat.card_eq_fintype_card] using this
  have hrN_eq_n : permRank N Ω = n := by
    have hrN_pos : 1 ≤ permRank N Ω := by
      haveI : Nonempty (MulAction.orbitRel.Quotient N (Ω × Ω)) :=
        ⟨Quotient.mk _ (Classical.arbitrary Ω, Classical.arbitrary Ω)⟩
      exact Nat.card_pos
    rw [heq] at hrank
    have h1 : n - 1 ≤ permRank N Ω - 1 := by
      rw [hrank]
      exact Nat.le_mul_of_pos_left (n - 1) (by omega)
    exact le_antisymm hrN_le_n (by omega)
  -- Hence β ↦ [(α, β)] is injective, so N_α is trivial on Ω!
  let α := Classical.arbitrary Ω
  have hsurj_α : Function.Surjective (fun β : Ω =>
      Quotient.mk (MulAction.orbitRel N (Ω × Ω)) (α, β)) := by
    intro q; induction q using Quotient.inductionOn with | h p =>
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N p.1 α
    exact ⟨g • p.2, Quotient.sound ⟨g, Prod.ext hg rfl⟩⟩
  have hinj_α : Function.Injective (fun β : Ω =>
      Quotient.mk (MulAction.orbitRel N (Ω × Ω)) (α, β)) := by
    have hcard_eq : Fintype.card Ω = Fintype.card (MulAction.orbitRel.Quotient N (Ω × Ω)) := by
      simpa [permRank, Nat.card_eq_fintype_card] using hrN_eq_n.symm
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj_α, hcard_eq⟩ |>.1
  have hNα_triv : ∀ m : N, m.1 • α = α → ∀ β : Ω, m.1 • β = β := by
    intro m hmα β
    have hq : Quotient.mk (MulAction.orbitRel N (Ω × Ω)) (α, m.1 • β) =
        Quotient.mk (MulAction.orbitRel N (Ω × Ω)) (α, β) :=
      Quotient.sound ⟨m, Prod.ext hmα rfl⟩
    exact hinj_α hq
  -- Step 2: |N| = n (actually N / K acts regularly on Ω, and we show all non-kernel elements of N have order p!)
  -- Even simpler: let N' = image of N in Equiv.Perm Ω!
  let ρ : N →* Equiv.Perm Ω := MulAction.toPermHom N Ω
  let N' : Subgroup (Equiv.Perm Ω) := ρ.range
  have hN'_card : Fintype.card N' = n := by
    let ev : N' → Ω := fun f => f.1 α
    have hev_bij : Function.Bijective ev := by
      constructor
      · rintro ⟨_, ⟨m1, rfl⟩⟩ ⟨_, ⟨m2, rfl⟩⟩ heq
        ext β
        have hm : (m1⁻¹ * m2).1 • α = α := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul,
            show m2.1 • α = m1.1 • α from heq.symm, inv_smul_smul]
        have hall := hNα_triv (m1⁻¹ * m2) hm β
        have : m2.1 • β = m1.1 • β := by
          have := congrArg (m1.1 • ·) hall
          simpa [mul_smul] using this
        exact this.symm
      · intro β
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq N α β
        exact ⟨⟨ρ m, ⟨m, rfl⟩⟩, hm⟩
    exact Fintype.card_of_bijective hev_bij
  -- Step 3: G_α acts transitively on N' \ {1} by conjugation!
  have hconj_trans : ∀ x y : N', x ≠ 1 → y ≠ 1 →
      ∃ g : G, (MulAction.toPermHom G Ω g) * x.1 * (MulAction.toPermHom G Ω g)⁻¹ = y.1 := by
    have hrG_eq2 : permRank G Ω = 2 := by
      rw [heq] at hrank
      have hpos : 0 < n - 1 := by omega
      have hmul1 : (permRank G Ω - 1) * (n - 1) = 1 * (n - 1) := by
        rw [one_mul, ← hrank, hrN_eq_n]
      have hfac : permRank G Ω - 1 = 1 := Nat.eq_of_mul_eq_mul_right hpos hmul1
      omega
    intro x y hx hy
    have hxa : x.1 α ≠ α := by
      intro hfix
      obtain ⟨m, hm⟩ := x.2
      have := hNα_triv m (by rw [← hm] at hfix; exact hfix)
      apply hx; ext β; rw [← hm]; exact this β
    have hya : y.1 α ≠ α := by
      intro hfix
      obtain ⟨m, hm⟩ := y.2
      have := hNα_triv m (by rw [← hm] at hfix; exact hfix)
      apply hy; ext β; rw [← hm]; exact this β
    -- Since r_G = 2, (α, x α) and (α, y α) lie in the same G-orbit!
    have hsame : Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, x.1 α) =
        Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, y.1 α) := by
      let q0 := Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, α)
      let q1 := Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, x.1 α)
      have h01 : q0 ≠ q1 := by
        intro h; obtain ⟨g, hg⟩ := Quotient.exact h
        have h1 : g • α = α := congrArg Prod.fst hg
        have h2 : g • x.1 α = α := congrArg Prod.snd hg
        exact hxa (smul_left_cancel g (h2.trans h1.symm))
      have h0y : q0 ≠ Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, y.1 α) := by
        intro h; obtain ⟨g, hg⟩ := Quotient.exact h
        have h1 : g • α = α := congrArg Prod.fst hg
        have h2 : g • y.1 α = α := congrArg Prod.snd hg
        exact hya (smul_left_cancel g (h2.trans h1.symm))
      have hcard2 : Fintype.card (MulAction.orbitRel.Quotient G (Ω × Ω)) = 2 := by
        simpa [permRank, Nat.card_eq_fintype_card] using hrG_eq2
      by_contra hne
      have h3 : 3 ≤ Fintype.card (MulAction.orbitRel.Quotient G (Ω × Ω)) := by
        have := Fintype.card_le_of_injective (fun i : Fin 3 =>
          match i with
          | 0 => q0 | 1 => q1 | 2 => Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (α, y.1 α))
          (by
            intro i j h
            fin_cases i <;> fin_cases j <;> first
              | rfl | exact absurd h h01 | exact absurd h h01.symm
              | exact absurd h h0y | exact absurd h h0y.symm
              | exact absurd h hne | exact absurd h (Ne.symm hne))
        simpa using this
      omega
    obtain ⟨g, hg⟩ := Quotient.exact hsame
    have hgα : g • α = α := congrArg Prod.fst hg
    have hgxy : g • y.1 α = x.1 α := congrArg Prod.snd hg
    refine ⟨g⁻¹, ?_⟩
    obtain ⟨mx, hmx⟩ := x.2
    have hconj_mem : MulAction.toPermHom G Ω g⁻¹ * x.1 * (MulAction.toPermHom G Ω g⁻¹)⁻¹ ∈ N' := by
      refine ⟨⟨g⁻¹ * mx.1 * g, hnorm.conj_mem' mx.1 mx.2 g⟩, ?_⟩
      ext β
      rw [← hmx]
      show (g⁻¹ * mx.1 * g) • β = g⁻¹ • (mx.1 • ((g⁻¹)⁻¹ • β))
      simp [mul_smul]
    let z : N' := ⟨MulAction.toPermHom G Ω g⁻¹ * x.1 * (MulAction.toPermHom G Ω g⁻¹)⁻¹, hconj_mem⟩
    have hzα : z.1 α = y.1 α := by
      change g⁻¹ • x.1 ((g⁻¹)⁻¹ • α) = y.1 α
      rw [inv_inv, hgα, ← hgxy, inv_smul_smul]
    obtain ⟨mz, hmz⟩ := z.2
    obtain ⟨my, hmy⟩ := y.2
    have hstab : (my⁻¹ * mz).1 • α = α := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
      have : mz.1 • α = my.1 • α := by
        change (ρ mz) α = (ρ my) α; rw [hmz, hmy]; exact hzα
      rw [this, inv_smul_smul]
    change z.1 = y.1
    ext β
    rw [← hmz, ← hmy]
    have hall := hNα_triv (my⁻¹ * mz) hstab β
    have := congrArg (my.1 • ·) hall
    change mz.1 • β = my.1 • β
    simpa [mul_smul] using this
  -- Step 4: Every non-identity element of N' has the same prime order p!
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  rw [← hN'_card] at hpdvd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x0, hx0⟩ := exists_prime_orderOf_dvd_card p hpdvd
  have hx0_ne : x0 ≠ 1 := fun h => by rw [h, orderOf_one] at hx0; exact hp.ne_one hx0.symm
  have hall_ord : ∀ y : N', y ≠ 1 → orderOf y = p := by
    intro y hy
    obtain ⟨g, hg⟩ := hconj_trans x0 y hx0_ne hy
    have hord_eq : orderOf y.1 = orderOf x0.1 := by
      rw [← hg]
      exact MulEquiv.orderOf_eq (MulAut.conj (MulAction.toPermHom G Ω g)) x0.1
    have h1 : orderOf y = orderOf y.1 := (Subgroup.orderOf_coe y).symm
    have h2 : orderOf x0 = orderOf x0.1 := (Subgroup.orderOf_coe x0).symm
    rw [h1, hord_eq, ← h2, hx0]
  have hpow : ∃ r : ℕ, Fintype.card N' = p ^ r := by
    by_contra hnot
    have hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Fintype.card N' := by
      by_contra hno; push Not at hno
      have hall_p : ∀ q ∈ (Fintype.card N').primeFactors, q = p := fun q hq => by
        by_contra hne
        exact hno q (Nat.prime_of_mem_primeFactors hq) hne (Nat.dvd_of_mem_primeFactors hq)
      exact hnot ⟨(Fintype.card N').factorization p, by
        have hpos : 0 < Fintype.card N' := Fintype.card_pos
        calc Fintype.card N' = ∏ q ∈ (Fintype.card N').primeFactors, q ^ (Fintype.card N').factorization q := by
              have := Nat.factorization_prod_pow_eq_self (Nat.ne_of_gt hpos)
              simpa [Finsupp.prod, Nat.support_factorization] using this.symm
          _ = ∏ _q ∈ (Fintype.card N').primeFactors, p ^ (Fintype.card N').factorization p := by
              refine Finset.prod_congr rfl fun q hq => by rw [hall_p q hq]
          _ = p ^ (Fintype.card N').factorization p := by
              have hpmem : p ∈ (Fintype.card N').primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hp, hpdvd, Nat.ne_of_gt hpos⟩
              have hsingle : (Fintype.card N').primeFactors = {p} := by
                ext q; constructor
                · intro hq; exact Finset.mem_singleton.mpr (hall_p q hq)
                · intro hq; rw [Finset.mem_singleton.mp hq]; exact hpmem
              rw [hsingle, Finset.prod_singleton]⟩
    obtain ⟨q, hq, hqp, hqdvd⟩ := hex_q
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hqdvd
    have hy_ne : y ≠ 1 := fun h => by rw [h, orderOf_one] at hy; exact hq.ne_one hy.symm
    exact hqp (hy.symm.trans (hall_ord y hy_ne))
  obtain ⟨r, hr⟩ := hpow
  have hr_pos : 0 < r := by
    by_contra h0; push Not at h0
    have : r = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, pow_zero, hN'_card] at hr; omega
  exact ⟨p, r, hp.prime, hr_pos, (hr.symm.trans hN'_card)⟩

/-! ## Section 4: Sharpness examples (`AGL(1, q)` and `V ⋊ Fˣ`) -/

private lemma cor1_converse (n : ℕ) (hn : IsPrimePow n) :
    ∃ (G Ω : Type) (_ : Group G) (_ : Finite G) (_ : Fintype Ω) (_ : MulAction G Ω),
      Fintype.card Ω = n ∧ MulAction.IsPretransitive G Ω ∧ FaithfulSMul G Ω ∧
      (derangementSubgroup G Ω).index = n - 1 := by
  classical
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff n).mp hn
  haveI : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r (Nat.ne_of_gt hr), hpr]
  let H : Subgroup (F ≃ₗ[F] F) :=
    { carrier := {f | ∃ u : Fˣ, ∀ x : F, f x = (u : F) * x}
      mul_mem' := by
        rintro _ _ ⟨u1, h1⟩ ⟨u2, h2⟩
        exact ⟨u1 * u2, fun x => by simp [h1, h2, mul_assoc]⟩
      one_mem' := ⟨1, fun x => by simp⟩
      inv_mem' := by
        rintro f ⟨u, h⟩
        refine ⟨u⁻¹, fun x => ?_⟩
        have h1 := h (f.symm x)
        rw [LinearEquiv.apply_symm_apply] at h1
        have h2 := congrArg (fun y => ((u⁻¹ : Fˣ) : F) * y) h1
        simp [mul_assoc] at h2
        simpa [Units.val_inv_eq_inv_val] using h2.symm }
  haveI : Finite (F ≃ₗ[F] F) := Finite.of_injective (fun f : F ≃ₗ[F] F => (f : F → F)) DFunLike.coe_injective
  haveI : Finite H := inferInstance
  let G := AffineGroup F F H
  haveI : Finite G := Finite.of_equiv (F × H) ⟨fun q => ⟨q.1, q.2⟩, fun a => (a.trans, a.lin), fun _ => rfl, fun _ => rfl⟩
  haveI : (derangementSubgroup G F).Normal := derangementSubgroup_normal G F
  have htr : MulAction.IsPretransitive G F := ⟨fun x y => ⟨⟨y - x, 1⟩, by
    change (y - x) + (1 : F ≃ₗ[F] F) x = y; simp⟩⟩
  have hfaith : FaithfulSMul G F := ⟨fun {a b} h => by
    have h0 := h 0
    have h1 := h 1
    change a.trans + a.lin.1 0 = b.trans + b.lin.1 0 at h0
    change a.trans + a.lin.1 1 = b.trans + b.lin.1 1 at h1
    simp only [map_zero, add_zero] at h0
    have hlin : a.lin = b.lin := by
      obtain ⟨ua, hua⟩ := a.lin.2
      obtain ⟨ub, hub⟩ := b.lin.2
      ext x
      have hu1 : (ua : F) = (ub : F) := by
        have := add_left_cancel (h0 ▸ h1)
        simpa [hua, hub] using this
      simp [hua, hub, hu1]
    cases a; cases b; simp_all⟩
  have hD : ∀ a : G, a ∈ derangementSubgroup G F ↔ a.lin = 1 := by
    intro a
    let T : Subgroup G :=
      { carrier := {g | g.lin = 1}
        mul_mem' := fun {x y} hx hy => by
          change x.lin * y.lin = 1; rw [hx, hy, mul_one]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by
          change x.lin⁻¹ = 1; rw [hx, inv_one] }
    constructor
    · intro ha
      refine Subgroup.closure_induction (p := fun g _ => g ∈ T) ?_ T.one_mem
        (fun _ _ _ _ => T.mul_mem) (fun _ _ => T.inv_mem) ha
      intro g hder
      change g.lin = 1
      obtain ⟨u, hu⟩ := g.lin.2
      by_contra hne
      have hu_ne : (u : F) ≠ 1 := by
        intro h1; apply hne; ext x; simp [hu, h1]
      apply hder (g.trans / (1 - (u : F)))
      change g.trans + g.lin.1 (g.trans / (1 - (u : F))) = g.trans / (1 - (u : F))
      rw [hu]
      have hsub : 1 - (u : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu_ne)
      apply mul_right_cancel₀ hsub
      simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hsub]
      ring
    · intro ha
      by_cases ht : a.trans = 0
      · have : a = 1 := by
          cases a with | mk tr ln =>
            simp at ht ha; subst ht ha; rfl
        rw [this]; exact (derangementSubgroup G F).one_mem
      · refine Subgroup.subset_closure fun x hx => ?_
        change a.trans + a.lin.1 x = x at hx
        rw [ha] at hx; simp at hx; exact ht hx
  have hidx : (derangementSubgroup G F).index = n - 1 := by
    let φ : G →* H := ⟨⟨fun a => a.lin, rfl⟩, fun _ _ => rfl⟩
    have hker : φ.ker = derangementSubgroup G F := by ext a; exact (hD a).symm
    have hsurj : Function.Surjective φ := fun h => ⟨⟨0, h⟩, rfl⟩
    have e : (G ⧸ derangementSubgroup G F) ≃* H :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    rw [Subgroup.index, Nat.card_congr e.toEquiv]
    have eH : H ≃ Fˣ :=
      { toFun := fun h => Classical.choose h.2
        invFun := fun u => ⟨{ toFun := fun x => (u : F) * x
                              invFun := fun x => (u⁻¹ : Fˣ) * x
                              left_inv := fun x => by simp [← mul_assoc]
                              right_inv := fun x => by simp [← mul_assoc]
                              map_add' := fun x y => mul_add _ _ _
                              map_smul' := fun c x => by simp; ring }, ⟨u, fun _ => rfl⟩⟩
        left_inv := by
          rintro ⟨f, hf⟩; ext x
          exact (Classical.choose_spec hf x).symm
        right_inv := by
          intro u; ext
          have h := Classical.choose_spec (⟨u, fun _ => rfl⟩ : ∃ v : Fˣ, ∀ x : F, (u : F) * x = (v : F) * x) 1
          simpa using h.symm }
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_units, hFcard]
  exact ⟨G, F, inferInstance, inferInstance, inferInstance, inferInstance, hFcard, htr, hfaith, hidx⟩

/-! ## Section 5: Corollary 1.3 (`c:stab`) -/

private lemma cor13_stab (G Ω : Type) [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (htr : MulAction.IsPretransitive G Ω) (hne_top : derangementSubgroup G Ω ≠ ⊤) (α : Ω) :
    let S := MulAction.stabilizer G α
    Nat.card S ≤ 2 * ({g : S | ∀ y : {x : Ω // x ≠ α}, g.1 • y.1 ≠ y.1} : Set S).ncard ∧
    derangementSubgroup S {x : Ω // x ≠ α} = ⊤ := by
  classical
  haveI : Nonempty Ω := ⟨α⟩
  intro S
  set N := derangementSubgroup G Ω
  obtain ⟨hnorm, htrN, hpartb, _, _⟩ := theorem11_basic G Ω htr
  let K : Subgroup S := N.subgroupOf S
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hne_top
    refine eq_top_iff.mpr fun g _ => ?_
    obtain ⟨⟨n, hnN⟩, hnx⟩ := MulAction.exists_smul_eq N α (g • α)
    have hs : n⁻¹ * g ∈ S := by
      change (n⁻¹ * g) • α = α
      rw [mul_smul, show g • α = n • α from hnx.symm, inv_smul_smul]
    have hmem : (⟨n⁻¹ * g, hs⟩ : S) ∈ K := by rw [htop]; exact Subgroup.mem_top _
    have hngN : n⁻¹ * g ∈ N := hmem
    have : g = n * (n⁻¹ * g) := by group
    rw [this]; exact N.mul_mem hnN hngN
  have hK_idx_ge2 : 2 ≤ K.index := by
    have hpos : 0 < K.index := Subgroup.index_ne_zero_of_finite |> Nat.pos_of_ne_zero
    have hne1 : K.index ≠ 1 := fun h1 => hK_ne_top (Subgroup.index_eq_one.mp h1)
    omega
  have hcard_K : 2 * Fintype.card K ≤ Fintype.card S := by
    have := K.card_mul_index
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    nlinarith
  have hsub_der : Finset.univ.filter (fun g : S => g ∉ K) ⊆
      Finset.univ.filter (fun g : S => ∀ y : {x : Ω // x ≠ α}, g.1 • y.1 ≠ y.1) := by
    intro g hg
    have hgN : g.1 ∉ N := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨y, hy⟩ hgy => ?_⟩
    have hge2 : 2 ≤ (Finset.univ.filter fun x : Ω => g.1 • x = x).card := by
      have hsub : ({α, y} : Finset Ω) ⊆ Finset.univ.filter fun x : Ω => g.1 • x = x := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl
        · exact g.2
        · exact hgy
      calc 2 = ({α, y} : Finset Ω).card := (Finset.card_pair hy.symm).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact hgN (hpartb g.1 (by
      rw [Set.ncard_eq_toFinset_card', show ({x : Ω | g.1 • x = x} : Set Ω).toFinset =
        Finset.univ.filter (fun x : Ω => g.1 • x = x) by ext x; simp]
      omega))
  have hcompl_card : Fintype.card S - Fintype.card K =
      (Finset.univ.filter fun g : S => g ∉ K).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (p := fun g : S => g ∈ K)
    have h1 : (Finset.univ.filter fun g : S => g ∈ K).card = Fintype.card K := by
      rw [← Fintype.card_subtype]
    rw [Finset.card_univ, h1] at h
    omega
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
      show ({g : S | ∀ y : {x : Ω // x ≠ α}, g.1 • y.1 ≠ y.1} : Set S).toFinset =
        Finset.univ.filter (fun g : S => ∀ y : {x : Ω // x ≠ α}, g.1 • y.1 ≠ y.1) by ext g; simp]
    have hle := Finset.card_le_card hsub_der
    omega
  · -- Complement of proper subgroup K generates S!
    refine eq_top_iff.mpr fun s _ => ?_
    by_cases hs : s ∈ K
    · obtain ⟨t, ht⟩ : ∃ t : S, t ∉ K := by
        by_contra hall; push Not at hall
        exact hK_ne_top (eq_top_iff.mpr fun x _ => hall x)
      have ht_der : t ∈ derangementSubgroup S {x : Ω // x ≠ α} :=
        Subgroup.subset_closure fun y hy =>
          (Finset.mem_filter.mp (hsub_der (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))).2 y (congrArg Subtype.val hy)
      have hts_not : t * s ∉ K := fun h => ht (by
        have : t = (t * s) * s⁻¹ := by group
        rw [this]; exact K.mul_mem h (K.inv_mem hs))
      have hts_der : t * s ∈ derangementSubgroup S {x : Ω // x ≠ α} :=
        Subgroup.subset_closure fun y hy =>
          (Finset.mem_filter.mp (hsub_der (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts_not⟩))).2 y (congrArg Subtype.val hy)
      have : s = t⁻¹ * (t * s) := by group
      rw [this]; exact (derangementSubgroup S {x : Ω // x ≠ α}).mul_mem
        ((derangementSubgroup S {x : Ω // x ≠ α}).inv_mem ht_der) hts_der
    · exact Subgroup.subset_closure fun y hy =>
        (Finset.mem_filter.mp (hsub_der (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))).2 y (congrArg Subtype.val hy)

/-! ## Section 6: Theorem 1.4 (`t:imprim`) -/

private lemma theorem14_imprim (G Ω : Type) [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    (himp : IsImprimitive G Ω) :
    ((derangementSubgroup G Ω).index + 1) ^ 2 ≤ Fintype.card Ω := by
  classical
  obtain ⟨htr, B, hB_gt1, hB_lt, hblk⟩ := himp
  haveI : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨α, hαB⟩ : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  set n := Fintype.card Ω
  set k := B.ncard
  set h := (derangementSubgroup G Ω).index
  have hk_lt_n : k < n := by simpa [n, Nat.card_eq_fintype_card] using hB_lt
  have hh_dvd_n : h ∣ n - 1 := cor1_index_dvd G Ω (by omega) htr
  have hinv : ∀ g : G, g • α = α → ∀ x ∈ B, g • x ∈ B := by
    intro g hgα x hxB
    rcases hblk g with heq | hdisj
    · rw [← heq]; exact ⟨x, hxB, rfl⟩
    · exfalso
      have hα_in : α ∈ (fun y => g • y) '' B := ⟨α, hαB, hgα⟩
      exact Set.disjoint_left.mp hdisj hα_in hαB
  have hh_dvd_k : h ∣ k - 1 := index_dvd_inv_subset htr α B hαB hinv
  -- Block system partitions Ω into blocks of equal size k, so k ∣ n!
  have hk_dvd_n : k ∣ n := by
    let blks : Set (Set Ω) := {C | ∃ g : G, C = (fun x => g • x) '' B}
    have hdisj_b : ∀ C1 ∈ blks, ∀ C2 ∈ blks, C1 = C2 ∨ Disjoint C1 C2 := by
      rintro _ ⟨g1, rfl⟩ _ ⟨g2, rfl⟩
      rcases hblk (g2⁻¹ * g1) with heq | hdisj
      · left
        have := congrArg (fun S => (fun x => g2 • x) '' S) heq
        simpa [Set.image_image, mul_smul] using this
      · right
        refine Set.disjoint_left.mpr fun z ⟨x1, hx1, hz1⟩ ⟨x2, hx2, hz2⟩ => ?_
        have hmem : (g2⁻¹ * g1) • x1 ∈ B := by
          have : g2 • ((g2⁻¹ * g1) • x1) = g2 • x2 := by simpa [mul_smul, hz1] using hz2.symm
          rw [smul_left_cancel g2 this]; exact hx2
        exact Set.disjoint_left.mp hdisj ⟨x1, hx1, rfl⟩ hmem
    have hcard_b : ∀ C ∈ blks, C.ncard = k := by
      rintro _ ⟨g, rfl⟩
      exact Set.ncard_image_of_injective B (MulAction.injective g)
    letI : Fintype blks := Fintype.ofFinite blks
    have hcov : (Finset.univ : Finset Ω) = Finset.univ.biUnion fun C : blks => C.1.toFinset := by
      ext y; simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Set.mem_toFinset]
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G α y
      exact ⟨⟨(fun x => g • x) '' B, g, rfl⟩, trivial, α, hαB, hg⟩
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset blks) : Set blks) (fun C : blks => C.1.toFinset) := by
      intro C1 _ C2 _ hne
      rcases hdisj_b C1.1 C1.2 C2.1 C2.2 with heq | hdisj
      · exact absurd (Subtype.ext heq) hne
      · change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        exact Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
    have hsum : n = (Fintype.card blks) * k := by
      change (Finset.univ : Finset Ω).card = _
      rw [hcov, Finset.card_biUnion hpw]
      have : ∀ C : blks, C.1.toFinset.card = k := fun C => by
        rw [← Set.ncard_eq_toFinset_card']; exact hcard_b C.1 C.2
      simp [this]
    exact ⟨Fintype.card blks, by rw [hsum, mul_comm]⟩
  obtain ⟨l, hl⟩ := hk_dvd_n
  have hl_gt1 : 1 < l := by nlinarith
  have hh_dvd_kl : h ∣ k * (l - 1) := by
    have hsub : n - 1 = k * (l - 1) + (k - 1) := by
      have : k * (l - 1) + k = k * l := by
        calc k * (l - 1) + k = k * ((l - 1) + 1) := by ring
          _ = k * l := by rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
      omega
    rw [hsub] at hh_dvd_n
    exact (Nat.dvd_add_left hh_dvd_k).mp hh_dvd_n
  have hcop : Nat.Coprime h k := by
    obtain ⟨t, ht⟩ := hh_dvd_k
    have h1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    rw [h1, ht]
    exact (Nat.coprime_mul_left_add_right t 1 h).symm |> fun _ => by
      simpa [add_comm] using Nat.coprime_add_mul_left_right 1 t h |>.symm
  have hh_dvd_l : h ∣ l - 1 := hcop.dvd_of_dvd_mul_left hh_dvd_kl
  have hle_k : h + 1 ≤ k := by have := Nat.le_of_dvd (by omega) hh_dvd_k; omega
  have hle_l : h + 1 ≤ l := by have := Nat.le_of_dvd (by omega) hh_dvd_l; omega
  calc (h + 1) ^ 2 = (h + 1) * (h + 1) := sq _
    _ ≤ k * l := Nat.mul_le_mul hle_k hle_l
    _ = n := hl.symm

private lemma theorem14_sharp (q : ℕ) (hq : IsPrimePow q) :
    ∃ (G Ω : Type) (_ : Group G) (_ : Finite G) (_ : Fintype Ω) (_ : MulAction G Ω),
      Fintype.card Ω = q ^ 2 ∧ IsImprimitive G Ω ∧ FaithfulSMul G Ω ∧
      (derangementSubgroup G Ω).index + 1 = q := by
  classical
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r (Nat.ne_of_gt hr), hpr]
  let V := Fin 2 → F
  have hVcard : Fintype.card V = q ^ 2 := by simp [V, hFcard]
  have hq2 : 2 ≤ q := by rw [← hpr]; exact Nat.le_self_pow (Nat.ne_of_gt hr) p |>.trans' hp.two_le
  let H : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {f | ∃ u : Fˣ, ∀ v : V, f v = (u : F) • v}
      mul_mem' := by rintro _ _ ⟨u1, h1⟩ ⟨u2, h2⟩; exact ⟨u1 * u2, fun v => by simp [h1, h2, mul_smul]⟩
      one_mem' := ⟨1, fun v => by simp⟩
      inv_mem' := by
        rintro f ⟨u, h⟩
        refine ⟨u⁻¹, fun v => ?_⟩
        have h1 := h (f.symm v)
        rw [LinearEquiv.apply_symm_apply] at h1
        have := congrArg (fun w => (u⁻¹ : Fˣ) • w) h1
        simp only [Units.smul_def, smul_smul, Units.inv_mul, one_smul] at this
        exact this.symm }
  haveI : Finite (V ≃ₗ[F] V) := Finite.of_injective (fun f : V ≃ₗ[F] V => (f : V → V)) DFunLike.coe_injective
  haveI : Finite H := inferInstance
  let G := AffineGroup F V H
  haveI : Finite G := Finite.of_equiv (V × H) ⟨fun q => ⟨q.1, q.2⟩, fun a => (a.trans, a.lin), fun _ => rfl, fun _ => rfl⟩
  haveI : (derangementSubgroup G V).Normal := derangementSubgroup_normal G V
  have htr : MulAction.IsPretransitive G V := ⟨fun x y => ⟨⟨y - x, 1⟩, by
    change (y - x) + (1 : V ≃ₗ[F] V) x = y; simp⟩⟩
  have hfaith : FaithfulSMul G V := ⟨fun {a b} h => by
    have h0 := h 0
    have h1 := h (fun i => if i = 0 then 1 else 0)
    change a.trans + a.lin.1 0 = b.trans + b.lin.1 0 at h0
    change a.trans + a.lin.1 _ = b.trans + b.lin.1 _ at h1
    simp only [map_zero, add_zero] at h0
    obtain ⟨ua, hua⟩ := a.lin.2
    obtain ⟨ub, hub⟩ := b.lin.2
    have hu_eq : (ua : F) = (ub : F) := by
      have h1' : a.trans + a.lin.1 (fun i => if i = 0 then 1 else 0) =
          a.trans + b.lin.1 (fun i => if i = 0 then 1 else 0) := by
        calc a.trans + a.lin.1 (fun i => if i = 0 then 1 else 0)
            = b.trans + b.lin.1 (fun i => if i = 0 then 1 else 0) := h1
          _ = a.trans + b.lin.1 (fun i => if i = 0 then 1 else 0) := by rw [h0]
      have hsub := congrFun (add_left_cancel h1') 0
      change (a.lin.1 (fun i => if i = 0 then 1 else 0)) 0 =
        (b.lin.1 (fun i => if i = 0 then 1 else 0)) 0 at hsub
      rw [hua, hub] at hsub
      change (ua : F) * 1 = (ub : F) * 1 at hsub
      simpa using hsub
    have hlin : a.lin = b.lin := by ext v; simp [hua, hub, hu_eq]
    cases a; cases b; simp_all⟩
  let B : Set V := {v | v 1 = 0}
  have hBcard : B.ncard = q := by
    let e : B ≃ F :=
      { toFun := fun v => v.1 0
        invFun := fun x => ⟨fun i => if i = 0 then x else 0, by simp [B]⟩
        left_inv := by
          rintro ⟨v, hv⟩; ext i; fin_cases i
          · simp
          · simpa [B] using hv.symm
        right_inv := fun x => by simp }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, hFcard]
  have himp : IsImprimitive G V := by
    refine ⟨htr, B, by omega, by rw [hBcard, Nat.card_eq_fintype_card, hVcard]; nlinarith, fun g => ?_⟩
    obtain ⟨u, hu⟩ := g.lin.2
    by_cases hv1 : g.trans 1 = 0
    · left; ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (g.trans + g.lin.1 x) 1 = 0
        rw [hu]
        change g.trans 1 + (u : F) * x 1 = 0
        simp [hv1, show x 1 = 0 from hx]
      · intro hy
        refine ⟨(u⁻¹ : Fˣ) • (y - g.trans), ?_, ?_⟩
        · change ((u⁻¹ : Fˣ) • (y - g.trans)) 1 = 0
          rw [Units.smul_def]
          change ((u⁻¹ : Fˣ) : F) * (y 1 - g.trans 1) = 0
          simp [hv1, show y 1 = 0 from hy]
        · change g.trans + g.lin.1 _ = y
          rw [hu]; simp [Units.smul_def, ← mul_smul]
    · right; refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
      obtain ⟨x, hx, rfl⟩ := hy1
      change (g.trans + g.lin.1 x) 1 = 0 at hy2
      rw [hu] at hy2
      change g.trans 1 + (u : F) * x 1 = 0 at hy2
      simp [show x 1 = 0 from hx] at hy2; exact hv1 hy2
  have hD : ∀ a : G, a ∈ derangementSubgroup G V ↔ a.lin = 1 := by
    intro a
    let T : Subgroup G :=
      { carrier := {g | g.lin = 1}
        mul_mem' := fun {x y} hx hy => by change x.lin * y.lin = 1; rw [hx, hy, mul_one]
        one_mem' := rfl
        inv_mem' := fun {x} hx => by change x.lin⁻¹ = 1; rw [hx, inv_one] }
    constructor
    · intro ha
      refine Subgroup.closure_induction (p := fun g _ => g ∈ T) ?_ T.one_mem
        (fun _ _ _ _ => T.mul_mem) (fun _ _ => T.inv_mem) ha
      intro g hder; change g.lin = 1; obtain ⟨u, hu⟩ := g.lin.2
      by_contra hne
      have hu_ne : (u : F) ≠ 1 := fun h1 => hne (by ext v; simp [hu, h1])
      apply hder ((1 - (u : F))⁻¹ • g.trans)
      change g.trans + g.lin.1 _ = _
      rw [hu, smul_smul]
      have hsub : 1 - (u : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu_ne)
      ext i
      change g.trans i + ((u : F) * (1 - (u : F))⁻¹) * g.trans i = (1 - (u : F))⁻¹ * g.trans i
      apply mul_right_cancel₀ hsub
      calc (g.trans i + (u : F) * (1 - (u : F))⁻¹ * g.trans i) * (1 - (u : F))
          = g.trans i * (1 - (u : F)) + (u : F) * g.trans i * ((1 - (u : F))⁻¹ * (1 - (u : F))) := by ring
        _ = g.trans i * (1 - (u : F)) + (u : F) * g.trans i := by rw [inv_mul_cancel₀ hsub, mul_one]
        _ = g.trans i := by ring
        _ = g.trans i * ((1 - (u : F))⁻¹ * (1 - (u : F))) := by rw [inv_mul_cancel₀ hsub, mul_one]
        _ = (1 - (u : F))⁻¹ * g.trans i * (1 - (u : F)) := by ring
    · intro ha
      by_cases ht : a.trans = 0
      · have : a = 1 := by
          cases a with | mk tr ln =>
            simp at ht ha; subst ht ha; rfl
        rw [this]; exact (derangementSubgroup G V).one_mem
      · refine Subgroup.subset_closure fun x hx => ?_
        change a.trans + a.lin.1 x = x at hx
        rw [ha] at hx; simp at hx; exact ht hx
  have hidx : (derangementSubgroup G V).index = q - 1 := by
    let φ : G →* H := ⟨⟨fun a => a.lin, rfl⟩, fun _ _ => rfl⟩
    have hker : φ.ker = derangementSubgroup G V := by ext a; exact (hD a).symm
    have hsurj : Function.Surjective φ := fun h => ⟨⟨0, h⟩, rfl⟩
    have e : (G ⧸ derangementSubgroup G V) ≃* H :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    rw [Subgroup.index, Nat.card_congr e.toEquiv]
    let eH : H ≃ Fˣ :=
      { toFun := fun h => Classical.choose h.2
        invFun := fun u => ⟨{ toFun := fun v => (u : F) • v
                              invFun := fun v => (u⁻¹ : Fˣ) • v
                              left_inv := fun v => by simp [Units.smul_def, ← mul_smul]
                              right_inv := fun v => by simp [Units.smul_def, ← mul_smul]
                              map_add' := fun v w => smul_add _ _ _
                              map_smul' := fun c v => by
                                change (u : F) • (c • v) = c • ((u : F) • v)
                                exact smul_comm (u : F) c v }, ⟨u, fun _ => rfl⟩⟩
        left_inv := by
          rintro ⟨f, hf⟩
          apply Subtype.ext; apply LinearEquiv.ext; intro v
          have hf' : ∃ u : Fˣ, ∀ w : V, f w = (u : F) • w := hf
          change ((Classical.choose hf' : Fˣ) : F) • v = f v
          exact (Classical.choose_spec hf' v).symm
        right_inv := by
          intro u; ext
          have h := congrFun (Classical.choose_spec (⟨u, fun _ => rfl⟩ :
            ∃ w : Fˣ, ∀ v : V, (u : F) • v = (w : F) • v) (fun _ => 1)) 0
          change ((u : F) * 1) = ((Classical.choose (⟨u, fun _ => rfl⟩ :
            ∃ w : Fˣ, ∀ v : V, (u : F) • v = (w : F) • v) : Fˣ) : F) * 1 at h
          rw [mul_one, mul_one] at h
          exact h.symm }
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card, show Fintype.card Fˣ = Fintype.card F - 1 by
      convert Fintype.card_units F, hFcard]
  exact ⟨G, V, inferInstance, inferInstance, inferInstance, inferInstance, hVcard, himp, hfaith, by omega⟩

/-! ## Section 7: Proposition 3.1 (`p:linear`) and Proposition 3.2 (`p:RH`) -/

private lemma prop31_linear (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] (H : Subgroup (V ≃ₗ[F] V)) :
    let G := AffineGroup F V H
    let D := derangementSubgroup G V
    let R := eigenvalueOneSubgroup F V H
    (∀ a : G, a ∈ D ↔ a.lin ∈ R) ∧
    D.index = R.index ∧
    (∀ (_ : D.Normal) (_ : R.Normal), Nonempty ((G ⧸ D) ≃* (H ⧸ R))) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Finite (V ≃ₗ[F] V) := Finite.of_injective (fun f : V ≃ₗ[F] V => (f : V → V)) DFunLike.coe_injective
  haveI : Fintype H := Fintype.ofFinite H
  haveI : Fintype (AffineGroup F V H) := Fintype.ofEquiv (V × H)
    ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.trans, a.lin), fun _ => rfl, fun _ => rfl⟩
  intro G D R
  have htr : MulAction.IsPretransitive G V := ⟨fun x y => ⟨⟨y - x, 1⟩, by
    change (y - x) + (1 : V ≃ₗ[F] V) x = y; simp⟩⟩
  have ⟨_, _, hpartb, _, _⟩ := theorem11_basic G V htr
  -- Every translation (v, 1) belongs to D
  have htrans_mem : ∀ v : V, (⟨v, 1⟩ : G) ∈ D := by
    intro v
    by_cases hv : v = 0
    · subst hv; exact D.one_mem
    · refine Subgroup.subset_closure fun x hx => ?_
      change v + (1 : V ≃ₗ[F] V) x = x at hx
      simp at hx; exact hv hx
  -- (0, h) ∈ D ↔ h ∈ R
  have hlin_in_D : ∀ h : H, h ∈ R → (⟨0, h⟩ : G) ∈ D := by
    intro h hh
    refine Subgroup.closure_induction (p := fun h' _ => (⟨0, h'⟩ : G) ∈ D) ?_ D.one_mem ?_ ?_ hh
    · rintro h' ⟨v, hv, hfix⟩
      have hge2 : 2 ≤ (Finset.univ.filter fun x : V => (⟨0, h'⟩ : G) • x = x).card := by
        have hsub : ({0, v} : Finset V) ⊆
            Finset.univ.filter fun x : V => (⟨0, h'⟩ : G) • x = x := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl
          · change 0 + h'.1 0 = 0; simp
          · change 0 + h'.1 x = x; simp [hfix]
        calc 2 = ({0, v} : Finset V).card := (Finset.card_pair hv.symm).symm
          _ ≤ _ := Finset.card_le_card hsub
      exact hpartb ⟨0, h'⟩ (by
        rw [Set.ncard_eq_toFinset_card', show ({x : V | (⟨0, h'⟩ : G) • x = x} : Set V).toFinset =
          Finset.univ.filter (fun x : V => (⟨0, h'⟩ : G) • x = x) by ext x; simp]
        omega)
    · intro a b _ _ ha hb
      have : (⟨0, a * b⟩ : G) = ⟨0, a⟩ * ⟨0, b⟩ := by
        change AffineGroup.mk 0 (a * b) = AffineGroup.mk (0 + a.1 0) (a * b); simp
      rw [this]; exact D.mul_mem ha hb
    · intro a _ ha
      have : (⟨0, a⁻¹⟩ : G) = (⟨0, a⟩ : G)⁻¹ := by
        change AffineGroup.mk 0 a⁻¹ = AffineGroup.mk (-(a⁻¹.1 0)) a⁻¹; simp
      rw [this]; exact D.inv_mem ha
  have hiff : ∀ a : G, a ∈ D ↔ a.lin ∈ R := by
    intro a
    constructor
    · intro ha
      let L : Subgroup G :=
        { carrier := {g : G | g.lin ∈ R}
          mul_mem' := fun {x y} hx hy => R.mul_mem hx hy
          one_mem' := R.one_mem
          inv_mem' := fun {x} hx => R.inv_mem hx }
      have hsub : D ≤ L := (Subgroup.closure_le L).mpr fun g hder => by
        change g.lin ∈ R
        by_contra hnotR
        have hinj : Function.Injective (fun x : V => g.lin.1 x - x) := by
          intro x y hxy
          have hsub0 : g.lin.1 (x - y) = x - y := by
            rw [map_sub]
            exact sub_eq_zero.mp (by
              have : (g.lin.1 x - x) - (g.lin.1 y - y) = 0 := sub_eq_zero.mpr hxy
              simpa [sub_sub_sub_comm] using this)
          by_contra hne
          exact hnotR (Subgroup.subset_closure ⟨x - y, sub_ne_zero.mpr hne, hsub0⟩)
        have hsurj : Function.Surjective (fun x : V => g.lin.1 x - x) :=
          Finite.surjective_of_injective hinj
        obtain ⟨x, hx⟩ := hsurj (-g.trans)
        apply hder x
        change g.trans + g.lin.1 x = x
        have : g.lin.1 x = x - g.trans := by
          dsimp only at hx
          calc g.lin.1 x = (g.lin.1 x - x) + x := by abel
            _ = -g.trans + x := by rw [hx]
            _ = x - g.trans := by abel
        rw [this]; abel
      exact hsub ha
    · intro hR
      have : a = ⟨a.trans, 1⟩ * ⟨0, a.lin⟩ := by
        cases a; change AffineGroup.mk _ _ = AffineGroup.mk (_ + 0) _; simp
      rw [this]; exact D.mul_mem (htrans_mem a.trans) (hlin_in_D a.lin hR)
  haveI : D.Normal := derangementSubgroup_normal G V
  haveI : R.Normal := by
    refine ⟨fun r hr h => ?_⟩
    refine Subgroup.closure_induction (p := fun a _ => h * a * h⁻¹ ∈ R) ?_ (by simp)
      (fun a b _ _ ha hb => by
        rw [show h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) by group]
        exact R.mul_mem ha hb)
      (fun a _ ha => by
        rw [show h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ by group]
        exact R.inv_mem ha) hr
    rintro a ⟨v, hv, hfv⟩
    exact Subgroup.subset_closure ⟨h.1 v, fun h0 => hv (h.1.injective (by simpa using h0)), by
      change h.1 (a.1 (h.1.symm (h.1 v))) = h.1 v
      simp [hfv]⟩
  let φ : G →* (H ⧸ R) := (QuotientGroup.mk' R).comp ⟨⟨fun a => a.lin, rfl⟩, fun _ _ => rfl⟩
  have hker : φ.ker = D := by
    ext a; simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact (hiff a).symm
  have hsurj : Function.Surjective φ := by
    intro q; induction q using QuotientGroup.induction_on with | H h =>
    exact ⟨⟨0, h⟩, rfl⟩
  have e : (G ⧸ D) ≃* (H ⧸ R) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact ⟨hiff, by rw [Subgroup.index, Subgroup.index]; exact Nat.card_congr e.toEquiv, fun _ _ => ⟨e⟩⟩

private lemma prop32_RH (F : Type) [Field F] [Finite F] (d : ℕ) (hd : 0 < d)
    (H : Subgroup ((Fin d → F) ≃ₗ[F] (Fin d → F))) :
    let V := Fin d → F
    let R := eigenvalueOneSubgroup F V H
    R.Normal ∧
    R.index ≤ Nat.card V - 1 ∧
    (∀ (h : H) (v : V), v ≠ 0 → h.1 v ∈ MulAction.orbit R v → h ∈ R) ∧
    (IsReducible F V H → (R.index + 1) ^ 2 ≤ Nat.card V) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  intro V R
  letI : MulAction H {v : V // v ≠ 0} :=
    { smul := fun h v => ⟨h.1 v.1, fun h0 => v.2 (h.1.injective (by simpa using h0))⟩
      one_smul := fun v => Subtype.ext rfl
      mul_smul := fun h1 h2 v => Subtype.ext rfl }
  have hReq : R = fixedPointGenerators H {v : V // v ≠ 0} := by
    ext h; constructor
    · intro hh
      exact Subgroup.closure_induction (fun g hg => Subgroup.subset_closure (by
        rcases hg with ⟨v, hv, hfv⟩; exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩))
        (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _) (fun _ _ => Subgroup.inv_mem _) hh
    · intro hh
      exact Subgroup.closure_induction (fun g hg => Subgroup.subset_closure (by
        rcases hg with ⟨⟨v, hv⟩, hfv⟩; exact ⟨v, hv, congrArg Subtype.val hfv⟩))
        (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _) (fun _ _ => Subgroup.inv_mem _) hh
  haveI : Finite (V ≃ₗ[F] V) := Finite.of_injective (fun f : V ≃ₗ[F] V => (f : V → V)) DFunLike.coe_injective
  haveI : Finite H := inferInstance
  have ⟨hnorm, hidx_orb, hiff⟩ := prop32_fixedPointGenerators H {v : V // v ≠ 0}
  rw [← hReq] at hnorm hidx_orb hiff
  let v0 : V := fun _ => 1
  have hv0 : v0 ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hd⟩)
  have hidx_le : R.index ≤ Nat.card V - 1 := by
    calc R.index ≤ (MulAction.orbit H (⟨v0, hv0⟩ : {v : V // v ≠ 0})).ncard :=
          hidx_orb ⟨v0, hv0⟩
      _ ≤ (Set.univ : Set {v : V // v ≠ 0}).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card {v : V // v ≠ 0} := Set.ncard_univ _
      _ = Nat.card V - 1 := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
            show Fintype.card {v : V // v = 0} = 1 from
              Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩]
  refine ⟨hnorm, hidx_le, fun h v hv horb => ?_, fun hred => ?_⟩
  · obtain ⟨⟨r, hr⟩, hrv⟩ := horb
    exact (hiff h ⟨v, hv⟩).mp ⟨⟨r, hr⟩, Subtype.ext hrv⟩
  · obtain ⟨W, hWne0, hWneT, hWinv⟩ := hred
    have ⟨_, hidx_eq, _⟩ := prop31_linear F V H
    rw [← hidx_eq]
    haveI : Fintype V := Fintype.ofFinite V
    haveI : Finite (AffineGroup F V H) := Finite.of_equiv (V × H)
      ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.trans, a.lin), fun _ => rfl, fun _ => rfl⟩
    have himp : IsImprimitive (AffineGroup F V H) V := by
      refine ⟨⟨fun x y => ⟨⟨y - x, 1⟩, by
        change (y - x) + (1 : V ≃ₗ[F] V) x = y; simp⟩⟩, (W : Set V), ?_, ?_, fun g => ?_⟩
      · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne0
        have hsub : ({0, w} : Set V) ⊆ (W : Set V) := by
          intro x hx; rcases hx with rfl | rfl; exact W.zero_mem; exact hwW
        have h2 : ({0, w} : Set V).ncard = 2 := by
          rw [Set.ncard_eq_toFinset_card']; simp [hw0.symm]
        have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
      · have hss : (W : Set V) ⊂ Set.univ := by
          refine Set.ssubset_univ_iff.mpr fun htop => hWneT ?_
          ext v; exact ⟨fun _ => trivial, fun _ => by change v ∈ (W : Set V); rw [htop]; trivial⟩
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
      · by_cases ht : g.trans ∈ W
        · left; ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            change g.trans + g.lin.1 x ∈ W
            exact W.add_mem ht (hWinv g.lin.1 g.lin.2 x hx)
          · intro hy
            have hinv_m : g.lin⁻¹.1 (y - g.trans) ∈ W :=
              hWinv g.lin⁻¹.1 g.lin⁻¹.2 _ (W.sub_mem hy ht)
            refine ⟨g.lin⁻¹.1 (y - g.trans), hinv_m, ?_⟩
            change g.trans + g.lin.1 (g.lin⁻¹.1 (y - g.trans)) = y
            simp
        · right; refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          obtain ⟨x, hx, rfl⟩ := hy1
          change g.trans + g.lin.1 x ∈ W at hy2
          have hlinx : g.lin.1 x ∈ W := hWinv g.lin.1 g.lin.2 x hx
          exact ht (by simpa using W.sub_mem hy2 hlinx)
    simpa [Nat.card_eq_fintype_card] using theorem14_imprim (AffineGroup F V H) V himp

/-! ## Section 8: Product construction, Lemma 4.1 (`lem:socle`), Lemma 4.2 (`lem:coprimecent`) -/

private lemma product_derangement_eq_top
    (G₁ Ω₁ G₂ Ω₂ : Type) [Group G₁] [Finite G₁] [Fintype Ω₁] [MulAction G₁ Ω₁]
    [Group G₂] [Finite G₂] [Fintype Ω₂] [MulAction G₂ Ω₂]
    (h1 : 1 < Fintype.card Ω₁) (htr1 : MulAction.IsPretransitive G₁ Ω₁)
    (h2 : 1 < Fintype.card Ω₂) (htr2 : MulAction.IsPretransitive G₂ Ω₂) :
    derangementSubgroup (G₁ × G₂) (Ω₁ × Ω₂) = ⊤ := by
  haveI : Nonempty Ω₁ := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Ω₂ := Fintype.card_pos_iff.mp (by omega)
  have ⟨_, htrD1, _, _, _⟩ := theorem11_basic G₁ Ω₁ htr1
  have ⟨_, htrD2, _, _, _⟩ := theorem11_basic G₂ Ω₂ htr2
  have hex_d1 : ∃ d1 : G₁, ∀ x : Ω₁, d1 • x ≠ x := by
    by_contra hno; push Not at hno
    have hD1_bot : derangementSubgroup G₁ Ω₁ = ⊥ :=
      Subgroup.closure_eq_bot_iff.mpr fun g hg => by
        exfalso; obtain ⟨x, hx⟩ := hno g; exact hg x hx
    obtain ⟨x, y, hxy⟩ : ∃ x y : Ω₁, x ≠ y := Fintype.exists_pair_of_one_lt_card h1
    obtain ⟨⟨d, hd⟩, hdy⟩ := MulAction.exists_smul_eq (derangementSubgroup G₁ Ω₁) x y
    rw [hD1_bot, Subgroup.mem_bot] at hd
    subst hd; exact hxy (by simpa using hdy)
  have hex_d2 : ∃ d2 : G₂, ∀ y : Ω₂, d2 • y ≠ y := by
    by_contra hno; push Not at hno
    have hD2_bot : derangementSubgroup G₂ Ω₂ = ⊥ :=
      Subgroup.closure_eq_bot_iff.mpr fun g hg => by
        exfalso; obtain ⟨y, hy⟩ := hno g; exact hg y hy
    obtain ⟨x, y, hxy⟩ : ∃ x y : Ω₂, x ≠ y := Fintype.exists_pair_of_one_lt_card h2
    obtain ⟨⟨d, hd⟩, hdy⟩ := MulAction.exists_smul_eq (derangementSubgroup G₂ Ω₂) x y
    rw [hD2_bot, Subgroup.mem_bot] at hd
    subst hd; exact hxy (by simpa using hdy)
  obtain ⟨d1, hd1⟩ := hex_d1
  obtain ⟨d2, hd2⟩ := hex_d2
  let D := derangementSubgroup (G₁ × G₂) (Ω₁ × Ω₂)
  refine eq_top_iff.mpr fun ⟨g1, g2⟩ _ => ?_
  have h1g2 : (d1, g2) ∈ D := Subgroup.subset_closure fun ⟨x, _⟩ h => hd1 x (congrArg Prod.fst h)
  have h11 : (d1, (1 : G₂)) ∈ D := Subgroup.subset_closure fun ⟨x, _⟩ h => hd1 x (congrArg Prod.fst h)
  have hg2 : ((1 : G₁), g2) ∈ D := by
    have : ((1 : G₁), g2) = (d1, 1)⁻¹ * (d1, g2) := by ext <;> simp
    rw [this]; exact D.mul_mem (D.inv_mem h11) h1g2
  have hg12 : (g1, d2) ∈ D := Subgroup.subset_closure fun ⟨_, y⟩ h => hd2 y (congrArg Prod.snd h)
  have h12 : ((1 : G₁), d2) ∈ D := Subgroup.subset_closure fun ⟨_, y⟩ h => hd2 y (congrArg Prod.snd h)
  have hg1 : (g1, (1 : G₂)) ∈ D := by
    have : (g1, (1 : G₂)) = (g1, d2) * (1, d2)⁻¹ := by ext <;> simp
    rw [this]; exact D.mul_mem hg12 (D.inv_mem h12)
  have : (g1, g2) = (g1, 1) * (1, g2) := by ext <;> simp
  rw [this]; exact D.mul_mem hg1 hg2

private lemma lemma41_socle (G Ω : Type) [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    (hprim : IsPrimitive G Ω) :
    socle G ≤ derangementSubgroup G Ω := by
  classical
  obtain ⟨htr, hcard, hnb⟩ := hprim
  haveI : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  let N := derangementSubgroup G Ω
  have ⟨hnormN, htrN, _, _, _⟩ := theorem11_basic G Ω htr
  let K : Subgroup G := MulAction.toPermHom G Ω |>.ker
  -- First show K ≤ N (if d is a derangement, d*k is also a derangement, so k = d⁻¹*(d*k) ∈ N)
  have hder_ex : ∃ d : G, ∀ x : Ω, d • x ≠ x := by
    by_contra hno; push Not at hno
    have hbot : N = ⊥ := Subgroup.closure_eq_bot_iff.mpr fun g hg => by
      exfalso; obtain ⟨x, hx⟩ := hno g; exact hg x hx
    obtain ⟨x, y, hxy⟩ : ∃ x y : Ω, x ≠ y :=
      Fintype.exists_pair_of_one_lt_card (by simpa [Nat.card_eq_fintype_card] using hcard)
    obtain ⟨⟨d, hd⟩, hdy⟩ := MulAction.exists_smul_eq N x y
    rw [hbot, Subgroup.mem_bot] at hd; subst hd; exact hxy (by simpa using hdy)
  obtain ⟨d0, hd0⟩ := hder_ex
  have hK_le : K ≤ N := by
    intro k hk
    have hdk : ∀ x : Ω, (d0 * k) • x ≠ x := fun x => by
      have hkx : k • x = x := by
        have := congrArg (fun f : Equiv.Perm Ω => f x) (MonoidHom.mem_ker.mp hk)
        exact this
      rw [mul_smul, hkx]; exact hd0 x
    have : k = d0⁻¹ * (d0 * k) := by group
    rw [this]; exact N.mul_mem (N.inv_mem (Subgroup.subset_closure hd0)) (Subgroup.subset_closure hdk)
  -- Any normal subgroup L not contained in K is transitive on Ω!
  have hnorm_trans : ∀ L : Subgroup G, L.Normal → ¬ L ≤ K → MulAction.IsPretransitive L Ω := by
    intro L hLnorm hLnotK
    obtain ⟨α⟩ := ‹Nonempty Ω›
    let B : Set Ω := MulAction.orbit L α
    have hB_blk : ∀ g : G, (fun x => g • x) '' B = B ∨ Disjoint ((fun x => g • x) '' B) B := by
      intro g
      by_cases hmem : g • α ∈ B
      · left; obtain ⟨⟨l0, hl0⟩, hl0x⟩ := hmem
        ext y; constructor
        · rintro ⟨_, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
          exact ⟨⟨(g * l * g⁻¹) * l0, L.mul_mem (hLnorm.conj_mem l hl g) hl0⟩, by
            change ((g * l * g⁻¹) * l0) • α = g • (l • α)
            rw [mul_smul, show l0 • α = g • α from hl0x]; simp [mul_smul]⟩
        · rintro ⟨⟨l, hl⟩, rfl⟩
          refine ⟨(g⁻¹ * (l * l0⁻¹) * g) • α, ⟨⟨g⁻¹ * (l * l0⁻¹) * g,
            hLnorm.conj_mem' _ (L.mul_mem hl (L.inv_mem hl0)) g⟩, rfl⟩, ?_⟩
          change g • ((g⁻¹ * (l * l0⁻¹) * g) • α) = l • α
          have : g • α = l0 • α := hl0x.symm
          simp [mul_smul, this]
      · right; refine Set.disjoint_left.mpr fun y ⟨_, ⟨⟨l1, hl1⟩, rfl⟩, hy1⟩ ⟨⟨l2, hl2⟩, hy2⟩ => ?_
        apply hmem
        refine ⟨⟨(g * l1⁻¹ * g⁻¹) * l2, L.mul_mem (hLnorm.conj_mem l1⁻¹ (L.inv_mem hl1) g) hl2⟩, ?_⟩
        change ((g * l1⁻¹ * g⁻¹) * l2) • α = g • α
        have : l2 • α = g • (l1 • α) := hy2.trans hy1.symm
        rw [mul_smul, this]
        simp [mul_smul]
    rcases hnb B hB_blk with hle1 | huniv
    · exfalso; apply hLnotK; intro l hl
      rw [MonoidHom.mem_ker]; ext β
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G α β
      have hsub : ({α, (g⁻¹ * l * g) • α} : Set Ω) ⊆ B := by
        intro x hx; rcases hx with rfl | rfl
        · exact MulAction.mem_orbit_self x
        · exact ⟨⟨g⁻¹ * l * g, hLnorm.conj_mem' l hl g⟩, rfl⟩
      have heq : (g⁻¹ * l * g) • α = α := by
        by_contra hne
        have h2 : ({α, (g⁻¹ * l * g) • α} : Set Ω).ncard = 2 := by
          rw [Set.ncard_eq_toFinset_card']; simp [Ne.symm hne]
        have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
      have := congrArg (g • ·) heq
      simpa [mul_smul, hg] using this
    · refine ⟨fun x y => ?_⟩
      have hx : x ∈ B := by rw [huniv]; trivial
      have hy : y ∈ B := by rw [huniv]; trivial
      obtain ⟨lx, hlx⟩ := hx
      obtain ⟨ly, hly⟩ := hy
      exact ⟨ly * lx⁻¹, by rw [mul_smul, ← show lx • α = x from hlx, inv_smul_smul, show ly • α = y from hly]⟩
  -- Every minimal normal subgroup M lies in N
  refine sSup_le fun M ⟨hMnorm, hMne, hMmin⟩ => ?_
  by_cases hMK : M ≤ K
  · exact hMK.trans hK_le
  · have hMN_eq : M ⊓ N = ⊥ ∨ M ⊓ N = M :=
      hMmin (M ⊓ N) (Subgroup.normal_inf_normal M N) inf_le_left
    rcases hMN_eq with hdisj | hsub
    · -- M and N commute! Since both are transitive, M is semiregular, so every m ≠ 1 is a derangement!
      have hcomm : ∀ m ∈ M, ∀ n ∈ N, m * n = n * m := by
        intro m hm n hn
        have hc : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ N :=
          ⟨by have := hMnorm.conj_mem m⁻¹ (M.inv_mem hm) n; simpa [mul_assoc] using M.mul_mem hm this,
           by have := hnormN.conj_mem n hn m; simpa [mul_assoc] using N.mul_mem this (N.inv_mem hn)⟩
        rw [hdisj, Subgroup.mem_bot] at hc
        calc m * n = (m * n * m⁻¹ * n⁻¹) * (n * m) := by group
          _ = n * m := by rw [hc, one_mul]
      have hM_le_N : M ≤ N := fun m hm => by
        by_cases h1 : m = 1
        · rw [h1]; exact N.one_mem
        · refine Subgroup.subset_closure fun x hx => ?_
          have hmK : m ∈ K := by
            rw [MonoidHom.mem_ker]; ext y
            obtain ⟨⟨n, hn⟩, hny⟩ := MulAction.exists_smul_eq N x y
            rw [← hny]
            change m • (n • x) = n • x
            rw [← mul_smul, hcomm m hm n hn, mul_smul, hx]
          exact h1 (Subgroup.mem_bot.mp (by rw [← hdisj]; exact ⟨hm, hK_le hmK⟩))
      exact hM_le_N
    · exact le_trans (le_of_eq hsub.symm) inf_le_right

private lemma lemma42_coprimecent (G Ω : Type) [Group G] [Finite G] [Finite Ω] [MulAction G Ω]
    (N : Subgroup G) (hNnorm : N.Normal) (σ : G) (p r : ℕ) (hp : p.Prime)
    (hcop : Nat.Coprime p (Nat.card N)) (hord : orderOf σ = p ^ r)
    (hsup : N ⊔ Subgroup.zpowers σ = ⊤) (α : Ω)
    (hcent : ∀ k : ℕ, σ ^ k ≠ 1 → ∀ x : G, x * σ ^ k = σ ^ k * x → x • α = α) :
    derangementSubgroup G Ω ≤ N := by
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G := Subgroup.zpowers σ
  have hP_card : Nat.card P = p ^ r := by rw [Nat.card_zpowers, hord]
  have hP_pgroup : IsPGroup p P := IsPGroup.of_card hP_card
  -- P is a Sylow p-subgroup of G!
  have hG_card : Nat.card G = Nat.card (G ⧸ N) * Nat.card N := by
    rw [mul_comm, ← Subgroup.index, Subgroup.card_mul_index]
  have hQ_dvd : Nat.card (G ⧸ N) ∣ p ^ r := by
    let φ : P →* G ⧸ N := (QuotientGroup.mk' N).comp P.subtype
    have hsurj : Function.Surjective φ := by
      intro q; induction q using QuotientGroup.induction_on with | H g =>
      have hmem : g ∈ N ⊔ P := by rw [hsup]; exact Subgroup.mem_top g
      have hprod : ∃ n ∈ N, ∃ t ∈ P, g = n * t := by
        let NP : Subgroup G :=
          { carrier := {x : G | ∃ n ∈ N, ∃ t ∈ P, x = n * t}
            one_mem' := ⟨1, N.one_mem, 1, P.one_mem, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨n1, hn1, t1, ht1, rfl⟩ ⟨n2, hn2, t2, ht2, rfl⟩
              refine ⟨n1 * (t1 * n2 * t1⁻¹), N.mul_mem hn1 (hNnorm.conj_mem n2 hn2 t1),
                t1 * t2, P.mul_mem ht1 ht2, by group⟩
            inv_mem' := by
              rintro _ ⟨n, hn, t, ht, rfl⟩
              exact ⟨t⁻¹ * n⁻¹ * t, hNnorm.conj_mem' n⁻¹ (N.inv_mem hn) t,
                t⁻¹, P.inv_mem ht, by group⟩ }
        have hle : N ⊔ P ≤ NP := sup_le
          (fun n hn => ⟨n, hn, 1, P.one_mem, by simp⟩)
          (fun t ht => ⟨1, N.one_mem, t, ht, by simp⟩)
        exact hle hmem
      obtain ⟨n, hn, t, ht, rfl⟩ := hprod
      exact ⟨⟨t, ht⟩, by
        change QuotientGroup.mk t = QuotientGroup.mk (n * t)
        rw [QuotientGroup.eq]
        have : t⁻¹ * (n * t) = t⁻¹ * n * t := by group
        rw [this]; exact hNnorm.conj_mem' n hn t⟩
    have hdvd := Subgroup.card_dvd_of_surjective φ hsurj
    rwa [hP_card] at hdvd
  have hP_sylow : ∀ Q : Subgroup G, IsPGroup p Q → ∃ y : G, ∀ q ∈ Q, y * q * y⁻¹ ∈ P := by
    intro Q hQ
    have hidx_cop : ¬ p ∣ P.index := by
      intro hdvd
      have hmul : p ^ r * P.index = Nat.card (G ⧸ N) * Nat.card N := by
        rw [← hP_card, Subgroup.card_mul_index, hG_card]
      obtain ⟨s, hsr, hs⟩ := (Nat.dvd_prime_pow hp).mp hQ_dvd
      have hcop_idx : Nat.Coprime p (Nat.card N) := hcop
      have hN_dvd : Nat.card N ∣ p ^ r * P.index := hmul ▸ dvd_mul_left _ _
      have hN_dvd_idx : Nat.card N ∣ P.index :=
        (hcop.pow_left r).symm.dvd_of_dvd_mul_left hN_dvd
      have hfac : p ^ r * P.index = p ^ s * Nat.card N := by rw [← hs, hmul]
      have hpr_dvd : p ^ r ∣ p ^ s * Nat.card N := hfac ▸ dvd_mul_right _ _
      have hpr_dvd_ps : p ^ r ∣ p ^ s :=
        (hcop.pow_left r).dvd_of_dvd_mul_right hpr_dvd
      have hrs : r ≤ s := (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos s) hpr_dvd_ps)
      have hseq : s = r := le_antisymm hsr hrs
      rw [hseq] at hfac
      have hidx_eq : P.index = Nat.card N := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r) hfac
      rw [hidx_eq] at hdvd
      exact (hp.coprime_iff_not_dvd.mp hcop) hdvd
    let S_P : Sylow p G := Sylow.ofCard P (by
      rw [hP_card]
      have hG := P.card_mul_index
      rw [hP_card] at hG
      rw [← hG, Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos r))
        (Subgroup.index_ne_zero_of_finite), Finsupp.add_apply,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hidx_cop, add_zero])
    obtain ⟨S_Q, hQS⟩ := hQ.exists_le_sylow
    obtain ⟨y, hy⟩ := MulAction.exists_smul_eq G S_Q S_P
    refine ⟨y, fun q hq => ?_⟩
    have hmem : y * q * y⁻¹ ∈ (y • S_Q : Sylow p G) := ⟨q, hQS hq, rfl⟩
    rw [hy] at hmem
    exact hmem
  -- Every derangement lies in N!
  refine (Subgroup.closure_le N).mpr fun g hder => ?_
  by_contra hgN
  have hord_pos : 0 < orderOf g := orderOf_pos g
  set m := (orderOf g) / p ^ ((orderOf g).factorization p)
  set i := (orderOf g).factorization p
  have hpi_dvd : p ^ i ∣ orderOf g := Nat.ordProj_dvd (orderOf g) p
  have hg_eq : p ^ i * m = orderOf g := by
    rw [mul_comm]; exact Nat.div_mul_cancel hpi_dvd
  have hcop_mp : Nat.Coprime m p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have : p ^ (i + 1) ∣ orderOf g := by
      rw [← hg_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ i) hdvd
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hord_pos)).mp this
    omega
  have hbez : Nat.Coprime m (p ^ i) := hcop_mp.pow_right i
  have hgcd := Nat.gcd_eq_gcd_ab m (p ^ i)
  rw [hbez.gcd_eq_one] at hgcd
  set a := Nat.gcdA m (p ^ i)
  set b := Nat.gcdB m (p ^ i)
  let h : G := (g ^ m) ^ a
  have hh_pow : h ^ (p ^ i) = 1 := by
    dsimp only [h]
    rw [← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast, ← pow_mul, mul_comm m, hg_eq,
      pow_orderOf_eq_one, one_zpow]
  have hh_ne1 : h ≠ 1 := by
    intro hh1
    have hg_pi_mem : (g ^ (p ^ i)) ^ b ∈ N := by
      have hq_ord : (QuotientGroup.mk g : G ⧸ N) ^ (p ^ r) = 1 := by
        letI : Fintype (G ⧸ N) := Fintype.ofFinite _
        have hpc := pow_card_eq_one (x := (QuotientGroup.mk g : G ⧸ N))
        have hdvd : Fintype.card (G ⧸ N) ∣ p ^ r := by rwa [← Nat.card_eq_fintype_card]
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, hpc, one_pow]
      have hqg_ord : orderOf (QuotientGroup.mk g : G ⧸ N) ∣ p ^ r :=
        orderOf_dvd_of_pow_eq_one hq_ord
      have hqg_dvd : orderOf (QuotientGroup.mk g : G ⧸ N) ∣ orderOf g :=
        orderOf_map_dvd (QuotientGroup.mk' N) g
      have hqg_dvd_pi : orderOf (QuotientGroup.mk g : G ⧸ N) ∣ p ^ i := by
        obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp hqg_ord
        rw [hs] at hqg_dvd ⊢
        exact Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hord_pos)).mp hqg_dvd)
      have hq_pi : (QuotientGroup.mk g : G ⧸ N) ^ (p ^ i) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hqg_dvd_pi
      rw [← QuotientGroup.eq_one_iff]
      change ((QuotientGroup.mk g : G ⧸ N) ^ (p ^ i)) ^ b = 1
      rw [hq_pi, one_zpow]
    have hg_decomp : g = (g ^ (p ^ i)) ^ b * h := by
      dsimp only [h]
      rw [← zpow_natCast g (p ^ i), ← zpow_natCast g m, ← zpow_mul, ← zpow_mul, ← zpow_add]
      have h1 : ((p ^ i : ℕ) : ℤ) * b + (m : ℤ) * a = 1 := by
        have hgcd' : (1 : ℤ) = (m : ℤ) * a + ((p ^ i : ℕ) : ℤ) * b := hgcd
        rw [add_comm]
        exact hgcd'.symm
      rw [h1, zpow_one]
    rw [hg_decomp, hh1, mul_one] at hgN
    exact hgN hg_pi_mem
  have hQ_pgroup : IsPGroup p (Subgroup.zpowers h) := by
    intro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := hx
    exact ⟨i, by
      ext; change (h ^ t) ^ (p ^ i) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm t, zpow_mul, zpow_natCast, hh_pow, one_zpow]⟩
  obtain ⟨y, hy⟩ := hP_sylow (Subgroup.zpowers h) hQ_pgroup
  have hyh_P : y * h * y⁻¹ ∈ P := hy h (Subgroup.mem_zpowers h)
  obtain ⟨t, ht⟩ := hyh_P
  let k : ℕ := (t % (p ^ r : ℤ)).toNat
  have hσk : σ ^ k = y * h * y⁻¹ := by
    rw [← ht]
    have hpr_pos : (0 : ℤ) < (p ^ r : ℤ) := by exact_mod_cast pow_pos hp.pos r
    have hk_eq : (k : ℤ) = t % (p ^ r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hpr_pos))
    have hmod_eq : σ ^ (t % (p ^ r : ℤ)) = σ ^ t := by
      rw [show (p ^ r : ℤ) = (orderOf σ : ℤ) by exact_mod_cast hord.symm, zpow_mod_orderOf]
    rw [← zpow_natCast, hk_eq, hmod_eq]
  have hσk_ne : σ ^ k ≠ 1 := by
    rw [hσk]; intro h1; apply hh_ne1
    have := congrArg (fun z => y⁻¹ * z * y) h1
    simpa [mul_assoc] using this
  have hgh_comm : g * h = h * g := by
    dsimp only [h]
    exact (Commute.zpow_right (Commute.pow_right (Commute.refl g) m) a).eq
  have hconj_comm : (y * g * y⁻¹) * σ ^ k = σ ^ k * (y * g * y⁻¹) := by
    rw [hσk]
    calc (y * g * y⁻¹) * (y * h * y⁻¹) = y * (g * h) * y⁻¹ := by group
      _ = y * (h * g) * y⁻¹ := by rw [hgh_comm]
      _ = (y * h * y⁻¹) * (y * g * y⁻¹) := by group
  have hfix : (y * g * y⁻¹) • α = α := hcent k hσk_ne (y * g * y⁻¹) hconj_comm
  apply hder (y⁻¹ • α)
  have := congrArg (y⁻¹ • ·) hfix
  simpa [mul_smul] using this

end OMA.P_arxiv_2004_01950_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01950_c2.main :=
  ⟨OMA.P_arxiv_2004_01950_c2.prop32_fixedPointGenerators,
   OMA.P_arxiv_2004_01950_c2.theorem11_basic,
   ⟨fun G Ω _ _ _ _ hc htr =>
      ⟨OMA.P_arxiv_2004_01950_c2.cor1_index_dvd G Ω hc htr,
       OMA.P_arxiv_2004_01950_c2.cor1_primePow_of_eq G Ω hc htr⟩,
    OMA.P_arxiv_2004_01950_c2.cor1_converse⟩,
   OMA.P_arxiv_2004_01950_c2.cor13_stab,
   ⟨OMA.P_arxiv_2004_01950_c2.theorem14_imprim,
    OMA.P_arxiv_2004_01950_c2.theorem14_sharp⟩,
   OMA.P_arxiv_2004_01950_c2.lemma21_coset,
   OMA.P_arxiv_2004_01950_c2.prop31_linear,
   OMA.P_arxiv_2004_01950_c2.prop32_RH,
   ⟨OMA.P_arxiv_2004_01950_c2.product_derangement_eq_top,
    OMA.P_arxiv_2004_01950_c2.lemma41_socle⟩,
   OMA.P_arxiv_2004_01950_c2.lemma42_coprimecent⟩
