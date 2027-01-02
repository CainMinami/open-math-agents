import OMAStatements.S_arxiv_1909_05456_c2

/-!
Self-contained Lean 4 proof of `OMA.S_arxiv_1909_05456_c2.main`, covering
Lemma 1.16 (both sentences), Lemma 1.17 (`eq:22`), Lemma 1.18 (`lemma:1`),
Lemma 1.14 (`lem:2orb`, separated with counterexamples), and the `H`-subgroup
part of Lemma 1.9 (`lem:rs`) from Potočnik and Spiga (arXiv:1909.05456).
-/

open scoped Classical
open OMA.S_arxiv_1909_05456_c2

namespace OMA.P_arxiv_1909_05456_c2

/-! ### Part 1 & 2: Lemma 1.16 (`lem:quofix`) -/

private lemma lem_quofix_1
    (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (htrans : MulAction.IsPretransitive G Ω)
    (P : Finpartition (Finset.univ : Finset Ω))
    (hinv : ∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts)
    (g : G) :
    ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
      ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
        P.parts.card := by
  by_cases hemp : IsEmpty Ω
  · have h0 : Fintype.card Ω = 0 := Fintype.card_eq_zero
    have hP0 : P.parts.card = 0 := by
      have : P.parts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB => by
        obtain ⟨x, _⟩ := P.nonempty_of_mem_parts hB
        exact hemp.false x
      simp [this]
    simp [h0, hP0]
  haveI : Nonempty Ω := not_isEmpty_iff.mp hemp
  obtain ⟨x0⟩ := ‹Nonempty Ω›
  have hcover : ∀ x : Ω, ∃ B ∈ P.parts, x ∈ B := fun x => by
    have : x ∈ P.parts.biUnion id := by
      rw [P.biUnion_parts]
      exact Finset.mem_univ x
    exact by simpa using Finset.mem_biUnion.mp this
  obtain ⟨B0, hB0_mem, hx0_mem⟩ := hcover x0
  let b := B0.card
  have hb_pos : 0 < b := (P.nonempty_of_mem_parts hB0_mem).card_pos
  have hcard_eq : ∀ B ∈ P.parts, B.card = b := by
    intro B hB
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨h, hh⟩ := htrans.exists_smul_eq x0 y
    have hmem_im : B0.image (fun z => h • z) ∈ P.parts := hinv h B0 hB0_mem
    have hy_im : y ∈ B0.image (fun z => h • z) :=
      Finset.mem_image.mpr ⟨x0, hx0_mem, hh⟩
    have heq : B0.image (fun z => h • z) = B := by
      by_contra hne
      have hd := P.disjoint hmem_im hB hne
      exact Finset.disjoint_left.mp hd hy_im hy
    rw [← heq, Finset.card_image_of_injective _ (MulAction.injective h)]
  have hcard_Ω : Fintype.card Ω = P.parts.card * b := by
    calc Fintype.card Ω = (Finset.univ : Finset Ω).card := rfl
      _ = (P.parts.biUnion id).card := by rw [P.biUnion_parts]
      _ = ∑ B ∈ P.parts, B.card := Finset.card_biUnion fun B1 h1 B2 h2 hne =>
          P.disjoint h1 h2 hne
      _ = ∑ _B ∈ P.parts, b := Finset.sum_congr rfl hcard_eq
      _ = P.parts.card * b := by simp
  have hP_pos : 0 < P.parts.card := Finset.card_pos.mpr ⟨B0, hB0_mem⟩
  let FixP := P.parts.filter fun B => B.image (fun x => g • x) = B
  let FixΩ := Finset.univ.filter fun x : Ω => g • x = x
  have hsub : FixΩ ⊆ FixP.biUnion id := by
    intro x hx
    have hgx : g • x = x := (Finset.mem_filter.mp hx).2
    obtain ⟨B, hB, hxB⟩ := hcover x
    have hBim : B.image (fun z => g • z) ∈ P.parts := hinv g B hB
    have hx_im : x ∈ B.image (fun z => g • z) := Finset.mem_image.mpr ⟨x, hxB, hgx⟩
    have hBeq : B.image (fun z => g • z) = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint hBim hB hne) hx_im hxB
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hBeq⟩, hxB⟩
  have hfix_le : FixΩ.card ≤ FixP.card * b := by
    calc FixΩ.card ≤ (FixP.biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ B ∈ FixP, B.card := Finset.card_biUnion_le
      _ = ∑ _B ∈ FixP, b := Finset.sum_congr rfl fun B hB =>
          hcard_eq B (Finset.mem_filter.mp hB).1
      _ = FixP.card * b := by simp
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast Fintype.card_pos
  have hP_posQ : (0 : ℚ) < (P.parts.card : ℚ) := by exact_mod_cast hP_pos
  rw [div_le_div_iff₀ hΩ_pos hP_posQ, hcard_Ω]
  have hleQ : (FixΩ.card : ℚ) ≤ (FixP.card : ℚ) * (b : ℚ) := by exact_mod_cast hfix_le
  push_cast
  calc (FixΩ.card : ℚ) * (P.parts.card : ℚ)
      ≤ ((FixP.card : ℚ) * (b : ℚ)) * (P.parts.card : ℚ) :=
        mul_le_mul_of_nonneg_right hleQ hP_posQ.le
    _ = (FixP.card : ℚ) * ((P.parts.card : ℚ) * (b : ℚ)) := by ring

private lemma lem_quofix_2
    (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (htrans : MulAction.IsPretransitive G Ω)
    (N : Subgroup G) [N.Normal] (g : G) :
    ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
      ((Finset.univ.filter (fun q : MulAction.orbitRel.Quotient N Ω =>
        quotAct N g q = q)).card : ℚ) /
        Fintype.card (MulAction.orbitRel.Quotient N Ω) := by
  let Q := MulAction.orbitRel.Quotient N Ω
  let mk : Ω → Q := Quotient.mk (MulAction.orbitRel N Ω)
  let partOf : Q → Finset Ω := fun q => Finset.univ.filter fun x : Ω => mk x = q
  have hpart_ne : ∀ q : Q, (partOf q).Nonempty := fun q => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hpart_inj : Function.Injective partOf := by
    intro q1 q2 heq
    obtain ⟨x, hx⟩ := hpart_ne q1
    have h1 : mk x = q1 := (Finset.mem_filter.mp hx).2
    have h2 : mk x = q2 := (Finset.mem_filter.mp (show x ∈ partOf q2 from heq ▸ hx)).2
    exact h1.symm.trans h2
  let P : Finpartition (Finset.univ : Finset Ω) :=
    { parts := Finset.univ.image partOf
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B1 hB1 B2 hB2 hne
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hB1 hB2
        rcases hB1 with ⟨q1, rfl⟩
        rcases hB2 with ⟨q2, rfl⟩
        change Disjoint (partOf q1) (partOf q2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : mk x = q1 := (Finset.mem_filter.mp hx1).2
        have h2 : mk x = q2 := (Finset.mem_filter.mp hx2).2
        exact hne (by rw [h1.symm.trans h2])
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨partOf (mk x), ⟨mk x, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      bot_notMem := by
        intro hmem
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨q, hq⟩
        obtain ⟨x, hx⟩ := hpart_ne q
        rw [show (⊥ : Finset Ω) = ∅ from rfl] at hq
        exact Finset.notMem_empty x (hq ▸ hx) }
  have hmk_smul : ∀ (h : G) (x : Ω), mk (h • x) = quotAct N h (mk x) := fun _ _ => rfl
  have him_eq : ∀ (h : G) (q : Q), (partOf q).image (fun x => h • x) = partOf (quotAct N h q) := by
    intro h q
    ext y
    simp only [Finset.mem_image, partOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl, rfl⟩; rfl
    · intro hy
      refine ⟨h⁻¹ • y, ?_, smul_inv_smul h y⟩
      have hcomp : quotAct N h (quotAct N h⁻¹ (mk y)) = mk y := by
        rw [← hmk_smul, ← hmk_smul, smul_inv_smul]
      have hcomp2 : quotAct N h⁻¹ (quotAct N h q) = q := by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change mk (h⁻¹ • (h • x)) = mk x
        rw [inv_smul_smul]
      calc mk (h⁻¹ • y) = quotAct N h⁻¹ (mk y) := rfl
        _ = quotAct N h⁻¹ (quotAct N h q) := by rw [hy]
        _ = q := hcomp2
  have hinv : ∀ h : G, ∀ B ∈ P.parts, B.image (fun x => h • x) ∈ P.parts := by
    intro h B hB
    simp only [P, Finset.mem_image, Finset.mem_univ, true_and] at hB ⊢
    rcases hB with ⟨q, rfl⟩
    exact ⟨quotAct N h q, (him_eq h q).symm⟩
  have h1 := lem_quofix_1 G Ω htrans P hinv g
  have hcardP : P.parts.card = Fintype.card Q := by
    simp only [P]
    rw [Finset.card_image_of_injective _ hpart_inj, Finset.card_univ]
  have hcardFix :
      (P.parts.filter fun B => B.image (fun x => g • x) = B).card =
      (Finset.univ.filter fun q : Q => quotAct N g q = q).card := by
    refine Finset.card_bij
      (fun B hB => (Finset.mem_image.mp (Finset.mem_filter.mp hB).1).choose) ?_ ?_ ?_
    · intro B hB
      have hspec : partOf (Finset.mem_image.mp (Finset.mem_filter.mp hB).1).choose = B :=
        (Finset.mem_image.mp (Finset.mem_filter.mp hB).1).choose_spec.2
      have hfix : B.image (fun x => g • x) = B := (Finset.mem_filter.mp hB).2
      rw [← hspec, him_eq] at hfix
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart_inj hfix⟩
    · intro B1 hB1 B2 hB2 heq
      have hs1 := (Finset.mem_image.mp (Finset.mem_filter.mp hB1).1).choose_spec.2
      have hs2 := (Finset.mem_image.mp (Finset.mem_filter.mp hB2).1).choose_spec.2
      rw [← hs1, ← hs2, heq]
    · intro q hq
      have hfix : quotAct N g q = q := (Finset.mem_filter.mp hq).2
      have hmem : partOf q ∈ P.parts.filter fun B => B.image (fun x => g • x) = B :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩,
          by rw [him_eq, hfix]⟩
      refine ⟨partOf q, hmem, ?_⟩
      exact hpart_inj (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1).choose_spec.2
  rw [hcardP, hcardFix] at h1
  exact h1

/-! ### Part 3: Lemma 1.17 (`eq:22`) -/

private lemma card_subOrb_mul_stab {X Ω : Type} [Group X] [Fintype X] [MulAction X Ω]
    (Y : Subgroup X) (ω : Ω) :
    (subOrb Y ω).card * (Finset.univ.filter fun y : Y => (y : X) • ω = ω).card =
      Fintype.card Y := by
  let stab := Finset.univ.filter fun y : Y => (y : X) • ω = ω
  have hmaps : ∀ y ∈ (Finset.univ : Finset Y), (y : X) • ω ∈ subOrb Y ω :=
    fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hfib : ∀ z ∈ subOrb Y ω,
      (Finset.univ.filter fun y : Y => (y : X) • ω = z).card = stab.card := by
    intro z hz
    obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.card_bij (fun y _ => y0⁻¹ * y) ?_ ?_ ?_
    · intro y hy
      have heq : (y : X) • ω = (y0 : X) • ω := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((y0 : X)⁻¹ * (y : X)) • ω = ω
      rw [mul_smul, heq, inv_smul_smul]
    · intro y1 _ y2 _ h; exact mul_left_cancel h
    · intro s hs
      have hsw : (s : X) • ω = ω := (Finset.mem_filter.mp hs).2
      refine ⟨y0 * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left y0 s⟩
      change ((y0 : X) * (s : X)) • ω = (y0 : X) • ω
      rw [mul_smul, hsw]
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma card_subConj_mul_cent {X : Type} [Group X] [Fintype X]
    (Y : Subgroup X) (x : X) :
    (subConjClass Y x).card * Fintype.card (centralizerIn Y x) = Fintype.card Y := by
  let cent := Finset.univ.filter fun y : Y => (y : X) * x * (y : X)⁻¹ = x
  have hcent_card : cent.card = Fintype.card (centralizerIn Y x) := by
    rw [Fintype.card_of_subtype cent]
    intro y
    simp only [cent, Finset.mem_filter, Finset.mem_univ, true_and, centralizerIn,
      Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      have h1 : (y : X) * x = x * (y : X) := by
        have := congrArg (· * (y : X)) h
        simpa [mul_assoc] using this
      exact h1.symm
    · intro h
      rw [← h, mul_inv_cancel_right]
  rw [← hcent_card]
  have hmaps : ∀ y ∈ (Finset.univ : Finset Y), (y : X) * x * (y : X)⁻¹ ∈ subConjClass Y x :=
    fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hfib : ∀ c ∈ subConjClass Y x,
      (Finset.univ.filter fun y : Y => (y : X) * x * (y : X)⁻¹ = c).card = cent.card := by
    intro c hc
    obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.card_bij (fun y _ => y0⁻¹ * y) ?_ ?_ ?_
    · intro y hy
      have heq : (y : X) * x * (y : X)⁻¹ = (y0 : X) * x * (y0 : X)⁻¹ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((y0 : X)⁻¹ * (y : X)) * x * ((y0 : X)⁻¹ * (y : X))⁻¹ = x
      calc ((y0 : X)⁻¹ * (y : X)) * x * ((y0 : X)⁻¹ * (y : X))⁻¹
          = (y0 : X)⁻¹ * ((y : X) * x * (y : X)⁻¹) * (y0 : X) := by group
        _ = (y0 : X)⁻¹ * ((y0 : X) * x * (y0 : X)⁻¹) * (y0 : X) := by rw [heq]
        _ = x := by group
    · intro y1 _ y2 _ h; exact mul_left_cancel h
    · intro s hs
      have hsc : (s : X) * x * (s : X)⁻¹ = x := (Finset.mem_filter.mp hs).2
      refine ⟨y0 * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left y0 s⟩
      change ((y0 : X) * (s : X)) * x * ((y0 : X) * (s : X))⁻¹ = (y0 : X) * x * (y0 : X)⁻¹
      calc ((y0 : X) * (s : X)) * x * ((y0 : X) * (s : X))⁻¹
          = (y0 : X) * ((s : X) * x * (s : X)⁻¹) * (y0 : X)⁻¹ := by group
        _ = (y0 : X) * x * (y0 : X)⁻¹ := by rw [hsc]
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma lem_eq22
    (X Ω : Type) [Group X] [Fintype X] [MulAction X Ω] [Fintype Ω]
    (Y : Subgroup X) [Y.Normal] (ω : Ω) (x : X) (hxω : x • ω = ω) :
    fprOn (subOrb Y ω) x =
      (((subConjClass Y x).filter (fun z => z • ω = ω)).card : ℚ) /
        ((subConjClass Y x).card : ℚ) ∧
    fprOn (subOrb Y ω) x =
      (((subConjClass Y x).filter (fun z => z • ω = ω)).card : ℚ) /
        ((centralizerIn Y x).index : ℚ) := by
  let E := Finset.univ.filter fun y : Y => ((y : X) * x * (y : X)⁻¹) • ω = ω
  let stab := Finset.univ.filter fun y : Y => (y : X) • ω = ω
  let fixOrb := (subOrb Y ω).filter fun z => x • z = z
  let fixConj := (subConjClass Y x).filter fun z => z • ω = ω
  have hE1 : E.card = fixOrb.card * stab.card := by
    have hmaps : ∀ y ∈ E, (y : X)⁻¹ • ω ∈ fixOrb := by
      intro y hy
      have hfix : ((y : X) * x * (y : X)⁻¹) • ω = ω := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y⁻¹, Finset.mem_univ _, rfl⟩, ?_⟩
      have h := congrArg ((y : X)⁻¹ • ·) hfix
      rw [mul_smul, mul_smul, inv_smul_smul] at h
      exact h
    have hfib : ∀ z ∈ fixOrb,
        (E.filter fun y : Y => (y : X)⁻¹ • ω = z).card = stab.card := by
      intro z hz
      obtain ⟨hzO, hzx⟩ := Finset.mem_filter.mp hz
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hzO
      refine Finset.card_bij (fun y _ => y * y0) ?_ ?_ ?_
      · intro y hy
        have heq : (y : X)⁻¹ • ω = (y0 : X) • ω := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((y : X) * (y0 : X)) • ω = ω
        rw [mul_smul, ← heq, smul_inv_smul]
      · intro y1 _ y2 _ h; exact mul_right_cancel h
      · intro s hs
        have hsw : (s : X) • ω = ω := (Finset.mem_filter.mp hs).2
        have hsw_inv : (s : X)⁻¹ • ω = ω :=
          (congrArg ((s : X)⁻¹ • ·) hsw).symm.trans (inv_smul_smul (s : X) ω)
        have hmem_eq : ((s * y0⁻¹ : Y) : X)⁻¹ • ω = (y0 : X) • ω := by
          change ((s : X) * (y0 : X)⁻¹)⁻¹ • ω = (y0 : X) • ω
          rw [mul_inv_rev, inv_inv, mul_smul, hsw_inv]
        have hmemE : s * y0⁻¹ ∈ E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          calc (((s * y0⁻¹ : Y) : X) * x * ((s * y0⁻¹ : Y) : X)⁻¹) • ω
              = ((s * y0⁻¹ : Y) : X) • x • (((s * y0⁻¹ : Y) : X)⁻¹ • ω) := by
                rw [mul_smul, mul_smul]
            _ = ((s * y0⁻¹ : Y) : X) • x • ((y0 : X) • ω) := by rw [hmem_eq]
            _ = ((s * y0⁻¹ : Y) : X) • ((y0 : X) • ω) := by rw [hzx]
            _ = ((s * y0⁻¹ : Y) : X) • (((s * y0⁻¹ : Y) : X)⁻¹ • ω) := by rw [hmem_eq]
            _ = ω := smul_inv_smul _ _
        exact ⟨s * y0⁻¹, Finset.mem_filter.mpr ⟨hmemE, hmem_eq⟩, inv_mul_cancel_right s y0⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hE2 : E.card = fixConj.card * Fintype.card (centralizerIn Y x) := by
    let cent := Finset.univ.filter fun y : Y => (y : X) * x * (y : X)⁻¹ = x
    have hcent_card : cent.card = Fintype.card (centralizerIn Y x) := by
      rw [Fintype.card_of_subtype cent]
      intro y
      simp only [cent, Finset.mem_filter, Finset.mem_univ, true_and, centralizerIn,
        Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      constructor
      · intro h
        have h1 : (y : X) * x = x * (y : X) := by
          have := congrArg (· * (y : X)) h; simpa [mul_assoc] using this
        exact h1.symm
      · intro h; rw [← h, mul_inv_cancel_right]
    rw [← hcent_card]
    have hmaps : ∀ y ∈ E, (y : X) * x * (y : X)⁻¹ ∈ fixConj := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hy).2⟩
    have hfib : ∀ c ∈ fixConj,
        (E.filter fun y : Y => (y : X) * x * (y : X)⁻¹ = c).card = cent.card := by
      intro c hc
      obtain ⟨hcC, hcw⟩ := Finset.mem_filter.mp hc
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hcC
      refine Finset.card_bij (fun y _ => y0⁻¹ * y) ?_ ?_ ?_
      · intro y hy
        have heq : (y : X) * x * (y : X)⁻¹ = (y0 : X) * x * (y0 : X)⁻¹ :=
          (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((y0 : X)⁻¹ * (y : X)) * x * ((y0 : X)⁻¹ * (y : X))⁻¹ = x
        calc ((y0 : X)⁻¹ * (y : X)) * x * ((y0 : X)⁻¹ * (y : X))⁻¹
            = (y0 : X)⁻¹ * ((y : X) * x * (y : X)⁻¹) * (y0 : X) := by group
          _ = (y0 : X)⁻¹ * ((y0 : X) * x * (y0 : X)⁻¹) * (y0 : X) := by rw [heq]
          _ = x := by group
      · intro y1 _ y2 _ h; exact mul_left_cancel h
      · intro s hs
        have hsc : (s : X) * x * (s : X)⁻¹ = x := (Finset.mem_filter.mp hs).2
        have hconj_eq : (((y0 * s : Y) : X) * x * ((y0 * s : Y) : X)⁻¹) =
            (y0 : X) * x * (y0 : X)⁻¹ := by
          change ((y0 : X) * (s : X)) * x * ((y0 : X) * (s : X))⁻¹ = (y0 : X) * x * (y0 : X)⁻¹
          calc ((y0 : X) * (s : X)) * x * ((y0 : X) * (s : X))⁻¹
              = (y0 : X) * ((s : X) * x * (s : X)⁻¹) * (y0 : X)⁻¹ := by group
            _ = (y0 : X) * x * (y0 : X)⁻¹ := by rw [hsc]
        have hmemE : y0 * s ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj_eq.symm ▸ hcw⟩
        exact ⟨y0 * s, Finset.mem_filter.mpr ⟨hmemE, hconj_eq⟩, inv_mul_cancel_left y0 s⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have horb := card_subOrb_mul_stab Y ω
  have hconj := card_subConj_mul_cent Y x
  have hidx : (centralizerIn Y x).index * Fintype.card (centralizerIn Y x) = Fintype.card Y := by
    have := Subgroup.index_mul_card (centralizerIn Y x)
    simpa [Nat.card_eq_fintype_card] using this
  have hY_pos : 0 < Fintype.card Y := Fintype.card_pos
  have hstab_pos : 0 < stab.card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ _⟩⟩
  have hcent_pos : 0 < Fintype.card (centralizerIn Y x) := Fintype.card_pos
  have hconj_eq_idx : (subConjClass Y x).card = (centralizerIn Y x).index := by
    exact Nat.eq_of_mul_eq_mul_right hcent_pos (hconj.trans hidx.symm)
  have h1 : fprOn (subOrb Y ω) x = (fixConj.card : ℚ) / ((subConjClass Y x).card : ℚ) := by
    unfold fprOn
    have horb_pos : (0 : ℚ) < ((subOrb Y ω).card : ℚ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨ω, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩)
    have hconj_pos : (0 : ℚ) < ((subConjClass Y x).card : ℚ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩)
    rw [div_eq_div_iff horb_pos.ne' hconj_pos.ne']
    have hE_eq : fixOrb.card * stab.card = fixConj.card * Fintype.card (centralizerIn Y x) :=
      hE1.symm.trans hE2
    have hmul : (fixOrb.card * (subConjClass Y x).card) * Fintype.card Y =
        (fixConj.card * (subOrb Y ω).card) * Fintype.card Y := by
      calc (fixOrb.card * (subConjClass Y x).card) * Fintype.card Y
          = fixOrb.card * (subConjClass Y x).card * (stab.card * (subOrb Y ω).card) := by
              rw [← horb]; ring
        _ = (fixOrb.card * stab.card) * (subConjClass Y x).card * (subOrb Y ω).card := by ring
        _ = (fixConj.card * Fintype.card (centralizerIn Y x)) *
              (subConjClass Y x).card * (subOrb Y ω).card := by rw [hE_eq]
        _ = fixConj.card * ((subConjClass Y x).card * Fintype.card (centralizerIn Y x)) *
              (subOrb Y ω).card := by ring
        _ = (fixConj.card * (subOrb Y ω).card) * Fintype.card Y := by rw [hconj]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right hY_pos hmul
  exact ⟨h1, by rw [h1, hconj_eq_idx]⟩

/-! ### Part 4: Lemma 1.18 (`lemma:1`) -/

private lemma lem_1_local
    (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
    (ω : Ω) (g : G) (X : Subgroup G) [X.Normal]
    (hgω : g • ω = ω)
    (hcomm : ∀ x ∈ X, (g * x * g⁻¹ * x⁻¹) • ω = ω → g * x * g⁻¹ * x⁻¹ = 1) :
    (subOrb X ω).filter (fun z => g • z = z) =
      Finset.univ.image (fun y : centralizerIn X g => (y.1 : G) • ω) ∧
    fprOn (subOrb X ω) g = (1 : ℚ) / ((centralizerIn X g).index : ℚ) := by
  let C := centralizerIn X g
  have hfix_eq : (subOrb X ω).filter (fun z => g • z = z) =
      Finset.univ.image (fun y : C => (y.1 : G) • ω) := by
    ext z
    simp only [Finset.mem_filter, subOrb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨x, hx⟩, rfl⟩, hgf⟩
      have hg_inv_f : g⁻¹ • (x • ω) = x • ω :=
        (by simpa [inv_smul_smul] using (congrArg (g⁻¹ • ·) hgf).symm)
      have hcω : (g * x⁻¹ * g⁻¹ * (x⁻¹)⁻¹) • ω = ω := by
        rw [inv_inv, mul_smul, mul_smul, mul_smul, hg_inv_f, inv_smul_smul, hgω]
      have hc1 : g * x⁻¹ * g⁻¹ * x = 1 := by
        have := hcomm x⁻¹ (X.inv_mem hx) (by simpa [inv_inv] using hcω)
        simpa [inv_inv] using this
      have hcg : g * x = x * g := by
        have h1 : g * x⁻¹ = x⁻¹ * g := by
          have := congrArg (· * (x⁻¹ * g)) hc1
          calc g * x⁻¹ = g * x⁻¹ * (g⁻¹ * (x * (x⁻¹ * g))) := by group
            _ = (g * x⁻¹ * g⁻¹ * x) * (x⁻¹ * g) := by group
            _ = 1 * (x⁻¹ * g) := by rw [hc1]
            _ = x⁻¹ * g := one_mul _
        have h2 := congrArg (fun a => x * a * x) h1
        calc g * x = x * (x⁻¹ * g) * x := by group
          _ = x * (g * x⁻¹) * x := by rw [← h1]
          _ = x * g := by group
      exact ⟨⟨⟨x, hx⟩, by
        simp only [C, centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
          Set.mem_singleton_iff, forall_eq]
        exact hcg⟩, rfl⟩
    · rintro ⟨⟨⟨x, hx⟩, hxc⟩, rfl⟩
      have hcg : g * x = x * g := by
        simp only [C, centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
          Set.mem_singleton_iff, forall_eq] at hxc
        exact hxc
      refine ⟨⟨⟨x, hx⟩, rfl⟩, ?_⟩
      show g • (x • ω) = x • ω
      rw [← mul_smul, hcg, mul_smul, hgω]
  have hstab_sub : ∀ x : X, (x : G) • ω = ω → x ∈ C := by
    intro x hxω
    have hx_inv : (x : G)⁻¹ • ω = ω :=
      by simpa [inv_smul_smul] using (congrArg ((x : G)⁻¹ • ·) hxω).symm
    have hg_inv : g⁻¹ • ω = ω :=
      by simpa [inv_smul_smul] using (congrArg (g⁻¹ • ·) hgω).symm
    have hcω : (g * (x : G) * g⁻¹ * (x : G)⁻¹) • ω = ω := by
      rw [mul_smul, mul_smul, mul_smul, hx_inv, hg_inv, hxω, hgω]
    have hc1 : g * (x : G) * g⁻¹ * (x : G)⁻¹ = 1 := hcomm x.1 x.2 hcω
    simp only [C, centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    have := congrArg (· * ((x : G) * g)) hc1
    calc g * (x : G) = (g * (x : G) * g⁻¹ * (x : G)⁻¹) * ((x : G) * g) := by group
      _ = 1 * ((x : G) * g) := by rw [hc1]
      _ = (x : G) * g := one_mul _
  have hcard_C_orb : (Finset.univ.image (fun y : C => (y.1 : G) • ω)).card *
      (Finset.univ.filter fun x : X => (x : G) • ω = ω).card = Fintype.card C := by
    let stab := Finset.univ.filter fun x : X => (x : G) • ω = ω
    let stabC := Finset.univ.filter fun y : C => (y.1 : G) • ω = ω
    have hstab_eq : stabC.card = stab.card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, hstab_sub x (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    rw [← hstab_eq]
    have hmaps : ∀ y ∈ (Finset.univ : Finset C), (y.1 : G) • ω ∈
        Finset.univ.image (fun y : C => (y.1 : G) • ω) :=
      fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
    have hfib : ∀ z ∈ Finset.univ.image (fun y : C => (y.1 : G) • ω),
        (Finset.univ.filter fun y : C => (y.1 : G) • ω = z).card = stabC.card := by
      intro z hz
      obtain ⟨y0, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.card_bij (fun y _ => y0⁻¹ * y) ?_ ?_ ?_
      · intro y hy
        have heq : (y.1 : G) • ω = (y0.1 : G) • ω := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((y0.1 : G)⁻¹ * (y.1 : G)) • ω = ω
        rw [mul_smul, heq, inv_smul_smul]
      · intro y1 _ y2 _ h; exact mul_left_cancel h
      · intro s hs
        have hsw : (s.1 : G) • ω = ω := (Finset.mem_filter.mp hs).2
        refine ⟨y0 * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left y0 s⟩
        change ((y0.1 : G) * (s.1 : G)) • ω = (y0.1 : G) • ω
        rw [mul_smul, hsw]
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have horb := card_subOrb_mul_stab X ω
  have hidx : C.index * Fintype.card C = Fintype.card X := by
    have := Subgroup.index_mul_card C
    simpa [Nat.card_eq_fintype_card] using this
  have hX_pos : 0 < Fintype.card X := Fintype.card_pos
  have horb_pos : (0 : ℚ) < ((subOrb X ω).card : ℚ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨ω, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩)
  have hidx_pos : (0 : ℚ) < (C.index : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hidx; exact hX_pos.ne' hidx.symm)
  refine ⟨hfix_eq, ?_⟩
  unfold fprOn
  rw [hfix_eq, div_eq_div_iff horb_pos.ne' hidx_pos.ne', one_mul]
  have hmul : ((Finset.univ.image (fun y : C => (y.1 : G) • ω)).card * C.index) *
      (Finset.univ.filter fun x : X => (x : G) • ω = ω).card =
      (subOrb X ω).card * (Finset.univ.filter fun x : X => (x : G) • ω = ω).card := by
    calc _ = ((Finset.univ.image (fun y : C => (y.1 : G) • ω)).card *
              (Finset.univ.filter fun x : X => (x : G) • ω = ω).card) * C.index := by ring
      _ = C.index * Fintype.card C := by rw [hcard_C_orb, mul_comm]
      _ = Fintype.card X := hidx
      _ = (subOrb X ω).card * (Finset.univ.filter fun x : X => (x : G) • ω = ω).card := horb.symm
  have hstab_pos : 0 < (Finset.univ.filter fun x : X => (x : G) • ω = ω).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ _⟩⟩
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hstab_pos hmul

private lemma lem_1_global
    (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
    [MulAction.IsPretransitive G Ω] (ω : Ω) (g : G) (X : Subgroup G) [X.Normal]
    (hgω : g • ω = ω)
    (hcomm : ∀ δ : Ω, g • δ = δ → ∀ x ∈ X, (g * x * g⁻¹ * x⁻¹) • δ = δ → g * x * g⁻¹ * x⁻¹ = 1) :
    fprOn (Finset.univ : Finset Ω) g ≤ (1 : ℚ) / ((centralizerIn X g).index : ℚ) := by
  let C := centralizerIn X g
  let orbSize := (subOrb X ω).card
  have horb_pos : 0 < orbSize :=
    Finset.card_pos.mpr ⟨ω, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  have hcard_eq : ∀ δ : Ω, (subOrb X δ).card = orbSize := by
    intro δ
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G ω δ
    refine (Finset.card_bij (fun z _ => h • z) ?_ ?_ ?_).symm
    · intro z hz
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨⟨h * x * h⁻¹, ‹X.Normal›.conj_mem x hx h⟩, Finset.mem_univ _, ?_⟩
      change (h * x * h⁻¹) • (h • ω) = h • (x • ω)
      rw [mul_smul, mul_smul, inv_smul_smul]
    · intro z1 _ z2 _ heq; exact MulAction.injective h heq
    · intro w hw
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨(h⁻¹ * x * h) • ω,
        Finset.mem_image.mpr ⟨⟨h⁻¹ * x * h, by
          have := ‹X.Normal›.conj_mem x hx h⁻¹; simpa using this⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [mul_smul, mul_smul, smul_inv_smul]
  have hidx_pos : 0 < C.index := by
    have hidx := Subgroup.index_mul_card C
    have hX : 0 < Nat.card X := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hidx; exact hX.ne' hidx.symm
  let FixΩ := Finset.univ.filter fun δ : Ω => g • δ = δ
  let orbSet := FixΩ.image (fun δ : Ω => subOrb X δ)
  have horb_mem_self : ∀ δ : Ω, δ ∈ subOrb X δ :=
    fun δ => Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
  have horb_eq_of_mem : ∀ δ1 δ2 : Ω, δ2 ∈ subOrb X δ1 → subOrb X δ2 = subOrb X δ1 := by
    intro δ1 δ2 hmem
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    ext z; simp only [subOrb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨⟨y * x, X.mul_mem hy hx⟩, by change (y * x) • δ1 = y • (x • δ1); rw [mul_smul]⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨⟨y * x⁻¹, X.mul_mem hy (X.inv_mem hx)⟩, by
        change (y * x⁻¹) • (x • δ1) = y • δ1; rw [mul_smul, inv_smul_smul]⟩
  have horb_disj : (orbSet : Set (Finset Ω)).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    obtain ⟨δ1, _, rfl⟩ := Finset.mem_image.mp hO1
    obtain ⟨δ2, _, rfl⟩ := Finset.mem_image.mp hO2
    change Disjoint (subOrb X δ1) (subOrb X δ2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((horb_eq_of_mem δ1 z hz1).symm.trans (horb_eq_of_mem δ2 z hz2))
  have hm_le : orbSet.card * orbSize ≤ Fintype.card Ω := by
    calc orbSet.card * orbSize = ∑ _O ∈ orbSet, orbSize := by simp
      _ = ∑ O ∈ orbSet, O.card := Finset.sum_congr rfl fun O hO => by
            obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hO; exact (hcard_eq δ).symm
      _ = (orbSet.biUnion id).card := (Finset.card_biUnion horb_disj).symm
      _ ≤ (Finset.univ : Finset Ω).card := Finset.card_le_univ _
      _ = Fintype.card Ω := rfl
  have hfix_sub : FixΩ ⊆ orbSet.biUnion (fun O => O.filter fun z => g • z = z) := by
    intro δ hδ
    exact Finset.mem_biUnion.mpr ⟨subOrb X δ, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩,
      Finset.mem_filter.mpr ⟨horb_mem_self δ, (Finset.mem_filter.mp hδ).2⟩⟩
  have hfix_bound : FixΩ.card * C.index ≤ orbSet.card * orbSize := by
    calc FixΩ.card * C.index
        ≤ (orbSet.biUnion (fun O => O.filter fun z => g • z = z)).card * C.index :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hfix_sub)
      _ ≤ (∑ O ∈ orbSet, (O.filter fun z => g • z = z).card) * C.index :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ O ∈ orbSet, (O.filter fun z => g • z = z).card * C.index := Finset.sum_mul ..
      _ = ∑ _O ∈ orbSet, orbSize := by
          refine Finset.sum_congr rfl fun O hO => ?_
          obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hO
          have hgδ : g • δ = δ := (Finset.mem_filter.mp hδ).2
          have hloc := (lem_1_local G Ω δ g X hgδ (hcomm δ hgδ)).2
          unfold fprOn at hloc
          have hO_pos : (0 : ℚ) < ((subOrb X δ).card : ℚ) := by
            rw [hcard_eq δ]; exact_mod_cast horb_pos
          have hI_pos : (0 : ℚ) < (C.index : ℚ) := by exact_mod_cast hidx_pos
          rw [div_eq_div_iff hO_pos.ne' hI_pos.ne', one_mul] at hloc
          have hnat : ((subOrb X δ).filter fun z => g • z = z).card * C.index =
              (subOrb X δ).card := by exact_mod_cast hloc
          rw [hnat, hcard_eq δ]
      _ = orbSet.card * orbSize := by simp
  have htot : FixΩ.card * C.index ≤ Fintype.card Ω := hfix_bound.trans hm_le
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
    haveI : Nonempty Ω := ⟨ω⟩
    exact_mod_cast Fintype.card_pos
  have hI_pos : (0 : ℚ) < (C.index : ℚ) := by exact_mod_cast hidx_pos
  unfold fprOn
  rw [Finset.card_univ, div_le_div_iff₀ hΩ_pos hI_pos, one_mul]
  exact_mod_cast htot

private lemma lem_1_semireg
    (G Ω : Type) [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω]
    [MulAction.IsPretransitive G Ω] (ω : Ω) (g : G) (X : Subgroup G) [X.Normal]
    (hgω : g • ω = ω)
    (hsemi : ∀ x ∈ X, ∀ δ : Ω, x • δ = δ → x = 1) :
    fprOn (Finset.univ : Finset Ω) g ≤ (1 : ℚ) / ((centralizerIn X g).index : ℚ) :=
  lem_1_global G Ω ω g X hgω fun δ _ x hx hfix =>
    hsemi (g * x * g⁻¹ * x⁻¹)
      (X.mul_mem (‹X.Normal›.conj_mem x hx g) (X.inv_mem hx)) δ hfix

/-! ### Part 5: Lemma 1.14 (`lem:2orb`) + counterexamples -/

private lemma lem_2orb
    (V N : Type) [Fintype V] [Nonempty V] [CommGroup N] [Fintype N]
    [MulAction N V] (Γ : SimpleGraph V) (k : ℕ)
    (hconn : Γ.Connected)
    (hreg : ∀ v : V, Γ.degree v = k)
    (haut : ∀ n : N, ∀ u v : V, Γ.Adj (n • u) (n • v) ↔ Γ.Adj u v)
    (hfaith : ∀ n : N, (∀ v : V, n • v = v) → n = 1)
    (v : V) :
    (MulAction.IsPretransitive N V →
      (∀ n : N, n • v = v → n = 1) ∧
      Fintype.card V = Fintype.card N ∧
      ∃ S : Finset N, S.card ≤ k ∧ Subgroup.closure (S : Set N) = ⊤) ∧
    ((∃ u : V, (¬ ∃ n : N, n • v = u) ∧
        (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) ∧
        (∀ n₁ n₂ : N, ¬ Γ.Adj (n₁ • v) (n₂ • v)) ∧
        (∀ n₁ n₂ : N, ¬ Γ.Adj (n₁ • u) (n₂ • u))) →
      ((∃ n : N, n ≠ 1 ∧ n • v = v) ∧
        ∃ u u' : V, u ≠ u' ∧ Γ.neighborSet u = Γ.neighborSet u') ∨
      ((∀ n : N, n • v = v → n = 1) ∧
        Fintype.card V = 2 * Fintype.card N ∧
        ∃ S : Finset N, S.card ≤ 2 * k - 2 ∧ Subgroup.closure (S : Set N) = ⊤)) ∧
    ((∃ u : V, (¬ ∃ n : N, n • v = u) ∧
        (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) ∧
        (∀ n : N, n • v = v → n = 1) ∧
        (∀ n : N, n • u = u → n = 1)) →
      Fintype.card V = 2 * Fintype.card N ∧
      ∃ S : Finset N, S.card ≤ 2 * k - 2 ∧ Subgroup.closure (S : Set N) = ⊤) := by
  have hstab_smul : ∀ (n m : N) (w : V), n • (m • w) = m • w ↔ n • w = w := fun n m w => by
    constructor
    · intro h
      have h1 : m • (n • w) = m • w := by rw [← mul_smul, mul_comm, mul_smul, h]
      exact MulAction.injective m h1
    · intro h; rw [← mul_smul, mul_comm, mul_smul, h]
  have hcard_orb_free : ∀ w : V, (∀ n : N, n • w = w → n = 1) →
      (subOrb (⊤ : Subgroup N) w).card = Fintype.card N := by
    intro w hfree
    have hinj : Function.Injective (fun n : N => n • w) := fun n1 n2 heq => by
      have h1 : (n1⁻¹ * n2) • w = w := by
        rw [mul_smul, show n2 • w = n1 • w from heq.symm, inv_smul_smul]
      exact inv_mul_eq_one.mp (hfree _ h1)
    have hbij : (subOrb (⊤ : Subgroup N) w).card = (Finset.univ.image fun n : N => n • w).card := by
      congr 1; ext z; simp [subOrb]
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  -- Helper for 2-orbit semiregular case.
  have hwalk_gen2 : ∀ (u0 : V) (T : Finset N),
      (∀ n : N, n • v = v → n = 1) →
      (¬ ∃ n : N, n • v = u0) →
      (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u0 = w)) →
      (∀ a b : N, Γ.Adj (a • v) (b • v) → a⁻¹ * b ∈ Subgroup.closure (T : Set N)) →
      (∀ a b : N, Γ.Adj (a • v) (b • u0) → a⁻¹ * b ∈ Subgroup.closure (T : Set N)) →
      (∀ a b : N, Γ.Adj (a • u0) (b • u0) → a⁻¹ * b ∈ Subgroup.closure (T : Set N)) →
      Subgroup.closure (T : Set N) = ⊤ := by
    intro u0 T hfv hdisj h2orb hvv hvu huu
    let H := Subgroup.closure (T : Set N)
    let label : V → N → Prop := fun w n => w = n • v ∨ w = n • u0
    have hstep : ∀ x y : V, Γ.Adj x y → ∀ a : N, label x a →
        ∃ b : N, label y b ∧ a⁻¹ * b ∈ H := by
      intro x y hxy a ha
      rcases h2orb y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨b, Or.inl rfl, ?_⟩
        rcases ha with rfl | rfl
        · exact hvv a b hxy
        · have h1 := hvu b a hxy.symm
          simpa [mul_inv_rev] using H.inv_mem h1
      · refine ⟨b, Or.inr rfl, ?_⟩
        rcases ha with rfl | rfl
        · exact hvu a b hxy
        · exact huu a b hxy
    have hwalk : ∀ {x y : V}, Γ.Walk x y → ∀ a : N, label x a →
        ∃ b : N, label y b ∧ a⁻¹ * b ∈ H := by
      intro x y p
      induction p with
      | nil => intro a ha; exact ⟨a, ha, by simpa using H.one_mem⟩
      | @cons x y z hxy _ ih =>
        intro a ha
        obtain ⟨b, hb, hab⟩ := hstep x y hxy a ha
        obtain ⟨c, hc, hbc⟩ := ih b hb
        refine ⟨c, hc, ?_⟩
        rw [show a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) by group]
        exact H.mul_mem hab hbc
    refine eq_top_iff.mpr fun n _ => ?_
    obtain ⟨p⟩ := hconn v (n • v)
    obtain ⟨b, hb, h1b⟩ := hwalk p 1 (Or.inl (one_smul _ _).symm)
    rw [inv_one, one_mul] at h1b
    rcases hb with hb1 | hb2
    · have : n = b := by
        have h1 : (n⁻¹ * b) • v = v := by
          rw [mul_smul, show b • v = n • v from hb1.symm, inv_smul_smul]
        exact inv_mul_eq_one.mp (hfv _ h1)
      rw [this]; exact h1b
    · exfalso
      apply hdisj
      refine ⟨b⁻¹ * n, ?_⟩
      rw [mul_smul, hb2, inv_smul_smul]
  -- Helper to extract an edge between v^N and u^N.
  have hcross_edge : ∀ u : V, (¬ ∃ n : N, n • v = u) →
      (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) →
      ∃ w0 : V, (∃ n : N, n • u = w0) ∧ Γ.Adj v w0 := by
    intro u hdisj h2orb
    have hwalk_cross : ∀ {x y : V}, Γ.Walk x y →
        (∃ n : N, n • v = x) → (¬ ∃ n : N, n • v = y) →
        ∃ a b : V, (∃ n : N, n • v = a) ∧ (¬ ∃ n : N, n • v = b) ∧ Γ.Adj a b := by
      intro x y p
      induction p with
      | nil => intro hx hnx; exact absurd hx hnx
      | @cons x y z hxy _ ih =>
        intro hx hnz
        by_cases hy : ∃ n : N, n • v = y
        · exact ih hy hnz
        · exact ⟨x, y, hx, hy, hxy⟩
    obtain ⟨p⟩ := hconn v u
    obtain ⟨a, b, ⟨na, rfl⟩, hnb, hab⟩ := hwalk_cross p ⟨1, one_smul _ _⟩ hdisj
    rcases h2orb b with hb | ⟨nb, rfl⟩
    · exact absurd hb hnb
    · refine ⟨(na⁻¹ * nb) • u, ⟨na⁻¹ * nb, rfl⟩, ?_⟩
      have := (haut na⁻¹ (na • v) (nb • u)).mpr hab
      simpa [inv_smul_smul, mul_smul] using this
  -- Helper for semiregular 2-orbit case (used in both parts 2 and 3).
  have h2semi : ∀ u : V, (¬ ∃ n : N, n • v = u) →
      (∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u = w)) →
      (∀ n : N, n • v = v → n = 1) →
      (∀ n : N, n • u = u → n = 1) →
      Fintype.card V = 2 * Fintype.card N ∧
      ∃ S : Finset N, S.card ≤ 2 * k - 2 ∧ Subgroup.closure (S : Set N) = ⊤ := by
    intro u hdisj h2orb hfv hfu
    obtain ⟨w0, ⟨nw, rfl⟩, hvw0⟩ := hcross_edge u hdisj h2orb
    let u0 := nw • u
    have hdisj0 : ¬ ∃ n : N, n • v = u0 := fun ⟨n, hn⟩ =>
      hdisj ⟨nw⁻¹ * n, by rw [mul_smul, hn, inv_smul_smul]⟩
    have h2orb0 : ∀ w : V, (∃ n : N, n • v = w) ∨ (∃ n : N, n • u0 = w) := fun w => by
      rcases h2orb w with hv | ⟨n, rfl⟩
      · exact Or.inl hv
      · exact Or.inr ⟨n * nw⁻¹, by change (n * nw⁻¹) • (nw • u) = n • u; rw [mul_smul, inv_smul_smul]⟩
    have hfu0 : ∀ n : N, n • u0 = u0 → n = 1 := fun n hn =>
      hfu n ((hstab_smul n nw u).mp hn)
    have hcard_V : Fintype.card V = 2 * Fintype.card N := by
      let Ov := subOrb (⊤ : Subgroup N) v
      let Ou := subOrb (⊤ : Subgroup N) u0
      have hd : Disjoint Ov Ou := by
        rw [Finset.disjoint_left]
        intro w hwv hwu
        obtain ⟨⟨nv, _⟩, _, rfl⟩ := Finset.mem_image.mp hwv
        obtain ⟨⟨nu, _⟩, _, heq⟩ := Finset.mem_image.mp hwu
        exact hdisj0 ⟨nu⁻¹ * nv, by rw [mul_smul, ← heq, inv_smul_smul]⟩
      have hu : Ov ∪ Ou = Finset.univ := by
        ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Ov, Ou, subOrb,
          Finset.mem_image, true_and]
        rcases h2orb0 w with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inl ⟨⟨n, trivial⟩, rfl⟩
        · exact Or.inr ⟨⟨n, trivial⟩, rfl⟩
      have hcv : Ov.card = Fintype.card N := hcard_orb_free v hfv
      have hcu : Ou.card = Fintype.card N := hcard_orb_free u0 hfu0
      calc Fintype.card V = (Ov ∪ Ou).card := by rw [hu]; rfl
        _ = Ov.card + Ou.card := Finset.card_union_of_disjoint hd
        _ = 2 * Fintype.card N := by rw [hcv, hcu]; ring
    let L : Finset N := Finset.univ.filter fun n => Γ.Adj v (n • v)
    let R : Finset N := Finset.univ.filter fun n => Γ.Adj u0 (n • u0)
    let S : Finset N := Finset.univ.filter fun n => Γ.Adj v (n • u0)
    have h1S : (1 : N) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hvw0⟩
    have hdeg_v : L.card + S.card = k := by
      have hinj_v : Function.Injective (fun n : N => n • v) := fun n1 n2 h =>
        inv_mul_eq_one.mp (hfv _ (by
          rw [mul_smul, show n2 • v = n1 • v from h.symm, inv_smul_smul]))
      have hinj_u : Function.Injective (fun n : N => n • u0) := fun n1 n2 h =>
        inv_mul_eq_one.mp (hfu0 _ (by
          rw [mul_smul, show n2 • u0 = n1 • u0 from h.symm, inv_smul_smul]))
      have hd : Disjoint (L.image fun n => n • v) (S.image fun n => n • u0) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        obtain ⟨nv, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨nu, _, heq⟩ := Finset.mem_image.mp h2
        exact hdisj0 ⟨nu⁻¹ * nv, by rw [mul_smul, ← heq, inv_smul_smul]⟩
      have heq_nb : (L.image fun n => n • v) ∪ (S.image fun n => n • u0) = Γ.neighborFinset v := by
        ext w; simp only [Finset.mem_union, Finset.mem_image, L, S, Finset.mem_filter,
          Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> exact hn
        · intro hadj
          rcases h2orb0 w with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · exact Or.inl ⟨n, hadj, rfl⟩
          · exact Or.inr ⟨n, hadj, rfl⟩
      rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree, ← heq_nb,
        Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj_v,
        Finset.card_image_of_injective _ hinj_u]
    have hdeg_u : R.card + S.card = k := by
      let Sinv : Finset N := Finset.univ.filter fun n => Γ.Adj u0 (n • v)
      have hcard_Sinv : Sinv.card = S.card := by
        refine Finset.card_bij (fun n _ => n⁻¹) ?_ ?_ ?_
        · intro n hn
          have hadj : Γ.Adj u0 (n • v) := (Finset.mem_filter.mp hn).2
          have := (haut n⁻¹ u0 (n • v)).mpr hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inv_smul_smul] using this.symm⟩
        · intro n1 _ n2 _ h; exact inv_injective h
        · intro s hs
          have hadj : Γ.Adj v (s • u0) := (Finset.mem_filter.mp hs).2
          have := (haut s⁻¹ v (s • u0)).mpr hadj
          exact ⟨s⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inv_smul_smul] using this.symm⟩,
            inv_inv s⟩
      have hinj_v : Function.Injective (fun n : N => n • v) := fun n1 n2 h =>
        inv_mul_eq_one.mp (hfv _ (by
          rw [mul_smul, show n2 • v = n1 • v from h.symm, inv_smul_smul]))
      have hinj_u : Function.Injective (fun n : N => n • u0) := fun n1 n2 h =>
        inv_mul_eq_one.mp (hfu0 _ (by
          rw [mul_smul, show n2 • u0 = n1 • u0 from h.symm, inv_smul_smul]))
      have hd : Disjoint (R.image fun n => n • u0) (Sinv.image fun n => n • v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        obtain ⟨nu, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨nv, _, heq⟩ := Finset.mem_image.mp h2
        exact hdisj0 ⟨nu⁻¹ * nv, by rw [mul_smul, heq, inv_smul_smul]⟩
      have heq_nb : (R.image fun n => n • u0) ∪ (Sinv.image fun n => n • v) = Γ.neighborFinset u0 := by
        ext w; simp only [Finset.mem_union, Finset.mem_image, R, Sinv, Finset.mem_filter,
          Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> exact hn
        · intro hadj
          rcases h2orb0 w with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · exact Or.inr ⟨n, hadj, rfl⟩
          · exact Or.inl ⟨n, hadj, rfl⟩
      rw [← hcard_Sinv, ← hreg u0, ← SimpleGraph.card_neighborFinset_eq_degree, ← heq_nb,
        Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj_u,
        Finset.card_image_of_injective _ hinj_v]
    let T : Finset N := L ∪ R ∪ S.erase 1
    have hT_card : T.card ≤ 2 * k - 2 := by
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨1, h1S⟩
      calc T.card ≤ (L ∪ R).card + (S.erase 1).card := Finset.card_union_le _ _
        _ ≤ L.card + R.card + (S.erase 1).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = L.card + R.card + (S.card - 1) := by rw [Finset.card_erase_of_mem h1S]
        _ ≤ 2 * k - 2 := by omega
    have hgen : Subgroup.closure (T : Set N) = ⊤ :=
      hwalk_gen2 u0 T hfv hdisj0 h2orb0
        (fun a b hab => by
          have hmem : a⁻¹ * b ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (haut a⁻¹ (a • v) (b • v)).mpr hab
            simpa [inv_smul_smul, mul_smul] using this⟩
          exact Subgroup.subset_closure (by simp [T, hmem]))
        (fun a b hab => by
          have hmem : a⁻¹ * b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (haut a⁻¹ (a • v) (b • u0)).mpr hab
            simpa [inv_smul_smul, mul_smul] using this⟩
          by_cases h1 : a⁻¹ * b = 1
          · rw [h1]; exact (Subgroup.closure (T : Set N)).one_mem
          · exact Subgroup.subset_closure (by simp [T, hmem, h1]))
        (fun a b hab => by
          have hmem : a⁻¹ * b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (haut a⁻¹ (a • u0) (b • u0)).mpr hab
            simpa [inv_smul_smul, mul_smul] using this⟩
          exact Subgroup.subset_closure (by simp [T, hmem]))
    exact ⟨hcard_V, T, hT_card, hgen⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1-orbit case
    intro htrans
    have hfv : ∀ n : N, n • v = v → n = 1 := fun n hn =>
      hfaith n fun w => by
        obtain ⟨m, rfl⟩ := htrans.exists_smul_eq v w
        exact (hstab_smul n m v).mpr hn
    have hcard_V : Fintype.card V = Fintype.card N := by
      have huniv : subOrb (⊤ : Subgroup N) v = Finset.univ := by
        ext w; simp only [subOrb, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        obtain ⟨n, rfl⟩ := htrans.exists_smul_eq v w
        exact ⟨⟨n, trivial⟩, rfl⟩
      rw [← hcard_orb_free v hfv, huniv]; rfl
    let S : Finset N := Finset.univ.filter fun n => Γ.Adj v (n • v)
    have hS_card : S.card = k := by
      have hinj : Function.Injective (fun n : N => n • v) := fun n1 n2 h =>
        inv_mul_eq_one.mp (hfv _ (by
          rw [mul_smul, show n2 • v = n1 • v from h.symm, inv_smul_smul]))
      have heq_nb : S.image (fun n => n • v) = Γ.neighborFinset v := by
        ext w; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact hn
        · intro hadj
          obtain ⟨n, rfl⟩ := htrans.exists_smul_eq v w
          exact ⟨n, hadj, rfl⟩
      rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree, ← heq_nb,
        Finset.card_image_of_injective _ hinj]
    have hgen : Subgroup.closure (S : Set N) = ⊤ := by
      let H := Subgroup.closure (S : Set N)
      have hwalk : ∀ {x y : V}, Γ.Walk x y → ∀ a : N, x = a • v →
          ∃ b : N, y = b • v ∧ a⁻¹ * b ∈ H := by
        intro x y p
        induction p with
        | nil => intro a ha; exact ⟨a, ha, by simpa using H.one_mem⟩
        | @cons x y z hxy _ ih =>
          intro a ha
          subst ha
          obtain ⟨b, rfl⟩ := htrans.exists_smul_eq v y
          have hmem : a⁻¹ * b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (haut a⁻¹ (a • v) (b • v)).mpr hxy
            simpa [inv_smul_smul, mul_smul] using this⟩
          obtain ⟨c, hc, hbc⟩ := ih b rfl
          exact ⟨c, hc, by
            rw [show a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) by group]
            exact H.mul_mem (Subgroup.subset_closure hmem) hbc⟩
      refine eq_top_iff.mpr fun n _ => ?_
      obtain ⟨p⟩ := hconn v (n • v)
      obtain ⟨b, hb, h1b⟩ := hwalk p 1 (one_smul _ _).symm
      rw [inv_one, one_mul] at h1b
      have : n = b := by
        have h1 : (n⁻¹ * b) • v = v := by
          rw [mul_smul, show b • v = n • v from hb.symm, inv_smul_smul]
        exact inv_mul_eq_one.mp (hfv _ h1)
      rw [this]; exact h1b
    exact ⟨hfv, hcard_V, S, hS_card.le, hgen⟩
  · -- 2-orbit bipartite case
    rintro ⟨u, hdisj, h2orb, hindV, hindU⟩
    by_cases hnv : ∃ n : N, n ≠ 1 ∧ n • v = v
    · left
      obtain ⟨n, hn1, hnv_fix⟩ := hnv
      have hnu_ne : n • u ≠ u := fun hnu_fix =>
        hn1 (hfaith n fun w => by
          rcases h2orb w with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact (hstab_smul n m v).mpr hnv_fix
          · exact (hstab_smul n m u).mpr hnu_fix)
      have hnb_eq : Γ.neighborSet u = Γ.neighborSet (n • u) := by
        ext w
        simp only [SimpleGraph.mem_neighborSet]
        rcases h2orb w with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hmw : n • (m • v) = m • v := (hstab_smul n m v).mpr hnv_fix
          constructor
          · intro h; simpa [hmw] using (haut n u (m • v)).mpr h
          · intro h; exact (haut n u (m • v)).mp (by simpa [hmw] using h)
        · exact ⟨fun h => absurd h (by simpa using hindU 1 m),
                 fun h => absurd h (hindU n m)⟩
      exact ⟨⟨n, hn1, hnv_fix⟩, u, n • u, hnu_ne.symm, hnb_eq⟩
    · right
      push_neg at hnv
      have hfv : ∀ n : N, n • v = v → n = 1 := fun n hn => by_contra fun hne => hnv n hne hn
      -- Double-count edges between v^N and u^N to get |u^N| = |v^N|, hence N_u = 1!
      let Ov := subOrb (⊤ : Subgroup N) v
      let Ou := subOrb (⊤ : Subgroup N) u
      have hvu_count : Ov.card * k = Ou.card * k := by
        have h1 : (∑ x ∈ Ov, (Ou.filter fun y => Γ.Adj x y).card) = Ov.card * k := by
          calc ∑ x ∈ Ov, (Ou.filter fun y => Γ.Adj x y).card
              = ∑ x ∈ Ov, Γ.degree x := Finset.sum_congr rfl fun x hx => by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  congr 1; ext y
                  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                  refine ⟨fun h => h.2, fun hadj => ⟨?_, hadj⟩⟩
                  obtain ⟨⟨nx, _⟩, _, rfl⟩ := Finset.mem_image.mp hx
                  rcases h2orb y with ⟨ny, rfl⟩ | ⟨ny, rfl⟩
                  · exact absurd hadj (hindV nx ny)
                  · exact Finset.mem_image.mpr ⟨⟨ny, trivial⟩, Finset.mem_univ _, rfl⟩
            _ = ∑ _x ∈ Ov, k := Finset.sum_congr rfl fun x _ => hreg x
            _ = Ov.card * k := by simp
        have h2 : (∑ y ∈ Ou, (Ov.filter fun x => Γ.Adj x y).card) = Ou.card * k := by
          calc ∑ y ∈ Ou, (Ov.filter fun x => Γ.Adj x y).card
              = ∑ y ∈ Ou, Γ.degree y := Finset.sum_congr rfl fun y hy => by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]
                  congr 1; ext x
                  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                  refine ⟨fun h => h.2.symm, fun hadj => ⟨?_, hadj.symm⟩⟩
                  obtain ⟨⟨ny, _⟩, _, rfl⟩ := Finset.mem_image.mp hy
                  rcases h2orb x with ⟨nx, rfl⟩ | ⟨nx, rfl⟩
                  · exact Finset.mem_image.mpr ⟨⟨nx, trivial⟩, Finset.mem_univ _, rfl⟩
                  · exact absurd hadj (hindU ny nx)
            _ = ∑ _y ∈ Ou, k := Finset.sum_congr rfl fun y _ => hreg y
            _ = Ou.card * k := by simp
        rw [← h1, ← h2]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      obtain ⟨w0, _, hvw0⟩ := hcross_edge u hdisj h2orb
      have hk_pos : 0 < k := by
        rw [← hreg v, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w0, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw0⟩
      have hcard_eq : Ou.card = Ov.card := Nat.eq_of_mul_eq_mul_right hk_pos hvu_count.symm
      have hstab_u_card : (Finset.univ.filter fun n : (⊤ : Subgroup N) => (n : N) • u = u).card = 1 := by
        have hv_card : Ov.card = Fintype.card N := hcard_orb_free v hfv
        have hmul := card_subOrb_mul_stab (⊤ : Subgroup N) u
        rw [show subOrb (⊤ : Subgroup N) u = Ou from rfl, hcard_eq, hv_card] at hmul
        have htop_card : Fintype.card (⊤ : Subgroup N) = Fintype.card N :=
          Fintype.card_of_bijective (f := fun x : (⊤ : Subgroup N) => x.1)
            ⟨fun _ _ h => Subtype.ext h, fun n => ⟨⟨n, trivial⟩, rfl⟩⟩
        rw [htop_card] at hmul
        exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hmul.trans (mul_one _).symm)
      have hfu : ∀ n : N, n • u = u → n = 1 := by
        intro n hn
        have hsub : ({(1 : (⊤ : Subgroup N)), ⟨n, trivial⟩} : Finset (⊤ : Subgroup N)) ⊆
            Finset.univ.filter fun m : (⊤ : Subgroup N) => (m : N) • u = u := by
          intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hle := (Finset.card_le_card hsub).trans_eq hstab_u_card
        by_contra hne
        have hne' : (1 : (⊤ : Subgroup N)) ≠ ⟨n, trivial⟩ := fun h => hne (congrArg Subtype.val h).symm
        rw [Finset.card_pair hne'] at hle
        omega
      exact ⟨hfv, h2semi u hdisj h2orb hfv hfu⟩
  · -- 2-orbit semiregular case
    rintro ⟨u, hdisj, h2orb, hfv, hfu⟩
    exact h2semi u hdisj h2orb hfv hfu

private lemma counterex_k6 :
    ∃ (act : MulAction (Multiplicative (ZMod 4)) (Fin 6)),
      letI := act
      (⊤ : SimpleGraph (Fin 6)).Connected ∧
      (∀ v : Fin 6, (⊤ : SimpleGraph (Fin 6)).degree v = 5) ∧
      (∀ n : Multiplicative (ZMod 4), ∀ u v : Fin 6,
        (⊤ : SimpleGraph (Fin 6)).Adj (n • u) (n • v) ↔ (⊤ : SimpleGraph (Fin 6)).Adj u v) ∧
      (∀ n : Multiplicative (ZMod 4), (∀ v : Fin 6, n • v = v) → n = 1) ∧
      (∀ w : Fin 6, (∃ n : Multiplicative (ZMod 4), n • (0 : Fin 6) = w) ∨
        (∃ n : Multiplicative (ZMod 4), n • (2 : Fin 6) = w)) ∧
      (¬ ∃ n : Multiplicative (ZMod 4), n • (0 : Fin 6) = 2) ∧
      (∃ n : Multiplicative (ZMod 4), n ≠ 1 ∧ n • (0 : Fin 6) = 0) ∧
      ¬ ∃ u u' : Fin 6, u ≠ u' ∧
        (⊤ : SimpleGraph (Fin 6)).neighborSet u = (⊤ : SimpleGraph (Fin 6)).neighborSet u' := by
  let f : ZMod 4 → Fin 6 → Fin 6 := fun k x =>
    match x.val with
    | 0 => if k.val % 2 = 0 then 0 else 1
    | 1 => if k.val % 2 = 0 then 1 else 0
    | 2 => ⟨2 + (k.val % 4), by omega⟩
    | 3 => ⟨2 + ((1 + k.val) % 4), by omega⟩
    | 4 => ⟨2 + ((2 + k.val) % 4), by omega⟩
    | _ => ⟨2 + ((3 + k.val) % 4), by omega⟩
  let act : MulAction (Multiplicative (ZMod 4)) (Fin 6) :=
    { smul := fun n x => f (Multiplicative.toAdd n) x
      one_smul := by intro x; fin_cases x <;> decide
      mul_smul := by
        intro a b x
        have : ∀ (k l : ZMod 4) (y : Fin 6), f (k + l) y = f k (f l y) := by decide
        exact this (Multiplicative.toAdd a) (Multiplicative.toAdd b) x }
  letI := act
  refine ⟨act, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SimpleGraph.connected_top
  · intro n u v
    have : ∀ (k : ZMod 4) (a b : Fin 6), f k a ≠ f k b ↔ a ≠ b := by decide
    exact this (Multiplicative.toAdd n) u v
  · intro n h
    have : ∀ k : ZMod 4, (∀ v : Fin 6, f k v = v) → k = 0 := by decide
    have hk := this (Multiplicative.toAdd n) h
    exact Multiplicative.toAdd.injective hk
  · intro w
    have : ∀ y : Fin 6, (∃ k : ZMod 4, f k 0 = y) ∨ (∃ k : ZMod 4, f k 2 = y) := by decide
    rcases this w with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨Multiplicative.ofAdd k, hk⟩
    · exact Or.inr ⟨Multiplicative.ofAdd k, hk⟩
  · rintro ⟨n, hn⟩
    have : ∀ k : ZMod 4, f k 0 ≠ 2 := by decide
    exact this (Multiplicative.toAdd n) hn
  · refine ⟨Multiplicative.ofAdd 2, by decide, by decide⟩
  · rintro ⟨u, u', hne, heq⟩
    have hmem : u ∈ (⊤ : SimpleGraph (Fin 6)).neighborSet u' := hne.symm
    rw [← heq] at hmem
    exact hmem rfl

private lemma counterex_k3 :
    ∃ (act : MulAction (Multiplicative (ZMod 2)) (Fin 3)),
      letI := act
      (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2) ∧
      (∀ n : Multiplicative (ZMod 2), ∀ u v : Fin 3,
        (⊤ : SimpleGraph (Fin 3)).Adj (n • u) (n • v) ↔ (⊤ : SimpleGraph (Fin 3)).Adj u v) ∧
      (∀ n : Multiplicative (ZMod 2), (∀ v : Fin 3, n • v = v) → n = 1) ∧
      (∀ w : Fin 3, (∃ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = w) ∨
        (∃ n : Multiplicative (ZMod 2), n • (2 : Fin 3) = w)) ∧
      (¬ ∃ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = 2) ∧
      (∀ n₁ n₂ : Multiplicative (ZMod 2),
        ¬ (⊤ : SimpleGraph (Fin 3)).Adj (n₁ • (2 : Fin 3)) (n₂ • (2 : Fin 3))) ∧
      (∀ n : Multiplicative (ZMod 2), n • (0 : Fin 3) = 0 → n = 1) ∧
      Fintype.card (Fin 3) ≠ 2 * Fintype.card (Multiplicative (ZMod 2)) := by
  let f : ZMod 2 → Fin 3 → Fin 3 := fun k x =>
    match x.val with
    | 0 => if k.val = 0 then 0 else 1
    | 1 => if k.val = 0 then 1 else 0
    | _ => 2
  let act : MulAction (Multiplicative (ZMod 2)) (Fin 3) :=
    { smul := fun n x => f (Multiplicative.toAdd n) x
      one_smul := by intro x; fin_cases x <;> decide
      mul_smul := by
        intro a b x
        have : ∀ (k l : ZMod 2) (y : Fin 3), f (k + l) y = f k (f l y) := by decide
        exact this (Multiplicative.toAdd a) (Multiplicative.toAdd b) x }
  letI := act
  refine ⟨act, SimpleGraph.connected_top, by decide, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro n u v
    have : ∀ (k : ZMod 2) (a b : Fin 3), f k a ≠ f k b ↔ a ≠ b := by decide
    exact this (Multiplicative.toAdd n) u v
  · intro n h
    have : ∀ k : ZMod 2, (∀ v : Fin 3, f k v = v) → k = 0 := by decide
    exact Multiplicative.toAdd.injective (this (Multiplicative.toAdd n) h)
  · intro w
    have : ∀ y : Fin 3, (∃ k : ZMod 2, f k 0 = y) ∨ (∃ k : ZMod 2, f k 2 = y) := by decide
    rcases this w with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨Multiplicative.ofAdd k, hk⟩
    · exact Or.inr ⟨Multiplicative.ofAdd k, hk⟩
  · rintro ⟨n, hn⟩
    have : ∀ k : ZMod 2, f k 0 ≠ 2 := by decide
    exact this (Multiplicative.toAdd n) hn
  · intro n1 n2
    have : ∀ k1 k2 : ZMod 2, f k1 2 = f k2 2 := by decide
    exact fun h => h (this (Multiplicative.toAdd n1) (Multiplicative.toAdd n2))
  · intro n hn
    have : ∀ k : ZMod 2, f k 0 = 0 → k = 0 := by decide
    exact Multiplicative.toAdd.injective (this (Multiplicative.toAdd n) hn)

/-! ### Part 6: Lemma 1.9 (`lem:rs`, Praeger-Xu `H = K ⋊ D_r` subgroup part) -/

private lemma lem_rs_H
    (r s : ℕ) (hr : 3 ≤ r) (hs1 : 1 ≤ s) (hsr : s ≤ r - 1) :
    letI : NeZero r := ⟨by omega⟩
    Fintype.card (ZMod r × (Fin s → ZMod 2)) = r * 2 ^ s ∧
    (∀ u : ZMod r × (Fin s → ZMod 2), (praegerXu r s hr).degree u = 4) ∧
    (∀ τ : ZMod r → ZMod 2, ∀ u v,
      (praegerXu r s hr).Adj (pxActK τ u) (pxActK τ v) ↔ (praegerXu r s hr).Adj u v) ∧
    (∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool, ∀ u v,
      (praegerXu r s hr).Adj (pxActH τ i ε u) (pxActH τ i ε v) ↔ (praegerXu r s hr).Adj u v) ∧
    (∀ τ : ZMod r → ZMod 2, τ ≠ 0 →
      ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
        pxActK τ u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ) ≤
        ((r - s : ℕ) : ℚ) / (r : ℚ)) ∧
    ((∃ τ : ZMod r → ZMod 2, τ ≠ 0 ∧
      (1 : ℚ) / 3 <
        ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
          pxActK τ u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ)) ↔
      3 * s < 2 * r) ∧
    (6 ≤ r → ∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool,
      (i ≠ 0 ∨ ε = true) →
      ((Finset.univ.filter (fun u : ZMod r × (Fin s → ZMod 2) =>
        pxActH τ i ε u = u)).card : ℚ) / (Fintype.card (ZMod r × (Fin s → ZMod 2)) : ℚ) ≤
        (1 : ℚ) / 3) := by
  letI : NeZero r := ⟨by omega⟩
  haveI : Fact (1 < r) := ⟨by omega⟩
  let V := ZMod r × (Fin s → ZMod 2)
  have hcardV : Fintype.card V = r * 2 ^ s := by
    simp [V, Fintype.card_prod, ZMod.card]
  have h1ne_neg1 : (1 : ZMod r) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod r) = 0 := by
      have := congrArg (· + 1) h; norm_num at this; exact this
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero, show (2 : ZMod r) = ((2 : ℕ) : ZMod r) from rfl,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < r)] at hv
    omega
  have hdeg : ∀ u : V, (praegerXu r s hr).degree u = 4 := by
    intro u
    let outF : ZMod 2 → V := fun b =>
      (u.1 + 1, fun j => if h : j.1 + 1 < s then u.2 ⟨j.1 + 1, h⟩ else b)
    let inF : ZMod 2 → V := fun b =>
      (u.1 - 1, fun j => if h : 0 < j.1 then u.2 ⟨j.1 - 1, by omega⟩ else b)
    have heq_nb : (praegerXu r s hr).neighborFinset u = {outF 0, outF 1, inF 0, inF 1} := by
      ext v
      constructor
      · intro hv
        have hadj : (praegerXu r s hr).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv_eq : v = outF (v.2 ⟨s - 1, by omega⟩) := by
            refine Prod.ext h1 (funext fun j => ?_)
            dsimp [outF]
            split_ifs with hj
            · exact h2 j hj
            · exact congrArg v.2 (Fin.ext (by have := j.2; dsimp; omega))
          have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
          rcases h01 (v.2 ⟨s - 1, by omega⟩) with h0 | h1'
          · left; rw [hv_eq, h0]
          · right; left; rw [hv_eq, h1']
        · have h1' : v.1 = u.1 - 1 := by
            have := congrArg (· - 1) h1; simpa [sub_eq_add_neg] using this.symm
          have hv_eq : v = inF (v.2 ⟨0, by omega⟩) := by
            refine Prod.ext h1' (funext fun j => ?_)
            dsimp [inF]
            split_ifs with hj
            · have := h2 ⟨j.1 - 1, by have := j.2; omega⟩ (by have := j.2; dsimp; omega)
              simpa [show j.1 - 1 + 1 = j.1 by omega] using this.symm
            · exact congrArg v.2 (Fin.ext (by have := j.2; dsimp; omega))
          have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
          rcases h01 (v.2 ⟨0, by omega⟩) with h0 | h1''
          · right; right; left; rw [hv_eq, h0]
          · right; right; right; rw [hv_eq, h1'']
      · intro hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_
        rcases hv with rfl | rfl | rfl | rfl
        · left; exact ⟨rfl, fun j hj => by dsimp [outF]; rw [dif_pos hj]⟩
        · left; exact ⟨rfl, fun j hj => by dsimp [outF]; rw [dif_pos hj]⟩
        · right; refine ⟨by dsimp [inF]; ring, fun j hj => ?_⟩
          dsimp [inF]
        · right; refine ⟨by dsimp [inF]; ring, fun j hj => ?_⟩
          dsimp [inF]
    have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
    have hout_ne : outF 0 ≠ outF 1 := fun h => by
      have := congrFun (congrArg Prod.snd h) ⟨s - 1, by omega⟩
      dsimp [outF] at this
      rw [dif_neg (by omega), dif_neg (by omega)] at this
      exact h01_ne this
    have hin_ne : inF 0 ≠ inF 1 := fun h => by
      have := congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
      simp [inF] at this
    have hcross_ne : ∀ b1 b2 : ZMod 2, outF b1 ≠ inF b2 := fun b1 b2 h => by
      have h1 : u.1 + 1 = u.1 - 1 := congrArg Prod.fst h
      have := congrArg (· - u.1) h1
      simp only [add_sub_cancel_left, sub_sub_cancel_left] at this
      exact h1ne_neg1 this
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq_nb]
    simp [hout_ne, hin_ne, hcross_ne]
  have hK_aut : ∀ τ : ZMod r → ZMod 2, ∀ u v : V,
      (praegerXu r s hr).Adj (pxActK τ u) (pxActK τ v) ↔ (praegerXu r s hr).Adj u v := by
    intro τ u v
    have hdir : ∀ a b : V,
        (b.1 = a.1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
          (pxActK τ b).2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = (pxActK τ a).2 ⟨j.1 + 1, h⟩) ↔
        (b.1 = a.1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
          b.2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = a.2 ⟨j.1 + 1, h⟩) := by
      intro a b
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj => ?_⟩
        have := h2 j hj; dsimp [pxActK] at this
        have hidx : b.1 + (j.1 : ZMod r) = a.1 + ((j.1 + 1 : ℕ) : ZMod r) := by
          rw [h1]; push_cast; ring
        rw [hidx] at this
        exact add_right_cancel this
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj => ?_⟩
        dsimp [pxActK]; rw [h2 j hj]
        have hidx : b.1 + (j.1 : ZMod r) = a.1 + ((j.1 + 1 : ℕ) : ZMod r) := by
          rw [h1]; push_cast; ring
        rw [hidx]
    exact or_congr (hdir u v) (hdir v u)
  have hshift_aut : ∀ i : ZMod r, ∀ u v : V,
      (praegerXu r s hr).Adj (u.1 + i, u.2) (v.1 + i, v.2) ↔ (praegerXu r s hr).Adj u v := by
    intro i u v
    have h1 : v.1 + i = u.1 + i + 1 ↔ v.1 = u.1 + 1 := by
      constructor
      · intro h; exact add_right_cancel (by simpa [add_right_comm] using h)
      · intro h; rw [h]; ring
    have h2 : u.1 + i = v.1 + i + 1 ↔ u.1 = v.1 + 1 := by
      constructor
      · intro h; exact add_right_cancel (by simpa [add_right_comm] using h)
      · intro h; rw [h]; ring
    exact or_congr (and_congr h1 Iff.rfl) (and_congr h2 Iff.rfl)
  have hsig_aut : ∀ u v : V,
      (praegerXu r s hr).Adj (pxSigma u) (pxSigma v) ↔ (praegerXu r s hr).Adj u v := by
    have hsig_imp : ∀ a b : V,
        (b.1 = a.1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
          b.2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = a.2 ⟨j.1 + 1, h⟩) →
        ((pxSigma a).1 = (pxSigma b).1 + 1 ∧ ∀ j : Fin s, (h : j.1 + 1 < s) →
          (pxSigma a).2 ⟨j.1, Nat.lt_of_succ_lt h⟩ = (pxSigma b).2 ⟨j.1 + 1, h⟩) := by
      rintro a b ⟨h1, h2⟩
      refine ⟨by dsimp [pxSigma]; rw [h1]; ring, fun j hj => ?_⟩
      dsimp [pxSigma]
      have hidx : s - 1 - (j.1 + 1) + 1 = s - 1 - j.1 := by have := j.2; omega
      have hlt : s - 1 - (j.1 + 1) + 1 < s := by have := j.2; omega
      have := h2 ⟨s - 1 - (j.1 + 1), by omega⟩ hlt
      simpa [hidx] using this.symm
    have hsig_invol : ∀ a : V, pxSigma (pxSigma a) = a := fun a => by
      refine Prod.ext (by dsimp [pxSigma]; ring) (funext fun j => ?_)
      dsimp [pxSigma]; exact congrArg a.2 (Fin.ext (by have := j.2; dsimp; omega))
    intro u v
    constructor
    · intro h
      have h' : (praegerXu r s hr).Adj (pxSigma (pxSigma u)) (pxSigma (pxSigma v)) := by
        rcases h with h1 | h2
        · exact Or.inr (hsig_imp _ _ h1)
        · exact Or.inl (hsig_imp _ _ h2)
      simpa [hsig_invol] using h'
    · rintro (h1 | h2)
      · exact Or.inr (hsig_imp u v h1)
      · exact Or.inl (hsig_imp v u h2)
  have hH_aut : ∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool, ∀ u v : V,
      (praegerXu r s hr).Adj (pxActH τ i ε u) (pxActH τ i ε v) ↔ (praegerXu r s hr).Adj u v := by
    intro τ i ε u v
    dsimp [pxActH]
    rw [hK_aut, hshift_aut]
    cases ε
    · simp
    · simpa using hsig_aut u v
  have hK_fix_count : ∀ τ : ZMod r → ZMod 2,
      (Finset.univ.filter fun u : V => pxActK τ u = u).card =
        (Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0).card *
          2 ^ s := by
    intro τ
    let goodX := Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0
    have heq : (Finset.univ.filter fun u : V => pxActK τ u = u) =
        goodX ×ˢ (Finset.univ : Finset (Fin s → ZMod 2)) := by
      ext ⟨x, f⟩
      constructor
      · intro h
        have hfix : pxActK τ (x, f) = (x, f) := (Finset.mem_filter.mp h).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩,
          Finset.mem_univ _⟩
        have h2 := congrFun (congrArg Prod.snd hfix) j
        dsimp [pxActK] at h2
        exact add_left_cancel (h2.trans (add_zero (f j)).symm)
      · intro h
        have hgood : ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl (funext fun j => ?_)⟩
        dsimp [pxActK]; rw [hgood j, add_zero]
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hK_good_le : ∀ τ : ZMod r → ZMod 2, τ ≠ 0 →
      (Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0).card ≤
        r - s := by
    intro τ hτ
    have hex : ∃ a : ZMod r, τ a ≠ 0 := by
      by_contra h; push_neg at h; exact hτ (funext h)
    obtain ⟨a, ha⟩ := hex
    let badX : Finset (ZMod r) := Finset.univ.image fun j : Fin s => a - (j.1 : ZMod r)
    have hbad_card : badX.card = s := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin s
      · intro j1 j2 heq
        have hcast : ((j1.1 : ℕ) : ZMod r) = ((j2.1 : ℕ) : ZMod r) := by
          have := congrArg (fun z => a - z) heq; simpa using this
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : j1.1 < r), Nat.mod_eq_of_lt (by omega : j2.1 < r)] at hv
        exact Fin.ext hv
    have hdisj : Disjoint
        (Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0) badX := by
      rw [Finset.disjoint_left]
      intro x hx hxb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxb
      have := (Finset.mem_filter.mp hx).2 j
      rw [sub_add_cancel] at this
      exact ha this
    have hle := Finset.card_le_univ
      ((Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ (x + (j.1 : ZMod r)) = 0) ∪ badX)
    rw [Finset.card_union_of_disjoint hdisj, hbad_card, ZMod.card] at hle
    omega
  have hK_fpr_le : ∀ τ : ZMod r → ZMod 2, τ ≠ 0 →
      ((Finset.univ.filter (fun u : V => pxActK τ u = u)).card : ℚ) / (Fintype.card V : ℚ) ≤
        ((r - s : ℕ) : ℚ) / (r : ℚ) := by
    intro τ hτ
    rw [hK_fix_count τ, hcardV]
    have hpow : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    push_cast
    rw [mul_div_mul_right _ _ hpow.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hK_good_le τ hτ) hrQ.le
  have hK_iff : (∃ τ : ZMod r → ZMod 2, τ ≠ 0 ∧
      (1 : ℚ) / 3 <
        ((Finset.univ.filter (fun u : V => pxActK τ u = u)).card : ℚ) / (Fintype.card V : ℚ)) ↔
      3 * s < 2 * r := by
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hratio_iff : (1 : ℚ) / 3 < ((r - s : ℕ) : ℚ) / (r : ℚ) ↔ 3 * s < 2 * r := by
      rw [div_lt_div_iff₀ (by norm_num) hrQ, Nat.cast_sub (by omega : s ≤ r)]
      constructor
      · intro h
        have h' : (3 : ℚ) * (s : ℚ) < 2 * (r : ℚ) := by linarith
        exact_mod_cast h'
      · intro h
        have h' : (3 : ℚ) * (s : ℚ) < 2 * (r : ℚ) := by exact_mod_cast h
        linarith
    constructor
    · rintro ⟨τ, hτ, hgt⟩
      exact hratio_iff.mp (lt_of_lt_of_le hgt (hK_fpr_le τ hτ))
    · intro hlt
      let τ0 : ZMod r → ZMod 2 := Pi.single 0 1
      have hτ0_ne : τ0 ≠ 0 := fun h => by
        have := congrFun h 0; simp [τ0] at this
      let badX : Finset (ZMod r) := Finset.univ.image fun j : Fin s => -(j.1 : ZMod r)
      have hbad_card : badX.card = s := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_fin s
        · intro j1 j2 heq
          have hcast : ((j1.1 : ℕ) : ZMod r) = ((j2.1 : ℕ) : ZMod r) := neg_injective heq
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega : j1.1 < r), Nat.mod_eq_of_lt (by omega : j2.1 < r)] at hv
          exact Fin.ext hv
      have hgood_eq :
          (Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ0 (x + (j.1 : ZMod r)) = 0) =
          Finset.univ \ badX := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          badX, Finset.mem_image, not_exists]
        constructor
        · intro h j hj
          have := h j; rw [← hj, neg_add_cancel] at this; simp [τ0] at this
        · intro h j
          have hne : x + (j.1 : ZMod r) ≠ 0 := fun h0 =>
            h j (by have := congrArg (· - (j.1 : ZMod r)) h0; simpa using this.symm)
          simp [τ0, hne]
      have hgood_card :
          (Finset.univ.filter fun x : ZMod r => ∀ j : Fin s, τ0 (x + (j.1 : ZMod r)) = 0).card =
          r - s := by
        rw [hgood_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          ZMod.card, hbad_card]
      refine ⟨τ0, hτ0_ne, ?_⟩
      rw [hK_fix_count τ0, hgood_card, hcardV]
      have hpow : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
      push_cast
      rw [mul_div_mul_right _ _ hpow.ne']
      exact hratio_iff.mpr hlt
  have hH_bound : 6 ≤ r → ∀ τ : ZMod r → ZMod 2, ∀ i : ZMod r, ∀ ε : Bool,
      (i ≠ 0 ∨ ε = true) →
      ((Finset.univ.filter (fun u : V => pxActH τ i ε u = u)).card : ℚ) / (Fintype.card V : ℚ) ≤
        (1 : ℚ) / 3 := by
    intro hr6 τ i ε hne
    have h2_le_x : ∀ c : ZMod r,
        (Finset.univ.filter fun x : ZMod r => 2 * x = c).card ≤ 2 := by
      intro c
      by_cases hne_s : (Finset.univ.filter fun x : ZMod r => 2 * x = c).Nonempty
      · obtain ⟨x0, hx0⟩ := hne_s
        have h0 : 2 * x0 = c := (Finset.mem_filter.mp hx0).2
        let S2 : Finset (ZMod r) := {x0, x0 + ((r / 2 : ℕ) : ZMod r)}
        have hsub : (Finset.univ.filter fun x : ZMod r => 2 * x = c) ⊆ S2 := by
          intro x hx
          have hx_eq : 2 * x = c := (Finset.mem_filter.mp hx).2
          have hd0 : 2 * (x - x0) = 0 := by rw [mul_sub, hx_eq, h0, sub_self]
          have hval : (2 * (x - x0).val) % r = 0 := by
            have h2eq : (2 : ZMod r) * (x - x0) = ((2 * (x - x0).val : ℕ) : ZMod r) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            have := congrArg ZMod.val (h2eq.symm.trans hd0)
            rwa [ZMod.val_natCast, ZMod.val_zero] at this
          have hlt : (x - x0).val < r := ZMod.val_lt (x - x0)
          have hcases : (x - x0).val = 0 ∨ 2 * (x - x0).val = r := by
            rcases Nat.eq_zero_or_pos (x - x0).val with hz | hp
            · exact Or.inl hz
            · right
              rcases Nat.dvd_of_mod_eq_zero hval with ⟨k, hk⟩
              have hk1 : k = 1 := by
                have hk_pos : 0 < k := by nlinarith
                have hk_lt : k < 2 := by nlinarith
                omega
              rw [hk1, mul_one] at hk; exact hk
          simp only [S2, Finset.mem_insert, Finset.mem_singleton]
          rcases hcases with hz | hh
          · left
            have : x - x0 = 0 := (ZMod.val_eq_zero (x - x0)).mp hz
            exact sub_eq_zero.mp this
          · right
            have hval_eq : (x - x0).val = r / 2 := by omega
            have : x - x0 = ((r / 2 : ℕ) : ZMod r) := by
              rw [← ZMod.natCast_zmod_val (x - x0), hval_eq]
            exact eq_add_of_sub_eq' this
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_s, Finset.card_empty]; omega
    cases ε
    · have hi0 : i ≠ 0 := hne.resolve_right (by decide)
      have hemp : (Finset.univ.filter fun u : V => pxActH τ i false u = u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hfix
        have h1 : u.1 + i = u.1 := congrArg Prod.fst hfix
        exact hi0 (by have := congrArg (· - u.1) h1; simpa using this)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
    · let badSet := Finset.univ.filter fun x : ZMod r => 2 * x = i - ((s - 1 : ℕ) : ZMod r)
      have hsub : (Finset.univ.filter fun u : V => pxActH τ i true u = u) ⊆
          badSet ×ˢ (Finset.univ : Finset (Fin s → ZMod 2)) := by
        intro ⟨x, f⟩ hf
        have hfix : pxActH τ i true (x, f) = (x, f) := (Finset.mem_filter.mp hf).2
        have h1 : -(x + ((s - 1 : ℕ) : ZMod r)) + i = x := congrArg Prod.fst hfix
        have h2x : 2 * x = i - ((s - 1 : ℕ) : ZMod r) :=
          eq_sub_of_add_eq (by
            have hadd := congrArg (· + (x + ((s - 1 : ℕ) : ZMod r))) h1
            calc 2 * x + ((s - 1 : ℕ) : ZMod r)
                = x + (x + ((s - 1 : ℕ) : ZMod r)) := by ring
              _ = (-(x + ((s - 1 : ℕ) : ZMod r)) + i) + (x + ((s - 1 : ℕ) : ZMod r)) := hadd.symm
              _ = i := by ring)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2x⟩,
          Finset.mem_univ _⟩
      have hcard_le : (Finset.univ.filter fun u : V => pxActH τ i true u = u).card ≤ 2 * 2 ^ s := by
        calc _ ≤ (badSet ×ˢ (Finset.univ : Finset (Fin s → ZMod 2))).card :=
                Finset.card_le_card hsub
          _ = badSet.card * 2 ^ s := by rw [Finset.card_product, Finset.card_univ]; simp
          _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_right _ (h2_le_x _)
      rw [hcardV]
      have hpow : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
      have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
      have h6r : (6 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr6
      calc ((Finset.univ.filter fun u : V => pxActH τ i true u = u).card : ℚ) /
              ((r * 2 ^ s : ℕ) : ℚ)
          ≤ ((2 * 2 ^ s : ℕ) : ℚ) / ((r * 2 ^ s : ℕ) : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = 2 / (r : ℚ) := by push_cast; exact mul_div_mul_right _ _ hpow.ne'
        _ ≤ 1 / 3 := by rw [div_le_div_iff₀ hrQ (by norm_num)]; linarith
  exact ⟨hcardV, hdeg, hK_aut, hH_aut, hK_fpr_le, hK_iff, hH_bound⟩

end OMA.P_arxiv_1909_05456_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_arxiv_1909_05456_c2.lem_quofix_1
  · exact OMA.P_arxiv_1909_05456_c2.lem_quofix_2
  · exact OMA.P_arxiv_1909_05456_c2.lem_eq22
  · exact OMA.P_arxiv_1909_05456_c2.lem_1_local
  · exact OMA.P_arxiv_1909_05456_c2.lem_1_global
  · exact OMA.P_arxiv_1909_05456_c2.lem_1_semireg
  · exact OMA.P_arxiv_1909_05456_c2.lem_2orb
  · exact OMA.P_arxiv_1909_05456_c2.counterex_k6
  · exact OMA.P_arxiv_1909_05456_c2.counterex_k3
  · exact OMA.P_arxiv_1909_05456_c2.lem_rs_H

