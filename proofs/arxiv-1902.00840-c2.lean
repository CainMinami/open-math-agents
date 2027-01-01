import OMAStatements.S_arxiv_1902_00840_c2
import Mathlib

namespace P1902_00840
open OMA.S_arxiv_1902_00840_c2

/-- Boundedly many elements of `S` have multiples catching every element of `S`. -/
lemma bounded_basis {A : Type} [AddCommGroup A] [Module.Finite ℤ A] (S : Set A) :
    ∃ t : Finset A, (t : Set A) ⊆ S ∧ t.card ≤ Module.finrank ℤ A ∧
      ∀ s ∈ S, ∃ m : ℤ, m ≠ 0 ∧ m • s ∈ Submodule.span ℤ (t : Set A) := by
  classical
  let P : ℕ → Prop := fun k => ∃ t : Finset A, (t : Set A) ⊆ S ∧ LinearIndepOn ℤ id (t : Set A) ∧ t.card = k
  have hb : ∀ k, P k → k ≤ Module.finrank ℤ A := by
    rintro k ⟨t, _, h, rfl⟩
    exact LinearIndependent.finset_card_le_finrank h
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨t, hts, hli, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Module.finrank ℤ A)) h0
  refine ⟨t, hts, hb _ ⟨t, hts, hli, rfl⟩, fun s hs => ?_⟩
  by_contra hcon
  push Not at hcon
  have hst : s ∉ t := fun h => hcon 1 one_ne_zero (by
    rw [one_smul]; exact Submodule.subset_span h)
  have hnew : LinearIndepOn ℤ id ((insert s t : Finset A) : Set A) := by
    rw [Finset.coe_insert]
    refine hli.id_insert' fun m hm => ?_
    by_contra hm0
    exact hcon m hm0 hm
  have hP : P (insert s t).card := ⟨_, by
    rw [Finset.coe_insert]; exact Set.insert_subset hs hts, hnew, rfl⟩
  have := Nat.le_findGreatest (hb _ hP) hP
  rw [← hcard, Finset.card_insert_of_notMem hst] at this
  omega

/-- A neighbourhood of `1` all of whose products of at most `k` elements lie in `U`. -/
lemma nhds_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (k : ℕ) :
    ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧
      ∀ l : List G, l.length ≤ k → (∀ x ∈ l, x ∈ V) → l.prod ∈ U := by
  induction k with
  | zero =>
    intro U hU
    refine ⟨U, hU, subset_rfl, fun l hl _ => ?_⟩
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst this
    simpa using mem_of_mem_nhds hU
  | succ k ih =>
    intro U hU
    obtain ⟨W, hWo, hW1, hWU⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨V, hV, hVW, hVk⟩ := ih W (hWo.mem_nhds hW1)
    have hWU' : W ⊆ U := fun x hx => hWU ⟨x, hx, 1, hW1, mul_one x⟩
    refine ⟨V, hV, hVW.trans hWU', fun l hl hlV => ?_⟩
    cases l with
    | nil => simpa using mem_of_mem_nhds hU
    | cons x l =>
      rw [List.prod_cons]
      refine hWU ⟨x, hVW (hlV x (by simp)), l.prod, hVk l (by simpa using hl) fun y hy => hlV y (by simp [hy]), rfl⟩

section
variable {G : Type} [Group G] {C : Type} [AddCommGroup C] (χ : G → C) (hχ : ∀ x y, χ (x * y) = χ x + χ y)
include hχ

lemma chi_one : χ 1 = 0 := by
  have := hχ 1 1
  simpa using this

lemma chi_zpow (x : G) (n : ℤ) : χ (x ^ n) = n • χ x := by
  let f : Additive G →+ C := ⟨⟨fun a => χ a.toMul, chi_one χ hχ⟩, fun a b => hχ a.toMul b.toMul⟩
  exact map_zsmul f n (Additive.ofMul x)

/-- Elements of the span of finitely many values are values of short products. -/
lemma span_prod (V : Set G) (t : Finset C) (ht : ∀ c ∈ t, ∃ g ∈ Cyc V, χ g = c) :
    ∀ y ∈ Submodule.span ℤ (t : Set C), ∃ l : List G, l.length ≤ t.card ∧ (∀ x ∈ l, x ∈ V) ∧ χ l.prod = y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro y hy
    refine ⟨[], by simp, by simp, ?_⟩
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hy
    rw [hy]; exact chi_one χ hχ
  | insert c t hc ih =>
    intro y hy
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hy
    obtain ⟨m, z, hz, rfl⟩ := hy
    obtain ⟨l, hl, hlV, hlz⟩ := ih (fun c hc => ht c (Finset.mem_insert_of_mem hc)) z hz
    obtain ⟨g, hg, hgc⟩ := ht c (Finset.mem_insert_self c t)
    refine ⟨g ^ m :: l, by rw [Finset.card_insert_of_notMem hc]; simpa using hl, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hg ⟨m, rfl⟩
      · exact hlV x hx
    · rw [List.prod_cons, hχ, hlz, chi_zpow χ hχ, hgc]

lemma chi_closure (S : Set G) {d : G} (hd : d ∈ Subgroup.closure S) :
    χ d ∈ Submodule.span ℤ (χ '' S) := by
  induction hd using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | one => rw [chi_one χ hχ]; exact Submodule.zero_mem _
  | mul x y _ _ hx hy => rw [hχ]; exact Submodule.add_mem _ hx hy
  | inv x _ hx =>
    have := chi_zpow χ hχ x (-1)
    rw [zpow_neg_one] at this
    rw [this]; exact Submodule.smul_mem _ _ hx

end

/-- In an SSGP group every value of a homomorphism to a f.g. abelian group is attained near `1`. -/
lemma three {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hG : SSGP G)
    {B : Type} [AddCommGroup B] [Module.Finite ℤ B] (ψ : G → B) (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y)
    (U : Set G) (hU : U ∈ nhds (1 : G)) (x : G) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ψ (a * b * c) = ψ x := by
  classical
  obtain ⟨V, hV, hVU, hVk⟩ := nhds_pow (Module.finrank ℤ B) U hU
  obtain ⟨t, hts, htc, htm⟩ := bounded_basis (ψ '' Cyc V)
  set D := Submodule.span ℤ (t : Set B) with hD
  let T : Submodule ℤ (B ⧸ D) := Submodule.span ℤ (D.mkQ '' (ψ '' Cyc V))
  have hTtors : ∀ y ∈ T, ∃ m : ℤ, m ≠ 0 ∧ m • y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨m, hm, hms⟩ := htm s hs
      exact ⟨m, hm, by rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero D).2 hms⟩
    | zero => exact ⟨1, one_ne_zero, smul_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm, h1⟩ := hy
      obtain ⟨n, hn, h2⟩ := hz
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      rw [smul_add, mul_smul, mul_smul, h2, smul_zero, smul_comm, h1, smul_zero, add_zero]
    | smul r y _ hy =>
      obtain ⟨m, hm, h1⟩ := hy
      exact ⟨m, hm, by rw [smul_comm, h1, smul_zero]⟩
  have hTfin : Finite T := Module.finite_of_fg_torsion T (by
    intro y
    obtain ⟨m, hm, h1⟩ := hTtors y.1 y.2
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, Subtype.ext h1⟩)
  have hTset : (T : Set (B ⧸ D)).Finite := Set.toFinite _
  obtain ⟨W, hW, hWUV, hWk⟩ := nhds_pow hTset.toFinset.card (U ∩ V) (Filter.inter_mem hU hV)
  have hCyc : Cyc W ⊆ Cyc V := fun g hg => hg.trans (hWUV.trans Set.inter_subset_right)
  have hdn : {y : G | y⁻¹ * x ∈ U} ∈ nhds x := by
    have hc : Continuous fun y : G => y⁻¹ * x := by fun_prop
    have h1 := hc.tendsto x
    rw [inv_mul_cancel] at h1
    exact h1 hU
  obtain ⟨d, hd, hdU⟩ := (hG W hW).inter_nhds_nonempty hdn
  have hd' := chi_closure ψ hψ _ hd
  let χ : G → B ⧸ D := fun g => D.mkQ (ψ g)
  have hχ : ∀ x y, χ (x * y) = χ x + χ y := fun x y => by simp only [χ, hψ, map_add]
  let R : Finset (B ⧸ D) := hTset.toFinset.filter fun c => ∃ g ∈ Cyc W, χ g = c
  have hdR : χ d ∈ Submodule.span ℤ (R : Set (B ⧸ D)) := by
    refine Submodule.span_mono ?_ (chi_closure χ hχ _ hd)
    rintro _ ⟨g, hg, rfl⟩
    simp only [R, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨Submodule.subset_span ⟨_, ⟨g, hCyc hg, rfl⟩, rfl⟩, g, hg, rfl⟩
  obtain ⟨l, hl, hlW, hle⟩ := span_prod χ hχ W R (fun c hc => (Finset.mem_filter.1 hc).2) _ hdR
  have hlU := hWk l (hl.trans (Finset.card_filter_le _ _)) hlW
  have hdiff : ψ d - ψ l.prod ∈ D := by
    have h1 : D.mkQ (ψ d - ψ l.prod) = 0 := by rw [map_sub, sub_eq_zero]; exact hle.symm
    exact (Submodule.Quotient.mk_eq_zero D).1 h1
  obtain ⟨l', hl', hlV, hle'⟩ := span_prod ψ hψ V t (fun c hc => by
    obtain ⟨g, hg, h⟩ := hts hc; exact ⟨g, hg, h⟩) _ hdiff
  refine ⟨l'.prod, hVk l' (hl'.trans htc) hlV, l.prod, hlU.1, d⁻¹ * x, hdU, ?_⟩
  have h2 : ψ d + ψ (d⁻¹ * x) = ψ x := by rw [← hψ, mul_inv_cancel_left]
  rw [hψ, hψ, hle', ← h2]; abel

lemma dense_ker {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hG : SSGP G)
    {A : Type} [CommGroup A] [Group.FG A] (φ : G →* A) : Dense (φ.ker : Set G) := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.2 inferInstance
  intro x
  rw [mem_closure_iff_nhds]
  intro O hO
  have h1 : {y : G | x * y ∈ O} ∈ nhds (1 : G) := by
    have hc : Continuous fun y : G => x * y := by fun_prop
    have h1 := hc.tendsto 1
    rw [mul_one] at h1
    exact h1 hO
  obtain ⟨U, hU, _, hUk⟩ := nhds_pow 3 _ h1
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := three hG (fun g => Additive.ofMul (φ g))
    (fun x y => by rw [map_mul, ofMul_mul]) U hU x⁻¹
  have h2 := hUk [a, b, c] (by simp) (by simp [ha, hb, hc])
  have h3 : φ (a * b * c) = φ x⁻¹ := Additive.ofMul.injective h
  refine ⟨x * (a * b * c), by simpa [mul_assoc] using h2, ?_⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, h3, ← map_mul, mul_inv_cancel, map_one]

lemma dense_finiteIndex {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hG : SSGP G)
    (H : Subgroup G) (hH : H.FiniteIndex) : Dense (H : Set G) := by
  have h1 : H.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le H.le_topologicalClosure
  have h2 := H.topologicalClosure.isOpen_of_isClosed_of_finiteIndex H.isClosed_topologicalClosure
  have h3 := hG _ (h2.mem_nhds H.topologicalClosure.one_mem)
  have h4 : Subgroup.closure (Cyc (H.topologicalClosure : Set G)) ≤ H.topologicalClosure := by
    rw [Subgroup.closure_le]
    exact fun g hg => hg (Subgroup.mem_zpowers g)
  have h5 : Dense (H.topologicalClosure : Set G) := h3.mono h4
  have h6 := h5.closure_eq
  rw [H.isClosed_topologicalClosure.closure_eq, Subgroup.topologicalClosure_coe] at h6
  exact dense_iff_closure_eq.2 h6

end P1902_00840

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00840_c2.main := by
  intro n _ _ hG
  refine ⟨?_, fun A _ _ φ => P1902_00840.dense_ker hG φ, P1902_00840.dense_finiteIndex hG, ?_⟩
  · have : Group.FG (Abelianization (FreeGroup (Fin n))) :=
      Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
    have h := P1902_00840.dense_ker hG (Abelianization.of (G := FreeGroup (Fin n)))
    rwa [Abelianization.ker_of] at h
  · rintro hT rfl
    let e := FreeGroup.mulEquivIntOfUnique (α := Fin 1)
    have h := P1902_00840.dense_ker hG e.toMonoidHom
    have hk : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 e.injective
    rw [hk, Subgroup.coe_bot] at h
    have h1 := h.closure_eq
    rw [closure_singleton] at h1
    have h2 : FreeGroup.of (0 : Fin 1) ∈ ({1} : Set (FreeGroup (Fin 1))) := h1 ▸ Set.mem_univ _
    exact FreeGroup.of_ne_one 0 h2
