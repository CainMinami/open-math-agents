import OMAReductions.R_arxiv_2403_10727_R1_H2_R1
import Mathlib

namespace OMA.P_arxiv_2403_10727_R1_H2_R1_H2

open OMA.S_arxiv_2403_10727 OMA.R_arxiv_2403_10727_R1_H2_R1

private lemma projective_isGorensteinProjective (R : Type) [Ring R]
    (F : Type) [AddCommGroup F] [Module R F] [Module.Projective R F] :
    IsGorensteinProjective R F := by
  let δ : F × F →ₗ[R] F × F := (LinearMap.inr R F F).comp (LinearMap.fst R F F)
  refine ⟨{
    P := fun _ => F × F
    addCommGroup := fun _ => inferInstance
    module := fun _ => inferInstance
    projective := fun _ => inferInstance
    d := fun _ => δ
    exact := fun _ => by
      ext ⟨x, y⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, δ, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, Prod.mk_eq_zero, true_and]
      constructor
      · intro hx
        exact ⟨(y, 0), Prod.ext hx.symm rfl⟩
      · rintro ⟨⟨a, b⟩, h⟩
        exact (congrArg Prod.fst h).symm
    hom_exact := fun Q _ _ _ _ f hf => by
      refine ⟨f.comp ((LinearMap.inl R F F).comp (LinearMap.snd R F F)), ?_⟩
      ext x
      · simp [δ]
      · have h0 := LinearMap.congr_fun hf (x, 0)
        simp only [LinearMap.comp_apply, δ, LinearMap.fst_apply, LinearMap.inr_apply,
          LinearMap.zero_apply] at h0
        simp only [LinearMap.comp_apply, LinearMap.inr_apply, δ, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.inl_apply, h0]
        exact map_zero f
  }, ⟨{
    toFun := fun y => ⟨(0, y), by simp [δ]⟩
    map_add' := fun _ _ => by ext <;> simp
    map_smul' := fun _ _ => by ext <;> simp
    invFun := fun z => z.1.2
    left_inv := fun _ => rfl
    right_inv := fun z => by
      apply Subtype.ext
      ext
      · have hz := LinearMap.mem_ker.mp z.2
        simp only [δ, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inr_apply,
          Prod.mk_eq_zero, true_and] at hz
        exact hz.symm
      · rfl
  }⟩⟩

private lemma prod_isGorensteinProjective (R : Type) [Ring R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsGorensteinProjective R M) (hN : IsGorensteinProjective R N) :
    IsGorensteinProjective R (M × N) := by
  obtain ⟨C₁, ⟨e₁⟩⟩ := hM
  obtain ⟨C₂, ⟨e₂⟩⟩ := hN
  let _ : ∀ n, AddCommGroup (C₁.P n) := C₁.addCommGroup
  let _ : ∀ n, Module R (C₁.P n) := C₁.module
  let _ : ∀ n, Module.Projective R (C₁.P n) := C₁.projective
  let _ : ∀ n, AddCommGroup (C₂.P n) := C₂.addCommGroup
  let _ : ∀ n, Module R (C₂.P n) := C₂.module
  let _ : ∀ n, Module.Projective R (C₂.P n) := C₂.projective
  refine ⟨{
    P := fun n => C₁.P n × C₂.P n
    addCommGroup := fun _ => inferInstance
    module := fun _ => inferInstance
    projective := fun _ => inferInstance
    d := fun n => LinearMap.prodMap (C₁.d n) (C₂.d n)
    exact := fun n => by
      ext ⟨x₁, x₂⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.prodMap_apply, Prod.mk_eq_zero,
        Prod.exists, Prod.mk.injEq]
      have h1 : C₁.d n x₁ = 0 ↔ ∃ a, C₁.d (n + 1) a = x₁ := by
        simpa [LinearMap.mem_ker, LinearMap.mem_range] using
          SetLike.ext_iff.mp (C₁.exact n) x₁
      have h2 : C₂.d n x₂ = 0 ↔ ∃ b, C₂.d (n + 1) b = x₂ := by
        simpa [LinearMap.mem_ker, LinearMap.mem_range] using
          SetLike.ext_iff.mp (C₂.exact n) x₂
      rw [h1, h2]
      exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
    hom_exact := fun Q _ _ _ n f hf => by
      have hf₁ : (f.comp (LinearMap.inl R (C₁.P (n + 1)) (C₂.P (n + 1)))).comp (C₁.d (n + 1)) = 0 := by
        ext x
        have h0 := LinearMap.congr_fun hf (x, 0)
        simpa using h0
      have hf₂ : (f.comp (LinearMap.inr R (C₁.P (n + 1)) (C₂.P (n + 1)))).comp (C₂.d (n + 1)) = 0 := by
        ext y
        have h0 := LinearMap.congr_fun hf (0, y)
        simpa using h0
      obtain ⟨g₁, hg₁⟩ := C₁.hom_exact Q n _ hf₁
      obtain ⟨g₂, hg₂⟩ := C₂.hom_exact Q n _ hf₂
      refine ⟨g₁.coprod g₂, ?_⟩
      ext x
      · simpa using LinearMap.congr_fun hg₁ x
      · simpa using LinearMap.congr_fun hg₂ x
  }, ⟨{
    toFun := fun p => ⟨((e₁ p.1).1, (e₂ p.2).1), by
      simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨(e₁ p.1).2, (e₂ p.2).2⟩⟩
    map_add' := fun p q => by
      ext <;> simp
    map_smul' := fun r p => by
      ext <;> simp
    invFun := fun z =>
      (e₁.symm ⟨z.1.1, by
          have hz := LinearMap.mem_ker.mp z.2
          simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at hz
          exact hz.1⟩,
       e₂.symm ⟨z.1.2, by
          have hz := LinearMap.mem_ker.mp z.2
          simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at hz
          exact hz.2⟩)
    left_inv := fun ⟨m, n⟩ =>
      Prod.ext (e₁.symm_apply_apply m) (e₂.symm_apply_apply n)
    right_inv := fun z => by
      apply Subtype.ext
      ext <;> simp
  }⟩⟩

private lemma lmap_lof_apply {R ι : Type} [Ring R] [DecidableEq ι]
    {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    (φ : ∀ i, A i →ₗ[R] B i) (i : ι) (x : A i) :
    DirectSum.lmap φ (DirectSum.lof R ι A i x) = DirectSum.lof R ι B i (φ i x) := by
  ext j
  change φ j (DFinsupp.single i x j) = DFinsupp.single i (φ i x) j
  by_cases h : j = i
  · subst h
    simp
  · simp [DFinsupp.single_eq_of_ne h]

private lemma directSum_isGorensteinProjective (R : Type) [Ring R]
    {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, IsGorensteinProjective R (M i)) :
    IsGorensteinProjective R (DirectSum ι M) := by
  classical
  have hce : ∀ i, ∃ C : CompleteProjectiveResolution R,
      let _ := C.addCommGroup
      let _ := C.module
      Nonempty (M i ≃ₗ[R] LinearMap.ker (C.d 0)) := hM
  choose C hne using hce
  let _ : ∀ i n, AddCommGroup ((C i).P n) := fun i n => (C i).addCommGroup n
  let _ : ∀ i n, Module R ((C i).P n) := fun i n => (C i).module n
  let _ : ∀ i n, Module.Projective R ((C i).P n) := fun i n => (C i).projective n
  let e : ∀ i, M i ≃ₗ[R] LinearMap.ker ((C i).d 0) := fun i => Classical.choice (hne i)
  refine ⟨{
    P := fun n => DirectSum ι (fun i => (C i).P n)
    addCommGroup := fun _ => inferInstance
    module := fun _ => inferInstance
    projective := fun _ => inferInstance
    d := fun n => DirectSum.lmap (fun i => (C i).d n)
    exact := fun n => by
      ext x
      constructor
      · intro hx
        have hxi : ∀ i, ∃ y : (C i).P (n + 1 + 1), (C i).d (n + 1) y = x i := by
          intro i
          have hi : x i ∈ LinearMap.ker ((C i).d n) :=
            DFunLike.congr_fun (LinearMap.mem_ker.mp hx) i
          rw [(C i).exact n] at hi
          exact hi
        choose y hy using hxi
        refine ⟨DFinsupp.mapRange
          (fun i (v : (C i).P (n + 1)) =>
            if v = 0 then (0 : (C i).P (n + 1 + 1)) else y i)
          (fun _ => by simp) x, ?_⟩
        ext i
        change (C i).d (n + 1) (if x i = 0 then 0 else y i) = x i
        split_ifs with h0
        · rw [map_zero, h0]
        · exact hy i
      · rintro ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        ext i
        change (C i).d n ((C i).d (n + 1) (y i)) = 0
        have hi : (C i).d (n + 1) (y i) ∈ LinearMap.ker ((C i).d n) := by
          rw [(C i).exact n]
          exact ⟨y i, rfl⟩
        exact hi
    hom_exact := fun Q _ _ _ n f hf => by
      have hfg : ∀ i, ∃ g : (C i).P n →ₗ[R] Q,
          g.comp ((C i).d n) =
            f.comp (DirectSum.lof R ι (fun j => (C j).P (n + 1)) i) := by
        intro i
        apply (C i).hom_exact Q n (f.comp (DirectSum.lof R ι (fun j => (C j).P (n + 1)) i))
        ext x
        have h0 := LinearMap.congr_fun hf (DirectSum.lof R ι (fun j => (C j).P (n + 1 + 1)) i x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0 ⊢
        rw [lmap_lof_apply] at h0
        exact h0
      choose g hg using hfg
      refine ⟨DirectSum.toModule R ι Q g, ?_⟩
      apply DirectSum.linearMap_ext
      intro i
      ext x
      have hi := LinearMap.congr_fun (hg i) x
      simp only [LinearMap.comp_apply] at hi ⊢
      rw [lmap_lof_apply, DirectSum.toModule_lof]
      exact hi
  }, ⟨{
    toFun := fun x =>
      ⟨DirectSum.lmap (fun i => (Submodule.subtype _).comp (e i).toLinearMap) x, by
        rw [LinearMap.mem_ker]
        ext i
        change ((C i).d 0) ((e i (x i)).1) = 0
        exact (e i (x i)).2⟩
    map_add' := fun x y => by
      apply Subtype.ext
      exact map_add (DirectSum.lmap (fun i => (Submodule.subtype _).comp (e i).toLinearMap)) x y
    map_smul' := fun r x => by
      apply Subtype.ext
      exact map_smul (DirectSum.lmap (fun i => (Submodule.subtype _).comp (e i).toLinearMap)) r x
    invFun := fun z =>
      DFinsupp.mapRange
        (fun i (v : (C i).P 1) =>
          if hv : v ∈ LinearMap.ker ((C i).d 0) then (e i).symm ⟨v, hv⟩ else 0)
        (fun i => by simp)
        z.1
    left_inv := fun x => by
      ext i
      change (if hv : ((e i (x i)).1) ∈ LinearMap.ker ((C i).d 0) then
          (e i).symm ⟨(e i (x i)).1, hv⟩ else 0) = x i
      rw [dif_pos (e i (x i)).2]
      exact (e i).symm_apply_apply (x i)
    right_inv := fun z => by
      apply Subtype.ext
      ext i
      have hz : z.1 i ∈ LinearMap.ker ((C i).d 0) :=
        DFunLike.congr_fun (LinearMap.mem_ker.mp z.2) i
      change ((e i (if hv : z.1 i ∈ LinearMap.ker ((C i).d 0) then
          (e i).symm ⟨z.1 i, hv⟩ else 0)).1) = z.1 i
      rw [dif_pos hz]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨z.1 i, hz⟩)
  }⟩⟩

end OMA.P_arxiv_2403_10727_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2403_10727_R1_H2_R1.H2 := by
  intro R _ B ι G hG
  exact OMA.P_arxiv_2403_10727_R1_H2_R1_H2.prod_isGorensteinProjective R (B →₀ R)
    (DirectSum ι (fun i => G i))
    (OMA.P_arxiv_2403_10727_R1_H2_R1_H2.projective_isGorensteinProjective R (B →₀ R))
    (OMA.P_arxiv_2403_10727_R1_H2_R1_H2.directSum_isGorensteinProjective R (fun i => G i) hG)
