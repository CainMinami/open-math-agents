import OMAStatements.S_arxiv_2610_34398_c2
import Mathlib

open scoped TensorProduct

namespace W34398
open OMA.S_arxiv_2610_34398_c2

section lift
variable {R : Type} [Ring R]

/-- Maps out of a τ-rigid module lift along surjections whose kernel is a quotient of a power of it. -/
lemma lift {M : Type} [AddCommGroup M] [Module R M] (hM : TauRigid R M) {E N : Type}
    [AddCommGroup E] [Module R E] [AddCommGroup N] [Module R N] {κ : Type} [Fintype κ]
    (q : E →ₗ[R] N) (hq : Function.Surjective q) (p : (κ → M) →ₗ[R] E)
    (hp : LinearMap.range p = LinearMap.ker q) (f : M →ₗ[R] N) : ∃ s : M →ₗ[R] E, q ∘ₗ s = f := by
  let P : Submodule R (E × M) :=
    LinearMap.ker (q ∘ₗ LinearMap.fst R E M - f ∘ₗ LinearMap.snd R E M)
  have hP : ∀ z : E × M, z ∈ P ↔ q z.1 = f z.2 := fun z => by
    simp [P, sub_eq_zero]
  let e := LinearEquiv.funCongrLeft R M (Fintype.equivFin κ)
  have hpq : ∀ x, q (p x) = 0 := fun x => by
    have : p x ∈ LinearMap.ker q := hp ▸ LinearMap.mem_range_self p x
    exact this
  let p' : (Fin (Fintype.card κ) → M) →ₗ[R] P :=
    LinearMap.codRestrict P (LinearMap.inl R E M ∘ₗ p ∘ₗ e.toLinearMap) (fun x => by
      rw [hP]; simp [hpq])
  obtain ⟨s, hs⟩ := hM P (Fintype.card κ) (LinearMap.snd R E M ∘ₗ P.subtype) p' (by
      intro m
      obtain ⟨x, hx⟩ := hq (f m)
      exact ⟨⟨(x, m), (hP _).2 hx⟩, rfl⟩) (by
      ext ⟨⟨x, m⟩, hz⟩
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, hy⟩
        rw [← hy]; rfl
      · intro h
        have h : m = 0 := h
        subst h
        have hx : x ∈ LinearMap.ker q := by
          have := (hP _).1 hz
          simpa using this
        rw [← hp] at hx
        obtain ⟨y, rfl⟩ := hx
        refine ⟨e.symm y, Subtype.ext ?_⟩
        show ((p (e (e.symm y)), (0 : M)) : E × M) = _
        rw [LinearEquiv.apply_symm_apply])
  refine ⟨LinearMap.fst R E M ∘ₗ P.subtype ∘ₗ s, ?_⟩
  ext m
  have h1 := (hP _).1 (s m).2
  have h2 : (s m).1.2 = m := LinearMap.congr_fun hs m
  rw [h2] at h1
  exact h1

end lift

section abs
variable {R B : Type} [Ring R] [Ring B] (π : R →+* B) (ι : B →+* R) (hπι : ∀ b, π (ι b) = b)

lemma desc {S T : Type} [Ring S] [Ring T] (π : S →+* T) (ι : T →+* S) (hπι : ∀ b, π (ι b) = b)
    {L M N : Type} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module T M]
    [AddCommGroup N] [Module T N] (r : L →ₛₗ[π] M) (hr : Function.Surjective r)
    (s : L →+ N) (hs : ∀ (b : T) x, s (ι b • x) = b • s x) (h0 : ∀ x, r x = 0 → s x = 0) :
    ∃ t : M →ₗ[T] N, ∀ x, t (r x) = s x := by
  have hw : ∀ x y, r x = r y → s x = s y := fun x y h => by
    have := h0 (x - y) (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have ht : ∀ x, s (Function.surjInv hr (r x)) = s x := fun x =>
    hw _ _ (Function.surjInv_eq hr _)
  refine ⟨⟨⟨fun m => s (Function.surjInv hr m), fun m m' => ?_⟩, fun b m => ?_⟩, ht⟩
  · obtain ⟨x, rfl⟩ := hr m
    obtain ⟨y, rfl⟩ := hr m'
    rw [← map_add, ht, ht, ht, map_add]
  · obtain ⟨x, rfl⟩ := hr m
    have : b • r x = r (ι b • x) := by rw [map_smulₛₗ, hπι]
    show s (Function.surjInv hr (b • r x)) = b • s (Function.surjInv hr (r x))
    rw [this, ht, ht, hs]

include hπι

lemma red_unique {L M M' : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module B M]
    [AddCommGroup M'] [Module B M'] (h : IsReduction π L M) (h' : IsReduction π L M') :
    Nonempty (M ≃ₗ[B] M') := by
  obtain ⟨r, hr, hk⟩ := h
  obtain ⟨r', hr', hk'⟩ := h'
  obtain ⟨t, ht⟩ := desc π ι hπι r hr r'.toAddMonoidHom
    (fun b x => by simp [hπι]) (fun x hx => (hk' x).2 ((hk x).1 hx))
  obtain ⟨t', ht'⟩ := desc π ι hπι r' hr' r.toAddMonoidHom
    (fun b x => by simp [hπι]) (fun x hx => (hk x).2 ((hk' x).1 hx))
  refine ⟨LinearEquiv.ofLinear t t' ?_ ?_⟩
  · ext m
    obtain ⟨x, rfl⟩ := hr' m
    have := ht' x
    simp only [LinearMap.toAddMonoidHom_coe] at this
    simp only [LinearMap.comp_apply, this, ht, LinearMap.toAddMonoidHom_coe, LinearMap.id_apply]
  · ext m
    obtain ⟨x, rfl⟩ := hr m
    have := ht x
    simp only [LinearMap.toAddMonoidHom_coe] at this
    simp only [LinearMap.comp_apply, this, ht', LinearMap.toAddMonoidHom_coe, LinearMap.id_apply]

lemma red_rigid {L M : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module B M]
    (hL : TauRigid R L) (h : IsReduction π L M) : TauRigid B M := by
  intro E _ _ n q p hq hp
  obtain ⟨r, hr, hk⟩ := h
  letI : Module R E := Module.compHom E π
  letI : Module R M := Module.compHom M π
  have eE : ∀ (a : R) (x : E), a • x = π a • x := fun _ _ => rfl
  have eM : ∀ (a : R) (x : M), a • x = π a • x := fun _ _ => rfl
  let q' : E →ₗ[R] M := ⟨q.toAddHom, fun a x => q.map_smul (π a) x⟩
  let r' : L →ₗ[R] M := ⟨r.toAddHom, fun a x => r.map_smulₛₗ a x⟩
  let p' : (Fin n → L) →ₗ[R] E := ⟨⟨fun x => p (fun i => r (x i)), fun x y => by
      rw [← map_add]; congr 1; ext i; simp⟩, fun a x => by
      show p _ = π a • p _
      rw [← map_smul]; congr 1; ext i; simp⟩
  obtain ⟨s, hs⟩ := lift hL q' hq p' (by
    ext x
    have hx : x ∈ LinearMap.range p ↔ x ∈ LinearMap.ker q := by rw [hp]
    have h2 : x ∈ LinearMap.ker q' ↔ x ∈ LinearMap.ker q := Iff.rfl
    rw [h2, ← hx]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      choose z hz using fun i => hr (y i)
      exact ⟨z, congrArg p (funext hz)⟩) r'
  have hs' : ∀ x, q (s x) = r x := fun x => LinearMap.congr_fun hs x
  obtain ⟨t, ht⟩ := desc π ι hπι r hr s.toAddMonoidHom
    (fun b x => by
      show s (ι b • x) = b • s x
      rw [map_smul, eE, hπι]) (fun x hx => by
      show s x = 0
      refine Submodule.smul_induction_on ((hk x).1 hx) (fun a ha y _ => ?_) (fun y z hy hz => ?_)
      · rw [map_smul, eE, (RingHom.mem_ker).1 ha, zero_smul]
      · rw [map_add, hy, hz, add_zero])
  refine ⟨t, ?_⟩
  ext m
  obtain ⟨x, rfl⟩ := hr m
  show q (t (r x)) = r x
  rw [ht]; exact hs' x

lemma ex_red (L : Type) [AddCommGroup L] [Module R L] (hL : Module.Finite R L) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module B M), Module.Finite B M ∧ IsReduction π L M := by
  let Q : Submodule R L := RingHom.ker π • ⊤
  letI : Module B (L ⧸ Q) := Module.compHom (L ⧸ Q) ι
  have e : ∀ (b : B) (x : L ⧸ Q), b • x = ι b • x := fun _ _ => rfl
  have hs : Function.Surjective π := fun b => ⟨ι b, hπι b⟩
  haveI : RingHomSurjective π := ⟨hs⟩
  let r : L →ₛₗ[π] L ⧸ Q := ⟨Q.mkQ.toAddHom, fun a x => by
    show Q.mkQ (a • x) = ι (π a) • Q.mkQ x
    rw [← map_smul, ← sub_eq_zero, ← map_sub, ← sub_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, hπι, sub_self]) trivial⟩
  have hr : Function.Surjective r := Submodule.mkQ_surjective Q
  exact ⟨L ⧸ Q, inferInstance, inferInstance, Module.Finite.of_surjective r hr, r, hr,
    fun x => Submodule.Quotient.mk_eq_zero Q⟩

/-- Extension of scalars along `ι`. -/
lemma ex_ind (M : Type) [AddCommGroup M] [Module B M] :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module R L) (j : M →ₛₗ[ι] L),
      Submodule.span R (Set.range j) = ⊤ ∧
      ∀ (X : Type) [AddCommGroup X] [Module R X] (f : M →ₛₗ[ι] X),
        ∃ g : L →ₗ[R] X, ∀ m, g (j m) = f m := by
  let S : Submodule R (R ⊗[ℤ] M) := Submodule.span R
    {z | ∃ (b : B) (m : M), z = (ι b) ⊗ₜ[ℤ] m - (1 : R) ⊗ₜ[ℤ] (b • m)}
  let j : M →ₛₗ[ι] (R ⊗[ℤ] M) ⧸ S := ⟨⟨fun m => S.mkQ ((1 : R) ⊗ₜ m), fun m m' => by
      rw [TensorProduct.tmul_add, map_add]⟩, fun b m => by
      show S.mkQ _ = ι b • S.mkQ _
      rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine Submodule.subset_span ⟨b, m, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
  have hj : ∀ m, j m = S.mkQ ((1 : R) ⊗ₜ m) := fun _ => rfl
  refine ⟨(R ⊗[ℤ] M) ⧸ S, inferInstance, inferInstance, j, ?_, fun X _ _ f => ?_⟩
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := S.mkQ_surjective x
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a m =>
      have : a ⊗ₜ[ℤ] m = a • ((1 : R) ⊗ₜ[ℤ] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul, ← hj]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  · let F : R ⊗[ℤ] M →ₗ[R] X := TensorProduct.AlgebraTensorModule.lift
      (R := ℤ) (A := R) (M := R) (N := M) (P := X)
      ((LinearMap.toSpanSingleton R (M →ₗ[ℤ] X) f.toAddMonoidHom.toIntLinearMap))
    have hF : ∀ a m, F (a ⊗ₜ m) = a • f m := fun a m => rfl
    refine ⟨S.liftQ F (Submodule.span_le.2 ?_), fun m => ?_⟩
    · rintro _ ⟨b, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hF, hF, map_smulₛₗ, one_smul, sub_self]
    · rw [hj, Submodule.mkQ_apply, Submodule.liftQ_apply, hF, one_smul]

lemma ex_lift {κ : Type} [Fintype κ] (z : κ → R) (hz : ∀ l b, ι b * z l = z l * ι b)
    (hz' : ∀ a : R, ∃ c : κ → B, a = ∑ l, z l * ι (c l))
    (M : Type) [AddCommGroup M] [Module B M] (hfin : Module.Finite B M) (hM : TauRigid B M) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module R L),
      Module.Finite R L ∧ TauRigid R L ∧ IsReduction π L M := by
  obtain ⟨L, _, _, j, hj, hu⟩ := ex_ind π ι hπι M
  refine ⟨L, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hfin.1
    classical
    refine ⟨S.image j, ?_⟩
    rw [eq_top_iff, ← hj, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span B (S : Set M) := hS ▸ trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
  · intro E _ _ n q p hq hp
    letI : Module B E := Module.compHom E ι
    letI : Module B L := Module.compHom L ι
    have eE : ∀ (b : B) (x : E), b • x = ι b • x := fun _ _ => rfl
    let q' : E →ₗ[B] L := ⟨q.toAddHom, fun b x => q.map_smul (ι b) x⟩
    let j' : M →ₗ[B] L := ⟨j.toAddHom, fun b x => j.map_smulₛₗ b x⟩
    let p' : (Fin n × κ → M) →ₗ[B] E := ⟨⟨fun x => ∑ i, ∑ l, z l • p (Pi.single i (j (x (i, l)))),
      fun x y => by
        simp only [Pi.add_apply, map_add, Pi.single_add, smul_add, Finset.sum_add_distrib]⟩,
      fun b x => by
        simp only [Pi.smul_apply, map_smulₛₗ, RingHom.id_apply, eE, Finset.smul_sum, smul_smul, hz]
        simp only [Pi.single_smul, map_smul, smul_smul]⟩
    have hp' : ∀ x, p' x = ∑ i, ∑ l, z l • p (Pi.single i (j (x (i, l)))) := fun _ => rfl
    let T : (κ → M) →+ L := ⟨⟨fun m => ∑ l, z l • j (m l), by simp⟩, fun m m' => by
      simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]⟩
    have hT : ∀ (x : L) (a : R), a • x ∈ T.range := by
      intro x
      have hx : x ∈ Submodule.span R (Set.range j) := hj ▸ trivial
      induction hx using Submodule.span_induction with
      | zero => intro a; rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => intro a; rw [smul_add]; exact add_mem (hx a) (hy a)
      | mem x hx =>
        intro a
        obtain ⟨m, rfl⟩ := hx
        obtain ⟨c, hc⟩ := hz' a
        refine ⟨fun l => c l • m, ?_⟩
        show ∑ l, z l • j (c l • m) = a • j m
        rw [hc, Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smulₛₗ, mul_smul]
      | smul b x _ hx => intro a; rw [smul_smul]; exact hx _
    have hT' : ∀ x : L, ∃ m : κ → M, ∑ l, z l • j (m l) = x := fun x => by
      have := hT x 1
      rwa [one_smul] at this
    obtain ⟨s, hs⟩ := lift hM q' hq p' (by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        show q (p' y) = 0
        rw [hp', map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        have : p (Pi.single i (j (y (i, l)))) ∈ LinearMap.ker q := hp ▸ LinearMap.mem_range_self p _
        rw [map_smul, LinearMap.mem_ker.1 this, smul_zero]
      · intro hx
        have hx : x ∈ LinearMap.ker q := hx
        rw [← hp] at hx
        obtain ⟨y, rfl⟩ := hx
        choose m hm using fun i => hT' (y i)
        refine ⟨fun il => m il.1 il.2, ?_⟩
        rw [hp']
        have h1 : y = ∑ i, Pi.single i (y i) := (Finset.univ_sum_single y).symm
        conv_rhs => rw [h1, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hm i]
        have h2 : (Pi.single i (∑ l, z l • j (m i l)) : Fin n → L) =
            ∑ l, z l • Pi.single i (j (m i l)) := by
          have := map_sum (LinearMap.single R (fun _ : Fin n => L) i)
            (fun l => z l • j (m i l)) Finset.univ
          simp only [map_smul] at this
          exact this
        rw [h2, map_sum]
        simp only [map_smul]) j'
    have hs' : ∀ m, q (s m) = j m := fun m => LinearMap.congr_fun hs m
    obtain ⟨g, hg⟩ := hu E ⟨s.toAddHom, fun b x => s.map_smul b x⟩
    refine ⟨g, LinearMap.ext_on hj ?_⟩
    rintro _ ⟨m, rfl⟩
    show q (g (j m)) = j m
    rw [hg]; exact hs' m
  · letI : Module R M := Module.compHom M π
    have eM : ∀ (a : R) (x : M), a • x = π a • x := fun _ _ => rfl
    obtain ⟨g, hg⟩ := hu M ⟨AddHom.id M, fun b x => by
      show b • x = π (ι b) • x
      rw [hπι]⟩
    have hg : ∀ m, g (j m) = m := hg
    refine ⟨⟨g.toAddHom, fun a x => g.map_smul a x⟩, fun m => ⟨j m, hg m⟩, fun x => ?_⟩
    show g x = 0 ↔ _
    have key : ∀ x : L, x - j (g x) ∈ RingHom.ker π • (⊤ : Submodule R L) := by
      intro x
      have hx : x ∈ Submodule.span R (Set.range j) := hj ▸ trivial
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero, map_zero, sub_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        rw [hg, sub_self]; exact zero_mem _
      | smul a x _ hx =>
        have : a • x - j (g (a • x)) = a • (x - j (g x)) + (a - ι (π a)) • j (g x) := by
          rw [map_smul, eM, map_smulₛₗ, smul_sub, sub_smul]; abel
        rw [this]
        refine add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem_smul ?_ trivial)
        rw [RingHom.mem_ker, map_sub, hπι, sub_self]
    constructor
    · intro h
      have := key x
      rwa [h, map_zero, sub_zero] at this
    · intro h
      refine Submodule.smul_induction_on h (fun a ha y _ => ?_) (fun y z hy hz => ?_)
      · rw [map_smul, eM, (RingHom.mem_ker).1 ha, zero_smul]
      · rw [map_add, hy, hz, add_zero]

omit hπι in
lemma mkm {L L' M : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    [AddCommGroup M] [Module B M] (r : L →ₛₗ[π] M) (r' : L' →ₛₗ[π] M)
    (hr' : Function.Surjective r')
    (hk' : ∀ x, r' x = 0 ↔ x ∈ RingHom.ker π • (⊤ : Submodule R L')) (Q : Submodule R L') (w : R)
    (h1 : ∀ y ∈ RingHom.ker π • (⊤ : Submodule R L'), w • y ∈ Q)
    (h2 : ∀ (a : R) (y : L'), (w * a - a * w) • y ∈ Q) :
    ∃ p : L →ₗ[R] L' ⧸ Q, ∀ x y, r x = r' y → p x = Q.mkQ (w • y) := by
  have hw : ∀ y y', r' y = r' y' → Q.mkQ (w • y) = Q.mkQ (w • y') := fun y y' h => by
    rw [← sub_eq_zero, ← map_sub, ← smul_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h1 _ ((hk' _).1 (by rw [map_sub, h, sub_self]))
  have hx : ∀ x y, r x = r' y → Q.mkQ (w • Function.surjInv hr' (r x)) = Q.mkQ (w • y) :=
    fun x y h => hw _ _ (by rw [Function.surjInv_eq hr', h])
  refine ⟨⟨⟨fun x => Q.mkQ (w • Function.surjInv hr' (r x)), fun x x' => ?_⟩, fun a x => ?_⟩, hx⟩
  · rw [← map_add, ← smul_add]
    exact hx _ _ (by rw [map_add, map_add, Function.surjInv_eq hr', Function.surjInv_eq hr'])
  · show Q.mkQ _ = a • Q.mkQ _
    rw [hx (a • x) (a • Function.surjInv hr' (r x))
      (by rw [map_smulₛₗ, map_smulₛₗ, Function.surjInv_eq hr']), ← map_smul, ← sub_eq_zero, ← map_sub,
      smul_smul, smul_smul, ← sub_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h2 _ _

lemma ex_surj (hW : ∀ j : ℕ, ∃ (κ : Type) (_ : Fintype κ) (w : κ → R),
      (∀ l, w l ∈ RingHom.ker π ^ j) ∧ (∀ l b, ι b * w l = w l * ι b) ∧
      RingHom.ker π ^ j ≤ Ideal.span (Set.range w))
    (N : ℕ) (hN : RingHom.ker π ^ N = ⊥)
    {L L' M : Type} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    [AddCommGroup M] [Module B M] (hL : TauRigid R L)
    (h : IsReduction π L M) (h' : IsReduction π L' M) :
    ∃ f : L →ₗ[R] L', Function.Surjective f := by
  classical
  obtain ⟨r, hr, hk⟩ := h
  obtain ⟨r', hr', hk'⟩ := h'
  have step : ∀ j : ℕ, ∃ f : L →ₗ[R] L' ⧸ (RingHom.ker π ^ (j + 1) • (⊤ : Submodule R L')),
      ∀ x y, f x = Submodule.mkQ _ y → r x = r' y := by
    intro j
    induction j with
    | zero =>
      obtain ⟨p, hp⟩ := mkm π r r' hr' hk' (RingHom.ker π ^ (0 + 1) • (⊤ : Submodule R L')) 1
        (fun y hy => by rw [one_smul, zero_add, Submodule.pow_one]; exact hy)
        (fun a y => by rw [one_mul, mul_one, sub_self, zero_smul]; exact zero_mem _)
      refine ⟨p, fun x y h => ?_⟩
      obtain ⟨y', hy'⟩ := hr' (r x)
      rw [hp x y' hy'.symm, one_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, zero_add, Submodule.pow_one, ← hk', map_sub, sub_eq_zero] at h
      rw [← hy', h]
    | succ j ih =>
      obtain ⟨κ, _, w, hw1, hw2, hw3⟩ := hW (j + 1)
      set Q : Submodule R L' := RingHom.ker π ^ (j + 1 + 1) • ⊤ with hQ
      set Q' : Submodule R L' := RingHom.ker π ^ (j + 1) • ⊤ with hQ'
      obtain ⟨f, hf⟩ := ih
      have hQQ : Q ≤ Q' := Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
      have hp : ∀ l, ∃ p : L →ₗ[R] L' ⧸ Q, ∀ x y, r x = r' y → p x = Q.mkQ (w l • y) := by
        intro l
        refine mkm π r r' hr' hk' Q (w l) (fun y hy => ?_) (fun a y => ?_)
        · rw [hQ, Submodule.pow_succ, Submodule.mul_smul]
          exact Submodule.smul_mem_smul (hw1 l) hy
        · refine Submodule.smul_mem_smul ?_ trivial
          have hi : a - ι (π a) ∈ RingHom.ker π := by
            rw [RingHom.mem_ker, map_sub, hπι, sub_self]
          have e : w l * a - a * w l = w l * (a - ι (π a)) - (a - ι (π a)) * w l := by
            rw [mul_sub, sub_mul, hw2]; abel
          rw [e]
          refine sub_mem ?_ ?_
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul (hw1 l) hi
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hi (hw1 l)
      choose p hp using hp
      let P : (κ → L) →ₗ[R] L' ⧸ Q := ∑ l, (p l) ∘ₗ LinearMap.proj l
      have hP : ∀ x, P x = ∑ l, p l (x l) := fun x => by
        simp [P, LinearMap.sum_apply]
      have hPs : ∀ l x, P (Pi.single l x) = p l x := fun l x => by
        rw [hP, Finset.sum_eq_single l]
        · rw [Pi.single_eq_same]
        · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero]
        · simp
      obtain ⟨s, hs⟩ := lift hL (Submodule.factor hQQ) (Submodule.factor_surjective hQQ) P (by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          rw [hP]
          refine sum_mem fun l _ => ?_
          obtain ⟨y, hy⟩ := hr' (r (x l))
          rw [hp l _ y hy.symm, LinearMap.mem_ker]
          rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul (hw1 l) trivial
        · intro x hx
          obtain ⟨y, rfl⟩ := Q.mkQ_surjective x
          have hy : y ∈ Q' := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Submodule.factor_mk hQQ]
            exact hx
          refine Submodule.smul_induction_on hy (fun a ha n _ => ?_) (fun u v hu hv => ?_)
          · have ha' := hw3 ha
            clear ha
            induction ha' using Submodule.span_induction with
            | zero => rw [zero_smul, map_zero]; exact zero_mem _
            | add a b _ _ ha hb => rw [add_smul, map_add]; exact add_mem ha hb
            | smul c a _ ha => rw [smul_eq_mul, mul_smul, map_smul]; exact Submodule.smul_mem _ _ ha
            | mem a ha =>
              obtain ⟨l, rfl⟩ := ha
              obtain ⟨t, ht⟩ := hr (r' n)
              exact ⟨Pi.single l t, by rw [hPs]; exact hp l t n ht⟩
          · rw [map_add]; exact add_mem hu hv) f
      refine ⟨s, fun x y h => hf x y ?_⟩
      rw [← hs, LinearMap.comp_apply, h]
      rfl
  obtain ⟨f, hf⟩ := step N
  have hbot : RingHom.ker π ^ (N + 1) • (⊤ : Submodule R L') = ⊥ := by
    rw [Submodule.pow_succ, hN, Ideal.bot_mul, Submodule.bot_smul]
  let g : L →ₗ[R] L' := (Submodule.quotEquivOfEqBot _ hbot).toLinearMap ∘ₗ f
  have hg : ∀ x, r x = r' (g x) := fun x => hf x _ (by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (f x)
    show f x = Submodule.mkQ _ ((Submodule.quotEquivOfEqBot _ hbot) (f x))
    rw [← hy]; rfl)
  refine ⟨g, LinearMap.range_eq_top.1 ?_⟩
  have h1 : ∀ y : L', ∃ x, y - g x ∈ RingHom.ker π • (⊤ : Submodule R L') := fun y => by
    obtain ⟨x, hx⟩ := hr (r' y)
    exact ⟨x, (hk' _).1 (by rw [map_sub, ← hg, hx, sub_self])⟩
  have h2 : ∀ j : ℕ, (⊤ : Submodule R L') ≤ LinearMap.range g ⊔ RingHom.ker π ^ j • ⊤ := by
    intro j
    induction j with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact le_sup_right
    | succ j ih =>
      refine ih.trans (sup_le le_sup_left (Submodule.smul_le.2 fun a ha n _ => ?_))
      obtain ⟨x, hx⟩ := h1 n
      have : a • n = g (a • x) + a • (n - g x) := by rw [map_smul, smul_sub]; abel
      rw [this]
      refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
      rw [Submodule.pow_succ, Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha hx
  have h3 := h2 N
  rw [hN, Submodule.bot_smul, sup_bot_eq] at h3
  exact top_le_iff.1 h3

end abs

section tensor
variable {k A : Type} (B : Type) [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (ε : A →ₐ[k] k)

lemma red_tmul (a : A) (b : B) : red B ε (a ⊗ₜ b) = ε a • b := by
  simp [red]

def iB : B →+* A ⊗[k] B := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom

lemma iB_apply (b : B) : iB (k := k) (A := A) B b = (1 : A) ⊗ₜ b := rfl

lemma red_iB (b : B) : red B ε (iB B b) = b := by
  rw [iB_apply, red_tmul, map_one, one_smul]

lemma iB_comm (a : A) (b : B) : iB (k := k) B b * (a ⊗ₜ 1) = (a ⊗ₜ 1) * iB B b := by
  rw [iB_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp

/-- The ideal generated by the `a ⊗ 1` with `a` in the `j`-th power of the kernel. -/
def S (j : ℕ) : Ideal (A ⊗[k] B) :=
  Ideal.span ((fun a : A => a ⊗ₜ[k] (1 : B)) '' (RingHom.ker ε ^ j : Ideal A))

lemma S_right (j : ℕ) {r : A ⊗[k] B} (hr : r ∈ S B ε j) (μ : A ⊗[k] B) : r * μ ∈ S B ε j := by
  induction hr using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction μ using TensorProduct.induction_on with
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y hx hy => rw [mul_add]; exact add_mem hx hy
    | tmul c b =>
      have : (a ⊗ₜ[k] (1 : B)) * (c ⊗ₜ b) = ((1 : A) ⊗ₜ b) * ((a * c) ⊗ₜ (1 : B)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a * c, Ideal.mul_mem_right _ _ ha, rfl⟩)

lemma S_mul (j : ℕ) {r s : A ⊗[k] B} (hr : r ∈ S B ε j) (hs : s ∈ S B ε 1) :
    r * s ∈ S B ε (j + 1) := by
  induction hs using Submodule.span_induction generalizing r with
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem (hx hr) (hy hr)
  | smul c x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx (S_right B ε j hr c)
  | mem x hx =>
    obtain ⟨a', ha', rfl⟩ := hx
    induction hr using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine Ideal.subset_span ⟨a * a', ?_, ?_⟩
      · rw [Submodule.pow_succ]
        rw [Submodule.pow_one] at ha'
        exact Ideal.mul_mem_mul ha ha'
      · simp [Algebra.TensorProduct.tmul_mul_tmul]

lemma ker_le : RingHom.ker (red B ε) ≤ S B ε 1 := by
  have h : ∀ x : A ⊗[k] B, x - iB B (red B ε x) ∈ S B ε 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, sub_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
    | tmul a b =>
      have : a ⊗ₜ[k] b - iB B (red B ε (a ⊗ₜ b)) =
          ((1 : A) ⊗ₜ b) * ((a - algebraMap k A (ε a)) ⊗ₜ (1 : B)) := by
        rw [red_tmul, iB_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          TensorProduct.sub_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [this]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ?_, rfl⟩)
      rw [Submodule.pow_one, SetLike.mem_coe, RingHom.mem_ker, map_sub]
      simp
  intro x hx
  have := h x
  rwa [(RingHom.mem_ker).1 hx, map_zero, sub_zero] at this

lemma pow_le (j : ℕ) : RingHom.ker (red B ε) ^ j ≤ S B ε j := by
  induction j with
  | zero =>
    have : (1 : A ⊗[k] B) ∈ S B ε 0 :=
      Ideal.subset_span ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial, rfl⟩
    rw [(Ideal.eq_top_iff_one _).2 this]; exact le_top
  | succ j ih =>
    rw [Submodule.pow_succ]
    exact Ideal.mul_le.2 fun r hr s hs => S_mul B ε j (ih hr) (ker_le B ε hs)

lemma mem_pow (j : ℕ) {a : A} (ha : a ∈ RingHom.ker ε ^ j) :
    a ⊗ₜ[k] (1 : B) ∈ RingHom.ker (red B ε) ^ j := by
  let inc : A →+* A ⊗[k] B := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom
  have h : ∀ j, RingHom.ker ε ^ j ≤ (RingHom.ker (red B ε) ^ j).comap inc := by
    intro j
    induction j with
    | zero => rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]; exact fun _ _ => trivial
    | succ j ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      refine Ideal.mul_le.2 fun r hr s hs => ?_
      rw [Ideal.mem_comap, map_mul]
      refine Ideal.mul_mem_mul (ih hr) ?_
      show red B ε (s ⊗ₜ 1) = 0
      rw [red_tmul, (RingHom.mem_ker).1 hs, zero_smul]
  exact h j ha

lemma ex_W [Module.Finite k A] (j : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (w : κ → A ⊗[k] B),
      (∀ l, w l ∈ RingHom.ker (red B ε) ^ j) ∧ (∀ l b, iB B b * w l = w l * iB B b) ∧
      RingHom.ker (red B ε) ^ j ≤ Ideal.span (Set.range w) := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian ((RingHom.ker ε ^ j).restrictScalars k))
  refine ⟨T, inferInstance, fun a => (a : A) ⊗ₜ 1, fun l => mem_pow B ε j ?_,
    fun l b => iB_comm B _ b, (pow_le B ε j).trans (Ideal.span_le.2 ?_)⟩
  · have : (l : A) ∈ (RingHom.ker ε ^ j).restrictScalars k :=
      hT ▸ Submodule.subset_span l.2
    exact this
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ Submodule.span k (T : Set A) := by rw [hT]; exact ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp only [TensorProduct.zero_tmul]; exact zero_mem _
    | add x y _ _ hx hy => simp only [TensorProduct.add_tmul]; exact add_mem hx hy
    | smul c x _ hx =>
      have : (c • x) ⊗ₜ[k] (1 : B) = (algebraMap k (A ⊗[k] B) c) * (x ⊗ₜ 1) := by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul']
      simp only [this]
      exact Ideal.mul_mem_left _ _ hx

lemma ex_Z [Module.Finite k A] : ∃ (κ : Type) (_ : Fintype κ) (z : κ → A ⊗[k] B),
    (∀ l b, iB B b * z l = z l * iB B b) ∧
    ∀ x : A ⊗[k] B, ∃ c : κ → B, x = ∑ l, z l * iB B (c l) := by
  let e := Module.finBasis k A
  refine ⟨Fin (Module.finrank k A), inferInstance, fun l => e l ⊗ₜ 1, fun l b => iB_comm B _ b,
    fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]⟩
  | tmul a b =>
    refine ⟨fun l => e.repr a l • b, ?_⟩
    conv_lhs => rw [← e.sum_repr a, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [iB_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul]

end tensor
end W34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398_c2.main := by
  intro k A B _ _ _ _ _ _ _ ε hε
  have hπι := W34398.red_iB (k := k) (A := A) B ε
  refine ⟨fun L _ _ hL hr => ?_, fun L M M' _ _ _ _ _ _ h h' => ?_, fun M _ _ hM hr => ?_,
    fun L L' M _ _ _ _ _ _ hL hL' hr hr' h h' => ?_⟩
  · obtain ⟨M, i1, i2, h1, h2⟩ := W34398.ex_red _ _ hπι L hL
    exact ⟨M, i1, i2, h1, W34398.red_rigid _ _ hπι hr h2, h2⟩
  · exact W34398.red_unique _ _ hπι h h'
  · obtain ⟨κ, _, z, hz, hz'⟩ := W34398.ex_Z (k := k) (A := A) B
    exact W34398.ex_lift _ _ hπι z hz hz' M hM hr
  · obtain ⟨N, hN⟩ := hε
    have hN' : RingHom.ker (OMA.S_arxiv_2610_34398_c2.red B ε) ^ N = ⊥ := by
      rw [eq_bot_iff]
      refine (W34398.pow_le B ε N).trans (Ideal.span_le.2 ?_)
      rintro _ ⟨a, ha, rfl⟩
      rw [hN] at ha
      have ha : a = 0 := ha
      simp [ha]
    have hW := W34398.ex_W B ε
    obtain ⟨f, hf⟩ := W34398.ex_surj _ _ hπι hW N hN' hr h h'
    obtain ⟨g, hg⟩ := W34398.ex_surj _ _ hπι hW N hN' hr' h' h
    have : IsNoetherian (A ⊗[k] B) (A ⊗[k] B) := isNoetherian_of_tower k inferInstance
    have : IsNoetherian (A ⊗[k] B) L := isNoetherian_of_isNoetherianRing_of_finite _ _
    have hgf := IsNoetherian.injective_of_surjective_endomorphism (g ∘ₗ f) (hg.comp hf)
    exact ⟨LinearEquiv.ofBijective f ⟨Function.Injective.of_comp hgf, hf⟩⟩
