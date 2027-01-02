import OMAStatements.S_mo_238636_c2
import Mathlib

/-!
The class is y ↦ y · s(v). If it vanishes for all v, complete reducibility over 𝔩 gives an 𝔩-map h : F → N with
y · s(v) = y · h(v); then s - h is a 𝔭-map, and it extends to M_𝔭(F) because M_𝔭(F) is induced.
-/

namespace ExtOne

open OMA.S_mo_238636_c2
open scoped TensorProduct

local instance (A : Type) [Ring A] : LieRing A := LieRing.ofAssociativeRing

section lifting

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

lemma lift_ss {A Q F : Type} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
    [AddCommGroup Q] [Module K Q] [LieRingModule L Q] [LieModule K L Q]
    [AddCommGroup F] [Module K F] [LieRingModule L F] [LieModule K L F]
    (hA : ComplementedLattice (LieSubmodule K L A)) (q : A →ₗ⁅K, L⁆ Q) (φ : F →ₗ⁅K, L⁆ Q)
    (h : ∀ v, ∃ a, q a = φ v) : ∃ ψ : F →ₗ⁅K, L⁆ A, ∀ v, q (ψ v) = φ v := by
  obtain ⟨C, hC⟩ := hA.exists_isCompl q.ker
  have hinj : ∀ a ∈ C, ∀ b ∈ C, q a = q b → a = b := by
    intro a ha b hb hab
    have h1 : a - b ∈ q.ker ⊓ C := by
      refine ⟨?_, C.sub_mem ha hb⟩
      change a - b ∈ q.ker
      rw [LieModuleHom.mem_ker, map_sub, hab, sub_self]
    rw [hC.inf_eq_bot, LieSubmodule.mem_bot] at h1
    exact sub_eq_zero.1 h1
  have hex : ∀ v, ∃ a ∈ C, q a = φ v := by
    intro v
    obtain ⟨a, ha⟩ := h v
    have : a ∈ q.ker ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨k, hk, c, hc, rfl⟩ := LieSubmodule.mem_sup _ _ _ |>.1 this
    refine ⟨c, hc, ?_⟩
    rw [← ha, map_add, (LieModuleHom.mem_ker).1 hk, zero_add]
  choose ψ hψ hq using hex
  refine ⟨{ toFun := ψ, map_add' := ?_, map_smul' := ?_, map_lie' := ?_ }, hq⟩
  · intro a b
    exact hinj _ (hψ _) _ (C.add_mem (hψ _) (hψ _)) (by rw [hq, map_add, map_add, hq, hq])
  · intro t a
    exact hinj _ (hψ _) _ (C.smul_mem _ (hψ _)) (by
      simp only [RingHom.id_apply]; rw [hq, map_smul, map_smul, hq])
  · intro x a
    exact hinj _ (hψ _) _ (C.lie_mem (hψ _)) (by
      change q (ψ ⁅x, a⁆) = q ⁅x, ψ a⁆
      rw [hq, LieModuleHom.map_lie, LieModuleHom.map_lie, hq])

lemma compl_sub {A B : Type} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
    [AddCommGroup B] [Module K B] [LieRingModule L B] [LieModule K L B]
    (hA : ComplementedLattice (LieSubmodule K L A)) (i : B →ₗ⁅K, L⁆ A)
    (hi : Function.Injective i) : ComplementedLattice (LieSubmodule K L B) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨C, hC⟩ := hA.exists_isCompl (W.map i)
  refine ⟨C.comap i, ?_, ?_⟩
  · rw [disjoint_iff, LieSubmodule.eq_bot_iff]
    intro b hb
    have h1 : i b ∈ W.map i ⊓ C := ⟨(LieSubmodule.mem_map _).2 ⟨b, hb.1, rfl⟩, hb.2⟩
    rw [hC.inf_eq_bot, LieSubmodule.mem_bot] at h1
    exact hi (by rw [h1, map_zero])
  · rw [codisjoint_iff, eq_top_iff]
    intro b _
    have h1 : i b ∈ W.map i ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨k, hk, c, hc, hkc⟩ := LieSubmodule.mem_sup _ _ _ |>.1 h1
    obtain ⟨w, hw, rfl⟩ := (LieSubmodule.mem_map _).1 hk
    refine LieSubmodule.mem_sup _ _ _ |>.2 ⟨w, hw, b - w, ?_, by abel⟩
    change i (b - w) ∈ C
    rw [map_sub, ← hkc, add_sub_cancel_left]; exact hc

end lifting

section induced

variable {K G : Type} [Field K] [LieRing G] [LieAlgebra K G]

lemma uea_ind (S : Subalgebra K (UniversalEnvelopingAlgebra K G))
    (h : ∀ x : G, UniversalEnvelopingAlgebra.ι K x ∈ S) (a) : a ∈ S := by
  let j : G →ₗ⁅K⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι K x, h x⟩
      map_add' := by intro x y; apply Subtype.ext; simp only [map_add]; rfl
      map_smul' := by intro x y; apply Subtype.ext; simp only [map_smul]; rfl
      map_lie' := by intro x y; apply Subtype.ext; simp only [LieHom.map_lie]; rfl }
  have e : S.val.comp (UniversalEnvelopingAlgebra.lift K j)
      = AlgHom.id K (UniversalEnvelopingAlgebra K G) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    change ((UniversalEnvelopingAlgebra.lift K j) (UniversalEnvelopingAlgebra.ι K x) : _) =
      UniversalEnvelopingAlgebra.ι K x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  have := congrArg (fun f => f a) e
  have h2 : ((UniversalEnvelopingAlgebra.lift K j a : S) : UniversalEnvelopingAlgebra K G) = a := this
  rw [← h2]; exact (UniversalEnvelopingAlgebra.lift K j a).2

variable (p : LieSubalgebra K G) {F E : Type} [AddCommGroup F] [Module K F] [LieRingModule p F]
  [LieModule K p F] [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]

lemma gen_lie (x : p) (v : F) : ⁅(x : G), gen p F v⁆ = gen p F ⁅x, v⁆ := by
  change Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K (x : G) • (1 ⊗ₜ[K] v)) = _
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(x, v), ?_⟩)
  simp [TensorProduct.smul_tmul']

/-- Two linear maps out of the Verma module agreeing on generators and commuting with `𝔤`. -/
lemma verma_ext {A : Type} [AddCommGroup A] [Module K A] [LieRingModule G A] [LieModule K G A]
    (f g : Verma p F →ₗ⁅K, G⁆ A) (h : ∀ v, f (gen p F v) = g (gen p F v)) (m) : f m = g m := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K G) :=
    { carrier := {a | ∀ m : Verma p F, f m = g m → f (a • m) = g (a • m)}
      mul_mem' := by intro a b ha hb m hm; rw [mul_smul]; exact ha _ (hb _ hm)
      add_mem' := by
        intro a b ha hb m hm; rw [add_smul, map_add, map_add, ha m hm, hb m hm]
      algebraMap_mem' := by
        intro t m hm; rw [algebraMap_smul, map_smul, map_smul, hm] }
  have hS : ∀ a, a ∈ S := uea_ind S (by
    intro x m hm
    change f ⁅x, m⁆ = g ⁅x, m⁆
    rw [LieModuleHom.map_lie, LieModuleHom.map_lie, hm])
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  induction z using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
  | tmul a v =>
    have : (Submodule.Quotient.mk (a ⊗ₜ[K] v) : Verma p F) = a • gen p F v := by
      change _ = Submodule.Quotient.mk (a • (1 ⊗ₜ[K] v))
      simp [TensorProduct.smul_tmul']
    rw [this]; exact hS a _ (h v)

/-- Frobenius reciprocity: a `𝔭`-map `F → E` extends to the Verma module. -/
lemma verma_lift (φ : F →ₗ[K] E) (hφ : ∀ (x : p) v, φ ⁅x, v⁆ = ⁅(x : G), φ v⁆) :
    ∃ r : Verma p F →ₗ⁅K, G⁆ E, ∀ v, r (gen p F v) = φ v := by
  let ρ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K G E)
  have hρ : ∀ (x : G) (e : E), ρ (UniversalEnvelopingAlgebra.ι K x) e = ⁅x, e⁆ := by
    intro x e; simp only [ρ]; rw [UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  letI : Module (UniversalEnvelopingAlgebra K G) E := Module.compHom E ρ.toRingHom
  have hs : ∀ (a : UniversalEnvelopingAlgebra K G) (e : E), a • e = ρ a e := fun _ _ => rfl
  haveI : IsScalarTower K (UniversalEnvelopingAlgebra K G) E :=
    ⟨fun t a e => by rw [hs, hs, map_smul]; rfl⟩
  haveI : SMulCommClass K (UniversalEnvelopingAlgebra K G) E :=
    ⟨fun t a e => by rw [hs, hs, map_smul]⟩
  haveI : SMulCommClass (UniversalEnvelopingAlgebra K G) K E := SMulCommClass.symm _ _ _
  let T : (UniversalEnvelopingAlgebra K G ⊗[K] F) →ₗ[UniversalEnvelopingAlgebra K G] E :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra K G) (F →ₗ[K] E) φ)
  have hT : ∀ a v, T (a ⊗ₜ[K] v) = a • φ v := fun a v => rfl
  have hle : relations p F ≤ LinearMap.ker T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, v⟩, rfl⟩
    change T _ = 0
    rw [map_sub, hT, hT, one_smul, hs, hρ, hφ, sub_self]
  let R := (relations p F).liftQ T hle
  refine ⟨{ toFun := R, map_add' := R.map_add, map_smul' := ?_, map_lie' := ?_ }, ?_⟩
  · intro t m
    exact (R.restrictScalars K).map_smul t m
  · intro x m
    change R (UniversalEnvelopingAlgebra.ι K x • m) = _
    rw [map_smul, hs, hρ]
  · intro v
    change T (1 ⊗ₜ[K] v) = φ v
    rw [hT, one_smul]

end induced

end ExtOne

set_option maxHeartbeats 2000000 in
open ExtOne OMA.S_mo_238636_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_238636_c2.main := by
  intro K G _ _ _ p l u hlu F _ _ _ _ hF N E _ _ _ _ _ _ _ _ i π hi hπ hex hE
  have hgl : ∀ (x : l) (v : F), ⁅((x : p) : G), gen p F v⁆ = gen p F ⁅x, v⁆ :=
    fun x v => gen_lie p (x : p) v
  have hgu : ∀ (y : u) (v : F), ⁅((y : p) : G), gen p F v⁆ = 0 := by
    intro y v; rw [gen_lie p (y : p) v, hF _ y.2]
    change Submodule.Quotient.mk (1 ⊗ₜ[K] (0 : F)) = _
    rw [TensorProduct.tmul_zero]; rfl
  -- restrict everything to the Levi factor
  let πl : E →ₗ⁅K, l⁆ Verma p F :=
    { toLinearMap := (π : E →ₗ[K] Verma p F), map_lie' := fun {x e} => π.map_lie ((x : p) : G) e }
  let il : N →ₗ⁅K, l⁆ E :=
    { toLinearMap := (i : N →ₗ[K] E), map_lie' := fun {x e} => i.map_lie ((x : p) : G) e }
  let gl : F →ₗ⁅K, l⁆ Verma p F :=
    { toFun := gen p F
      map_add' := by
        intro a b; change Submodule.Quotient.mk _ = _
        rw [TensorProduct.tmul_add]; rfl
      map_smul' := by
        intro t b; change Submodule.Quotient.mk _ = _
        rw [TensorProduct.tmul_smul]; rfl
      map_lie' := fun {x v} => (hgl x v).symm }
  have hsec : ∃ s : F →ₗ⁅K, l⁆ E, ∀ v, π (s v) = gen p F v :=
    lift_ss hE πl gl (fun v => hπ _)
  refine ⟨hsec, ?_⟩
  have hker : ∀ e, π e = 0 → ∃ n, i n = e := fun e he => (hex e).1 he
  have hpi : ∀ n, π (i n) = 0 := fun n => (hex _).2 ⟨n, rfl⟩
  -- the cocycle of a section
  have hcoc : ∀ s : F →ₗ⁅K, l⁆ E, (∀ v, π (s v) = gen p F v) →
      ∃ C : F →ₗ⁅K, l⁆ Z1 u N, ∀ v (y : u), i ((C v : u →ₗ[K] N) y) = ⁅((y : p) : G), s v⁆ := by
    intro s hs
    have h1 : ∀ v (y : u), ∃ n, i n = ⁅((y : p) : G), s v⁆ := fun v y =>
      hker _ (by rw [LieModuleHom.map_lie, hs, hgu])
    choose c hc using h1
    let C0 : F → (u →ₗ[K] N) := fun v =>
      { toFun := c v
        map_add' := by
          intro a b; apply hi; rw [map_add, hc, hc, hc]
          simp
        map_smul' := by
          intro t b; apply hi; rw [map_smul, hc, hc]
          simp }
    have hC0 : ∀ v y, i (C0 v y) = ⁅((y : p) : G), s v⁆ := hc
    have hZ : ∀ v, C0 v ∈ Z1 u N := by
      intro v x y
      apply hi
      rw [map_sub, hC0]
      have a1 : i ⁅(x : p), C0 v y⁆ = ⁅((x : p) : G), i (C0 v y)⁆ := i.map_lie ((x : p) : G) _
      have a2 : i ⁅(y : p), C0 v x⁆ = ⁅((y : p) : G), i (C0 v x)⁆ := i.map_lie ((y : p) : G) _
      rw [a1, a2, hC0, hC0, ← lie_lie]
      rfl
    refine ⟨{ toFun := fun v => ⟨C0 v, hZ v⟩, map_add' := ?_, map_smul' := ?_, map_lie' := ?_ }, hc⟩
    · intro a b; apply Subtype.ext; ext y; apply hi
      change i (C0 (a + b) y) = i (C0 a y + C0 b y)
      rw [map_add, hC0, hC0, hC0, map_add, lie_add]
    · intro t b; apply Subtype.ext; ext y; apply hi
      change i (C0 (t • b) y) = i (t • C0 b y)
      rw [map_smul, hC0, hC0, map_smul, lie_smul]
    · intro x v; apply Subtype.ext; ext y; apply hi
      change i (C0 ⁅x, v⁆ y) = i (⁅(x : p), C0 v y⁆ - C0 v ⁅(x : p), y⁆)
      have a1 : i ⁅(x : p), C0 v y⁆ = ⁅((x : p) : G), i (C0 v y)⁆ := i.map_lie ((x : p) : G) _
      have a2 : s ⁅x, v⁆ = ⁅((x : p) : G), s v⁆ := s.map_lie x v
      rw [map_sub, a1, hC0, hC0, hC0, a2]
      have a3 : (((⁅(x : p), y⁆ : u) : p) : G) = ⁅((x : p) : G), ((y : p) : G)⁆ := rfl
      rw [a3, lie_lie]; abel
  obtain ⟨s, hs⟩ := hsec
  obtain ⟨C, hC⟩ := hcoc s hs
  let Θ : F →ₗ⁅K, l⁆ H1 u N :=
    { toFun := fun v => LieSubmodule.Quotient.mk (C v)
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro t b; rw [map_smul]; rfl
      map_lie' := by intro x v; rw [LieModuleHom.map_lie]; rfl }
  have hΘ0 : ∀ v, Θ v = 0 ↔ ∃ n : N, ∀ y : u, ⁅(y : p), n⁆ = (C v : u →ₗ[K] N) y := by
    intro v
    refine (LieSubmodule.Quotient.mk_eq_zero (N := B1 u N)).trans ?_
    change (C v : u →ₗ[K] N) ∈ (d0 u N).range ↔ _
    rw [LieModuleHom.mem_range]
    exact exists_congr fun n => ⟨fun h y => by rw [← h]; rfl, fun h => by ext y; exact h y⟩
  have hΘ : ∀ s' : F →ₗ⁅K, l⁆ E, (∀ v, π (s' v) = gen p F v) → ∀ v, ∃ c : Z1 u N,
      (∀ y : u, i ((c : u →ₗ[K] N) y) = ⁅((y : p) : G), s' v⁆) ∧
        Θ v = LieSubmodule.Quotient.mk c := by
    intro s' hs' v
    obtain ⟨C', hC'⟩ := hcoc s' hs'
    refine ⟨C' v, hC' v, ?_⟩
    obtain ⟨n, hn⟩ := hker (s v - s' v) (by rw [map_sub, hs, hs', sub_self])
    refine (Submodule.Quotient.eq _).2 ?_
    change ((C v : u →ₗ[K] N) - (C' v : u →ₗ[K] N)) ∈ (d0 u N).range
    rw [LieModuleHom.mem_range]
    refine ⟨n, ?_⟩
    ext y; apply hi
    change i ⁅((y : p) : G), n⁆ = i ((C v : u →ₗ[K] N) y - (C' v : u →ₗ[K] N) y)
    rw [LieModuleHom.map_lie, map_sub, hn, hC, hC', lie_sub]
  refine ⟨Θ, ⟨hΘ, ?_⟩, ?_⟩
  · constructor
    · rintro ⟨r, hr⟩
      let rl : Verma p F →ₗ⁅K, l⁆ E :=
        { toLinearMap := (r : Verma p F →ₗ[K] E)
          map_lie' := fun {x e} => r.map_lie ((x : p) : G) e }
      ext v
      obtain ⟨c, hc, hcv⟩ := hΘ (rl.comp gl) (fun v => hr _) v
      have : c = 0 := by
        apply Subtype.ext; ext y; apply hi
        rw [hc]
        change ⁅((y : p) : G), r (gen p F v)⁆ = i 0
        rw [← LieModuleHom.map_lie, hgu, map_zero, map_zero]
      rw [hcv, this]; rfl
    · intro h0
      have hN : ComplementedLattice (LieSubmodule K l N) := compl_sub hE il hi
      let q : N →ₗ⁅K, l⁆ (u →ₗ[K] N) :=
        { toLinearMap := (d0 u N : N →ₗ[K] (u →ₗ[K] N))
          map_lie' := fun {x e} => (d0 u N).map_lie (x : p) e }
      let φ : F →ₗ⁅K, l⁆ (u →ₗ[K] N) :=
        { toFun := fun v => (C v : u →ₗ[K] N)
          map_add' := by intro a b; rw [map_add]; rfl
          map_smul' := by intro t b; rw [map_smul]; rfl
          map_lie' := by intro x v; rw [LieModuleHom.map_lie]; rfl }
      obtain ⟨h, hh⟩ := lift_ss hN q φ (by
        intro v
        obtain ⟨n, hn⟩ := (hΘ0 v).1 (by rw [h0]; rfl)
        exact ⟨n, by ext y; exact hn y⟩)
      have hh' : ∀ v (y : u), ⁅((y : p) : G), h v⁆ = (C v : u →ₗ[K] N) y := fun v y =>
        congrArg (fun f : u →ₗ[K] N => f y) (hh v)
      let t : F →ₗ⁅K, l⁆ E := s - il.comp h
      have ht : ∀ v, t v = s v - i (h v) := fun v => rfl
      obtain ⟨r, hr⟩ := verma_lift p (t : F →ₗ[K] E) (by
        intro x v
        have hx : x ∈ l.toSubmodule ⊔ u.toSubmodule := by rw [hlu.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        have e1 : t ⁅a, v⁆ = ⁅(a : G), t v⁆ := t.map_lie ⟨a, ha⟩ v
        have e2 : ⁅(b : G), t v⁆ = 0 := by
          have := hh' v ⟨b, hb⟩
          change ⁅(b : G), h v⁆ = _ at this
          rw [ht, lie_sub, ← LieModuleHom.map_lie, this, hC]; exact sub_self _
        change t ⁅a + b, v⁆ = ⁅((a + b : p) : G), t v⁆
        rw [add_lie, hF b hb, add_zero, e1]
        change _ = ⁅(a : G) + (b : G), t v⁆
        rw [add_lie, e2, add_zero])
      refine ⟨r, fun m => verma_ext p (π.comp r) LieModuleHom.id (fun v => ?_) m⟩
      change π (r (gen p F v)) = gen p F v
      rw [hr]
      change π (t v) = _
      rw [ht, map_sub, hs, hpi, sub_zero]
  · rintro Θ' ⟨h1, -⟩
    ext v
    obtain ⟨c, hc, hcv⟩ := h1 s hs v
    obtain ⟨c', hc', hcv'⟩ := hΘ s hs v
    have : c = c' := by
      apply Subtype.ext; ext y; apply hi; rw [hc, hc']
    rw [hcv, hcv', this]
