import OMAStatements.S_mo_102523_c2

open OMA.S_mo_102523_c2
noncomputable section
namespace OrbitProof
variable {n m : ℕ} {G : Subgroup (GLn n)} {X : Set (Fin m → ℂ)} [MulAction G X]
  {x : X}

lemma constant_mem {D : Type} (A : Subalgebra ℂ (D → ℂ)) (c : ℂ) :
    (fun _ : D => c) ∈ A := A.algebraMap_mem c

lemma inclusion (ha : algebraic G X) : orbitAlg G X x ≤ invariants G X x := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  constructor
  · obtain ⟨d, a, b, hab⟩ := ha i
    have eq : (fun g : G => (g • x).val i) =
        ∑ j, (a j).val * (fun _ : G => (b j).val x) := by
      funext g
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact hab g x
    change (fun g : G => (g • x).val i) ∈ regular G
    rw [eq]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (a j).property (constant_mem _ _)
  · intro g h
    change ((g * h.val) • x).val i = (g • x).val i
    rw [mul_smul, show h.val • x = x from h.property]

lemma translate (ha : algebraic G X) (g : G) :
    functions X ≤ (functions X).comap (pull (fun y : X => g • y)) := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  obtain ⟨d, a, b, hab⟩ := ha i
  change (fun y : X => (g • y).val i) ∈ functions X
  have eq : (fun y : X => (g • y).val i) =
      ∑ j, (fun _ : X => (a j).val g) * (b j).val := by
    funext y
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact hab g y
  rw [eq]
  exact Subalgebra.sum_mem _ fun j _ => mul_mem (constant_mem _ _) (b j).property

lemma stable (ha : algebraic G X) (g : G) {y : X} (hy : y ∈ Z G X x) :
    g • y ∈ Z G X x := by
  intro f hf h
  apply hy (pull (fun z : X => g • z) f) (translate ha g hf)
  intro k
  change f (g • k • x) = 0
  rw [← mul_smul]
  exact h _

def orbitPt (G : Subgroup (GLn n)) (X : Set (Fin m → ℂ)) [MulAction G X]
    (x : X) (g : G) : Z G X x := ⟨g • x, fun _ _ h => h g⟩

lemma image_eq : (functions X).map (pull (fun g : G => g • x)) = orbitAlg G X x := by
  unfold functions orbitAlg
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

def restrictOrbit (G : Subgroup (GLn n)) (X : Set (Fin m → ℂ)) [MulAction G X]
    (x : X) : coord G X x →ₐ[ℂ] orbitAlg G X x :=
  ((pull (orbitPt G X x)).comp (coord G X x).val).codRestrict _ (by
    intro f
    obtain ⟨p, hp, he⟩ := Subalgebra.mem_map.mp f.property
    rw [← image_eq]
    exact Subalgebra.mem_map.mpr ⟨p, hp, congrArg (pull (orbitPt G X x)) he⟩)

lemma bij : Function.Bijective (restrictOrbit G X x) := by
  constructor
  · intro f k he
    obtain ⟨p, hp, ep⟩ := Subalgebra.mem_map.mp f.property
    obtain ⟨q, hq, eq⟩ := Subalgebra.mem_map.mp k.property
    apply Subtype.ext
    rw [← ep, ← eq]
    funext y
    apply sub_eq_zero.mp
    apply y.property (p - q) (sub_mem hp hq)
    intro g
    apply sub_eq_zero.mpr
    have h := congrFun (congrArg Subtype.val he) g
    change f.val (orbitPt G X x g) = k.val (orbitPt G X x g) at h
    rw [← ep, ← eq] at h
    exact h
  · intro f
    have hf := (image_eq (G := G) (x := x)).ge f.property
    obtain ⟨p, hp, he⟩ := Subalgebra.mem_map.mp hf
    exact ⟨⟨pull Subtype.val p, Subalgebra.mem_map.mpr ⟨p, hp, rfl⟩⟩, Subtype.ext he⟩

lemma local_iff {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (χ : S →+* ℂ) :
    IsRegularLocalRing (stalk (χ.comp e.toRingHom)) ↔ IsRegularLocalRing (stalk χ) := by
  let := RingHom.ker_isPrime χ
  let l : stalk (χ.comp e.toRingHom) ≃+* stalk χ :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime ((RingHom.ker χ).comap e)) (Localization.AtPrime (RingHom.ker χ))
      e (e.map_primeCompl_comap_eq (RingHom.ker χ))
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv l,
    fun _ => IsRegularLocalRing.of_ringEquiv l.symm⟩

lemma test (e : coord G X x ≃ₐ[ℂ] orbitAlg G X x) (y : Z G X x) :
    y.val ∈ singular G X x ↔
      excess ((point G X x y).comp e.symm.toRingEquiv.toRingHom) := by
  let : IsNoetherianRing (orbitAlg G X x) := by
    unfold orbitAlg
    rw [Algebra.adjoin_range_eq_range_aeval]
    infer_instance
  have h : y.val ∈ singular G X x ↔ ¬ IsRegularLocalRing (stalk (point G X x y)) :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.property, h⟩⟩
  rw [h, ← local_iff e.symm.toRingEquiv, IsRegularLocalRing.iff_finrank_cotangentSpace]
  rfl

variable (ha : algebraic G X) (x : X)

def shift (g : G) (y : Z G X x) : Z G X x := ⟨g • y.val, stable ha g y.property⟩

def actionMap (g : G) : coord G X x →ₐ[ℂ] coord G X x :=
  ((pull (shift ha x g)).comp (coord G X x).val).codRestrict _ (by
    intro f
    obtain ⟨p, hp, he⟩ := Subalgebra.mem_map.mp f.property
    exact Subalgebra.mem_map.mpr ⟨pull (fun z : X => g • z) p, translate ha g hp,
      congrArg (pull (shift ha x g)) he⟩)

def actionEquiv (g : G) : coord G X x ≃+* coord G X x where
  __ := (actionMap ha x g).toRingHom
  invFun := actionMap ha x g⁻¹
  left_inv f := by
    apply Subtype.ext
    funext y
    change f.val (shift ha x g (shift ha x g⁻¹ y)) = f.val y
    exact congrArg f.val (Subtype.ext (smul_inv_smul g y.val))
  right_inv f := by
    apply Subtype.ext
    funext y
    change f.val (shift ha x g⁻¹ (shift ha x g y)) = f.val y
    exact congrArg f.val (Subtype.ext (inv_smul_smul g y.val))

include ha in
lemma invariant_one (g : G) (y : X) (h : y ∈ singular G X x) :
    g • y ∈ singular G X x := by
  obtain ⟨hy, hn⟩ := h
  exact ⟨stable ha g hy, mt (local_iff (actionEquiv ha x g) (point G X x ⟨y, hy⟩)).mp hn⟩

end OrbitProof
open OrbitProof

theorem OMA.solution : type_of% @OMA.S_mo_102523_c2.main := by
  intro n m G X inst x _ _ ha hc _ _
  let e := AlgEquiv.ofBijective (restrictOrbit G X x) bij
  refine ⟨inclusion ha, ⟨e, ?_, test e⟩, ?_, ?_⟩
  · intro f g
    exact ⟨(orbitPt G X x g).property, rfl⟩
  · intro g y
    refine ⟨fun h => ?_, invariant_one ha x g y⟩
    simpa only [inv_smul_smul] using invariant_one ha x g⁻¹ (g • y) h
  · intro t y hy
    obtain ⟨g, z, _, hz, he, _⟩ := hc t 1 y
    rw [one_smul] at he
    exact ⟨z, he ▸ invariant_one ha x g y hy, hz⟩
end
