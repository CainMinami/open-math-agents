import OMAStatements.S_mo_414651_c2

open OMA.S_mo_414651_c2

namespace CubicLift

lemma comm (x y : Pic) : pair x y = pair y x := by
  simp only [pair, mul_comm]

lemma plus (x y z : Pic) : pair (x + y) z = pair x z + pair y z := by
  simp only [pair, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma scale (a : ℤ) (x y : Pic) : pair (a • x) y = a * pair x y := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, mul_sub]

lemma minus (x y z : Pic) : pair (x - y) z = pair x z - pair y z := by
  rw [sub_eq_add_neg, plus, ← neg_one_smul ℤ y, scale]
  ring

lemma square : pair K K = 3 := by decide

lemma twice (r : Root) : Function.Involutive (reflect r) := by
  intro x
  unfold reflect
  rw [plus, scale, r.property]
  module

lemma ortho (r : Root) (x y : Pic) :
    pair (reflect r x) (reflect r y) = pair x y := by
  unfold reflect
  rw [plus, scale, comm x, plus, scale, comm r.val.val (y + _), plus, scale,
    r.property, comm y x, comm r.val.val x]
  ring

def reflection (r : Root) : AutPic where
  toFun := reflect r
  invFun := reflect r
  left_inv := twice r
  right_inv := twice r
  map_add' x y := by
    unfold reflect
    rw [plus, add_smul]
    abel
  map_smul' a x := by
    change reflect r (a • x) = a • reflect r x
    unfold reflect
    rw [scale, smul_add, mul_smul]

lemma fixes (r : Root) : reflect r K = K := by
  unfold reflect
  rw [comm, r.val.property, zero_smul, add_zero]

lemma rootExists (r : Root) : ∃ w : Weyl, ∀ x : E6, (w.val x).val = reflect r x.val := by
  let s : E6 → E6 := fun x => ⟨reflect r x.val, by
    unfold reflect
    rw [plus, scale, r.val.property, x.property, mul_zero, add_zero]⟩
  have h : Function.Involutive s := fun x => Subtype.ext (twice r x.val)
  let e : Equiv.Perm E6 := ⟨s, s, h, h⟩
  have he : e ∈ Weyl := Subgroup.subset_closure ⟨r, fun _ => rfl⟩
  exact ⟨⟨e, he⟩, fun _ => rfl⟩

lemma product {s t : Equiv.Perm E6} {F G : AutPic}
    (h : Extends s F) (g : Extends t G) : Extends (s * t) (F * G) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearEquiv.mul_apply, g.1, h.1]
  · intro x y
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, h.2.1, g.2.1]
  · intro x
    rw [LinearEquiv.mul_apply, g.2.2, h.2.2, Equiv.Perm.mul_apply]

lemma inverse {s : Equiv.Perm E6} {F : AutPic} (h : Extends s F) :
    Extends s⁻¹ F.symm := by
  refine ⟨F.symm_apply_eq.mpr h.1.symm, ?_, ?_⟩
  · intro x y
    rw [← h.2.1 (F.symm x) (F.symm y), F.apply_symm_apply, F.apply_symm_apply]
  · intro x
    apply F.injective
    rw [F.apply_symm_apply, h.2.2]
    change x.val = (s (s.symm x)).val
    rw [s.apply_symm_apply]

lemma identity : Extends 1 1 := ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma existsLift (w : Weyl) : ∃ F : AutPic, Extends w.val F := by
  refine Subgroup.closure_induction (p := fun s _ => ∃ F : AutPic, Extends s F)
    ?_ ⟨1, identity⟩ ?_ ?_ w.property
  · rintro s ⟨r, hr⟩
    exact ⟨reflection r, fixes r, ortho r, fun x => (hr x).symm⟩
  · rintro s t _ _ ⟨F, h⟩ ⟨G, g⟩
    exact ⟨F * G, product h g⟩
  · rintro s _ ⟨F, h⟩
    exact ⟨F.symm, inverse h⟩

lemma formula {s : Equiv.Perm E6} {F : AutPic} (h : Extends s F) (x : Pic) :
    ∃ v : E6, v.val = (3 : ℤ) • x - pair x K • K ∧
      ∀ y : Pic, F x = y ↔ (3 : ℤ) • y = (s v).val + pair x K • K := by
  let v : E6 := ⟨(3 : ℤ) • x - pair x K • K, by
    rw [minus, scale, scale, square]
    ring⟩
  refine ⟨v, rfl, fun y => ?_⟩
  rw [← h.2.2 v]
  dsimp only [v]
  rw [map_sub, map_smul, map_smul, h.1, sub_add_cancel]
  exact ⟨fun e => by rw [e], fun e =>
    smul_right_injective Pic (by decide : (3 : ℤ) ≠ 0) e.symm⟩

lemma unique {s : Equiv.Perm E6} {F G : AutPic}
    (h : Extends s F) (g : Extends s G) : F = G := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨v, hv, a⟩ := formula h x
  obtain ⟨u, hu, b⟩ := formula g x
  have eq : v = u := Subtype.ext (hv.trans hu.symm)
  subst u
  exact (a _).mpr ((b _).mp rfl)

noncomputable def lift : Weyl →* AutPic where
  toFun w := (existsLift w).choose
  map_one' := unique (existsLift 1).choose_spec identity
  map_mul' a b := unique (existsLift (a * b)).choose_spec
    (product (existsLift a).choose_spec (existsLift b).choose_spec)

lemma lifted (w : Weyl) : Extends w.val (lift w) := (existsLift w).choose_spec

lemma faithful : Function.Injective lift := by
  intro u v h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rw [← (lifted u).2.2, ← (lifted v).2.2, h]

def move {s : Equiv.Perm E6} {F : AutPic} (h : Extends s F) (x : LineClass) :
    LineClass := ⟨F x.val, by
  constructor
  · have e := h.2.1 x.val K
    rw [h.1] at e
    exact e.trans x.property.1
  · rw [h.2.1, x.property.2]⟩

noncomputable def permLines (w : Weyl) : Equiv.Perm LineClass where
  toFun := move (lifted w)
  invFun := move (inverse (lifted w))
  left_inv x := Subtype.ext ((lift w).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((lift w).apply_symm_apply x.val)

/- 整格的生成元。H 可写作两条例外曲线与过相应两点的直线的严格变换之和。 -/
def exc (i : Fin 6) : Pic := (0, Pi.single i 1)
def H : Pic := (1, 0)

lemma exceptional (i : Fin 6) : pair (exc i) K = -1 ∧ pair (exc i) (exc i) = -1 := by
  simp [pair, exc, K, Pi.single_apply]

lemma through : pair (H - exc 0 - exc 1) K = -1 ∧
    pair (H - exc 0 - exc 1) (H - exc 0 - exc 1) = -1 := by decide

lemma decompose (x : Pic) : x = x.1 • H + ∑ i, x.2 i • exc i := by
  apply Prod.ext
  · simp [H, exc, Prod.fst_sum]
  · funext j
    simp [H, exc, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma determined {F G : AutPic} (eq : ∀ l : LineClass, F l.val = G l.val) : F = G := by
  have e (i : Fin 6) : F (exc i) = G (exc i) := eq ⟨_, exceptional i⟩
  have t : F (H - exc 0 - exc 1) = G (H - exc 0 - exc 1) := eq ⟨_, through⟩
  simp only [map_sub, e, sub_left_inj] at t
  apply LinearEquiv.ext
  intro x
  rw [decompose x]
  simp only [map_add, map_sum, map_smul, e, t]

/- 两个置换在所有差上相同，故只差平移。对 27 项求和消去平移。 -/
lemma perm_rigid (m : Fin 27 ≃ LineClass) (p q : Equiv.Perm (Fin 27))
    (h : ∀ i j, (m (p i)).val - (m (p j)).val = (m (q i)).val - (m (q j)).val)
    (i : Fin 27) : (m (p i)).val = (m (q i)).val := by
  let a := fun j => (m j).val
  have e : ∑ j, (a (p i) - a (p j)) = ∑ j, (a (q i) - a (q j)) :=
    Finset.sum_congr rfl (fun j _ => h i j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp p a, Equiv.sum_comp q a,
    sub_left_inj, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at e
  exact smul_right_injective Pic (by decide : (27 : ℕ) ≠ 0) e

variable {k : Type} [Field k] {ρ : Gal k →* Equiv.Perm (Fin 27)}
  {m : Fin 27 ≃ LineClass} {φ : Gal k →* Weyl}

lemma action (h : OnDifferences ρ m φ) (σ : Gal k) (i : Fin 27) :
    lift (φ σ) (m i).val = (m (ρ σ i)).val := by
  let p := (m.trans (permLines (φ σ))).trans m.symm
  have hp (j) : (m (p j)).val = lift (φ σ) (m j).val := by
    change (m (m.symm (permLines (φ σ) (m j)))).val = _
    rw [m.apply_symm_apply]
    rfl
  rw [← hp]
  apply perm_rigid m p (ρ σ) _ i
  intro a b
  let d : E6 := ⟨(m a).val - (m b).val, by
    rw [minus, (m a).property.1, (m b).property.1, sub_self]⟩
  rw [hp, hp, ← map_sub]
  exact ((lifted (φ σ)).2.2 d).trans (h σ a b d rfl)

lemma geom {f : OMA.S_mo_414651_c2.Cubic k} {L : Fin 27 ≃ Lines f}
    (hg : GeometricAction L ρ) (σ : Gal k) (i j : Fin 27) :
    ρ σ i = j ↔ ∀ x : Vec k, x ∈ (L i).val ↔ (fun a => σ (x a)) ∈ (L j).val := by
  constructor
  · rintro rfl
    exact hg σ i
  · intro e
    apply L.injective
    apply Subtype.ext
    apply Submodule.ext
    intro y
    have hy := (hg σ i (fun a => σ.symm (y a))).symm.trans (e (fun a => σ.symm (y a)))
    simpa only [AlgEquiv.apply_symm_apply] using hy

lemma sameKernel (h : OnDifferences ρ m φ) (σ : Gal k) : φ σ = 1 ↔ ρ σ = 1 := by
  constructor
  · intro e
    apply Equiv.ext
    intro i
    apply m.injective
    apply Subtype.ext
    rw [← action h σ i, e, map_one]
    rfl
  · intro e
    apply faithful
    rw [map_one]
    apply determined
    intro l
    obtain ⟨i, rfl⟩ := m.surjective l
    rw [action h σ i, e]
    rfl

lemma primeFrob (p : ℕ) [Fact p.Prime] : ∃ Fr : Gal (ZMod p), ∀ x, Fr x = x ^ p := by
  let f := FiniteField.frobeniusAlgHom (ZMod p) (SeparableClosure (ZMod p))
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x => ?_⟩
  change x ^ Fintype.card (ZMod p) = x ^ p
  rw [ZMod.card]

lemma frobeniusRecovery : FrobeniusRecovery lift := by
  intro p hp
  obtain ⟨Fr, hFr⟩ := primeFrob p
  refine ⟨Fr, hFr, ?_⟩
  intro f _ L ρ hg m φ h n
  have power (d : ℕ) (z : SeparableClosure (ZMod p)) : (Fr ^ d) z = z ^ (p ^ d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hFr, ih, pow_succ, pow_mul]
  have geo (i j) : ρ (Fr ^ n) i = j ↔ ∀ x : Vec (ZMod p),
      x ∈ (L i).val ↔ (fun a => x a ^ (p ^ n)) ∈ (L j).val := by
    simpa only [power] using geom hg (Fr ^ n) i j
  rw [← map_pow, ← map_pow]
  constructor
  · intro F
    constructor
    · rintro rfl i j
      rw [action h, ← geo]
      exact ⟨fun e => m.injective (Subtype.ext e), fun e => by rw [e]⟩
    · intro he
      apply determined
      intro l
      obtain ⟨i, rfl⟩ := m.surjective l
      rw [action h]
      exact (he i _).mpr ((geo i _).mp rfl)
  · rw [sameKernel h]
    constructor
    · intro e i
      exact (geo i i).mp (by rw [e]; rfl)
    · intro he
      apply Equiv.ext
      exact fun i => (geo i i).mpr (he i)

end CubicLift

open CubicLift

theorem OMA.solution : type_of% @OMA.S_mo_414651_c2.main := by
  refine ⟨rootExists, lift, faithful, ?_, ?_, fun w => formula (lifted w), frobeniusRecovery, ?_⟩
  · intro w F
    constructor
    · exact fun h => unique h (lifted w)
    · rintro rfl
      exact lifted w
  · intro w l
    exact ⟨permLines w l, rfl⟩
  · intro k _ f _ L ρ hg m φ h σ
    refine ⟨?_, ?_, sameKernel h σ⟩
    · intro F
      constructor
      · intro he
        apply determined
        intro l
        obtain ⟨i, rfl⟩ := m.surjective l
        exact (he i).trans (action h σ i).symm
      · rintro rfl
        exact action h σ
    · intro i j
      rw [action h σ i, ← geom hg σ i j]
      exact ⟨fun e => m.injective (Subtype.ext e), fun e => by rw [e]⟩
