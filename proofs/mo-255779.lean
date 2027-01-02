import OMAStatements.S_mo_255779
import Mathlib

section

open MulOpposite OMA.S_mo_255779

namespace OMA.P255779

universe u

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

section

variable {V : Type*} [AddCommGroup V] [Module A V] [Module Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]

private def X (r s : A) : V →+ cornerSub e V :=
  AddMonoidHom.mk' (fun w => ⟨(e * r) • op (s * e) • w, by rw [smul_smul, he.mul_self_mul],
    by rw [← smul_comm, smul_smul, ← op_mul, he.mul_mul_self]⟩) fun _ _ => by ext; simp [smul_add]

private lemma T (x : cornerSub e V) (r s a b : A) : (e * r) • op (s * e) • a • op b • (x : V) =
    (e * (r * a * e)) • op (e * (b * s) * e) • (x : V) := by
  conv_lhs => rw [← x.2.1, ← x.2.2]
  simp only [← smul_comm (_ : A) (_ : Aᵐᵒᵖ), smul_smul, ← op_mul, mul_assoc]

private lemma dc {n : ℕ} {a b : Fin n → A} (hab : ∑ i, a i * e * b i = 1) (w : V) :
    ∑ i, ∑ j, a i • op (b j) • (e * b i) • op (a j * e) • w = w := by
  have : ∀ i j, a i • op (b j) • (e * b i) • op (a j * e) • w =
      (a i * e * b i) • op (a j * e * b j) • w := fun i j => by
    rw [← smul_comm (e * b i) (op (b j)), smul_smul, smul_smul (op _), ← op_mul, ← mul_assoc]
  simp only [this, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, hab, op_one, one_smul]

end

variable (N : Type u) [AddCommGroup N] [Module he.Corner N] [Module he.Cornerᵐᵒᵖ N]
  [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N]

private def Sg : AddSubgroup (A →+ A →+ N) where
  carrier := {β | ∀ (c : he.Corner) x y, β (c.1 * x) y = c • β x y ∧ β x (y * c.1) = op c • β x y}
  add_mem' h g c x y := by simp [h c x y, g c x y, smul_add]
  zero_mem' c x y := by simp
  neg_mem' h c x y := by simp [h c x y]

private instance : SMul A (Sg he N) := ⟨fun a β => ⟨β.1.comp (.mulRight a), fun c x y => by
  simpa [mul_assoc] using β.2 c (x * a) y⟩⟩

private instance : SMul Aᵐᵒᵖ (Sg he N) := ⟨fun a β => ⟨(β.1.flip.comp (.mulLeft a.unop)).flip,
  fun c x y => by simpa [mul_assoc] using β.2 c x (a.unop * y)⟩⟩

@[simp] private lemma sL (a : A) (β : Sg he N) (x y : A) : (a • β).1 x y = β.1 (x * a) y := rfl

@[simp] private lemma sR (a : Aᵐᵒᵖ) (β : Sg he N) (x y : A) : (a • β).1 x y = β.1 x (a.unop * y) :=
  rfl

private instance : Module A (Sg he N) := .ofMinimalAxioms (fun _ _ _ => rfl)
  (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp [mul_assoc]) fun _ => by ext; simp

private instance : Module Aᵐᵒᵖ (Sg he N) := .ofMinimalAxioms (fun _ _ _ => rfl)
  (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp [mul_assoc]) fun _ => by ext; simp

private instance : SMulCommClass A Aᵐᵒᵖ (Sg he N) := ⟨fun _ _ _ => rfl⟩

private def cor : A →+ he.Corner :=
  AddMonoidHom.mk' (fun x => ⟨e * (x * e), x, mul_assoc _ _ _⟩) fun x y =>
    Subtype.ext (show e * ((x + y) * e) = e * (x * e) + e * (y * e) by rw [add_mul, mul_add])

private def emb (m : N) : cornerSub e (Sg he N) := by
  refine ⟨⟨((smulAddHom _ N).comp (cor he)).compl₂ (((smulAddHom he.Cornerᵐᵒᵖ N).flip m).comp
    (opAddEquiv.toAddMonoidHom.comp (cor he))), fun c x y => ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).1 c.2
    have l : cor he (c.1 * x) = c * cor he x :=
      Subtype.ext (show e * (c.1 * x * e) = c.1 * (e * (x * e)) by simp only [← mul_assoc, h1, h2])
    have r : cor he (y * c.1) = cor he y * c :=
      Subtype.ext (show e * (y * c.1 * e) = e * (y * e) * c.1 by simp only [mul_assoc, h1, h2])
    show cor he (c.1 * x) • op (cor he y) • m = c • cor he x • op (cor he y) • m ∧
      cor he x • op (cor he (y * c.1)) • m = op c • cor he x • op (cor he y) • m
    rw [l, r, mul_smul, op_mul, mul_smul, smul_comm (cor he x) (op c)]
    exact ⟨rfl, rfl⟩
  · ext x y
    exact congrArg (· • op (cor he y) • m)
      (show cor he (x * e) = cor he x from
        Subtype.ext (show e * (x * e * e) = e * (x * e) by rw [he.mul_mul_self]))
  · ext x y
    exact congrArg (cor he x • op · • m) (show cor he (e * y) = cor he y from
      Subtype.ext (show e * (e * y * e) = e * (y * e) by rw [mul_assoc e y, he.mul_self_mul]))

private def psi : cornerSub e (Sg he N) ≃+ N where
  toFun β := β.1.1 e e
  invFun := emb he N
  left_inv β := by
    have h1 : ∀ x y, β.1.1 (x * e) y = β.1.1 x y := fun x y =>
      congrArg (fun z : Sg he N => z.1 x y) β.2.1
    have h2 : ∀ x y, β.1.1 x (e * y) = β.1.1 x y := fun x y =>
      congrArg (fun z : Sg he N => z.1 x y) β.2.2
    have h3 : ∀ x y, β.1.1 (e * x) y = β.1.1 x y := fun x y =>
      (β.1.2 1 x y).1.trans (one_smul _ _)
    have h4 : ∀ x y, β.1.1 x (y * e) = β.1.1 x y := fun x y =>
      (β.1.2 1 x y).2.trans (one_smul _ _)
    ext x y
    show cor he x • op (cor he y) • β.1.1 e e = β.1.1 x y
    rw [← (β.1.2 (cor he y) e e).2, ← (β.1.2 (cor he x) e _).1]
    show β.1.1 (e * (x * e) * e) (e * (e * (y * e))) = β.1.1 x y
    simp only [mul_assoc, he.eq, h1, h2, h3, h4]
  right_inv m := by
    have : cor he e = 1 := Subtype.ext (show e * (e * e) = e by rw [he.eq, he.eq])
    show cor he e • op (cor he e) • m = m
    rw [this, op_one, one_smul, one_smul]
  map_add' _ _ := rfl

end OMA.P255779

theorem OMA.solution : type_of% @OMA.S_mo_255779.main := by
  intro A _ e he hF
  have key : (1 : A) ∈ Submodule.span A (Set.range fun p : A × A => p.1 * e * p.2) := by
    refine (Submodule.Quotient.mk_eq_zero _).1 (hF (A ⧸ _) (fun m => ?_) _)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact (Submodule.Quotient.mk_eq_zero _ (x := e * x)).2 (Submodule.subset_span ⟨(1, x), by simp⟩)
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.1 key
  choose p hp using fun i => (g i).2
  let a i := c i * (p i).1
  let b i := (p i).2
  have hab : ∑ i, a i * e * b i = 1 := by simpa only [← hp, smul_eq_mul, ← mul_assoc] using h
  refine ⟨fun W W' _ _ _ _ _ _ _ _ φ hL hR => ?_, fun N _ _ _ _ => ?_⟩
  · let f : W →+ W' := AddMonoidHom.mk'
      (fun w => ∑ i, ∑ j, a i • op (b j) • (φ (OMA.P255779.X he (b i) (a j) w) : W'))
      fun x y => by simp [smul_add, Finset.sum_add_distrib]
    have H : ∀ t t' (x : cornerSub e W), (φ (OMA.P255779.X he (t * e) (e * t') (x : W)) : W') =
        (e * (t * e)) • op (e * t' * e) • (φ x : W') := fun t t' x => by
      have hz : op (e * t' * e) • (x : W) ∈ cornerSub e W :=
        ⟨by rw [smul_comm, x.2.1], by rw [smul_smul, ← op_mul, he.mul_mul_self]⟩
      rw [hL ⟨_, t, mul_assoc _ _ _⟩ ⟨_, hz⟩ (OMA.P255779.X he (t * e) (e * t') (x : W)) rfl,
        hR ⟨_, t', rfl⟩ x ⟨_, hz⟩ rfl]
    have K : ∀ r s w, (e * r) • op (s * e) • f w = φ (OMA.P255779.X he r s w) := fun r s w => by
      have : OMA.P255779.X he r s w = ∑ i, ∑ j, OMA.P255779.X he (r * a i * e) (e * (b j * s))
          (OMA.P255779.X he (b i) (a j) w : W) := Subtype.ext <| by
        simp only [AddSubmonoidClass.coe_finsetSum]
        show (e * r) • op (s * e) • w = _
        conv_lhs => rw [← OMA.P255779.dc hab w]
        simp only [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          OMA.P255779.T (OMA.P255779.X he (b i) (a j) w) r s (a i) (b j)
      rw [this]
      simp only [f, AddMonoidHom.mk'_apply, Finset.smul_sum, map_sum,
        AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (OMA.P255779.T _ _ _ _ _).trans (H _ _ _).symm
    have E : ∀ u v : W', (∀ r s, (e * r) • op (s * e) • u = (e * r) • op (s * e) • v) → u = v :=
      fun u v h => by
        rw [← OMA.P255779.dc hab u, ← OMA.P255779.dc hab v]
        simp only [h]
    have h1 : ∀ d w, f (d • w) = d • f w := fun d w => E _ _ fun r s => by
      have : OMA.P255779.X he r s (d • w) = OMA.P255779.X he (r * d) s w := Subtype.ext
        (show (e * r) • op (s * e) • d • w = (e * (r * d)) • op (s * e) • w by
          rw [← smul_comm d, smul_smul, mul_assoc])
      rw [K, this, ← K, ← mul_assoc, mul_smul (e * r), smul_comm d]
    have h2 : ∀ d w, f (op d • w) = op d • f w := fun d w => E _ _ fun r s => by
      rw [smul_smul (op (s * e)), ← op_mul, ← mul_assoc, K, K]
      congr 2
      exact Subtype.ext
        (show (e * r) • op (s * e) • op d • w = (e * r) • op (d * s * e) • w by
          rw [smul_smul (op _), ← op_mul, mul_assoc])
    refine ⟨f, ⟨h1, h2, fun x => ?_⟩, fun g ⟨g1, g2, g3⟩ => ?_⟩
    · have e1 : OMA.P255779.X he 1 1 (x : W) = x := Subtype.ext
        (show (e * 1) • op (1 * e) • (x : W) = x by rw [mul_one, one_mul, x.2.2, x.2.1])
      have := K 1 1 x
      rwa [mul_one, one_mul, e1, ← h2, ← h1, x.2.2, x.2.1] at this
    · ext w
      refine E _ _ fun r s => ?_
      rw [K, ← g3, ← g2, ← g1]
      rfl
  · refine ⟨OMA.P255779.Sg he N, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA.P255779.psi he N, fun c x y hy => ?_, fun c x y hy => ?_⟩
    all_goals
      obtain ⟨c1, c2⟩ := (Subsemigroup.mem_corner_iff he).1 c.2
      refine (congrArg (fun z : OMA.P255779.Sg he N => z.1 e e) hy).trans ?_
    · show x.1.1 (e * c.1) e = c • x.1.1 e e
      rw [c1, ← (x.1.2 c e e).1, c2]
    · show x.1.1 e (c.1 * e) = op c • x.1.1 e e
      rw [c2, ← (x.1.2 c e e).2, c1]

end
