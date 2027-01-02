import OMAStatements.S_mo_271310_c2

open OMA.S_mo_271310_c2 Polynomial
noncomputable section
namespace Counterexample
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def act (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    kˣ →* ((k × V) ≃ₗ[k] (k × V)) where
  toFun u := (LinearEquiv.refl k k).prodCongr (LinearEquiv.smulOfUnit u)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (x.1, ((1 : kˣ) : k) • x.2) = x
    simp
  map_mul' u v := by
    apply LinearEquiv.ext
    intro x
    change (x.1, ((u * v : kˣ) : k) • x.2) = (x.1, (u : k) • (v : k) • x.2)
    simp [mul_smul]

omit [CharZero k] in
lemma line {f : V → k} (hf : f ∈ poly k V) (x y : V) :
    ∃ p : Polynomial k, ∀ t : k, p.eval t = f (x + t • y) := by
  unfold poly at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨l, rfl⟩ := h
    exact ⟨C (l x) + X * C (l y), fun t => by simp; exact mul_comm _ _⟩
  | algebraMap r => exact ⟨C r, fun t => eval_C⟩
  | add f g _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul f g _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

def coord (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Polynomial k →ₐ[k] (k × V → k) where
  toFun p x := p.eval x.1
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp
  commutes' := by intro r; funext x; exact eval_C

omit [CharZero k] in
lemma belongs (p : Polynomial k) : coord k V p ∈ invariants (act k V) := by
  have h : coord k V X ∈ invariants (act k V) := by
    constructor
    · have e : coord k V X = ⇑(LinearMap.fst k k V) := by
        funext x
        exact eval_X
      rw [e]
      exact Algebra.subset_adjoin ⟨LinearMap.fst k k V, rfl⟩
    · intro u x; rfl
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact mul_mem (by rw [show C r = algebraMap k (Polynomial k) r from rfl,
      AlgHom.commutes]; exact (invariants (act k V)).algebraMap_mem r) (pow_mem h n)

lemma iso : Nonempty (Polynomial k ≃ₐ[k] invariants (act k V)) := by
  let F := (coord k V).codRestrict (invariants (act k V)) belongs
  refine ⟨AlgEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro p q h
    exact Polynomial.funext fun t => congrFun (congrArg Subtype.val h) (t, 0)
  · intro f
    obtain ⟨hf, hi⟩ := f.property
    obtain ⟨p,hp⟩ := line hf 0 (1,0)
    refine ⟨p, Subtype.ext ?_⟩
    funext x
    obtain ⟨a,v⟩ := x
    change p.eval a = f.val (a,v)
    obtain ⟨q,hq⟩ := line hf (a,0) (0,v)
    have e : q = C (f.val (a,v)) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
      intro t ht
      have hn : t ≠ 0 := ht.2
      change q.eval t = (C _).eval t
      rw [hq, eval_C]
      simpa using (show f.val (a,t • v) = f.val (a,v) from hi (Units.mk0 t hn) (a,v))
    rw [hp]
    simpa using (hq 0).symm.trans (by rw [e, eval_C])

end Counterexample
open Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_271310_c2.main := by
  intro k V _ _ _ _ h
  have : Nontrivial V := by
    by_contra! hs
    exact h (by infer_instance)
  refine ⟨act k V, ?_, iso, ?_⟩
  · intro u w he
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    apply Units.ext
    apply smul_left_injective k hv
    exact congrArg (fun e : (k × V) ≃ₗ[k] (k × V) => (e (0,v)).2) he
  · have le : Subgroup.closure (reflections (act k V)) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro u ⟨z,_,hz⟩
      change u = 1
      apply Units.ext
      change (u : k) = 1
      by_contra hu
      apply h
      let P := Submodule.span k {z}
      have : Module.Finite k P := Module.Finite.span_singleton k z
      apply Module.Finite.of_surjective ((LinearMap.snd k k V).comp P.subtype)
      intro v
      let w := ((u : k) - 1)⁻¹ • v
      have hw : (u : k) • w - w = v := by
        rw [show (u : k) • w - w = ((u : k) - 1) • w by rw [sub_smul, one_smul]]
        exact smul_inv_smul₀ (sub_ne_zero.mpr hu) v
      have hm : ((0 : k),v) ∈ P := by
        unfold P
        rw [← hz]
        refine ⟨(0,w), ?_⟩
        change ((0 : k), (u : k) • w) - (0,w) = (0,v)
        exact Prod.ext (sub_zero _) hw
      exact ⟨⟨(0,v),hm⟩,rfl⟩
    intro eq
    rw [eq] at le
    have he : Units.mk0 (2 : k) (by norm_num) = 1 := le (Subgroup.mem_top _)
    have hh : (2 : k) = 1 := congrArg Units.val he
    norm_num at hh

