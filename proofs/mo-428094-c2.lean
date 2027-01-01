import OMAStatements.S_mo_428094_c2
open OMA.S_mo_428094_c2 MulOpposite
namespace Quantum
variable {k : Type} [Field k] {q ζ ξ : k} {n : ℕ} [NeZero n]

def X (q ζ : k) : Module.End k (V k n) where
  toFun v i := ζ * q ^ i.val * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

def Y (ξ : k) : Module.End k (V k n) where
  toFun v i := ξ * v (i - 1)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

omit [NeZero n] in
lemma periodic (hq : IsPrimitiveRoot q n) (m : ℕ) :
    q ^ (m : ZMod n).val = q ^ m := by
  rw [ZMod.val_natCast]
  conv => rhs; rw [← Nat.mod_add_div m n, pow_add, pow_mul, hq.pow_eq_one, one_pow, mul_one]

lemma make (hq : IsPrimitiveRoot q n) (ζ ξ : k) :
    ∃ ρ : Rep k q n, acts ρ ζ ξ := by
  let g : Bool → (Module.End k (V k n))ᵐᵒᵖ :=
    fun b => if b then op (Y ξ) else op (X q ζ)
  let F := FreeAlgebra.lift k g
  have h : ∀ ⦃a b⦄, rel k q a b → F a = F b := by
    rintro a b ⟨rfl, rfl⟩
    simp only [F, gen, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    apply unop_injective
    rw [unop_mul, unop_smul, unop_mul]
    apply LinearMap.ext
    intro v
    funext i
    change ζ * q ^ i.val * (ξ * v (i - 1)) =
      q * (ξ * (ζ * q ^ (i - 1).val * v (i - 1)))
    have hi := periodic hq ((i - 1).val + 1)
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel, pow_succ] at hi
    rw [hi]
    ring
  refine ⟨RingQuot.liftAlgHom k ⟨F, h⟩, ?_⟩
  unfold acts x y
  simp only [RingQuot.liftAlgHom_mkAlgHom_apply, F, gen, FreeAlgebra.lift_ι_apply]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {ρ : Rep k q n}

omit [NeZero n] in
lemma xp (h : acts ρ ζ ξ) (m : ℕ) (v : V k n) (i : ZMod n) :
    (ρ (x k q ^ m)).unop v i = (ζ * q ^ i.val) ^ m * v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, unop_mul, Module.End.mul_apply, h.1, ih, pow_succ]
    ring

omit [NeZero n] in
lemma yp (h : acts ρ ζ ξ) (m : ℕ) (v : V k n) (i : ZMod n) :
    (ρ (y k q ^ m)).unop v i = ξ ^ m * v (i - m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, unop_mul, Module.End.mul_apply, h.2, ih, pow_succ,
      Nat.cast_succ, sub_sub, add_comm (1 : ZMod n)]
    ring

omit [NeZero n] in
lemma kills (h : acts ρ ζ ξ) (hq : IsPrimitiveRoot q n) :
    central k q ζ ξ n ≤ LinearMap.ker ρ.toLinearMap := by
  apply sInf_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b
    change ρ a = 0 at ha
    change ρ (a * b) = 0
    rw [map_mul, ha, zero_mul]
  · intro _ a b hb
    change ρ b = 0 at hb
    change ρ (a * b) = 0
    rw [map_mul, hb, mul_zero]
  · change ρ (_ - _) = 0
    rw [map_sub, sub_eq_zero, map_smul, map_one]
    apply unop_injective
    apply LinearMap.ext
    intro v
    funext i
    rw [xp h, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow, mul_one]
    rfl
  · change ρ (_ - _) = 0
    rw [map_sub, sub_eq_zero, map_smul, map_one]
    apply unop_injective
    apply LinearMap.ext
    intro v
    funext i
    rw [yp h, ZMod.natCast_self, sub_zero]
    rfl

def orbit (ρ : Rep k q n) (v : V k n) : Plane k q →ₗ[k] V k n :=
  (((opLinearEquiv k).symm.toLinearMap).comp ρ.toLinearMap).flip v

lemma onto (h : acts ρ ζ ξ) (hξ : ξ ≠ 0) :
    Function.Surjective (orbit ρ (e k n)) := by
  let p := orbit ρ (e k n)
  intro v
  change v ∈ LinearMap.range p
  rw [← (Pi.basisFun k (ZMod n)).sum_repr v]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply ((LinearMap.range p).smul_mem_iff (pow_ne_zero i.val hξ)).mp
  refine ⟨y k q ^ i.val, ?_⟩
  funext j
  change (ρ (y k q ^ i.val)).unop (e k n) j = _
  rw [yp h]
  simp [e, Pi.basisFun_apply, Pi.single_apply, sub_eq_zero]

lemma necessary (h : acts ρ ζ ξ) (hz : ζ ≠ 0) (ht : ξ ≠ 0)
    (hp : proposed ρ ζ ξ) :
    ∃ w : V k n, w ≠ 0 ∧ ∀ i, q ^ i.val * w i = w (i - 1) := by
  obtain ⟨f, hf⟩ := hp
  let S := cyclic k q ζ ξ n
  let w := f (S.mkQ 1)
  have ha (a : Plane k q) : f (S.mkQ a) = (ρ a).unop w := by
    simpa only [one_mul, LinearEquiv.coe_coe] using hf 1 a
  refine ⟨w, ?_, ?_⟩
  · intro hw
    obtain ⟨z, hz'⟩ := f.surjective (e k n)
    obtain ⟨a, rfl⟩ := S.mkQ_surjective z
    rw [ha, hw, map_zero] at hz'
    simpa [e] using congrFun hz' 0
  · intro i
    have hm : ξ • x k q - ζ • y k q ∈ S := by
      apply Submodule.mem_sInf.mpr
      exact fun _ hs => hs.2.2.2
    have he := (Submodule.Quotient.mk_eq_zero S).mpr hm
    change S.mkQ (_ - _) = 0 at he
    have he' := congrArg f he
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ha, ha, map_zero] at he'
    have hi := congrFun he' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.1, h.2, Pi.zero_apply] at hi
    apply mul_left_cancel₀ (mul_ne_zero hz ht)
    linear_combination hi

lemma witness (h : acts ρ ζ ξ) (hq : IsPrimitiveRoot q n) (hz : ζ ≠ 0)
    (ht : ξ ≠ 0) (hn : 1 < n) :
    let d := x k q - ζ • (1 : Plane k q)
    orbit ρ (e k n) d = 0 ∧ orbit ρ (e k n) (y k q * d) ≠ 0 := by
  dsimp only
  constructor
  · funext i
    change (ρ (_ - _)).unop (e k n) i = 0
    rw [map_sub, map_smul, map_one, unop_sub, unop_smul, unop_one,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply,
      Pi.smul_apply, h.1]
    by_cases hi : i = 0 <;> simp [e, hi]
  · intro he
    have hi := congrFun he 1
    change (ρ (_ * (_ - _))).unop (e k n) 1 = 0 at hi
    rw [map_mul, unop_mul, Module.End.mul_apply, map_sub, map_smul, map_one,
      unop_sub, unop_smul, unop_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      h.1, h.2, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn, pow_one, sub_self] at hi
    simp only [e, Pi.single_eq_same, mul_one, sub_eq_zero] at hi
    exact hq.ne_one hn (mul_left_cancel₀ hz
      ((mul_right_cancel₀ ht hi).trans (mul_one ζ).symm))

end Quantum
open Quantum

theorem OMA.solution : type_of% @OMA.S_mo_428094_c2.main := by
  constructor
  · intro k _ _ n _ q ζ ξ hq hz ht
    obtain ⟨ρ, h⟩ := make hq ζ ξ
    refine ⟨ρ, h, ?_, necessary h hz ht⟩
    let I := central k q ζ ξ n
    let p := orbit ρ (e k n)
    have le : I ≤ LinearMap.ker p := by
      intro a ha
      have hh : ρ a = 0 := kills h hq ha
      change (ρ a).unop (e k n) = 0
      rw [hh]; rfl
    have mul (a b) : p (a * b) = (ρ b).unop (p a) := by
      change (ρ (a * b)).unop (e k n) = _
      rw [map_mul, unop_mul]; rfl
    have surj : Function.Surjective (I.liftQ p le) := by
      intro v
      obtain ⟨a, ha⟩ := onto h ht v
      exact ⟨I.mkQ a, ha⟩
    refine ⟨I.liftQ p le, mul, surj, fun _ => rfl, ?_⟩
    · intro hn
      let d := x k q - ζ • (1 : Plane k q)
      obtain ⟨hd, hy⟩ := witness h hq hz ht hn
      have dn : d ∉ I := by
        intro hd'
        apply hy
        have hy' : y k q * d ∈ I := by
          apply Submodule.mem_sInf.mpr
          intro S hs
          exact hs.2.1 rfl _ _ (Submodule.mem_sInf.mp hd' S hs)
        exact le hy'
      refine ⟨mt (Submodule.Quotient.mk_eq_zero I).mp dn, hd, hy, ?_,
        LinearMap.ker p, ?_, ⟨le, fun hle => dn (hle hd)⟩, ?_⟩
      · constructor
        intro E
        let T := (I.liftQ p le).comp E.symm.toLinearMap
        have inj : Function.Injective T :=
          (LinearMap.injective_iff_surjective).mpr (surj.comp E.symm.surjective)
        apply dn
        apply (Submodule.Quotient.mk_eq_zero I).mp
        apply E.injective
        apply inj
        simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply,
          map_zero]
        exact hd
      · intro a ha b
        change p a = 0 at ha
        change p (a * b) = 0
        rw [mul, ha, map_zero]
      · exact lt_top_iff_ne_top.mpr fun he => hy
          (show y k q * d ∈ LinearMap.ker p from he.symm ▸ Submodule.mem_top)
  · have hq : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
    refine ⟨hq, ?_⟩
    intro ρ h hp
    obtain ⟨w, hw, he⟩ := necessary h one_ne_zero one_ne_zero hp
    have ha := he 0
    have hb := he 1
    rw [show (0 : ZMod 2) - 1 = 1 by decide, ZMod.val_zero, pow_zero, one_mul] at ha
    rw [sub_self, show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul] at hb
    apply hw
    funext i
    have h1 : w 1 = 0 := by linear_combination (-1/2 : ℂ) * (ha + hb)
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl
    · exact ha.trans h1
    · exact h1
