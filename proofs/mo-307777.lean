import OMAStatements.S_mo_307777
import Mathlib

section
open TensorAlgebra hiding tprod
open SymmetricPower TrivSqZeroExt
open LinearMap (toSpanSingleton fst snd inl inr)

namespace P_mo_307777

abbrev F := ZMod 2
abbrev V := F × F

lemma comp_lift {A B M : Type} [Ring A] [Algebra F A] [Ring B] [Algebra F B] [AddCommGroup M]
    [Module F M] (θ : A →ₐ[F] B) (f : M →ₗ[F] A) (z) :
    θ (lift F f z) = lift F (θ.toLinearMap ∘ₗ f) z :=
  AlgHom.congr_fun ((lift_unique _ (θ.comp (lift F f))).1 (by ext; simp)) z

lemma c (z : V) : (fun _ : Fin 2 => z) = ![z, z] := by
  funext i; fin_cases i <;> rfl

end P_mo_307777

open P_mo_307777 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307777.main) := by
  intro h
  obtain ⟨φ, hinj, hnat⟩ := h F 2
  let t := φ F (tprod F fun _ => 1)
  have L (A : Type) [Ring A] [Algebra F A] (f : V →ₗ[F] A) (w : V) :
      lift F f (φ V (tprod F fun _ => w)) = lift F (toSpanSingleton F A (f w)) t := by
    have := hnat F V (toSpanSingleton F V w) fun _ => 1
    simp only [LinearMap.toSpanSingleton_apply, one_smul] at this
    rw [this, comp_lift, ← LinearMap.comp_assoc, ι_comp_lift, LinearMap.comp_toSpanSingleton]
  let a : V := (1, 0)
  let b : V := (0, 1)
  let Φ := lift F (inrHom F V)
  have nat2 (g : V →ₗ[F] V) : map g (Φ (φ V (tprod F ![a, b]))) = Φ (φ V (tprod F ![g a, g b])) := by
    have := hnat V V g ![a, b]
    rw [show (fun i => g (![a, b] i)) = ![g a, g b] by funext i; fin_cases i <;> rfl] at this
    rw [this, comp_lift, comp_lift, map_comp_inrHom, ← LinearMap.comp_assoc, ι_comp_lift]
  have h0 (g : V →ₗ[F] V) (i) (hg : ![g a, g b] i = 0) : map g (Φ (φ V (tprod F ![a, b]))) = 0 := by
    rw [nat2, (SymmetricPower.tprod F).map_coord_zero i hg, map_zero, map_zero]
  have hW : Φ (φ V (tprod F ![a, b])) = 0 := by
    have h1 := h0 (inl F F F ∘ₗ fst F F F) 1 rfl
    have h2 := h0 (inr F F F ∘ₗ snd F F F) 0 rfl
    simp [TrivSqZeroExt.ext_iff, Prod.ext_iff] at h1 h2 ⊢
    tauto
  have hz (A : Type) [Ring A] [Algebra F A] (u : A) (hu : u * u = 0) :
      lift F (toSpanSingleton F A u) t = 0 := by
    let g : V →ₗ[F] V := (fst F F F + snd F F F).smulRight a
    have := nat2 g
    rw [hW, map_zero, show g a = a from rfl, show g b = a from rfl, ← c] at this
    have := congrArg (liftEquivOfComm ⟨(fst F F F).smulRight u, fun _ _ => by simp [hu]⟩) this
    rw [map_zero, comp_lift, show _ ∘ₗ inrHom F V = (fst F F F).smulRight u by ext <;> simp, L] at this
    simpa [a] using this.symm
  let B := Polynomial.basisMonomials F
  let p (k : ℕ) : Module.End F (Polynomial F) := B.constr F fun n => if n % 2 = k then B (n + 1) else 0
  have pp (k) : p k * p k = 0 := B.ext fun n => by
    simp [p, apply_ite]
    omega
  have ps : p 0 + p 1 = Algebra.lmul F (Polynomial F) Polynomial.X := B.ext fun n => by
    obtain h | h := Nat.mod_two_eq_zero_or_one n <;> simp [p, h] <;> simp [B, Polynomial.X_mul_monomial]
  have sw (x y : V) : tprod F ![x, y] = tprod F ![y, x] := by
    rw [← tprod_equiv (Equiv.swap 0 1)]; congr 1; funext i; fin_cases i <;> rfl
  have ad (x y z : V) : tprod F ![x + y, z] = tprod F ![x, z] + tprod F ![y, z] :=
    (SymmetricPower.tprod F).cons_add ![z] x y
  have hs : tprod F (fun _ : Fin 2 => a + b) = tprod F (fun _ => a) + tprod F fun _ => b := by
    rw [c, c, c, ad, sw a, sw b, ad, ad, sw b a]
    exact ZModModule.add_add_add_cancel _ _ _
  have e := congrArg (fun z => lift F ((fst F F F).smulRight (p 0) + (snd F F F).smulRight (p 1)) (φ V z)) hs
  simp only [map_add, L] at e
  simp [a, b, hz _ _ (pp 0), hz _ _ (pp 1), ps] at e
  have ht' : t = 0 := by
    have h1 := comp_lift (Algebra.lmul F (Polynomial F)) (toSpanSingleton F _ Polynomial.X) t
    rw [LinearMap.comp_toSpanSingleton] at h1
    have : (Polynomial.aeval (ι F (1 : F))).comp (lift F (toSpanSingleton F _ Polynomial.X)) =
        AlgHom.id F _ := by ext; simp
    simpa [← AlgHom.comp_apply, this] using
      congrArg (Polynomial.aeval (ι F (1 : F))) (LinearMap.congr_fun (h1.trans e) 1)
  have := (AddCon.addConGen_le (c := AddCon.ker (PiTensorProduct.constantBaseRingEquiv (Fin 2) F))).mpr
    (fun _ _ h => by cases h; simp [AddCon.ker_rel, Equiv.prod_comp])
    ((AddCon.eq _).mp (hinj F (ht'.trans (map_zero (φ F)).symm : t = φ F 0)))
  simp [AddCon.ker_rel] at this

end
