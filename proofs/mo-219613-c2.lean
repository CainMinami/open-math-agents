import OMAStatements.S_mo_219613_c2
import Mathlib

namespace MO219613Proof

open scoped TensorProduct
open OMA.S_mo_219613_c2

section groupAlgebra
variable {G : Type} [Group G] [Fintype G]

theorem starCG_add (a b : MonoidAlgebra ℂ G) : starCG (a + b) = starCG a + starCG b := by
  simp [starCG, Finset.sum_add_distrib]

theorem starCG_zero : starCG (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [starCG]

theorem starCG_single (g : G) (c : ℂ) :
    starCG (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) := by
  classical
  rw [starCG, Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The group algebra of a subgroup, inside `ℂG`. -/
noncomputable def sub (H : Subgroup G) : Subalgebra ℂ (MonoidAlgebra ℂ G) :=
  (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype).range

theorem single_mem {H : Subgroup G} {g : G} (hg : g ∈ H) (c : ℂ) : MonoidAlgebra.single g c ∈ sub H :=
  ⟨MonoidAlgebra.single (⟨g, hg⟩ : H) c, by simp [MonoidAlgebra.mapDomainAlgHom]⟩

theorem sub_induction {H : Subgroup G} {P : MonoidAlgebra ℂ G → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hs : ∀ g ∈ H, ∀ c, P (MonoidAlgebra.single g c)) :
    ∀ x ∈ sub H, P x := by
  rintro _ ⟨y, rfl⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => simpa using h0
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | single g c =>
    have : (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (g : G) c := by simp [MonoidAlgebra.mapDomainAlgHom]
    exact this ▸ hs g g.2 c

theorem comul_single' (g : G) (c : ℂ) :
    Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ[ℂ] MonoidAlgebra.single g (1 : ℂ) := by
  have h : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by simp
  rw [h, map_smul, MonoidAlgebra.comul_single, ← TensorProduct.smul_tmul']
  simp

theorem sub_hopf (H : Subgroup G) :
    IsHopfStar (A := MonoidAlgebra ℂ G) Coalgebra.comul (HopfAlgebra.antipode ℂ (A := MonoidAlgebra ℂ G)) starCG (sub H) := by
  refine ⟨sub_induction ?_ ?_ ?_, sub_induction ?_ ?_ ?_, sub_induction ?_ ?_ ?_⟩
  · rw [starCG_zero]; exact zero_mem _
  · intro a b ha hb; rw [starCG_add]; exact add_mem ha hb
  · intro g hg c; rw [starCG_single]; exact single_mem (inv_mem hg) _
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro g hg c; rw [MonoidAlgebra.antipode_single]; exact single_mem (inv_mem hg) _
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro g hg c
    rw [comul_single']
    exact ⟨⟨_, single_mem hg c⟩ ⊗ₜ ⟨_, single_mem hg 1⟩, rfl⟩

theorem finrank_sub (H : Subgroup G) : Module.finrank ℂ (sub H) = Nat.card H := by
  have hinj : Function.Injective (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype) :=
    MonoidAlgebra.mapDomain_injective H.subtype_injective
  classical
  rw [sub, ← (AlgEquiv.ofInjective _ hinj).toLinearEquiv.finrank_eq,
    (MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

end groupAlgebra

theorem hopf_coideal {A : Type} [Ring A] [Algebra ℂ A] {Δ : A →ₗ[ℂ] A ⊗[ℂ] A} {S st : A → A}
    {B : Subalgebra ℂ A} (h : IsHopfStar Δ S st B) : IsLeftCoidealStar Δ st B := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := h.2.2 x hx
  refine ⟨TensorProduct.map B.toSubmodule.subtype LinearMap.id t, ?_⟩
  rw [← ht, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

theorem part1 (G : Type) [Group G] [Fintype G] (p : ℕ) (hp : p.Prime)
    (hd : p ∣ Module.finrank ℂ (MonoidAlgebra ℂ G)) :
    (∃ B : Subalgebra ℂ (MonoidAlgebra ℂ G),
      IsHopfStar (A := MonoidAlgebra ℂ G) Coalgebra.comul (HopfAlgebra.antipode ℂ (A := MonoidAlgebra ℂ G)) starCG B ∧ Module.finrank ℂ B = p) ∧
    HasRatio (A := MonoidAlgebra ℂ G) Coalgebra.comul starCG p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [(MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card] at hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have hJ : Module.finrank ℂ (sub (Subgroup.zpowers g)) = p := by
    rw [finrank_sub, Nat.card_zpowers, hg]
  refine ⟨⟨_, sub_hopf _, hJ⟩, sub ⊥, sub (Subgroup.zpowers g), hopf_coideal (sub_hopf _),
    hopf_coideal (sub_hopf _), ?_, ?_⟩
  · refine sub_induction (zero_mem _) (fun _ _ => add_mem) fun h hh c => single_mem ?_ c
    exact (bot_le : ⊥ ≤ Subgroup.zpowers g) hh
  · rw [hJ, finrank_sub, Subgroup.card_bot, mul_one]

section functions
variable {G : Type} [Group G] [Fintype G]

open Classical in
theorem sum_single (f : G → ℂ) : ∑ y, f y • (Pi.single y (1 : ℂ) : G → ℂ) = f := by
  funext z
  simp [Finset.sum_apply, Pi.single_apply]

open Classical in
theorem comul_eq (f : G → ℂ) :
    comulFun G f = ∑ x, (Pi.single x (1 : ℂ) : G → ℂ) ⊗ₜ[ℂ] (fun y => f (x * y)) := by
  show ∑ x, ∑ y, f (x * y) • ((Pi.single x (1 : ℂ) : G → ℂ) ⊗ₜ[ℂ] (Pi.single y (1 : ℂ) : G → ℂ)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← sum_single fun y => f (x * y)]
  rw [TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul]

theorem coideal_of_left {I : Subalgebra ℂ (G → ℂ)} (hs : ∀ f ∈ I, star f ∈ I)
    (h : ∀ f ∈ I, ∀ x, (fun y => f (x * y)) ∈ I) : IsLeftCoidealStar (comulFun G) star I := by
  classical
  refine ⟨hs, fun f hf => ?_⟩
  rw [comul_eq]
  refine sum_mem fun x _ => ?_
  exact ⟨Pi.single x 1 ⊗ₜ ⟨_, h f hf x⟩, rfl⟩

theorem left_mem {S : (G → ℂ) → (G → ℂ)} {B : Subalgebra ℂ (G → ℂ)} (hB : IsHopfStar (comulFun G) S star B)
    {f : G → ℂ} (hf : f ∈ B) (x : G) : (fun y => f (x * y)) ∈ B := by
  classical
  let L : (G → ℂ) ⊗[ℂ] (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (TensorProduct.lid ℂ (G → ℂ)).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj x) LinearMap.id
  have hL : ∀ a b : G → ℂ, L (a ⊗ₜ b) = a x • b := fun a b => by simp [L]
  obtain ⟨t, ht⟩ := hB.2.2 f hf
  have h1 : L (comulFun G f) = fun y => f (x * y) := by
    rw [comul_eq, map_sum, Finset.sum_eq_single x]
    · rw [hL]; simp
    · intro b _ hb
      rw [hL]; simp [hb.symm]
    · simp
  rw [← h1, ← ht]
  clear ht h1
  induction t with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul a b => rw [TensorProduct.map_tmul, hL]; exact B.smul_mem b.2 _

theorem right_mem {S : (G → ℂ) → (G → ℂ)} {B : Subalgebra ℂ (G → ℂ)} (hB : IsHopfStar (comulFun G) S star B)
    {f : G → ℂ} (hf : f ∈ B) (y : G) : (fun x => f (x * y)) ∈ B := by
  classical
  let L : (G → ℂ) ⊗[ℂ] (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (TensorProduct.rid ℂ (G → ℂ)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (LinearMap.proj y)
  have hL : ∀ a b : G → ℂ, L (a ⊗ₜ b) = b y • a := fun a b => by simp [L]
  obtain ⟨t, ht⟩ := hB.2.2 f hf
  have h1 : L (comulFun G f) = fun x => f (x * y) := by
    rw [comul_eq, map_sum]
    simp only [hL]
    exact sum_single fun x => f (x * y)
  rw [← h1, ← ht]
  clear ht h1
  induction t with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul a b => rw [TensorProduct.map_tmul, hL]; exact B.smul_mem a.2 _

/-- Functions on `G ⧸ H`, as functions on `G`. -/
def quot (H : Subgroup G) : (G ⧸ H → ℂ) →ₐ[ℂ] (G → ℂ) where
  toFun φ x := φ (QuotientGroup.mk x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem quot_coideal (H : Subgroup G) : IsLeftCoidealStar (comulFun G) star (quot H).range := by
  refine coideal_of_left ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    exact ⟨star φ, rfl⟩
  · rintro _ ⟨φ, rfl⟩ x
    exact ⟨fun q => φ (x • q), rfl⟩

theorem finrank_quot (H : Subgroup G) : Module.finrank ℂ (quot H).range = H.index := by
  have hinj : Function.Injective (quot H) := by
    intro φ ψ h
    funext q
    induction q using QuotientGroup.induction_on with
    | H x => exact congrFun h x
  classical
  rw [← (AlgEquiv.ofInjective _ hinj).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Subgroup.index, Nat.card_eq_fintype_card]

theorem part2 (p : ℕ) (hp : p.Prime) (hd : p ∣ Module.finrank ℂ (G → ℂ)) :
    HasRatio (comulFun G) star p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  refine ⟨(quot (Subgroup.zpowers g)).range, ⊤, quot_coideal _,
    coideal_of_left (fun _ _ => Algebra.mem_top) (fun _ _ _ => Algebra.mem_top), le_top, ?_⟩
  rw [finrank_quot, ← hg, ← Nat.card_zpowers, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
    ← Module.finrank_fintype_fun_eq_card ℂ]
  exact Subalgebra.topEquiv.toLinearEquiv.finrank_eq

/-- The normal subgroup attached to a Hopf ⋆-subalgebra of `C(G)`. -/
def ker {S : (G → ℂ) → (G → ℂ)} {B : Subalgebra ℂ (G → ℂ)} (hB : IsHopfStar (comulFun G) S star B) :
    Subgroup G where
  carrier := {n | ∀ f ∈ B, f n = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb f hf
    have h := hb _ (left_mem hB hf a)
    simp only [mul_one] at h
    rw [h, ha f hf]
  inv_mem' := by
    intro a ha f hf
    have h := ha _ (left_mem hB hf a⁻¹)
    simp only [mul_one, inv_mul_cancel] at h
    exact h.symm

theorem ker_normal {S : (G → ℂ) → (G → ℂ)} {B : Subalgebra ℂ (G → ℂ)}
    (hB : IsHopfStar (comulFun G) S star B) : (ker hB).Normal := by
  constructor
  intro n hn g f hf
  have h := hn _ (right_mem hB (left_mem hB hf g) g⁻¹)
  simpa [mul_assoc] using h

/-- A unital algebra of functions on a finite set that separates points is everything. -/
theorem eq_top {B : Subalgebra ℂ (G → ℂ)} (h : ∀ x y, x ≠ y → ∃ f ∈ B, f x ≠ f y) : B = ⊤ := by
  classical
  choose! F hFB hF using h
  have hδ : ∀ x, (Pi.single x (1 : ℂ) : G → ℂ) ∈ B := by
    intro x
    have hm : (∏ y ∈ Finset.univ.erase x, (F x y x - F x y y)⁻¹ • (F x y - algebraMap ℂ (G → ℂ) (F x y y))) ∈ B :=
      prod_mem fun y hy => B.smul_mem (sub_mem (hFB x y (Finset.ne_of_mem_erase hy).symm)
        (B.algebraMap_mem _)) _
    convert hm using 1
    funext z
    rw [Finset.prod_apply]
    by_cases hz : z = x
    · subst hz
      rw [Pi.single_eq_same]
      refine (Finset.prod_eq_one fun y hy => ?_).symm
      have := sub_ne_zero.2 (hF z y (Finset.ne_of_mem_erase hy).symm)
      simp [this]
    · rw [Pi.single_eq_of_ne hz]
      refine (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩) ?_).symm
      simp
  refine Algebra.eq_top_iff.2 fun f => ?_
  rw [← sum_single f]
  exact sum_mem fun x _ => B.smul_mem (hδ x) _

theorem part3 [IsSimpleGroup G] (B : Subalgebra ℂ (G → ℂ)) :
    IsHopfStar (comulFun G) antipodeFun star B ↔ B = ⊥ ∨ B = ⊤ := by
  classical
  constructor
  · intro hB
    rcases (ker_normal hB).eq_bot_or_eq_top with h | h
    · right
      refine eq_top fun x y hxy => ?_
      by_contra hcon
      push Not at hcon
      have hm : x⁻¹ * y ∈ ker hB := by
        intro f hf
        have := hcon _ (left_mem hB hf x⁻¹)
        simp only [inv_mul_cancel] at this
        exact this.symm
      rw [h, Subgroup.mem_bot, inv_mul_eq_one] at hm
      exact hxy hm
    · left
      refine eq_bot_iff.2 fun f hf => Algebra.mem_bot.2 ⟨f 1, ?_⟩
      funext x
      have : x ∈ ker hB := h ▸ Subgroup.mem_top x
      exact (this f hf).symm
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨c, rfl⟩
        exact ⟨star c, rfl⟩
      · rintro _ ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      · rintro _ ⟨c, rfl⟩
        refine ⟨⟨_, Subalgebra.one_mem _⟩ ⊗ₜ ⟨_, Subalgebra.algebraMap_mem _ c⟩, ?_⟩
        rw [comul_eq]
        show (1 : G → ℂ) ⊗ₜ[ℂ] (algebraMap ℂ (G → ℂ) c) =
          ∑ x, (Pi.single x (1 : ℂ) : G → ℂ) ⊗ₜ[ℂ] (algebraMap ℂ (G → ℂ) c)
        rw [← TensorProduct.sum_tmul]
        congr 1
        have := sum_single (1 : G → ℂ)
        simpa using this.symm
    · refine ⟨fun _ _ => Algebra.mem_top, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
      rw [comul_eq]
      have ht : ∀ a : G → ℂ, a ∈ (⊤ : Subalgebra ℂ (G → ℂ)) := fun _ => Algebra.mem_top
      exact sum_mem fun x _ => ⟨⟨_, ht _⟩ ⊗ₜ ⟨_, ht _⟩, rfl⟩

end functions

theorem dim_A5 : Module.finrank ℂ (alternatingGroup (Fin 5) → ℂ) = 60 := by
  rw [Module.finrank_fintype_fun_eq_card, _root_.card_alternatingGroup]
  simp [Nat.factorial]

theorem part4 (B : Subalgebra ℂ (alternatingGroup (Fin 5) → ℂ))
    (hB : IsHopfStar (comulFun (alternatingGroup (Fin 5))) antipodeFun star B) :
    ¬ (Module.finrank ℂ B).Prime := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  intro hp
  rcases (part3 B).1 hB with rfl | rfl
  · rw [Subalgebra.finrank_bot] at hp
    exact Nat.not_prime_one hp
  · rw [Subalgebra.topEquiv.toLinearEquiv.finrank_eq, dim_A5] at hp
    norm_num at hp

end MO219613Proof

theorem OMA.solution : type_of% @OMA.S_mo_219613_c2.main :=
  ⟨fun G _ _ p hp hd => MO219613Proof.part1 G p hp hd, fun _ _ _ p hp hd => MO219613Proof.part2 p hp hd,
    fun _ _ _ _ B => MO219613Proof.part3 B,
    by rw [MO219613Proof.dim_A5]; norm_num, fun B hB => MO219613Proof.part4 B hB⟩
