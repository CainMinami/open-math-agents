import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted). Rank-four half occupancy forces rank-three half occupancy by incidence double counting.
namespace Green68HalfHyperplaneKernel
open Finset Submodule
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V] [Fintype (Module.Dual F V)]
noncomputable def spanOf {ι:Type*} (v : ι→V) (s : Finset ι) : Submodule F V :=
  span F (v '' (s:Set ι))

theorem vanishing_count {ι:Type*} (v : ι→V) (s : Finset ι) :
    ((univ : Finset (Module.Dual F V)).filter (fun f=>∀i∈s,f (v i)=0)).card =
      Fintype.card F ^ (Module.finrank F V-Module.finrank F (spanOf (F:=F) v s)) := by
  classical
  let W := spanOf (F:=F) v s
  have he (f : Module.Dual F V) :
      (∀ i∈s, f (v i)=0) ↔ f∈W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h
      have hle : W≤LinearMap.ker f := by
        apply span_le.mpr
        rintro x ⟨i,hi,rfl⟩
        exact LinearMap.mem_ker.mpr (h i hi)
      intro w hw
      exact LinearMap.mem_ker.mp (hle hw)
    · intro h i hi
      exact h _ (subset_span ⟨i,hi,rfl⟩)
  let e : {f : Module.Dual F V // ∀i∈s,f (v i)=0} ≃ W.dualAnnihilator :=
    { toFun := fun f => ⟨f.1,(he f.1).mp f.2⟩
      invFun := fun f => ⟨f.1,(he f.1).mpr f.2⟩
      left_inv := fun f => by ext; rfl
      right_inv := fun f => by ext; rfl }
  rw [←Fintype.card_subtype,Fintype.card_congr e,
    Module.card_eq_pow_finrank (K:=F) (V:=W.dualAnnihilator)]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hr : Module.finrank F W.dualAnnihilator = Module.finrank F V-Module.finrank F W := by omega
  rw [hr]

end Green68HalfHyperplaneKernel


/-! Credit @eetswa7 (AI-assisted). Incidence averaging: half of the
nonzero forms in a four-dimensional subspace forces a half-occupied
three-dimensional subspace. The selected forms may be weighted by a
finite indexing set, with no injectivity assumption. -/
namespace Green68HalfHyperplaneAverage
open Finset Submodule Green68HalfHyperplaneKernel
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]

set_option maxHeartbeats 3000000 in
theorem nonzero_vanishing_card (v:V) (hv:v≠0) (hd:Module.finrank F V=4):
    (((univ:Finset (Module.Dual F V)).erase 0).filter (fun f=> f v=0)).card=
      Fintype.card F^3-1:=by
  classical
  have h:=vanishing_count (F:=F) (fun _ : Unit=>v) ({()}:Finset Unit)
  have he:spanOf (F:=F) (fun _ : Unit=>v) ({()}:Finset Unit)=span F ({v}:Set V):=by
    simp [spanOf]
  rw [he,finrank_span_singleton hv,hd] at h
  have hc:((univ:Finset (Module.Dual F V)).filter (fun f=> f v=0)).card=Fintype.card F^3:=by
    simpa using h
  have hmem:(0:Module.Dual F V)∈((univ:Finset (Module.Dual F V)).filter (fun f=> f v=0)):=by simp
  have hh:((univ:Finset (Module.Dual F V)).erase 0).filter (fun f=> f v=0)=
      ((univ:Finset (Module.Dual F V)).filter (fun f=> f v=0)).erase 0:=by
    ext f; simp only [mem_filter,mem_erase,mem_univ,true_and]; tauto
  rw [hh,card_erase_of_mem hmem,hc]

set_option maxHeartbeats 3000000 in
theorem half_occupied_hyperplane (S:Finset γ) (v:γ→V) (hv:∀ x∈S,v x≠0)
    (hd:Module.finrank F V=4) (hq:2≤Fintype.card F)
    (hhalf:(Fintype.card F:ℚ)^4-1≤2*(S.card:ℚ)):
    ∃ f:Module.Dual F V,f≠0 ∧
      (Fintype.card F:ℚ)^3-1≤2*((S.filter (fun x=>f (v x)=0)).card:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let D:Finset (Module.Dual F V):=univ.erase 0
  let m:Module.Dual F V→ℚ:=fun f=>(S.filter (fun x=>f (v x)=0)).card
  have hq':2≤q:=by dsimp [q]; exact_mod_cast hq
  have hp:1≤Fintype.card F^3:=Nat.succ_le_of_lt (pow_pos Fintype.card_pos _)
  have hp4:1≤Fintype.card F^4:=Nat.succ_le_of_lt (pow_pos Fintype.card_pos _)
  have hD:(D.card:ℚ)=q^4-1:=by
    dsimp [D,q]
    rw [card_erase_of_mem (mem_univ _),card_univ,
      Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq,hd,Nat.cast_sub hp4]
    push_cast; rfl
  have h4:=pow_le_pow_left₀ (by norm_num:0≤(2:ℚ)) hq' 4
  have hDpos:0<(D.card:ℚ):=by rw [hD]; norm_num at h4; linarith
  have hsum:∑ f∈D,m f=(S.card:ℚ)*(q^3-1):=by
    have hm (f:Module.Dual F V):m f=∑ x∈S,if f (v x)=0 then (1:ℚ) else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [hm]
    rw [sum_comm]
    calc
      _=∑ _x∈S,(q^3-1):=by
        apply sum_congr rfl
        intro x hx
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have hc:=nonzero_vanishing_card (v x) (hv x hx) hd
        change (((D.filter (fun f=>f (v x)=0)).card:ℚ))=q^3-1
        rw [show (D.filter (fun f=>f (v x)=0)).card=Fintype.card F^3-1 from hc,Nat.cast_sub hp]
        push_cast; rfl
      _=_:=by simp; ring
  by_contra! hbad
  have hstrict:∀ f∈D,2*m f<q^3-1:=by
    intro f hf
    exact hbad f (mem_erase.mp hf).1
  have hne:D.Nonempty:=by exact card_pos.mp (by exact_mod_cast hDpos)
  have hh:=sum_lt_sum_of_nonempty hne hstrict
  rw [←mul_sum,hsum,sum_const,nsmul_eq_mul,hD] at hh
  have hhalf':q^4-1≤2*(S.card:ℚ):=hhalf
  have h3:=pow_le_pow_left₀ (by norm_num:0≤(2:ℚ)) hq' 3
  have hq3:0≤q^3-1:=by norm_num at h3;linarith
  have hlo:=mul_le_mul_of_nonneg_right hhalf' hq3
  nlinarith only [hlo,hh]

set_option maxHeartbeats 3000000 in
theorem half_occupied_hyperplane_subset (S:Finset γ) (v:γ→V) (hv:∀ x∈S,v x≠0)
    (hd:Module.finrank F V=4) (hq:2≤Fintype.card F)
    (hhalf:(Fintype.card F:ℚ)^4-1≤2*(S.card:ℚ)):
    ∃ f:Module.Dual F V, f≠0 ∧ ∃ T:Finset γ, T⊆S ∧
      (∀ x∈T,f (v x)=0) ∧ (Fintype.card F:ℚ)^3-1≤2*(T.card:ℚ):=by
  classical
  obtain ⟨f,hf,hc⟩:=half_occupied_hyperplane S v hv hd hq hhalf
  refine ⟨f,hf,S.filter (fun x=>f (v x)=0),filter_subset _ _,?_,hc⟩
  intro x hx
  exact (mem_filter.mp hx).2

end Green68HalfHyperplaneAverage

namespace Green68HalfHyperplaneDefinitions
open Finset Submodule
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
private abbrev X (F:Type*):=Fin 4→F
private abbrev AV (F:Type*):=F×X F
private abbrev AH (F:Type*) := (Fin 4→F)×F

private def affineToDual (h : AH F) : Module.Dual F (AV F) :=
  { toFun := fun x=> h.2*x.1+∑ i:Fin 4,h.1 i*x.2 i
    map_add' := by
      intro x y
      simp [Prod.add_def,mul_add,sum_add_distrib]
      ring
    map_smul' := by
      intro r x
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [mul_add,mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro i hi
        ring }

private noncomputable def I (p:ℕ) [Fact p.Prime] (h:AH (ZMod p)) (x:Fin 4→ZMod p) : ℤ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0

private noncomputable def D (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (h:AH (ZMod p)) : ℤ :=
  ∑ x∈B,I p h x

private noncomputable def R (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (t:ℤ) : Finset (AH (ZMod p)) :=
  univ.filter fun h=> t≤ D p B h ∧ D p B h<2*t

private noncomputable def Rsub (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (t:ℤ)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Finset (AH (ZMod p)) :=
  (R p B t).filter fun h=> affineToDual h∈W


end Green68HalfHyperplaneDefinitions

/-! Credit @eetswa7 (AI-assisted). Exact canonical band: a rank-four
half-occupied submodule necessarily contains a rank-three half-occupied
submodule, even without any primal cap assumption. -/
namespace Green68CanonicalHalfHyperplane
open Finset Submodule Green68HalfHyperplaneDefinitions
open Green68HalfHyperplaneAverage
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem band_nonzero (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (ht:0<t) {h:AH (ZMod p)} (hh:h∈R p A t):
    affineToDual h≠0:=by
  classical
  intro hz
  have hD:t≤D p A h:=(mem_filter.mp hh).2.1
  have hnon:D p A h≤0:=by
    unfold D
    apply sum_nonpos
    intro x hx
    unfold I
    have he:=LinearMap.congr_fun hz ((1,x):AV (ZMod p))
    have hz':(∑ i:Fin 4,h.1 i*x i)+h.2=0:=by
      simpa [affineToDual,add_comm] using he
    rw [if_pos hz']
    have hp:1≤(p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
    linarith
  linarith

set_option maxHeartbeats 3000000 in
theorem actual_half_four_has_half_three (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p))
    (t:ℤ) (ht:0<t) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))))
    (hW:Module.finrank (ZMod p) W=4)
    (hhalf:(p:ℚ)^4-1≤2*((Rsub p A t W).card:ℚ)):
    ∃ U:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))),
      U≤W ∧ Module.finrank (ZMod p) U=3 ∧
      (p:ℚ)^3-1≤2*((Rsub p A t U).card:ℚ):=by
  classical
  let S:=Rsub p A t W
  let v : S→W := fun h=>⟨affineToDual h.val,(mem_filter.mp h.property).2⟩
  have hv:∀ h∈S.attach,v h≠0:=by
    intro h hh hz
    have he:affineToDual h.val=0:=congrArg Subtype.val hz
    exact band_nonzero p A t ht (mem_filter.mp h.property).1 he
  letI : Finite W := Module.finite_of_finite (ZMod p)
  letI : Fintype W := Fintype.ofFinite W
  letI : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) W) := Fintype.ofFinite _
  have hq:2≤Fintype.card (ZMod p):=by rw [ZMod.card];exact (Fact.out:p.Prime).two_le
  have hh:(Fintype.card (ZMod p):ℚ)^4-1≤2*(S.attach.card:ℚ):=by rw [ZMod.card,card_attach];exact hhalf
  obtain ⟨f,hf,T,hTS,hTzero,hfhalf⟩:=half_occupied_hyperplane_subset (F:=ZMod p) S.attach v hv hW hq hh
  let U:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))):=
    (LinearMap.ker f).map W.subtype
  have hUle:U≤W:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hx
    exact y.property
  have hsurj:Function.Surjective f:=surjective_of_nonzero_of_finrank_eq_one (K:=ZMod p) (by simp) hf
  have hrange:LinearMap.range f=⊤:=LinearMap.range_eq_top.mpr hsurj
  have hk:Module.finrank (ZMod p) (LinearMap.ker f)=3:=by
    have hr:=LinearMap.finrank_range_add_finrank_ker f
    rw [hrange,finrank_top,Module.finrank_self,hW] at hr
    omega
  have hUdim:Module.finrank (ZMod p) U=3:=by
    dsimp [U]
    rw [Submodule.finrank_map_subtype_eq,hk]
  have hsub:T.image Subtype.val⊆Rsub p A t U:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    refine mem_filter.mpr ⟨(mem_filter.mp b.property).1,?_⟩
    exact Submodule.mem_map.mpr ⟨v b,LinearMap.mem_ker.mpr (hTzero b hb),rfl⟩
  have hcard:T.card≤(Rsub p A t U).card:=by
    rw [←card_image_of_injective T Subtype.val_injective]
    exact card_le_card hsub
  have hc:(T.card:ℚ)≤((Rsub p A t U).card:ℚ):=by exact_mod_cast hcard
  have hfhalf':(p:ℚ)^3-1≤2*(T.card:ℚ):=by
    simpa only [ZMod.card] using hfhalf
  exact ⟨U,hUle,hUdim,by linarith⟩

end Green68CanonicalHalfHyperplane

namespace Green68HalfHyperplaneLeaf
open Finset Submodule Green68HalfHyperplaneDefinitions Green68CanonicalHalfHyperplane
open scoped Classical
private def HalfOccupied (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (r=3∨r=4) ∧ Module.finrank (ZMod p) W=r ∧
    (p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ)


set_option maxHeartbeats 3000000 in
theorem close_native : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1.H2
  intro j hj
  refine ⟨1,by omega,?_⟩
  intro p inst A hcap hlarge hp I D P R good t ht hm hs hv hnc hlo hpOld hscaleInt hhalf hholes hpBig hsf hbelow hfour
  have ht0:0<t:=by have :=ht.1;omega
  have hbelow':∀ W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))),
      Module.finrank (ZMod p) W=3 → 2*((Rsub p A t W).card:ℚ)<(p:ℚ)^3-1:=hbelow
  have hfour':∃ W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 4 W:=hfour
  obtain ⟨W,hW⟩:=hfour'
  obtain ⟨U,hUW,hUdim,hUhalf⟩:=actual_half_four_has_half_three p A t ht0 W hW.2.1 hW.2.2
  exact False.elim (not_lt_of_ge hUhalf (hbelow' U hUdim))

end Green68HalfHyperplaneLeaf

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1.H2 := Green68HalfHyperplaneLeaf.close_native
