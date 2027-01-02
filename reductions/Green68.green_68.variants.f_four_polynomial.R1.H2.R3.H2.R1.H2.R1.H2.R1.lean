import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted). Actual positive-bottom adaptive rich-pencil pruning.

-- Extracted module PositiveR_Green68DualSecantGeometryCore; original source SHA256 7878a8075561ed7be60b6cfe0515499bda459129af0b1de807e2503524ad897c
section
/-! Credit @eetswa7 (AI-assisted). Rank-two secant interior
intersection geometry, excluding both endpoint rays. Exact
individual bounds used for the actual dual scalar-secant energy. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68DualSecantGeometryCore
variable {K V:Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]

/- Reuse exact prior PositiveR_Green68ProjectiveSecantMoment proof with narrow imports. -/
private noncomputable def spanNZ (S : Submodule K V) : Finset V :=
  univ.filter fun z => z ≠ 0 ∧ z ∈ S

theorem spanNZ_card (S : Submodule K V) : (spanNZ S).card = Fintype.card K ^ Module.finrank K S - 1 := by
  classical
  let e : {x : V // x ≠ 0 ∧ x ∈ S} ≃ {x : S // x ≠ 0} :=
    { toFun := fun x => ⟨⟨x.1,x.2.2⟩, by intro h; exact x.2.1 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.1.1,fun h => x.2 (Subtype.ext h),x.1.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  rw [spanNZ, ← Fintype.card_subtype, Fintype.card_congr e]
  have hzero : Fintype.card {x : S // x = 0} = 1 := by
    have he : (univ.filter fun x : S => x = 0) = {0} := by
      ext x; simp
    rw [Fintype.card_subtype,he,card_singleton]
  rw [Fintype.card_subtype_compl (fun x : S => x = 0), hzero,
    Module.card_eq_pow_finrank (K := K) (V := S)]

theorem span_line_pair_count (L M : Submodule K V)
    (hL : Module.finrank K L = 2) (hM : Module.finrank K M = 2)
    (hne : L ≠ M) :
    (spanNZ (L ⊓ M)).card =
      if Module.finrank K (L ⊔ M : Submodule K V) = 3 then Fintype.card K - 1 else 0 := by
  classical
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [hL,hM] at hd
  have hsup : 2 ≤ Module.finrank K (L ⊔ M : Submodule K V) := by
    rw [← hL]; exact Submodule.finrank_mono le_sup_left
  have hn : Module.finrank K (L ⊔ M : Submodule K V) ≠ 2 := by
    intro hs
    have heL : L = L ⊔ M := Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hL,hs])
    have heM : M = L ⊔ M := Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hM,hs])
    exact hne (heL.trans heM.symm)
  rw [spanNZ_card]
  split_ifs with h
  · have hi : Module.finrank K (L ⊓ M : Submodule K V) = 1 := by omega
    simp [hi]
  · have hi : Module.finrank K (L ⊓ M : Submodule K V) = 0 := by omega
    simp [hi]

private noncomputable def nzCoeff (K:Type*) [Field K] [Fintype K]:Finset K:=univ.erase 0

private def secantSpan (u v:V):Submodule K V:=span K ({u,v}:Set V)

private noncomputable def interior (u v:V):Finset V:=
  ((nzCoeff K).product (nzCoeff K)).image (fun ab=>ab.1•u+ab.2•v)

theorem range_pair (u v:V):Set.range (![u,v]:Fin 2→V)={u,v}:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem secant_rank (u v:V) (hli:LinearIndependent K ![u,v]):
    Module.finrank K (secantSpan (K:=K) u v)=2:=by
  rw [secantSpan,←range_pair u v,finrank_span_eq_card hli,Fintype.card_fin]

theorem endpoint_left_mem (u v:V):u∈secantSpan (K:=K) u v:=subset_span (by simp)
theorem endpoint_right_mem (u v:V):v∈secantSpan (K:=K) u v:=subset_span (by simp)

theorem interior_card (u v:V) (hli:LinearIndependent K ![u,v]):
    (interior (K:=K) u v).card=(Fintype.card K-1)^2:=by
  classical
  have hmap:Function.Injective (fun ab:K×K=>ab.1•u+ab.2•v):=by
    intro a b h
    exact Prod.ext (hli.eq_of_pair h).1 (hli.eq_of_pair h).2
  unfold interior
  rw [card_image_of_injective _ hmap]
  calc
    _=(nzCoeff K).card*(nzCoeff K).card:=Finset.card_product _ _
    _=_:=by simp [nzCoeff,pow_two]

theorem interior_memSpan (u v z:V) (hz:z∈interior (K:=K) u v):
    z∈secantSpan (K:=K) u v:=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  exact mem_span_pair.mpr ⟨ab.1,ab.2,rfl⟩

theorem interior_nonzero (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z≠0:=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have ha:ab.1≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).1
  intro he
  exact ha (hli.eq_zero_of_pair he).1

theorem interior_not_leftRay (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z∉span K ({u}:Set V):=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have hb:ab.2≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).2
  intro hm
  obtain ⟨c,hc⟩:=mem_span_singleton.mp hm
  have he:ab.1•u+ab.2•v=c•u+(0:K)•v:=by simpa using hc.symm
  exact hb (hli.eq_of_pair he).2

theorem interior_not_rightRay (u v z:V) (hli:LinearIndependent K ![u,v])
    (hz:z∈interior (K:=K) u v):z∉span K ({v}:Set V):=by
  classical
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
  have ha:ab.1≠0:=by simpa only [nzCoeff,mem_erase,mem_univ,and_true] using (mem_product.mp hab).1
  intro hm
  obtain ⟨c,hc⟩:=mem_span_singleton.mp hm
  have he:ab.1•u+ab.2•v=(0:K)•u+c•v:=by simpa using hc.symm
  exact ha (hli.eq_of_pair he).1

/-- Distinct rank-two spans sharing a nonzero vector meet precisely
in the common projective ray. -/
theorem inf_eq_ray (L M:Submodule K V) (w:V)
    (hL:Module.finrank K L=2) (hM:Module.finrank K M=2)
    (hne:L≠M) (hw:w≠0) (hwL:w∈L) (hwM:w∈M):
    L⊓M=span K ({w}:Set V):=by
  have hle:span K ({w}:Set V) ≤ L⊓M:=span_le.mpr (by simpa using (show w∈L⊓M from ⟨hwL,hwM⟩))
  have hr:Module.finrank K (span K ({w}:Set V))=1:=finrank_span_singleton hw
  have hlo:=Submodule.finrank_mono hle
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [hL,hM] at hdim
  have hsup2:2 ≤ Module.finrank K (L⊔M:Submodule K V):=by
    rw [←hL]
    exact Submodule.finrank_mono le_sup_left
  have hsupne:Module.finrank K (L⊔M:Submodule K V)≠2:=by
    intro hs
    have heL:L=L⊔M:=Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hL,hs])
    have heM:M=L⊔M:=Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hM,hs])
    exact hne (heL.trans heM.symm)
  have hi:Module.finrank K (L⊓M:Submodule K V)=1:=by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hr,hi])).symm

private def sharesEndpoint (u v w z:V):Prop:=u=w∨u=z∨v=w∨v=z

/-- Distinct secants through a shared endpoint have disjoint interiors. -/
theorem shared_interiors_disjoint (u v w z:V)
    (hli:LinearIndependent K ![u,v]) (hlj:LinearIndependent K ![w,z])
    (hne:secantSpan (K:=K) u v≠secantSpan (K:=K) w z)
    (hsh:sharesEndpoint u v w z):
    Disjoint (interior (K:=K) u v) (interior (K:=K) w z):=by
  classical
  let L:=secantSpan (K:=K) u v
  let M:=secantSpan (K:=K) w z
  have hL:=secant_rank u v hli
  have hM:=secant_rank w z hlj
  have hu:u≠0:=hli.ne_zero 0
  have hv:v≠0:=hli.ne_zero 1
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxL:x∈L:=interior_memSpan u v x hx
  have hxM:x∈M:=interior_memSpan w z x hy
  have hxm:x∈L⊓M:=⟨hxL,hxM⟩
  rcases hsh with huw|huz|hvw|hvz
  · have huM:u∈M:=by rw [huw]; exact endpoint_left_mem w z
    have he:=inf_eq_ray L M u hL hM hne hu (endpoint_left_mem u v) huM
    exact interior_not_leftRay u v x hli hx (he ▸ hxm)
  · have huM:u∈M:=by rw [huz]; exact endpoint_right_mem w z
    have he:=inf_eq_ray L M u hL hM hne hu (endpoint_left_mem u v) huM
    exact interior_not_leftRay u v x hli hx (he ▸ hxm)
  · have hvM:v∈M:=by rw [hvw]; exact endpoint_left_mem w z
    have he:=inf_eq_ray L M v hL hM hne hv (endpoint_right_mem u v) hvM
    exact interior_not_rightRay u v x hli hx (he ▸ hxm)
  · have hvM:v∈M:=by rw [hvz]; exact endpoint_right_mem w z
    have he:=inf_eq_ray L M v hL hM hne hv (endpoint_right_mem u v) hvM
    exact interior_not_rightRay u v x hli hx (he ▸ hxm)

/-- Quantitative interior intersection bound in terms only of
collinear pair spans, endpoint overlap, and coplanarity. -/
theorem interior_intersection_bound (u v w z:V)
    (hli:LinearIndependent K ![u,v]) (hlj:LinearIndependent K ![w,z]):
    ((interior (K:=K) u v)∩(interior (K:=K) w z)).card ≤ if secantSpan (K:=K) u v=secantSpan (K:=K) w z then (Fintype.card K-1)^2
      else if sharesEndpoint u v w z then 0
      else if Module.finrank K (secantSpan (K:=K) u v⊔secantSpan (K:=K) w z:Submodule K V)=3
        then Fintype.card K-1 else 0:=by
  classical
  by_cases hsame:secantSpan (K:=K) u v=secantSpan (K:=K) w z
  · rw [if_pos hsame]
    exact (card_le_card inter_subset_left).trans (interior_card u v hli).le
  · rw [if_neg hsame]
    by_cases hs:sharesEndpoint u v w z
    · rw [if_pos hs,Finset.disjoint_iff_inter_eq_empty.mp (shared_interiors_disjoint u v w z hli hlj hsame hs)]
      simp
    · rw [if_neg hs]
      have hsub:interior (K:=K) u v∩interior (K:=K) w z⊆
          spanNZ (secantSpan (K:=K) u v⊓secantSpan (K:=K) w z):=by
        intro x hx
        obtain ⟨hx1,hx2⟩:=mem_inter.mp hx
        exact mem_filter.mpr ⟨mem_univ _,interior_nonzero u v x hli hx1,
          ⟨interior_memSpan u v x hx1,interior_memSpan w z x hx2⟩⟩
      exact (card_le_card hsub).trans
        (span_line_pair_count _ _ (secant_rank u v hli)
          (secant_rank w z hlj) hsame).le

end PositiveR_Green68DualSecantGeometryCore
end

-- Extracted module PositiveR_Green68AnchoredDirectionCapCore; original source SHA256 1aa7f050fa034f3e2721d5d31b8cfcbb9e9ad1ac14e47b90b85dfd78ae79f0b2
section
/-! Credit @eetswa7 (AI-assisted). Sharp anchored projective
direction packing for a cap contained in an affine slice of a
finite-dimensional subspace. Directly applicable to actual common
kernels of two empty-band pencil forms. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68AnchoredDirectionCapCore
open PositiveR_Green68DualSecantGeometryCore
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [FiniteDimensional K V]

private def IsCap (A:Finset V):Prop:=
  ∀ a∈A,∀ b∈A,a≠b→∀ t:K,t≠0→t≠1→(1-t)•a+t•b∉A

theorem cap_proportional_directions (A:Finset V) (cap:IsCap (K:=K) A)
    (a b c:V) (ha:a∈A) (hb:b∈A) (hc:c∈A) (hba:b≠a) (hca:c≠a)
    (t:K) (ht:t≠0) (he:b-a=t•(c-a)):b=c:=by
  have heq:b=(1-t)•a+t•c:=by
    calc
      b = a + (b-a) := by module
      _ = a + t•(c-a) := by rw [he]
      _ = _ := by module
  by_cases h:t=1
  · simpa [h] using heq
  · exact False.elim (cap a ha c hc hca.symm t ht h (heq ▸ hb))

/-- Exact projective-direction bound in an affine chart of a
subspace. The affine normal is nonzero on the subspace, so the
available directions have one less linear dimension. -/
theorem affine_slice_direction_pack (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (d:ℕ) (hd:Module.finrank K S ≤ d+1):
    (A.card-1)*(Fintype.card K-1) ≤ Fintype.card K^d-1:=by
  classical
  by_cases hz:A.card=0
  · simp [hz]
  obtain ⟨a,ha⟩:=card_pos.mp (Nat.pos_of_ne_zero hz)
  let aS:S:=⟨a,hS a ha⟩
  let ellS : S→ₗ[K] K := ell.comp S.subtype
  have haS:ellS aS=1:=hell a ha
  have hne:ellS≠0:=by
    intro he
    rw [he,LinearMap.zero_apply] at haS
    exact zero_ne_one haS
  letI : Fintype S := Fintype.ofFinite S
  let W:=LinearMap.ker ellS
  have hdim:=Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have hW:Module.finrank K W ≤ d:=by
    change Module.finrank K W+1=Module.finrank K S at hdim
    omega
  let T:=A.erase a
  let J:=T.product (nzCoeff K)
  let dir (xt:V×K):V:=xt.2•(xt.1-a)
  have hdmem (xt:V×K) (hxt:xt∈J):dir xt∈S:=by
    exact S.smul_mem _ (S.sub_mem (hS xt.1 (mem_erase.mp (mem_product.mp hxt).1).2) (hS a ha))
  let dirS (xt:J):S:=⟨dir xt.1,hdmem xt.1 xt.2⟩
  have hinj:Function.Injective dirS:=by
    intro xt yt hxy
    apply Subtype.ext
    have hx:xt.1.1∈T:=(mem_product.mp xt.2).1
    have hy:yt.1.1∈T:=(mem_product.mp yt.2).1
    have ht:xt.1.2≠0:=(mem_erase.mp (mem_product.mp xt.2).2).1
    have hu:yt.1.2≠0:=(mem_erase.mp (mem_product.mp yt.2).2).1
    have hdir:xt.1.2•(xt.1.1-a)=yt.1.2•(yt.1.1-a):=congrArg Subtype.val hxy
    have he:=congrArg (fun v:V=>xt.1.2⁻¹•v) hdir
    simp only [smul_smul,inv_mul_cancel₀ ht,one_smul] at he
    have hpoint:=cap_proportional_directions A cap a xt.1.1 yt.1.1 ha
      (mem_erase.mp hx).2 (mem_erase.mp hy).2 (mem_erase.mp hx).1
      (mem_erase.mp hy).1 _ (mul_ne_zero (inv_ne_zero ht) hu) he
    rw [hpoint] at hdir
    have hzero:(xt.1.2-yt.1.2)•(yt.1.1-a)=0:=by rw [sub_smul,hdir,sub_self]
    have hscalar:xt.1.2=yt.1.2:=sub_eq_zero.mp
      ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (mem_erase.mp hy).1))
    exact Prod.ext hpoint hscalar
  have hdirW (xt:J):dirS xt∈spanNZ W:=by
    letI : DecidableEq S := Classical.decEq _
    have hx:xt.1.1∈T:=(mem_product.mp xt.2).1
    have ht:xt.1.2≠0:=(mem_erase.mp (mem_product.mp xt.2).2).1
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro he
      have hz:dir xt.1=0:=congrArg Subtype.val he
      exact (smul_ne_zero ht (sub_ne_zero.mpr (mem_erase.mp hx).1)) hz
    · apply LinearMap.mem_ker.mpr
      change ell (xt.1.2•(xt.1.1-a))=0
      rw [map_smul,map_sub,hell xt.1.1 (mem_erase.mp hx).2,hell a ha,sub_self,smul_zero]
  let f : J→(spanNZ W) := fun xt=>⟨dirS xt,hdirW xt⟩
  have hf:Function.Injective f:=fun x y h=>hinj (congrArg Subtype.val h)
  have hc:=Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hJ:J.card=(A.card-1)*(Fintype.card K-1):=by
    dsimp [J,T]
    rw [Finset.card_product,card_erase_of_mem ha,nzCoeff,card_erase_of_mem (mem_univ (0:K)),card_univ]
  rw [hJ,spanNZ_card] at hc
  exact hc.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by
    have hp:Fintype.card K ≥ 2:=Fintype.one_lt_card
    omega) hW) 1)

/-- Planar affine cap bound using exact anchored directions. -/
theorem rank_three_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 3):A.card ≤ Fintype.card K+2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 2 hd
  change (A.card-1)*(q-1) ≤ q^2-1 at h
  have he:q^2-1=(q+1)*(q-1):=by
    rw [Nat.mul_sub_left_distrib]
    have hh : (q+1)*q=q^2+q := by ring
    rw [hh]
    omega
  rw [he] at h
  have hb:A.card-1 ≤ q+1:=Nat.le_of_mul_le_mul_right h (by omega)
  omega

/-- Rank-four lifted slice, i.e. affine 3-space. -/
theorem rank_four_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 4):A.card ≤ Fintype.card K^2+Fintype.card K+2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 3 hd
  change (A.card-1)*(q-1) ≤ q^3-1 at h
  have he:q^3-1=(q^2+q+1)*(q-1):=by
    rw [Nat.mul_sub_left_distrib]
    have hh : (q^2+q+1)*q=q^3+q^2+q := by ring
    rw [hh]
    omega
  rw [he] at h
  have hb:A.card-1 ≤ q^2+q+1:=Nat.le_of_mul_le_mul_right h (by omega)
  change A.card ≤ q^2+q+2
  omega

/-- Rank-two lifted slice is an affine line, capacity at most two. -/
theorem rank_two_affine_cap (A:Finset V) (cap:IsCap (K:=K) A)
    (S:Submodule K V) (ell:V→ₗ[K] K)
    (hS:∀ x∈A,x∈S) (hell:∀ x∈A,ell x=1)
    (hd:Module.finrank K S ≤ 2):A.card ≤ 2:=by
  let q:=Fintype.card K
  have hq:2 ≤ q:=Fintype.one_lt_card
  have h:=affine_slice_direction_pack A cap S ell hS hell 1 hd
  change (A.card-1)*(q-1) ≤ q^1-1 at h
  rw [pow_one] at h
  have h' : (A.card-1)*(q-1) ≤ 1*(q-1):=by simpa only [one_mul] using h
  have hb:A.card-1 ≤ 1:=Nat.le_of_mul_le_mul_right h' (by omega)
  omega

end PositiveR_Green68AnchoredDirectionCapCore
end

-- Extracted module PositiveR_Green68ActualAffineSliceNarrow; original source SHA256 774908775f4e6cae1078c72701da3b28a111fb5c096dc4f8e8a2c731e7116a44
section
/-! Credit @eetswa7 (AI-assisted). Narrow actual affine-form
kernel slice cap bounds. Exact score coordinates match the
canonical maximal-band definitions; no large previous FC import. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68AnchoredDirectionCapCore
open PositiveR_Green68DualSecantGeometryCore

private abbrev PointP (p:ℕ):=Fin 4→ZMod p
private abbrev FormP0 (p:ℕ):=PointP p×ZMod p

private noncomputable def hitCount (p:ℕ) [Fact p.Prime] (A:Finset (PointP p)) (h:FormP0 p):ℕ:=
  (A.filter fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2=0).card

private abbrev Lift (p:ℕ):=ZMod p × PointP p
private def lift (p:ℕ) [Fact p.Prime] (x:PointP p):Lift p:=(1,x)
private def chart (p:ℕ) [Fact p.Prime]:Lift p→ₗ[ZMod p] ZMod p:=LinearMap.fst _ _ _

private def evalForm (p:ℕ) [Fact p.Prime] (h:FormP0 p):Lift p→ₗ[ZMod p] ZMod p where
  toFun z:=(∑ i:Fin 4,h.1 i*z.2 i)+h.2*z.1
  map_add' x y:=by
    change (∑ i:Fin 4,h.1 i*(x.2 i+y.2 i))+h.2*(x.1+y.1)=_
    simp_rw [mul_add,sum_add_distrib]
    ring
  map_smul' a x:=by
    change (∑ i:Fin 4,h.1 i*(a*x.2 i))+h.2*(a*x.1)=
      a*((∑ i:Fin 4,h.1 i*x.2 i)+h.2*x.1)
    calc
      _=(∑ i:Fin 4,a*(h.1 i*x.2 i))+a*(h.2*x.1):=by
        congr 1
        · apply sum_congr rfl
          intro i hi
          ring
        · ring
      _=_:=by rw [←mul_sum]; ring

theorem eval_lift (p:ℕ) [Fact p.Prime] (h:FormP0 p) (x:PointP p):
    evalForm p h (lift p x)=(∑ i:Fin 4,h.1 i*x i)+h.2:=by
  simp [evalForm,lift]

theorem eval_add (p:ℕ) [Fact p.Prime] (f g:FormP0 p):
    evalForm p (f+g)=evalForm p f+evalForm p g:=by
  apply LinearMap.ext
  intro z
  change (∑ i:Fin 4,(f.1 i+g.1 i)*z.2 i)+(f.2+g.2)*z.1=
    ((∑ i:Fin 4,f.1 i*z.2 i)+f.2*z.1)+((∑ i:Fin 4,g.1 i*z.2 i)+g.2*z.1)
  simp_rw [add_mul,sum_add_distrib]
  ring

theorem eval_smul (p:ℕ) [Fact p.Prime] (a:ZMod p) (f:FormP0 p):
    evalForm p (a•f)=a•evalForm p f:=by
  apply LinearMap.ext
  intro z
  change (∑ i:Fin 4,(a*f.1 i)*z.2 i)+(a*f.2)*z.1=
    a*((∑ i:Fin 4,f.1 i*z.2 i)+f.2*z.1)
  simp_rw [mul_assoc,←mul_sum]
  ring

theorem eval_zero (p:ℕ) [Fact p.Prime]:evalForm p 0=0:=by
  apply LinearMap.ext
  intro z
  simp [evalForm]

theorem eval_injective (p:ℕ) [Fact p.Prime]:Function.Injective (evalForm p):=by
  classical
  intro f g he
  apply Prod.ext
  · funext i
    let e : PointP p := Pi.single i 1
    have hh:=congrArg (fun l:Lift p→ₗ[ZMod p] ZMod p=>l (0,e)) he
    have hs (h:FormP0 p):evalForm p h (0,e)=h.1 i:=by
      change (∑ j:Fin 4,h.1 j*e j)+h.2*0=h.1 i
      rw [mul_zero,add_zero,Finset.sum_eq_single i]
      · simp [e]
      · intro j hj hne
        simp [e,Pi.single_eq_of_ne hne]
      · simp
    rw [hs,hs] at hh
    exact hh
  · have hh:=congrArg (fun l:Lift p→ₗ[ZMod p] ZMod p=>l (1,0)) he
    simpa [evalForm] using hh

theorem eval_independent (p:ℕ) [Fact p.Prime] (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    LinearIndependent (ZMod p) ![evalForm p f,evalForm p g]:=by
  have hf:f≠0:=hli.ne_zero 0
  have hfL:evalForm p f≠0:=fun h=>hf (eval_injective p (h.trans (eval_zero p).symm))
  have hsep:∀ a:ZMod p,a•f≠g:=(LinearIndependent.pair_iff' (K:=ZMod p) hf).mp hli
  apply (LinearIndependent.pair_iff' (K:=ZMod p) hfL).mpr
  intro a he
  apply hsep a
  apply eval_injective p
  rwa [eval_smul]

theorem lift_injective (p:ℕ) [Fact p.Prime]:Function.Injective (lift p):=
  fun _ _ he=>congrArg Prod.snd he

theorem lift_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) (A.image (lift p)):=by
  classical
  intro u hu v hv huv t ht0 ht1 h
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
  have hxy:x≠y:=fun he=>huv (congrArg (lift p) he)
  obtain ⟨z,hz,he⟩:=mem_image.mp h
  have he' := congrArg Prod.snd he
  change z=(1-t)•x+t•y at he'
  exact cap x hx y hy hxy t ht0 ht1 (he' ▸ hz)

theorem cap_subset (p:ℕ) [Fact p.Prime] (A B:Finset (PointP p))
    (hB:B⊆A) (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) B:=by
  intro x hx y hy hxy t ht0 ht1 he
  exact cap x (hB hx) y (hB hy) hxy t ht0 ht1 (hB he)

theorem lift_rank (p:ℕ) [Fact p.Prime]:Module.finrank (ZMod p) (Lift p)=5:=by
  simp [Lift,PointP,Module.finrank_prod,Module.finrank_pi_fintype]

theorem one_kernel_rank (p:ℕ) [Fact p.Prime] (f:FormP0 p) (hf:f≠0):
    Module.finrank (ZMod p) (LinearMap.ker (evalForm p f))=4:=by
  have hne:evalForm p f≠0:=fun h=>hf (eval_injective p (h.trans (eval_zero p).symm))
  have h:=Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [lift_rank p] at h
  omega

theorem two_kernel_rank (p:ℕ) [Fact p.Prime] (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    Module.finrank (ZMod p)
      (LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g):Submodule (ZMod p) (Lift p))=3:=by
  letI : Finite (Lift p→ₗ[ZMod p] ZMod p) := Finite.of_injective
    (fun l : Lift p→ₗ[ZMod p] ZMod p => (l : Lift p→ZMod p))
    (fun _ _ he => LinearMap.ext fun x=>congrFun he x)
  letI : Fintype (Lift p→ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  let W:=secantSpan (K:=ZMod p) (evalForm p f) (evalForm p g)
  have hli':=eval_independent p f g hli
  have hW:Module.finrank (ZMod p) W=2:=by
    unfold W secantSpan
    rw [←range_pair (evalForm p f) (evalForm p g),finrank_span_eq_card hli',Fintype.card_fin]
  have he:W.dualCoannihilator=LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g):=by
    ext z
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro h
      exact ⟨LinearMap.mem_ker.mpr (h _ (endpoint_left_mem (evalForm p f) (evalForm p g))),
        LinearMap.mem_ker.mpr (h _ (endpoint_right_mem (evalForm p f) (evalForm p g)))⟩
    · intro h
      have hle:W ≤ LinearMap.ker (Module.Dual.eval (ZMod p) (Lift p) z):=by
        apply span_le.mpr
        intro k hk
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
        rcases hk with rfl|rfl
        · exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h.1)
        · exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h.2)
      intro k hk
      exact LinearMap.mem_ker.mp (hle hk)
  have hdim:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW,lift_rank p,he] at hdim
  omega

/-- Exact actual single hyperplane cap bound. -/
theorem actual_one_slice_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (f:FormP0 p) (hf:f≠0):
    hitCount p A f ≤ p^2+p+2:=by
  classical
  let B:=A.filter fun x=>evalForm p f (lift p x)=0
  have hB:B.card=hitCount p A f:=by
    unfold B hitCount
    congr 1
    ext x
    simp [eval_lift]
  let C:=B.image (lift p)
  have hc:C.card=B.card:=Finset.card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  have hS:∀ x∈C,x∈(LinearMap.ker (evalForm p f)):=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hy).2
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_four_affine_cap (K:=ZMod p) C hcap (LinearMap.ker (evalForm p f)) (chart p) hS hchart (by rw [one_kernel_rank p f hf])
  rw [hc,hB,ZMod.card] at h
  exact h

/-- Exact actual independent two-form kernel cap bound. -/
theorem actual_two_slice_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![f,g]):
    (A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0).card ≤ p+2:=by
  classical
  let B:=A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0
  let C:=B.image (lift p)
  have hc:C.card=B.card:=Finset.card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  let S:=LinearMap.ker (evalForm p f)⊓LinearMap.ker (evalForm p g)
  have hS:∀ x∈C,x∈S:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact ⟨LinearMap.mem_ker.mpr (mem_filter.mp hy).2.1,
      LinearMap.mem_ker.mpr (mem_filter.mp hy).2.2⟩
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_three_affine_cap (K:=ZMod p) C hcap S (chart p) hS hchart (by
    unfold S; rw [two_kernel_rank p f g hli])
  rw [hc,ZMod.card] at h
  exact h

end PositiveR_Green68ActualAffineSliceNarrow
end

-- Extracted module PositiveR_Green68MaximalBandLevelCore; original source SHA256 07db108a293d6c020c4a877a95958ed5eb19b266c5754198021642cb6c8187a8
section
/-! Credit @eetswa7 (AI-assisted). A forced exact bottom-level family
from maximality of the actual good band. No cap geometry or extra
decomposition assumed. This does not prove covariance estimates on
that family; it supplies genuinely equal-size zero sections. -/
open scoped Classical
open Finset
namespace PositiveR_Green68MaximalBandLevel
variable {γ:Type*} [Fintype γ]

private noncomputable def band (D:γ→ℤ) (t:ℤ):Finset γ :=
  univ.filter fun h=>t ≤ D h∧D h < 2*t

private noncomputable def level (D:γ→ℤ) (t:ℤ):Finset γ :=
  univ.filter fun h=>D h=t

private noncomputable def good (D:γ→ℤ) (p n t:ℤ):Prop :=
  1 ≤ t∧t ≤ n∧p^3*n^2 ≤ 64*((band D t).card:ℤ)*t^2

theorem level_subset_band (D:γ→ℤ) (t:ℤ) (ht:0 < t):
    level D t⊆band D t:=by
  classical
  intro x hx
  have h: D x=t:=(mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- Maximality forces many exact-level forms whenever there are no
attainable deficits strictly between t and t+e. -/
theorem maximal_bottom_count (D:γ→ℤ) (p n t e:ℤ)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (he:0 < e) (htn:t+e ≤ n)
    (hgap:∀ x:γ,t ≤ D x→D x < t+e→D x=t):
    ((band D t).card:ℤ)*(2*e*t+e^2)<
       ((level D t).card:ℤ)*(t+e)^2:=by
  classical
  have ht0:0 < t:=by have :=ht.1; omega
  have hnot: ¬ good D p n (t+e):=by
    intro h
    have hh:=hmax _ h
    omega
  have hfail:64*((band D (t+e)).card:ℤ)*(t+e)^2 < p^3*n^2:=by
    by_contra! h
    exact hnot ⟨by omega,htn,h⟩
  have hsub:band D t\level D t⊆band D (t+e):=by
    intro x hx
    obtain ⟨hxB,hxE⟩:=mem_sdiff.mp hx
    have hB:(t ≤ D x∧D x < 2*t):=(mem_filter.mp hxB).2
    have hl:t+e ≤ D x:=by
      by_contra! h
      exact hxE (mem_filter.mpr ⟨mem_univ _,hgap x hB.1 h⟩)
    exact mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
  have hncard:=card_le_card hsub
  rw [card_sdiff_of_subset (level_subset_band D t ht0)] at hncard
  have hEcard:=card_le_card (level_subset_band D t ht0)
  have hcard:((band D t).card:ℤ)-((level D t).card:ℤ) ≤ ((band D (t+e)).card:ℤ):=by
    have hc:(((band D t).card-(level D t).card:ℕ):ℤ) ≤ ((band D (t+e)).card:ℤ):=by exact_mod_cast hncard
    rwa [Nat.cast_sub hEcard] at hc
  have hm:=mul_le_mul_of_nonneg_right hcard (sq_nonneg (t+e))
  have hg:=ht.2.2
  nlinarith only [hm,hg,hfail]

/-- A maximal band contains its actual lower endpoint as an attained
deficit provided all deficits are bounded above by n. -/
theorem maximal_attainment (D:γ→ℤ) (p n t:ℤ) (hp:0 < p) (hn:0 < n)
    (hupper:∀x,D x ≤ n) (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ x:γ,D x=t:=by
  classical
  by_cases htn:t=n
  · have hM:0 < (band D t).card:=by
      by_contra! h
      have he:(band D t).card=0:=by omega
      have hpos:0 < p^3*n^2:=by positivity
      have hg:=ht.2.2
      rw [he] at hg
      simp at hg
      omega
    obtain ⟨x,hx⟩:=card_pos.mp hM
    exact ⟨x,by have hb: t ≤ D x∧D x < 2*t:=(mem_filter.mp hx).2; have hu:=hupper x; omega⟩
  · have hstep:t+1 ≤ n:=by have :=ht.2.1; omega
    have hcount:=maximal_bottom_count D p n t 1 ht hmax (by norm_num) hstep
      (fun x h1 h2=>by omega)
    have hE:0 < (level D t).card:=by
      by_contra! h
      have he:(level D t).card=0:=by omega
      rw [he] at hcount
      push_cast at hcount
      have ht0:0 < t:=by have :=ht.1; omega
      have hh:0 ≤ ((band D t).card:ℤ)*(2*1*t+1^2):=by positivity
      nlinarith only [hcount,hh]
    obtain ⟨x,hx⟩:=card_pos.mp hE
    exact ⟨x,(mem_filter.mp hx).2⟩

/-- For an integer discrepancy in one residue class, the maximal
endpoint is in that residue class and the next admissible scale
either lies beyond n or has a precise gap of length p. -/
theorem maximal_residue_level (D:γ→ℤ) (m:γ→ℕ) (p n t:ℤ)
    (hp:0 < p) (hn:0 < n) (hD:∀ x,D x=n-p*(m x:ℤ))
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ k:ℕ,t=n-p*(k:ℤ) ∧
      ((t=n ∧ level D t=band D t) ∨
       (t < n ∧ t+p ≤ n ∧
          ((band D t).card:ℤ)*(2*p*t+p^2)<
          ((level D t).card:ℤ)*(t+p)^2)):=by
  classical
  have hupper(x:γ):D x ≤ n:=by
    rw [hD]
    exact sub_le_self _ (mul_nonneg hp.le (by positivity))
  obtain ⟨x,hx⟩:=maximal_attainment D p n t hp hn hupper ht hmax
  have hk:t=n-p*(m x:ℤ):=hx.symm.trans (hD x)
  refine ⟨m x,hk,?_⟩
  by_cases htn:t=n
  · refine Or.inl ⟨htn,?_⟩
    apply le_antisymm (level_subset_band D t (by have :=ht.1; omega))
    intro y hy
    have hb:t ≤ D y∧D y < 2*t:=(mem_filter.mp hy).2
    have hu:=hupper y
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · have htlt:t < n:=by have :=ht.2.1; omega
    have hm:0 < (m x:ℤ):=by
      by_contra! h
      have hh:(m x:ℤ)=0:=le_antisymm h (by positivity)
      simp [hh] at hk
      omega
    have hpstep:t+p ≤ n:=by
      have hm1:1 ≤ (m x:ℤ):=by omega
      have hprod:=mul_le_mul_of_nonneg_left hm1 hp.le
      nlinarith only [hk,hprod]
    have hgap (y:γ)(hy1:t ≤ D y)(hy2:D y < t+p):D y=t:=by
      have hy:=hD y
      by_contra hne
      have hmle:(m y:ℤ) ≤ (m x:ℤ):=by
        by_contra! h
        have hh:=mul_lt_mul_of_pos_left h hp
        nlinarith only [hk,hy,hy1,hh]
      have hmne:(m y:ℤ)≠(m x:ℤ):=by
        intro he
        apply hne
        rw [hy,he,←hk]
      have hm1:(m y:ℤ)+1 ≤ (m x:ℤ):=by omega
      have hh:=mul_le_mul_of_nonneg_left hm1 hp.le
      nlinarith only [hk,hy,hy2,hh]
    exact Or.inr ⟨htlt,hpstep,maximal_bottom_count D p n t p ht hmax hp hpstep hgap⟩

/-- For p ≥ 256 and t ≤ p²/256, the exact bottom level is automatically
large enough to supply the covariance-subfamily mass after dividing
out the p−1 scalar copies. -/
theorem maximal_bottom_share (D:γ→ℤ) (m:γ→ℕ) (p n t:ℤ)
    (hp:256 ≤ p) (hn:0 < n) (hD:∀ x,D x=n-p*(m x:ℤ))
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (htsmall:256*t ≤ p^2):
    128*((band D t).card:ℤ) ≤ p*((level D t).card:ℤ):=by
  classical
  let M:ℤ:=(band D t).card
  let E:ℤ:=(level D t).card
  have hM:0 ≤ M:=by dsimp [M]; positivity
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hp0:0 < p:=by omega
  have ht0:0 < t:=by have :=ht.1; omega
  obtain ⟨k,hk,hcases⟩:=maximal_residue_level D m p n t hp0 hn hD ht hmax
  rcases hcases with ⟨_,he⟩|⟨_,_,hcount⟩
  · change 128*M ≤ p*E
    have he':E=M:=by simp [E,M,he]
    rw [he']
    exact mul_le_mul_of_nonneg_right (by omega) hM
  · have hc:M*(2*p*t+p^2) < E*(t+p)^2:=hcount
    have hh:M*p*(t+p) ≤ M*(2*p*t+p^2):=by
      have hpM:0 ≤ M*p*t:=by positivity
      nlinarith only [hpM]
    have hfactor:0 < t+p:=by omega
    have h1:M*p ≤ E*(t+p):=by
      apply le_of_mul_le_mul_left _ hfactor
      have hw:=hh.trans hc.le
      nlinarith only [hw]
    have hpt:128*(t+p) ≤ p^2:=by
      have hp2:=mul_le_mul_of_nonneg_right hp hp0.le
      nlinarith only [hp2,htsmall]
    have h2:128*(M*p) ≤ 128*(E*(t+p)):=mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3:E*(128*(t+p)) ≤ E*p^2:=mul_le_mul_of_nonneg_left hpt hE
    have h4:p*(128*M) ≤ p*(p*E):=by nlinarith only [h2,h3]
    exact le_of_mul_le_mul_left h4 hp0

end PositiveR_Green68MaximalBandLevel
end

-- Extracted module PositiveR_Green68MaximalThinBand; original source SHA256 f57f5d5affd9816a6d2bee676b3f7706fe355fa8a4857507b5b3a609f1beb719
section
/-! Credit @eetswa7 (AI-assisted). A universally forced thin
near-bottom part of the maximal band, not a hypothetical
decomposition. It supplies the required projective mass for the
aggregate covariance bridge in every scale, rather than just t ≤ p²/256. -/
open scoped Classical
open Finset
namespace PositiveR_Green68MaximalThinBand
open PositiveR_Green68MaximalBandLevel
variable {γ:Type*} [Fintype γ]

private noncomputable def thin (D:γ→ℤ) (t e:ℤ):Finset γ :=
  (band D t).filter fun x=>D x < t+e

theorem thin_subset_band (D:γ→ℤ) (t e:ℤ):thin D t e⊆band D t:=
  filter_subset _ _

theorem maximal_thin_count (D:γ→ℤ) (p n t e:ℤ)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t)
    (he:0 < e) (htn:t+e ≤ n):
    ((band D t).card:ℤ)*(2*e*t+e^2)<
       ((thin D t e).card:ℤ)*(t+e)^2:=by
  classical
  have ht0:0 < t:=by have :=ht.1; omega
  have hnot: ¬ good D p n (t+e):=by
    intro h
    have hh:=hmax _ h
    omega
  have hfail:64*((band D (t+e)).card:ℤ)*(t+e)^2 < p^3*n^2:=by
    by_contra! h
    exact hnot ⟨by omega,htn,h⟩
  have hsub:band D t\thin D t e⊆band D (t+e):=by
    intro x hx
    obtain ⟨hxB,hxE⟩:=mem_sdiff.mp hx
    have hB:(t ≤ D x∧D x < 2*t):=(mem_filter.mp hxB).2
    have hl:t+e ≤ D x:=by
      by_contra! h
      exact hxE (mem_filter.mpr ⟨hxB,h⟩)
    exact mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
  have hncard:=card_le_card hsub
  rw [card_sdiff_of_subset (thin_subset_band D t e)] at hncard
  have hEcard:=card_le_card (thin_subset_band D t e)
  have hcard:((band D t).card:ℤ)-((thin D t e).card:ℤ) ≤ ((band D (t+e)).card:ℤ):=by
    have hc:(((band D t).card-(thin D t e).card:ℕ):ℤ) ≤ ((band D (t+e)).card:ℤ):=by
      exact_mod_cast hncard
    rwa [Nat.cast_sub hEcard] at hc
  have hm:=mul_le_mul_of_nonneg_right hcard (sq_nonneg (t+e))
  have hg:=ht.2.2
  nlinarith only [hm,hg,hfail]

/-- Width chosen of size ceil(256*t/p), between 1 and t. -/
theorem thin_width (p t:ℤ) (hp:256 ≤ p) (ht:0 < t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ p*e∧p*e < 256*t+p:=by
  let q:ℤ:=(256*t-1)/p
  let e:ℤ:=q+1
  have hp0:0 < p:=by omega
  have hq:0 ≤ q:=Int.ediv_nonneg (by omega) hp0.le
  have hrem0:=Int.emod_nonneg (256*t-1) (show p≠0 by omega)
  have hrem1:=Int.emod_lt_of_pos (256*t-1) hp0
  have hdiv:=Int.ediv_mul_add_emod (256*t-1) p
  change q*p+(256*t-1)%p=256*t-1 at hdiv
  have hlow:q*p < 256*t:=by omega
  have hhigh:256*t ≤ p*e:=by
    dsimp [e]
    nlinarith only [hdiv,hrem1]
  have hup:p*e < 256*t+p:=by
    dsimp [e]
    nlinarith only [hlow]
  have het:e ≤ t:=by
    by_contra! h
    have hq1:t ≤ q:=by dsimp [e] at h; omega
    have hprod:=mul_le_mul_of_nonneg_right hq1 hp0.le
    have hprod2:=mul_le_mul_of_nonneg_right hp ht.le
    nlinarith only [hlow,hprod,hprod2]
  exact ⟨e,by dsimp [e]; omega,het,hhigh,hup⟩

/-- The thin lower band contains enough actual forms in all regimes:
p|thin| ≥ 128|R|. No cap assumption or extra geometric decomposition. -/
theorem maximal_thin_share (D:γ→ℤ) (p n t e:ℤ)
    (hp:256 ≤ p) (he:0 < e) (hwidth:256*t ≤ p*e)
    (hupper:∀ x,D x ≤ n) (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    128*((band D t).card:ℤ) ≤ p*((thin D t e).card:ℤ):=by
  classical
  let M:ℤ:=(band D t).card
  let E:ℤ:=(thin D t e).card
  have hM:0 ≤ M:=by dsimp [M]; positivity
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hp0:0 < p:=by omega
  have ht0:0 < t:=by have :=ht.1; omega
  by_cases htn:t+e ≤ n
  · have hc:M*(2*e*t+e^2) < E*(t+e)^2:=maximal_thin_count D p n t e ht hmax he htn
    have hh:M*e*(t+e) ≤ M*(2*e*t+e^2):=by
      have hh0:0 ≤ M*e*t:=by positivity
      nlinarith only [hh0]
    have hfactor:0 < t+e:=by omega
    have h1:M*e ≤ E*(t+e):=by
      apply le_of_mul_le_mul_left _ hfactor
      have hw:=hh.trans hc.le
      nlinarith only [hw]
    have h2:128*(t+e) ≤ p*e:=by
      have hh0:=mul_le_mul_of_nonneg_right hp he.le
      nlinarith only [hh0,hwidth]
    have h3:p*(M*e) ≤ p*(E*(t+e)):=mul_le_mul_of_nonneg_left h1 hp0.le
    have h4:M*(128*(t+e)) ≤ M*(p*e):=mul_le_mul_of_nonneg_left h2 hM
    have hf:(t+e)*(128*M) ≤ (t+e)*(p*E):=by nlinarith only [h3,h4]
    exact le_of_mul_le_mul_left hf hfactor
  · have heq:thin D t e=band D t:=by
      ext x
      constructor
      · intro hx; exact thin_subset_band D t e hx
      · intro hx
        have hu:=hupper x
        exact mem_filter.mpr ⟨hx,by omega⟩
    change 128*M ≤ p*E
    have hh:E=M:=by simp [E,M,heq]
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by omega) hM

/-- Canonical width choice and forced family mass, without any
small-scale restriction on t. -/
theorem exists_thin_maximal (D:γ→ℤ) (p n t:ℤ)
    (hp:256 ≤ p) (hupper:∀ x,D x ≤ n)
    (ht:good D p n t) (hmax:∀ u,good D p n u→u ≤ t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ p*e∧p*e < 256*t+p∧
       128*((band D t).card:ℤ) ≤ p*((thin D t e).card:ℤ):=by
  obtain ⟨e,he,het,hew,heu⟩:=thin_width p t hp (by have :=ht.1; omega)
  exact ⟨e,he,het,hew,heu,maximal_thin_share D p n t e hp he hew hupper ht hmax⟩

end PositiveR_Green68MaximalThinBand
end

-- Extracted module PositiveR_Green68ProjectiveRayFractionalSelection; original source SHA256 8507824aa929de4100df2c746e71f10d95408e9f9498da4cbd6e7bb80bc1ae7b
section

/-! Credit @eetswa7 (AI-assisted). Exact projection of a scalar-invariant
nonzero form family onto its normalized projective representatives, and
mass-preserving equivalence of fractional selections. This is structural
bookkeeping for the Green68 positive band; it is not a cap bound. -/
namespace PositiveR_Green68ProjectiveRayFractionalSelection
open Finset
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K] {d:ℕ}

private def nzSupport (x:Fin d→K) : Finset (Fin d) := univ.filter fun i=>x i≠0

theorem nzSupport_nonempty (x:Fin d→K) (hx:x≠0) : (nzSupport x).Nonempty := by
  by_contra! hh
  apply hx
  funext i
  by_contra! hi
  have hm : i∈nzSupport x := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [hh] at hm
  simpa using hm

private noncomputable def pivot (x:Fin d→K) (hx:x≠0):Fin d :=
  (nzSupport x).min' (nzSupport_nonempty x hx)

theorem pivot_ne (x:Fin d→K) (hx:x≠0):x (pivot x hx)≠0 := by
  exact (mem_filter.mp (min'_mem (nzSupport x) (nzSupport_nonempty x hx))).2

theorem nonzero_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):a•x≠0 := by
  intro h
  apply hx
  funext i
  have h0 := congrFun h i
  simp [Pi.smul_apply,smul_eq_mul,ha] at h0
  exact h0

theorem pivot_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):
    pivot (a•x) (nonzero_smul x hx a ha)=pivot x hx := by
  have hs:nzSupport (a•x)=nzSupport x := by
    ext i
    simp [nzSupport,Pi.smul_apply,smul_eq_mul,ha]
  unfold pivot
  congr 1

private noncomputable def repr (x:Fin d→K):Fin d→K :=
  if hx:x=0 then 0 else (x (pivot x hx))⁻¹ • x

theorem repr_nonzero (x:Fin d→K) (hx:x≠0):repr x≠0 := by
  unfold repr
  rw [dif_neg hx]
  exact nonzero_smul x hx _ (inv_ne_zero (pivot_ne x hx))

theorem repr_smul (x:Fin d→K) (hx:x≠0) (a:K) (ha:a≠0):
    repr (a•x)=repr x := by
  classical
  unfold repr
  rw [dif_neg (nonzero_smul x hx a ha),dif_neg hx]
  rw [pivot_smul x hx a ha]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [ha,pivot_ne x hx]

theorem scalar_repr (x:Fin d→K) (hx:x≠0):
    (x (pivot x hx))•repr x=x := by
  unfold repr
  rw [dif_neg hx,smul_smul,mul_inv_cancel₀ (pivot_ne x hx),one_smul]

theorem repr_eq_of_ne (x:Fin d→K) (hx:x≠0) : repr x=(x (pivot x hx))⁻¹•x := by
  simp [repr,hx]

theorem repr_idem (x:Fin d→K) (hx:x≠0):repr (repr x)=repr x := by
  have he:=repr_eq_of_ne x hx
  have hq:=repr_nonzero x hx
  have hp : pivot (repr x) hq=pivot x hx := by
    have hh := pivot_smul x hx ((x (pivot x hx))⁻¹) (inv_ne_zero (pivot_ne x hx))
    simpa only [repr,dif_neg hx] using hh
  have hv : repr x (pivot (repr x) hq)=1 := by
    rw [hp,he]
    simp [Pi.smul_apply,smul_eq_mul,pivot_ne x hx]
  rw [repr_eq_of_ne (repr x) hq,hv,inv_one,one_smul]

theorem ray_fiber (R:Finset (Fin d→K)) (h0:∀ x∈R,x≠0)
    (hscale:∀ x∈R,∀ a:K,a≠0→a•x∈R)
    (q:Fin d→K) (hq:q∈R.image repr) :
    (R.filter fun x=>repr x=q)=((univ:Finset K).erase 0).image (fun a=>a•q) := by
  classical
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hq
  have hy0:=h0 y hy
  have hqR:repr y∈R := by
    have he:repr y=(y (pivot y hy0))⁻¹•y := by simp [repr,hy0]
    rw [he]
    exact hscale y hy _ (inv_ne_zero (pivot_ne y hy0))
  ext x
  constructor
  · intro hx
    obtain ⟨hxR,hxq⟩:=mem_filter.mp hx
    have hx0:=h0 x hxR
    refine mem_image.mpr ⟨x (pivot x hx0),?_,?_⟩
    · exact mem_erase.mpr ⟨pivot_ne x hx0,mem_univ _⟩
    · rw [←hxq,scalar_repr x hx0]
  · intro hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    have ha0: a≠0 := (mem_erase.mp ha).1
    exact mem_filter.mpr ⟨hscale _ hqR a ha0,by rw [repr_smul _ (repr_nonzero y hy0) _ ha0,repr_idem y hy0]⟩

theorem ray_fiber_card (R:Finset (Fin d→K)) (h0:∀ x∈R,x≠0)
    (hscale:∀ x∈R,∀ a:K,a≠0→a•x∈R)
    (q:Fin d→K) (hq:q∈R.image repr) :
    (R.filter fun x=>repr x=q).card=Fintype.card K-1 := by
  classical
  rw [ray_fiber R h0 hscale q hq,card_image_of_injective]
  · simp
  · obtain ⟨y,hy,rfl⟩:=mem_image.mp hq
    let j:=pivot (repr y) (repr_nonzero y (h0 y hy))
    intro a b hab
    have he := congrFun hab j
    change a*(repr y j)=b*(repr y j) at he
    exact (mul_right_cancel₀ (pivot_ne _ _)) he

/-- General mass and score preservation by averaging each equal-size ray. -/
theorem average_fibres {α β:Type*} [DecidableEq α] [DecidableEq β]
    (S:Finset α) (T:Finset β) (f:α→β) (m:ℕ) (v:α→ℝ)
    (hm:0 < m) (hmap:∀ x∈S,f x∈T)
    (hcard:∀ q∈T,(S.filter fun x=>f x=q).card=m)
    (hv:∀ x∈S,0 ≤ v x∧v x ≤ 1) :
    ∃ w:β→ℝ,(∀ q∈T,0 ≤ w q∧w q ≤ 1) ∧
      (∑ x∈S,v x)=(m:ℝ)*(∑ q∈T,w q) ∧
      ∀ a:β→ℝ,(∑ x∈S,v x*a (f x))=(m:ℝ)*(∑ q∈T,w q*a q) := by
  classical
  let w q:ℝ:=(∑ x∈S.filter (fun x=>f x=q),v x)/m
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hw:∀ q∈T,0 ≤ w q∧w q ≤ 1:=by
    intro q hq
    constructor
    · apply div_nonneg _ hmR.le
      exact sum_nonneg (fun x hx=>(hv x (mem_filter.mp hx).1).1)
    · apply (div_le_one hmR).mpr
      calc
        _ ≤ ∑ x∈S.filter (fun x=>f x=q),(1:ℝ):=
          sum_le_sum (fun x hx=>(hv x (mem_filter.mp hx).1).2)
        _=m:=by simp [hcard q hq]
  have hwscore : ∀ a:β→ℝ,(∑ x∈S,v x*a (f x))=(m:ℝ)*(∑ q∈T,w q*a q) := by
    intro a
    rw [←sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=f) hmap (fun x=>v x*a (f x)),mul_sum]
    apply sum_congr rfl
    intro q hq
    have he : (∑ x∈S.filter (fun x=>f x=q),v x*a (f x))=
        (∑ x∈S.filter (fun x=>f x=q),v x)*a q := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    rw [he]
    dsimp [w]
    field_simp
  exact ⟨w,hw,by simpa using hwscore (fun _=>(1:ℝ)),hwscore⟩

end PositiveR_Green68ProjectiveRayFractionalSelection
end

-- Extracted module PositiveR_Green68AffineProjectiveRepresentatives; original source SHA256 0bb568460dc9f4294272e68c53f0f4a238ed39dee7b84025fd2b6d0148f81cf0
section
/-! Credit @eetswa7 (AI-assisted). Canonical projective representatives
for the exact affine-form type, reusing the verified scalar-ray
fiber theorem. No geometry or existence premise beyond scalar
invariance of the actual family. -/
open Finset
open scoped Classical
namespace PositiveR_Green68AffineProjectiveRepresentatives
open PositiveR_Green68ProjectiveRayFractionalSelection
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev Form (F:Type*):=(Fin 4→F)×F
private def encode (h:Form F):Fin 5→F:=Fin.cases h.2 h.1
private def decode (w:Fin 5→F):Form F:=(fun i=>w i.succ,w 0)

theorem decode_encode (h:Form F):decode (encode h)=h:=by
  apply Prod.ext
  · funext i
    simp [decode,encode]
  · simp [decode,encode]

theorem encode_decode (w:Fin 5→F):encode (decode w)=w:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [decode,encode]

theorem encode_injective : Function.Injective (encode (F:=F)):=by
  intro x y he
  simpa only [decode_encode] using congrArg decode he

theorem decode_injective : Function.Injective (decode (F:=F)):=by
  intro x y he
  simpa only [encode_decode] using congrArg encode he

theorem encode_smul (h:Form F) (a:F):encode (a•h)=a•encode h:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [encode,Pi.smul_apply]

theorem encode_zero : encode (0:Form F)=0:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [encode]

private noncomputable def rayVectors (S:Finset (Form F)):Finset (Fin 5→F):=
  (S.image encode).image PositiveR_Green68ProjectiveRayFractionalSelection.repr

private noncomputable def rayForms (S:Finset (Form F)):Finset (Form F):=
  (rayVectors S).image decode

theorem vector_nonzero (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (v:Fin 5→F) (hv:v∈S.image encode):v≠0:=by
  classical
  obtain ⟨h,hh,rfl⟩:=mem_image.mp hv
  intro he
  apply h0 h hh
  rw [←encode_zero] at he
  exact encode_injective he

theorem vector_scale (S:Finset (Form F))
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S)
    (v:Fin 5→F) (hv:v∈S.image encode) (a:F) (ha:a≠0):
    a•v∈S.image encode:=by
  classical
  obtain ⟨h,hh,rfl⟩:=mem_image.mp hv
  exact mem_image.mpr ⟨a•h,hscale h hh a ha,encode_smul h a⟩

theorem ray_cardinality (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S):
    S.card=(Fintype.card F-1)*(rayForms S).card:=by
  classical
  let B:=S.image encode
  let U:=B.image PositiveR_Green68ProjectiveRayFractionalSelection.repr
  have hB:B.card=S.card:=card_image_of_injective _ encode_injective
  have hU:(rayForms S).card=U.card:=by
    change (U.image decode).card=U.card
    exact card_image_of_injective _ decode_injective
  have hf (u:Fin 5→F) (hu:u∈U):
      (B.filter fun v=>PositiveR_Green68ProjectiveRayFractionalSelection.repr v=u).card=Fintype.card F-1:=
    ray_fiber_card B (vector_nonzero S h0) (vector_scale S hscale) u hu
  have hh:=card_eq_sum_card_fiberwise (f:=PositiveR_Green68ProjectiveRayFractionalSelection.repr) (s:=B) (t:=U)
    (fun v hv=>mem_image_of_mem PositiveR_Green68ProjectiveRayFractionalSelection.repr hv)
  calc
    _=B.card:=hB.symm
    _=∑ u∈U,(B.filter fun v=>PositiveR_Green68ProjectiveRayFractionalSelection.repr v=u).card:=hh
    _=∑ _u∈U,(Fintype.card F-1):=sum_congr rfl hf
    _=(Fintype.card F-1)*(rayForms S).card:=by simp [hU,Nat.mul_comm]

theorem ray_subset (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S):
    rayForms S⊆S:=by
  classical
  intro h hh
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hh
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
  have hv0:=vector_nonzero S h0 v hv
  have hrepr:PositiveR_Green68ProjectiveRayFractionalSelection.repr v∈S.image encode:=by
    rw [repr_eq_of_ne v hv0]
    exact vector_scale S hscale v hv _ (inv_ne_zero (pivot_ne v hv0))
  obtain ⟨h',hh',he⟩:=mem_image.mp hrepr
  have heq:decode (PositiveR_Green68ProjectiveRayFractionalSelection.repr v)=h':=by rw [←he,decode_encode]
  rw [heq]
  exact hh'

theorem ray_normalized (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (h:Form F) (hh:h∈rayForms S):PositiveR_Green68ProjectiveRayFractionalSelection.repr (encode h)=encode h:=by
  classical
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hh
  rw [encode_decode]
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
  exact repr_idem v (vector_nonzero S h0 v hv)

theorem ray_distinct (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (hscale:∀ h∈S,∀ a:F,a≠0→a•h∈S)
    (h k:Form F) (hh:h∈rayForms S) (hk:k∈rayForms S)
    (a:F) (ha:a≠0) (he:k=a•h):k=h:=by
  classical
  have hv0:encode h≠0:=vector_nonzero S h0 _
    (mem_image_of_mem encode (ray_subset S h0 hscale hh))
  apply encode_injective
  calc
    encode k=PositiveR_Green68ProjectiveRayFractionalSelection.repr (encode k):=(ray_normalized S h0 k hk).symm
    _=PositiveR_Green68ProjectiveRayFractionalSelection.repr (a•encode h):=by rw [he,encode_smul]
    _=PositiveR_Green68ProjectiveRayFractionalSelection.repr (encode h):=repr_smul _ hv0 _ ha
    _=encode h:=ray_normalized S h0 h hh

end PositiveR_Green68AffineProjectiveRepresentatives
end

-- Extracted module PositiveR_Green68MaximalActualThinBand; original source SHA256 458567e74adb434624be5c651e4925ba24d7e3748e5b657d9c9b36553cab22ac
section
/-! Credit @eetswa7 (AI-assisted). Exact R3.H2/H4 positive band with the
same score, good mass, and maximality conditions; written independently
of the large prior parent mirror to keep the Lean dependency narrow.
All scales yield sufficiently many distinct projective rays from a
forced near-bottom interval of width ceil(256t/p). -/
open scoped Classical
open Finset
namespace PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68MaximalBandLevel PositiveR_Green68MaximalThinBand
open PositiveR_Green68AffineProjectiveRepresentatives

private abbrev FormP (p:ℕ):=(Fin 4→ZMod p)×ZMod p
private abbrev Point (p:ℕ):=Fin 4→ZMod p

private noncomputable def I (p:ℕ) [Fact p.Prime] (h:FormP p) (x:Point p):ℤ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0
private noncomputable def D (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):ℤ :=
  ∑ x∈A,I p h x
private noncomputable def hits (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):ℕ :=
  (A.filter fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2=0).card
private noncomputable def R (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Finset (FormP p):=
  band (D p A) t
private noncomputable def S (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ):Finset (FormP p):=
  thin (D p A) t e
private noncomputable def T (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ):Finset (FormP p):=
  rayForms (S p A t e)

theorem D_hit (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):
    D p A h=(A.card:ℤ)-(p:ℤ)*(hits p A h:ℤ):=by
  classical
  unfold D I hits
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem D_upper (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p):
    D p A h ≤ (A.card:ℤ):=by
  rw [D_hit]
  exact sub_le_self _ (mul_nonneg (by positivity) (by positivity))

theorem D_smul (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (h:FormP p)
    (a:ZMod p) (ha:a≠0):D p A (a•h)=D p A h:=by
  classical
  have he (x:Point p):
      (∑ i:Fin 4,(a•h).1 i*x i)+(a•h).2=
        a*((∑ i:Fin 4,h.1 i*x i)+h.2):=by
    change (∑ i:Fin 4,(a*h.1 i)*x i)+a*h.2=_
    simp_rw [mul_assoc,←mul_sum]
    ring
  unfold D
  apply sum_congr rfl
  intro x hx
  unfold I
  rw [he]
  simp [mul_eq_zero,ha]

theorem D_zero_nonpos (p:ℕ) [Fact p.Prime] (A:Finset (Point p)):
    D p A (0:FormP p) ≤ 0:=by
  classical
  have hp:1 ≤ (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  rw [D_hit]
  have hh:hits p A (0:FormP p)=A.card:=by simp [hits]
  rw [hh]
  have hm:=mul_le_mul_of_nonneg_right hp (show 0 ≤ (A.card:ℤ) by positivity)
  nlinarith only [hm]

theorem thin_nonzero (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h:FormP p) (hh:h∈S p A t e):h≠0:=by
  classical
  have hB:h∈band (D p A) t:=(mem_filter.mp hh).1
  have hd:t ≤ D p A h:=(mem_filter.mp hB).2.1
  intro he
  rw [he] at hd
  have hz:=D_zero_nonpos p A
  omega

theorem thin_scale (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (h:FormP p) (hh:h∈S p A t e) (a:ZMod p) (ha:a≠0):
    a•h∈S p A t e:=by
  classical
  have hb:h∈band (D p A) t:=(mem_filter.mp hh).1
  have ht:(t ≤ D p A h∧D p A h < 2*t):=(mem_filter.mp hb).2
  have he:D p A h < t+e:=(mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [D_smul p A h a ha] using ht⟩,
    by rwa [D_smul p A h a ha]⟩

theorem thin_ray_card (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t):(S p A t e).card=(p-1)*(T p A t e).card:=by
  classical
  simpa [T,ZMod.card] using ray_cardinality (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e)

theorem thin_ray_mem (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h:FormP p) (hh:h∈T p A t e):t ≤ D p A h∧D p A h < t+e:=by
  classical
  have hm:h∈S p A t e:=ray_subset (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e) hh
  have hb:h∈band (D p A) t:=(mem_filter.mp hm).1
  exact ⟨(mem_filter.mp hb).2.1,(mem_filter.mp hm).2⟩

theorem thin_ray_distinct (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t e:ℤ)
    (ht:0 < t) (h k:FormP p) (hh:h∈T p A t e) (hk:k∈T p A t e)
    (a:ZMod p) (ha:a≠0) (he:k=a•h):k=h:=by
  classical
  exact ray_distinct (S p A t e) (thin_nonzero p A t e ht) (thin_scale p A t e) h k hh hk a ha he

/-- Structurally forced actual family, valid in every scale.
The last condition is the precise mass threshold of the verified
aggregate covariance direct cap bound. -/
theorem actual_thin_rays (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (t:ℤ) (hp:256 ≤ p)
    (ht:1 ≤ t∧t ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (hmax:∀ u:ℤ,(1 ≤ u∧u ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A u).card:ℤ)*u^2)→u ≤ t):
    ∃ e:ℤ,0 < e∧e ≤ t∧256*t ≤ (p:ℤ)*e∧(p:ℤ)*e < 256*t+p∧
      128*((R p A t).card:ℤ) ≤ (p:ℤ)^2*((T p A t e).card:ℤ) ∧
      (∀ h∈T p A t e,t ≤ D p A h∧D p A h < t+e):=by
  have ht0:0 < t:=by have :=ht.1; omega
  obtain ⟨e,he,het,hew,heu,hShare⟩:=exists_thin_maximal (D p A) p A.card t
    (by exact_mod_cast hp) (D_upper p A) ht hmax
  have hc:=thin_ray_card p A t e ht0
  change 128*((R p A t).card:ℤ) ≤ (p:ℤ)*((S p A t e).card:ℤ) at hShare
  rw [hc,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hShare
  have hh:0 ≤ (p:ℤ)*((T p A t e).card:ℤ):=by positivity
  have hm:128*((R p A t).card:ℤ) ≤ (p:ℤ)^2*((T p A t e).card:ℤ):=by
    nlinarith only [hShare,hh]
  exact ⟨e,he,het,hew,heu,hm,thin_ray_mem p A t e ht0⟩

theorem actual_maximal_endpoint (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (t:ℤ) (hn:0 < A.card)
    (ht:1 ≤ t∧t ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (hmax:∀ u:ℤ,(1 ≤ u∧u ≤ A.card∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A u).card:ℤ)*u^2)→u ≤ t):
    ∃ k:ℕ,t=(A.card:ℤ)-(p:ℤ)*(k:ℤ) ∧
      ((t=(A.card:ℤ) ∧ level (D p A) t=R p A t) ∨
       (t < (A.card:ℤ) ∧ t+(p:ℤ) ≤ A.card ∧
          ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2)<
          ((level (D p A) t).card:ℤ)*(t+(p:ℤ))^2)):=by
  exact maximal_residue_level (D p A) (hits p A) p A.card t
    (by exact_mod_cast (Fact.out:p.Prime).pos) (by exact_mod_cast hn) (D_hit p A) ht hmax

end PositiveR_Green68MaximalActualThinBand
end

-- Extracted module PositiveR_Green68TwoPencilRayCore; original source SHA256 4d9ae08e6493ed65c9e4780347a21089f80950d349856825d4fbf859ad7849fb
section
/-! Credit @eetswa7 (AI-assisted). Normalized projective pencils
are injective modulo scalars. Two distinct pencils can share at
most one normalized pair of projective points. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68DualSecantGeometryCore
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V]

private def pencilVec (f g:V) : Option F→V
  | none=>g
  | some a=>f+a•g

private def pencilCoeff (i:Option F):F×F:=
  match i with
  | none=>(0,1)
  | some a=>(1,a)

theorem pencil_eq_coeff (f g:V) (i:Option F):
    pencilVec f g i=(pencilCoeff i).1•f+(pencilCoeff i).2•g:=by
  cases i <;> simp [pencilCoeff,pencilVec]

theorem pencil_nonzero_of_independent (f g:V)
    (hli:LinearIndependent F ![f,g]) (i:Option F):pencilVec f g i≠0:=by
  intro he
  rw [pencil_eq_coeff] at he
  have hh:=hli.eq_zero_of_pair he
  cases i <;> simp [pencilCoeff] at hh

theorem pencil_projective_injective (f g:V)
    (hli:LinearIndependent F ![f,g]) (i j:Option F) (a:F) (ha:a≠0)
    (he:pencilVec f g j=a•pencilVec f g i):j=i:=by
  simp only [pencil_eq_coeff,smul_add,smul_smul] at he
  have hh:=hli.eq_of_pair he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have h0:(1:F)=a*0:=hh.1
      exact False.elim ((one_ne_zero : (1:F)≠0) (by simpa using h0))
  | some i =>
    cases j with
    | none =>
      have h0:(0:F)=a*1:=hh.1
      exact False.elim (ha (by simpa using h0.symm))
    | some j =>
      have h1:(1:F)=a*1:=hh.1
      have h2:j=a*i:=hh.2
      have ha':a=1:=by simpa using h1.symm
      rw [ha',one_mul] at h2
      simp [h2]

theorem pencil_mem_span (f g:V) (i:Option F):
    pencilVec f g i∈secantSpan (K:=F) f g:=by
  rw [pencil_eq_coeff]
  exact mem_span_pair.mpr ⟨_,_,rfl⟩

private noncomputable def exceptional (K L:Finset (Option F)) (f g h k:V):Finset (Option F×Option F):=
  (K.product L).filter fun ij=>∃ a:F,a≠0∧pencilVec h k ij.2=a•pencilVec f g ij.1

/-- Distinct rank-two projective pencils share at most one ray,
and the normalized pencil parameters are projectively injective. -/
theorem exceptional_card_le_one
    (K L:Finset (Option F)) (f g h k:V)
    (hli:LinearIndependent F ![f,g]) (hlj:LinearIndependent F ![h,k])
    (hne:secantSpan (K:=F) f g≠secantSpan (K:=F) h k):
    (exceptional K L f g h k).card ≤ 1:=by
  classical
  apply card_le_one.mpr
  intro ij hij kl hkl
  obtain ⟨_,a,ha,he⟩:=mem_filter.mp hij
  obtain ⟨_,b,hb,hbrel⟩:=mem_filter.mp hkl
  let W1:=secantSpan (K:=F) f g
  let W2:=secantSpan (K:=F) h k
  let u:=pencilVec f g ij.1
  let v:=pencilVec f g kl.1
  have hu1:u∈W1:=pencil_mem_span f g ij.1
  have hv1:v∈W1:=pencil_mem_span f g kl.1
  have hu2:u∈W2:=by
    have hh:=W2.smul_mem a⁻¹ (pencil_mem_span h k ij.2)
    simpa [he,smul_smul,inv_mul_cancel₀ ha,u] using hh
  have hv2:v∈W2:=by
    have hh:=W2.smul_mem b⁻¹ (pencil_mem_span h k kl.2)
    simpa [hbrel,smul_smul,inv_mul_cancel₀ hb,v] using hh
  have hW1:Module.finrank F W1=2:=secant_rank f g hli
  have hW2:Module.finrank F W2=2:=secant_rank h k hlj
  have hu:u≠0:=pencil_nonzero_of_independent f g hli ij.1
  have hv:v≠0:=pencil_nonzero_of_independent f g hli kl.1
  have hEq:=inf_eq_ray W1 W2 u hW1 hW2 hne hu hu1 hu2
  have hvRay:v∈span F ({u}:Set (V)):=hEq ▸ (show v∈W1⊓W2 from ⟨hv1,hv2⟩)
  obtain ⟨d,hd⟩:=mem_span_singleton.mp hvRay
  have hd0:d≠0:=by
    intro hz
    rw [hz,zero_smul] at hd
    exact hv hd.symm
  have hi:kl.1=ij.1:=pencil_projective_injective f g hli ij.1 kl.1 d hd0 hd.symm
  have hjrel:pencilVec h k kl.2=(b*a⁻¹)•pencilVec h k ij.2:=by
    rw [hbrel,he,hi,smul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]
  have hj:kl.2=ij.2:=pencil_projective_injective h k hlj ij.2 kl.2 _
    (mul_ne_zero hb (inv_ne_zero ha)) hjrel
  exact Prod.ext hi.symm hj.symm


end PositiveR_Green68TwoPencilRayCore
end

-- Extracted module PositiveR_Green68TwoPencilCoverCore; original source SHA256 9c38b1364e99c697745a2765864ea69e05507785c888c9689ad6c5dc6638cf6c
section
/-! Credit @eetswa7 (AI-assisted). Exact two-cover cardinal bound
with an exceptional intersection family. Used for two distinct
near-full empty projective pencils of the actual cap. -/
open scoped Classical
open Finset
namespace PositiveR_Green68TwoPencilCoverCore
variable {α ι κ:Type*}

theorem two_cover_card (A:Finset α) (K:Finset ι) (L:Finset κ)
    (P:ι→α→Prop) (Q:κ→α→Prop) (E:Finset (ι×κ))
    (b c:ℕ)
    (hP:∀ x∈A,∃ i∈K,P i x)
    (hQ:∀ x∈A,∃ j∈L,Q j x)
    (hE:E⊆K.product L)
    (hcap:∀ ij∈K.product L,
      (A.filter fun x=>P ij.1 x∧Q ij.2 x).card ≤ if ij∈E then c else b):
    A.card ≤ b*K.card*L.card+c*E.card:=by
  classical
  let J:=K.product L
  let C:=fun ij:ι×κ=>A.filter fun x=>P ij.1 x∧Q ij.2 x
  have hsub:A⊆J.biUnion C:=by
    intro x hx
    obtain ⟨i,hi,hpi⟩:=hP x hx
    obtain ⟨j,hj,hqj⟩:=hQ x hx
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
      mem_filter.mpr ⟨hx,hpi,hqj⟩⟩
  have hbound (ij:ι×κ) (hij:ij∈J):
      (C ij).card ≤ b+(if ij∈E then c else 0):=by
    have h:=hcap ij hij
    change (C ij).card ≤ if ij∈E then c else b at h
    by_cases he:ij∈E
    · simp [he] at h ⊢
      omega
    · simpa [he] using h
  have hEeq:J.filter (fun ij=>ij∈E)=E:=by
    ext ij
    constructor
    · exact fun hj=>(mem_filter.mp hj).2
    · intro hj
      exact mem_filter.mpr ⟨hE hj,hj⟩
  have hJ:J.card=K.card*L.card:=Finset.card_product _ _
  calc
    _ ≤ (J.biUnion C).card:=card_le_card hsub
    _ ≤ ∑ ij∈J,(C ij).card:=card_biUnion_le
    _ ≤ ∑ ij∈J,(b+(if ij∈E then c else 0)):=sum_le_sum hbound
    _=_:=by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,hEeq,hJ]
      simp [nsmul_eq_mul] <;> ring

/-- At most one exceptional hyperplane pair; this is the actual
situation for two distinct projective pencils. -/
theorem two_cover_one_exception (A:Finset α) (K:Finset ι) (L:Finset κ)
    (P:ι→α→Prop) (Q:κ→α→Prop) (E:Finset (ι×κ))
    (q:ℕ)
    (hP:∀ x∈A,∃ i∈K,P i x)
    (hQ:∀ x∈A,∃ j∈L,Q j x)
    (hE:E⊆K.product L) (hEcard:E.card ≤ 1)
    (hcap:∀ ij∈K.product L,
      (A.filter fun x=>P ij.1 x∧Q ij.2 x).card ≤ if ij∈E then 5*q^2 else 5*q):
    A.card ≤ 5*q^2+5*q*K.card*L.card:=by
  have h:=two_cover_card A K L P Q E (5*q) (5*q^2) hP hQ hE hcap
  have hh:=Nat.mul_le_mul_left (5*q^2) hEcard
  simp at hh
  omega

/-- Three covers with at most one rank-two exception. The predicates
are simultaneous root incidences of the three pencil rays. -/
theorem three_cover_one_exception {τ : Type*} (A:Finset α)
    (K:Finset ι) (L:Finset κ) (M:Finset τ)
    (P:ι→α→Prop) (Q:κ→α→Prop) (R:τ→α→Prop)
    (E:Finset (ι×(κ×τ))) (q:ℕ)
    (hP:∀ x∈A,∃ i∈K,P i x)
    (hQ:∀ x∈A,∃ j∈L,Q j x)
    (hR:∀ x∈A,∃ k∈M,R k x)
    (hE:E⊆K.product (L.product M)) (hEc:E.card ≤ 1)
    (hcap:∀ ijk∈K.product (L.product M),
      (A.filter fun x=>P ijk.1 x∧(Q ijk.2.1 x∧R ijk.2.2 x)).card ≤ if ijk∈E then 5*q else 2):
    A.card ≤ 5*q+2*K.card*L.card*M.card:=by
  classical
  have hQR : ∀ x∈A,∃ jk∈L.product M,Q jk.1 x∧R jk.2 x:=by
    intro x hx
    obtain ⟨j,hj,hq⟩:=hQ x hx
    obtain ⟨k,hk,hr⟩:=hR x hx
    exact ⟨(j,k),mem_product.mpr ⟨hj,hk⟩,hq,hr⟩
  have h:=two_cover_card A K (L.product M) P
    (fun jk x=>Q jk.1 x∧R jk.2 x) E 2 (5*q) hP hQR hE (by
      intro ij hij
      convert hcap ij hij using 1 <;> congr 1 <;> ext x <;> simp)
  have hc:(L.product M).card=L.card*M.card:=Finset.card_product _ _
  rw [hc] at h
  have hE' := Nat.mul_le_mul_left (5*q) hEc
  simp only [mul_one] at hE'
  have he:(2*K.card)*(L.card*M.card)=2*K.card*L.card*M.card:=by ring
  rw [he] at h
  omega

end PositiveR_Green68TwoPencilCoverCore
end

-- Extracted module PositiveR_Green68ActualTwoPencilsLight; original source SHA256 41be94801c448349b9e38d3a91a55dde5f5dd6ddb404b650dc211b2b5b696dfa
section
/-! Credit @eetswa7 (AI-assisted). Actual top-band two-pencil cap
branch with sharp affine slice capacities. Every point has a
missing-ray root in each pencil. Two distinct pencils have at most
one proportional pair; other intersections are affine planes. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68TwoPencilCoverCore PositiveR_Green68DualSecantGeometryCore

private noncomputable def topGood (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g:FormP p):Finset (Option (ZMod p)):=
  univ.filter fun i=>pencilVec f g i∈R p A A.card

private noncomputable def missing (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g:FormP p):Finset (Option (ZMod p)):=
  univ\topGood p A f g

theorem top_good_empty (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g:FormP p) (i:Option (ZMod p)) (hi:i∈topGood p A f g):
    hits p A (pencilVec f g i)=0:=by
  classical
  have hr:pencilVec f g i∈R p A A.card:=(mem_filter.mp hi).2
  have hd:(A.card:ℤ) ≤ D p A (pencilVec f g i):=(mem_filter.mp hr).2.1
  rw [D_hit] at hd
  by_contra! h
  have hh:0 < (hits p A (pencilVec f g i):ℤ):=by exact_mod_cast Nat.pos_of_ne_zero h
  have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
  have hm:=mul_pos hp hh
  omega

theorem pencil_root (p:ℕ) [Fact p.Prime] (f g:FormP p) (x:Point p):
    ∃ i:Option (ZMod p),evalForm p (pencilVec f g i) (lift p x)=0:=by
  let a:=evalForm p f (lift p x)
  let b:=evalForm p g (lift p x)
  by_cases hb:b=0
  · exact ⟨none,hb⟩
  · refine ⟨some (-a/b),?_⟩
    change evalForm p (f+(-a/b)•g) (lift p x)=0
    rw [eval_add,eval_smul,LinearMap.add_apply,LinearMap.smul_apply]
    change a+(-a/b)*b=0
    field_simp [hb] <;> ring

theorem actual_missing_cover (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g:FormP p):
    ∀ x∈A,∃ i∈missing p A f g,evalForm p (pencilVec f g i) (lift p x)=0:=by
  classical
  intro x hx
  obtain ⟨i,hi⟩:=pencil_root p f g x
  have hnot:i∉topGood p A f g:=by
    intro hg
    have hzero:=top_good_empty p A f g i hg
    have hhit:x∈A.filter (fun y=>
        (∑ j:Fin 4,(pencilVec f g i).1 j*y j)+(pencilVec f g i).2=0):=
      mem_filter.mpr ⟨hx,by simpa [eval_lift] using hi⟩
    have hpos:=card_pos.mpr ⟨x,hhit⟩
    unfold hits at hzero
    omega
  exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hnot⟩,hi⟩

theorem missing_card (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g:FormP p):(missing p A f g).card=p+1-(topGood p A f g).card:=by
  classical
  unfold missing
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_option,ZMod.card]

/-- Genuine sharp actual two top-band pencils branch. If their
product of missing rays is O(p), the entire cap is O(p²). -/
theorem actual_two_top_pencils_bound (p:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (f g h k:FormP p) (hli:LinearIndependent (ZMod p) ![f,g])
    (hlj:LinearIndependent (ZMod p) ![h,k])
    (hne:secantSpan (K:=ZMod p) f g≠secantSpan (K:=ZMod p) h k):
    A.card ≤ (p+2)*(p+1-(topGood p A f g).card)*(p+1-(topGood p A h k).card)+
      (p^2+p+2):=by
  classical
  let K:=missing p A f g
  let L:=missing p A h k
  let E:=exceptional K L f g h k
  have hP:=actual_missing_cover p A f g
  have hQ:=actual_missing_cover p A h k
  have hE:E⊆K.product L:=by
    letI : DecidableEq (ZMod p) := Classical.decEq _
    letI : DecidableEq (FormP p) := Classical.decEq _
    exact filter_subset _ _
  have hEc:E.card ≤ 1:=exceptional_card_le_one K L f g h k hli hlj hne
  have hcap (ij:Option (ZMod p)×Option (ZMod p)) (hij:ij∈K.product L):
      (A.filter fun x=>evalForm p (pencilVec f g ij.1) (lift p x)=0∧
        evalForm p (pencilVec h k ij.2) (lift p x)=0).card ≤ if ij∈E then p^2+p+2 else p+2:=by
    by_cases he:ij∈E
    · rw [if_pos he]
      have hs:(A.filter fun x=>evalForm p (pencilVec f g ij.1) (lift p x)=0∧
        evalForm p (pencilVec h k ij.2) (lift p x)=0)⊆
          (A.filter fun x=>(∑ j:Fin 4,(pencilVec f g ij.1).1 j*x j)+(pencilVec f g ij.1).2=0):=by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by
          simpa [eval_lift] using (mem_filter.mp hx).2.1⟩
      exact (card_le_card hs).trans (actual_one_slice_cap p A cap _
        (pencil_nonzero_of_independent f g hli ij.1))
    · rw [if_neg he]
      have hLI:LinearIndependent (ZMod p) ![pencilVec f g ij.1,pencilVec h k ij.2]:=by
        rw [LinearIndependent.pair_iff']
        · intro a ha
          by_cases ha0:a=0
          · rw [ha0,zero_smul] at ha
            exact pencil_nonzero_of_independent h k hlj ij.2 ha.symm
          · apply he
            letI : DecidableEq (ZMod p) := Classical.decEq _
            letI : DecidableEq (FormP p) := Classical.decEq _
            exact mem_filter.mpr ⟨hij,a,ha0,ha.symm⟩
        · exact pencil_nonzero_of_independent f g hli ij.1
      exact actual_two_slice_cap p A cap _ _ hLI
  have hb:=two_cover_card A K L
    (fun i x=>evalForm p (pencilVec f g i) (lift p x)=0)
    (fun j x=>evalForm p (pencilVec h k j) (lift p x)=0)
    E (p+2) (p^2+p+2) hP hQ hE (by
      intro ij hij
      convert hcap ij hij using 1 <;> congr 1 <;> ext x <;> simp)
  have hE' := Nat.mul_le_mul_left (p^2+p+2) hEc
  simp only [mul_one] at hE'
  change A.card ≤ (p+2)*K.card*L.card+(p^2+p+2)*E.card at hb
  have hfinal:A.card ≤ (p+2)*K.card*L.card+(p^2+p+2):=by omega
  rw [show K.card=p+1-(topGood p A f g).card from missing_card p A f g,
      show L.card=p+1-(topGood p A h k).card from missing_card p A h k] at hfinal
  exact hfinal

end PositiveR_Green68ActualTwoPencilsLight
end

-- Extracted module PositiveR_Green68TriplePencilGeometry; original source SHA256 97ee6f6a809957926804dac11ed200e49ddb2a2a7102d416272aca4a581355c1
section
/-! Credit @eetswa7 (AI-assisted). Three projective pencils in
general position: pairwise disjoint rank-two spans, third meets
the first two's direct sum in at most one ray. There is at most
one dependent triple of normalized rays, since the common ray
has unique two nonzero components in the direct sum. This is
actual local geometric structure, not a global moment. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68TriplePencilGeometry
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68TwoPencilRayCore
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V]

theorem independent_of_inf_bot (W W':Submodule F V) (hbot:W⊓W'=⊥)
    (a b:V) (ha:a∈W) (hb:b∈W') (ha0:a≠0) (hb0:b≠0):
    LinearIndependent F ![a,b]:=by
  apply (LinearIndependent.pair_iff' (K:=F) ha0).mpr
  intro t he
  have hmem:b∈W:=he ▸ W.smul_mem t ha
  have hboth:b∈W⊓W':=⟨hmem,hb⟩
  rw [hbot] at hboth
  exact hb0 (by simpa using hboth)

theorem direct_components_unique (W W':Submodule F V) (hbot:W⊓W'=⊥)
    (a b a' b':V) (ha:a∈W) (hb:b∈W') (ha':a'∈W) (hb':b'∈W')
    (he:a+b=a'+b'):a=a' ∧ b=b':=by
  have hd:a-a'=b'-b:=by
    calc
      _=(a+b)-(a'+b')+(b'-b):=by module
      _=_:=by rw [he,sub_self,zero_add]
  have h1:a-a'∈W:=W.sub_mem ha ha'
  have h2:a-a'∈W':=hd.symm ▸ W'.sub_mem hb' hb
  have hboth:a-a'∈W⊓W':=⟨h1,h2⟩
  rw [hbot] at hboth
  have hEq:a=a':=sub_eq_zero.mp (by simpa using hboth)
  rw [hEq] at he
  exact ⟨hEq,add_left_cancel he⟩

theorem third_coefficients_nonzero (W1 W2 W3:Submodule F V)
    (h13:W1⊓W3=⊥) (h23:W2⊓W3=⊥)
    (a b c:V) (ha:a∈W1) (hb:b∈W2) (hc:c∈W3) (hc0:c≠0)
    (s t:F) (he:s•a+t•b=c):s≠0 ∧ t≠0:=by
  constructor
  · intro hs
    rw [hs,zero_smul,zero_add] at he
    have hmem:c∈W2:=he ▸ W2.smul_mem t hb
    have hboth:c∈W2⊓W3:=⟨hmem,hc⟩
    rw [h23] at hboth
    exact hc0 (by simpa using hboth)
  · intro ht
    rw [ht,zero_smul,add_zero] at he
    have hmem:c∈W1:=he ▸ W1.smul_mem s ha
    have hboth:c∈W1⊓W3:=⟨hmem,hc⟩
    rw [h13] at hboth
    exact hc0 (by simpa using hboth)

theorem rank_one_same_ray (W:Submodule F V) (hd:Module.finrank F W ≤ 1)
    (c c':V) (hc:c∈W) (hc':c'∈W) (hc0:c≠0):
    c'∈span F ({c}:Set V):=by
  have hle:span F ({c}:Set V) ≤ W:=span_le.mpr (by simpa using hc)
  have hdim:Module.finrank F (span F ({c}:Set V))=1:=finrank_span_singleton hc0
  have hlo:=Submodule.finrank_mono hle
  have he:=Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rwa [he]

private abbrev TripleLabel (F:Type*):=Option F×(Option F×Option F)

private noncomputable def dependentTriples (K L M:Finset (Option F))
    (f1 g1 f2 g2 f3 g3:V):Finset (TripleLabel F):=
  (K.product (L.product M)).filter fun q=>
    pencilVec f3 g3 q.2.2∈secantSpan (K:=F) (pencilVec f1 g1 q.1) (pencilVec f2 g2 q.2.1)

theorem mem_dependentTriples (K L M:Finset (Option F))
    (f1 g1 f2 g2 f3 g3:V) (q:TripleLabel F):
    q∈dependentTriples K L M f1 g1 f2 g2 f3 g3↔
      q∈K.product (L.product M) ∧
      pencilVec f3 g3 q.2.2∈secantSpan (K:=F) (pencilVec f1 g1 q.1) (pencilVec f2 g2 q.2.1):=by
  classical
  unfold dependentTriples
  exact mem_filter

/-- Genuine uniqueness of dependent labels for three skew pencils
with at most one common ray in the third-span/direct-sum intersection. -/
theorem dependentTriples_card_le_one (K L M:Finset (Option F))
    (f1 g1 f2 g2 f3 g3:V)
    (hi1:LinearIndependent F ![f1,g1])
    (hi2:LinearIndependent F ![f2,g2])
    (hi3:LinearIndependent F ![f3,g3])
    (h12:secantSpan (K:=F) f1 g1⊓secantSpan (K:=F) f2 g2=⊥)
    (h13:secantSpan (K:=F) f1 g1⊓secantSpan (K:=F) f3 g3=⊥)
    (h23:secantSpan (K:=F) f2 g2⊓secantSpan (K:=F) f3 g3=⊥)
    (hd:Module.finrank F (secantSpan (K:=F) f3 g3⊓
      (secantSpan (K:=F) f1 g1⊔secantSpan (K:=F) f2 g2):Submodule F V) ≤ 1):
    (dependentTriples K L M f1 g1 f2 g2 f3 g3).card ≤ 1:=by
  classical
  apply card_le_one.mpr
  intro q hq r hr
  let W1:=secantSpan (K:=F) f1 g1
  let W2:=secantSpan (K:=F) f2 g2
  let W3:=secantSpan (K:=F) f3 g3
  let a:=pencilVec f1 g1 q.1
  let b:=pencilVec f2 g2 q.2.1
  let c:=pencilVec f3 g3 q.2.2
  let a':=pencilVec f1 g1 r.1
  let b':=pencilVec f2 g2 r.2.1
  let c':=pencilVec f3 g3 r.2.2
  have ha:a∈W1:=pencil_mem_span f1 g1 _
  have hb:b∈W2:=pencil_mem_span f2 g2 _
  have hc:c∈W3:=pencil_mem_span f3 g3 _
  have ha':a'∈W1:=pencil_mem_span f1 g1 _
  have hb':b'∈W2:=pencil_mem_span f2 g2 _
  have hc':c'∈W3:=pencil_mem_span f3 g3 _
  have hc0:c≠0:=pencil_nonzero_of_independent f3 g3 hi3 _
  have hc'0:c'≠0:=pencil_nonzero_of_independent f3 g3 hi3 _
  have hdq:c∈secantSpan (K:=F) a b:= ((mem_dependentTriples K L M f1 g1 f2 g2 f3 g3 q).mp hq).2
  have hdr:c'∈secantSpan (K:=F) a' b':= ((mem_dependentTriples K L M f1 g1 f2 g2 f3 g3 r).mp hr).2
  obtain ⟨s,t,he⟩:=mem_span_pair.mp hdq
  obtain ⟨s',t',he'⟩:=mem_span_pair.mp hdr
  have hc12:c∈W1⊔W2:=he ▸ (W1⊔W2).add_mem
    ((W1⊔W2).smul_mem s ((show W1 ≤ W1⊔W2 from le_sup_left) ha)) ((W1⊔W2).smul_mem t ((show W2 ≤ W1⊔W2 from le_sup_right) hb))
  have hc12':c'∈W1⊔W2:=he' ▸ (W1⊔W2).add_mem
    ((W1⊔W2).smul_mem s' ((show W1 ≤ W1⊔W2 from le_sup_left) ha')) ((W1⊔W2).smul_mem t' ((show W2 ≤ W1⊔W2 from le_sup_right) hb'))
  have hcRay:c'∈span F ({c}:Set V):=rank_one_same_ray (W3⊓(W1⊔W2)) hd c c'
    ⟨hc,hc12⟩ ⟨hc',hc12'⟩ hc0
  obtain ⟨u,hu⟩:=mem_span_singleton.mp hcRay
  have hu0:u≠0:=by
    intro hz
    rw [hz,zero_smul] at hu
    exact hc'0 hu.symm
  have hiC:r.2.2=q.2.2:=pencil_projective_injective f3 g3 hi3 _ _ u hu0 hu.symm
  have hcEq:c'=c:=congrArg (pencilVec f3 g3) hiC
  have hst:=third_coefficients_nonzero W1 W2 W3 h13 h23 a b c ha hb hc hc0 s t he
  have hst':=third_coefficients_nonzero W1 W2 W3 h13 h23 a' b' c' ha' hb' hc' hc'0 s' t' he'
  have hsum:s•a+t•b=s'•a'+t'•b':=he.trans (hcEq.symm.trans he'.symm)
  have huniq:=direct_components_unique W1 W2 h12 (s•a) (t•b) (s'•a') (t'•b')
    (W1.smul_mem s ha) (W2.smul_mem t hb) (W1.smul_mem s' ha') (W2.smul_mem t' hb') hsum
  have haRel:a'=(s'⁻¹*s)•a:=by
    have h:=congrArg (fun z:V=>s'⁻¹•z) huniq.1
    simpa only [smul_smul,inv_mul_cancel₀ hst'.1,one_smul] using h.symm
  have hbRel:b'=(t'⁻¹*t)•b:=by
    have h:=congrArg (fun z:V=>t'⁻¹•z) huniq.2
    simpa only [smul_smul,inv_mul_cancel₀ hst'.2,one_smul] using h.symm
  have hiA:r.1=q.1:=pencil_projective_injective f1 g1 hi1 _ _ _
    (mul_ne_zero (inv_ne_zero hst'.1) hst.1) haRel
  have hiB:r.2.1=q.2.1:=pencil_projective_injective f2 g2 hi2 _ _ _
    (mul_ne_zero (inv_ne_zero hst'.2) hst.2) hbRel
  exact Prod.ext hiA.symm (Prod.ext hiB.symm hiC.symm)

/-- Geometric rank condition follows automatically when the third
rank-two space is not contained in the direct sum of the first two. -/
theorem inf_rank_le_one_of_not_le (W1 W2 W3:Submodule F V)
    (hW3:Module.finrank F W3=2) (hne:¬W3 ≤ W1⊔W2):
    Module.finrank F (W3⊓(W1⊔W2):Submodule F V) ≤ 1:=by
  have hneq:W3⊓(W1⊔W2)≠W3:=by
    intro he
    exact hne (by rw [←he]; exact inf_le_right)
  have hlt:W3⊓(W1⊔W2) < W3:=lt_of_le_of_ne inf_le_left hneq
  have hd:=Submodule.finrank_lt_finrank_of_lt hlt
  rw [hW3] at hd
  omega

end PositiveR_Green68TriplePencilGeometry
end

-- Extracted module PositiveR_Green68IntersectingPencilFamily; original source SHA256 2acb98b85f0191403bc160a5c1fb061848a2768cd1dfa7a12e64f509a6407ae7
section
/-! Credit @eetswa7 (AI-assisted). Pairwise intersecting projective
pencil family is either concurrent on the first two's common ray,
or contained in their rank-three span. This is local line geometry,
useful for the rich-pencil structural inverse; no global moments. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68IntersectingPencilFamily
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68TriplePencilGeometry
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V]

theorem exists_mem_ne_zero (W:Submodule F V) (hne:W≠⊥):
    ∃ x∈W,x≠0:=by
  by_contra! h
  apply hne
  apply le_antisymm
  · intro x hx
    have hz:=h x hx
    simpa [hz]
  · exact bot_le

theorem nonzero_ray_span_le_of_mem (W:Submodule F V) (x y:V)
    (hy:y∈W) (hy0:y≠0) (hxy:y∈span F ({x}:Set V)):x∈W:=by
  obtain ⟨a,ha⟩:=mem_span_singleton.mp hxy
  have ha0:a≠0:=by
    intro hz
    rw [hz,zero_smul] at ha
    exact hy0 ha.symm
  have h:=W.smul_mem a⁻¹ hy
  rw [←ha,smul_smul,inv_mul_cancel₀ ha0,one_smul] at h
  exact h

theorem pairwise_intersecting_pencil_family
    (S:Finset (Submodule F V)) (L1 L2:Submodule F V)
    (h1:L1∈S) (h2:L2∈S) (hne:L1≠L2)
    (hrank:∀ L∈S,Module.finrank F L=2)
    (hmeet:∀ L∈S,∀ M∈S,L≠M→L⊓M≠⊥):
    (∀ L∈S,L1⊓L2 ≤ L) ∨ (∀ L∈S,L ≤ L1⊔L2):=by
  classical
  by_cases hstar:∀ L∈S,L1⊓L2 ≤ L
  · exact Or.inl hstar
  · push_neg at hstar
    obtain ⟨L3,h3,h3R⟩:=hstar
    have h31:L1≠L3:=by intro he; apply h3R; rw [←he]; exact inf_le_left
    have h32:L2≠L3:=by intro he; apply h3R; rw [←he]; exact inf_le_right
    obtain ⟨u,hu,hu0⟩:=exists_mem_ne_zero _ (hmeet L1 h1 L3 h3 h31)
    obtain ⟨v,hv,hv0⟩:=exists_mem_ne_zero _ (hmeet L2 h2 L3 h3 h32)
    have hLI:LinearIndependent F ![u,v]:=by
      apply (LinearIndependent.pair_iff' (K:=F) hu0).mpr
      intro a he
      have hvRay:v∈span F ({u}:Set V):=mem_span_singleton.mpr ⟨a,he⟩
      have hu2:u∈L2:=nonzero_ray_span_le_of_mem L2 u v hv.1 hv0 hvRay
      have hR:=inf_eq_ray L1 L2 u (hrank L1 h1) (hrank L2 h2) hne hu0 hu.1 hu2
      apply h3R
      rw [hR]
      exact span_le.mpr (by simpa using hu.2)
    have hSpan3:secantSpan (K:=F) u v=L3:=by
      apply Submodule.eq_of_le_of_finrank_eq
      · apply span_le.mpr
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl|rfl
        · exact hu.2
        · exact hv.2
      · rw [secant_rank u v hLI,hrank L3 h3]
    have h3W:L3 ≤ L1⊔L2:=by
      rw [←hSpan3]
      apply span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact (show L1 ≤ L1⊔L2 from le_sup_left) hu.1
      · exact (show L2 ≤ L1⊔L2 from le_sup_right) hv.1
    right
    intro L hL
    by_contra! hLW
    have hL1:L≠L1:=by intro he; apply hLW; rw [he]; exact le_sup_left
    have hL2:L≠L2:=by intro he; apply hLW; rw [he]; exact le_sup_right
    have hL3:L≠L3:=by intro he; apply hLW; rw [he]; exact h3W
    obtain ⟨a,ha,ha0⟩:=exists_mem_ne_zero _ (hmeet L hL L1 h1 hL1)
    obtain ⟨b,hb,hb0⟩:=exists_mem_ne_zero _ (hmeet L hL L2 h2 hL2)
    obtain ⟨c,hc,hc0⟩:=exists_mem_ne_zero _ (hmeet L hL L3 h3 hL3)
    let J:=L⊓(L1⊔L2)
    have hJ:Module.finrank F J ≤ 1:=inf_rank_le_one_of_not_le L1 L2 L (hrank L hL) hLW
    have haJ:a∈J:=⟨ha.1,(show L1 ≤ L1⊔L2 from le_sup_left) ha.2⟩
    have hbJ:b∈J:=⟨hb.1,(show L2 ≤ L1⊔L2 from le_sup_right) hb.2⟩
    have hcJ:c∈J:=⟨hc.1,h3W hc.2⟩
    have hbRay:b∈span F ({a}:Set V):=rank_one_same_ray J hJ a b haJ hbJ ha0
    have hcRay:c∈span F ({a}:Set V):=rank_one_same_ray J hJ a c haJ hcJ ha0
    have ha2:a∈L2:=nonzero_ray_span_le_of_mem L2 a b hb.2 hb0 hbRay
    have ha3:a∈L3:=nonzero_ray_span_le_of_mem L3 a c hc.2 hc0 hcRay
    have hR:=inf_eq_ray L1 L2 a (hrank L1 h1) (hrank L2 h2) hne ha0 ha.2 ha2
    apply h3R
    rw [hR]
    exact span_le.mpr (by simpa using ha3)

end PositiveR_Green68IntersectingPencilFamily
end

-- Extracted module EmptyTriplePencilBound; original source SHA256 57fd2c30210be62947e4562d3143f339b083e29377e596202f945530556682d5
section

/-! Credit @eetswa7 (AI-assisted). Empty-top exact exceptional pivot
budget: a third pencil not through the common pivot replaces a 3D
cap loss by a sum of 2D cap slices. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68EmptyTriplePencilBound
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68TwoPencilCoverCore PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68IntersectingPencilFamily
variable (p:ℕ) [Fact p.Prime]

private abbrev F:=ZMod p
private abbrev W:=Submodule (F p) (FormP p)
private abbrev O:=Option (F p)

private noncomputable def miss (A:Finset (Point p)) (f g:FormP p):Finset (O p):=
  univ\topGood p A f g

theorem miss_card (A:Finset (Point p)) (f g:FormP p):
    (miss p A f g).card=p+1-(topGood p A f g).card:=by
  classical
  unfold miss
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_option,ZMod.card]

theorem top_missing_root (A:Finset (Point p)) (f g:FormP p) :
    ∀ x∈A,∃ i∈miss p A f g,evalForm p (pencilVec f g i) (lift p x)=0 :=
  actual_missing_cover p A f g

private noncomputable def slice (A:Finset (Point p)) (h:FormP p):Finset (Point p):=
    A.filter fun x=>evalForm p h (lift p x)=0

theorem exceptional_common (K L:Finset (O p)) (f g h k:FormP p)
    (ij:O p×O p) (hE:ij∈exceptional K L f g h k):
    pencilVec f g ij.1∈secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k:=by
  simp only [exceptional,mem_filter] at hE
  obtain ⟨_,a,ha,he⟩:=hE
  refine ⟨pencil_mem_span f g ij.1,?_⟩
  have hmem: a⁻¹•pencilVec h k ij.2∈secantSpan (K:=F p) h k :=
    (secantSpan (K:=F p) h k).smul_mem _ (pencil_mem_span h k ij.2)
  rwa [he,smul_smul,inv_mul_cancel₀ ha,one_smul] at hmem

theorem two_top_with_pivot_budget (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (f g h k:FormP p) (hli:LinearIndependent (F p) ![f,g])
    (hlj:LinearIndependent (F p) ![h,k])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h k)
    (C:ℕ)
    (hC:∀ v:FormP p,v≠0→v∈secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k→
      (slice p A v).card ≤ C):
    A.card ≤ (p+2)*(miss p A f g).card*(miss p A h k).card+C:=by
  classical
  let K:=miss p A f g
  let L:=miss p A h k
  let E:=exceptional K L f g h k
  have hP:=top_missing_root p A f g
  have hQ:=top_missing_root p A h k
  have hE:E⊆K.product L:=by
    intro ij hij
    simp only [E,exceptional,mem_filter] at hij
    exact hij.1
  have hEc:E.card ≤ 1:=exceptional_card_le_one K L f g h k hli hlj hne
  have hcap (ij:O p×O p) (hij:ij∈K.product L):
      (A.filter fun x=>evalForm p (pencilVec f g ij.1) (lift p x)=0∧
        evalForm p (pencilVec h k ij.2) (lift p x)=0).card ≤ if ij∈E then C else p+2:=by
    by_cases he:ij∈E
    · rw [if_pos he]
      have hs:(A.filter fun x=>evalForm p (pencilVec f g ij.1) (lift p x)=0∧
        evalForm p (pencilVec h k ij.2) (lift p x)=0)⊆slice p A (pencilVec f g ij.1):=by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
      exact (card_le_card hs).trans (hC _ (pencil_nonzero_of_independent f g hli _)
        (exceptional_common p K L f g h k ij he))
    · rw [if_neg he]
      have hLI:LinearIndependent (F p) ![pencilVec f g ij.1,pencilVec h k ij.2]:=by
        rw [LinearIndependent.pair_iff']
        · intro a ha
          by_cases ha0:a=0
          · rw [ha0,zero_smul] at ha
            exact pencil_nonzero_of_independent h k hlj ij.2 ha.symm
          · apply he
            simp only [E,exceptional,mem_filter]
            exact ⟨hij,a,ha0,ha.symm⟩
        · exact pencil_nonzero_of_independent f g hli ij.1
      exact actual_two_slice_cap p A cap _ _ hLI
  have hb:=two_cover_card A K L
    (fun i x=>evalForm p (pencilVec f g i) (lift p x)=0)
    (fun j x=>evalForm p (pencilVec h k j) (lift p x)=0)
    E (p+2) C hP hQ hE (by
      intro ij hij
      convert hcap ij hij using 1 <;> congr 1 <;> ext x <;> simp)
  have hE' := Nat.mul_le_mul_left C hEc
  simp only [mul_one] at hE'
  change A.card ≤ (p+2)*K.card*L.card+C*E.card at hb
  change A.card ≤ (p+2)*K.card*L.card+C
  omega

theorem slice_pencil_exterior_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (v f g:FormP p) (hv:v≠0) (hvout:v∉secantSpan (K:=F p) f g)
    (hli:LinearIndependent (F p) ![f,g]):
    (slice p A v).card ≤ (p+2)*(miss p A f g).card:=by
  classical
  let P:=miss p A f g
  let B:=slice p A v
  let C (i:O p):Finset (Point p):=
    B.filter fun x=>evalForm p (pencilVec f g i) (lift p x)=0
  have hs:B⊆P.biUnion C:=by
    intro x hx
    have hxA:x∈A:=(mem_filter.mp hx).1
    obtain ⟨i,hi,he⟩:=top_missing_root p A f g x hxA
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,he⟩⟩
  have hcap:∀ i∈P,(C i).card ≤ p+2:=by
    intro i hi
    have hi0:pencilVec f g i≠0:=pencil_nonzero_of_independent f g hli i
    have hiL:pencilVec f g i∈secantSpan (K:=F p) f g:=pencil_mem_span f g i
    have hLI:LinearIndependent (F p) ![v,pencilVec f g i]:=by
      rw [LinearIndependent.pair_iff']
      · intro a ha
        by_cases ha0:a=0
        · rw [ha0,zero_smul] at ha; exact hi0 ha.symm
        · have he: a⁻¹•pencilVec f g i∈secantSpan (K:=F p) f g:=
            (secantSpan (K:=F p) f g).smul_mem _ hiL
          rw [←ha,smul_smul,inv_mul_cancel₀ ha0,one_smul] at he
          exact hvout he
      · exact hv
    have hsub:C i⊆A.filter fun x=>evalForm p v (lift p x)=0∧evalForm p (pencilVec f g i) (lift p x)=0:=by
      intro x hx
      obtain ⟨hb,hi⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,hi⟩
    exact (card_le_card hsub).trans (actual_two_slice_cap p A cap _ _ hLI)
  calc
    B.card ≤ (P.biUnion C).card:=card_le_card hs
    _ ≤ ∑ i∈P,(C i).card:=card_biUnion_le
    _ ≤ ∑ _i∈P,(p+2):=sum_le_sum hcap
    _=(p+2)*P.card:=by simp [Nat.mul_comm]

theorem three_top_pencils_no_common_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (f g h k a b:FormP p)
    (hli:LinearIndependent (F p) ![f,g]) (hlj:LinearIndependent (F p) ![h,k])
    (hlm:LinearIndependent (F p) ![a,b])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h k)
    (hbot:(secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k)⊓secantSpan (K:=F p) a b=⊥):
    A.card ≤ (p+2)*((miss p A f g).card*(miss p A h k).card+(miss p A a b).card):=by
  classical
  have hC:∀ v:FormP p,v≠0→v∈secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k→
      (slice p A v).card ≤ (p+2)*(miss p A a b).card:=by
    intro v hv hvm
    apply slice_pencil_exterior_bound p A cap v a b hv _ hlm
    intro hthree
    have he:v∈(⊥:W p):=hbot ▸ (show v∈(secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k)⊓secantSpan (K:=F p) a b from ⟨hvm,hthree⟩)
    exact hv (by simpa using he)
  have h:=two_top_with_pivot_budget p A cap f g h k hli hlj hne _ hC
  nlinarith only [h]

theorem two_top_skew_sharp (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (f g h k:FormP p) (hli:LinearIndependent (F p) ![f,g])
    (hlj:LinearIndependent (F p) ![h,k])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h k)
    (hbot:secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k=⊥):
    A.card ≤ (p+2)*(miss p A f g).card*(miss p A h k).card:=by
  have hC:∀ v:FormP p,v≠0→v∈secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k→(slice p A v).card ≤ 0:=by
    intro v hv hvm
    rw [hbot,mem_bot] at hvm
    exact False.elim (hv hvm)
  have h:=two_top_with_pivot_budget p A cap f g h k hli hlj hne 0 hC
  omega

theorem two_top_empty_common_pivot_sharp (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (f g h k v:FormP p) (hli:LinearIndependent (F p) ![f,g])
    (hlj:LinearIndependent (F p) ![h,k])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h k)
    (hv:v≠0) (hv1:v∈secantSpan (K:=F p) f g) (hv2:v∈secantSpan (K:=F p) h k)
    (hempty:hitCount p A v=0):
    A.card ≤ (p+2)*(miss p A f g).card*(miss p A h k).card:=by
  classical
  have hcommon:=inf_eq_ray _ _ v (secant_rank f g hli) (secant_rank h k hlj) hne hv hv1 hv2
  have hC:∀ w:FormP p,w≠0→w∈secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k→(slice p A w).card ≤ 0:=by
    intro w hw hwm
    rw [hcommon] at hwm
    obtain ⟨c,hc⟩:=mem_span_singleton.mp hwm
    have hc0:c≠0:=by intro h; rw [h,zero_smul] at hc; exact hw hc.symm
    have heq:slice p A w=slice p A v:=by
      ext x
      simp only [slice,mem_filter]
      rw [←hc,eval_smul,LinearMap.smul_apply]
      simp [hc0,smul_eq_mul,mul_eq_zero]
    rw [heq]
    have hs:(slice p A v).card=hitCount p A v:=by
      unfold slice hitCount
      congr 1
      ext x
      simp [eval_lift]
    rw [hs,hempty]
  have h:=two_top_with_pivot_budget p A cap f g h k hli hlj hne 0 hC
  omega

end PositiveR_Green68EmptyTriplePencilBound
end

-- Extracted module PositiveR_Green68PencilBasisInvariance; original source SHA256 9f315b55edba79c6dd7907948c19e42da429f5de4f656d43d3a943fc806cac5e
section
/-! Credit @eetswa7 (AI-assisted). Every nonzero ray in a rank-two
pencil has a normalized Option label, and changing the basis
preserves the number of any scalar-invariant selected ray family.
Local exact normalization, useful for reanchoring arbitrary
rich pencils at their common projective ray. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PencilBasisInvariance
open PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V]

theorem pencilVec_represents (f g z:V) (hz0:z≠0)
    (hz:z∈secantSpan (K:=F) f g):
    ∃ i:Option F,∃ a:F,a≠0∧z=a•pencilVec f g i:=by
  obtain ⟨a,b,he⟩:=mem_span_pair.mp hz
  by_cases ha:a=0
  · rw [ha,zero_smul,zero_add] at he
    have hb:b≠0:=by
      intro hb
      rw [hb,zero_smul] at he
      exact hz0 he.symm
    exact ⟨none,b,hb,he.symm⟩
  · refine ⟨some (a⁻¹*b),a,ha,?_⟩
    change z=a•(f+(a⁻¹*b)•g)
    rw [smul_add,smul_smul,←mul_assoc,mul_inv_cancel₀ ha,one_mul]
    exact he.symm

private noncomputable def selectedLabels (P:V→Prop) (f g:V):Finset (Option F):=
  univ.filter fun i=>P (pencilVec f g i)

theorem selectedLabels_card_le (P:V→Prop)
    (hP:∀ v:V,∀ a:F,a≠0→(P (a•v)↔P v))
    (f g f' g':V)
    (hli:LinearIndependent F ![f,g])
    (hlj:LinearIndependent F ![f',g'])
    (hspan:secantSpan (K:=F) f g=secantSpan (K:=F) f' g'):
    (selectedLabels (F:=F) P f g).card ≤ (selectedLabels (F:=F) P f' g').card:=by
  classical
  have hrep (i:Option F):∃ j:Option F,∃ a:F,a≠0∧pencilVec f g i=a•pencilVec f' g' j:=by
    apply pencilVec_represents f' g'
    · exact pencil_nonzero_of_independent f g hli i
    · rw [←hspan]
      exact pencil_mem_span f g i
  let j:Option F→Option F:=fun i=>Classical.choose (hrep i)
  let a:Option F→F:=fun i=>Classical.choose (Classical.choose_spec (hrep i))
  have ha (i:Option F):a i≠0∧pencilVec f g i=a i•pencilVec f' g' (j i):=
    Classical.choose_spec (Classical.choose_spec (hrep i))
  have hj:Function.Injective j:=by
    intro i k he
    have hrel:pencilVec f g k=(a k*(a i)⁻¹)•pencilVec f g i:=by
      rw [(ha k).2,(ha i).2,he,smul_smul,mul_assoc,inv_mul_cancel₀ (ha i).1,mul_one]
    exact (pencil_projective_injective f g hli i k _
      (mul_ne_zero (ha k).1 (inv_ne_zero (ha i).1)) hrel).symm
  let G:=selectedLabels (F:=F) P f g
  let H:=selectedLabels (F:=F) P f' g'
  have hsub:G.image j⊆H:=by
    intro l hl
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hl
    have hPi:P (pencilVec f g i):=(mem_filter.mp hi).2
    rw [(ha i).2] at hPi
    exact mem_filter.mpr ⟨mem_univ _,(hP _ _ (ha i).1).mp hPi⟩
  exact (Finset.card_image_of_injective G hj).symm.le.trans (card_le_card hsub)

theorem selectedLabels_card_basis_invariant (P:V→Prop)
    (hP:∀ v:V,∀ a:F,a≠0→(P (a•v)↔P v))
    (f g f' g':V)
    (hli:LinearIndependent F ![f,g])
    (hlj:LinearIndependent F ![f',g'])
    (hspan:secantSpan (K:=F) f g=secantSpan (K:=F) f' g'):
    (selectedLabels (F:=F) P f g).card=(selectedLabels (F:=F) P f' g').card:=
  Nat.le_antisymm (selectedLabels_card_le P hP f g f' g' hli hlj hspan)
    (selectedLabels_card_le P hP f' g' f g hlj hli hspan.symm)

end PositiveR_Green68PencilBasisInvariance
end

-- Extracted module PositiveR_Green68ActualPencilReanchor; original source SHA256 d1ef69c50387e4ac9dfa861d22c64367dadbefa344c6fafd65742598f59c9c70
section
/-! Credit @eetswa7 (AI-assisted). Exact actual normalized top-band
ray count is invariant under pencil basis change. Reanchor any rich
pencil at any one of its nonzero vectors without changing the
actual missing-ray count. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualPencilReanchor
open PositiveR_Green68PencilBasisInvariance PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68DualSecantGeometryCore

theorem topGood_card_basis_invariant (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g f' g':FormP p)
    (hli:LinearIndependent (ZMod p) ![f,g])
    (hlj:LinearIndependent (ZMod p) ![f',g'])
    (hspan:secantSpan (K:=ZMod p) f g=secantSpan (K:=ZMod p) f' g'):
    (topGood p A f g).card=(topGood p A f' g').card:=by
  classical
  let P:=fun v:FormP p=>v∈R p A A.card
  have hP:∀ v:FormP p,∀ a:ZMod p,a≠0→(P (a•v)↔P v):=by
    intro v a ha
    simp only [P,R,PositiveR_Green68MaximalBandLevel.band,mem_filter,mem_univ,true_and,D_smul p A v a ha]
  have he (u v:FormP p):selectedLabels (F:=ZMod p) P u v=topGood p A u v:=by
    ext i
    simp only [selectedLabels,topGood,mem_filter,mem_univ,true_and,P]
  have h:=selectedLabels_card_basis_invariant (F:=ZMod p) P hP f g f' g' hli hlj hspan
  rw [he f g,he f' g'] at h
  exact h

/-- Any nonzero vector of a rank-two pencil can serve as its
anchor without changing the exact actual missing normalized rays. -/
theorem actual_pencil_reanchor (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (f g h:FormP p) (hli:LinearIndependent (ZMod p) ![f,g])
    (hh:h∈secantSpan (K:=ZMod p) f g) (hh0:h≠0):
    ∃ u:FormP p,LinearIndependent (ZMod p) ![h,u] ∧
      secantSpan (K:=ZMod p) h u=secantSpan (K:=ZMod p) f g ∧
      (topGood p A u h).card=(topGood p A f g).card:=by
  classical
  let W:=secantSpan (K:=ZMod p) f g
  have hW:Module.finrank (ZMod p) W=2:=secant_rank f g hli
  have hr:Module.finrank (ZMod p) (span (ZMod p) ({h}:Set (FormP p)))=1:=finrank_span_singleton hh0
  have hex:∃ u∈W,u∉span (ZMod p) ({h}:Set (FormP p)):=by
    by_contra! hn
    have hle:W ≤ span (ZMod p) ({h}:Set (FormP p)):=hn
    have hd:=Submodule.finrank_mono hle
    omega
  obtain ⟨u,hu,hu0⟩:=hex
  have hLI:LinearIndependent (ZMod p) ![h,u]:=by
    apply (LinearIndependent.pair_iff' (K:=ZMod p) hh0).mpr
    intro a he
    exact hu0 (mem_span_singleton.mpr ⟨a,he⟩)
  have hLI':LinearIndependent (ZMod p) ![u,h]:=LinearIndependent.pair_symm_iff.mp hLI
  have hle:secantSpan (K:=ZMod p) h u ≤ W:=by
    apply span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact hh
    · exact hu
  have hspan:secantSpan (K:=ZMod p) h u=W:=
    Submodule.eq_of_le_of_finrank_eq hle ((secant_rank h u hLI).trans hW.symm)
  have hswap:secantSpan (K:=ZMod p) u h=secantSpan (K:=ZMod p) h u:=by
    unfold secantSpan
    rw [Set.pair_comm]
  exact ⟨u,hLI,hspan,topGood_card_basis_invariant p A u h f g hLI' hli (hswap.trans hspan)⟩

end PositiveR_Green68ActualPencilReanchor
end

-- Extracted module PositiveR_Green68ActualStarPencilCore; original source SHA256 ad98d6fd183593c0496d95efd99bf05b4dd55f1933c6b3d9c8fc3aa2496c568d
section
/-! Credit @eetswa7 (AI-assisted). Three actual affine pencils
with a common empty ray and independent transverse directions.
All missing-ray triples are independent, so every concurrent
triple of missing hyperplanes intersects the cap in ≤ 2 points.
Exact bound n ≤ 2 k1 k2 k3, no exceptional pair or arbitrary covariance. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualStarPencilCore
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow

section Generic
variable {F V:Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Shifting each transverse vector by the same independent anchor
preserves independence. Works for an arbitrary finite star. -/
theorem star_shift_independent {d:ℕ} (h:V) (f:Fin d→V) (a:Fin d→F)
    (hli:LinearIndependent F (Fin.cons h f)):
    LinearIndependent F (fun i=>f i+a i•h):=by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  let b:Fin (d+1)→F:=Fin.cons (∑ j,c j*a j) c
  have hb:(∑ j,b j•(Fin.cons h f : Fin (d+1)→V) j)=0:=by
    rw [Fin.sum_univ_succ]
    simp only [b,Fin.cons_zero,Fin.cons_succ]
    simp_rw [smul_add,smul_smul] at hc
    rw [sum_add_distrib,←sum_smul] at hc
    simpa only [add_comm] using hc
  simpa only [b,Fin.cons_succ] using hli b hb i.succ
end Generic

private def evalLinear (p:ℕ) [Fact p.Prime] :
    FormP0 p→ₗ[ZMod p] (Lift p→ₗ[ZMod p] ZMod p) where
  toFun:=evalForm p
  map_add':=eval_add p
  map_smul':=eval_smul p

theorem eval_family_independent (p:ℕ) [Fact p.Prime] {d:ℕ}
    (f:Fin d→FormP0 p) (hli:LinearIndependent (ZMod p) f):
    LinearIndependent (ZMod p) (fun i=>evalForm p (f i)):=by
  exact hli.map' (evalLinear p) (LinearMap.ker_eq_bot.mpr (eval_injective p))

private def familyDualSpan (p:ℕ) [Fact p.Prime] {d:ℕ} (f:Fin d→FormP0 p):
    Submodule (ZMod p) (Lift p→ₗ[ZMod p] ZMod p):=
  span (ZMod p) (Set.range (fun i=>evalForm p (f i)))

private def familyKernel (p:ℕ) [Fact p.Prime] {d:ℕ} (f:Fin d→FormP0 p):
    Submodule (ZMod p) (Lift p):=(familyDualSpan p f).dualCoannihilator

theorem mem_familyKernel (p:ℕ) [Fact p.Prime] {d:ℕ}
    (f:Fin d→FormP0 p) (x:Lift p):
    x∈familyKernel p f ↔ ∀ i:Fin d,evalForm p (f i) x=0:=by
  rw [familyKernel,Submodule.mem_dualCoannihilator]
  constructor
  · intro hx i
    exact hx _ (subset_span ⟨i,rfl⟩)
  · intro hx
    have hle:familyDualSpan p f ≤ LinearMap.ker (Module.Dual.eval (ZMod p) (Lift p) x):=by
      apply span_le.mpr
      rintro l ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hx i)
    intro l hl
    exact LinearMap.mem_ker.mp (hle hl)

theorem familyKernel_rank (p:ℕ) [Fact p.Prime] {d:ℕ} (f:Fin d→FormP0 p)
    (hli:LinearIndependent (ZMod p) f):
    Module.finrank (ZMod p) (familyKernel p f)=5-d:=by
  have hli':=eval_family_independent p f hli
  have hW:Module.finrank (ZMod p) (familyDualSpan p f)=d:=by
    unfold familyDualSpan
    rw [finrank_span_eq_card hli',Fintype.card_fin]
  have hdim:=Subspace.finrank_add_finrank_dualCoannihilator_eq (familyDualSpan p f)
  rw [hW,lift_rank p] at hdim
  change d+Module.finrank (ZMod p) (familyKernel p f)=5 at hdim
  omega

/-- Actual independent three-form intersection capacity. -/
theorem actual_three_slice_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (f:Fin 3→FormP0 p)
    (hli:LinearIndependent (ZMod p) f):
    (A.filter fun x=>∀ i:Fin 3,evalForm p (f i) (lift p x)=0).card ≤ 2:=by
  classical
  let B:=A.filter fun x=>∀ i:Fin 3,evalForm p (f i) (lift p x)=0
  let C:=B.image (lift p)
  have hc:C.card=B.card:=Finset.card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  have hS:∀ x∈C,x∈familyKernel p f:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact (mem_familyKernel p f (lift p y)).mpr (mem_filter.mp hy).2
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_two_affine_cap (K:=ZMod p) C hcap (familyKernel p f) (chart p) hS hchart
    (by rw [familyKernel_rank p f hli] <;> decide)
  rw [hc] at h
  exact h

/-- Finite labels of the nonempty rays in a star with empty anchor. -/
private noncomputable def badLabels (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (f h:FormP0 p):Finset (ZMod p):=
  univ.filter fun a=>0 < hitCount p A (f+a•h)

theorem root_bad_label (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (f h:FormP0 p) (hh:hitCount p A h=0) (x:PointP p) (hx:x∈A):
    ∃ a∈badLabels p A f h,evalForm p (f+a•h) (lift p x)=0:=by
  classical
  let b:=evalForm p h (lift p x)
  let c:=evalForm p f (lift p x)
  have hb:b≠0:=by
    intro he
    have hz:x∈A.filter (fun y=>(∑ j:Fin 4,h.1 j*y j)+h.2=0):=
      mem_filter.mpr ⟨hx,by simpa [b,eval_lift] using he⟩
    have hpos:=card_pos.mpr ⟨x,hz⟩
    unfold hitCount at hh
    omega
  let a:=-c/b
  have ha:evalForm p (f+a•h) (lift p x)=0:=by
    rw [eval_add,eval_smul,LinearMap.add_apply,LinearMap.smul_apply]
    change c+(-c/b)*b=0
    field_simp [hb] <;> ring
  have hpos:0 < hitCount p A (f+a•h):=by
    unfold hitCount
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa [eval_lift] using ha⟩⟩
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,hpos⟩,ha⟩

/-- Three actual pencils sharing one empty anchor with independent
transverse directions force the advertised quadratic structural case
whenever the product of missing rays is O(p²). -/
theorem star_three_empty_pencils_bound (p:ℕ) [Fact p.Prime]
    (A:Finset (PointP p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP0 p) (f:Fin 3→FormP0 p)
    (hli:LinearIndependent (ZMod p) (Fin.cons h f))
    (hh:hitCount p A h=0):
    A.card ≤ 2*(badLabels p A (f 0) h).card*
      (badLabels p A (f 1) h).card*(badLabels p A (f 2) h).card:=by
  classical
  let K0:=badLabels p A (f 0) h
  let K1:=badLabels p A (f 1) h
  let K2:=badLabels p A (f 2) h
  let J:=K0.product (K1.product K2)
  let label (abc:ZMod p×(ZMod p×ZMod p)):Fin 3→ZMod p:=![abc.1,abc.2.1,abc.2.2]
  let B (abc:ZMod p×(ZMod p×ZMod p)) :=
    A.filter fun x=>∀ i:Fin 3,evalForm p (f i+label abc i•h) (lift p x)=0
  have hsub:A⊆J.biUnion B:=by
    intro x hx
    obtain ⟨a,ha,ha0⟩:=root_bad_label p A (f 0) h hh x hx
    obtain ⟨b,hb,hb0⟩:=root_bad_label p A (f 1) h hh x hx
    obtain ⟨c,hc,hc0⟩:=root_bad_label p A (f 2) h hh x hx
    refine mem_biUnion.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,
      mem_filter.mpr ⟨hx,?_⟩⟩
    intro i
    fin_cases i
    · exact ha0
    · exact hb0
    · exact hc0
  have hB (abc:ZMod p×(ZMod p×ZMod p)) : (B abc).card ≤ 2:=by
    exact actual_three_slice_cap p A cap _ (star_shift_independent h f (label abc) hli)
  calc
    _ ≤ (J.biUnion B).card:=card_le_card hsub
    _ ≤ ∑ abc∈J,(B abc).card:=card_biUnion_le
    _ ≤ ∑ _abc∈J,(2:ℕ):=sum_le_sum (fun x hx=>hB x)
    _=_:=by
      have hJ:J.card=K0.card*(K1.card*K2.card):=by
        exact (Finset.card_product _ _).trans
          (congrArg (fun n:ℕ=>K0.card*n) (Finset.card_product K1 K2))
      rw [sum_const,hJ]
      simp [nsmul_eq_mul,K0,K1,K2] <;> ring

end PositiveR_Green68ActualStarPencilCore
end

-- Extracted module PositiveR_Green68RichStarSpanSelection; original source SHA256 3e04aa98b70e2122826bd118486d3a7fc1a56ac8a5d0fc4ae9b5ea4b7df17e27
section
/-! Credit @eetswa7 (AI-assisted). Local rich-star selection:
if the directions of near-complete pencils through a common empty
anchor span rank ≥ 4, there exist three independent transverse
directions. Their actual missing-root product forces a cap bound.
No global projective hyperplane counting or mixed moment. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68RichStarSpanSelection
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68ActualStarPencilCore

section Generic
variable {F V:Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

theorem choose_direction_outside {d:ℕ} (h:V) (S:Finset V) (v:Fin d→V)
    (hli:LinearIndependent F v)
    (hh:h∈span F (Set.range v))
    (hr:d < Module.finrank F (span F (insert h (S:Set V)))):
    ∃ x∈S,x∉span F (Set.range v):=by
  classical
  by_contra! hn
  have hle:span F (insert h (S:Set V)) ≤ span F (Set.range v):=by
    apply span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx|hx
    · rwa [hx]
    · exact hn x hx
  have hdim:=Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hdim
  omega

/-- Three independent new transverse vectors exist in any local
star-direction family generating rank at least four with the anchor. -/
theorem select_three_rich_star (h:V) (S:Finset V) (hh:h≠0)
    (hr:4 ≤ Module.finrank F (span F (insert h (S:Set V)))):
    ∃ f1∈S,∃ f2∈S,∃ f3∈S,LinearIndependent F ![h,f1,f2,f3]:=by
  classical
  have h0:LinearIndependent F ![h]:=by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hm:c 0•h=0:=by simpa [Fin.sum_univ_succ] using hc
    have hz:c 0=0:=(smul_eq_zero.mp hm).resolve_right hh
    fin_cases i
    exact hz
  obtain ⟨f1,hf1,hn1⟩:=choose_direction_outside h S ![h] h0
    (subset_span ⟨0,rfl⟩) (by omega)
  have h1:LinearIndependent F ![h,f1]:=by
    have he:Fin.snoc ![h] f1 = (![h,f1]:Fin 2→V):=by
      funext i
      fin_cases i <;> rfl
    rw [←he]
    exact linearIndependent_finSnoc.mpr ⟨h0,hn1⟩
  obtain ⟨f2,hf2,hn2⟩:=choose_direction_outside h S ![h,f1] h1
    (subset_span ⟨0,rfl⟩) (by omega)
  have h2:LinearIndependent F ![h,f1,f2]:=by
    have he:Fin.snoc ![h,f1] f2 = (![h,f1,f2]:Fin 3→V):=by
      funext i
      fin_cases i <;> rfl
    rw [←he]
    exact linearIndependent_finSnoc.mpr ⟨h1,hn2⟩
  obtain ⟨f3,hf3,hn3⟩:=choose_direction_outside h S ![h,f1,f2] h2
    (subset_span ⟨0,rfl⟩) (by omega)
  refine ⟨f1,hf1,f2,hf2,f3,hf3,?_⟩
  have he:Fin.snoc ![h,f1,f2] f3 = (![h,f1,f2,f3]:Fin 4→V):=by
    funext i
    fin_cases i <;> rfl
  rw [←he]
  exact linearIndependent_finSnoc.mpr ⟨h2,hn3⟩
end Generic

/-- Actual missing-ray labels at most K in every rich star direction,
and rank ≥ 4 of their joint span, imply n ≤ 2K³. In particular K=O(p^(2/3))
is a genuinely quadratic-size local structural case. -/
theorem actual_rich_star_span_bound (p K:ℕ) [Fact p.Prime]
    (A:Finset (PointP p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP0 p) (S:Finset (FormP0 p))
    (hne:h≠0) (hh:hitCount p A h=0)
    (hr:4 ≤ Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP0 p)))))
    (hK:∀ f∈S,(badLabels p A f h).card ≤ K):
    A.card ≤ 2*K^3:=by
  obtain ⟨f1,hf1,f2,hf2,f3,hf3,hli⟩:=select_three_rich_star h S hne hr
  have hLI:LinearIndependent (ZMod p) (Fin.cons h (![f1,f2,f3]:Fin 3→FormP0 p)):=hli
  have hB:=star_three_empty_pencils_bound p A cap h ![f1,f2,f3] hLI hh
  change A.card ≤ 2*(badLabels p A f1 h).card*(badLabels p A f2 h).card*
      (badLabels p A f3 h).card at hB
  calc
    _ ≤ 2*(badLabels p A f1 h).card*(badLabels p A f2 h).card*
      (badLabels p A f3 h).card:=hB
    _ ≤ 2*K*K*K:=Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hK f1 hf1)) (hK f2 hf2)) (hK f3 hf3)
    _=_:=by ring

end PositiveR_Green68RichStarSpanSelection
end

-- Extracted module PositiveR_Green68ActualTopStarPencils; original source SHA256 e8f2bcbba0ecfe7fd301588003b205617c41b8115542fb172fdf01af29252e53
section
/-! Credit @eetswa7 (AI-assisted). Actual top-band star adapter.
The finite bad labels are exactly the actual missing pencil rays
because the common anchor belongs to R(n). Local rank ≥ 4 rich-star
geometry then forces three transverse directions and a cap bound. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualTopStarPencils
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68ActualStarPencilCore PositiveR_Green68RichStarSpanSelection
open PositiveR_Green68MaximalActualThinBand PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68TwoPencilRayCore

theorem top_form_iff_empty (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (hn:0 < A.card) (f:FormP p):
    f∈R p A A.card↔hitCount p A f=0:=by
  classical
  change f∈R p A A.card↔hits p A f=0
  constructor
  · intro hf
    have hd:(A.card:ℤ) ≤ D p A f:=(mem_filter.mp hf).2.1
    rw [D_hit] at hd
    by_contra! h
    have hh:0 < (hits p A f:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero h
    have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).pos
    have hm:=mul_pos hp hh
    omega
  · intro he
    have hd:D p A f=A.card:=by rw [D_hit,he]; simp
    have hpos:0 < (A.card:ℤ):=by exact_mod_cast hn
    exact mem_filter.mpr ⟨mem_univ _,by rw [hd]; omega⟩

/-- Exact card identity: finite bad labels match the actual missing
projective rays of a pencil with common empty anchor. -/
theorem badLabels_card_actual_top (p:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (hn:0 < A.card) (f h:FormP p)
    (hh:h∈R p A A.card):
    (badLabels p A f h).card=p+1-(topGood p A f h).card:=by
  classical
  have hnone:(none:Option (ZMod p))∈topGood p A f h:=
    mem_filter.mpr ⟨mem_univ _,hh⟩
  have he:(badLabels p A f h).image some=missing p A f h:=by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hi
      have hpos:0 < hitCount p A (f+a•h):=(mem_filter.mp ha).2
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hg
      have hzero:=top_good_empty p A f h (some a) hg
      change hitCount p A (f+a•h)=0 at hzero
      omega
    · intro hi
      have hnot: i∉topGood p A f h:=(mem_sdiff.mp hi).2
      cases i with
      | none => exact False.elim (hnot hnone)
      | some a =>
        have hne:hitCount p A (f+a•h)≠0:=by
          intro hz
          have htop: f+a•h∈R p A A.card:=(top_form_iff_empty p A hn _).mpr hz
          exact hnot (mem_filter.mpr ⟨mem_univ _,htop⟩)
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hne⟩,rfl⟩
  calc
    _=((badLabels p A f h).image some).card:=(Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _=(missing p A f h).card:=congrArg Finset.card he
    _=_:=missing_card p A f h

theorem actual_three_top_star_pencils_bound (p:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (hn:0 < A.card) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (f:Fin 3→FormP p)
    (hli:LinearIndependent (ZMod p) (Fin.cons h f))
    (hh:h∈R p A A.card):
    A.card ≤ 2*(p+1-(topGood p A (f 0) h).card)*
      (p+1-(topGood p A (f 1) h).card)*(p+1-(topGood p A (f 2) h).card):=by
  have hzero:hitCount p A h=0:=(top_form_iff_empty p A hn h).mp hh
  have hB:=star_three_empty_pencils_bound p A cap h f hli hzero
  rw [badLabels_card_actual_top p A hn (f 0) h hh,
    badLabels_card_actual_top p A hn (f 1) h hh,
    badLabels_card_actual_top p A hn (f 2) h hh] at hB
  exact hB

/-- Existence of three rich star pencils follows from a local
rank ≥ 4 direction family, yielding actual cap ≤ 2K³. -/
theorem actual_rich_star_span_top (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (hn:0 < A.card) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (S:Finset (FormP p)) (hh:h∈R p A A.card)
    (hr:4 ≤ Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP p)))))
    (hK:∀ f∈S,p+1-(topGood p A f h).card ≤ K):
    A.card ≤ 2*K^3:=by
  have hzero:hitCount p A h=0:=(top_form_iff_empty p A hn h).mp hh
  have hne:h≠0:=by
    intro he
    have hd:(A.card:ℤ) ≤ D p A h:=(mem_filter.mp hh).2.1
    rw [he] at hd
    have hz:=D_zero_nonpos p A
    have hp:0 < (A.card:ℤ):=by exact_mod_cast hn
    omega
  apply actual_rich_star_span_bound p K A cap h S hne hzero hr
  intro f hf
  rw [badLabels_card_actual_top p A hn f h hh]
  exact hK f hf

end PositiveR_Green68ActualTopStarPencils
end

-- Extracted module PositiveR_Green68LocalProjectionManySmallImages; original source SHA256 66c11065bc90bfb862113c0475218d008f541a7b1af49ea2ccd48c609a4e0401
section
/-! Credit @eetswa7 (AI-assisted). Local projection support bound:
if a family of pairwise separating projections has many small
images, the support itself must be small. Intended for a single
rank-three rich-pencil star normalized by its empty anchor,
not the global projective-hyperplane mixed moment. -/
open Finset
open scoped Classical
namespace PositiveR_Green68LocalProjectionManySmallImages
variable {X I Y:Type*}

private noncomputable def coll (U:Finset X) (f:X→Y):Finset (X×X):=
  (U.product U).filter fun xy=>f xy.1=f xy.2

theorem collision_lower (U:Finset X) (f:X→Y) (K:ℕ)
    (hK:(U.image f).card ≤ K):U.card^2 ≤ K*(coll U f).card:=by
  classical
  let V:=U.image f
  let F:=fun y:Y=>U.filter (fun x=>f x=y)
  let C:=coll U f
  have hS:U.card=∑ y∈V,(F y).card:=card_eq_sum_card_fiberwise
    (f:=f) (s:=U) (t:=V) (fun x hx=>mem_image_of_mem f hx)
  have hC:C.card=∑ y∈V,(C.filter fun xy=>f xy.1=y).card:=by
    apply card_eq_sum_card_fiberwise
    intro xy hxy
    exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hxy).1).1
  have hF (y:Y):
      C.filter (fun xy=>f xy.1=y)=(F y).product (F y):=by
    ext xy
    constructor
    · intro hxy
      have h1:=mem_filter.mp hxy
      have h2:=mem_filter.mp h1.1
      have h3:=mem_product.mp h2.1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h3.1,h1.2⟩,
        mem_filter.mpr ⟨h3.2,h2.2.symm.trans h1.2⟩⟩
    · intro hxy
      have h1:=mem_product.mp hxy
      have h2:=mem_filter.mp h1.1
      have h3:=mem_filter.mp h1.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2.1,h3.1⟩,
        h2.2.trans h3.2.symm⟩,h2.2⟩
  have hC2:C.card=∑ y∈V,(F y).card^2:=by
    rw [hC]
    apply sum_congr rfl
    intro y hy
    rw [hF y]
    exact (Finset.card_product _ _).trans (by rw [pow_two])
  have hcs:=sum_mul_sq_le_sq_mul_sq (R:=ℕ) V (fun y=>(F y).card) (fun _=>(1:ℕ))
  have hn:U.card^2 ≤ C.card*V.card:=by
    simpa [←hS,←hC2] using hcs
  calc
    _ ≤ C.card*V.card:=hn
    _ ≤ C.card*K:=Nat.mul_le_mul_left _ hK
    _=K*(coll U f).card:=by rw [mul_comm]

/-- Each pair of distinct support points collides in at most one
projection direction. Count the ordered collisions. -/
theorem collision_upper (U:Finset X) (T:Finset I) (proj:I→X→Y)
    (hsep:∀ x∈U,∀ y∈U,x≠y→∀ i∈T,∀ j∈T,
      proj i x=proj i y→proj j x=proj j y→i=j):
    (∑ i∈T,(coll U (proj i)).card) ≤ T.card*U.card+U.card^2:=by
  classical
  let J:=U.product U
  have hEq (i:I):(coll U (proj i)).card=
      ∑ xy∈J,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=by
    simpa [coll,J] using (sum_boole (R:=ℕ)
      (fun xy:X×X=>proj i xy.1=proj i xy.2) (U.product U)).symm
  have hB (xy:X×X) (hxy:xy∈J):
      (∑ i∈T,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0) ≤ (if xy.1=xy.2 then T.card else 0)+1:=by
    by_cases he:xy.1=xy.2
    · simp [he]
    · have hc:(T.filter fun i=>proj i xy.1=proj i xy.2).card ≤ 1:=by
        apply card_le_one.mpr
        intro i hi j hj
        exact hsep xy.1 (mem_product.mp hxy).1 xy.2 (mem_product.mp hxy).2 he i
          (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
      rw [sum_boole]
      simpa [he] using hc
  have hdiag:(∑ xy∈J,if xy.1=xy.2 then T.card else 0)=U.card*T.card:=by
    calc
      _=∑ x∈U,∑ y∈U,if x=y then T.card else 0:=
        Finset.sum_product U U (fun xy=>if xy.1=xy.2 then T.card else 0)
      _=∑ _x∈U,T.card:=by
        apply sum_congr rfl
        intro x hx
        simp [hx]
      _=_:=by simp
  calc
    _=∑ i∈T,∑ xy∈J,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=by
      apply sum_congr rfl
      intro i hi
      exact hEq i
    _=∑ xy∈J,∑ i∈T,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=sum_comm
    _ ≤ ∑ xy∈J,((if xy.1=xy.2 then T.card else 0)+1):=sum_le_sum hB
    _=_:=by
      rw [sum_add_distrib,hdiag,sum_const]
      have hJ:J.card=U.card*U.card:=Finset.card_product _ _
      rw [hJ]
      simp [nsmul_eq_mul,pow_two] <;> ring

/-- Many distinct local directions with image size at most K force
the entire support to have size at most 2K. -/
theorem support_le_twice_image (U:Finset X) (T:Finset I) (proj:I→X→Y) (K:ℕ)
    (hm:2*K ≤ T.card) (hmpos:0 < T.card)
    (hK:∀ i∈T,(U.image (proj i)).card ≤ K)
    (hsep:∀ x∈U,∀ y∈U,x≠y→∀ i∈T,∀ j∈T,
      proj i x=proj i y→proj j x=proj j y→i=j):U.card ≤ 2*K:=by
  classical
  by_cases hz:U.card=0
  · simp [hz]
  let s:=U.card
  let m:=T.card
  have hs:0 < s:=Nat.pos_of_ne_zero hz
  have hL: m*s^2 ≤ K*(∑ i∈T,(coll U (proj i)).card):=by
    calc
      _=∑ _i∈T,s^2:=by simp [m]
      _ ≤ ∑ i∈T,K*(coll U (proj i)).card:=sum_le_sum (fun i hi=>collision_lower U (proj i) K (hK i hi))
      _=_:=by rw [mul_sum]
  have hU:=Nat.mul_le_mul_left K (collision_upper U T proj hsep)
  have hst:m*s^2 ≤ K*(m*s+s^2):=hL.trans hU
  have he1:m*s^2=s*(m*s):=by ring
  have he2:K*(m*s+s^2)=s*(K*m+K*s):=by ring
  rw [he1,he2] at hst
  have hA:m*s ≤ K*m+K*s:=Nat.le_of_mul_le_mul_left hst hs
  have hB:2*(K*s) ≤ m*s:=by
    have h:=Nat.mul_le_mul_right s hm
    simpa [m,Nat.mul_assoc] using h
  have hC:=Nat.mul_le_mul_left 2 hA
  rw [Nat.mul_add] at hC
  have hD:m*s ≤ 2*(K*m):=by omega
  rw [show 2*(K*m)=2*K*m by ring,mul_comm m s] at hD
  exact Nat.le_of_mul_le_mul_right hD hmpos

end PositiveR_Green68LocalProjectionManySmallImages
end

-- Extracted module PositiveR_Green68ActualPlanarStarProjection; original source SHA256 8e470d30740436fdb081fd5445b2bffd1c32f608adbdf8c2c9b602763aa96868
section
/-! Credit @eetswa7 (AI-assisted). Complementary rank-three
rich-star case: normalize on common empty anchor h and project
the actual cap to coordinates f/h,g/h. Distinct pencil directions
give separating 2D projections of that support; many small images
force a small support. No global mixed moment. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualPlanarStarProjection
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68ActualStarPencilCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68LocalProjectionManySmallImages

private noncomputable def normProj (p:ℕ) [Fact p.Prime] (h f g:FormP0 p) (x:PointP p):
    ZMod p×ZMod p:=
  (evalForm p f (lift p x)/evalForm p h (lift p x),
   evalForm p g (lift p x)/evalForm p h (lift p x))

private def dot (p:ℕ) (u z:ZMod p×ZMod p):ZMod p:=u.1*z.1+u.2*z.2

theorem empty_anchor_eval_ne (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (h:FormP0 p) (hh:hitCount p A h=0) (x:PointP p) (hx:x∈A):
    evalForm p h (lift p x)≠0:=by
  intro he
  have hmem:x∈A.filter (fun y=>(∑ j:Fin 4,h.1 j*y j)+h.2=0):=
    mem_filter.mpr ⟨hx,by simpa [eval_lift] using he⟩
  have hp:=card_pos.mpr ⟨x,hmem⟩
  unfold hitCount at hh
  omega

theorem norm_proj_fiber_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (h f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![h,f,g]) (hh:hitCount p A h=0)
    (z:ZMod p×ZMod p):
    (A.filter fun x=>normProj p h f g x=z).card ≤ p+2:=by
  classical
  have hli':LinearIndependent (ZMod p) ![f+(-z.1)•h,g+(-z.2)•h]:=by
    have hl:=star_shift_independent h (![f,g]:Fin 2→FormP0 p)
      (![-z.1,-z.2]:Fin 2→ZMod p) hli
    have he:(fun i:Fin 2=>(![f,g]:Fin 2→FormP0 p) i+(![-z.1,-z.2]:Fin 2→ZMod p) i•h)
        = (![f+(-z.1)•h,g+(-z.2)•h]:Fin 2→FormP0 p):=by
      funext i
      fin_cases i <;> rfl
    rwa [he] at hl
  have hsub:(A.filter fun x=>normProj p h f g x=z)⊆
      A.filter (fun x=>evalForm p (f+(-z.1)•h) (lift p x)=0∧
        evalForm p (g+(-z.2)•h) (lift p x)=0):=by
    intro x hx
    have hxA: x∈A:=(mem_filter.mp hx).1
    have hz:= (mem_filter.mp hx).2
    have hne:=empty_anchor_eval_ne p A h hh x hxA
    have hf:=congrArg Prod.fst hz
    have hg:=congrArg Prod.snd hz
    change evalForm p f (lift p x)/evalForm p h (lift p x)=z.1 at hf
    change evalForm p g (lift p x)/evalForm p h (lift p x)=z.2 at hg
    have hf':= (div_eq_iff hne).mp hf
    have hg':= (div_eq_iff hne).mp hg
    refine mem_filter.mpr ⟨hxA,?_,?_⟩
    · rw [eval_add,eval_smul,LinearMap.add_apply,LinearMap.smul_apply]
      change evalForm p f (lift p x)+(-z.1)*evalForm p h (lift p x)=0
      rw [hf']; ring
    · rw [eval_add,eval_smul,LinearMap.add_apply,LinearMap.smul_apply]
      change evalForm p g (lift p x)+(-z.2)*evalForm p h (lift p x)=0
      rw [hg']; ring
  exact (card_le_card hsub).trans (actual_two_slice_cap p A cap _ _ hli')

theorem norm_proj_support_cap (p:ℕ) [Fact p.Prime] (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (h f g:FormP0 p)
    (hli:LinearIndependent (ZMod p) ![h,f,g]) (hh:hitCount p A h=0):
    A.card ≤ (p+2)*(A.image (normProj p h f g)).card:=by
  classical
  let U:=A.image (normProj p h f g)
  calc
    _=∑ z∈U,(A.filter fun x=>normProj p h f g x=z).card:=
      card_eq_sum_card_fiberwise (f:=normProj p h f g) (s:=A) (t:=U)
        (fun x hx=>mem_image_of_mem _ hx)
    _ ≤ ∑ _z∈U,(p+2):=sum_le_sum (fun z hz=>norm_proj_fiber_cap p A cap h f g hli hh z)
    _=_:=by simp [U,mul_comm]

private def dotEval (p:ℕ) [Fact p.Prime] (z:ZMod p×ZMod p):
    (ZMod p×ZMod p)→ₗ[ZMod p] ZMod p where
  toFun u:=dot p u z
  map_add' u v:=by change (u.1+v.1)*z.1+(u.2+v.2)*z.2=_; simp [dot] <;> ring
  map_smul' a u:=by change (a*u.1)*z.1+(a*u.2)*z.2=a*(u.1*z.1+u.2*z.2); ring

/-- Nonproportional 2D direction vectors separate every distinct
support pair in all but at most one projection. -/
theorem local_dot_pair_separation (p:ℕ) [Fact p.Prime]
    (S:Finset (ZMod p×ZMod p))
    (hne:∀ u∈S,u≠0)
    (hdist:∀ a∈S,∀ b∈S,a≠b→∀ t:ZMod p,t≠0→b≠t•a)
    (x y:ZMod p×ZMod p) (hxy:x≠y)
    (a b:ZMod p×ZMod p) (ha:a∈S) (hb:b∈S)
    (hax:dot p a x=dot p a y) (hbx:dot p b x=dot p b y):a=b:=by
  by_contra! hab
  have hli:LinearIndependent (ZMod p) ![a,b]:=by
    apply (LinearIndependent.pair_iff' (K:=ZMod p) (hne a ha)).mpr
    intro t ht
    by_cases ht0:t=0
    · rw [ht0,zero_smul] at ht
      exact hne b hb ht.symm
    · exact hdist a ha b hb hab t ht0 ht.symm
  let W:=secantSpan (K:=ZMod p) a b
  have hW:Module.finrank (ZMod p) W=2:=secant_rank a b hli
  have htop:W=⊤:=Submodule.eq_top_of_finrank_eq (by rw [hW]; simp [Module.finrank_prod])
  let d:=x-y
  let L:=dotEval p d
  have hzeroA:L a=0:=by
    calc
      _=dot p a x-dot p a y:=by change a.1*(x.1-y.1)+a.2*(x.2-y.2)=_; simp only [dot]; ring
      _=0:=sub_eq_zero.mpr hax
  have hzeroB:L b=0:=by
    calc
      _=dot p b x-dot p b y:=by change b.1*(x.1-y.1)+b.2*(x.2-y.2)=_; simp only [dot]; ring
      _=0:=sub_eq_zero.mpr hbx
  have hle:W ≤ LinearMap.ker L:=by
    apply span_le.mpr
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact LinearMap.mem_ker.mpr hzeroA
    · exact LinearMap.mem_ker.mpr hzeroB
  have h1:L (1,0)=0:=LinearMap.mem_ker.mp (hle (by rw [htop]; exact mem_top))
  have h2:L (0,1)=0:=LinearMap.mem_ker.mp (hle (by rw [htop]; exact mem_top))
  change 1*(x.1-y.1)+0*(x.2-y.2)=0 at h1
  change 0*(x.1-y.1)+1*(x.2-y.2)=0 at h2
  exact hxy (Prod.ext (sub_eq_zero.mp (by simpa using h1)) (sub_eq_zero.mp (by simpa using h2)))

/-- Small missing-label set on an actual pencil bounds the image
of local normalized support under the associated 2D projection. -/
theorem projection_card_le_badLabels (p:ℕ) [Fact p.Prime]
    (A:Finset (PointP p)) (h f g:FormP0 p) (hh:hitCount p A h=0)
    (u:ZMod p×ZMod p) (beta:ZMod p):
    ((A.image (normProj p h f g)).image (dot p u)).card ≤ (badLabels p A (beta•h+u.1•f+u.2•g) h).card:=by
  classical
  let W:=(A.image (normProj p h f g)).image (dot p u)
  let F:=beta•h+u.1•f+u.2•g
  let psi:=fun z:ZMod p=>-beta-z
  have hpsi:Function.Injective psi:=by
    intro x y he
    have he' : (-beta)-x=(-beta)-y := he
    have ht:=congrArg (fun a:ZMod p=>-beta-a) he'
    simpa only [sub_sub_cancel] using ht
  have hsub:W.image psi⊆badLabels p A F h:=by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=mem_image.mp ha
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    have hn:=empty_anchor_eval_ne p A h hh x hx
    have hr:evalForm p (F+psi (dot p u (normProj p h f g x))•h) (lift p x)=0:=by
      simp only [F,psi,dot,normProj,eval_add,eval_smul,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul]
      field_simp [hn] <;> ring
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold hitCount
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa [eval_lift] using hr⟩⟩
  calc
    _=(W.image psi).card:=(Finset.card_image_of_injective _ hpsi).symm
    _ ≤ _:=card_le_card hsub

/-- Actual rank-three local rich-star bound, explicit independent
anchor and projected coefficient family. At least 2K distinct
small-image directions force n ≤ 2(p+2)K. -/
theorem actual_planar_rich_star_bound (p K:ℕ) [Fact p.Prime]
    (A:Finset (PointP p)) (cap:IsCap (K:=ZMod p) A)
    (h f g:FormP0 p) (hli:LinearIndependent (ZMod p) ![h,f,g]) (hh:hitCount p A h=0)
    (S:Finset (ZMod p×ZMod p)) (beta:(ZMod p×ZMod p)→ZMod p)
    (hne:∀ u∈S,u≠0)
    (hdist:∀ a∈S,∀ b∈S,a≠b→∀ t:ZMod p,t≠0→b≠t•a)
    (hm:2*K ≤ S.card) (hmpos:0 < S.card)
    (hK:∀ u∈S,(badLabels p A (beta u•h+u.1•f+u.2•g) h).card ≤ K):
    A.card ≤ 2*(p+2)*K:=by
  classical
  let U:=A.image (normProj p h f g)
  have hs:U.card ≤ 2*K:=support_le_twice_image U S (dot p) K hm hmpos
    (by
      intro u hu
      have he : @Finset.image (ZMod p×ZMod p) (ZMod p) (Classical.decEq _)
          (dot p u) U = U.image (dot p u) := by
        ext z
        simp only [mem_image]
      rw [he]
      exact (projection_card_le_badLabels p A h f g hh u (beta u)).trans (hK u hu))
    (fun x hx y hy hxy a ha b hb hax hbx=>local_dot_pair_separation p S hne hdist x y hxy a b ha hb hax hbx)
  calc
    _ ≤ (p+2)*U.card:=norm_proj_support_cap p A cap h f g hli hh
    _ ≤ (p+2)*(2*K):=Nat.mul_le_mul_left _ hs
    _=_:=by ring

end PositiveR_Green68ActualPlanarStarProjection
end

-- Extracted module PositiveR_Green68ActualRichStarAnyAnchor; original source SHA256 dad9d6c1c93cd750f6e226753af70ac83deac3ed08649fbdd3ac7e1c579f0a8f
section
/-! Credit @eetswa7 (AI-assisted). An arbitrary nonzero anchor
need not itself belong to the actual empty band: remove its
single hyperplane slice (capacity ≤ p²+p+2). Actual empty rays
of the original cap remain empty, so all missing-label budgets
are inherited by the surviving cap. Local rich-star restrictions
therefore hold at every nonzero projective anchor. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualRichStarAnyAnchor
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68ActualStarPencilCore PositiveR_Green68RichStarSpanSelection
open PositiveR_Green68ActualPlanarStarProjection PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68DualSecantGeometryCore

private noncomputable def avoidAnchor (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (h:FormP p):Finset (Point p):=
  A.filter fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2≠0

theorem avoidAnchor_subset (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (h:FormP p):avoidAnchor p A h⊆A:=filter_subset _ _

theorem avoidAnchor_cap (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A) (h:FormP p):
    IsCap (K:=ZMod p) (avoidAnchor p A h):=
  cap_subset p A _ (avoidAnchor_subset p A h) cap

theorem avoidAnchor_empty (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (h:FormP p):hitCount p (avoidAnchor p A h) h=0:=by
  classical
  unfold hitCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2

theorem avoidAnchor_card (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A) (h:FormP p) (hne:h≠0):
    A.card ≤ (avoidAnchor p A h).card+(p^2+p+2):=by
  classical
  have he:hitCount p A h+(avoidAnchor p A h).card=A.card:=
    card_filter_add_card_filter_not (s:=A) (fun x=>(∑ i:Fin 4,h.1 i*x i)+h.2=0)
  have hb:=actual_one_slice_cap p A cap h hne
  omega

theorem hitCount_subset (p:ℕ) [Fact p.Prime] (A B:Finset (Point p))
    (hB:B⊆A) (f:FormP p):
    hitCount p B f ≤ hitCount p A f:=by
  classical
  unfold hitCount
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨hB (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

/-- Actual missing normalized rays of the original top band control
the surviving finite labels for any anchor; none need not have
been a good ray in the original cap. -/
theorem badLabels_avoid_le_missing (p:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (f h:FormP p):
    (badLabels p (avoidAnchor p A h) f h).card ≤ p+1-(topGood p A f h).card:=by
  classical
  have hsub:(badLabels p (avoidAnchor p A h) f h).image some⊆missing p A f h:=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hi
    have hpos:0 < hitCount p (avoidAnchor p A h) (f+a•h):=(mem_filter.mp ha).2
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hg
    have hzero:=top_good_empty p A f h (some a) hg
    change hitCount p A (f+a•h)=0 at hzero
    have hle:=hitCount_subset p A (avoidAnchor p A h) (avoidAnchor_subset p A h) (f+a•h)
    omega
  calc
    _=((badLabels p (avoidAnchor p A h) f h).image some).card:=
      (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (missing p A f h).card:=card_le_card hsub
    _=_:=missing_card p A f h

/-- At an arbitrary nonzero anchor, a rich star spanning rank ≥ 4
forces the quadratic case up to the single removed hyperplane. -/
theorem actual_rich_star_rank_four_any_anchor (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (S:Finset (FormP p)) (hne:h≠0)
    (hr:4 ≤ Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP p)))))
    (hK:∀ f∈S,p+1-(topGood p A f h).card ≤ K):
    A.card ≤ p^2+p+2+2*K^3:=by
  let B:=avoidAnchor p A h
  have hB:B.card ≤ 2*K^3:=actual_rich_star_span_bound p K B
    (avoidAnchor_cap p A cap h) h S hne (avoidAnchor_empty p A h) hr
    (fun f hf=>(badLabels_avoid_le_missing p A f h).trans (hK f hf))
  have hA:=avoidAnchor_card p A cap h hne
  change A.card ≤ B.card+(p^2+p+2) at hA
  omega

/-- At an arbitrary anchor within a planar star, many distinct rich
pencils force a small normalized two-dimensional support, again up to
one removed hyperplane. -/
theorem actual_planar_rich_star_any_anchor (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (h f g:FormP p) (hli:LinearIndependent (ZMod p) ![h,f,g])
    (S:Finset (ZMod p×ZMod p)) (beta:(ZMod p×ZMod p)→ZMod p)
    (hne:∀ u∈S,u≠0)
    (hdist:∀ a∈S,∀ b∈S,a≠b→∀ t:ZMod p,t≠0→b≠t•a)
    (hm:2*K ≤ S.card) (hmpos:0 < S.card)
    (hK:∀ u∈S,p+1-(topGood p A (beta u•h+u.1•f+u.2•g) h).card ≤ K):
    A.card ≤ p^2+p+2+2*(p+2)*K:=by
  let B:=avoidAnchor p A h
  have hB:B.card ≤ 2*(p+2)*K:=actual_planar_rich_star_bound p K B
    (avoidAnchor_cap p A cap h) h f g hli (avoidAnchor_empty p A h)
    S beta hne hdist hm hmpos
    (fun u hu=>(badLabels_avoid_le_missing p A _ h).trans (hK u hu))
  have hh:h≠0:=hli.ne_zero 0
  have hA:=avoidAnchor_card p A cap h hh
  change A.card ≤ B.card+(p^2+p+2) at hA
  omega

end PositiveR_Green68ActualRichStarAnyAnchor
end

-- Extracted module PositiveR_Green68PlanarStarCoordinates; original source SHA256 128758d18b5c49f1205f5c398fd53e48a931fe4de34a69c7479da6dc4e177022
section
/-! Credit @eetswa7 (AI-assisted). Exact local planar coordinates
for an arbitrary finite family of distinct rank-two pencils
through one anchor. If their joint span has rank at most three,
choose two independent transverse vectors; the remaining distinct
pencils yield nonproportional coefficient directions in F² with
reconstruction shifts along the anchor. No global incidence count. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PlanarStarCoordinates
open PositiveR_Green68DualSecantGeometryCore
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V]

theorem range_triple (h f g:V):
    Set.range (![h,f,g]:Fin 3→V)={h,f,g}:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

/-- Coordinate directions are nonzero and nonproportional,
and reconstruct a member of the actual input family. -/
theorem planar_star_coordinates (h:V) (S:Finset V)
    (hcard:2 ≤ S.card)
    (hli:∀ f∈S,LinearIndependent F ![h,f])
    (hdist:∀ f∈S,∀ g∈S,f≠g→secantSpan (K:=F) h f≠secantSpan (K:=F) h g)
    (hr:Module.finrank F (span F (insert h (S:Set V))) ≤ 3):
    ∃ f∈S,∃ g∈S,∃ C:Finset (F×F),∃ beta:(F×F)→F,
      LinearIndependent F ![h,f,g] ∧ C.card=S.card ∧
      (∀ u∈C,u≠0) ∧
      (∀ a∈C,∀ b∈C,a≠b→∀ t:F,t≠0→b≠t•a) ∧
      (∀ u∈C,beta u•h+u.1•f+u.2•g∈S):=by
  classical
  obtain ⟨f,hf⟩:=card_pos.mp (by omega : 0 < S.card)
  have hErase:0 < (S.erase f).card:=by rw [card_erase_of_mem hf]; omega
  obtain ⟨g,hg'⟩:=card_pos.mp hErase
  have hgf:g≠f:=(mem_erase.mp hg').1
  have hg:g∈S:=(mem_erase.mp hg').2
  have hLI1:=hli f hf
  have hLI2:=hli g hg
  have hG:g∉secantSpan (K:=F) h f:=by
    intro he
    have hle:secantSpan (K:=F) h g ≤ secantSpan (K:=F) h f:=by
      apply span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact endpoint_left_mem (K:=F) _ _
      · exact he
    have heq:=Submodule.eq_of_le_of_finrank_eq hle
      ((secant_rank h g hLI2).trans (secant_rank h f hLI1).symm)
    exact hdist f hf g hg hgf.symm heq.symm
  have hLI3:LinearIndependent F ![h,f,g]:=by
    have he:Fin.snoc ![h,f] g=(![h,f,g]:Fin 3→V):=by
      funext i
      fin_cases i <;> rfl
    rw [←he]
    apply linearIndependent_finSnoc.mpr
    refine ⟨hLI1,?_⟩
    rw [range_pair]
    exact hG
  let W:=span F (insert h (S:Set V))
  let W0:=span F (Set.range (![h,f,g]:Fin 3→V))
  have hW0:Module.finrank F W0=3:=by
    unfold W0
    rw [finrank_span_eq_card hLI3,Fintype.card_fin]
  have hle:W0 ≤ W:=by
    apply span_le.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact subset_span (Set.mem_insert _ _)
    · exact subset_span (Set.mem_insert_of_mem _ hf)
    · exact subset_span (Set.mem_insert_of_mem _ hg)
  have hEq:W0=W:=by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hd:=Submodule.finrank_mono hle
    change Module.finrank F W ≤ 3 at hr
    omega
  have hrepr (u:S):∃ r:F×(F×F),r.1•h+r.2.1•f+r.2.2•g=(u:V):=by
    have hu:(u:V)∈W:=subset_span (Set.mem_insert_of_mem h u.2)
    rw [←hEq] at hu
    change (u:V)∈span F (Set.range (![h,f,g]:Fin 3→V)) at hu
    rw [range_triple] at hu
    obtain ⟨a,b,c,hc⟩:=mem_span_triple.mp hu
    exact ⟨(a,b,c),hc⟩
  let r: S→F×(F×F):=fun u=>Classical.choose (hrepr u)
  let c: S→F×F:=fun u=>(r u).2
  let b0:S→F:=fun u=>(r u).1
  have hcoef (u:S):b0 u•h+(c u).1•f+(c u).2•g=(u:V):=
    Classical.choose_spec (hrepr u)
  have hcne (u:S):c u≠0:=by
    intro hu
    have ha:(c u).1=0:=congrArg Prod.fst hu
    have hb:(c u).2=0:=congrArg Prod.snd hu
    have he:=hcoef u
    rw [ha,hb,zero_smul,zero_smul,add_zero,add_zero] at he
    have hh:h≠0:=(hli u u.2).ne_zero 0
    exact (LinearIndependent.pair_iff' (K:=F) hh).mp (hli u u.2) (b0 u) he
  have hcsep (a b:S) (hab:a≠b) (t:F) (ht:t≠0):c b≠t•c a:=by
    intro he
    have ha:(c b).1=t*(c a).1:=congrArg Prod.fst he
    have hb:(c b).2=t*(c a).2:=congrArg Prod.snd he
    have hea:=hcoef a
    have heb:=hcoef b
    have hcomb:(b:V)=(b0 b-t*b0 a)•h+t•(a:V):=by
      rw [←hea,←heb,ha,hb]
      module
    have hmem:(b:V)∈secantSpan (K:=F) h (a:V):=mem_span_pair.mpr ⟨_,_,hcomb.symm⟩
    have hle':secantSpan (K:=F) h (b:V) ≤ secantSpan (K:=F) h (a:V):=by
      apply span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact endpoint_left_mem (K:=F) _ _
      · exact hmem
    have heq:=Submodule.eq_of_le_of_finrank_eq hle'
      ((secant_rank h (b:V) (hli b b.2)).trans (secant_rank h (a:V) (hli a a.2)).symm)
    exact hdist a a.2 b b.2 (fun he=>hab (Subtype.ext he)) heq.symm
  have hcinj:Function.Injective c:=by
    intro a b he
    by_contra! hab
    exact hcsep a b hab 1 one_ne_zero (by rw [one_smul,he])
  let C:Finset (F×F):=univ.image c
  let beta (u:F×F):F:=if hu:∃ v:S,c v=u then b0 (Classical.choose hu) else 0
  refine ⟨f,hf,g,hg,C,beta,hLI3,?_,?_,?_,?_⟩
  · unfold C
    rw [Finset.card_image_of_injective _ hcinj,card_univ,Fintype.card_coe]
  · intro u hu
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
    exact hcne a
  · intro x hx y hy hxy t ht
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
    exact hcsep a b (fun he=>hxy (congrArg c he)) t ht
  · intro u hu
    obtain ⟨a,ha,hcu⟩:=mem_image.mp hu
    have hex:∃ v:S,c v=u:=⟨a,hcu⟩
    have hbeta:beta u=b0 a:=by
      dsimp [beta]
      rw [dif_pos hex]
      congr 1
      exact hcinj ((Classical.choose_spec hex).trans hcu.symm)
    rw [hbeta,←hcu]
    rw [hcoef a]
    exact a.2

end PositiveR_Green68PlanarStarCoordinates
end

-- Extracted module PositiveR_Green68ActualRichStarDichotomy; original source SHA256 20f58e4b436154d1b858238367c99d42df344d5e1ef75e1e90dc305bb161b2d4
section
/-! Credit @eetswa7 (AI-assisted). Actual local rich-pencil star
dichotomy at any nonzero anchor. A sufficiently large family
of distinct near-complete pencils through h either spans rank ≥ 4,
giving an independent triple, or is planar, giving many small
nonproportional normalized projections. This is a genuine
necessary local pencil-degree bound, not a global mixed moment. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualRichStarDichotomy
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68ActualRichStarAnyAnchor
open PositiveR_Green68PlanarStarCoordinates PositiveR_Green68DualSecantGeometryCore

/-- If at least 2K distinct near-complete pencils pass through an
arbitrary nonzero anchor and each has at most K actual missing
top-band rays, the cap has the stated explicit bound. -/
theorem actual_rich_pencil_star_bound (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (S:Finset (FormP p))
    (hne:h≠0) (hKpos:0 < K) (hm:2*K ≤ S.card)
    (hli:∀ f∈S,LinearIndependent (ZMod p) ![h,f])
    (hdist:∀ f∈S,∀ g∈S,f≠g→secantSpan (K:=ZMod p) h f≠secantSpan (K:=ZMod p) h g)
    (hK:∀ f∈S,p+1-(topGood p A f h).card ≤ K):
    A.card ≤ p^2+p+2+max (2*K^3) (2*(p+2)*K):=by
  by_cases hr:4 ≤ Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP p))))
  · exact (actual_rich_star_rank_four_any_anchor p K A cap h S hne hr hK).trans
      (Nat.add_le_add_left (le_max_left _ _) _)
  · have hr':Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP p)))) ≤ 3:=by omega
    have hc:2 ≤ S.card:=by omega
    obtain ⟨f,hf,g,hg,C,beta,hli3,hC,hCne,hCdist,hCmem⟩:=
      planar_star_coordinates h S hc hli hdist hr'
    have hmC:2*K ≤ C.card:=by rw [hC]; exact hm
    have hCpos:0 < C.card:=by omega
    have hKC:∀ u∈C,p+1-(topGood p A (beta u•h+u.1•f+u.2•g) h).card ≤ K:=
      fun u hu=>hK _ (hCmem u hu)
    exact (actual_planar_rich_star_any_anchor p K A cap h f g hli3 C beta
      hCne hCdist hmC hCpos hKC).trans (Nat.add_le_add_left (le_max_right _ _) _)

/-- A large actual cap forbids too many near-full pencil directions
through every nonzero anchor, whether or not that anchor is good. -/
theorem actual_rich_pencil_star_degree_lt (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (S:Finset (FormP p))
    (hne:h≠0) (hKpos:0 < K)
    (hn:p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card)
    (hli:∀ f∈S,LinearIndependent (ZMod p) ![h,f])
    (hdist:∀ f∈S,∀ g∈S,f≠g→secantSpan (K:=ZMod p) h f≠secantSpan (K:=ZMod p) h g)
    (hK:∀ f∈S,p+1-(topGood p A f h).card ≤ K):
    S.card < 2*K:=by
  by_contra! hm
  have hb:=actual_rich_pencil_star_bound p K A cap h S hne hKpos hm hli hdist hK
  omega

end PositiveR_Green68ActualRichStarDichotomy
end

-- Extracted module PositiveR_Green68ActualIntersectingRichPencils; original source SHA256 ca0e72e58402bc73650e1b1215e89393bf03a1f921f6be1b49ae90359f7e9f1a
section
/-! Credit @eetswa7 (AI-assisted). Actual finite rich-pencil family
transfer. For a large actual cap, a large pairwise-intersecting
family of near-complete pencils is forced into one rank3 plane. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68ActualIntersectingRichPencils
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68ActualPencilReanchor
open PositiveR_Green68ActualRichStarDichotomy PositiveR_Green68IntersectingPencilFamily
open PositiveR_Green68DualSecantGeometryCore

private def RichPencil (p K:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (W:Submodule (ZMod p) (FormP p)):Prop:=
  ∃ f g:FormP p,LinearIndependent (ZMod p) ![f,g] ∧
    secantSpan (K:=ZMod p) f g=W ∧ p+1-(topGood p A f g).card ≤ K

theorem actual_concurrent_rich_family_degree_lt (p K:ℕ) [Fact p.Prime]
    (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (h:FormP p) (hne:h≠0) (S:Finset (Submodule (ZMod p) (FormP p)))
    (hKpos:0 < K) (hn:p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card)
    (hRich:∀ W∈S,RichPencil p K A W) (hIn:∀ W∈S,h∈W):
    S.card < 2*K:=by
  classical
  have hrep (W:S):∃ u:FormP p,LinearIndependent (ZMod p) ![h,u] ∧
      secantSpan (K:=ZMod p) h u=(W:Submodule (ZMod p) (FormP p)) ∧
      p+1-(topGood p A u h).card ≤ K:=by
    obtain ⟨f,g,hli,he,hK⟩:=hRich W W.2
    have hh:h∈secantSpan (K:=ZMod p) f g:=by rw [he]; exact hIn W W.2
    obtain ⟨u,hu,hs,hc⟩:=actual_pencil_reanchor p A f g h hli hh hne
    exact ⟨u,hu,hs.trans he,by rw [hc]; exact hK⟩
  let u:S→FormP p:=fun W=>Classical.choose (hrep W)
  have hu (W:S):LinearIndependent (ZMod p) ![h,u W] ∧
      secantSpan (K:=ZMod p) h (u W)=(W:Submodule (ZMod p) (FormP p)) ∧
      p+1-(topGood p A (u W) h).card ≤ K:=Classical.choose_spec (hrep W)
  have hinj:Function.Injective u:=by
    intro X Y he
    apply Subtype.ext
    exact (hu X).2.1.symm.trans ((congrArg (secantSpan (K:=ZMod p) h) he).trans (hu Y).2.1)
  let U:=univ.image u
  have hcard:U.card=S.card:=by
    unfold U
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have hLI:∀ f∈U,LinearIndependent (ZMod p) ![h,f]:=by
    intro f hf
    obtain ⟨W,hW,rfl⟩:=mem_image.mp hf
    exact (hu W).1
  have hdist:∀ f∈U,∀ g∈U,f≠g→secantSpan (K:=ZMod p) h f≠secantSpan (K:=ZMod p) h g:=by
    intro f hf g hg hfg
    obtain ⟨X,hX,rfl⟩:=mem_image.mp hf
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hg
    intro he
    have hEq:(X:Submodule (ZMod p) (FormP p))=Y:=
      (hu X).2.1.symm.trans (he.trans (hu Y).2.1)
    exact hfg (congrArg u (Subtype.ext hEq))
  have hKU:∀ f∈U,p+1-(topGood p A f h).card ≤ K:=by
    intro f hf
    obtain ⟨W,hW,rfl⟩:=mem_image.mp hf
    exact (hu W).2.2
  have hb:=actual_rich_pencil_star_degree_lt p K A cap h U hne hKpos hn hLI hdist hKU
  rwa [hcard] at hb

/-- A large pairwise intersecting actual rich-pencil family of
card at least 2K must be contained in a common rank3 plane. -/
theorem actual_pairwise_intersecting_rich_family_planar
    (p K:ℕ) [Fact p.Prime] (A:Finset (Point p)) (cap:IsCap (K:=ZMod p) A)
    (S:Finset (Submodule (ZMod p) (FormP p))) (hKpos:0 < K)
    (hm:2*K ≤ S.card) (hn:p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card)
    (hRich:∀ W∈S,RichPencil p K A W)
    (hMeet:∀ W∈S,∀ V∈S,W≠V→W⊓V≠⊥):
    ∃ W:Submodule (ZMod p) (FormP p),Module.finrank (ZMod p) W=3 ∧
      ∀ V∈S,V ≤ W:=by
  classical
  have hrank:∀ W∈S,Module.finrank (ZMod p) W=2:=by
    intro W hW
    obtain ⟨f,g,hli,he,hK⟩:=hRich W hW
    rw [←he]
    exact secant_rank f g hli
  have hcard:2 ≤ S.card:=by omega
  obtain ⟨L1,hL1⟩:=card_pos.mp (by omega : 0 < S.card)
  have hErase:0 < (S.erase L1).card:=by rw [card_erase_of_mem hL1]; omega
  obtain ⟨L2,hL2'⟩:=card_pos.mp hErase
  have hne:L1≠L2:=(mem_erase.mp hL2').1.symm
  have hL2:L2∈S:=(mem_erase.mp hL2').2
  obtain ⟨h,hh,hh0⟩:=exists_mem_ne_zero _ (hMeet L1 hL1 L2 hL2 hne)
  rcases pairwise_intersecting_pencil_family S L1 L2 hL1 hL2 hne hrank hMeet with hstar|hplane
  · have hd:=actual_concurrent_rich_family_degree_lt p K A cap h hh0 S hKpos hn hRich
      (fun W hW=>hstar W hW hh)
    omega
  · refine ⟨L1⊔L2,?_,hplane⟩
    have he:=inf_eq_ray L1 L2 h (hrank L1 hL1) (hrank L2 hL2) hne hh0 hh.1 hh.2
    have hd:=Submodule.finrank_sup_add_finrank_inf_eq L1 L2
    rw [hrank L1 hL1,hrank L2 hL2,he,finrank_span_singleton hh0] at hd
    omega

end PositiveR_Green68ActualIntersectingRichPencils
end

-- Extracted module EmptyRichConcurrency; original source SHA256 7faa4ceb1a3794ad775ba11bc162f4d450086680c8be7b31e56c77a202ab1014
section

/-! Credit @eetswa7 (AI-assisted). Exact empty-band near-rich pencil
concurrency under quadratic missing-product threshold; unlike the
older arbitrary-score rich-line result, all rich pencils share a
single nonempty pivot and the global count is O(K), not O(pK). -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68EmptyRichConcurrency
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68ActualIntersectingRichPencils PositiveR_Green68EmptyTriplePencilBound
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68IntersectingPencilFamily

variable (p K:ℕ) [Fact p.Prime]

theorem common_ray_in_all_rich_pencils (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (S:Finset (W p)) (hS:2 ≤ S.card)
    (hRich:∀ L∈S,RichPencil p K A L)
    (hn:(p+2)*(K*K+K) < A.card):
    ∃ v:FormP p,v≠0∧hitCount p A v≠0∧∀ L∈S,v∈L := by
  classical
  obtain ⟨L1,hL1⟩:=card_pos.mp (by omega:0 < S.card)
  have he:0 < (S.erase L1).card:=by rw [card_erase_of_mem hL1]; omega
  obtain ⟨L2,hL2'⟩:=card_pos.mp he
  have hL2:L2∈S:=(mem_erase.mp hL2').2
  have hne:L1≠L2:=(mem_erase.mp hL2').1.symm
  obtain ⟨f,g,hli,hfg,hK1⟩:=hRich L1 hL1
  obtain ⟨h,k,hlj,hhk,hK2⟩:=hRich L2 hL2
  have hne':secantSpan (K:=F p) f g≠secantSpan (K:=F p) h k:=by rwa [hfg,hhk]
  have hK1':(miss p A f g).card ≤ K:=by rwa [miss_card]
  have hK2':(miss p A h k).card ≤ K:=by rwa [miss_card]
  have hprod:(p+2)*(miss p A f g).card*(miss p A h k).card ≤ (p+2)*(K*K):=by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hK1' hK2')
  have hInf:L1⊓L2≠⊥:=by
    intro hbot
    have hbot':secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k=⊥:=by rwa [hfg,hhk]
    have hb:=two_top_skew_sharp p A cap f g h k hli hlj hne' hbot'
    nlinarith only [hn,hprod,hb,show 0 ≤ (p+2)*K by positivity]
  obtain ⟨v,hv,hv0⟩:=exists_mem_ne_zero _ hInf
  have hR1:Module.finrank (F p) L1=2:=by rw [←hfg]; exact secant_rank f g hli
  have hR2:Module.finrank (F p) L2=2:=by rw [←hhk]; exact secant_rank h k hlj
  have hcommon:L1⊓L2=(F p)∙v:=inf_eq_ray L1 L2 v hR1 hR2 hne hv0 hv.1 hv.2
  have hnot:hitCount p A v≠0:=by
    intro hzero
    have hv1:v∈secantSpan (K:=F p) f g:=by rw [hfg]; exact hv.1
    have hv2:v∈secantSpan (K:=F p) h k:=by rw [hhk]; exact hv.2
    have hb:=two_top_empty_common_pivot_sharp p A cap f g h k v hli hlj hne' hv0 hv1 hv2 hzero
    nlinarith only [hn,hprod,hb,show 0 ≤ (p+2)*K by positivity]
  refine ⟨v,hv0,hnot,?_⟩
  intro L hL
  by_contra hnotL
  have hbot:(L1⊓L2)⊓L=⊥:=by
    apply bot_unique
    intro z hz
    have hz1:z∈L1⊓L2:=hz.1
    rw [hcommon] at hz1
    obtain ⟨c,hc⟩:=mem_span_singleton.mp hz1
    by_cases hc0:c=0
    · rw [hc0,zero_smul] at hc
      simpa using hc.symm
    · have hh:c⁻¹•z∈L:=L.smul_mem _ hz.2
      rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul] at hh
      exact False.elim (hnotL hh)
  obtain ⟨a,b,hlm,hab,hK3⟩:=hRich L hL
  have hbot':(secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h k)⊓secantSpan (K:=F p) a b=⊥:=by
    rwa [hfg,hhk,hab]
  have hb:=three_top_pencils_no_common_bound p A cap f g h k a b hli hlj hlm hne' hbot'
  have hK3':(miss p A a b).card ≤ K:=by rwa [miss_card]
  have hmul:(p+2)*((miss p A f g).card*(miss p A h k).card+(miss p A a b).card) ≤ (p+2)*(K*K+K):=Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hK1' hK2') hK3')
  exact (not_le_of_gt hn) (hb.trans hmul)

theorem global_empty_rich_count_lt (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (S:Finset (W p)) (hK:0 < K)
    (hRich:∀ L∈S,RichPencil p K A L)
    (hn:(p+2)*(K*K+K) < A.card)
    (hlarge:p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card):
    S.card < 2*K:=by
  by_cases hS:2 ≤ S.card
  · obtain ⟨v,hv,hnot,hall⟩:=common_ray_in_all_rich_pencils p K A cap S hS hRich hn
    exact actual_concurrent_rich_family_degree_lt p K A cap v hv S hK hlarge hRich hall
  · omega

theorem quadratic_scale_thresholds (hK:0 < K) (hKp:K*K+K ≤ p) (hKlin:384*K ≤ p)
    (A:Finset (Point p)) (hn:2*p^2 ≤ A.card):
    (p+2)*(K*K+K) < A.card∧p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card := by
  have hp:384 ≤ p:=by omega
  have h1:=Nat.mul_le_mul_left (p+2) hKp
  have hK2:K^2 ≤ p:=by rw [pow_two]; omega
  have hK3:K^3 ≤ K*p:=by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ hK2
  have h2:=Nat.mul_le_mul_right p hKlin
  have h3:=Nat.mul_le_mul_right (p+2) hKlin
  have hpp:384*p ≤ p^2:=by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
  have hmax:max (2*K^3) (2*(p+2)*K) ≤ p^2/2:=by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [max_mul]
    apply max_le
    · nlinarith only [hK3,h2,show 0 ≤ K*p by positivity]
    · nlinarith only [h3,hpp,show 0 ≤ K*(p+2) by positivity]
  constructor
  · nlinarith only [h1,hn,hpp,hp]
  · omega

end PositiveR_Green68EmptyRichConcurrency
end

-- Extracted module PositivePencilTransfer; original source SHA256 50ae5b00b8f629eee5c741ad6dab24b5b7cd9cb124fc6e8c0c56e760886a6a49
section
/-! Credit @eetswa7 (AI-assisted). A positive high-score pencil with
uniform upper hit count k becomes an actual empty pencil after deleting
the at most (p+1)k points on its low-hit normalized rays. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PositivePencilTransfer
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight PositiveR_Green68ActualTopStarPencils
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
variable (p:ℕ) [Fact p.Prime]

private noncomputable def lowGood (A:Finset (Point p)) (k:ℕ) (f g:FormP p):Finset (O p):=
  univ.filter fun i=>hits p A (pencilVec f g i) ≤ k

private noncomputable def lowMiss (A:Finset (Point p)) (k:ℕ) (f g:FormP p):Finset (O p):=
  univ\lowGood p A k f g

private noncomputable def goodForms (A:Finset (Point p)) (k:ℕ) (f g:FormP p):Finset (FormP p):=
  (lowGood p A k f g).image (pencilVec f g)

theorem goodForms_card (A:Finset (Point p)) (k:ℕ) (f g:FormP p):
    (goodForms p A k f g).card ≤ p+1:=by
  calc
    _ ≤ (lowGood p A k f g).card:=card_image_le
    _ ≤ (univ:Finset (O p)).card:=card_le_card (subset_univ _)
    _=p+1:=by simp [O,Fintype.card_option,ZMod.card]

theorem goodForms_hits (A:Finset (Point p)) (k:ℕ) (f g h:FormP p)
    (hh:h∈goodForms p A k f g):hits p A h ≤ k:=by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hh
  exact (mem_filter.mp hi).2

private noncomputable def avoidForms (A:Finset (Point p)) (S:Finset (FormP p)):Finset (Point p):=
  A.filter fun x=>∀ h∈S,evalForm p h (lift p x)≠0

theorem avoidForms_subset (A:Finset (Point p)) (S:Finset (FormP p)):
    avoidForms p A S⊆A:=filter_subset _ _

theorem avoidForms_empty (A:Finset (Point p)) (S:Finset (FormP p))
    (f:FormP p) (hf:f∈S):hits p (avoidForms p A S) f=0:=by
  classical
  unfold hits
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,he⟩:=mem_filter.mp hx
  exact (mem_filter.mp hx).2 f hf (by simpa [eval_lift] using he)

theorem avoidForms_card_loss (A:Finset (Point p)) (S:Finset (FormP p)) (k:ℕ)
    (hk:∀ f∈S,hits p A f ≤ k):
    A.card ≤ (avoidForms p A S).card+S.card*k:=by
  classical
  let B:=avoidForms p A S
  have hsub:A\B⊆S.biUnion (fun h=>A.filter fun x=>evalForm p h (lift p x)=0):=by
    intro x hx
    obtain ⟨hx,hnot⟩:=mem_sdiff.mp hx
    have hn:¬∀ h∈S,evalForm p h (lift p x)≠0:=by
      intro h
      exact hnot (mem_filter.mpr ⟨hx,h⟩)
    push_neg at hn
    obtain ⟨h,hh,hzero⟩:=hn
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hx,hzero⟩⟩
  have hdiff:(A\B).card ≤ S.card*k:=by
    calc
      _ ≤ (S.biUnion (fun h=>A.filter fun x=>evalForm p h (lift p x)=0)).card:=card_le_card hsub
      _ ≤ ∑ h∈S,(A.filter fun x=>evalForm p h (lift p x)=0).card:=card_biUnion_le
      _ ≤ ∑ _h∈S,k:=sum_le_sum (fun h hh=>by
        simpa [hits,eval_lift] using hk h hh)
      _=_:=by simp
  have hs:=card_sdiff_add_card_eq_card (avoidForms_subset p A S)
  change (A\B).card+B.card=A.card at hs
  change A.card ≤ B.card+S.card*k
  omega

theorem lowMiss_card (A:Finset (Point p)) (k:ℕ) (f g:FormP p):
    (lowMiss p A k f g).card=p+1-(lowGood p A k f g).card:=by
  classical
  unfold lowMiss
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_option,ZMod.card]

theorem empty_miss_le_lowMiss (A:Finset (Point p)) (k:ℕ) (f g:FormP p)
    (S:Finset (FormP p)) (hS:goodForms p A k f g⊆S)
    (hB:0 < (avoidForms p A S).card):
    (miss p (avoidForms p A S) f g).card ≤ (lowMiss p A k f g).card:=by
  classical
  apply card_le_card
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hgood
  have hmem:pencilVec f g i∈S:=hS (mem_image.mpr ⟨i,hgood,rfl⟩)
  have hzero:=avoidForms_empty p A S _ hmem
  have ht:pencilVec f g i∈R p (avoidForms p A S) (avoidForms p A S).card:=
    (top_form_iff_empty p (avoidForms p A S) hB _).mpr hzero
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)

theorem lowBand_eq (A:Finset (Point p)) (k:ℕ) (t:ℤ)
    (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ)) (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (h:FormP p):h∈R p A t↔hits p A h ≤ k:=by
  classical
  rw [show R p A t=univ.filter (fun h=>t ≤ D p A h∧D p A h < 2*t) from rfl,mem_filter]
  simp only [mem_univ,true_and]
  rw [D_hit]
  have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:Nat.Prime p).pos
  have hn:0 ≤ (A.card:ℤ):=by positivity
  have hh:0 ≤ (hits p A h:ℤ):=by positivity
  have hm:0 ≤ (p:ℤ)*(hits p A h:ℤ):=mul_nonneg hp.le hh
  constructor
  · intro hx
    have he:(p:ℤ)*(hits p A h:ℤ) ≤ (p:ℤ)*(k:ℤ):=by linarith only [hx.1,ht]
    exact_mod_cast le_of_mul_le_mul_left he hp
  · intro hx
    have h':(hits p A h:ℤ) ≤ k:=by exact_mod_cast hx
    have hm':=(mul_le_mul_of_nonneg_left h' hp.le)
    constructor
    · linarith only [hm',ht]
    · linarith only [hhi,ht0,hm]

end PositiveR_Green68PositivePencilTransfer
end

-- Extracted module PositivePencilConcurrency; original source SHA256 250a89bbd27eb035474bac5d819d40fd9887f5decab29842489ebe88cc5597dd
section
/-! Credit @eetswa7 (AI-assisted): positive high-score analogue of
the empty-top triple pencil concurrency result, removing low-hit rays
for only the tested pencils. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PositivePencilConcurrency
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68IntersectingPencilFamily PositiveR_Green68PencilBasisInvariance
open PositiveR_Green68PositivePencilTransfer
variable (p:ℕ) [Fact p.Prime]

theorem hits_smul_eq (A:Finset (Point p)) (f:FormP p) (a:ZMod p) (ha:a≠0):
    hits p A (a•f)=hits p A f:=by
  have h:=D_smul p A f a ha
  rw [D_hit,D_hit] at h
  have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:Nat.Prime p).pos
  have he:(p:ℤ)*(hits p A (a•f):ℤ)=(p:ℤ)*(hits p A f:ℤ):=by omega
  exact_mod_cast (mul_left_cancel₀ hp.ne' he)

private noncomputable def tripleForms (A:Finset (Point p)) (k:ℕ) (f g h l a b:FormP p):Finset (FormP p):=
  goodForms p A k f g∪goodForms p A k h l∪goodForms p A k a b

theorem tripleForms_hits (A:Finset (Point p)) (k:ℕ) (f g h l a b:FormP p)
    (v:FormP p) (hv:v∈tripleForms p A k f g h l a b):hits p A v ≤ k:=by
  simp only [tripleForms,mem_union] at hv
  rcases hv with (hv|hv)|hv
  · exact goodForms_hits p A k f g v hv
  · exact goodForms_hits p A k h l v hv
  · exact goodForms_hits p A k a b v hv

theorem tripleForms_card (A:Finset (Point p)) (k:ℕ) (f g h l a b:FormP p):
    (tripleForms p A k f g h l a b).card ≤ 3*(p+1):=by
  unfold tripleForms
  have h1:=card_union_le (goodForms p A k f g) (goodForms p A k h l)
  have h2:=card_union_le (goodForms p A k f g∪goodForms p A k h l) (goodForms p A k a b)
  have h3:=goodForms_card p A k f g
  have h4:=goodForms_card p A k h l
  have h5:=goodForms_card p A k a b
  omega

theorem triple_retain (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k:ℕ)
    (f g h l a b:FormP p) (hn:3*(p+1)*k < A.card):
    let B:=avoidForms p A (tripleForms p A k f g h l a b)
    A.card ≤ B.card+3*(p+1)*k ∧ 0 < B.card ∧ IsCap (K:=F p) B ∧
      (miss p B f g).card ≤ (lowMiss p A k f g).card ∧
      (miss p B h l).card ≤ (lowMiss p A k h l).card ∧
      (miss p B a b).card ≤ (lowMiss p A k a b).card:=by
  classical
  let S:=tripleForms p A k f g h l a b
  let B:=avoidForms p A S
  have hS:S.card ≤ 3*(p+1):=tripleForms_card p A k f g h l a b
  have hL:=avoidForms_card_loss p A S k (tripleForms_hits p A k f g h l a b)
  have hL':A.card ≤ B.card+3*(p+1)*k:=by
    have hh:=Nat.mul_le_mul_right k hS
    change A.card ≤ B.card+S.card*k at hL
    omega
  have hB:0 < B.card:=by omega
  have hcap:IsCap (K:=F p) B:=cap_subset p A B (avoidForms_subset p A S) cap
  have hfg:goodForms p A k f g⊆S:=by intro x hx; simp [S,tripleForms,hx]
  have hhl:goodForms p A k h l⊆S:=by intro x hx; simp [S,tripleForms,hx]
  have hab:goodForms p A k a b⊆S:=by intro x hx; simp [S,tripleForms,hx]
  exact ⟨hL',hB,hcap,empty_miss_le_lowMiss p A k f g S hfg hB,
    empty_miss_le_lowMiss p A k h l S hhl hB,empty_miss_le_lowMiss p A k a b S hab hB⟩

theorem two_low_skew_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k:ℕ)
    (f g h l:FormP p) (hli:LinearIndependent (F p) ![f,g]) (hlj:LinearIndependent (F p) ![h,l])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h l)
    (hbot:secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h l=⊥)
    (hn:3*(p+1)*k < A.card):
    A.card ≤ 3*(p+1)*k+(p+2)*(lowMiss p A k f g).card*(lowMiss p A k h l).card:=by
  let B:=avoidForms p A (tripleForms p A k f g h l f g)
  obtain ⟨hL,hB,hcap,h1,h2,_⟩:=triple_retain p A cap k f g h l f g hn
  change A.card ≤ B.card+3*(p+1)*k at hL
  have hb:=two_top_skew_sharp p B hcap f g h l hli hlj hne hbot
  change (miss p B f g).card ≤ (lowMiss p A k f g).card at h1
  change (miss p B h l).card ≤ (lowMiss p A k h l).card at h2
  have hh:=Nat.mul_le_mul (Nat.mul_le_mul_left (p+2) h1) h2
  change _ ≤ (p+2)*(lowMiss p A k f g).card*(lowMiss p A k h l).card at hh
  omega

theorem two_low_common_pivot_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k:ℕ)
    (f g h l v:FormP p) (hli:LinearIndependent (F p) ![f,g]) (hlj:LinearIndependent (F p) ![h,l])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h l)
    (hv:v≠0) (hv1:v∈secantSpan (K:=F p) f g) (hv2:v∈secantSpan (K:=F p) h l)
    (hvlow:hits p A v ≤ k) (hn:3*(p+1)*k < A.card):
    A.card ≤ 3*(p+1)*k+(p+2)*(lowMiss p A k f g).card*(lowMiss p A k h l).card:=by
  classical
  let S:=tripleForms p A k f g h l f g
  let B:=avoidForms p A S
  obtain ⟨hL,hB,hcap,h1,h2,_⟩:=triple_retain p A cap k f g h l f g hn
  change A.card ≤ B.card+3*(p+1)*k at hL
  obtain ⟨i,a,ha,he⟩:=pencilVec_represents f g v hv hv1
  have hgood:i∈lowGood p A k f g:=by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rwa [he,hits_smul_eq p A _ _ ha] at hvlow
  have hi:pencilVec f g i∈S:=by
    have hx:pencilVec f g i∈goodForms p A k f g:=mem_image.mpr ⟨i,hgood,rfl⟩
    simp [S,tripleForms,hx]
  have hzero:hits p B v=0:=by
    rw [he,hits_smul_eq p B _ _ ha]
    exact avoidForms_empty p A S _ hi
  have hb:=two_top_empty_common_pivot_sharp p B hcap f g h l v hli hlj hne hv hv1 hv2 hzero
  change (miss p B f g).card ≤ (lowMiss p A k f g).card at h1
  change (miss p B h l).card ≤ (lowMiss p A k h l).card at h2
  have hh:=Nat.mul_le_mul (Nat.mul_le_mul_left (p+2) h1) h2
  change _ ≤ (p+2)*(lowMiss p A k f g).card*(lowMiss p A k h l).card at hh
  omega

theorem three_low_no_common_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k:ℕ)
    (f g h l a b:FormP p) (hli:LinearIndependent (F p) ![f,g]) (hlj:LinearIndependent (F p) ![h,l])
    (hlm:LinearIndependent (F p) ![a,b])
    (hne:secantSpan (K:=F p) f g≠secantSpan (K:=F p) h l)
    (hbot:(secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h l)⊓secantSpan (K:=F p) a b=⊥)
    (hn:3*(p+1)*k < A.card):
    A.card ≤ 3*(p+1)*k+(p+2)*((lowMiss p A k f g).card*(lowMiss p A k h l).card+(lowMiss p A k a b).card):=by
  let B:=avoidForms p A (tripleForms p A k f g h l a b)
  obtain ⟨hL,hB,hcap,h1,h2,h3⟩:=triple_retain p A cap k f g h l a b hn
  change A.card ≤ B.card+3*(p+1)*k at hL
  have hb:=three_top_pencils_no_common_bound p B hcap f g h l a b hli hlj hlm hne hbot
  change (miss p B f g).card ≤ (lowMiss p A k f g).card at h1
  change (miss p B h l).card ≤ (lowMiss p A k h l).card at h2
  change (miss p B a b).card ≤ (lowMiss p A k a b).card at h3
  have hh:=Nat.mul_le_mul_left (p+2) (Nat.add_le_add (Nat.mul_le_mul h1 h2) h3)
  change _ ≤ (p+2)*((lowMiss p A k f g).card*(lowMiss p A k h l).card+(lowMiss p A k a b).card) at hh
  omega

private def LowRich (A:Finset (Point p)) (k K:ℕ) (L:W p):Prop:=
  ∃ f g:FormP p,LinearIndependent (F p) ![f,g] ∧ secantSpan (K:=F p) f g=L ∧
    (lowMiss p A k f g).card ≤ K

set_option maxHeartbeats 1500000 in
theorem all_low_rich_concurrent (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (k K:ℕ) (S:Finset (W p)) (hS:2 ≤ S.card)
    (hRich:∀ L∈S,LowRich p A k K L)
    (hn:3*(p+1)*k+(p+2)*(K*K+K) < A.card):
    ∃ v:FormP p,v≠0∧k < hits p A v∧∀ L∈S,v∈L := by
  classical
  obtain ⟨L1,hL1⟩:=card_pos.mp (by omega:0 < S.card)
  have he:0 < (S.erase L1).card:=by rw [card_erase_of_mem hL1]; omega
  obtain ⟨L2,hL2'⟩:=card_pos.mp he
  have hL2:L2∈S:=(mem_erase.mp hL2').2
  have hne:L1≠L2:=(mem_erase.mp hL2').1.symm
  obtain ⟨f,g,hli,hfg,hK1⟩:=hRich L1 hL1
  obtain ⟨h,l,hlj,hhk,hK2⟩:=hRich L2 hL2
  have hne':secantSpan (K:=F p) f g≠secantSpan (K:=F p) h l:=by rwa [hfg,hhk]
  have hK1':(lowMiss p A k f g).card ≤ K:=hK1
  have hK2':(lowMiss p A k h l).card ≤ K:=hK2
  have hprod:(p+2)*(lowMiss p A k f g).card*(lowMiss p A k h l).card ≤ (p+2)*(K*K):=by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hK1' hK2')
  have hsmall:3*(p+1)*k < A.card:=by omega
  have hInf:L1⊓L2≠⊥:=by
    intro hbot
    have hbot':secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h l=⊥:=by rwa [hfg,hhk]
    have hb:=two_low_skew_bound p A cap k f g h l hli hlj hne' hbot' hsmall
    nlinarith only [hn,hprod,hb,show 0 ≤ (p+2)*K by positivity]
  obtain ⟨v,hv,hv0⟩:=exists_mem_ne_zero _ hInf
  have hR1:Module.finrank (F p) L1=2:=by rw [←hfg]; exact secant_rank f g hli
  have hR2:Module.finrank (F p) L2=2:=by rw [←hhk]; exact secant_rank h l hlj
  have hcommon:L1⊓L2=(F p)∙v:=inf_eq_ray L1 L2 v hR1 hR2 hne hv0 hv.1 hv.2
  have hnot:k < hits p A v:=by
    by_contra! hzero
    have hv1:v∈secantSpan (K:=F p) f g:=by rw [hfg]; exact hv.1
    have hv2:v∈secantSpan (K:=F p) h l:=by rw [hhk]; exact hv.2
    have hb:=two_low_common_pivot_bound p A cap k f g h l v hli hlj hne' hv0 hv1 hv2 hzero hsmall
    nlinarith only [hn,hprod,hb,show 0 ≤ (p+2)*K by positivity]
  refine ⟨v,hv0,hnot,?_⟩
  intro L hL
  by_contra hnotL
  have hbot:(L1⊓L2)⊓L=⊥:=by
    apply bot_unique
    intro z hz
    have hz1:z∈L1⊓L2:=hz.1
    rw [hcommon] at hz1
    obtain ⟨c,hc⟩:=mem_span_singleton.mp hz1
    by_cases hc0:c=0
    · rw [hc0,zero_smul] at hc
      simpa using hc.symm
    · have hh:c⁻¹•z∈L:=L.smul_mem _ hz.2
      rw [←hc,smul_smul,inv_mul_cancel₀ hc0,one_smul] at hh
      exact False.elim (hnotL hh)
  obtain ⟨a,b,hlm,hab,hK3⟩:=hRich L hL
  have hbot':(secantSpan (K:=F p) f g⊓secantSpan (K:=F p) h l)⊓secantSpan (K:=F p) a b=⊥:=by
    rwa [hfg,hhk,hab]
  have hb:=three_low_no_common_bound p A cap k f g h l a b hli hlj hlm hne' hbot' hsmall
  have hK3':(lowMiss p A k a b).card ≤ K:=hK3
  have hmul:(p+2)*((lowMiss p A k f g).card*(lowMiss p A k h l).card+(lowMiss p A k a b).card) ≤ (p+2)*(K*K+K):=Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hK1' hK2') hK3')
  omega


end PositiveR_Green68PositivePencilConcurrency
end

-- Extracted module PartialProjectionCollision; original source SHA256 a3a910deb7de6d062743e7f713096a8bbc376f78d2cb1438ab817a0f6274260e
section
/-! Credit @eetswa7 (AI-assisted). Weighted collision method for
many small partial images: each projection need cover only half the
actual cap, and points with the same normalized coordinates may have
fiber multiplicity M. -/
open Finset
open scoped Classical
namespace PositiveR_Green68PartialProjectionCollision
open PositiveR_Green68LocalProjectionManySmallImages
variable {X I Y Z:Type*}

theorem collision_mono (U V:Finset X) (f:X→Y) (hVU:V⊆U):
    coll V f⊆coll U f:=by
  classical
  intro xy h
  obtain ⟨hxy,he⟩:=mem_filter.mp h
  obtain ⟨hx,hy⟩:=mem_product.mp hxy
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hVU hx,hVU hy⟩,he⟩

theorem weighted_collision_upper (U:Finset X) (T:Finset I) (q:X→Z) (proj:I→X→Y)
    (M:ℕ) (hM:∀ z,(U.filter fun x=>q x=z).card ≤ M)
    (hsep:∀ x∈U,∀ y∈U,q x≠q y→∀ i∈T,∀ j∈T,
      proj i x=proj i y→proj j x=proj j y→i=j):
    (∑ i∈T,(coll U (proj i)).card) ≤ T.card*(M*U.card)+U.card^2:=by
  classical
  let J:=U.product U
  have hEq (i:I):(coll U (proj i)).card=
      ∑ xy∈J,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=by
    simpa [coll,J] using (sum_boole (R:=ℕ)
      (fun xy:X×X=>proj i xy.1=proj i xy.2) (U.product U)).symm
  have hB (xy:X×X) (hxy:xy∈J):
      (∑ i∈T,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0) ≤ (if q xy.1=q xy.2 then T.card else 0)+1:=by
    by_cases he:q xy.1=q xy.2
    · have hh:(∑ i∈T,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0) ≤ ∑ _i∈T,1:=
        sum_le_sum (fun i hi=>by split_ifs <;> omega)
      simpa [he] using hh.trans (by simp)
    · have hc:(T.filter fun i=>proj i xy.1=proj i xy.2).card ≤ 1:=by
        apply card_le_one.mpr
        intro i hi j hj
        exact hsep xy.1 (mem_product.mp hxy).1 xy.2 (mem_product.mp hxy).2 he i
          (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
      rw [sum_boole]
      simpa [he] using hc
  have hdiag:(∑ xy∈J,if q xy.1=q xy.2 then T.card else 0) ≤ T.card*(M*U.card):=by
    calc
      _=∑ x∈U,∑ y∈U,if q x=q y then T.card else 0:=
        Finset.sum_product U U (fun xy=>if q xy.1=q xy.2 then T.card else 0)
      _ ≤ ∑ _x∈U,M*T.card:=by
        apply sum_le_sum
        intro x hx
        have he:(∑ y∈U,if q x=q y then T.card else 0)=
            (U.filter fun y=>q y=q x).card*T.card:=by
          rw [←sum_filter]
          simp [eq_comm]
        rw [he]
        exact Nat.mul_le_mul_right _ (hM (q x))
      _=_:=by simp; ring
  calc
    _=∑ i∈T,∑ xy∈J,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=
      sum_congr rfl (fun i hi=>hEq i)
    _=∑ xy∈J,∑ i∈T,if proj i xy.1=proj i xy.2 then (1:ℕ) else 0:=sum_comm
    _ ≤ ∑ xy∈J,((if q xy.1=q xy.2 then T.card else 0)+1):=sum_le_sum hB
    _ ≤ _:=by
      rw [sum_add_distrib]
      have hJ:J.card=U.card*U.card:=Finset.card_product _ _
      simp only [sum_const,nsmul_eq_mul,mul_one,hJ]
      rw [←pow_two]
      exact Nat.add_le_add_right hdiag _

theorem partial_weighted_support_bound (U:Finset X) (T:Finset I) (q:X→Z)
    (proj:I→X→Y) (V:I→Finset X) (M K:ℕ)
    (hM:∀ z,(U.filter fun x=>q x=z).card ≤ M)
    (hV:∀ i∈T,V i⊆U)
    (hcover:∀ i∈T,U.card ≤ 2*(V i).card)
    (hK:∀ i∈T,((V i).image (proj i)).card ≤ K)
    (hsep:∀ x∈U,∀ y∈U,q x≠q y→∀ i∈T,∀ j∈T,
      proj i x=proj i y→proj j x=proj j y→i=j)
    (hm:8*K ≤ T.card) (hmpos:0 < T.card):
    U.card ≤ 8*M*K:=by
  classical
  by_cases hzero:U.card=0
  · simp [hzero]
  let n:=U.card
  let m:=T.card
  have hn:0 < n:=Nat.pos_of_ne_zero hzero
  have hL:m*n^2 ≤ 4*K*(∑ i∈T,(coll U (proj i)).card):=by
    calc
      _=∑ _i∈T,n^2:=by simp [m]
      _ ≤ ∑ i∈T,4*K*(coll U (proj i)).card:=by
        apply sum_le_sum
        intro i hi
        have hh:=Nat.pow_le_pow_left (hcover i hi) 2
        have hcol:=collision_lower (V i) (proj i) K (hK i hi)
        have hmono:=card_le_card (collision_mono U (V i) (proj i) (hV i hi))
        have hh':4*(V i).card^2 ≤ 4*K*(coll U (proj i)).card:=by
          have hc:=Nat.mul_le_mul_left 4 (hcol.trans (Nat.mul_le_mul_left K hmono))
          nlinarith only [hc]
        change n^2 ≤ (2*(V i).card)^2 at hh
        nlinarith only [hh,hh']
      _=_:=by rw [mul_sum]
  have hU:=Nat.mul_le_mul_left (4*K) (weighted_collision_upper U T q proj M hM hsep)
  have hst:m*n^2 ≤ 4*K*(m*(M*n)+n^2):=hL.trans hU
  have h1:m*n^2=n*(m*n):=by ring
  have h2:4*K*(m*(M*n)+n^2)=n*(4*K*(m*M+n)):=by ring
  rw [h1,h2] at hst
  have hA:=Nat.le_of_mul_le_mul_left hst hn
  have hB:=Nat.mul_le_mul_right n hm
  change 8*K*n ≤ m*n at hB
  have hD:m*n ≤ m*(8*M*K):=by nlinarith only [hA,hB]
  exact Nat.le_of_mul_le_mul_left hD hmpos

end PositiveR_Green68PartialProjectionCollision
end

-- Extracted module PositiveRichStar; original source SHA256 cc944e57a8bba840fa5830b2af34128db9daca5b346dd82047bbd154ec9a04c3
section
/-! Credit @eetswa7 (AI-assisted). Rich positive pencils through a
common pivot: select only three transverse directions for rank four;
in a planar star use actual weighted partial projection images. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PositiveRichStar
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositivePencilConcurrency
open PositiveR_Green68ActualStarPencilCore PositiveR_Green68ActualRichStarAnyAnchor PositiveR_Green68RichStarSpanSelection
open PositiveR_Green68ActualPlanarStarProjection PositiveR_Green68PlanarStarCoordinates
open PositiveR_Green68PartialProjectionCollision
variable (p:ℕ) [Fact p.Prime]

theorem badLabels_le_lowMiss (A B:Finset (Point p)) (k:ℕ) (f h:FormP p)
    (he:∀ v∈goodForms p A k f h,hits p B v=0):
    (badLabels p B f h).card ≤ (lowMiss p A k f h).card:=by
  classical
  have hsub:(badLabels p B f h).image some⊆lowMiss p A k f h:=by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hh
    have hzero:=he (pencilVec f h (some a)) (mem_image.mpr ⟨some a,hh,rfl⟩)
    have hpos:0 < hitCount p B (f+a•h):=(mem_filter.mp ha).2
    change hitCount p B (f+a•h)=0 at hzero
    omega
  calc
    _=((badLabels p B f h).image some).card:=(card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _:=card_le_card hsub

theorem rank_four_low_star_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (h:FormP p) (S:Finset (FormP p)) (hne:h≠0)
    (hr:4 ≤ Module.finrank (ZMod p) (span (ZMod p) (insert h (S:Set (FormP p)))))
    (hn:3*(p+1)*k < A.card)
    (hK:∀ f∈S,(lowMiss p A k f h).card ≤ K):
    A.card ≤ 3*(p+1)*k+(p^2+p+2)+2*K^3:=by
  classical
  obtain ⟨f1,hf1,f2,hf2,f3,hf3,hli⟩:=select_three_rich_star h S hne hr
  let G:=tripleForms p A k f1 h f2 h f3 h
  let B:=avoidForms p A G
  let C:=avoidAnchor p B h
  obtain ⟨hL,hB,hcap,h1,h2,h3⟩:=triple_retain p A cap k f1 h f2 h f3 h hn
  change A.card ≤ B.card+3*(p+1)*k at hL
  have hCp:IsCap (K:=F p) C:=avoidAnchor_cap p B hcap h
  have hCloss:B.card ≤ C.card+(p^2+p+2):=avoidAnchor_card p B hcap h hne
  have hEmpty:hitCount p C h=0:=avoidAnchor_empty p B h
  have hV (f:FormP p) (hf:goodForms p A k f h⊆G):∀ v∈goodForms p A k f h,hits p C v=0:=by
    intro v hv
    have hz:=avoidForms_empty p A G v (hf hv)
    have hl:=hitCount_subset p B C (avoidAnchor_subset p B h) v
    change hits p C v ≤ hits p B v at hl
    change hits p B v=0 at hz
    omega
  have hK1:(badLabels p C f1 h).card ≤ K:=(badLabels_le_lowMiss p A C k f1 h
    (hV f1 (by intro x hx; simp [G,tripleForms,hx]))).trans (hK f1 hf1)
  have hK2:(badLabels p C f2 h).card ≤ K:=(badLabels_le_lowMiss p A C k f2 h
    (hV f2 (by intro x hx; simp [G,tripleForms,hx]))).trans (hK f2 hf2)
  have hK3:(badLabels p C f3 h).card ≤ K:=(badLabels_le_lowMiss p A C k f3 h
    (hV f3 (by intro x hx; simp [G,tripleForms,hx]))).trans (hK f3 hf3)
  have hLI:LinearIndependent (ZMod p) (Fin.cons h (![f1,f2,f3]:Fin 3→FormP p)):=hli
  have hC:=star_three_empty_pencils_bound p C hCp h ![f1,f2,f3] hLI hEmpty
  change C.card ≤ 2*(badLabels p C f1 h).card*(badLabels p C f2 h).card*(badLabels p C f3 h).card at hC
  have hmul:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK1) hK2) hK3
  have hh:2*K*K*K=2*K^3:=by ring
  rw [hh] at hmul
  omega

theorem planar_low_star_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (h f g:FormP p) (hli:LinearIndependent (F p) ![h,f,g])
    (T:Finset (ZMod p×ZMod p)) (beta:(ZMod p×ZMod p)→ZMod p)
    (hne:∀ u∈T,u≠0)
    (hdist:∀ a∈T,∀ b∈T,a≠b→∀ t:ZMod p,t≠0→b≠t•a)
    (hm:8*K ≤ T.card) (hmpos:0 < T.card)
    (hbig:2*(p+1)*k+(p^2+p+2) ≤ A.card)
    (hK:∀ u∈T,(lowMiss p A k (beta u•h+u.1•f+u.2•g) h).card ≤ K):
    A.card ≤ (p^2+p+2)+8*(p+2)*K:=by
  classical
  let B:=avoidAnchor p A h
  let G (u:ZMod p×ZMod p):Finset (FormP p):=goodForms p A k (beta u•h+u.1•f+u.2•g) h
  let V (u:ZMod p×ZMod p):Finset (Point p):=avoidForms p B (G u)
  let q:=normProj p h f g
  let P:=fun u x=>dot p u (q x)
  have hcap:IsCap (K:=F p) B:=avoidAnchor_cap p A cap h
  have he:hitCount p B h=0:=avoidAnchor_empty p A h
  have hL:A.card ≤ B.card+(p^2+p+2):=avoidAnchor_card p A cap h (hli.ne_zero 0)
  have hVsub (u:ZMod p×ZMod p):V u⊆B:=avoidForms_subset p B (G u)
  have hVloss (u:ZMod p×ZMod p):B.card ≤ (V u).card+(p+1)*k:=by
    have hG:(G u).card ≤ p+1:=goodForms_card p A k _ h
    have hhit:∀ v∈G u,hits p B v ≤ k:=by
      intro v hv
      have h₀:=goodForms_hits p A k _ h v hv
      have h₁:=hitCount_subset p A B (avoidAnchor_subset p A h) v
      exact h₁.trans h₀
    have hh:=avoidForms_card_loss p B (G u) k hhit
    change B.card ≤ (V u).card+(G u).card*k at hh
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k hG) _)
  have hcover:∀ u∈T,B.card ≤ 2*(V u).card:=by
    intro u hu
    have hh:=hVloss u
    have hb:2*((p+1)*k)+(p^2+p+2) ≤ A.card:=by simpa [Nat.mul_assoc] using hbig
    omega
  have hImg:∀ u∈T,((V u).image (P u)).card ≤ K:=by
    intro u hu
    have hE:hitCount p (V u) h=0:=by
      have hh:=hitCount_subset p B (V u) (hVsub u) h
      omega
    have hz:∀ v∈G u,hits p (V u) v=0:=fun v hv=>avoidForms_empty p B (G u) v hv
    have hbad:=badLabels_le_lowMiss p A (V u) k (beta u•h+u.1•f+u.2•g) h hz
    have hImg' := projection_card_le_badLabels p (V u) h f g hE u (beta u)
    have hI:((V u).image (P u)).card=(((V u).image (normProj p h f g)).image (dot p u)).card:=by
      rw [Finset.image_image]
      congr 1
    rw [hI]
    exact hImg'.trans (hbad.trans (hK u hu))
  have hM:∀ z,(B.filter fun x=>q x=z).card ≤ p+2:=
    norm_proj_fiber_cap p B hcap h f g hli he
  have hsep:∀ x∈B,∀ y∈B,q x≠q y→∀ i∈T,∀ j∈T,P i x=P i y→P j x=P j y→i=j:=by
    intro x hx y hy hxy i hi j hj hi' hj'
    exact local_dot_pair_separation p T hne hdist (q x) (q y) hxy i j hi hj hi' hj'
  have hbound:B.card ≤ 8*(p+2)*K:=by
    apply partial_weighted_support_bound B T q P V (p+2) K _ (fun u hu=>hVsub u) hcover _ hsep hm hmpos
    · intro z
      convert hM z using 1
      congr 1
      ext x
      simp
    · intro i hi
      convert hImg i hi using 1
      congr 1
      ext x
      simp
  omega

end PositiveR_Green68PositiveRichStar
end

-- Extracted module PositiveRichGlobal; original source SHA256 8b34951e54009b67ffc56da5df9e9c5b29646bc90216ac8028a43c2ad5f13e9a
section
/-! Credit @eetswa7 (AI-assisted). Global O(K) positive-band rich
pencils from concurrence, partial weighted planar-star collisions,
and rank-four transverse projection. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PositiveRichGlobal
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositivePencilConcurrency
open PositiveR_Green68PositiveRichStar PositiveR_Green68ActualPencilReanchor PositiveR_Green68PlanarStarCoordinates
open PositiveR_Green68PencilBasisInvariance
variable (p:ℕ) [Fact p.Prime]

theorem lowMiss_card_basis_invariant (A:Finset (Point p)) (k:ℕ) (f g f' g':FormP p)
    (hli:LinearIndependent (F p) ![f,g]) (hlj:LinearIndependent (F p) ![f',g'])
    (hs:secantSpan (K:=F p) f g=secantSpan (K:=F p) f' g'):
    (lowMiss p A k f g).card=(lowMiss p A k f' g').card:=by
  let P:=fun v:FormP p=>hits p A v ≤ k
  have hP:∀ v:FormP p,∀ a:F p,a≠0→(P (a•v)↔P v):=by
    intro v a ha
    simp [P,hits_smul_eq p A v a ha]
  have he (u v:FormP p):selectedLabels (F:=F p) P u v=lowGood p A k u v:=by
    ext i
    simp only [selectedLabels,lowGood,mem_filter,mem_univ,true_and,P]
  have hh:=selectedLabels_card_basis_invariant (F:=F p) P hP f g f' g' hli hlj hs
  rw [he,he] at hh
  rw [lowMiss_card,lowMiss_card,hh]

theorem low_rich_reanchor (A:Finset (Point p)) (k K:ℕ) (L:W p) (h:FormP p)
    (hRich:LowRich p A k K L) (hIn:h∈L) (hne:h≠0):
    ∃ u:FormP p,LinearIndependent (F p) ![h,u]∧secantSpan (K:=F p) h u=L∧
      (lowMiss p A k u h).card ≤ K:=by
  obtain ⟨f,g,hli,he,hK⟩:=hRich
  have hh:h∈secantSpan (K:=F p) f g:=by rwa [he]
  obtain ⟨u,hu,hs,_⟩:=actual_pencil_reanchor p A f g h hli hh hne
  have hswap:secantSpan (K:=F p) u h=secantSpan (K:=F p) h u:=by
    unfold secantSpan
    rw [Set.pair_comm]
  refine ⟨u,hu,hs.trans he,?_⟩
  rw [lowMiss_card_basis_invariant p A k u h f g (LinearIndependent.pair_symm_iff.mp hu) hli (hswap.trans hs)]
  exact hK

theorem low_star_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (h:FormP p) (S:Finset (FormP p)) (hne:h≠0) (hKpos:0 < K) (hm:8*K ≤ S.card)
    (hn:3*(p+1)*k < A.card)
    (hbig:2*(p+1)*k+(p^2+p+2) ≤ A.card)
    (hli:∀ f∈S,LinearIndependent (F p) ![h,f])
    (hdist:∀ f∈S,∀ g∈S,f≠g→secantSpan (K:=F p) h f≠secantSpan (K:=F p) h g)
    (hK:∀ f∈S,(lowMiss p A k f h).card ≤ K):
    A.card ≤ p^2+p+2+max (3*(p+1)*k+2*K^3) (8*(p+2)*K):=by
  by_cases hr:4 ≤ Module.finrank (F p) (span (F p) (insert h (S:Set (FormP p))))
  · have hb:=rank_four_low_star_bound p A cap k K h S hne hr hn hK
    have hh:=le_max_left (3*(p+1)*k+2*K^3) (8*(p+2)*K)
    omega
  · have hr':Module.finrank (F p) (span (F p) (insert h (S:Set (FormP p)))) ≤ 3:=by omega
    have hc:2 ≤ S.card:=by omega
    obtain ⟨f,hf,g,hg,C,beta,hli3,hC,hCne,hCdist,hCmem⟩:=
      planar_star_coordinates h S hc hli hdist hr'
    have hmC:8*K ≤ C.card:=by rw [hC]; exact hm
    have hCpos:0 < C.card:=by omega
    have hKC:∀ u∈C,(lowMiss p A k (beta u•h+u.1•f+u.2•g) h).card ≤ K:=
      fun u hu=>hK _ (hCmem u hu)
    have hb:=planar_low_star_bound p A cap k K h f g hli3 C beta hCne hCdist hmC hCpos hbig hKC
    have hh:=le_max_right (3*(p+1)*k+2*K^3) (8*(p+2)*K)
    omega

theorem low_concurrent_degree_lt (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (h:FormP p) (hne:h≠0) (S:Finset (W p)) (hKpos:0 < K)
    (hn:3*(p+1)*k < A.card) (hbig:2*(p+1)*k+(p^2+p+2) ≤ A.card)
    (hlarge:p^2+p+2+max (3*(p+1)*k+2*K^3) (8*(p+2)*K) < A.card)
    (hRich:∀ L∈S,LowRich p A k K L) (hIn:∀ L∈S,h∈L):
    S.card < 8*K:=by
  classical
  have hrep (L:S):∃ u:FormP p,LinearIndependent (F p) ![h,u]∧
      secantSpan (K:=F p) h u=(L:W p)∧(lowMiss p A k u h).card ≤ K:=
      low_rich_reanchor p A k K L h (hRich L L.2) (hIn L L.2) hne
  let u:S→FormP p:=fun L=>Classical.choose (hrep L)
  have hu (L:S):LinearIndependent (F p) ![h,u L]∧
      secantSpan (K:=F p) h (u L)=(L:W p)∧(lowMiss p A k (u L) h).card ≤ K:=
      Classical.choose_spec (hrep L)
  have hinj:Function.Injective u:=by
    intro X Y he
    apply Subtype.ext
    exact (hu X).2.1.symm.trans ((congrArg (secantSpan (K:=F p) h) he).trans (hu Y).2.1)
  let U:=univ.image u
  have hcard:U.card=S.card:=by
    unfold U
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have hLI:∀ f∈U,LinearIndependent (F p) ![h,f]:=by
    intro f hf
    obtain ⟨L,hL,rfl⟩:=mem_image.mp hf
    exact (hu L).1
  have hdist:∀ f∈U,∀ g∈U,f≠g→secantSpan (K:=F p) h f≠secantSpan (K:=F p) h g:=by
    intro f hf g hg hfg
    obtain ⟨X,hX,rfl⟩:=mem_image.mp hf
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hg
    intro he
    have hEq:(X:W p)=Y:=(hu X).2.1.symm.trans (he.trans (hu Y).2.1)
    exact hfg (congrArg u (Subtype.ext hEq))
  have hKU:∀ f∈U,(lowMiss p A k f h).card ≤ K:=by
    intro f hf
    obtain ⟨L,hL,rfl⟩:=mem_image.mp hf
    exact (hu L).2.2
  by_contra! hm
  have hmU:8*K ≤ U.card:=by rwa [hcard]
  have hb:=low_star_bound p A cap k K h U hne hKpos hmU hn hbig hLI hdist hKU
  omega

theorem global_low_rich_count_lt (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (S:Finset (W p)) (hKpos:0 < K)
    (hRich:∀ L∈S,LowRich p A k K L)
    (hn:3*(p+1)*k+(p+2)*(K*K+K) < A.card)
    (hbig:2*(p+1)*k+(p^2+p+2) ≤ A.card)
    (hlarge:p^2+p+2+max (3*(p+1)*k+2*K^3) (8*(p+2)*K) < A.card):
    S.card < 8*K:=by
  by_cases hS:2 ≤ S.card
  · obtain ⟨v,hv,hhit,hIn⟩:=all_low_rich_concurrent p A cap k K S hS hRich hn
    exact low_concurrent_degree_lt p A cap k K v hv S hKpos (by omega) hbig hlarge hRich hIn
  · omega

end PositiveR_Green68PositiveRichGlobal
end

-- Extracted module PositiveBandPruning; original source SHA256 0e7a34f4438eda86b1422919cb844f5f130d7081d2836ef230a7ffb9f7a37006
section
/-! Credit @eetswa7 (AI-assisted): positive high-score band, deleting
all rich pencil raw forms while retaining the literal original 96
mass budget (not only a weaker p³ mass bound). -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68PositiveBandPruning
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore PositiveR_Green68DualSecantGeometryCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositivePencilConcurrency PositiveR_Green68PositiveRichGlobal
variable (p:ℕ) [Fact p.Prime]

theorem positive_thresholds (A:Finset (Point p)) (k K:ℕ)
    (hK:0 < K) (hp:4096 ≤ p) (hn:32*p^2 ≤ A.card) (hk:4*p*k ≤ A.card)
    (hKlin:4096*K ≤ p) (hKp:16*(p+2)*(K*K+K) ≤ A.card):
    3*(p+1)*k+(p+2)*(K*K+K) < A.card ∧
    2*(p+1)*k+(p^2+p+2) ≤ A.card ∧
    p^2+p+2+max (3*(p+1)*k+2*K^3) (8*(p+2)*K) < A.card:=by
  have hpos:0 < A.card:=by nlinarith only [hp,hn]
  have hcoeff:48*(p+1) ≤ 52*p:=by omega
  have hLoss:16*(3*(p+1)*k) ≤ 13*A.card:=by
    have h1:=Nat.mul_le_mul_right k hcoeff
    have h2:=Nat.mul_le_mul_left 13 hk
    nlinarith only [h1,h2]
  have hplane:16*(p^2+p+2) ≤ A.card:=by
    have hp':4096*p ≤ p^2:=by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
    omega
  have hKcube:16*(2*K^3) ≤ A.card:=by
    have hh:2*K ≤ p+2:=by omega
    have h1:=Nat.mul_le_mul_right (K*K) hh
    nlinarith only [h1,hKp,show 0 ≤ (p+2)*K by positivity]
  have hKplanar:16*(8*(p+2)*K) ≤ A.card:=by
    have hh:=Nat.mul_le_mul_right (p+2) hKlin
    nlinarith only [hh,hn,hp]
  constructor
  · nlinarith only [hLoss,hKp,hpos]
  constructor
  · have hh:2*(p+1)*k ≤ 3*(p+1)*k:=by gcongr <;> omega
    omega
  · have hm:max (3*(p+1)*k+2*K^3) (8*(p+2)*K) ≤ A.card*14/16:=by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
      rw [max_mul]
      apply max_le
      · nlinarith only [hLoss,hKcube]
      · omega
    omega

private noncomputable def richPencils (A:Finset (Point p)) (k K:ℕ):Finset (W p):=
  letI : Fintype (W p):=Fintype.ofFinite _
  univ.filter fun L=>LowRich p A k K L

theorem rich_mem (A:Finset (Point p)) (k K:ℕ) (L:W p):
    L∈richPencils p A k K↔LowRich p A k K L:=by
  classical
  simp [richPencils]

private noncomputable def removedRaw (A:Finset (Point p)) (k K:ℕ):Finset (FormP p):=
  (richPencils p A k K).biUnion spanNZ

private noncomputable def prunedBand (A:Finset (Point p)) (k K:ℕ) (t:ℤ):Finset (FormP p):=
  R p A t\removedRaw p A k K

theorem pruned_subset (A:Finset (Point p)) (k K:ℕ) (t:ℤ):prunedBand p A k K t⊆R p A t:=sdiff_subset

theorem removed_card_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (hK:0 < K) (hp:4096 ≤ p) (hn:32*p^2 ≤ A.card) (hk:4*p*k ≤ A.card)
    (hKlin:4096*K ≤ p) (hKp:16*(p+2)*(K*K+K) ≤ A.card):
    (removedRaw p A k K).card ≤ 8*K*p^2:=by
  classical
  let S:=richPencils p A k K
  obtain ⟨h1,h2,h3⟩:=positive_thresholds p A k K hK hp hn hk hKlin hKp
  have hRich:∀ L∈S,LowRich p A k K L:=fun L hL=>(rich_mem p A k K L).mp hL
  have hS:S.card < 8*K:=global_low_rich_count_lt p A cap k K S hK hRich h1 h2 h3
  have hspan (L:W p) (hL:L∈S):(spanNZ L).card ≤ p^2:=by
    obtain ⟨f,g,hli,hfg,_⟩:=hRich L hL
    have hdim:Module.finrank (F p) L=2:=by rw [←hfg]; exact secant_rank f g hli
    rw [spanNZ_card,ZMod.card,hdim]
    omega
  calc
    _ ≤ ∑ L∈S,(spanNZ L).card:=card_biUnion_le
    _ ≤ ∑ _L∈S,p^2:=sum_le_sum hspan
    _=S.card*p^2:=by simp
    _ ≤ 8*K*p^2:=Nat.mul_le_mul_right _ hS.le

theorem pruned_literal_mass (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k K:ℕ)
    (t:ℤ) (ht0:0 < t) (htle:t ≤ A.card)
    (hK:0 < K) (hp:4096 ≤ p) (hn:32*p^2 ≤ A.card) (hk:4*p*k ≤ A.card)
    (hKlin:4096*K ≤ p) (hKp:16*(p+2)*(K*K+K) ≤ A.card)
    (hgood:(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2):
    (p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*((prunedBand p A k K t).card:ℤ)*t^2:=by
  classical
  have hr:=removed_card_bound p A cap k K hK hp hn hk hKlin hKp
  have hrem:192*(removedRaw p A k K).card ≤ p^3:=by
    calc
      _ ≤ 192*(8*K*p^2):=Nat.mul_le_mul_left _ hr
      _ ≤ 4096*K*p^2:=by nlinarith
      _ ≤ p*p^2:=Nat.mul_le_mul_right _ hKlin
      _=p^3:=by ring
  have hrem':192*((removedRaw p A k K).card:ℤ) ≤ (p:ℤ)^3:=by exact_mod_cast hrem
  have hremP:192*((removedRaw p A k K).card:ℤ)*t^2 ≤ (p:ℤ)^3*(A.card:ℤ)^2:=by
    have hT2:=pow_le_pow_left₀ ht0.le htle 2
    exact mul_le_mul hrem' hT2 (sq_nonneg _) (by positivity)
  have hsum:=card_sdiff_add_card_inter (R p A t) (removedRaw p A k K)
  have hI:((R p A t)∩removedRaw p A k K).card ≤ (removedRaw p A k K).card:=card_le_card inter_subset_right
  change (prunedBand p A k K t).card+_=(R p A t).card at hsum
  have hsub:(R p A t).card ≤ (prunedBand p A k K t).card+(removedRaw p A k K).card:=by omega
  have hsub':((R p A t).card:ℤ) ≤ ((prunedBand p A k K t).card:ℤ)+((removedRaw p A k K).card:ℤ):=by exact_mod_cast hsub
  have hh:=mul_le_mul_of_nonneg_right hsub' (sq_nonneg t)
  nlinarith only [hgood,hremP,hh]

theorem pruned_low_hits (A:Finset (Point p)) (k K:ℕ) (t:ℤ)
    (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ)) (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (h:FormP p) (hh:h∈prunedBand p A k K t):hits p A h ≤ k:=
  (lowBand_eq p A k t ht hhi ht0 h).mp (pruned_subset p A k K t hh)

theorem pruned_scale (A:Finset (Point p)) (k K:ℕ) (t:ℤ) (h:FormP p) (hh:h∈prunedBand p A k K t)
    (c:F p) (hc:c≠0):c•h∈prunedBand p A k K t:=by
  classical
  obtain ⟨ht,hn⟩:=mem_sdiff.mp hh
  have htop:c•h∈R p A t:=by
    have hd:t ≤ D p A h∧D p A h < 2*t:=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,by rwa [D_smul p A h c hc]⟩
  refine mem_sdiff.mpr ⟨htop,?_⟩
  intro he
  obtain ⟨L,hL,hm⟩:=mem_biUnion.mp he
  have hmem:c•h≠0∧c•h∈L:=by simpa only [spanNZ,mem_filter,mem_univ,true_and] using hm
  have hh0:h≠0:=by intro ez; rw [ez,smul_zero] at hmem; exact hmem.1 rfl
  have hmem':h∈L:=by
    have hh':c⁻¹•(c•h)∈L:=L.smul_mem _ hmem.2
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh'
  apply hn
  refine mem_biUnion.mpr ⟨L,hL,?_⟩
  simp only [spanNZ,mem_filter,mem_univ,true_and]; exact ⟨hh0,hmem'⟩

theorem pruned_actual_gap (A:Finset (Point p)) (k K:ℕ) (t:ℤ)
    (f g:FormP p) (hli:LinearIndependent (F p) ![f,g]) (i:O p)
    (hi:pencilVec f g i∈prunedBand p A k K t):
    K < (lowMiss p A k f g).card:=by
  by_contra! h
  let L:=secantSpan (K:=F p) f g
  have hRich:LowRich p A k K L:=⟨f,g,hli,rfl,h⟩
  have hn:pencilVec f g i∉removedRaw p A k K:=(mem_sdiff.mp hi).2
  apply hn
  refine mem_biUnion.mpr ⟨L,(rich_mem p A k K L).mpr hRich,?_⟩
  simp only [spanNZ,mem_filter,mem_univ,true_and]
  exact ⟨pencil_nonzero_of_independent f g hli i,pencil_mem_span f g i⟩

theorem pruned_pencil_gap (A:Finset (Point p)) (k K:ℕ) (t:ℤ)
    (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ)) (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (f g:FormP p) (hli:LinearIndependent (F p) ![f,g]):
    ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈prunedBand p A k K t).card ≤ p-K:=by
  classical
  let S:=(univ:Finset (O p)).filter fun i=>pencilVec f g i∈prunedBand p A k K t
  change S.card ≤ p-K
  by_cases he:S.card=0
  · simp [he]
  obtain ⟨i,hi⟩:=card_pos.mp (Nat.pos_of_ne_zero he)
  have hgap:=pruned_actual_gap p A k K t f g hli i (mem_filter.mp hi).2
  have hsub:S⊆lowGood p A k f g:=by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,pruned_low_hits p A k K t ht hhi ht0 _ (mem_filter.mp hi).2⟩
  rw [lowMiss_card] at hgap
  have hc:=card_le_card hsub
  omega

end PositiveR_Green68PositiveBandPruning
end

-- Extracted module PositiveRatioFibers; original source SHA256 e8a063fdbc850098de8567f6aa1da2bd736ed7f180a89daf8e1f3fe493f2cbdd
section
/-! Credit @eetswa7 (AI-assisted): every missing normal in a pencil
through a retained low-hit denominator yields an actual heavy ratio
fiber off that denominator's kernel. -/
open Finset
open scoped Classical
namespace PositiveR_Green68PositiveRatioFibers
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositiveBandPruning
variable (p:ℕ) [Fact p.Prime]

private noncomputable def commonKernel (A:Finset (Point p)) (f g:FormP p):Finset (Point p):=
  A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0

private noncomputable def ratioFiber (A:Finset (Point p)) (f g:FormP p) (a:ZMod p):Finset (Point p):=
  A.filter fun x=>evalForm p g (lift p x)≠0 ∧
    -(evalForm p f (lift p x))/evalForm p g (lift p x)=a

theorem commonKernel_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A) (k:ℕ)
    (f g:FormP p) (hli:LinearIndependent (F p) ![f,g]) (hg:hits p A g ≤ k):
    (commonKernel p A f g).card ≤ min k (p+2):=by
  apply le_min
  · have hh:(commonKernel p A f g)⊆A.filter (fun x=>(∑ i:Fin 4,g.1 i*x i)+g.2=0):=by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by simpa [eval_lift] using (mem_filter.mp hx).2.2⟩
    exact (card_le_card hh).trans hg
  · exact actual_two_slice_cap p A cap f g hli

theorem hits_pencil_ratio (A:Finset (Point p)) (f g:FormP p) (a:ZMod p):
    hits p A (pencilVec f g (some a))=(commonKernel p A f g).card+(ratioFiber p A f g a).card:=by
  classical
  let C:=commonKernel p A f g
  let E:=ratioFiber p A f g a
  have hparts:A.filter (fun x=>(∑ i:Fin 4,(pencilVec f g (some a)).1 i*x i)+(pencilVec f g (some a)).2=0)=C∪E:=by
    ext x
    simp only [mem_filter,mem_union,C,E,commonKernel,ratioFiber]
    have hroot:((∑ i:Fin 4,(pencilVec f g (some a)).1 i*x i)+(pencilVec f g (some a)).2=0)↔
        evalForm p f (lift p x)+a*evalForm p g (lift p x)=0:=by
      rw [←eval_lift]
      change evalForm p (f+a•g) (lift p x)=0↔_
      rw [eval_add,eval_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hroot]
    by_cases hg:evalForm p g (lift p x)=0
    · simp [hg]
    · have he:-(evalForm p f (lift p x))/evalForm p g (lift p x)=a↔
          evalForm p f (lift p x)+a*evalForm p g (lift p x)=0:=by
        rw [div_eq_iff hg]
        constructor <;> intro h <;> linear_combination -h
      simp [hg,he]
  have hdis:Disjoint C E:=by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2.1 (mem_filter.mp hx).2.2
  unfold hits
  rw [hparts,card_union_of_disjoint hdis]

private noncomputable def highRatio (A:Finset (Point p)) (k:ℕ) (f g:FormP p):Finset (ZMod p):=
  univ.filter fun a=>k < (commonKernel p A f g).card+(ratioFiber p A f g a).card

theorem missing_eq_highRatio (A:Finset (Point p)) (k:ℕ) (f g:FormP p) (hg:hits p A g ≤ k):
    lowMiss p A k f g=(highRatio p A k f g).image some:=by
  classical
  ext i
  cases i with
  | none=>
    simp only [lowMiss,mem_sdiff,mem_univ,true_and,mem_image,Option.some_ne_none, and_false,exists_false,not_false_eq_true,iff_false,not_not]
    exact mem_filter.mpr ⟨mem_univ _,hg⟩
  | some a=>
    simp [lowMiss,lowGood,highRatio,hits_pencil_ratio p A f g a,not_le]

theorem high_ratio_card_exact (A:Finset (Point p)) (k:ℕ) (f g:FormP p) (hg:hits p A g ≤ k):
    (lowMiss p A k f g).card=(highRatio p A k f g).card:=by
  rw [missing_eq_highRatio p A k f g hg,card_image_of_injective _ (Option.some_injective _)]

theorem surviving_denominator_heavy_fibers (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (k K:ℕ) (t:ℤ) (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ))
    (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (f g:FormP p) (hli:LinearIndependent (F p) ![f,g]) (hg:g∈prunedBand p A k K t):
    K < ((univ:Finset (ZMod p)).filter fun a=>k < min k (p+2)+(ratioFiber p A f g a).card).card:=by
  classical
  have hglow:=pruned_low_hits p A k K t ht hhi ht0 g hg
  have hh:=pruned_actual_gap p A k K t f g hli none hg
  rw [high_ratio_card_exact p A k f g hglow] at hh
  have hc:=commonKernel_bound p A cap k f g hli hglow
  have hsub:highRatio p A k f g⊆(univ:Finset (ZMod p)).filter
      (fun a=>k < min k (p+2)+(ratioFiber p A f g a).card):=by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,by have h:= (mem_filter.mp ha).2; omega⟩
  exact hh.trans_le (card_le_card hsub)

end PositiveR_Green68PositiveRatioFibers
end

-- Extracted module PositiveAdaptiveBand; original source SHA256 67f51f4c258eab03c25168f692a9bc9c7b1b3ac2b17159e49cf2f8e1456c6703
section
/-! Credit @eetswa7 (AI-assisted). Explicit positive-band adaptive budget,
preserving literal mass and high-multiplicity primal ratio fibers. -/
open Finset
open scoped Classical
namespace PositiveR_Green68PositiveAdaptiveBand
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositiveBandPruning PositiveR_Green68PositiveRatioFibers
variable (p:ℕ) [Fact p.Prime]

private def budget (n:ℕ):ℕ:=min (p/4096) (Nat.sqrt (n/(32*(p+2))))

theorem budget_bounds (n:ℕ) (hp:4096 ≤ p) (hn:32*p^2 ≤ n):
    0 < budget p n∧4096*budget p n ≤ p∧16*(p+2)*(budget p n*budget p n+budget p n) ≤ n:=by
  let K:=budget p n
  change 0 < K∧4096*K ≤ p∧16*(p+2)*(K*K+K) ≤ n
  have hp4:4096*p ≤ p^2:=by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
  have hb:32*(p+2) ≤ n:=by omega
  have hS:1 ≤ Nat.sqrt (n/(32*(p+2))):=Nat.le_sqrt.mpr (by
    simp only [mul_one]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hb))
  have hK:0 < K:=by
    change 0 < min (p/4096) _
    rw [lt_min_iff]
    omega
  have hKlin:4096*K ≤ p:=by
    have hh:K ≤ p/4096:=min_le_left _ _
    have hmul:K*4096 ≤ p:=(Nat.le_div_iff_mul_le (by decide)).mp hh
    omega
  have hKsq:K*K ≤ n/(32*(p+2)):=Nat.le_sqrt.mp (min_le_right _ _)
  have hmul:K*K*(32*(p+2)) ≤ n:=(Nat.le_div_iff_mul_le (by positivity)).mp hKsq
  have hlinear:K ≤ K*K:=by
    calc
      K=K*1:=by simp
      _ ≤ K*K:=Nat.mul_le_mul_left _ hK
  have hh:=Nat.mul_le_mul_left (p+2) hlinear
  exact ⟨hK,hKlin,by nlinarith only [hmul,hh]⟩

theorem positive_adaptive_band_exists (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hp:4096 ≤ p) (hn:32*p^2 ≤ A.card) (k:ℕ) (t:ℤ)
    (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ)) (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (hgood:(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2):
    ∃ B⊆R p A t,(p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*t^2∧
      (∀ h∈B,hits p A h ≤ k)∧
      (∀ h∈B,∀ c:F p,c≠0→c•h∈B)∧
      (∀ f g:FormP p,LinearIndependent (F p) ![f,g]→
        ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈B).card ≤ p-budget p A.card)∧
      (∀ f g:FormP p,LinearIndependent (F p) ![f,g]→
        (∃ i:O p,pencilVec f g i∈B)→budget p A.card < (lowMiss p A k f g).card)∧
      (∀ f g:FormP p,LinearIndependent (F p) ![f,g]→ g ∈ B → 
        budget p A.card < ((univ:Finset (ZMod p)).filter fun a=>k < min k (p+2)+(ratioFiber p A f g a).card).card):=by
  obtain ⟨hK,hKlin,hKp⟩:=budget_bounds p A.card hp hn
  have hk':(4:ℤ)*(p:ℤ)*(k:ℤ) ≤ A.card:=by linarith only [ht,hhi]
  have hk:4*p*k ≤ A.card:=by exact_mod_cast hk'
  have htLe:t ≤ A.card:=by
    rw [ht]
    exact sub_le_self _ (by positivity)
  let K:=budget p A.card
  exact ⟨prunedBand p A k K t,pruned_subset p A k K t,
    pruned_literal_mass p A cap k K t ht0 htLe hK hp hn hk hKlin hKp hgood,
    pruned_low_hits p A k K t ht hhi ht0,pruned_scale p A k K t,
    pruned_pencil_gap p A k K t ht hhi ht0,
    fun f g hli hi=>by obtain ⟨i,hi⟩:=hi; exact pruned_actual_gap p A k K t f g hli i hi,
    surviving_denominator_heavy_fibers p A cap k K t ht hhi ht0⟩

end PositiveR_Green68PositiveAdaptiveBand
end

-- Extracted module EmptyRichPruning; original source SHA256 f325ad92bccdad0101e7192b87effc49240b3a3c4a1e43d6e04745dfa611b19e
section
/-! Credit @eetswa7 (AI-assisted). Empty-top band can lose every
near-full pencil while retaining enough raw mass for the exact
diffuse positive-tail requirement. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68EmptyRichPruning
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68ActualIntersectingRichPencils PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68EmptyRichConcurrency
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68TwoPencilRayCore
variable (p K:ℕ) [Fact p.Prime]

private noncomputable def richPencils (A:Finset (Point p)):Finset (W p):=
  letI : Fintype (W p):=Fintype.ofFinite _
  univ.filter fun L=>RichPencil p K A L

theorem rich_mem (A:Finset (Point p)) (L:W p):
    L∈richPencils p K A↔RichPencil p K A L:=by
  classical
  simp [richPencils]

private noncomputable def removedRaw (A:Finset (Point p)):Finset (FormP p):=
  (richPencils p K A).biUnion spanNZ

private noncomputable def prunedTop (A:Finset (Point p)):Finset (FormP p):=
  R p A A.card\removedRaw p K A

theorem pruned_subset (A:Finset (Point p)):prunedTop p K A⊆R p A A.card:=sdiff_subset

theorem removed_card_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hK:0 < K) (hKp:K*K+K ≤ p) (hKlin:384*K ≤ p) (hn:2*p^2 ≤ A.card):
    (removedRaw p K A).card ≤ 2*K*p^2 := by
  classical
  let S:=richPencils p K A
  obtain ⟨ht,hlarge⟩:=quadratic_scale_thresholds p K hK hKp hKlin A hn
  have hRich:∀ L∈S,RichPencil p K A L:=fun L hL=>(rich_mem p K A L).mp hL
  have hS:S.card < 2*K:=global_empty_rich_count_lt p K A cap S hK hRich ht hlarge
  have hspan (L:W p) (hL:L∈S):(spanNZ L).card ≤ p^2:=by
    obtain ⟨f,g,hli,hfg,hK⟩:=hRich L hL
    have hdim:Module.finrank (F p) L=2:=by rw [←hfg]; exact secant_rank f g hli
    rw [spanNZ_card,ZMod.card,hdim]
    omega
  calc
    _ ≤ ∑ L∈S,(spanNZ L).card:=card_biUnion_le
    _ ≤ ∑ _L∈S,p^2:=sum_le_sum hspan
    _=S.card*p^2:=by simp
    _ ≤ 2*K*p^2:=Nat.mul_le_mul_right _ hS.le

theorem pruned_mass (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hK:0 < K) (hKp:K*K+K ≤ p) (hKlin:384*K ≤ p) (hn:2*p^2 ≤ A.card)
    (hgood:p^3 ≤ 64*(R p A A.card).card):
    p^3 ≤ 96*(prunedTop p K A).card:=by
  classical
  have hr:=removed_card_bound p K A cap hK hKp hKlin hn
  have hrem:192*(removedRaw p K A).card ≤ p^3:=by
    calc
      _ ≤ 192*(2*K*p^2):=Nat.mul_le_mul_left _ hr
      _=384*K*p^2:=by ring
      _ ≤ p*p^2:=Nat.mul_le_mul_right _ hKlin
      _=p^3:=by ring
  have hsum:=card_sdiff_add_card_inter (R p A A.card) (removedRaw p K A)
  have hI:((R p A A.card)∩removedRaw p K A).card ≤ (removedRaw p K A).card:=
    card_le_card inter_subset_right
  change (prunedTop p K A).card+_=(R p A A.card).card at hsum
  omega

theorem pruned_empty (A:Finset (Point p)) (h:FormP p) (hh:h∈prunedTop p K A):
    hits p A h=0:=by
  have ht:(A.card:ℤ) ≤ D p A h:=(mem_filter.mp (pruned_subset p K A hh)).2.1
  rw [D_hit] at ht
  by_contra! hz
  have hp:(0:ℤ) < p:=by exact_mod_cast (Fact.out:Nat.Prime p).pos
  have hz':0 < (hits p A h:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm:=mul_pos hp hz'
  omega

theorem pruned_scale (A:Finset (Point p)) (h:FormP p) (hh:h∈prunedTop p K A)
    (c:F p) (hc:c≠0):
    c•h∈prunedTop p K A:=by
  classical
  obtain ⟨ht,hn⟩:=mem_sdiff.mp hh
  have htop: c•h∈R p A A.card:=by
    have hd: (A.card:ℤ) ≤ D p A h∧D p A h < 2*(A.card:ℤ):=(mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,by rwa [D_smul p A h c hc]⟩
  refine mem_sdiff.mpr ⟨htop,?_⟩
  intro he
  obtain ⟨L,hL,hm⟩:=mem_biUnion.mp he
  have hmem:c•h≠0∧c•h∈L:=by simpa only [spanNZ,mem_filter,mem_univ,true_and] using hm
  have hh0:h≠0:=by intro ez; rw [ez,smul_zero] at hmem; exact hmem.1 rfl
  have hmem':h∈L:=by
    have hh':c⁻¹•(c•h)∈L:=L.smul_mem _ hmem.2
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh'
  apply hn
  refine mem_biUnion.mpr ⟨L,hL,?_⟩
  simp only [spanNZ,mem_filter,mem_univ,true_and]; exact ⟨hh0,hmem'⟩

theorem pruned_no_rich_pencil (A:Finset (Point p)) (hK:K ≤ p)
    (f g:FormP p) (hli:LinearIndependent (F p) ![f,g]):
    ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈prunedTop p K A).card ≤ p-K:=by
  let T:=(univ:Finset (O p)).filter fun i=>pencilVec f g i∈prunedTop p K A
  change T.card ≤ p-K
  classical
  let L:=secantSpan (K:=F p) f g
  by_cases hr:RichPencil p K A L
  · have he:T=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hp:pencilVec f g i∈prunedTop p K A:=(mem_filter.mp hi).2
      have hnot:= (mem_sdiff.mp hp).2
      apply hnot
      refine mem_biUnion.mpr ⟨L,(rich_mem p K A L).mpr hr,?_⟩
      simp only [spanNZ,mem_filter,mem_univ,true_and]
      exact ⟨pencil_nonzero_of_independent f g hli i,pencil_mem_span f g i⟩
    rw [he]
    simp
  · have hnot:¬p+1-(topGood p A f g).card ≤ K:=by
      intro h
      exact hr ⟨f,g,hli,rfl,h⟩
    have hsub:T⊆topGood p A f g:=by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,pruned_subset p K A ((mem_filter.mp hi).2)⟩
    have hc:=card_le_card hsub
    omega

theorem pruned_band_exists (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hK:0 < K) (hKp:K*K+K ≤ p) (hKlin:384*K ≤ p) (hn:2*p^2 ≤ A.card)
    (hgood:p^3 ≤ 64*(R p A A.card).card):
    ∃ B⊆R p A A.card,p^3 ≤ 96*B.card∧
      (∀ h∈B,hits p A h=0) ∧
      (∀ h∈B,∀ c:F p,c≠0→c•h∈B) ∧
      (∀ f g:FormP p,LinearIndependent (F p) ![f,g]→
        ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈B).card ≤ p-K):=by
  have hKle:K ≤ p:=by omega
  exact ⟨prunedTop p K A,pruned_subset p K A,pruned_mass p K A cap hK hKp hKlin hn hgood,
    pruned_empty p K A,pruned_scale p K A,pruned_no_rich_pencil p K A hKle⟩

end PositiveR_Green68EmptyRichPruning
end

-- Extracted module EmptyAdaptivePruning; original source SHA256 b1f8de0ce9cee1a12baf405ecbcec4d2322e609d93bad4d501e416a174ab4df9
section
/-! Credit @eetswa7 (AI-assisted): density-adaptive pruning. -/
open Finset Submodule
open scoped Classical
namespace PositiveR_Green68EmptyAdaptivePruning
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68ActualIntersectingRichPencils PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68EmptyRichConcurrency
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68TwoPencilRayCore PositiveR_Green68EmptyRichPruning
variable (p K:ℕ) [Fact p.Prime]

theorem adaptive_thresholds (A:Finset (Point p)) (hK:0 < K)
    (hKp:4*(p+2)*(K*K+K) ≤ A.card) (hKlin:384*K ≤ p)
    (hn:2*p^2 ≤ A.card):
    (p+2)*(K*K+K) < A.card∧p^2+p+2+max (2*K^3) (2*(p+2)*K) < A.card := by
  have hp:384 ≤ p:=by omega
  have hpp:384*p ≤ p^2:=by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
  have hK2:K ≤ K*K:=by calc
    K=K*1:=by simp
    _ ≤ K*K:=Nat.mul_le_mul_left _ hK
  have hK3:K^3 ≤ (p+2)*(K*K):=by
    rw [pow_succ,pow_two,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmax:max (2*K^3) (2*(p+2)*K) ≤ A.card/2:=by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [max_mul]
    apply max_le
    · nlinarith only [hK3,hKp,show 0 ≤ (p+2)*K by positivity]
    · nlinarith only [hKp,show 0 ≤ (p+2)*(K*K) by positivity]
  -- Sharpen to a quarter, using linear bound on K.
  have hK3':2*K^3*4 ≤ 4*(p+2)*(K*K+K):=by
    have hh:2*K ≤ p+2:=by omega
    have hh':2*K*(K*K) ≤ (p+2)*(K*K):=Nat.mul_le_mul_right _ hh
    nlinarith only [hh',show 0 ≤ (p+2)*K by positivity]
  have hm':max (2*K^3) (2*(p+2)*K) ≤ A.card/4:=by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [max_mul]
    apply max_le
    · exact hK3'.trans hKp
    · have hh:=Nat.mul_le_mul_left (p+2) hK2
      nlinarith only [hh,hKp]
  constructor
  · nlinarith only [hKp,hn,hp]
  · omega
theorem adaptive_removed_card_bound (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hK:0 < K) (hKp:4*(p+2)*(K*K+K) ≤ A.card) (hKlin:384*K ≤ p) (hn:2*p^2 ≤ A.card):
    (removedRaw p K A).card ≤ 2*K*p^2 := by
  classical
  let S:=richPencils p K A
  obtain ⟨ht,hlarge⟩:=adaptive_thresholds p K A hK hKp hKlin hn
  have hRich:∀ L∈S,RichPencil p K A L:=fun L hL=>(rich_mem p K A L).mp hL
  have hS:S.card < 2*K:=global_empty_rich_count_lt p K A cap S hK hRich ht hlarge
  have hspan (L:W p) (hL:L∈S):(spanNZ L).card ≤ p^2:=by
    obtain ⟨f,g,hli,hfg,hK⟩:=hRich L hL
    have hdim:Module.finrank (F p) L=2:=by rw [←hfg]; exact secant_rank f g hli
    rw [spanNZ_card,ZMod.card,hdim]
    omega
  calc
    _ ≤ ∑ L∈S,(spanNZ L).card:=card_biUnion_le
    _ ≤ ∑ _L∈S,p^2:=sum_le_sum hspan
    _=S.card*p^2:=by simp
    _ ≤ 2*K*p^2:=Nat.mul_le_mul_right _ hS.le

theorem adaptive_pruned_mass (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hK:0 < K) (hKp:4*(p+2)*(K*K+K) ≤ A.card) (hKlin:384*K ≤ p) (hn:2*p^2 ≤ A.card)
    (hgood:p^3 ≤ 64*(R p A A.card).card):
    p^3 ≤ 96*(prunedTop p K A).card:=by
  classical
  have hr:=adaptive_removed_card_bound p K A cap hK hKp hKlin hn
  have hrem:192*(removedRaw p K A).card ≤ p^3:=by
    calc
      _ ≤ 192*(2*K*p^2):=Nat.mul_le_mul_left _ hr
      _=384*K*p^2:=by ring
      _ ≤ p*p^2:=Nat.mul_le_mul_right _ hKlin
      _=p^3:=by ring
  have hsum:=card_sdiff_add_card_inter (R p A A.card) (removedRaw p K A)
  have hI:((R p A A.card)∩removedRaw p K A).card ≤ (removedRaw p K A).card:=
    card_le_card inter_subset_right
  change (prunedTop p K A).card+_=(R p A A.card).card at hsum
  omega


end PositiveR_Green68EmptyAdaptivePruning
end

-- Extracted module EmptyAdaptiveBand; original source SHA256 60c5f287856804e62a7cd14fca91deabadc786a9beeecbb0df8c146aea209f98
section
/-! Credit @eetswa7 (AI-assisted): explicit density-adaptive missing-ray budget. -/
open Finset
open scoped Classical
namespace PositiveR_Green68EmptyAdaptiveBand
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68ActualAffineSliceNarrow PositiveR_Green68ActualTwoPencilsLight
open PositiveR_Green68ActualIntersectingRichPencils PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68EmptyRichConcurrency
open PositiveR_Green68DualSecantGeometryCore PositiveR_Green68TwoPencilRayCore PositiveR_Green68EmptyRichPruning PositiveR_Green68EmptyAdaptivePruning
variable (p:ℕ) [Fact p.Prime]

private def budget (n:ℕ):ℕ:=min (p/384) (Nat.sqrt (n/(8*(p+2))))

theorem budget_bounds (n:ℕ) (hp:384 ≤ p) (hn:2*p^2 ≤ n):
    0 < budget p n∧384*budget p n ≤ p∧4*(p+2)*(budget p n*budget p n+budget p n) ≤ n:=by
  let K:=budget p n
  change 0 < K∧384*K ≤ p∧4*(p+2)*(K*K+K) ≤ n
  have hp4:384*p ≤ p^2:=by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
  have hb:8*(p+2) ≤ n:=by omega
  have hS:1 ≤ Nat.sqrt (n/(8*(p+2))):=Nat.le_sqrt.mpr (by
    simp only [mul_one]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hb))
  have hK:0 < K:=by
    change 0 < min (p/384) _
    rw [lt_min_iff]
    omega
  have hKlin:384*K ≤ p:=by
    have hh:K ≤ p/384:=min_le_left _ _
    have hmul:K*384 ≤ p:=(Nat.le_div_iff_mul_le (by decide)).mp hh
    omega
  have hKsq:K*K ≤ n/(8*(p+2)):=Nat.le_sqrt.mp (min_le_right _ _)
  have hmul:K*K*(8*(p+2)) ≤ n:=(Nat.le_div_iff_mul_le (by positivity)).mp hKsq
  have hlinear:K ≤ K*K:=by
    calc
      K=K*1:=by simp
      _ ≤ K*K:=Nat.mul_le_mul_left _ hK
  have hh:=Nat.mul_le_mul_left (p+2) hlinear
  exact ⟨hK,hKlin,by nlinarith only [hmul,hh]⟩

theorem adaptive_band_exists (A:Finset (Point p)) (cap:IsCap (K:=F p) A)
    (hp:384 ≤ p) (hn:2*p^2 ≤ A.card) (hgood:p^3 ≤ 64*(R p A A.card).card):
    ∃ B⊆R p A A.card,p^3 ≤ 96*B.card∧
      (∀ h∈B,hits p A h=0) ∧
      (∀ h∈B,∀ c:F p,c≠0→c•h∈B) ∧
      (∀ f g:FormP p,LinearIndependent (F p) ![f,g]→
        ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈B).card ≤ p-budget p A.card):=by
  obtain ⟨hK,hKlin,hKp⟩:=budget_bounds p A.card hp hn
  have hKle:budget p A.card ≤ p:=by omega
  let K:=budget p A.card
  exact ⟨prunedTop p K A,pruned_subset p K A,adaptive_pruned_mass p K A cap hK hKp hKlin hn hgood,
    pruned_empty p K A,pruned_scale p K A,pruned_no_rich_pencil p K A hKle⟩

end PositiveR_Green68EmptyAdaptiveBand
end

-- Extracted module EmptyTopTail; original source SHA256 7aa492bce4a4094d5f076b924c7a0987045fe4d9ae3fd91ffc76db604d4dd450
section
/-! Credit @eetswa7 (AI-assisted): at the exact maximal empty band,
a cap cardinal power bound suffices for the literal Green68 tail,
without any loss in the required 96 mass constant. -/
open Finset
open scoped Classical
namespace PositiveR_Green68EmptyTopTail
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68EmptyAdaptiveBand
variable (p:ℕ) [Fact p.Prime]

theorem empty_tail_from_card_power (A:Finset (Point p)) (C j:ℕ)
    (hC:0 < C) (hj:0 < j) (hn:0 < A.card)
    (hgood:p^3 ≤ 96*(R p A A.card).card)
    (hbound:A.card^j ≤ C^j*p^(2*j+1)):
    ∃ B⊆R p A A.card,(p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*(A.card:ℤ)^2∧
      ∀ s:ℤ,0 < s→
        (((A.filter fun x=>s ≤ ∑ h∈B,I p h x).card:ℤ)*s^4)^j ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  let m:=min (p^3) (R p A A.card).card
  have hm:m ≤ (R p A A.card).card:=min_le_right _ _
  obtain ⟨B,hB,hcard⟩:=exists_subset_card_eq hm
  have hBp:B.card ≤ p^3:=by rw [hcard]; exact min_le_left _ _
  have hmass:p^3 ≤ 96*B.card:=by
    rw [hcard]
    by_cases hh:p^3 ≤ (R p A A.card).card
    · dsimp [m]; rw [min_eq_left hh]; omega
    · dsimp [m]; rw [min_eq_right (by omega)]; exact hgood
  have hmass':(p:ℤ)^3 ≤ 96*(B.card:ℤ):=by exact_mod_cast hmass
  refine ⟨B,hB,mul_le_mul_of_nonneg_right hmass' (by positivity),?_⟩
  intro s hs
  let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
  change ((X.card:ℤ)*s^4)^j ≤ _
  by_cases hX:X.card=0
  · simp [hX,Nat.ne_of_gt hj]
    positivity
  have hsB:s ≤ (B.card:ℤ):=by
    obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero hX)
    have hxs:s ≤ ∑ h∈B,I p h x:=(mem_filter.mp hx).2
    refine hxs.trans ?_
    calc
      _ ≤ ∑ _h∈B,(1:ℤ):=sum_le_sum (fun h hh=>by unfold I; split_ifs <;> omega)
      _=(B.card:ℤ):=by simp
  have hXn:(X.card:ℤ) ≤ A.card:=by exact_mod_cast card_le_card (filter_subset _ _)
  have hBpow:(B.card:ℤ)^2 ≤ (p:ℤ)^6:=by
    have hh:(B.card:ℤ) ≤ (p:ℤ)^3:=by exact_mod_cast hBp
    calc
      _ ≤ ((p:ℤ)^3)^2:=pow_le_pow_left₀ (by positivity) hh _
      _=_:=by ring
  have hA:(A.card:ℤ)^j ≤ (C:ℤ)^j*(p:ℤ)^(2*j+1):=by exact_mod_cast hbound
  calc
    _ ≤ ((A.card:ℤ)*(B.card:ℤ)^4)^j:=pow_le_pow_left₀ (by positivity)
      (mul_le_mul hXn (pow_le_pow_left₀ hs.le hsB _) (by positivity) (by positivity)) _
    _=(A.card:ℤ)^j*((B.card:ℤ)^4)^j:=by rw [mul_pow]
    _ ≤ ((C:ℤ)^j*(p:ℤ)^(2*j+1))*((B.card:ℤ)^4)^j:=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _=(C:ℤ)^j*(p:ℤ)^((2:ℕ)*j)*((B.card:ℤ)^2)^j*((B.card:ℤ)^2)^j*(p:ℤ):=by
        rw [pow_add,pow_one,show (B.card:ℤ)^4=((B.card:ℤ)^2)*((B.card:ℤ)^2) by ring,mul_pow]; ring
    _ ≤ (C:ℤ)^j*(p:ℤ)^((2:ℕ)*j)*((B.card:ℤ)^2)^j*((p:ℤ)^6)^j*(p:ℤ):=by
        gcongr
    _=((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
        rw [mul_pow,mul_pow]; simp_rw [←pow_mul]; rw [show (8:ℕ)*j=2*j+6*j by omega,pow_add]; ring

theorem small_prime_card_power (A:Finset (Point p)) (j:ℕ) (hp:p < 384):
    A.card^j ≤ (384^2)^j*p^(2*j+1):=by
  have hA:A.card ≤ p^4:=by
    calc
      A.card ≤ Fintype.card (Point p):=card_le_univ _
      _=p^4:=by simp [Point,ZMod.card]
  have hp2:p^2 ≤ 384^2:=Nat.pow_le_pow_left hp.le _
  have hb:A.card ≤ 384^2*p^2:=by nlinarith only [hA,Nat.mul_le_mul_right (p^2) hp2]
  calc
    _ ≤ (384^2*p^2)^j:=Nat.pow_le_pow_left hb _
    _=(384^2)^j*p^(2*j):=by rw [mul_pow,pow_mul]
    _ ≤ _:=by
      rw [show p^(2*j+1)=p^(2*j)*p by rw [pow_succ]]
      have hp0:0 < p:=(Fact.out:p.Prime).pos
      exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left (p^(2*j)) hp0)

end PositiveR_Green68EmptyTopTail
end

-- Extracted module PositiveTail; original source SHA256 4458e634775ff1faf47deccb1abc11629dc8d32cde3af1ad45cb9c0e732b5aae
section
/-! Credit @eetswa7 (AI-assisted): at the exact maximal empty band,
a cap cardinal power bound suffices for the literal Green68 tail,
without any loss in the required 96 mass constant. -/
open Finset
open scoped Classical
namespace PositiveR_Green68PositiveTail
open PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68MaximalActualThinBand
open PositiveR_Green68EmptyTriplePencilBound
variable (p:ℕ) [Fact p.Prime]

set_option maxRecDepth 10000 in
theorem high_tail_from_card_power (A:Finset (Point p)) (t:ℤ) (C j:ℕ)
    (hC:0 < C) (hj:0 < j) (hn:0 < A.card)
    (ht0:0 < t) (hhi:3*(A.card:ℤ) ≤ 4*t)
    (hgood:(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (hbound:A.card^j ≤ C^j*p^(2*j+1)):
    ∃ B⊆R p A t,(p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*t^2∧
      ∀ s:ℤ,0 < s→
        (((A.filter fun x=>s ≤ ∑ h∈B,I p h x).card:ℤ)*s^4)^j ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  let m:=min (p^3) (R p A t).card
  have hm:m ≤ (R p A t).card:=min_le_right _ _
  obtain ⟨B,hB,hcard⟩:=exists_subset_card_eq hm
  have hBp:B.card ≤ p^3:=by rw [hcard]; exact min_le_left _ _
  have hmass:(p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*t^2:=by
    by_cases hh:p^3 ≤ (R p A t).card
    · have hcard':B.card=p^3:=by rw [hcard]; dsimp [m]; rw [min_eq_left hh]
      rw [hcard']
      push_cast
      have hn0:0 ≤ (A.card:ℤ):=Int.natCast_nonneg _
      have hsq:=pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (3:ℤ)) hn0) hhi 2
      have hs:(A.card:ℤ)^2 ≤ 96*t^2:=by nlinarith only [hsq,sq_nonneg t]
      have hm:=mul_le_mul_of_nonneg_left hs (show 0 ≤ (p:ℤ)^3 by positivity)
      nlinarith only [hm]
    · have hcard':B.card=(R p A t).card:=by rw [hcard]; dsimp [m]; rw [min_eq_right (by omega)]
      rw [hcard']
      have hT:0 ≤ ((R p A t).card:ℤ)*t^2:=mul_nonneg (Int.natCast_nonneg _) (sq_nonneg t)
      nlinarith only [hgood,hT]
  refine ⟨B,hB,hmass,?_⟩
  intro s hs
  let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
  change ((X.card:ℤ)*s^4)^j ≤ _
  by_cases hX:X.card=0
  · simp [hX,Nat.ne_of_gt hj]
    positivity
  have hsB:s ≤ (B.card:ℤ):=by
    obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero hX)
    have hxs:s ≤ ∑ h∈B,I p h x:=(mem_filter.mp hx).2
    refine hxs.trans ?_
    calc
      _ ≤ ∑ _h∈B,(1:ℤ):=sum_le_sum (fun h hh=>by unfold I; split_ifs <;> omega)
      _=(B.card:ℤ):=by simp
  have hXn:(X.card:ℤ) ≤ A.card:=by exact_mod_cast card_le_card (filter_subset _ _)
  have hBpow:(B.card:ℤ)^2 ≤ (p:ℤ)^6:=by
    have hh:(B.card:ℤ) ≤ (p:ℤ)^3:=by exact_mod_cast hBp
    calc
      _ ≤ ((p:ℤ)^3)^2:=pow_le_pow_left₀ (by positivity) hh _
      _=_:=by ring
  have hA:(A.card:ℤ)^j ≤ (C:ℤ)^j*(p:ℤ)^(2*j+1):=by exact_mod_cast hbound
  calc
    _ ≤ ((A.card:ℤ)*(B.card:ℤ)^4)^j:=pow_le_pow_left₀ (by positivity)
      (mul_le_mul hXn (pow_le_pow_left₀ hs.le hsB _) (by positivity) (by positivity)) _
    _=(A.card:ℤ)^j*((B.card:ℤ)^4)^j:=by rw [mul_pow]
    _ ≤ ((C:ℤ)^j*(p:ℤ)^(2*j+1))*((B.card:ℤ)^4)^j:=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _=(C:ℤ)^j*(p:ℤ)^((2:ℕ)*j)*((B.card:ℤ)^2)^j*((B.card:ℤ)^2)^j*(p:ℤ):=by
        rw [pow_add,pow_one,show (B.card:ℤ)^4=((B.card:ℤ)^2)*((B.card:ℤ)^2) by ring,mul_pow]; ring
    _ ≤ (C:ℤ)^j*(p:ℤ)^((2:ℕ)*j)*((B.card:ℤ)^2)^j*((p:ℤ)^6)^j*(p:ℤ):=by
        gcongr
    _=((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
        rw [mul_pow,mul_pow]; simp_rw [←pow_mul]; rw [show (8:ℕ)*j=2*j+6*j by omega,pow_add]; ring


end PositiveR_Green68PositiveTail
end
/-! Credit @eetswa7 (AI-assisted). Exact local copy-parent H2, future-gated.
Actual positive-bottom rich-pencil pruning with density-adaptive K and
heavy ratio fibers. No original checker or public action. -/
open Finset
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1_H2_R1
open PositiveR_Green68MaximalActualThinBand PositiveR_Green68AnchoredDirectionCapCore PositiveR_Green68ActualAffineSliceNarrow
open PositiveR_Green68EmptyTriplePencilBound PositiveR_Green68TwoPencilRayCore
open PositiveR_Green68PositivePencilTransfer PositiveR_Green68PositiveAdaptiveBand PositiveR_Green68PositiveRatioFibers PositiveR_Green68PositiveTail
private def qReg (p:ℕ) (C:Fin 3→ZMod p) (v:ZMod p×ZMod p):ZMod p :=
  C 0*v.1^2+2*C 1*v.1*v.2+C 2*v.2^2

private def independentReg (p:ℕ) (P Q:Fin 3→ZMod p):Prop :=
  ∀ a b:ZMod p,a•P+b•Q=0→a=0∧b=0

private def affineNormalReg (p:ℕ) (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (v:ZMod p×ZMod p):FormP p :=
  (![v.1,qReg p P v+L 0*v.1+L 1*v.2+c,v.2,qReg p Q v+M 0*v.1+M 1*v.2+d],1)

private def HasDenseRegularGraphMirror (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Prop :=
  ∃ (P Q:Fin 3→ZMod p) (L M:Fin 2→ZMod p) (c d:ZMod p)
    (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (ZMod p×ZMod p)) (e:ℤ),
    independentReg p P Q ∧
    (∀ w:ZMod p×ZMod p,w≠0→¬(qReg p P w=0∧qReg p Q w=0)) ∧
    16*(p^2-U.card) ≤ p^2 ∧
    ∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
       evalForm p h=k•((evalForm p (affineNormalReg p P Q L M c d a)).comp E.toLinearMap)

private def HasDenseCubicGraph (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Prop :=
  ∃ (E:Lift p≃ₗ[ZMod p] Lift p) (U:Finset (ZMod p×ZMod p)) (e:ℤ),
    16*(p^2-U.card) ≤ p^2 ∧
    ∀ a∈U,∃ h∈T p A t e,∃ k:ZMod p,k≠0 ∧
      evalForm p h=k•((evalForm p (![a.1,a.1^2,a.2,a.2^2+a.1^3],1)).comp E.toLinearMap)

private theorem canonicalCap (p:ℕ) [Fact p.Prime] (S:Finset (Fin 4→ZMod p))
    (hc : Green68.MeetsLinesInAtMost 2 S) : IsCap (K:=ZMod p) S := by
  classical
  intro x hx y hy hxy t h0 h1 hz
  let z := (1-t) • x+t • y
  have hzx : z≠x := by
    intro he
    have h : z-x=t • (y-x) := by dsimp [z]; module
    rw [he,sub_self] at h
    exact (smul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm hxy))) h.symm
  have hzy : z≠y := by
    intro he
    have h : z-y=(1-t) • (x-y) := by dsimp [z]; module
    rw [he,sub_self] at h
    exact (smul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr hxy)) h.symm
  let T : Finset (Fin 4→ZMod p) := {x,y,z}
  have hT : T⊆S := by
    intro a ha
    simp only [T,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  apply hc T hT (by simp [T,hxy,Ne.symm hzx,Ne.symm hzy])
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨x,y-x,?_⟩
  intro a ha
  change a ∈ T at ha
  simp only [T,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · exact ⟨t,by dsimp [z]; module⟩



private def Good (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Prop :=
  1 ≤ t∧t ≤ (A.card:ℤ)∧(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2

private def BottomMass (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Prop :=
    ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2) <
      (((univ:Finset (FormP p)).filter fun h=>D p A h=t).card:ℤ)*(t+(p:ℤ))^2

private def Nonconcentrated (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ) (j:ℕ):Prop :=
  ∀ z:(ZMod p×(Fin 4→ZMod p)),z≠0→
    (p:ℤ)*(((R p A t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
      ((R p A t).card:ℤ)^j

private def PrunedPositive (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (k:ℕ) (t:ℤ)
    (K:ℕ) (large:Bool):Prop :=
  ∃ B⊆R p A t,(p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*t^2∧
    (∀ h∈B,hits p A h ≤ k)∧
    (∀ h∈B,∀ c:ZMod p,c≠0→c•h∈B)∧
    (∀ f g:FormP p,LinearIndependent (ZMod p) ![f,g]→
      ((univ:Finset (O p)).filter fun i=>pencilVec f g i∈B).card ≤ p-K)∧
    (∀ f g:FormP p,LinearIndependent (ZMod p) ![f,g]→
      (∃ i:O p,pencilVec f g i∈B)→K < (lowMiss p A k f g).card)∧
    (∀ f g:FormP p,LinearIndependent (ZMod p) ![f,g]→ g ∈ B → 
      K < ((univ:Finset (ZMod p)).filter fun a=>k < min k (p+2)+(ratioFiber p A f g a).card).card)∧
    (∀ f g:FormP p,LinearIndependent (ZMod p) ![f,g]→ g ∈ B → 
      K < ((univ:Finset (ZMod p)).filter fun a=>
        if large then k < 2*(ratioFiber p A f g a).card else 0 < (ratioFiber p A f g a).card).card)

private theorem exact_pruned_positive (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A) (hp:4096 ≤ p) (hn:32*p^2 ≤ A.card)
    (k:ℕ) (t:ℤ) (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ))
    (hhi:3*(A.card:ℤ) ≤ 4*t) (ht0:0 < t)
    (hgood:(p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2)
    (large:Bool) (hlarge:large=true→2*(p+2) < k):
    PrunedPositive p A k t (budget p A.card) large:=by
  classical
  obtain ⟨B,hB,hMass,hHit,hScale,hLine,hGap,hFiber⟩:=
    positive_adaptive_band_exists p A cap hp hn k t ht hhi ht0 hgood
  refine ⟨B,hB,hMass,hHit,hScale,hLine,hGap,hFiber,?_⟩
  intro f g hli hg
  have hsub:(univ:Finset (ZMod p)).filter (fun a=>k < min k (p+2)+(ratioFiber p A f g a).card)⊆
      (univ:Finset (ZMod p)).filter (fun a=>
        if large then k < 2*(ratioFiber p A f g a).card else 0 < (ratioFiber p A f g a).card):=by
    intro a ha
    have hh: k < min k (p+2)+(ratioFiber p A f g a).card:=(mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases large with
    | false=>
      simp only [Bool.false_eq_true,if_false]
      have hmin:=min_le_left k (p+2)
      omega
    | true=>
      simp only [if_true]
      have hmin:=min_le_right k (p+2)
      have hl:=hlarge rfl
      omega
  exact (hFiber f g hli hg).trans_le (card_le_card hsub)

private theorem attained_bottom_bound (p:ℕ) [Fact p.Prime] (A:Finset (Point p))
    (cap:IsCap (K:=ZMod p) A) (k:ℕ) (t:ℤ)
    (ht:t=(A.card:ℤ)-(p:ℤ)*(k:ℤ)) (ht0:0 < t) (hMass:BottomMass p A t):
    k ≤ p^2+p+2:=by
  classical
  let Q:Finset (FormP p):=univ.filter fun h=>D p A h=t
  have hQ:0 < Q.card:=by
    by_contra! he
    have h0:Q.card=0:=by omega
    change ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2) < (Q.card:ℤ)*(t+(p:ℤ))^2 at hMass
    rw [h0,Nat.cast_zero,zero_mul] at hMass
    have hn:0 ≤ ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2):=by positivity
    omega
  obtain ⟨h,hh⟩:=card_pos.mp hQ
  have hd:D p A h=t:=(mem_filter.mp hh).2
  have hne:h≠0:=by
    intro he
    rw [he] at hd
    have h0:=D_zero_nonpos p A
    omega
  have hhit:hits p A h=k:=by
    rw [D_hit] at hd
    have hp:0 < (p:ℤ):=by exact_mod_cast (Fact.out:Nat.Prime p).pos
    have he:(p:ℤ)*(hits p A h:ℤ)=(p:ℤ)*(k:ℤ):=by omega
    exact_mod_cast mul_left_cancel₀ hp.ne' he
  have hs:=actual_one_slice_cap p A cap h hne
  change hits p A h ≤ p^2+p+2 at hs
  omega

private theorem bounded_card_power (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (j C:ℕ)
    (hb:A.card ≤ C*p^2):A.card^j ≤ C^j*p^(2*j+1):=by
  calc
    _ ≤ (C*p^2)^j:=Nat.pow_le_pow_left hb _
    _=C^j*p^(2*j):=by rw [mul_pow,pow_mul]
    _ ≤ _:=by
      rw [show p^(2*j+1)=p^(2*j)*p by rw [pow_succ]]
      exact Nat.mul_le_mul_left _ (by
        have hp:0 < p:=(Fact.out:Nat.Prime p).pos
        simpa using Nat.mul_le_mul_left (p^(2*j)) hp)

/-- The near-top regime k=O(p), retaining a large pencil-sparse
band and a genuinely broad nonempty primal ratio image. -/
def H1 : Prop :=
  ∀ j:ℕ,0 < j→∃ L:ℕ,0 < L∧∀ (p:ℕ) [Fact p.Prime] (A:Finset (Point p)),
    Green68.MeetsLinesInAtMost 2 A → 32*p^2 ≤ A.card → 4096 ≤ p →
    ∀ (t:ℤ) (k:ℕ), Good p A t → (∀ u:ℤ,Good p A u→u ≤ t) →
      (A.card:ℤ)^2 ≤ 384*(p:ℤ)^3*t → (p:ℤ)*(A.card:ℤ) ≤ 73728*t^2 →
      Nonconcentrated p A t j → 3*(A.card:ℤ) ≤ 4*t →
      ¬HasDenseRegularGraphMirror p A t → ¬HasDenseCubicGraph p A t →
      0 < k → k ≤ p^2+p+2 → t=(A.card:ℤ)-(p:ℤ)*(k:ℤ) → t+(p:ℤ) ≤ A.card →
      BottomMass p A t →
      k ≤ 2*(p+2) →
      PrunedPositive p A k t (budget p A.card) false →
      A.card^j ≤ L^j*p^(2*j+1)

/-- Farther than O(p) from the top in hit counts: every retained
denominator forces more than K ratio fibers of cardinal >k/2. -/
def H2 : Prop :=
  ∀ j:ℕ,0 < j→∃ L:ℕ,0 < L∧∀ (p:ℕ) [Fact p.Prime] (A:Finset (Point p)),
    Green68.MeetsLinesInAtMost 2 A → 32*p^2 ≤ A.card → 4096 ≤ p →
    ∀ (t:ℤ) (k:ℕ), Good p A t → (∀ u:ℤ,Good p A u→u ≤ t) →
      (A.card:ℤ)^2 ≤ 384*(p:ℤ)^3*t → (p:ℤ)*(A.card:ℤ) ≤ 73728*t^2 →
      Nonconcentrated p A t j → 3*(A.card:ℤ) ≤ 4*t →
      ¬HasDenseRegularGraphMirror p A t → ¬HasDenseCubicGraph p A t →
      0 < k → k ≤ p^2+p+2 → t=(A.card:ℤ)-(p:ℤ)*(k:ℤ) → t+(p:ℤ) ≤ A.card →
      BottomMass p A t →
      2*(p+2) < k →
      PrunedPositive p A k t (budget p A.card) true →
      A.card^j ≤ L^j*p^(2*j+1)

set_option maxRecDepth 10000 in
theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 j hj
  obtain ⟨L1,hL1,h1⟩:=h1 j hj
  obtain ⟨L2,hL2,h2⟩:=h2 j hj
  let C:=L1+L2+4096^2+32
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro p inst A hcap hn hp I D P R0 good t ht hmax hvar hscale hnc hhi hreg hcub hBottom
  have ht0:0 < t:=by have :=ht.1; omega
  have hn0:0 < A.card:=by
    have hp0:0 < p:=(Fact.out:Nat.Prime p).pos
    nlinarith only [hn,hp0]
  have hcap':IsCap (K:=ZMod p) A:=canonicalCap p A hcap
  obtain ⟨k,hk,he,hle,hBottom⟩:=hBottom
  have hgood:=ht.2.2
  change (p:ℤ)^3*(A.card:ℤ)^2 ≤ 64*((R p A t).card:ℤ)*t^2 at hgood
  have hcapbound:A.card^j ≤ C^j*p^(2*j+1):=by
    by_cases hsmall:p < 4096
    · have hA:A.card ≤ p^4:=by
        calc
          A.card ≤ Fintype.card (Point p):=card_le_univ _
          _=p^4:=by simp [Point,ZMod.card]
      have hp2:p^2 ≤ 4096^2:=Nat.pow_le_pow_left hsmall.le _
      have hb:A.card ≤ 4096^2*p^2:=by nlinarith only [hA,Nat.mul_le_mul_right (p^2) hp2]
      have hh:=bounded_card_power p A j (4096^2) hb
      exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [C]; omega) _))
    · have hpbig:4096 ≤ p:=by omega
      by_cases hN:A.card < 32*p^2
      · have hh:=bounded_card_power p A j 32 hN.le
        exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [C]; omega) _))
      · have hN':32*p^2 ≤ A.card:=by omega
        have hkb:=attained_bottom_bound p A hcap' k t he ht0 hBottom
        by_cases hsmallK:k ≤ 2*(p+2)
        · have hpr:=exact_pruned_positive p A hcap' hpbig hN' k t he hhi ht0 hgood false (by simp)
          have hh:=h1 p A hcap hN' hpbig t k ht hmax hvar hscale hnc hhi hreg hcub hk hkb he hle hBottom hsmallK hpr
          exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [C]; omega) _))
        · have hlargeK:2*(p+2) < k:=by omega
          have hpr:=exact_pruned_positive p A hcap' hpbig hN' k t he hhi ht0 hgood true (fun _=>hlargeK)
          have hh:=h2 p A hcap hN' hpbig t k ht hmax hvar hscale hnc hhi hreg hcub hk hkb he hle hBottom hlargeK hpr
          exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [C]; omega) _))
  obtain ⟨B,hB,hBP,hBT⟩:=high_tail_from_card_power p A t C j (by dsimp [C];omega) hj hn0 ht0 hhi hgood hcapbound
  refine ⟨B,hB,hBP,?_⟩
  intro s hs hhigh X
  exact hBT s hs

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1_H2_R1
