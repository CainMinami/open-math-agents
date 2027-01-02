import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted, joint optimized Stepanov verification). Extracted verified helpers.

-- Extracted module CubicR_Green68DualSecantGeometryCore; original source SHA256 7878a8075561ed7be60b6cfe0515499bda459129af0b1de807e2503524ad897c
section
/-! Credit @eetswa7 (AI-assisted). Rank-two secant interior
intersection geometry, excluding both endpoint rays. Exact
individual bounds used for the actual dual scalar-secant energy. -/
open Finset Submodule
open scoped Classical
namespace CubicR_Green68DualSecantGeometryCore
variable {K V:Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [FiniteDimensional K V]

/- Reuse exact prior CubicR_Green68ProjectiveSecantMoment proof with narrow imports. -/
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

end CubicR_Green68DualSecantGeometryCore
end

-- Extracted module CubicR_Green68AnchoredDirectionCapCore; original source SHA256 1aa7f050fa034f3e2721d5d31b8cfcbb9e9ad1ac14e47b90b85dfd78ae79f0b2
section
/-! Credit @eetswa7 (AI-assisted). Sharp anchored projective
direction packing for a cap contained in an affine slice of a
finite-dimensional subspace. Directly applicable to actual common
kernels of two empty-band pencil forms. -/
open Finset Submodule
open scoped Classical
namespace CubicR_Green68AnchoredDirectionCapCore
open CubicR_Green68DualSecantGeometryCore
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

end CubicR_Green68AnchoredDirectionCapCore
end

-- Extracted module CubicR_Green68MaximalBandLevelCore; original source SHA256 07db108a293d6c020c4a877a95958ed5eb19b266c5754198021642cb6c8187a8
section
/-! Credit @eetswa7 (AI-assisted). A forced exact bottom-level family
from maximality of the actual good band. No cap geometry or extra
decomposition assumed. This does not prove covariance estimates on
that family; it supplies genuinely equal-size zero sections. -/
open scoped Classical
open Finset
namespace CubicR_Green68MaximalBandLevel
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

end CubicR_Green68MaximalBandLevel
end

-- Extracted module CubicR_Green68MaximalThinBand; original source SHA256 f57f5d5affd9816a6d2bee676b3f7706fe355fa8a4857507b5b3a609f1beb719
section
/-! Credit @eetswa7 (AI-assisted). A universally forced thin
near-bottom part of the maximal band, not a hypothetical
decomposition. It supplies the required projective mass for the
aggregate covariance bridge in every scale, rather than just t ≤ p²/256. -/
open scoped Classical
open Finset
namespace CubicR_Green68MaximalThinBand
open CubicR_Green68MaximalBandLevel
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

end CubicR_Green68MaximalThinBand
end

-- Extracted module CubicR_Green68ProjectiveRayFractionalSelection; original source SHA256 8507824aa929de4100df2c746e71f10d95408e9f9498da4cbd6e7bb80bc1ae7b
section

/-! Credit @eetswa7 (AI-assisted). Exact projection of a scalar-invariant
nonzero form family onto its normalized projective representatives, and
mass-preserving equivalence of fractional selections. This is structural
bookkeeping for the Green68 positive band; it is not a cap bound. -/
namespace CubicR_Green68ProjectiveRayFractionalSelection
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

end CubicR_Green68ProjectiveRayFractionalSelection
end

-- Extracted module CubicR_Green68AffineProjectiveRepresentatives; original source SHA256 0bb568460dc9f4294272e68c53f0f4a238ed39dee7b84025fd2b6d0148f81cf0
section
/-! Credit @eetswa7 (AI-assisted). Canonical projective representatives
for the exact affine-form type, reusing the verified scalar-ray
fiber theorem. No geometry or existence premise beyond scalar
invariance of the actual family. -/
open Finset
open scoped Classical
namespace CubicR_Green68AffineProjectiveRepresentatives
open CubicR_Green68ProjectiveRayFractionalSelection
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
  (S.image encode).image CubicR_Green68ProjectiveRayFractionalSelection.repr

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
  let U:=B.image CubicR_Green68ProjectiveRayFractionalSelection.repr
  have hB:B.card=S.card:=card_image_of_injective _ encode_injective
  have hU:(rayForms S).card=U.card:=by
    change (U.image decode).card=U.card
    exact card_image_of_injective _ decode_injective
  have hf (u:Fin 5→F) (hu:u∈U):
      (B.filter fun v=>CubicR_Green68ProjectiveRayFractionalSelection.repr v=u).card=Fintype.card F-1:=
    ray_fiber_card B (vector_nonzero S h0) (vector_scale S hscale) u hu
  have hh:=card_eq_sum_card_fiberwise (f:=CubicR_Green68ProjectiveRayFractionalSelection.repr) (s:=B) (t:=U)
    (fun v hv=>mem_image_of_mem CubicR_Green68ProjectiveRayFractionalSelection.repr hv)
  calc
    _=B.card:=hB.symm
    _=∑ u∈U,(B.filter fun v=>CubicR_Green68ProjectiveRayFractionalSelection.repr v=u).card:=hh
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
  have hrepr:CubicR_Green68ProjectiveRayFractionalSelection.repr v∈S.image encode:=by
    rw [repr_eq_of_ne v hv0]
    exact vector_scale S hscale v hv _ (inv_ne_zero (pivot_ne v hv0))
  obtain ⟨h',hh',he⟩:=mem_image.mp hrepr
  have heq:decode (CubicR_Green68ProjectiveRayFractionalSelection.repr v)=h':=by rw [←he,decode_encode]
  rw [heq]
  exact hh'

theorem ray_normalized (S:Finset (Form F)) (h0:∀ h∈S,h≠0)
    (h:Form F) (hh:h∈rayForms S):CubicR_Green68ProjectiveRayFractionalSelection.repr (encode h)=encode h:=by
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
    encode k=CubicR_Green68ProjectiveRayFractionalSelection.repr (encode k):=(ray_normalized S h0 k hk).symm
    _=CubicR_Green68ProjectiveRayFractionalSelection.repr (a•encode h):=by rw [he,encode_smul]
    _=CubicR_Green68ProjectiveRayFractionalSelection.repr (encode h):=repr_smul _ hv0 _ ha
    _=encode h:=ray_normalized S h0 h hh

end CubicR_Green68AffineProjectiveRepresentatives
end

-- Extracted module CubicR_Green68MaximalActualThinBand; original source SHA256 458567e74adb434624be5c651e4925ba24d7e3748e5b657d9c9b36553cab22ac
section
/-! Credit @eetswa7 (AI-assisted). Exact R3.H2/H4 positive band with the
same score, good mass, and maximality conditions; written independently
of the large prior parent mirror to keep the Lean dependency narrow.
All scales yield sufficiently many distinct projective rays from a
forced near-bottom interval of width ceil(256t/p). -/
open scoped Classical
open Finset
namespace CubicR_Green68MaximalActualThinBand
open CubicR_Green68MaximalBandLevel CubicR_Green68MaximalThinBand
open CubicR_Green68AffineProjectiveRepresentatives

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

end CubicR_Green68MaximalActualThinBand
end

-- Extracted module TriangularCubicPair; original source SHA256 3a2c3b65aec2a6c181ff5078bb5cf3322ddfd6e143eee6daf1fcd02ddffdcfe4
section
/-! Credit @eetswa7 (AI-assisted). Triangular cubic reference graph and
exact ≤ 4 intersection for generic primal incidence curves. -/
open Finset
open scoped Classical
namespace CubicR_Green68TriangularCubicPair
open CubicR_Green68MaximalActualThinBand CubicR_Green68AnchoredDirectionCapCore
open Polynomial
variable (p:ℕ) [Fact p.Prime]
private abbrev K:=ZMod p
private abbrev Base:=K p×K p

private def normal (ab:Base p):FormP p:=(![ab.1,ab.1^2,ab.2,ab.2^2+ab.1^3],1)
private def incidence (x:Point p) (ab:Base p):K p:=
  x 3*(ab.2^2+ab.1^3)+x 1*ab.1^2+x 0*ab.1+x 2*ab.2+1
private noncomputable def roots (x:Point p):Finset (Base p):=univ.filter fun ab=>incidence p x ab=0

theorem eval_normal (x:Point p) (ab:Base p):
    (∑ i:Fin 4,(normal p ab).1 i*x i)+(normal p ab).2=incidence p x ab:=by
  simp [normal,incidence,Fin.sum_univ_succ]
  ring

theorem normal_injective:Function.Injective (normal p):=by
  intro a b h
  exact Prod.ext (congrFun (congrArg Prod.fst h) (0:Fin 4)) (congrFun (congrArg Prod.fst h) (2:Fin 4))

theorem normal_cap (S:Finset (Base p)):IsCap (K:=K p) (S.image (normal p)):=by
  classical
  intro x hx y hy hxy r hr hr1 hz
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
  obtain ⟨c,hc,he⟩:=mem_image.mp hz
  have e0:=congrFun (congrArg Prod.fst he) (0:Fin 4)
  have e1:=congrFun (congrArg Prod.fst he) (1:Fin 4)
  have e2:=congrFun (congrArg Prod.fst he) (2:Fin 4)
  have e3:=congrFun (congrArg Prod.fst he) (3:Fin 4)
  change c.1=(1-r)*a.1+r*b.1 at e0
  change c.1^2=(1-r)*a.1^2+r*b.1^2 at e1
  change c.2=(1-r)*a.2+r*b.2 at e2
  change c.2^2+c.1^3=(1-r)*(a.2^2+a.1^3)+r*(b.2^2+b.1^3) at e3
  rw [e0] at e1
  have hA:r*(1-r)*(a.1-b.1)^2=0:=by linear_combination -e1
  have hr':r*(1-r)≠0:=mul_ne_zero hr (sub_ne_zero.mpr hr1.symm)
  have ha1:a.1=b.1:=sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hA).resolve_left hr'))
  rw [ha1] at e0
  have hc1:c.1=b.1:=by linear_combination e0
  rw [ha1,hc1,e2] at e3
  have hB:r*(1-r)*(a.2-b.2)^2=0:=by linear_combination -e3
  have ha2:a.2=b.2:=sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hB).resolve_left hr'))
  exact hxy (congrArg (normal p) (Prod.ext ha1 ha2))

private noncomputable def quad (a b c:K p):Polynomial (K p):=C a*X^2+C b*X+C c

theorem quad_degree (a b c:K p):(quad p a b c).natDegree ≤ 2:=by
  unfold quad
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le <;> exact (natDegree_mul_le).trans (by simp)
  · simp

theorem quad_nonzero (a b c:K p) (h: a≠0∨b≠0∨c≠0):quad p a b c≠0:=by
  intro he
  have h0:=congrArg (fun P:Polynomial (K p)=>P.coeff 0) he
  have h1:=congrArg (fun P:Polynomial (K p)=>P.coeff 1) he
  have h2:=congrArg (fun P:Polynomial (K p)=>P.coeff 2) he
  simp [quad,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h0 h1 h2
  tauto

private noncomputable def cubicSub (A B C' D:K p) (P:Polynomial (K p)):Polynomial (K p):=
  P^2+C C'*P+X^3+quad p A B D

theorem cubicSub_degree (A B C' D:K p) (P:Polynomial (K p)) (hP:P.natDegree ≤ 2):
    (cubicSub p A B C' D P).natDegree ≤ 4:=by
  unfold cubicSub
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_pow_le_of_le 2 hP).trans (by omega)
      · exact (natDegree_mul_le).trans (by simpa using hP.trans (by omega:2 ≤ 4))
    · simp
  · exact (quad_degree p A B D).trans (by omega)

theorem cubicSub_nonzero (A B C' D:K p) (P:Polynomial (K p)) (hP:P.natDegree ≤ 2):
    cubicSub p A B C' D P≠0:=by
  classical
  by_cases h:P.natDegree=2
  · have hP0:P≠0:=by intro he; simp [he] at h
    have h4:(P^2).natDegree=4:=by rw [natDegree_pow,h]
    have hRest:(C C'*P+X^3+quad p A B D).natDegree ≤ 3:=by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · exact natDegree_mul_le.trans (by simpa using hP.trans (by omega:2 ≤ 3))
        · simp
      · exact (quad_degree p A B D).trans (by omega)
    have he:cubicSub p A B C' D P=P^2+(C C'*P+X^3+quad p A B D):=by unfold cubicSub; ring
    have hd:(cubicSub p A B C' D P).natDegree=4:=by
      rw [he,natDegree_add_eq_left_of_natDegree_lt (by omega),h4]
    intro hzero
    simp [hzero] at hd
  · have hp:P.natDegree ≤ 1:=by omega
    have hRest:(P^2+C C'*P+quad p A B D).natDegree ≤ 2:=by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · exact (natDegree_pow_le_of_le 2 hp).trans (by omega)
        · exact natDegree_mul_le.trans (by simpa using hp.trans (by omega:1 ≤ 2))
      · exact quad_degree p A B D
    have he:cubicSub p A B C' D P=X^3+(P^2+C C'*P+quad p A B D):=by unfold cubicSub; ring
    have hd:(cubicSub p A B C' D P).natDegree=3:=by
      rw [he,natDegree_add_eq_left_of_natDegree_lt (by simpa using hRest.trans_lt (by decide:2 < 3))]
      simp
    intro hzero
    simp [hzero] at hd

theorem root_graph_bound (S:Finset (Base p)) (P Q:Polynomial (K p)) (hQ:Q≠0)
    (hS:∀ z∈S,z.2=P.eval z.1∧Q.eval z.1=0):S.card ≤ Q.natDegree:=by
  classical
  have hinj:Set.InjOn Prod.fst (S:Set (Base p)):=by
    intro a ha b hb he
    exact Prod.ext he (by rw [(hS a ha).1,(hS b hb).1,he])
  have hsub:S.image Prod.fst⊆Q.roots.toFinset:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (hS x hx).2)
  rw [←card_image_of_injOn hinj]
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

theorem quadratic_fibre_bound (A B C':K p) (S:Finset (Base p)) (a:K p)
    (hS:∀ z∈S,z.1=a∧z.2^2+B*z.2+C'=0):
    S.card ≤ 2:=by
  classical
  have hinj:Set.InjOn Prod.snd (S:Set (Base p)):=by
    intro x hx y hy he
    exact Prod.ext ((hS x hx).1.trans (hS y hy).1.symm) he
  let Q:=quad p 1 B C'
  have hQ:Q≠0:=quad_nonzero p _ _ _ (Or.inl one_ne_zero)
  have hsub:S.image Prod.snd⊆Q.roots.toFinset:=by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=mem_image.mp ha
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hQ).mpr
    simpa [Q,quad] using (hS z hz).2
  rw [←card_image_of_injOn hinj]
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (quad_degree p _ _ _)))

private def normA (x:Point p):K p:=x 1/x 3
private def normB (x:Point p):K p:=x 0/x 3
private def normC (x:Point p):K p:=x 2/x 3
private def normD (x:Point p):K p:=1/x 3

theorem norm_cubic (x:Point p) (hx:x 3≠0) (ab:Base p) (h:incidence p x ab=0):
    ab.2^2+ab.1^3+normA p x*ab.1^2+normB p x*ab.1+normC p x*ab.2+normD p x=0:=by
  unfold normA normB normC normD incidence at *
  field_simp [hx]
  linear_combination h

theorem norm_injective (x y:Point p) (hx:x 3≠0) (hy:y 3≠0)
    (hA:normA p x=normA p y) (hB:normB p x=normB p y)
    (hC:normC p x=normC p y) (hD:normD p x=normD p y):x=y:=by
  have h3:x 3=y 3:=by
    unfold normD at hD
    simpa only [one_div,inv_inj] using hD
  unfold normA at hA
  unfold normB at hB
  unfold normC at hC
  rw [←h3] at hA hB hC
  have h0: x 0=y 0:=(div_left_inj' hx).mp hB
  have h1: x 1=y 1:=(div_left_inj' hx).mp hA
  have h2: x 2=y 2:=(div_left_inj' hx).mp hC
  funext i
  fin_cases i <;> assumption

private noncomputable def para (x:Point p):Polynomial (K p):=quad p (-(x 1)/(x 2)) (-(x 0)/(x 2)) (-1/(x 2))

theorem para_degree (x:Point p):(para p x).natDegree ≤ 2:=quad_degree p _ _ _

theorem para_eval (x:Point p) (hz:x 3=0) (hw:x 2≠0) (ab:Base p) (h:incidence p x ab=0):
    ab.2=(para p x).eval ab.1 := by
  unfold para quad incidence at *
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  rw [hz] at h
  field_simp [hw]
  linear_combination h

theorem para_injective (x y:Point p) (xz:x 3=0) (yz:y 3=0) (xw:x 2≠0) (yw:y 2≠0)
    (h:para p x=para p y):x=y:=by
  have e0:=congrArg (fun P:Polynomial (K p)=>P.coeff 0) h
  have e1:=congrArg (fun P:Polynomial (K p)=>P.coeff 1) h
  have e2:=congrArg (fun P:Polynomial (K p)=>P.coeff 2) h
  simp [para,quad,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at e0 e1 e2
  have h2:x 2=y 2:=by
    simpa only [neg_div,one_div,neg_inj,inv_inj] using e0
  rw [←h2] at e1 e2
  have h0:x 0=y 0:=neg_inj.mp ((div_left_inj' xw).mp e1)
  have h1:x 1=y 1:=neg_inj.mp ((div_left_inj' xw).mp e2)
  funext i
  fin_cases i <;> first | assumption | exact xz.trans yz.symm

theorem roots_pair_para (x y:Point p) (xz:x 3=0) (yz:y 3=0) (xw:x 2≠0) (yw:y 2≠0)
    (hne:x≠y):((roots p x)∩(roots p y)).card ≤ 4:=by
  classical
  let P:=para p x
  let Q:=P-para p y
  have hQ:Q≠0:=by
    intro e
    exact hne (para_injective p x y xz yz xw yw (sub_eq_zero.mp e))
  have hdeg:Q.natDegree ≤ 2:=(natDegree_sub_le _ _).trans (max_le (para_degree p x) (para_degree p y))
  have h:=root_graph_bound p ((roots p x)∩(roots p y)) P Q hQ (by
    intro z hz
    have hx:incidence p x z=0:=(mem_filter.mp (mem_inter.mp hz).1).2
    have hy:incidence p y z=0:=(mem_filter.mp (mem_inter.mp hz).2).2
    have h1:=para_eval p x xz xw z hx
    have h2:=para_eval p y yz yw z hy
    exact ⟨h1,by change (P-para p y).eval z.1=0; simp [P,←h1,←h2]⟩)
  omega

theorem roots_pair_mixed (x y:Point p) (xz:x 3=0) (xw:x 2≠0) (yz:y 3≠0):
    ((roots p x)∩(roots p y)).card ≤ 4:=by
  classical
  let P:=para p x
  let Q:=cubicSub p (normA p y) (normB p y) (normC p y) (normD p y) P
  have hQ:Q≠0:=cubicSub_nonzero p _ _ _ _ _ (para_degree p x)
  have hdeg:Q.natDegree ≤ 4:=cubicSub_degree p _ _ _ _ _ (para_degree p x)
  have h:=root_graph_bound p ((roots p x)∩(roots p y)) P Q hQ (by
    intro z hz
    have hx:incidence p x z=0:=(mem_filter.mp (mem_inter.mp hz).1).2
    have hy:incidence p y z=0:=(mem_filter.mp (mem_inter.mp hz).2).2
    have h1:=para_eval p x xz xw z hx
    have h2:=norm_cubic p y yz z hy
    refine ⟨h1,?_⟩
    simp [Q,cubicSub,P,quad,←h1,eval_add,eval_mul,eval_pow,eval_X]
    linear_combination h2)
  exact h.trans hdeg

theorem roots_pair_cubic (x y:Point p) (xz:x 3≠0) (yz:y 3≠0) (hne:x≠y):
    ((roots p x)∩(roots p y)).card ≤ 4:=by
  classical
  let A:=normA p x-normA p y
  let B:=normB p x-normB p y
  let C':=normC p x-normC p y
  let D:=normD p x-normD p y
  let S:=roots p x∩roots p y
  have hrel (z:Base p) (hz:z∈S):A*z.1^2+B*z.1+C'*z.2+D=0:=by
    have hx:incidence p x z=0:=(mem_filter.mp (mem_inter.mp hz).1).2
    have hy:incidence p y z=0:=(mem_filter.mp (mem_inter.mp hz).2).2
    have h1:=norm_cubic p x xz z hx
    have h2:=norm_cubic p y yz z hy
    unfold A B C' D
    linear_combination h1-h2
  by_cases hc:C'=0
  · let Q:=quad p A B D
    have hQ:Q≠0:=by
      apply quad_nonzero
      by_contra! h
      exact hne (norm_injective p x y xz yz (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1)
        (sub_eq_zero.mp hc) (sub_eq_zero.mp h.2.2))
    have hsubset:S.image Prod.fst⊆Q.roots.toFinset:=by
      intro a ha
      obtain ⟨z,hz,rfl⟩:=mem_image.mp ha
      have he:=hrel z hz
      rw [hc,zero_mul,add_zero] at he
      exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (by simpa [Q,quad] using he))
    have hcard:(S.image Prod.fst).card ≤ 2:=(card_le_card hsubset).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (quad_degree p A B D)))
    have hsum:S.card=∑ a∈S.image Prod.fst,(S.filter fun z=>z.1=a).card:=
      card_eq_sum_card_fiberwise (s:=S) (t:=S.image Prod.fst) (f:=Prod.fst)
        (fun z hz=>mem_image_of_mem _ hz)
    have hf (a:K p) (_:a∈S.image Prod.fst):(S.filter fun z=>z.1=a).card ≤ 2:=by
      apply quadratic_fibre_bound p 0 (normC p x) (a^3+normA p x*a^2+normB p x*a+normD p x) _ a
      intro z hz
      have hza: z.1=a:=(mem_filter.mp hz).2
      have hx:incidence p x z=0:=(mem_filter.mp (mem_inter.mp (mem_filter.mp hz).1).1).2
      have e:=norm_cubic p x xz z hx
      rw [hza] at e
      exact ⟨hza,by linear_combination e⟩
    have h:=sum_le_sum hf
    rw [hsum]
    simp at h
    omega
  · let P:=quad p (-A/C') (-B/C') (-D/C')
    have hp:P.natDegree ≤ 2:=quad_degree p _ _ _
    let Q:=cubicSub p (normA p x) (normB p x) (normC p x) (normD p x) P
    have hQ:Q≠0:=cubicSub_nonzero p _ _ _ _ _ hp
    have hdeg:Q.natDegree ≤ 4:=cubicSub_degree p _ _ _ _ _ hp
    have hh:=root_graph_bound p S P Q hQ (by
      intro z hz
      have he:=hrel z hz
      have h1:z.2=P.eval z.1:=by
        simp [P,quad]
        field_simp [hc]
        linear_combination he
      have hx:incidence p x z=0:=(mem_filter.mp (mem_inter.mp hz).1).2
      have h2:=norm_cubic p x xz z hx
      refine ⟨h1,?_⟩
      simp [Q,cubicSub,quad,←h1]
      linear_combination h2)
    exact hh.trans hdeg

theorem roots_pair (x y:Point p) (hx:x 3≠0∨x 2≠0) (hy:y 3≠0∨y 2≠0) (hne:x≠y):
    ((roots p x)∩(roots p y)).card ≤ 4:=by
  by_cases xz:x 3=0 <;> by_cases yz:y 3=0
  · exact roots_pair_para p x y xz yz (hx.resolve_left (not_ne_iff.mpr xz)) (hy.resolve_left (not_ne_iff.mpr yz)) hne
  · exact roots_pair_mixed p x y xz (hx.resolve_left (not_ne_iff.mpr xz)) yz
  · rw [inter_comm]
    exact roots_pair_mixed p y x yz (hy.resolve_left (not_ne_iff.mpr yz)) xz
  · exact roots_pair_cubic p x y xz yz hne

end CubicR_Green68TriangularCubicPair
end

-- Extracted module CubicR_Green68StepanovTwistLower; original source SHA256 d93671fce124b307508d21cf9016cbd6afc3726932629e34e998f7683a1f60f5
section

/-! Credit @eetswa7 (AI assisted, nearfull_fibre_count).
The upper bound on nonzero square labels of every squarefree
polynomial of degree 1–4 implies a lower point bound by twisting
with a nonsquare. No assumption on the leading coefficient. -/
namespace CubicR_Green68StepanovTwistLower
open Finset Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def curve (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => z.2^2 = f.eval z.1

private noncomputable def squareLabels (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun t => f.eval t ≠ 0 ∧ IsSquare (f.eval t)
private noncomputable def nonsquareLabels (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun t => f.eval t ≠ 0 ∧ ¬ IsSquare (f.eval t)
private noncomputable def zeroLabels (f : Polynomial (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun t => f.eval t = 0

lemma labels_partition (f : Polynomial (ZMod p)) :
    (squareLabels f).card + (nonsquareLabels f).card + (zeroLabels f).card = p := by
  classical
  let N := (univ : Finset (ZMod p)).filter fun t => f.eval t ≠ 0
  have h1 : squareLabels f ∪ nonsquareLabels f = N := by
    ext t
    simp only [squareLabels,nonsquareLabels,N,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have h2 : Disjoint (squareLabels f) (nonsquareLabels f) := by
    apply disjoint_left.mpr
    intro t ht ht'
    exact (mem_filter.mp ht').2.2 (mem_filter.mp ht).2.2
  have h3 : N ∪ zeroLabels f = univ := by
    ext t
    simp only [N,zeroLabels,mem_union,mem_filter,mem_univ,true_and,iff_true]
    tauto
  have h4 : Disjoint N (zeroLabels f) := by
    apply disjoint_left.mpr
    intro t ht ht'
    exact (mem_filter.mp ht).2 (mem_filter.mp ht').2
  rw [←card_union_of_disjoint h2,h1,←card_union_of_disjoint h4,h3,card_univ,ZMod.card]

lemma zeroLabels_le_degree (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    (zeroLabels f).card ≤ f.natDegree := by
  classical
  have hs : zeroLabels f ⊆ f.roots.toFinset := by
    intro t ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr ((mem_filter.mp ht).2))
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))

lemma twist_nonsquares (f : Polynomial (ZMod p)) (a : ZMod p) (ha : ¬ IsSquare a) :
    squareLabels (C a * f) = nonsquareLabels f := by
  classical
  have ha0 : a ≠ 0 := by
    intro he
    apply ha
    rw [he]
    exact ⟨0,by simp⟩
  ext t
  simp only [squareLabels,nonsquareLabels,mem_filter, mem_univ,true_and,eval_mul,eval_C]
  by_cases hx : f.eval t = 0
  · simp [hx]
  have hax : a * f.eval t ≠ 0 := mul_ne_zero ha0 hx
  simp [ha0,hx]
  by_cases hsq : IsSquare (f.eval t)
  · simp only [hsq,not_true,iff_false]
    apply quadraticChar_neg_one_iff_not_isSquare.mp
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      (quadraticChar_one_iff_isSquare hx).mpr hsq,mul_one]
  · simp only [hsq,not_false_eq_true,iff_true]
    apply (quadraticChar_one_iff_isSquare hax).mp
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
    norm_num

lemma twist_natDegree (f : Polynomial (ZMod p)) (a : ZMod p) (ha : a ≠ 0) :
    (C a * f).natDegree = f.natDegree := by
  exact natDegree_C_mul ha

lemma twist_squarefree (f : Polynomial (ZMod p)) (a : ZMod p) (ha : a ≠ 0)
    (hsf : Squarefree f) : Squarefree (C a * f) := by
  intro d hd
  apply hsf d
  obtain ⟨q,hq⟩ := hd
  refine ⟨C a⁻¹ * q,?_⟩
  calc
    f = C a⁻¹ * (C a * f) := by rw [←mul_assoc,←C_mul,inv_mul_cancel₀ ha,C_1,one_mul]
    _ = _ := by rw [hq]; ring

lemma two_mul_squareLabels_le_curve (f : Polynomial (ZMod p))
    (h2 : (2 : ZMod p) ≠ 0) :
    2 * (squareLabels f).card ≤ (curve p f).card := by
  classical
  let S := squareLabels f
  let B := curve p f
  have hcount : ∀ t ∈ S, 2 ≤ (B.filter fun z => z.1=t).card := by
    intro t ht
    obtain ⟨ht0,htsq⟩ := (mem_filter.mp ht).2
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp htsq
    have hr0 : r ≠ 0 := by intro h; apply ht0; rw [hr,h]; simp
    have hne : (t,r) ≠ (t,-r) := by
      intro h
      have he : r = -r := congrArg Prod.snd h
      have hz : (2 : ZMod p) * r = 0 := by linear_combination he
      exact (mul_ne_zero h2 hr0) hz
    let pair : Finset (ZMod p × ZMod p) := {(t,r),(t,-r)}
    have hcard : pair.card=2:=by simp [pair,hne]
    have hsub : pair ⊆ B.filter fun z=>z.1=t := by
      intro z hz
      simp only [pair,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> simp [B,curve,hr]
    rw [←hcard]
    exact card_le_card hsub
  change 2*S.card ≤ B.card
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    2*S.card = ∑ t ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ S, (B.filter fun z=>z.1=t).card := sum_le_sum hcount
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

private def UpperBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ f : Polynomial (ZMod p), 0 < f.natDegree → f.natDegree ≤ 4 → Squarefree f →
    13*(squareLabels f).card ≤ 9*p+109

theorem nonsquare_upper (hp : 230 ≤ p) (hupper : UpperBound p)
    (f : Polynomial (ZMod p)) (hdeg : 0 < f.natDegree) (hdeg4 : f.natDegree ≤ 4)
    (hsf : Squarefree f) :
    13*(nonsquareLabels f).card ≤ 9*p+109 := by
  have hK : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a,ha⟩:=FiniteField.exists_nonsquare hK
  have ha0 : a ≠ 0 := by
    intro h
    apply ha
    rw [h]
    exact ⟨0,by simp⟩
  have hdt := twist_natDegree f a ha0
  have h := hupper (C a*f) (by rwa [hdt]) (by rwa [hdt]) (twist_squarefree f a ha0 hsf)
  rw [twist_nonsquares f a ha] at h
  exact h

theorem curve_card_lower (hp : 230 ≤ p) (hupper : UpperBound p)
    (f : Polynomial (ZMod p)) (hdeg : 0 < f.natDegree) (hdeg4 : f.natDegree ≤ 4)
    (hsf : Squarefree f) :
    p ≤ 2*(curve p f).card := by
  have hf : f ≠ 0 := by intro h; simp [h] at hdeg
  have hzero := (zeroLabels_le_degree f hf).trans hdeg4
  have hpart := labels_partition f
  have hnon := nonsquare_upper hp hupper f hdeg hdeg4 hsf
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hcount := two_mul_squareLabels_le_curve f htwo
  omega

end CubicR_Green68StepanovTwistLower

end

-- Extracted module TriangularCubicCounts; original source SHA256 66c9bc877ec3f263b448c9244be419b384125bb5c6e1c0c72427b37446e47a61
section

/-! Credit @eetswa7 (AI-assisted). Exact curve normalization and
cardinality-preserving generic reference incidence counts. -/
open Finset Polynomial
open scoped Classical
namespace CubicR_Green68TriangularCubicCounts
open CubicR_Green68TriangularCubicPair CubicR_Green68MaximalActualThinBand CubicR_Green68StepanovTwistLower
variable (p:ℕ) [Fact p.Prime]

private noncomputable def discriminant (x:Point p):Polynomial (K p):=
  C (-4*(x 3)^2)*X^3 + quad p (-4*x 3*x 1) (-4*x 3*x 0) ((x 2)^2-4*x 3)

theorem discriminant_degree (h2:(2:K p)≠0) (x:Point p) (hz:x 3≠0):
    (discriminant p x).natDegree=3:=by
  have h4:(4:K p)≠0:=by rw [show (4:K p)=2*2 by ring]; exact mul_ne_zero h2 h2
  have hc:-4*(x 3)^2≠0:=mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 2 hz)
  have hlead:(C (-4*(x 3)^2)*X^3:Polynomial (K p)).natDegree=3:=by rw [natDegree_C_mul hc,natDegree_X_pow]
  unfold discriminant
  rw [natDegree_add_eq_left_of_natDegree_lt ((quad_degree p _ _ _).trans_lt (by rw [hlead]; decide)),hlead]

theorem disc_eval (x:Point p) (a b:K p):
    (2*x 3*b+x 2)^2-(discriminant p x).eval a=4*x 3*incidence p x (a,b):=by
  simp [discriminant,quad,incidence]
  ring

theorem cubic_card_eq (h2:(2:K p)≠0) (x:Point p) (hz:x 3≠0):
    (roots p x).card=(curve p (discriminant p x)).card:=by
  classical
  let f:Base p→Base p:=fun ab=>(ab.1,2*x 3*ab.2+x 2)
  have hf:Function.Injective f:=by
    intro a b h
    have h0:=congrArg (fun z:Base p=>z.1) h
    change a.1=b.1 at h0
    have h1:2*x 3*a.2+x 2=2*x 3*b.2+x 2:=congrArg Prod.snd h
    exact Prod.ext h0 (mul_left_cancel₀ (mul_ne_zero h2 hz) (add_right_cancel h1))
  have he:(roots p x).image f=curve p (discriminant p x):=by
    ext z
    constructor
    · intro hz
      obtain ⟨ab,hab,rfl⟩:=mem_image.mp hz
      have hh:incidence p x ab=0:=(mem_filter.mp hab).2
      have h:=disc_eval p x ab.1 ab.2
      exact mem_filter.mpr ⟨mem_univ _,by change (2*x 3*ab.2+x 2)^2=(discriminant p x).eval ab.1; linear_combination h+4*x 3*hh⟩
    · intro hzz
      let b:K p:=(z.2-x 2)/(2*x 3)
      have hb:2*x 3*b+x 2=z.2:=by unfold b; field_simp [hz,h2]; ring
      have heval:z.2^2=(discriminant p x).eval z.1:=(mem_filter.mp hzz).2
      have eq:=disc_eval p x z.1 b
      rw [hb,heval,sub_self] at eq
      have h4:(4:K p)≠0:=by rw [show (4:K p)=2*2 by ring]; exact mul_ne_zero h2 h2
      have hzero:incidence p x (z.1,b)=0:=(mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero h4 hz)
      exact mem_image.mpr ⟨(z.1,b),mem_filter.mpr ⟨mem_univ _,hzero⟩,Prod.ext rfl hb⟩
  rw [←he,card_image_of_injective _ hf]

theorem para_card (x:Point p) (hz:x 3=0) (hw:x 2≠0):
    (roots p x).card=p:=by
  classical
  let f:K p→Base p:=fun a=>(a,(para p x).eval a)
  have hi:Function.Injective f:=fun _ _ h=>congrArg Prod.fst h
  have he:roots p x=univ.image f:=by
    ext z
    constructor
    · intro h
      have hh:incidence p x z=0:=(mem_filter.mp h).2
      exact mem_image.mpr ⟨z.1,mem_univ _,Prod.ext rfl (para_eval p x hz hw z hh).symm⟩
    · intro h
      obtain ⟨a,ha,rfl⟩:=mem_image.mp h
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp [f,para,quad,incidence,hz]
      field_simp [hw]
      ring
  rw [he,card_image_of_injective _ hi,card_univ,ZMod.card]

theorem generic_lower (h2:(2:K p)≠0)
    (hcurve:∀ f:Polynomial (K p),f.natDegree=3→5*p ≤ 6*(curve p f).card)
    (x:Point p) (hx:x 3≠0∨x 2≠0):
    5*p ≤ 6*(roots p x).card:=by
  rcases hx with hz|hw
  · rw [cubic_card_eq p h2 x hz]
    exact hcurve _ (discriminant_degree p h2 x hz)
  · by_cases hz:x 3=0
    · rw [para_card p x hz hw]; omega
    · rw [cubic_card_eq p h2 x hz]
      exact hcurve _ (discriminant_degree p h2 x hz)

theorem generic_upper (x:Point p) (hx:x 3≠0∨x 2≠0):
    (roots p x).card ≤ 2*p:=by
  classical
  by_cases hz:x 3=0
  · rw [para_card p x hz (hx.resolve_left (by simpa using hz))]
    omega
  · have hsum:(roots p x).card=∑ a:K p,((roots p x).filter fun ab=>ab.1=a).card:=
      card_eq_sum_card_fiberwise (s:=roots p x) (t:=univ) (f:=Prod.fst) (fun z _=>mem_univ _)
    have hf (a:K p) (_:a∈(univ:Finset (K p))):((roots p x).filter fun ab=>ab.1=a).card ≤ 2:=by
      apply quadratic_fibre_bound p 0 (normC p x) (a^3+normA p x*a^2+normB p x*a+normD p x) _ a
      intro z hz'
      have hza:z.1=a:=(mem_filter.mp hz').2
      have hval:incidence p x z=0:=(mem_filter.mp (mem_filter.mp hz').1).2
      have he:=norm_cubic p x hz z hval
      rw [hza] at he
      exact ⟨hza,by linear_combination he⟩
    rw [hsum]
    exact (sum_le_sum hf).trans (by simp [ZMod.card,Nat.mul_comm])

end CubicR_Green68TriangularCubicCounts
end

-- Extracted module CubicR_Green68BoundedOverlapIncidence; original source SHA256 64e94c1a9d18712403b3dfc3198aa032eb2a3a359f9b94813d3525461da40f97
section

/-! Bounded-overlap incidence estimate for the moderate-deficit quadratic pair approach.
Credit @eetswa7. The estimate is a combinatorial Cauchy–Schwarz consequence. -/

namespace CubicR_Green68BoundedOverlapIncidence
open Finset
variable {X I : Type*} [DecidableEq X] [DecidableEq I]

private def hitCount (T : Finset I) (A : I→Finset X) (x : X) : ℕ :=
    (T.filter fun i=>x∈A i).card

lemma hitCount_eq_sum (T : Finset I) (A : I→Finset X) (x : X) :
    hitCount T A x = ∑ i∈T,if x∈A i then 1 else 0 := by
  simp [hitCount, sum_filter]

lemma sum_hitCount (T : Finset I) (U : Finset X) (A : I→Finset X)
    (hA : ∀ i∈T,A i⊆U) :
    ∑ x∈U,hitCount T A x=∑ i∈T,(A i).card := by
  simp_rw [hitCount_eq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←sum_filter]
  have hh : U.filter (fun x=>x∈A i)=A i := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hA i hi h,h⟩⟩
  simp [hh]

lemma sum_hitCount_sq (T : Finset I) (U : Finset X) (A : I→Finset X)
    (hA : ∀ i∈T,A i⊆U) :
    ∑ x∈U,(hitCount T A x)^2=∑ i∈T,∑ j∈T,(A i∩A j).card := by
  simp_rw [hitCount_eq_sum,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have he (x : X) : (if x∈A i then 1 else 0)*(if x∈A j then 1 else 0) =
      if x∈A i∩A j then 1 else 0 := by
    by_cases hxi:x∈A i <;> by_cases hxj:x∈A j <;> simp [hxi,hxj]
  simp_rw [he]
  rw [←sum_filter]
  have hh : U.filter (fun x=>x∈A i∩A j)=A i∩A j := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hA i hi (mem_inter.mp h).1,h⟩⟩
  rw [sum_const,nsmul_eq_mul,mul_one,hh]
  norm_cast

theorem incidence_overlap_bound (T : Finset I) (U : Finset X) (A : I→Finset X)
    (hA : ∀ i∈T,A i⊆U)
    (hoverlap : ∀ i∈T,∀ j∈T,i≠j → (A i∩A j).card ≤ 2) :
    (∑ i∈T,(A i).card)^2 ≤ U.card*((∑ i∈T,(A i).card)+2*T.card^2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun _ : X => (1:ℕ)) (hitCount T A)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  rw [sum_hitCount T U A hA,sum_hitCount_sq T U A hA] at hcs
  have hh : (∑ i∈T,∑ j∈T,(A i∩A j).card) ≤ (∑ i∈T,(A i).card)+2*T.card^2 := by
    calc
      _ ≤ ∑ i∈T,((A i).card+2*T.card) := by
        apply sum_le_sum
        intro i hi
        rw [←sum_erase_add _ _ hi,inter_self]
        have h : (∑ j∈T.erase i,(A i∩A j).card) ≤ ∑ _j∈T.erase i,2 :=
          sum_le_sum fun j hj=>hoverlap i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
        have h' : (∑ j∈T.erase i,2) ≤ 2*T.card := by
          simp [card_erase_of_mem hi]
          omega
        omega
      _ = _ := by simp [sum_add_distrib,pow_two,mul_assoc,mul_comm,mul_left_comm]
  exact hcs.trans (Nat.mul_le_mul_left _ hh)

/-- If each set has at least half of q−1 points and at most 2q points,
and the missing-point ground set has m ≤ (q−1)²/16 points, bounded overlap
forces (q−1)² n ≤ 16mq. -/
theorem moderate_deficit_incidence_bound (T : Finset I) (U : Finset X)
    (A : I→Finset X) (q : ℕ)
    (hA : ∀ i∈T,A i⊆U)
    (hoverlap : ∀ i∈T,∀ j∈T,i≠j → (A i∩A j).card ≤ 2)
    (hlo : ∀ i∈T,q-1 ≤ 2*(A i).card)
    (hhi : ∀ i∈T,(A i).card ≤ 2*q)
    (hm : 16*U.card ≤ (q-1)^2) :
    (q-1)^2*T.card ≤ 16*U.card*q := by
  let n:=T.card
  let m:=U.card
  let e:=∑ i∈T,(A i).card
  have h1 : (q-1)*n ≤ 2*e := by
    calc
      _ = ∑ _i∈T,(q-1) := by simp [n,mul_comm]
      _ ≤ ∑ i∈T,2*(A i).card := sum_le_sum hlo
      _ = _ := by rw [mul_sum]
  have h2 : e ≤ 2*q*n := by
    have h:=sum_le_sum (s:=T) (f:=fun i=>(A i).card) (g:=fun _=>2*q) hhi
    simpa [e,n,mul_assoc,mul_comm,mul_left_comm] using h
  have h3 : e^2 ≤ m*(e+2*n^2) := incidence_overlap_bound T U A hA hoverlap
  have h4 : ((q-1)*n)^2 ≤ (2*e)^2 := Nat.pow_le_pow_left h1 2
  have h5 : (2*e)^2 ≤ 4*(m*(e+2*n^2)) := by
    calc
      _ = 4*e^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 h3
  have h6 : 4*(m*(e+2*n^2)) ≤ 4*(m*(2*q*n+2*n^2)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m (Nat.add_le_add_right h2 _))
  have h7 := h4.trans (h5.trans h6)
  have h8 : 16*m*n^2 ≤ (q-1)^2*n^2 := Nat.mul_le_mul_right _ hm
  have h9 : (q-1)^2*n^2 ≤ 16*m*q*n := by
    nlinarith only [h7,h8]
  by_cases hn : n=0
  · simp [n,show T.card=0 from hn]
  · have hc : ((q-1)^2*n)*n ≤ (16*m*q)*n := by
      simpa [pow_two,mul_assoc] using h9
    exact Nat.le_of_mul_le_mul_right hc (Nat.pos_of_ne_zero hn)

end CubicR_Green68BoundedOverlapIncidence
end

-- Extracted module TriangularCubicPacking; original source SHA256 96e00f7a3b40f3fb1eb5cc79a8fe612add1a8d437abd9eb00cada63e6743ed27
section

/-! Credit @eetswa7 (AI-assisted). Robust constant-density incidence
packing for cubic graph, using actual pair overlap ≤ 4. -/
open Finset
open scoped Classical
namespace CubicR_Green68TriangularCubicPacking
open CubicR_Green68TriangularCubicPair CubicR_Green68TriangularCubicCounts CubicR_Green68MaximalActualThinBand
open CubicR_Green68BoundedOverlapIncidence
variable (p:ℕ) [Fact p.Prime]

private noncomputable def outside (U:Finset (Base p)) (x:Point p):Finset (Base p):=roots p x\U
private noncomputable def inside (U:Finset (Base p)) (x:Point p):ℕ:=(roots p x∩U).card
private noncomputable def hitMass (A:Finset (Point p)) (U:Finset (Base p)):ℕ:=∑ a∈U,hits p A (normal p a)

theorem hitMass_double (A:Finset (Point p)) (U:Finset (Base p)):
    ∑ x∈A,inside p U x=hitMass p A U:=by
  classical
  have he (x:Point p):roots p x∩U=U.filter fun v=>(∑ i:Fin 4,(normal p v).1 i*x i)+(normal p v).2=0:=by
    ext a
    simp [roots,and_comm,eval_normal]
  unfold inside hitMass hits
  simp_rw [he,card_filter]
  exact sum_comm

theorem overlap_bound_four {X I:Type*} [DecidableEq X] [DecidableEq I]
    (T:Finset I) (U:Finset X) (F:I→Finset X)
    (hF:∀ i∈T,F i⊆U) (hoverlap:∀ i∈T,∀ j∈T,i≠j→(F i∩F j).card ≤ 4):
    (∑ i∈T,(F i).card)^2 ≤ U.card*((∑ i∈T,(F i).card)+4*T.card^2):=by
  have hcs:=sum_mul_sq_le_sq_mul_sq U (fun _ : X => (1:ℕ)) (hitCount T F)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  rw [sum_hitCount T U F hF,sum_hitCount_sq T U F hF] at hcs
  have hh:(∑ i∈T,∑ j∈T,(F i∩F j).card) ≤ (∑ i∈T,(F i).card)+4*T.card^2:=by
    calc
      _ ≤ ∑ i∈T,((F i).card+4*T.card) := by
        apply sum_le_sum
        intro i hi
        rw [←sum_erase_add _ _ hi,inter_self]
        have h : (∑ j∈T.erase i,(F i∩F j).card) ≤ ∑ _j∈T.erase i,4 :=
          sum_le_sum fun j hj=>hoverlap i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
        have h' : (∑ j∈T.erase i,4) ≤ 4*T.card := by
          simp [card_erase_of_mem hi]
          omega
        omega
      _ = _ := by simp [sum_add_distrib,pow_two,mul_assoc,mul_comm,mul_left_comm]
  exact hcs.trans (Nat.mul_le_mul_left _ hh)

theorem generic_overlap (A:Finset (Point p)) (U:Finset (Base p))
    (hA:∀ x∈A,x 3≠0∨x 2≠0):
    (∑ x∈A,(outside p U x).card)^2 ≤ (p^2-U.card)*((∑ x∈A,(outside p U x).card)+4*A.card^2):=by
  classical
  let H:Finset (Base p):=univ\U
  have hs:∀ x∈A,outside p U x⊆H:=by
    intro x hx z hz
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
  have ho:∀ x∈A,∀ y∈A,x≠y→(outside p U x∩outside p U y).card ≤ 4:=by
    intro x hx y hy hxy
    have hh:outside p U x∩outside p U y⊆roots p x∩roots p y:=by
      intro z hz
      exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,(mem_sdiff.mp (mem_inter.mp hz).2).1⟩
    exact (card_le_card hh).trans (roots_pair p x y (hA x hx) (hA y hy) hxy)
  have h:=overlap_bound_four A H (outside p U) hs ho
  have hcard:H.card=p^2-U.card:=by simp [H,card_sdiff_of_subset (subset_univ _),Fintype.card_prod,ZMod.card,pow_two]
  rwa [hcard] at h

theorem arithmetic_packing_sharp (q n m J:ℤ) (hq:0 < q) (hn:0 < n) (hm:0 ≤ m) (hJ:0 ≤ J)
    (hden:16*m ≤ q^2) (hJlo:17*n*q ≤ 32*J) (hJhi:J ≤ 2*q*n)
    (hpack:J^2 ≤ m*(J+4*n^2)):
    n ≤ 4*q := by
  have hsq:=pow_le_pow_left₀ (show 0 ≤ 17*n*q by positivity) hJlo 2
  have hmJ:=mul_le_mul_of_nonneg_left hJhi hm
  have hmn:=mul_le_mul_of_nonneg_right hden (show 0 ≤ 256*n^2 by positivity)
  have hmq:=mul_le_mul_of_nonneg_right hden (show 0 ≤ 128*q*n by positivity)
  have hcancel:33*n*q^2*n ≤ 128*q^2*n*q:=by nlinarith only [hsq,hmJ,hmn,hmq,hpack]
  have he: (q^2*n)*(33*n) ≤ (q^2*n)*(128*q):=by nlinarith only [hcancel]
  have hineq:=le_of_mul_le_mul_left he (mul_pos (sq_pos_of_pos hq) hn)
  linarith

theorem arithmetic_packing_weak (q n m J:ℤ) (hq:0 < q) (hn:0 < n) (hm:0 ≤ m) (hJ:0 ≤ J)
    (hden:512*m ≤ q^2) (hJlo:n*q ≤ 8*J) (hJhi:J ≤ 2*q*n)
    (hpack:J^2 ≤ m*(J+4*n^2)):
    n ≤ q := by
  have hsq:=pow_le_pow_left₀ (show 0 ≤ n*q by positivity) hJlo 2
  have hmJ:=mul_le_mul_of_nonneg_left hJhi hm
  have hmn:=mul_le_mul_of_nonneg_right hden (show 0 ≤ n^2 by positivity)
  have hmq:=mul_le_mul_of_nonneg_right hden (show 0 ≤ q*n by positivity)
  have he: (q^2*n)*n ≤ (q^2*n)*q:=by nlinarith only [hsq,hmJ,hmn,hmq,hpack]
  exact le_of_mul_le_mul_left he (mul_pos (sq_pos_of_pos hq) hn)

/-- Common incidence relations with original cap size n, generic
retained cap A, actual high-score hit bound (not requiring a score
condition for the retained cap itself). -/
theorem packing_data (A:Finset (Point p)) (U:Finset (Base p)) (n:ℕ)
    (hA:∀ x∈A,x 3≠0∨x 2≠0) (hn:A.card ≤ n)
    (hU:∀ a∈U,4*p*hits p A (normal p a) ≤ n):
    let q:ℤ:=p
    let N:ℤ:=n
    let m:ℤ:=((p^2-U.card:ℕ):ℤ)
    let J:ℤ:=∑ x∈A,((outside p U x).card:ℤ)
    let I':ℤ:=∑ x∈A,(inside p U x:ℤ)
    let F:ℤ:=∑ x∈A,((roots p x).card:ℤ)
    0 ≤ m∧0 ≤ J∧4*I' ≤ N*q∧J+I'=F∧J ≤ 2*q*N∧J^2 ≤ m*(J+4*N^2):=by
  classical
  intro q N m J I' F
  have hp0:0 < p:=(Fact.out:Nat.Prime p).pos
  have hq:0 < q:=by unfold q; exact_mod_cast hp0
  have hm:0 ≤ m:=by positivity
  have hJ:0 ≤ J:=by positivity
  have hN:0 ≤ N:=by positivity
  have hUcard:U.card ≤ p^2:=by simpa [Fintype.card_prod,ZMod.card,pow_two] using card_le_univ U
  have hI:=hitMass_double p A U
  have hkeep:4*p*(hitMass p A U) ≤ n*U.card:=by
    unfold hitMass
    rw [mul_sum]
    exact (sum_le_sum hU).trans_eq (by simp [mul_comm])
  have hkeepZ:4*q*I' ≤ N*q^2:=by
    have he:=hkeep.trans (Nat.mul_le_mul_left n hUcard)
    unfold I' q N
    rw [←Nat.cast_sum,hI]
    exact_mod_cast he
  have hkeep':4*I' ≤ N*q:=by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [hkeepZ]
  have hparts: J+I'=F:=by
    unfold J I' F inside outside
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    exact_mod_cast card_sdiff_add_card_inter (roots p x) U
  have hJupper:J ≤ 2*q*N:=by
    have h:(∑ x∈A,(outside p U x).card) ≤ 2*p*n:=by
      calc
        _ ≤ ∑ _x∈A,2*p:=sum_le_sum (fun x hx=>(card_le_card (sdiff_subset)).trans (generic_upper p x (hA x hx)))
        _=2*p*A.card:=by simp [mul_comm]
        _ ≤ 2*p*n:=Nat.mul_le_mul_left _ hn
    unfold J q N
    rw [←Nat.cast_sum]
    exact_mod_cast h
  have hpack:J^2 ≤ m*(J+4*N^2):=by
    have h:=generic_overlap p A U hA
    have he:(∑ x∈A,(outside p U x).card)^2 ≤ (p^2-U.card)*((∑ x∈A,(outside p U x).card)+4*n^2):=
      h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)) _))
    unfold J m N
    rw [←Nat.cast_sum]
    exact_mod_cast he
  exact ⟨hm,hJ,hkeep',hparts,hJupper,hpack⟩

theorem sharp_retained_bound (A:Finset (Point p)) (U:Finset (Base p)) (n:ℕ)
    (hA:∀ x∈A,x 3≠0∨x 2≠0) (hn:A.card ≤ n) (hn0:0 < n) (hret:15*n ≤ 16*A.card)
    (hU:∀ a∈U,4*p*hits p A (normal p a) ≤ n)
    (hlo:∀ x∈A,5*p ≤ 6*(roots p x).card) (hden:16*(p^2-U.card) ≤ p^2):
    n ≤ 4*p := by
  classical
  obtain ⟨hm,hJ,hkeep,hparts,hJup,hpack⟩:=packing_data p A U n hA hn hU
  let q:ℤ:=p
  let N:ℤ:=n
  let m:ℤ:=((p^2-U.card:ℕ):ℤ)
  let J:ℤ:=∑ x∈A,((outside p U x).card:ℤ)
  let I':ℤ:=∑ x∈A,(inside p U x:ℤ)
  let F:ℤ:=∑ x∈A,((roots p x).card:ℤ)
  change 4*I' ≤ N*q at hkeep
  change J+I'=F at hparts
  have hfull:5*q*(A.card:ℤ) ≤ 6*F:=by
    have h:5*p*A.card ≤ 6*(∑ x∈A,(roots p x).card):=by
      rw [mul_sum,show 5*p*A.card=∑ _x∈A,5*p by simp [mul_comm]]
      exact sum_le_sum hlo
    unfold F q
    rw [←Nat.cast_sum]
    exact_mod_cast h
  have hret':15*N ≤ 16*(A.card:ℤ):=by unfold N; exact_mod_cast hret
  have hretmul:=mul_le_mul_of_nonneg_left hret' (show 0 ≤ 5*q by positivity)
  have hlo':17*N*q ≤ 32*J:=by nlinarith only [hfull,hretmul,hparts,hkeep]
  have hden':16*m ≤ q^2:=by
    unfold m q
    exact_mod_cast hden
  have h:=arithmetic_packing_sharp q N m J (by unfold q; exact_mod_cast (Fact.out:Nat.Prime p).pos)
    (by unfold N; exact_mod_cast hn0) hm hJ hden' hlo' hJup hpack
  unfold N q at h
  exact_mod_cast h

theorem weak_retained_bound (A:Finset (Point p)) (U:Finset (Base p)) (n:ℕ)
    (hA:∀ x∈A,x 3≠0∨x 2≠0) (hn:A.card ≤ n) (hn0:0 < n) (hret:3*n ≤ 4*A.card)
    (hU:∀ a∈U,4*p*hits p A (normal p a) ≤ n)
    (hlo:∀ x∈A,p ≤ 2*(roots p x).card) (hden:512*(p^2-U.card) ≤ p^2):
    n ≤ p := by
  classical
  obtain ⟨hm,hJ,hkeep,hparts,hJup,hpack⟩:=packing_data p A U n hA hn hU
  let q:ℤ:=p
  let N:ℤ:=n
  let m:ℤ:=((p^2-U.card:ℕ):ℤ)
  let J:ℤ:=∑ x∈A,((outside p U x).card:ℤ)
  let I':ℤ:=∑ x∈A,(inside p U x:ℤ)
  let F:ℤ:=∑ x∈A,((roots p x).card:ℤ)
  change 4*I' ≤ N*q at hkeep
  change J+I'=F at hparts
  have hfull:q*(A.card:ℤ) ≤ 2*F:=by
    have h:p*A.card ≤ 2*(∑ x∈A,(roots p x).card):=by
      rw [mul_sum,show p*A.card=∑ _x∈A,p by simp [mul_comm]]
      exact sum_le_sum hlo
    unfold F q
    rw [←Nat.cast_sum]
    exact_mod_cast h
  have hret':3*N ≤ 4*(A.card:ℤ):=by unfold N; exact_mod_cast hret
  have hretmul:=mul_le_mul_of_nonneg_left hret' (show 0 ≤ q by positivity)
  have hlo':N*q ≤ 8*J:=by nlinarith only [hfull,hretmul,hparts,hkeep]
  have hden':512*m ≤ q^2:=by
    unfold m q
    exact_mod_cast hden
  have h:=arithmetic_packing_weak q N m J (by unfold q; exact_mod_cast (Fact.out:Nat.Prime p).pos)
    (by unfold N; exact_mod_cast hn0) hm hJ hden' hlo' hJup hpack
  unfold N q at h
  exact_mod_cast h

end CubicR_Green68TriangularCubicPacking
end

-- Extracted module CubicR_Green68ActualAffineSliceNarrow; original source SHA256 774908775f4e6cae1078c72701da3b28a111fb5c096dc4f8e8a2c731e7116a44
section
/-! Credit @eetswa7 (AI-assisted). Narrow actual affine-form
kernel slice cap bounds. Exact score coordinates match the
canonical maximal-band definitions; no large previous FC import. -/
open Finset Submodule
open scoped Classical
namespace CubicR_Green68ActualAffineSliceNarrow
open CubicR_Green68AnchoredDirectionCapCore
open CubicR_Green68DualSecantGeometryCore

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

end CubicR_Green68ActualAffineSliceNarrow
end

-- Extracted module ActualProjectiveChartTransport; original source SHA256 3fab2d0ab2f259fbad8a982110b8d1e9e081b8ab3794314f80c1be77a0f8c2e9
section

open Finset Submodule
open scoped Classical
namespace CubicR_Green68ActualProjectiveChartTransport
open CubicR_Green68AnchoredDirectionCapCore CubicR_Green68ActualAffineSliceNarrow

variable (p:ℕ) [Fact p.Prime]

private def den (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p):ZMod p:=(E (lift p x)).1
private noncomputable def coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p):PointP p:=
  (den p E x)⁻¹ • (E (lift p x)).2

theorem lift_coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    lift p (coord p E x)=(den p E x)⁻¹ • E (lift p x):=by
  apply Prod.ext
  · change 1=(den p E x)⁻¹*den p E x
    exact (inv_mul_cancel₀ hx).symm
  · rfl

theorem inverse_den (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    den p E.symm (coord p E x)=(den p E x)⁻¹:=by
  unfold den
  rw [lift_coord p E x hx,map_smul,LinearEquiv.symm_apply_apply]
  simp [lift,den]

theorem inverse_coord (E:Lift p≃ₗ[ZMod p] Lift p) (x:PointP p) (hx:den p E x≠0):
    coord p E.symm (coord p E x)=x:=by
  change (den p E.symm (coord p E x))⁻¹ • (E.symm (lift p (coord p E x))).2=x
  rw [inverse_den p E x hx,inv_inv]
  -- unfold coord only for the inner chart
  change den p E x • (E.symm (lift p (coord p E x))).2=x
  rw [lift_coord p E x hx,map_smul,LinearEquiv.symm_apply_apply]
  change den p E x • ((den p E x)⁻¹ • x)=x
  rw [smul_smul,mul_inv_cancel₀ hx,one_smul]

theorem coord_inj (E:Lift p≃ₗ[ZMod p] Lift p) (x y:PointP p)
    (hx:den p E x≠0) (hy:den p E y≠0) (he:coord p E x=coord p E y):x=y:=by
  rw [←inverse_coord p E x hx,←inverse_coord p E y hy,he]

/-- Projective recharting preserves the actual affine cap predicate
on the nonzero chart locus. -/
theorem coord_cap (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A) (hA:∀ x∈A,den p E x≠0):
    IsCap (K:=ZMod p) (A.image (coord p E)):=by
  classical
  intro x hx y hy hxy t ht0 ht1 H
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
  obtain ⟨c,hc,he⟩:=mem_image.mp H
  have hab:a≠b:=fun h=>hxy (congrArg (coord p E) h)
  have hL:lift p (coord p E c)=(1-t)•lift p (coord p E a)+t•lift p (coord p E b):=by
    apply Prod.ext
    · change 1=(1-t)*1+t*1
      ring
    · exact he
  rw [lift_coord p E c (hA c hc),lift_coord p E a (hA a ha),lift_coord p E b (hA b hb)] at hL
  have hpre:=congrArg E.symm hL
  simp only [map_add,map_smul,LinearEquiv.symm_apply_apply] at hpre
  let α:ZMod p:=den p E c*(1-t)*(den p E a)⁻¹
  let β:ZMod p:=den p E c*t*(den p E b)⁻¹
  have hlinear:lift p c=α•lift p a+β•lift p b:=by
    have hh:=congrArg (fun z:Lift p=>den p E c•z) hpre
    rw [smul_smul,mul_inv_cancel₀ (hA c hc),one_smul,smul_add] at hh
    rw [smul_smul,smul_smul,smul_smul,smul_smul] at hh
    exact hh
  have hsum:=congrArg Prod.fst hlinear
  change (1:ZMod p)=α*1+β*1 at hsum
  have hα:α=1-β:=eq_sub_iff_add_eq.mpr (by simpa using hsum.symm)
  have hβ0:β≠0:=mul_ne_zero (mul_ne_zero (hA c hc) ht0) (inv_ne_zero (hA b hb))
  have hα0:α≠0:=mul_ne_zero (mul_ne_zero (hA c hc) (sub_ne_zero.mpr ht1.symm)) (inv_ne_zero (hA a ha))
  have hβ1:β≠1:=by
    intro hh
    exact hα0 (by simpa [hh] using hα)
  have hsnd:=congrArg Prod.snd hlinear
  change c=α•a+β•b at hsnd
  rw [hα] at hsnd
  exact cap a ha b hb hab β hβ0 hβ1 (hsnd ▸ hc)

private noncomputable def retained (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):Finset (PointP p):=
  A.filter fun x=>den p E x≠0
private noncomputable def rechart (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):Finset (PointP p):=
  (retained p E A).image (coord p E)

theorem rechart_card (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p)):
    (rechart p E A).card=(retained p E A).card:=by
  apply card_image_of_injOn
  intro x hx y hy he
  exact coord_inj p E x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 he

theorem rechart_cap (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):IsCap (K:=ZMod p) (rechart p E A):=by
  exact coord_cap p E _ (cap_subset p A _ (filter_subset _ _) cap) (fun x hx=>(mem_filter.mp hx).2)

/-- The chart loss is at most one actual affine hyperplane cap;
rank-four lifted intersection, not a generic ambient bound. -/
theorem rechart_loss (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (cap:IsCap (K:=ZMod p) A):
    A.card ≤ (rechart p E A).card+(p^2+p+2):=by
  classical
  let F:Lift p→ₗ[ZMod p] ZMod p:=(chart p).comp E.toLinearMap
  have hF:F≠0:=by
    intro h
    have hz:=congrArg (fun f:Lift p→ₗ[ZMod p] ZMod p=>f (E.symm (1,0))) h
    simp [F,chart] at hz
  have hf:=Module.Dual.finrank_ker_add_one_of_ne_zero hF
  rw [lift_rank p] at hf
  let B:=A.filter fun x=>den p E x=0
  let C:=B.image (lift p)
  have hc:C.card=B.card:=card_image_of_injective _ (lift_injective p)
  have hcap:=lift_cap p B (cap_subset p A B (filter_subset _ _) cap)
  have hB:∀ x∈C,x∈LinearMap.ker F:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hy).2
  have hchart:∀ x∈C,chart p x=1:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rfl
  have h:=rank_four_affine_cap (K:=ZMod p) C hcap (LinearMap.ker F) (chart p) hB hchart (by omega)
  rw [hc] at h
  have hb:B.card ≤ p^2+p+2:=by simpa [ZMod.card] using h
  have hs:=card_filter_add_card_filter_not (s:=A) (fun x=>den p E x=0)
  change B.card+(retained p E A).card=A.card at hs
  rw [rechart_card]
  omega

/-- Under an arbitrary projective coordinate change, hits on the
retained cap are no more numerous than hits on the original cap. -/
theorem rechart_hits_le (E:Lift p≃ₗ[ZMod p] Lift p) (A:Finset (PointP p))
    (f h:FormP0 p) (s:ZMod p) (hs:s≠0)
    (he:evalForm p h=s•((evalForm p f).comp E.toLinearMap)):
    hitCount p (rechart p E A) f ≤ hitCount p A h:=by
  classical
  let B:=A.filter fun x=>evalForm p h (lift p x)=0
  have hsub:((rechart p E A).filter fun y=>evalForm p f (lift p y)=0)⊆
      B.image (coord p E):=by
    intro y hy
    obtain ⟨hY,hf⟩:=mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hY
    have ha:x∈A:=(mem_filter.mp hx).1
    have hd:den p E x≠0:=(mem_filter.mp hx).2
    rw [lift_coord p E x hd,map_smul] at hf
    have hz:evalForm p f (E (lift p x))=0:=by
      exact (mul_eq_zero.mp hf).resolve_left (inv_ne_zero hd)
    have hh:evalForm p h (lift p x)=0:=by
      rw [he,LinearMap.smul_apply,LinearMap.comp_apply]
      change s*evalForm p f (E (lift p x))=0
      simp [hz]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨ha,hh⟩,rfl⟩
  have hc:= (card_le_card hsub).trans (card_image_le (s:=B) (f:=coord p E))
  unfold hitCount
  simpa [eval_lift,B] using hc

end CubicR_Green68ActualProjectiveChartTransport
end

-- Extracted module TriangularCubicTransport; original source SHA256 72ceaec9420a91bd316b001a9b1252c37968dd80ffcb8d690eb3beaa6620bea6
section

/-! Credit @eetswa7 (AI-assisted). Arbitrary GL5 chart transport for
triangular cubic reference graph; previously verified linear normal
pullback machinery reused verbatim with attribution. -/
open Finset Submodule
open scoped Classical
namespace CubicR_Green68TriangularCubicTransport
open CubicR_Green68MaximalActualThinBand CubicR_Green68ActualAffineSliceNarrow CubicR_Green68AnchoredDirectionCapCore
open CubicR_Green68ActualProjectiveChartTransport CubicR_Green68TriangularCubicPair CubicR_Green68TriangularCubicCounts
open CubicR_Green68TriangularCubicPacking
variable (p:ℕ) [Fact p.Prime]
/-- Reconstruct a normal form from its homogeneous linear functional. -/
private def formOf (f:Lift p→ₗ[ZMod p] ZMod p):FormP p:=
  (fun i=>f (0,Pi.single i 1),f (1,0))

theorem eval_formOf (f:Lift p→ₗ[ZMod p] ZMod p):evalForm p (formOf p f)=f:=by
  classical
  apply LinearMap.ext
  intro z
  have hexp:z=(∑ i:Fin 4,z.2 i•((0:ZMod p),Pi.single i (1:ZMod p)))+
    z.1•((1:ZMod p),(0:PointP p)):=by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,Pi.add_apply,Pi.smul_apply,
        Pi.zero_apply,smul_eq_mul,mul_zero,add_zero]
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i hi hij; simp [Pi.single_eq_of_ne hij.symm]
      · simp
  have hh:=congrArg f hexp
  rw [map_add,map_sum,map_smul] at hh
  simp_rw [map_smul] at hh
  simp only [smul_eq_mul] at hh
  change (∑ i:Fin 4,f (0,Pi.single i 1)*z.2 i)+f (1,0)*z.1=f z
  rw [hh]
  simp_rw [mul_comm]

private def evalEquiv:FormP p≃ₗ[ZMod p] (Lift p→ₗ[ZMod p] ZMod p) where
  toFun:=evalForm p
  invFun:=formOf p
  left_inv h:=eval_injective p (eval_formOf p (evalForm p h))
  right_inv:=eval_formOf p
  map_add':=eval_add p
  map_smul':=eval_smul p

private def compPull (E:Lift p≃ₗ[ZMod p] Lift p):
    (Lift p→ₗ[ZMod p] ZMod p)≃ₗ[ZMod p] (Lift p→ₗ[ZMod p] ZMod p) where
  toFun f:=f.comp E.symm.toLinearMap
  invFun f:=f.comp E.toLinearMap
  left_inv f:=by
    apply LinearMap.ext
    intro z
    change f (E.symm (E z))=f z
    rw [LinearEquiv.symm_apply_apply]
  right_inv f:=by
    apply LinearMap.ext
    intro z
    change f (E (E.symm z))=f z
    rw [LinearEquiv.apply_symm_apply]
  map_add' f g:=by apply LinearMap.ext; intro z; rfl
  map_smul' a f:=by apply LinearMap.ext; intro z; rfl

private def normalPull (E:Lift p≃ₗ[ZMod p] Lift p):FormP p≃ₗ[ZMod p] FormP p:=
  (evalEquiv p).trans ((compPull p E).trans (evalEquiv p).symm)

theorem normalPull_eval (E:Lift p≃ₗ[ZMod p] Lift p) (h:FormP p):
    evalForm p (normalPull p E h)=(evalForm p h).comp E.symm.toLinearMap:=by
  change evalEquiv p ((evalEquiv p).symm ((compPull p E) (evalEquiv p h)))=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem normalPull_match (E:Lift p≃ₗ[ZMod p] Lift p) (h k:FormP p) (s:ZMod p)
    (he:evalForm p h=s•((evalForm p k).comp E.toLinearMap)):
    normalPull p E h=s•k:=by
  apply eval_injective p
  rw [normalPull_eval,eval_smul,he]
  apply LinearMap.ext
  intro z
  change s•evalForm p k (E (E.symm z))=s•evalForm p k z
  rw [LinearEquiv.apply_symm_apply]

theorem exceptional_plane_bound (A:Finset (Point p)) (cap:IsCap (K:=K p) A):
    (A.filter fun x=>x 3=0∧x 2=0).card ≤ p+2:=by
  classical
  let f:FormP p:=(![0,0,0,1],0)
  let g:FormP p:=(![0,0,1,0],0)
  have hf:f≠0:=by intro h; have hh:=congrArg (fun a:FormP p=>a.1 3) h; simp [f] at hh
  have hg:∀ s:K p,s•f≠g:=by
    intro s h
    have hh:=congrArg (fun a:FormP p=>a.1 2) h
    simp [f,g,Pi.smul_apply,smul_eq_mul] at hh
  have hli:LinearIndependent (K p) ![f,g]:=(LinearIndependent.pair_iff' (K:=K p) hf).mpr hg
  have he:(A.filter fun x=>x 3=0∧x 2=0)=
      A.filter fun x=>evalForm p f (lift p x)=0∧evalForm p g (lift p x)=0:=by
    ext x
    simp [f,g,evalForm,lift,Fin.sum_univ_four]
  rw [he]
  exact actual_two_slice_cap p A cap f g hli

private noncomputable def genericRetained (E:Lift p≃ₗ[K p] Lift p) (A:Finset (Point p)):Finset (Point p):=
  (rechart p E A).filter fun x=>x 3≠0∨x 2≠0

theorem genericRetained_loss (E:Lift p≃ₗ[K p] Lift p) (A:Finset (Point p)) (cap:IsCap (K:=K p) A):
    A.card ≤ (genericRetained p E A).card+(p^2+2*p+4) := by
  classical
  have hLoss:=rechart_loss p E A cap
  have hE:=exceptional_plane_bound p (rechart p E A) (rechart_cap p E A cap)
  let Z:Finset (Point p):=(rechart p E A).filter fun x=>x 3=0∧x 2=0
  have hZ:Z.card ≤ p+2:=by
    convert hE using 1
  have hUnion:rechart p E A=Z∪genericRetained p E A:=by
    ext x
    simp only [Z,genericRetained,mem_filter,mem_union]
    tauto
  have hsum:(rechart p E A).card ≤ Z.card+(genericRetained p E A).card:=by
    rw [hUnion]
    exact card_union_le _ _
  omega

theorem genericRetained_card_le (E:Lift p≃ₗ[K p] Lift p) (A:Finset (Point p)):
    (genericRetained p E A).card ≤ A.card:=by
  classical
  have h:=card_le_card (filter_subset (fun x:Point p=>x 3≠0∨x 2≠0) (rechart p E A))
  exact h.trans (by rw [rechart_card]; exact card_le_card (filter_subset _ _))

theorem genericRetained_hits_le (E:Lift p≃ₗ[K p] Lift p) (A:Finset (Point p))
    (f h:FormP p) (s:K p) (hs:s≠0)
    (he:evalForm p h=s•((evalForm p f).comp E.toLinearMap)):
    hits p (genericRetained p E A) f ≤ hits p A h := by
  classical
  have hh:=rechart_hits_le p E A f h s hs he
  change hits p (rechart p E A) f ≤ hits p A h at hh
  apply le_trans _ hh
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

private def MatchedCubic (A:Finset (Point p)) (θ:ℤ) (E:Lift p≃ₗ[K p] Lift p)
    (U:Finset (Base p)) (e:ℤ):Prop :=
  ∀ a∈U,∃ h∈T p A θ e,∃ k:K p,k≠0∧evalForm p h=k•((evalForm p (normal p a)).comp E.toLinearMap)

private def HasDenseCubicGraph (A:Finset (Point p)) (θ:ℤ):Prop :=
  ∃ (E:Lift p≃ₗ[K p] Lift p) (U:Finset (Base p)) (e:ℤ),
    16*(p^2-U.card) ≤ p^2 ∧ MatchedCubic p A θ E U e

theorem matched_generic_hits (A:Finset (Point p)) (θ:ℤ) (E:Lift p≃ₗ[K p] Lift p)
    (U:Finset (Base p)) (e:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ)
    (hU:MatchedCubic p A θ E U e):
    ∀ a∈U,4*p*hits p (genericRetained p E A) (normal p a) ≤ A.card := by
  classical
  intro a ha
  obtain ⟨h,hh,k,hk,he⟩:=hU a ha
  have hs:θ ≤ D p A h:=(thin_ray_mem p A θ e ht h hh).1
  rw [D_hit] at hs
  have hp4:(4:ℤ)*(p:ℤ)*(hits p A h:ℤ) ≤ A.card:=by linarith only [hs,hθ]
  have hp4':4*p*hits p A h ≤ A.card:=by exact_mod_cast hp4
  exact (Nat.mul_le_mul_left _ (genericRetained_hits_le p E A _ h k hk he)).trans hp4'

theorem cubic_chart_size (h2:(2:K p)≠0)
    (hcurve:∀ f:Polynomial (K p),f.natDegree=3→5*p ≤ 6*(CubicR_Green68StepanovTwistLower.curve p f).card)
    (A:Finset (Point p)) (cap:IsCap (K:=K p) A) (θ:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ)
    (hgraph:HasDenseCubicGraph p A θ):
    A.card ≤ 16*(p^2+2*p+4) := by
  classical
  obtain ⟨E,U,e,hden,hU⟩:=hgraph
  let B:=genericRetained p E A
  have hloss:=genericRetained_loss p E A cap
  by_contra! hn
  have hret:15*A.card ≤ 16*B.card:=by change 15*A.card ≤ 16*(genericRetained p E A).card; omega
  have hnorm:∀ x∈B,x 3≠0∨x 2≠0:=fun x hx=>(mem_filter.mp hx).2
  have hcount:=sharp_retained_bound p B U A.card hnorm (genericRetained_card_le p E A)
    (by omega) hret (matched_generic_hits p A θ E U e ht hθ hU)
    (fun x hx=>generic_lower p h2 hcurve x (hnorm x hx)) hden
  have hp:0 < p:=(Fact.out:Nat.Prime p).pos
  nlinarith

theorem weak_cubic_chart_size (hlo:∀ x:Point p,x 3≠0∨x 2≠0→p ≤ 2*(roots p x).card)
    (A:Finset (Point p)) (cap:IsCap (K:=K p) A) (θ:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ)
    (E:Lift p≃ₗ[K p] Lift p) (U:Finset (Base p)) (e:ℤ)
    (hden:512*(p^2-U.card) ≤ p^2) (hU:MatchedCubic p A θ E U e):
    A.card ≤ 4*(p^2+2*p+4) := by
  classical
  let B:=genericRetained p E A
  have hloss:=genericRetained_loss p E A cap
  by_contra! hn
  have hret:3*A.card ≤ 4*B.card:=by change 3*A.card ≤ 4*(genericRetained p E A).card; omega
  have hnorm:∀ x∈B,x 3≠0∨x 2≠0:=fun x hx=>(mem_filter.mp hx).2
  have hcount:=weak_retained_bound p B U A.card hnorm (genericRetained_card_le p E A)
    (by omega) hret (matched_generic_hits p A θ E U e ht hθ hU)
    (fun x hx=>hlo x (hnorm x hx)) hden
  have hp:0 < p:=(Fact.out:Nat.Prime p).pos
  nlinarith

private noncomputable def matchedBand (E:Lift p≃ₗ[K p] Lift p) (U:Finset (Base p)):Finset (FormP p):=
  (U×ˢ((univ:Finset (K p)).erase 0)).image (fun z=>(normalPull p E).symm (z.2•normal p z.1))

theorem matchedBand_card (E:Lift p≃ₗ[K p] Lift p) (U:Finset (Base p)):
    (matchedBand p E U).card=U.card*(p-1):=by
  classical
  unfold matchedBand
  rw [card_image_of_injOn,card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  intro z hz w hw h
  have hz0 := (mem_erase.mp (mem_product.mp hz).2).1
  have hh:z.2•normal p z.1=w.2•normal p w.1:=(normalPull p E).symm.injective h
  have hk:z.2=w.2:=by
    have hk:=congrArg Prod.snd hh
    simpa [normal,smul_eq_mul] using hk
  have h0:z.2*z.1.1=w.2*w.1.1:=congrFun (congrArg Prod.fst hh) (0:Fin 4)
  have h2:z.2*z.1.2=w.2*w.1.2:=congrFun (congrArg Prod.fst hh) (2:Fin 4)
  rw [←hk] at h0 h2
  exact Prod.ext (Prod.ext (mul_left_cancel₀ hz0 h0) (mul_left_cancel₀ hz0 h2)) hk

theorem matchedBand_subset (A:Finset (Point p)) (θ:ℤ) (E:Lift p≃ₗ[K p] Lift p)
    (U:Finset (Base p)) (e:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ)
    (hU:MatchedCubic p A θ E U e):
    matchedBand p E U⊆R p A θ:=by
  classical
  intro h hh
  obtain ⟨⟨a,k⟩,hz,rfl⟩:=mem_image.mp hh
  have ⟨ha,hk⟩:=mem_product.mp hz
  have hk':k≠0:=(mem_erase.mp hk).1
  obtain ⟨f,hf,j,hj,he⟩:=hU a ha
  have hpull:=normalPull_match p E f (normal p a) j he
  have hbase:f=j•(normalPull p E).symm (normal p a):=by
    have h:=congrArg (normalPull p E).symm hpull
    rwa [LinearEquiv.symm_apply_apply,map_smul] at h
  have hd:=D_smul p A ((normalPull p E).symm (normal p a)) j hj
  rw [←hbase] at hd
  have hd':D p A ((normalPull p E).symm (k•normal p a))=D p A f:=by rw [map_smul,D_smul p A _ k hk',←hd]
  have hscore: θ ≤ D p A f:=(thin_ray_mem p A θ e ht f hf).1
  have hupper:=D_upper p A f
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [hd']
  exact ⟨hscore,by omega⟩

end CubicR_Green68TriangularCubicTransport
end

-- Extracted module CubicR_Green68StepanovDerivative; original source SHA256 529de8a9446628b1a161a7320104444e9bea4238912bafea9b4b56347f1cdfaa
section

/-! Derivative recurrence for the elementary Stepanov point-count approach.
The auxiliary coefficients stay in low polynomial degree even when their
original terms have huge exponents. Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68StepanovDerivative
open Polynomial
variable {K:Type*} [Field K]

private noncomputable def T (f:Polynomial K) (s i:ℕ) : ℕ→Polynomial K
  | 0 => X^i
  | k+1 => f*(T f s i k).derivative+C ((s:K)-(k:K))*f.derivative*T f s i k

lemma mul_derivative_pow (f:Polynomial K) (n:ℕ) :
    f*(f^n).derivative=C (n:K)*f^n*f.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow]
    simp [pow_succ,C_eq_natCast]
    ring

theorem derivative_recurrence (f:Polynomial K) (s i k:ℕ) :
    f^k*(derivative^[k]) (X^i*f^s)=f^s*T f s i k := by
  induction k with
  | zero => simp [T,mul_comm]
  | succ k ih =>
    let U:Polynomial K:=(derivative^[k]) (X^i*f^s)
    let V:Polynomial K:=T f s i k
    have hi:f^k*U=f^s*V:=ih
    have hd:=congrArg derivative hi
    rw [derivative_mul,derivative_mul] at hd
    rw [Function.iterate_succ_apply']
    change f^(k+1)*derivative U=f^s*(f*derivative V+C ((s:K)-(k:K))*derivative f*V)
    have h1:f*(derivative (f^k)*U)=C (k:K)*f.derivative*(f^k*U):=by
      rw [←mul_assoc,mul_derivative_pow]
      ring
    have h2:f*(derivative (f^s)*V)=C (s:K)*f.derivative*(f^s*V):=by
      rw [←mul_assoc,mul_derivative_pow]
      ring
    have h3:f*(f^k*derivative U)=f*(derivative (f^s)*V)+f*(f^s*derivative V)-f*(derivative (f^k)*U):=by
      linear_combination f*hd
    rw [h1,h2,hi] at h3
    calc
      _=f*(f^k*derivative U):=by rw [pow_succ];ring
      _=_:=by rw [h3,map_sub];ring

theorem recurrence_degree (f:Polynomial K) (s i k:ℕ) (hf:0 < f.natDegree) :
    (T f s i k).natDegree ≤ i+k*(f.natDegree-1) := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [T]
    rw [Nat.add_mul,one_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · by_cases hT:(T f s i k).natDegree=0
      · rw [derivative_of_natDegree_zero hT,mul_zero,natDegree_zero]
        exact Nat.zero_le _
      · apply (natDegree_mul_le).trans
        have hle:=natDegree_derivative_le (T f s i k)
        omega
    · apply (natDegree_mul_le).trans
      have hd:((C ((s:K)-(k:K)))*f.derivative).natDegree ≤ f.natDegree-1:=
        (natDegree_C_mul_le ..).trans (natDegree_derivative_le _)
      omega

/-- At a nonzero square label a derivative-vanishing constraint may be
checked by evaluating its low-degree recurrence polynomial. -/
theorem evaluated_recurrence (f:Polynomial K) (s i k:ℕ) (x:K)
    (hf:f.eval x≠0) (hs:(f.eval x)^s=1) :
    ((derivative^[k]) (X^i*f^s)).eval x=0 ↔ (T f s i k).eval x=0 := by
  have hh:=congrArg (fun p:Polynomial K=>p.eval x) (derivative_recurrence f s i k)
  simp only [eval_mul,eval_pow,hs,one_mul] at hh
  rw [←hh]
  exact ⟨fun h=>by simp [h],fun h=>(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hf)⟩

end CubicR_Green68StepanovDerivative
end

-- Extracted module CubicStepanovKernel; original source SHA256 2bbd8c23f46df1ffe55b6163b83ce01feb7ca15b72ee635b4f0348ed6a241228
section

/-! Exact finite linear system count for weak Stepanov character estimate:
5120 unknowns, 5115 coefficient constraints. Credit @eetswa7 with OpenAI
Dot agents. -/
namespace CubicR_Green68CubicStepanovKernel
open Finset

private abbrev Input := Fin 2 × Fin 320 × Fin 8
private abbrev Output := Σ k:Fin 15, Fin (327+2*k.val)

theorem input_card : Fintype.card Input=5120 := by
  norm_num [Input,Fintype.card_prod]

theorem output_card : Fintype.card Output=5115 := by
  norm_num [Output,Fintype.card_sigma,Fin.sum_univ_succ]

theorem homogeneous_system_nontrivial (p:ℕ) [Fact p.Prime]
    (M:Output→Input→ZMod p) :
    ∃ c:Input→ZMod p,c≠0 ∧ ∀ q:Output,∑ x:Input,c x*M q x=0 := by
  classical
  let F:(Input→ZMod p)→(Output→ZMod p):=fun a q=>∑ x:Input,a x*M q x
  have hc:Fintype.card (Output→ZMod p) < Fintype.card (Input→ZMod p):=by
    simp only [Fintype.card_fun,ZMod.card,input_card,output_card]
    exact Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt (by decide)
  obtain ⟨a,b,hn,he⟩:=Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨a-b,sub_ne_zero.mpr hn,?_⟩
  intro q
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he q)

end CubicR_Green68CubicStepanovKernel
end

-- Extracted module CubicR_Green68StepanovShiftedSupport; original source SHA256 38bbe9b73ee3945389bf5ce0b19ff555f18d4ed7202ba933e2976514971a4288
section
/-! Stepanov auxiliary polynomial nonvanishing: block support modulo the
characteristic is preserved under shifts, giving disjoint valuation
classes after multiplication by an odd half-power of a squarefree
polynomial at a simple root. Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68StepanovShiftedSupport
open Polynomial Finset
variable {K:Type*} [Field K]

/-- All exponents of nonzero coefficients have residue below A mod p. -/
private def Blocked (p A:ℕ) (P:Polynomial K):Prop :=
  ∀ n, A ≤ n%p→P.coeff n=0

lemma blocked_small (p A:ℕ) (P:Polynomial K) (h:P.natDegree < A):
    Blocked p A P := by
  intro n hn
  apply coeff_eq_zero_of_natDegree_lt
  exact h.trans_le (hn.trans (Nat.mod_le n p))

lemma blocked_C_mul (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (c:K):
    Blocked p A (C c*P) := by
  intro n hn
  rw [coeff_C_mul,h n hn,mul_zero]

lemma blocked_mul_Xp_add_C (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (c:K) :
    Blocked p A (P*(X^p+C c)) := by
  intro n hn
  rw [mul_add,coeff_add,coeff_mul_X_pow',coeff_mul_C,h n hn,zero_mul,add_zero]
  split_ifs with hp
  · apply h
    have he:(n-p)%p=n%p := by
      conv_rhs => rw [←Nat.sub_add_cancel hp]
      simp
    simpa [he] using hn
  · rfl

lemma blocked_mul_Xp_add_C_pow (p A:ℕ) (P:Polynomial K) (h:Blocked p A P)
    (c:K) (q:ℕ) : Blocked p A (P*(X^p+C c)^q) := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [pow_succ,←mul_assoc]
    exact blocked_mul_Xp_add_C p A _ ih c

lemma blocked_shifted_monomial (p A:ℕ) [Fact p.Prime] [CharP K p]
    (a c:K) (n:ℕ) (hn:n%p < A) :
    Blocked p A (C c*(X+C a)^n) := by
  apply blocked_C_mul
  rw [add_pow_eq_mul_pow_add_pow_div_char (p:=p)]
  rw [←map_pow]
  apply blocked_mul_Xp_add_C_pow
  apply blocked_small
  exact (natDegree_pow_le_of_le _ (by rw [natDegree_X_add_C])).trans_lt (by simpa using hn)

/-- Shifting X↦X+a preserves the allowed exponent residue classes. -/
theorem blocked_comp_shift (p A:ℕ) [Fact p.Prime] [CharP K p]
    (P:Polynomial K) (h:Blocked p A P) (a:K) :
    Blocked p A (P.comp (X+C a)) := by
  classical
  intro n hn
  rw [comp_eq_sum_left,sum_def,finsetSum_coeff]
  apply sum_eq_zero
  intro m hm
  have hm':m%p < A:=by
    by_contra! hbad
    exact (mem_support_iff.mp hm) (h m hbad)
  exact blocked_shifted_monomial p A a (P.coeff m) m hm' n hn

/-- At every root, the multiplicity of a nonzero blocked polynomial has
residue class below A modulo the characteristic. -/
theorem blocked_rootMultiplicity (p A:ℕ) [Fact p.Prime] [CharP K p]
    (P:Polynomial K) (h:Blocked p A P) (hP:P≠0) (a:K) :
    P.rootMultiplicity a % p < A := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  let Q:=P.comp (X+C a)
  have hQ:Q≠0:=by
    intro hzero
    exact hP (comp_X_add_C_eq_zero_iff.mp hzero)
  have hB:Blocked p A Q:=blocked_comp_shift p A P h a
  by_contra! hn
  exact (coeff_natTrailingDegree_ne_zero.mpr hQ) (hB _ hn)

lemma rootMultiplicity_pow_aux (P:Polynomial K) (hP:P≠0) (a:K) (s:ℕ):
    (P^s).rootMultiplicity a=s*P.rootMultiplicity a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP),ih,Nat.succ_mul]

/-- The Stepanov auxiliary polynomial cannot vanish identically when the
two input blocks are not both zero and the multiplicity shifts are disjoint. -/
theorem aux_ne_zero (p A s:ℕ) [Fact p.Prime] [CharP K p]
    (hAs:A ≤ s) (hsp:s+A ≤ p)
    (P0 P1 f:Polynomial K)
    (h0:Blocked p A P0) (h1:Blocked p A P1)
    (h01:P0≠0∨P1≠0)
    (a:K) (hf:f.rootMultiplicity a=1) :
    P0+P1*f^s≠0 := by
  intro hz
  have hf0:f≠0:=by intro h; simp [h] at hf
  have hP1:P1≠0:=by
    intro h
    have hP0:P0=0:=by simpa [h] using hz
    exact h01.elim (fun hh=>hh hP0) (fun hh=>hh h)
  have hprod:P1*f^s≠0:=mul_ne_zero hP1 (pow_ne_zero _ hf0)
  have hP0:P0≠0:=by intro h; apply hprod; simpa [h] using hz
  have eq:P0=C (-1)* (P1*f^s):=by
    rw [C_neg,C_1,neg_mul,one_mul]
    exact eq_neg_of_add_eq_zero_left hz
  have hm:P0.rootMultiplicity a=P1.rootMultiplicity a+s:=by
    rw [eq,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) hprod),
      rootMultiplicity_C,zero_add,rootMultiplicity_mul hprod,rootMultiplicity_pow_aux f hf0 a s,hf,mul_one]
  have hm0:=blocked_rootMultiplicity p A P0 h0 hP0 a
  have hm1:=blocked_rootMultiplicity p A P1 h1 hP1 a
  have hs:p≠0:=(Fact.out:Nat.Prime p).ne_zero
  have hlt:P1.rootMultiplicity a%p+s < p:=by omega
  have hslt:s < p:=by omega
  rw [hm,Nat.add_mod,Nat.mod_eq_of_lt hslt,Nat.mod_eq_of_lt hlt] at hm0
  omega

end CubicR_Green68StepanovShiftedSupport
end

-- Extracted module CubicR_Green68StepanovBlockCoefficients; original source SHA256 dcbfa6a4c7b18cc9c0c8674ae36a8b9610e8c3bc862416ba1168ac8edf6b3794
section
/-! Stepanov block-polynomial construction. The coefficient array embeds
injectively because the residues i < A are distinct modulo p. Credit
@eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68StepanovBlockCoefficients
open Polynomial Finset CubicR_Green68StepanovShiftedSupport
variable {K:Type*} [Field K]

private noncomputable def block (p A B:ℕ) (c:Fin A→Fin B→K):Polynomial K :=
  ∑ i : Fin A, ∑ j : Fin B, Polynomial.C (c i j) * Polynomial.X ^ (i.val + p*j.val)

theorem block_blocked (p A B:ℕ) (c:Fin A→Fin B→K) :
    Blocked p A (block p A B c) := by
  classical
  intro n hn
  rw [block,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  rw [coeff_C_mul,coeff_X_pow]
  by_cases he:i.val+p*j.val=n
  · rw [←he,Nat.add_mul_mod_self_left] at hn
    exact False.elim ((not_lt_of_ge hn) ((Nat.mod_le i.val p).trans_lt i.isLt))
  · simp [Ne.symm he]

lemma index_injective (p A B:ℕ) (hp:0 < p) (hA:A ≤ p)
    (i i':Fin A) (j j':Fin B) (h:i.val+p*j.val=i'.val+p*j'.val):
    i=i'∧j=j' := by
  have hi:i.val < p:=i.isLt.trans_le hA
  have hi':i'.val < p:=i'.isLt.trans_le hA
  have hm:=congrArg (fun n:ℕ=>n%p) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] at hm
  have hie:i=i':=Fin.ext hm
  subst i'
  have hj:p*j.val=p*j'.val:=Nat.add_left_cancel h
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left hp hj)⟩

theorem block_coeff (p A B:ℕ) (hp:0 < p) (hA:A ≤ p)
    (c:Fin A→Fin B→K) (i:Fin A) (j:Fin B) :
    (block p A B c).coeff (i.val+p*j.val)=c i j := by
  classical
  rw [block,finsetSum_coeff]
  rw [sum_eq_single i]
  · rw [finsetSum_coeff,sum_eq_single j]
    · simp only [coeff_C_mul,coeff_X_pow,ite_true,mul_one]
    · intro j' hj' hne
      rw [coeff_C_mul,coeff_X_pow,if_neg]
      · simp
      · intro he
        exact hne (index_injective p A B hp hA i i j' j he.symm).2
    · simp
  · intro i' hi' hne
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro j' hj'
    rw [coeff_C_mul,coeff_X_pow,if_neg]
    · simp
    · intro he
      exact hne (index_injective p A B hp hA i' i j' j he.symm).1
  · simp

theorem block_injective (p A B:ℕ) (hp:0 < p) (hA:A ≤ p):
    Function.Injective (block (K:=K) p A B) := by
  intro c d he
  funext i j
  have hc:=congrArg (fun P:Polynomial K=>P.coeff (i.val+p*j.val)) he
  simpa [block_coeff p A B hp hA] using hc

end CubicR_Green68StepanovBlockCoefficients
end

-- Extracted module CubicR_Green68StepanovSquarefreeNonzero; original source SHA256 ef7b7a5cf8e3ae8b60adff55e805d8e383a29bc91830a314ed9b47ede3b250c7
section

/-! Connect the verified Stepanov shifted-support nonvanishing lemma to
a squarefree polynomial over a prime field, by passing to its algebraic
closure and using a simple root. Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68StepanovSquarefreeNonzero
open Polynomial CubicR_Green68StepanovShiftedSupport
variable {K L:Type*} [Field K] [Field L]

lemma blocked_map (p A:ℕ) (P:Polynomial K) (h:Blocked p A P) (g:K→+*L):
    Blocked p A (P.map g) := by
  intro n hn
  rw [coeff_map,h n hn,map_zero]

theorem aux_ne_zero_squarefree (p A s:ℕ) [Fact p.Prime]
    (hAs:A ≤ s) (hsp:s+A ≤ p)
    (P0 P1 f:Polynomial (ZMod p))
    (h0:Blocked p A P0) (h1:Blocked p A P1)
    (h01:P0≠0∨P1≠0)
    (hfp:0 < f.natDegree) (hsf:Squarefree f) :
    P0+P1*f^s≠0 := by
  let L:=AlgebraicClosure (ZMod p)
  let g:ZMod p→+*L:=algebraMap _ _
  have hg:Function.Injective g:=g.injective
  have hdegree:(f.map g).degree≠0:=by
    rw [degree_map_eq_of_injective hg]
    exact ne_of_gt (natDegree_pos_iff_degree_pos.mp hfp)
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root (f.map g) hdegree
  have hf: f≠0:=by intro h; simp [h] at hfp
  have hsep:(f.map g).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsf).map
  have hm:(f.map g).rootMultiplicity a=1:=by
    apply le_antisymm (rootMultiplicity_le_one_of_separable hsep a)
    exact (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff hg).mpr hf)).mpr ha
  have h01':P0.map g≠0∨P1.map g≠0:=h01.imp
    (Polynomial.map_ne_zero_iff hg).mpr (Polynomial.map_ne_zero_iff hg).mpr
  have haux:=aux_ne_zero p A s hAs hsp (P0.map g) (P1.map g) (f.map g)
    (blocked_map p A P0 h0 g) (blocked_map p A P1 h1 g) h01' a hm
  intro h
  apply haux
  simpa using congrArg (Polynomial.map g) h

end CubicR_Green68StepanovSquarefreeNonzero
end

-- Extracted module CubicStepanovParametric; original source SHA256 ae050ff85c1d55dfdd89775288aa8265418596177fed78065a97f2e3cfba2244
section

/-! Elementary weak Stepanov estimate for squarefree polynomials of degree
at most four: the finite homogeneous system has a nonzero auxiliary
polynomial Ψ of degree at most 9p+109, with its first thirteen derivatives
vanishing at every nonzero-square label. All constants are explicit.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68CubicStepanovParametric
open Polynomial Finset
open CubicR_Green68StepanovDerivative
open CubicR_Green68StepanovBlockCoefficients CubicR_Green68StepanovSquarefreeNonzero
open CubicR_Green68StepanovShiftedSupport
variable (p:ℕ) [Fact p.Prime]
private abbrev InType (A B:ℕ) := Fin 2 × Fin A × Fin B
private abbrev OutType (A B K:ℕ) := Σ k:Fin K, Fin (A-1+(B-1)+1+2*k.val)

theorem homogeneous_system_generic {I O:Type*} [Fintype I] [Fintype O]
    (hcount:Fintype.card O < Fintype.card I) (M:O→I→ZMod p) :
    ∃ c:I→ZMod p,c≠0 ∧ ∀ q:O,∑ x:I,c x*M q x=0 := by
  classical
  let F:(I→ZMod p)→(O→ZMod p):=fun a q=>∑ x:I,a x*M q x
  have hc:Fintype.card (O→ZMod p) < Fintype.card (I→ZMod p):=by
    simp only [Fintype.card_fun,ZMod.card]
    exact Nat.pow_lt_pow_right (Fact.out:p.Prime).one_lt hcount
  obtain ⟨a,b,hn,he⟩:=Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨a-b,sub_ne_zero.mpr hn,?_⟩
  intro q
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he q)

variable (A B K:ℕ)

private def halfExp : ℕ := (p-1)/2

private noncomputable def auxiliary (f:Polynomial (ZMod p)) (c:InType A B→ZMod p) :
    Polynomial (ZMod p) :=
  block p A B (fun i j=>c (0,i,j))+
    block p A B (fun i j=>c (1,i,j))*f^(halfExp p)

private noncomputable def constraint (f:Polynomial (ZMod p)) (c:InType A B→ZMod p) (k:ℕ):
    Polynomial (ZMod p) :=
  ∑ x:InType A B,C (c x)*(X^x.2.2.val*T f (x.1.val*halfExp p) x.2.1.val k)

theorem block_degree (c:Fin A→Fin B→ZMod p) :
    (block p A B c).natDegree ≤ A-1+(B-1)*p := by
  classical
  unfold block
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_X_pow]
  have hj' : p*j.val ≤ (B-1)*p := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show j.val ≤ B-1 by omega)
  omega

theorem auxiliary_degree (f:Polynomial (ZMod p)) (c:InType A B→ZMod p)
    (hf:f.natDegree ≤ 3) :
    (auxiliary p A B f c).natDegree ≤ A-1+(B-1)*p+3*halfExp p := by
  unfold auxiliary
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (block_degree p A B _).trans (by omega)
  · exact natDegree_mul_le.trans (Nat.add_le_add (block_degree p A B _) (by simpa [Nat.mul_comm] using natDegree_pow_le_of_le (halfExp p) hf))

theorem array_block_nonzero (A B:ℕ) (hAp:A ≤ p) (c:Fin 2×Fin A×Fin B→ZMod p) (hc:c≠0) :
    block p A B (fun i j=>c (0,i,j))≠0 ∨ block p A B (fun i j=>c (1,i,j))≠0 := by
  classical
  by_contra! h
  apply hc
  funext x
  rcases x with ⟨r,i,j⟩
  have hr:r=0∨r=1:=by omega
  rcases hr with rfl|rfl
  · have he:=block_coeff p A B (Fact.out:Nat.Prime p).pos hAp (fun i j=>c (0,i,j)) i j
    rw [h.1,coeff_zero] at he
    exact he.symm
  · have he:=block_coeff p A B (Fact.out:Nat.Prime p).pos hAp (fun i j=>c (1,i,j)) i j
    rw [h.2,coeff_zero] at he
    exact he.symm

theorem auxiliary_nonzero (hAs:A ≤ halfExp p) (hsp:halfExp p+A ≤ p) (f:Polynomial (ZMod p))
    (c:InType A B→ZMod p) (hc:c≠0)
    (hf:0 < f.natDegree) (hsf:Squarefree f) :
    auxiliary p A B f c≠0 := by
  let P0:=block p A B (fun i j=>c (0,i,j))
  let P1:=block p A B (fun i j=>c (1,i,j))
  have h01:P0≠0∨P1≠0:=array_block_nonzero p A B (by omega) c hc
  exact aux_ne_zero_squarefree p A (halfExp p) hAs
    hsp P0 P1 f
    (block_blocked p A B _) (block_blocked p A B _) h01 hf hsf

theorem constraint_degree (f:Polynomial (ZMod p)) (c:InType A B→ZMod p) (k:ℕ)
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3) :
    (constraint p A B f c k).natDegree ≤ A-1+(B-1)+2*k := by
  classical
  unfold constraint
  apply natDegree_sum_le_of_forall_le
  intro x hx
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_mul_le).trans
  rw [natDegree_X_pow]
  have hd:=recurrence_degree f (x.1.val*halfExp p) x.2.1.val k hpos
  have hm:=Nat.mul_le_mul_left k (show f.natDegree-1 ≤ 2 by omega)
  have hi:=x.2.1.isLt
  have hj:=x.2.2.isLt
  omega

/-- The 1781 scalar equations make thirteen complete recurrence-constraint
polynomials vanish, because higher coefficients vanish by degree. -/
theorem exists_constraint_kernel (f:Polynomial (ZMod p))
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3)
    (hcount:Fintype.card (OutType A B K) < Fintype.card (InType A B)) :
    ∃ c:InType A B→ZMod p,c≠0 ∧ ∀ k:ℕ,k < K→constraint p A B f c k=0 := by
  classical
  let M:OutType A B K→InType A B→ZMod p:=fun q x=>
    (X^x.2.2.val*T f (x.1.val*halfExp p) x.2.1.val q.1.val).coeff q.2.val
  obtain ⟨c,hc,hker⟩:=homogeneous_system_generic p hcount M
  refine ⟨c,hc,?_⟩
  intro k hk
  ext m
  rw [coeff_zero]
  by_cases hm:m < A-1+(B-1)+1+2*k
  · rw [constraint,finsetSum_coeff]
    simp only [coeff_C_mul]
    exact hker ⟨⟨k,hk⟩,⟨m,hm⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((constraint_degree p A B f c k hpos hdeg).trans_lt (by omega))

/-- Expand the auxiliary in the same finite input index used by the kernel. -/
theorem auxiliary_sum (f:Polynomial (ZMod p)) (c:InType A B→ZMod p) :
    auxiliary p A B f c=
      ∑ x:InType A B,C (c x)*X^(x.2.1.val+p*x.2.2.val)*f^(x.1.val*halfExp p) := by
  classical
  simp [auxiliary,block,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_mul]

lemma iter_derivative_sum {ι:Type*} (m:ℕ) (s:Finset ι) (F:ι→Polynomial (ZMod p)) :
    (derivative^[m]) (∑ i∈s,F i)=∑ i∈s,(derivative^[m]) (F i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    apply sum_congr rfl
    intro i hi
    rw [Function.iterate_succ_apply']

lemma iter_derivative_factor (m:ℕ) (G F:Polynomial (ZMod p)) (hG:G.derivative=0) :
    (derivative^[m]) (G*F)=G*(derivative^[m]) F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,hG,zero_mul,zero_add,
      Function.iterate_succ_apply']

lemma derivative_constant_factor (a:ZMod p) (j:ℕ) :
    (C a*X^(p*j)).derivative=0 := by
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow]
  have hz:(p:ZMod p)=0:=CharP.cast_eq_zero (ZMod p) p
  simp [Nat.cast_mul,hz]

lemma pow_p (t:ZMod p) : t^p=t := by
  by_cases ht:t=0
  · simp [ht,(Fact.out:Nat.Prime p).ne_zero]
  · have hp:(p-1)+1=p:=by have hp0:0 < p:=(Fact.out:Nat.Prime p).pos;omega
    calc
      t^p=t^((p-1)+1):=congrArg (fun n:ℕ=>t^n) hp.symm
      _=t:=by rw [pow_succ,ZMod.pow_card_sub_one_eq_one ht,one_mul]

lemma square_half_power (hp:642 ≤ p) (a:ZMod p) (ha:a≠0) (hs:IsSquare a):
    a^(halfExp p)=1 := by
  obtain ⟨y,hy⟩:=hs
  have hy0:y≠0:=by intro h; apply ha; simp [hy,h]
  have hodd:Odd p:=(Fact.out:Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨q,hq⟩:=hodd
  have hpn:2*halfExp p=p-1:=by unfold halfExp;omega
  rw [hy,←sq,←pow_mul,hpn,ZMod.pow_card_sub_one_eq_one hy0]

/-- Evaluate the complete auxiliary derivative against f(t)^k. On a square
label its p-th-power factors reduce to ordinary powers, giving exactly the
constraint polynomial evaluation. -/
theorem weighted_derivative_eval (f:Polynomial (ZMod p)) (c:InType A B→ZMod p)
    (k:ℕ) (t:ZMod p) (hs:(f.eval t)^(halfExp p)=1) :
    (f.eval t)^k*((derivative^[k]) (auxiliary p A B f c)).eval t=
      (constraint p A B f c k).eval t := by
  classical
  rw [auxiliary_sum,iter_derivative_sum,eval_finsetSum,mul_sum,constraint,eval_finsetSum]
  apply sum_congr rfl
  intro x hx
  let i:=x.2.1.val
  let j:=x.2.2.val
  let s:=x.1.val*halfExp p
  have he:(C (c x)*X^(i+p*j)*f^s:Polynomial (ZMod p))=
      (C (c x)*X^(p*j))*(X^i*f^s):=by rw [pow_add];ring
  change (f.eval t)^k*((derivative^[k]) (C (c x)*X^(i+p*j)*f^s)).eval t=
    (C (c x)*(X^j*T f s i k)).eval t
  rw [he,iter_derivative_factor p k _ _ (derivative_constant_factor p (c x) j)]
  have hpj:t^(p*j)=t^j:=by rw [pow_mul,pow_p]
  have hfs:(f.eval t)^s=1:=by dsimp [s]; rw [mul_comm,pow_mul,hs,one_pow]
  have hrec:=congrArg (fun Q:Polynomial (ZMod p)=>Q.eval t)
    (derivative_recurrence f s i k)
  simp only [eval_mul,eval_pow,hfs,one_mul] at hrec
  simp only [eval_mul,eval_C,eval_pow,eval_X,hpj]
  rw [←hrec]
  ring

/-- The complete Stepanov auxiliary exists, nonzero, with thirteen vanishing
derivatives at all nonzero-square labels. -/
theorem exists_auxiliary (hp:642 ≤ p) (hAs:A ≤ halfExp p) (hsp:halfExp p+A ≤ p)
    (hcount:Fintype.card (OutType A B K) < Fintype.card (InType A B))
    (f:Polynomial (ZMod p))
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3) (hsf:Squarefree f) :
    ∃ Ψ:Polynomial (ZMod p),Ψ≠0 ∧ Ψ.natDegree ≤ A-1+(B-1)*p+3*halfExp p ∧
      ∀ t:ZMod p,f.eval t≠0→IsSquare (f.eval t)→
        ∀ k:ℕ,k < K→((derivative^[k]) Ψ).eval t=0 := by
  obtain ⟨c,hc,hker⟩:=exists_constraint_kernel p A B K f hpos hdeg hcount
  refine ⟨auxiliary p A B f c,auxiliary_nonzero p A B hAs hsp f c hc hpos hsf,auxiliary_degree p A B f c hdeg,?_⟩
  intro t ht hs k hk
  have hpow:=square_half_power p hp (f.eval t) ht hs
  have he:=weighted_derivative_eval p A B f c k t hpow
  rw [hker k hk,eval_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht)

end CubicR_Green68CubicStepanovParametric
end

-- Extracted module CubicStepanovAuxiliary; original source SHA256 77df9ef5d57cc8a8bf41f90cc00e99d2ac4ada99a212ee273c53e07b3e63061c
section

/-! Specialized optimized cubic Stepanov auxiliary, using the
parametric proof to avoid elaborating giant finite-index expressions.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68CubicStepanovAuxiliary
open Polynomial
open CubicR_Green68CubicStepanovParametric
variable (p:ℕ) [Fact p.Prime]

theorem exists_auxiliary (hp:642 ≤ p) (f:Polynomial (ZMod p))
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3) (hsf:Squarefree f) :
    ∃ Ψ:Polynomial (ZMod p),Ψ≠0 ∧ Ψ.natDegree ≤ (17*p+635)/2 ∧
      ∀ t:ZMod p,f.eval t≠0→IsSquare (f.eval t)→
        ∀ k:ℕ,k < 15→((derivative^[k]) Ψ).eval t=0 := by
  have hAs:320 ≤ halfExp p:=by unfold halfExp;omega
  have hsp:halfExp p+320 ≤ p:=by unfold halfExp;omega
  have hcount:Fintype.card (OutType 320 8 15) < Fintype.card (InType 320 8):=by
    change Fintype.card CubicR_Green68CubicStepanovKernel.Output < Fintype.card CubicR_Green68CubicStepanovKernel.Input
    rw [CubicR_Green68CubicStepanovKernel.output_card,CubicR_Green68CubicStepanovKernel.input_card]
    decide
  obtain ⟨Ψ,hΨ,hΨdeg,hderiv⟩:=CubicR_Green68CubicStepanovParametric.exists_auxiliary p 320 8 15 hp hAs hsp hcount f hpos hdeg hsf
  refine ⟨Ψ,hΨ,?_ ,hderiv⟩
  unfold halfExp at hΨdeg
  omega

end CubicR_Green68CubicStepanovAuxiliary
end

-- Extracted module CubicStepanovSharp; original source SHA256 4d9a49480abfd9e515a1e14c34c51ab224875560e14830fada99500200132834
section

/-! A self-contained weak quadratic-character estimate for nonconstant
squarefree polynomials of degree at most four over prime fields. The
auxiliary construction gives thirteen-fold roots at the nonzero-square
labels, and the degree bound supplies the exact inequality.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace CubicR_Green68CubicStepanovSharp
open Polynomial Finset
open CubicR_Green68CubicStepanovAuxiliary
variable (p:ℕ) [Fact p.Prime]

private noncomputable def nonzeroSquareLabels (f:Polynomial (ZMod p)):Finset (ZMod p) :=
  univ.filter fun t=>f.eval t≠0 ∧ IsSquare (f.eval t)

/-- Explicit weak Stepanov estimate, uniform for nonconstant squarefree
polynomials of degree at most four. -/
theorem stepanov_square_labels_upper (hp:642 ≤ p) (f:Polynomial (ZMod p))
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3) (hsf:Squarefree f) :
    30*(nonzeroSquareLabels p f).card ≤ 17*p+635 := by
  classical
  obtain ⟨Ψ,hΨ,hΨdeg,hderiv⟩:=exists_auxiliary p hp f hpos hdeg hsf
  let S:=nonzeroSquareLabels p f
  have hmult(t:ZMod p)(ht:t∈S):15 ≤ Ψ.rootMultiplicity t := by
    have ht':f.eval t≠0 ∧ IsSquare (f.eval t):=(mem_filter.mp ht).2
    have hm:14 < Ψ.rootMultiplicity t:=by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hΨ
      · intro m hm
        exact hderiv t ht'.1 ht'.2 m (by omega)
      · intro m hm hm0
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro hcast
        have hd:= (ZMod.natCast_eq_zero_iff m p).mp hcast
        have hle:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
        omega
    omega
  have hbound:15*(nonzeroSquareLabels p f).card ≤ (17*p+635)/2 := by
    calc
      15*(nonzeroSquareLabels p f).card=
        ∑ _t∈S,15:=by simp [S,mul_comm]
      _ ≤ ∑ t∈S,Ψ.rootMultiplicity t:=sum_le_sum (fun t ht=>hmult t ht)
      _ ≤ ∑ t:ZMod p,Ψ.rootMultiplicity t:=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
      _=Ψ.roots.card:=by
        simp only [←count_roots]
        exact Multiset.sum_count_eq_card (fun _ _=>mem_univ _)
      _ ≤ Ψ.natDegree:=card_roots' Ψ
      _ ≤ (17*p+635)/2:=hΨdeg
  omega

end CubicR_Green68CubicStepanovSharp
end

-- Extracted module CubicR_Green68PolynomialSquarePeeling; original source SHA256 f79bf4faf7515a0fb144738945c00045437e7117679624384e436f6484a76907
section

/-! Credit @eetswa7 (AI assisted). A nonzero polynomial over a field
has a squarefree residual factor after peeling off square divisors.
The proof uses strong induction on degree; no factorization algorithm
or extra algebraic hypotheses are required. -/
namespace CubicR_Green68PolynomialSquarePeeling
open Polynomial
variable {K:Type*} [Field K]

theorem squarefree_residual (f:Polynomial K) (hf:f≠0) :
    ∃ s g:Polynomial K,f=s^2*g ∧ s≠0 ∧ g≠0 ∧ Squarefree g ∧ g.natDegree ≤ f.natDegree := by
  suffices h:∀ n:ℕ,∀ f:Polynomial K,f.natDegree=n→f≠0→
      ∃ s g:Polynomial K,f=s^2*g ∧ s≠0 ∧ g≠0 ∧ Squarefree g ∧ g.natDegree ≤ f.natDegree by
    exact h f.natDegree f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    by_cases hsf:Squarefree f
    · exact ⟨1,f,by simp,one_ne_zero,hf,hsf,le_rfl⟩
    · unfold Squarefree at hsf
      push_neg at hsf
      obtain ⟨H,hdiv,hunit⟩:=hsf
      obtain ⟨L,hfac⟩:=hdiv
      have hH:H≠0:=by intro he;apply hf;rw [hfac,he];simp
      have hL:L≠0:=by intro he;apply hf;rw [hfac,he];simp
      have hHp:0 < H.natDegree:=by
        by_contra! h
        have hd:H.natDegree=0:=by omega
        have he:H=C (H.coeff 0):=eq_C_of_natDegree_eq_zero hd
        have hc:H.coeff 0≠0:=by intro h;apply hH;rw [he,h,C_0]
        apply hunit
        rw [he]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      have hd : f.natDegree=2*H.natDegree+L.natDegree := by
        rw [hfac,natDegree_mul (mul_ne_zero hH hH) hL,natDegree_mul hH hH]
        omega
      have hlt : L.natDegree < n := by omega
      obtain ⟨s,g,hsg,hs,hg,hsgfree,hgd⟩:=ih L.natDegree hlt L rfl hL
      refine ⟨H*s,g,?_,mul_ne_zero hH hs,hg,hsgfree,hgd.trans (by omega)⟩
      rw [hfac,hsg]
      ring

end CubicR_Green68PolynomialSquarePeeling

end

-- Extracted module CubicStepanovCurve; original source SHA256 a47cfc1a5d1e92358ae2c951482d2231647f5a7e03ae2a27406b1cc50a6daaad
section

/-! Credit @eetswa7 with OpenAI Dot agents. Cubic-only optimized
elementary Stepanov curve lower bound, including repeated factors. -/
open Finset Polynomial
open scoped Classical
namespace CubicR_Green68CubicStepanovCurve
open CubicR_Green68StepanovTwistLower CubicR_Green68PolynomialSquarePeeling
variable (p:ℕ) [Fact p.Prime]

theorem sharp_curve_squarefree (hp:642 ≤ p) (f:Polynomial (ZMod p))
    (hpos:0 < f.natDegree) (hdeg:f.natDegree ≤ 3) (hsf:Squarefree f):
    13*p ≤ 15*(curve p f).card+725 := by
  classical
  have hK:ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a,ha⟩:=FiniteField.exists_nonsquare hK
  have ha0:a≠0:=by intro h; apply ha; rw [h]; exact IsSquare.zero
  have hdt:=twist_natDegree f a ha0
  have hU:=CubicR_Green68CubicStepanovSharp.stepanov_square_labels_upper p hp (C a*f)
    (by rwa [hdt]) (by rwa [hdt]) (twist_squarefree f a ha0 hsf)
  change 30*(squareLabels (C a*f)).card ≤ 17*p+635 at hU
  rw [twist_nonsquares f a ha] at hU
  have hf:f≠0:=by intro h; simp [h] at hpos
  have hzero:=(zeroLabels_le_degree f hf).trans hdeg
  have hpart:=labels_partition f
  have htwo:(2:ZMod p)≠0:=by
    intro h; have hdiv: p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
    have :=Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hcount:=two_mul_squareLabels_le_curve f htwo
  omega

theorem square_fibre_card (a:ZMod p) :
    ((univ:Finset (ZMod p)).filter fun y=>y^2=a).card ≤ 2:=by
  classical
  let S:=((univ:Finset (ZMod p)).filter fun y=>y^2=a)
  by_cases hs:S.Nonempty
  · obtain ⟨z,hz⟩:=hs
    have hsub:S⊆{z,-z}:=by
      intro y hy
      have hp:(y-z)*(y+z)=0:=by linear_combination (mem_filter.mp hy).2-(mem_filter.mp hz).2
      rcases mul_eq_zero.mp hp with h|h
      · simp [sub_eq_zero.mp h]
      · have he:y= -z:=by linear_combination h
        simp [he]
    exact (card_le_card hsub).trans card_le_two
  · simp [S,not_nonempty_iff_eq_empty.mp hs]

theorem curve_bad_card (f s:Polynomial (ZMod p)) (hs:s≠0):
    ((curve p f).filter fun z=>s.eval z.1=0).card ≤ 2*s.natDegree:=by
  classical
  let B:=(curve p f).filter fun z=>s.eval z.1=0
  let L:=zeroLabels s
  have hsum:B.card=∑ a∈L,(B.filter fun z=>z.1=a).card:=
    card_eq_sum_card_fiberwise (s:=B) (t:=L) (f:=Prod.fst)
      (fun x hx=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  have hbound (a:ZMod p) (ha:a∈L):(B.filter fun z=>z.1=a).card ≤ 2:=by
    let D:=B.filter fun z=>z.1=a
    have hinj:Set.InjOn Prod.snd (D:Set (ZMod p×ZMod p)):=by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    have hsub:D.image Prod.snd⊆(univ:Finset (ZMod p)).filter (fun y=>y^2=f.eval a):=by
      intro y hy
      obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
      have hza:z.1=a:=(mem_filter.mp hz).2
      have hzval:z.2^2=f.eval z.1:=(mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
      exact mem_filter.mpr ⟨mem_univ _,by rwa [hza] at hzval⟩
    rw [←card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (square_fibre_card p (f.eval a))
  calc
    _=∑ a∈L,(B.filter fun z=>z.1=a).card:=hsum
    _ ≤ ∑ _a∈L,2:=sum_le_sum hbound
    _=2*L.card:=by simp [mul_comm]
    _ ≤ 2*s.natDegree:=Nat.mul_le_mul_left _ (zeroLabels_le_degree s hs)

theorem curve_square_peel (f s g:Polynomial (ZMod p)) (hs:s≠0) (he:f=s^2*g):
    (curve p g).card ≤ (curve p f).card+2*s.natDegree:=by
  classical
  let T:=(curve p g).filter fun z=>s.eval z.1≠0
  let mapPt:ZMod p×ZMod p→ZMod p×ZMod p:=fun z=>(z.1,s.eval z.1*z.2)
  have hinj:Set.InjOn mapPt (T:Set (ZMod p×ZMod p)):=by
    intro x hx y hy hxy
    have h1:=congrArg Prod.fst hxy
    change x.1=y.1 at h1
    have h2:=congrArg Prod.snd hxy
    change s.eval x.1*x.2=s.eval y.1*y.2 at h2
    rw [←h1] at h2
    exact Prod.ext h1 (mul_left_cancel₀ (mem_filter.mp hx).2 h2)
  have hsub:T.image mapPt⊆curve p f:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    have hv:x.2^2=g.eval x.1:=(mem_filter.mp (mem_filter.mp hx).1).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (s.eval x.1*x.2)^2=f.eval x.1
    rw [he,eval_mul,eval_pow,mul_pow,hv]
  have hc:=card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  have hp:=card_filter_add_card_filter_not (s:=curve p g) (fun z=>s.eval z.1=0)
  have hb:=curve_bad_card p g s hs
  change ((curve p g).filter fun z=>s.eval z.1=0).card+T.card=(curve p g).card at hp
  omega

theorem cubic_curve_lower (hp:2000 ≤ p) (f:Polynomial (ZMod p)) (hf:f.natDegree=3):
    5*p ≤ 6*(curve p f).card:=by
  classical
  have hf0:f≠0:=by intro h; simp [h] at hf
  obtain ⟨s,g,he,hs,hg,hgs,hgd⟩:=squarefree_residual f hf0
  have hdeg:f.natDegree=2*s.natDegree+g.natDegree:=by
    rw [he,natDegree_mul (pow_ne_zero 2 hs) hg,natDegree_pow]
  have hsp:s.natDegree ≤ 1:=by omega
  have hgp:0 < g.natDegree:=by omega
  have hgd':g.natDegree ≤ 3:=by omega
  have hC:=sharp_curve_squarefree p (by omega) g hgp hgd' hgs
  have hP:=curve_square_peel p f s g hs he
  omega

end CubicR_Green68CubicStepanovCurve
end

-- Extracted module TriangularCubicTail; original source SHA256 8013ff1202aabe26156863cc06f1e51a0cf954657cc06612220786d5162d3016
section
/-! Credit @eetswa7 (AI-assisted, joint optimized Stepanov verification).
A solved actual high-score dense triangular cubic normal graph branch,
with arbitrary GL5 chart and exact original diffuse tail budget. -/
open Finset
open scoped Classical
namespace CubicR_Green68TriangularCubicTail
open CubicR_Green68TriangularCubicPair CubicR_Green68TriangularCubicTransport CubicR_Green68CubicStepanovCurve
open CubicR_Green68MaximalActualThinBand CubicR_Green68AnchoredDirectionCapCore CubicR_Green68ActualAffineSliceNarrow
variable (p:ℕ) [Fact p.Prime]

theorem size_bound (A:Finset (Point p)) (cap:IsCap (K:=K p) A)
    (θ:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ) (hgraph:HasDenseCubicGraph p A θ):
    A.card ≤ 4000000*p^2:=by
  by_cases hp:2000 ≤ p
  · have h2:(2:K p)≠0:=by
      intro h
      have hd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
      exact (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide : 0 < 2) hd)
    have h:=cubic_chart_size p h2 (cubic_curve_lower p hp) A cap θ ht hθ hgraph
    have haux:16*(p^2+2*p+4) ≤ 4000000*p^2:=by
      have hq:p ≤ p^2:=by nlinarith
      have hp2:4 ≤ p^2:=by nlinarith
      omega
    exact h.trans haux
  · have hA:A.card ≤ p^4:=by simpa [Point,ZMod.card] using card_le_univ A
    have hq:p^2 ≤ 4000000:=by nlinarith
    exact hA.trans (by rw [show p^4=p^2*p^2 by ring]; exact Nat.mul_le_mul_right _ hq)

theorem bounded_tail_local (A:Finset (Point p)) (B:Finset (FormP p))
    (C:ℕ) (hC:(A.card:ℤ)*(B.card:ℤ)^2 ≤ (C:ℤ)*(p:ℤ)^8)
    (j:ℕ) (s:ℤ) (hs:0 < s):
    let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
    ((X.card:ℤ)*s^4)^j ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  intro X
  have hXcard:X.card ≤ A.card:=card_le_card (filter_subset _ _)
  have hXcard':(X.card:ℤ) ≤ A.card:=by exact_mod_cast hXcard
  have hp0:1 ≤ (p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hpow:((X.card:ℤ)*s^4) ≤ (C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2:=by
    by_cases he:X.Nonempty
    · obtain ⟨x,hx⟩:=he
      have hscore:s ≤ ∑ h∈B,I p h x:=(mem_filter.mp hx).2
      have hscore' : (∑ h∈B,I p h x) ≤ (B.card:ℤ):=by
        calc
          _ ≤ ∑ _h∈B,(1:ℤ) := sum_le_sum fun h _=>by unfold I; split <;> omega
          _=_:=by simp
      have h4:s^4 ≤ (B.card:ℤ)^4:=pow_le_pow_left₀ hs.le (hscore.trans hscore') 4
      have h1:=mul_le_mul_of_nonneg_right hXcard' (show 0 ≤ s^4 by positivity)
      have h2:=mul_le_mul_of_nonneg_left h4 (show 0 ≤ (A.card:ℤ) by positivity)
      have h3:=mul_le_mul_of_nonneg_right hC (show 0 ≤ (B.card:ℤ)^2 by positivity)
      nlinarith only [h1,h2,h3]
    · have hz:X.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      rw [hz,Nat.cast_zero,zero_mul]
      positivity
  have hpowj:=pow_le_pow_left₀ (show 0 ≤ (X.card:ℤ)*s^4 by positivity) hpow j
  have hmul:=mul_le_mul_of_nonneg_left hp0
    (show 0 ≤ ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j by positivity)
  exact hpowj.trans (by simpa only [mul_one] using hmul)

theorem cubic_graph_diffuse_tail (hp:24 ≤ p)
    (A:Finset (Point p)) (cap:IsCap (K:=K p) A)
    (θ:ℤ) (ht:0 < θ) (hθ:3*(A.card:ℤ) ≤ 4*θ)
    (hgraph:HasDenseCubicGraph p A θ):
    ∃ B⊆R p A θ, (p:ℤ)^3*(A.card:ℤ)^2 ≤ 96*(B.card:ℤ)*θ^2 ∧
      ∀ (j:ℕ), 0 < j → ∀ s:ℤ,0 < s →
        let X:=A.filter fun x=>s ≤ ∑ h∈B,I p h x
        ((X.card:ℤ)*s^4)^j ≤ ((4000000:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  have hsize:=size_bound p A cap θ ht hθ hgraph
  obtain ⟨E,U,e,hholes,hU⟩:=hgraph
  let B:=matchedBand p E U
  have hBcard:B.card=U.card*(p-1):=matchedBand_card p E U
  have hucard:U.card ≤ p^2:=by simpa [Fintype.card_prod,ZMod.card,pow_two] using card_le_univ U
  let q:ℤ:=p
  let n:ℤ:=A.card
  let b:ℤ:=B.card
  let u:ℤ:=U.card
  have hp':24 ≤ q:=by unfold q; exact_mod_cast hp
  have hq0:0 < q:=by omega
  have hn:0 ≤ n:=by positivity
  have hb:0 ≤ b:=by positivity
  have hu':u ≤ q^2:=by unfold u q; exact_mod_cast hucard
  have hm':16*(q^2-u) ≤ q^2:=by
    unfold q u
    have hh:(16:ℤ)*((p^2-U.card:ℕ):ℤ) ≤ (p:ℤ)^2:=by exact_mod_cast hholes
    rwa [Nat.cast_sub hucard,Nat.cast_pow] at hh
  have hb':b=u*(q-1):=by
    unfold b u q
    rw [hBcard,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one]
  have hbu:b ≤ q^3:=by
    have h:=mul_le_mul_of_nonneg_right hu' (show 0 ≤ q-1 by omega)
    rw [hb']
    nlinarith only [h,sq_nonneg q]
  have hbl:q^3 ≤ 2*b:=by
    have hUlow:15*q^2 ≤ 16*u:=by linarith
    have hUlow':15*q^2*(q-1) ≤ 16*u*(q-1):=
      mul_le_mul_of_nonneg_right hUlow (by omega)
    have hqmul:12*q^2 ≤ q^3:=by
      have h:=mul_nonneg (sq_nonneg q) (show 0 ≤ q-12 by omega)
      nlinarith only [h]
    nlinarith only [hUlow',hb',hqmul]
  have hsq:(3*n)^2 ≤ (4*θ)^2:=pow_le_pow_left₀ (by positivity) hθ 2
  have hMass:q^3*n^2 ≤ 96*b*θ^2:=by
    have h1:=mul_le_mul_of_nonneg_right hbl (sq_nonneg n)
    have h2:=mul_le_mul_of_nonneg_left hsq hb
    have hbt:0 ≤ b*θ^2:=by positivity
    nlinarith only [h1,h2,hbt]
  have hnmax:n ≤ 4000000*q^2:=by unfold n q; exact_mod_cast hsize
  have hC:n*b^2 ≤ (4000000:ℤ)*q^8:=by
    have hp2:=pow_le_pow_left₀ hb hbu 2
    have hmul:=mul_le_mul hnmax hp2 (show 0 ≤ b^2 by positivity) (by positivity : 0 ≤ (4000000:ℤ)*q^2)
    nlinarith only [hmul]
  refine ⟨B,matchedBand_subset p A θ E U e ht hθ hU,hMass,?_⟩
  intro j hj s hs
  exact bounded_tail_local p A B 4000000 hC j s hs

end CubicR_Green68TriangularCubicTail
end
/-! Credit @eetswa7 (AI-assisted), with optimized cubic Stepanov and
exact chart/packing proofs. New triangular cubic branch solved.
The cubic graph is genuinely different from the quadratic chart: its homogeneous quadratic ideal is spanned by a²−Uc and b²+aU−Vc (the second has rank five), whereas every pencil member of the two ordinary quadratic graph equations has rank at most four. This observation is explanatory; no chart-distinction assumption is used in the proof.
Residual hypotheses distinguish actual empty top band from positive
uniform bottom incidence with the forced maximal residue mass. -/
open Finset
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1
open CubicR_Green68MaximalActualThinBand CubicR_Green68AnchoredDirectionCapCore
open CubicR_Green68ActualAffineSliceNarrow CubicR_Green68TriangularCubicTransport CubicR_Green68TriangularCubicTail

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

private theorem enlarge (p C L:ℕ) [Fact p.Prime] (hCL:C ≤ L) (B:Finset (FormP p)) (j:ℕ):
    ((C:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ) ≤ ((L:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  have h:(C:ℤ) ≤ L:=by exact_mod_cast hCL
  have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (show 0 ≤ (p:ℤ)^8 by positivity))
    (show 0 ≤ (B.card:ℤ)^2 by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 j) (by positivity)

private def PositiveBottomLevel (p:ℕ) [Fact p.Prime] (A:Finset (Point p)) (t:ℤ):Prop :=
  ∃ k:ℕ, 0 < k ∧ t=(A.card:ℤ)-(p:ℤ)*(k:ℤ) ∧ t+(p:ℤ) ≤ A.card ∧
    ((R p A t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2) <
       (((univ:Finset (FormP p)).filter fun h=>D p A h=t).card:ℤ)*(t+(p:ℤ))^2

/-- The zero-incidence top band is a genuine incidence-free geometry
problem, permitting zero-loss pencil and graph arguments. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    24 ≤ p →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      (∀ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 →
        (p:ℤ) * (((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      3*(A.card:ℤ) ≤ 4*t → ¬HasDenseRegularGraphMirror p A t →
      ¬HasDenseCubicGraph p A t → t=(A.card:ℤ) →
      (∀ h∈R t,hits p A h=0) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

/-- The positive-incidence residual has an attained, positive uniform
bottom hit count k, and exact forced bottom-level multiplicity. This
is stronger data than an unrestricted high-score band. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    24 ≤ p →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      (∀ z : (ZMod p × (Fin 4 → ZMod p)), z≠0 →
        (p:ℤ) * (((R t).filter fun h=>h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      3*(A.card:ℤ) ≤ 4*t → ¬HasDenseRegularGraphMirror p A t →
      ¬HasDenseCubicGraph p A t →
      PositiveBottomLevel p A t →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h∈B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.H2 := by
  classical
  intro h1 h2
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.H2
  intro j hj
  obtain ⟨L1,hL1,f1⟩:=h1 j hj
  obtain ⟨L2,hL2,f2⟩:=h2 j hj
  let L:=4000000+L1+L2
  refine ⟨L,by unfold L; omega,?_⟩
  intro p inst A hcap hlarge hp I D P R good t ht hmax hvar hscale hnc hhi hreg
  have ht0:0 < t:=by have :=ht.1; omega
  by_cases hcubic:HasDenseCubicGraph p A t
  · obtain ⟨B,hB,hBP,hBT⟩:=cubic_graph_diffuse_tail p hp A (canonicalCap p A hcap) t ht0 hhi hcubic
    refine ⟨B,hB,hBP,?_⟩
    intro s hs hhigh X
    exact (hBT j hj s hs).trans (enlarge p 4000000 L (by unfold L; omega) B j)
  · by_cases he:t=(A.card:ℤ)
    · have hzero:∀ h∈R t,hits p A h=0:=by
        intro h hh
        have hscore:t ≤ D h:=(mem_filter.mp hh).2.1
        change t ≤ CubicR_Green68MaximalActualThinBand.D p A h at hscore
        rw [D_hit,he] at hscore
        have hz:(p:ℤ)*(hits p A h:ℤ) ≤ 0:=by linarith only [hscore]
        have hp0:(0:ℤ) < p:=by exact_mod_cast (Fact.out:Nat.Prime p).pos
        have he':(hits p A h:ℤ) ≤ 0:=le_of_mul_le_mul_left (by simpa only [mul_zero] using hz) hp0
        exact_mod_cast (le_antisymm he' (by positivity))
      obtain ⟨B,hB,hBP,hBT⟩:=f1 p A hcap hlarge hp t ht hmax hvar hscale hnc hhi hreg hcubic he hzero
      refine ⟨B,hB,hBP,?_⟩
      intro s hs hhigh X
      exact (hBT s hs hhigh).trans (enlarge p L1 L (by unfold L; omega) B j)
    · have hn:0 < A.card:=by
        have hp0:(0:ℤ) < p:=by exact_mod_cast (Fact.out:Nat.Prime p).pos
        have hp2:0 < 2*(p:ℤ)^2:=mul_pos (by decide) (pow_pos hp0 2)
        have he':0 < (A.card:ℤ):=hp2.trans_le hlarge
        exact_mod_cast he'
      obtain ⟨k,hk,hend⟩:=actual_maximal_endpoint p A t hn ht hmax
      have hk0:0 < k:=by
        by_contra! h
        have hzero:k=0:=by omega
        rw [hzero,Nat.cast_zero,mul_zero,sub_zero] at hk
        exact he hk
      rcases hend with ⟨hcontra,_⟩|⟨hlt,htp,hbottom⟩
      · exact (he hcontra).elim
      · have hbottom' : ((R t).card:ℤ)*(2*(p:ℤ)*t+(p:ℤ)^2) <
          (((univ:Finset (FormP p)).filter fun h=>D h=t).card:ℤ)*(t+(p:ℤ))^2 := hbottom
        obtain ⟨B,hB,hBP,hBT⟩:=f2 p A hcap hlarge hp t ht hmax hvar hscale hnc hhi hreg hcubic ⟨k,hk0,hk,htp,hbottom'⟩
        refine ⟨B,hB,hBP,?_⟩
        intro s hs hhigh X
        exact (hBT s hs hhigh).trans (enlarge p L2 L (by unfold L; omega) B j)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H2_R1
