import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted). Actual rank-three/rank-four geometric branch with verified split normal-pattern exclusion.

-- Verified helper Green68SignedProjectionKernel, original source SHA256 6e61e30db6c8556e792d0fa5e844d0e777cbb9f27dd93e9f1b5324c4f28c2399.
section
/-! Credit @eetswa7 (AI-assisted). Standalone narrow projected-ray kernel.
Copies the exact previously verified vanishing count/rank kernel and
normalized small-rank lemmas from Green68WeightedAffineFourthKernel
and Green68RankThreeAvoidance; extends to arbitrary projected rays. -/
open Finset Submodule
open scoped Classical
namespace Green68QuadH1_SignedProjectionKernel
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V] [Fintype (Module.Dual F V)]
private noncomputable def formScore (f : Module.Dual F V) (v : V) : ℚ :=
  1 - if f v=0 then (Fintype.card F:ℚ) else 0

private noncomputable def spanOf {ι:Type*} (v : ι→V) (s : Finset ι) : Submodule F V :=
  span F (v '' (s:Set ι))

set_option maxHeartbeats 3000000 in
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
      have hle : W≤ LinearMap.ker f := by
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

set_option maxHeartbeats 3000000 in
theorem product_indicator {ι:Type*} (f : Module.Dual F V) (v : ι→V) (s : Finset ι) :
    (∏ i∈s, (if f (v i)=0 then (Fintype.card F:ℚ) else 0)) =
      if ∀i∈s,f (v i)=0 then (Fintype.card F:ℚ)^s.card else 0 := by
  classical
  split_ifs with h
  · calc
      _ = ∏ i∈s,(Fintype.card F:ℚ) := prod_congr rfl (fun i hi=> if_pos (h i hi))
      _ = _ := prod_const _
  · push_neg at h
    obtain ⟨i,hi,hne⟩:=h
    exact prod_eq_zero hi (by simp [hne])

set_option maxHeartbeats 3000000 in
theorem rank_kernel {ι:Type*} (v : ι→V) (s : Finset ι) :
    (∑ f : Module.Dual F V,∏ i∈s,formScore f (v i)) =
      ∑ T∈s.powerset,(-1:ℚ)^T.card*(Fintype.card F:ℚ)^T.card*
        (Fintype.card F:ℚ)^(Module.finrank F V-Module.finrank F (spanOf (F:=F) v T)) := by
  classical
  simp_rw [formScore,prod_sub]
  simp only [prod_const_one,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  calc
    _ = (-1:ℚ)^T.card*(∑ f : Module.Dual F V,∏ i∈T,if f (v i)=0 then (Fintype.card F:ℚ) else 0) := by rw [mul_sum]
    _ = (-1:ℚ)^T.card*((Fintype.card F:ℚ)^T.card*
        (Fintype.card F:ℚ)^(Module.finrank F V-Module.finrank F (spanOf (F:=F) v T))) := by
      congr 1
      simp_rw [product_indicator]
      rw [←sum_filter,sum_const,nsmul_eq_mul,vanishing_count]
      push_cast
      ring
    _ = _ := by ring

set_option maxHeartbeats 3000000 in
theorem normalized_small_rank (f0:Module.Dual F V) (P:Finset V)
    (hP:∀ x∈P,f0 x=1) (hc:P.card≤2) :
    Module.finrank F (spanOf (F:=F) id P)=P.card := by
  classical
  have he : spanOf (F:=F) id P=span F (P:Set V) := by simp [spanOf]
  rw [he]
  by_cases h0:P.card=0
  · rw [card_eq_zero.mp h0]
    simp
  by_cases h1:P.card=1
  · obtain ⟨a,rfl⟩:=card_eq_one.mp h1
    have hn:a≠0:=by intro h; have hh:=hP a (by simp); simp [h] at hh
    rw [Finset.coe_singleton,finrank_span_singleton hn]
    simp
  have h2:P.card=2:=by omega
  obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2
  have ha:f0 a=1:=hP a (by simp)
  have hb:f0 b=1:=hP b (by simp)
  have hLI:LinearIndependent F ![a,b] := by
    rw [LinearIndependent.pair_iff']
    · intro t ht
      have ht1:t=1:=by simpa [ha,hb] using congrArg f0 ht
      exact hab (by simpa [ht1] using ht)
    · intro h
      have hh:=congrArg f0 h
      simp [ha,hb] at hh
  have hset : Set.range ![a,b]={a,b} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · intro hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [Finset.coe_insert,Finset.coe_singleton,←hset,finrank_span_eq_card hLI]
  simp [hab]

set_option maxHeartbeats 3000000 in
theorem normalized_kernel_zero_dim (f0:Module.Dual F V) (P:Finset V)
    (hP:∀ x∈P,f0 x=1) (hP0:P.Nonempty) (hP2:P.card≤2)
    (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,∏ x∈P,formScore f x)=0 := by
  classical
  change (∑ f:Module.Dual F V,∏ x∈P,formScore f (id x))=0
  rw [rank_kernel id P]
  have hr (T:Finset V) (hT:T∈P.powerset):
      Module.finrank F (spanOf (F:=F) id T)=T.card :=
    normalized_small_rank f0 T (fun x hx=> hP x (mem_powerset.mp hT hx))
      ((card_le_card (mem_powerset.mp hT)).trans hP2)
  calc
    _ = ∑ T∈P.powerset,(-1:ℚ)^T.card*(Fintype.card F:ℚ)^(Module.finrank F V) := by
      apply sum_congr rfl
      intro T hT
      rw [hr T hT,mul_assoc,←pow_add]
      congr 2
      have hTc: T.card≤2:=(card_le_card (mem_powerset.mp hT)).trans hP2
      omega
    _ = (∑ T∈P.powerset,(-1:ℚ)^T.card)*(Fintype.card F:ℚ)^(Module.finrank F V) := by rw [sum_mul]
    _ = _ := by
      have h := Finset.prod_sub (fun _ : V=>(1:ℚ)) (fun _=>(1:ℚ)) P
      have hn:0< P.card:=card_pos.mpr hP0
      have hz:(∑ T∈P.powerset,(-1:ℚ)^T.card)=0:=by
        simpa [prod_const,hn.ne',zero_pow,one_pow] using h.symm
      rw [hz,zero_mul]

set_option maxHeartbeats 3000000 in
theorem form_score_square_dim (f:Module.Dual F V) (x:V) :
    formScore f x^2=(2-(Fintype.card F:ℚ))*formScore f x+((Fintype.card F:ℚ)-1) := by
  unfold formScore
  split_ifs <;> ring

set_option maxHeartbeats 3000000 in
theorem first_dim (f0:Module.Dual F V) (x:V) (hx:f0 x=1) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x)=0 := by
  simpa using normalized_kernel_zero_dim f0 {x} (by simpa) (by simp) (by simp) hd

set_option maxHeartbeats 3000000 in
theorem pair_dim (f0:Module.Dual F V) (x y:V) (hx:f0 x=1) (hy:f0 y=1) (hxy:x≠y) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x*formScore f y)=0 := by
  classical
  simpa [hxy] using normalized_kernel_zero_dim f0 {x,y}
    (by simp [hx,hy]) (by simp) (by simp [hxy]) hd

set_option maxHeartbeats 3000000 in
theorem second_dim (f0:Module.Dual F V) (x:V) (hx:f0 x=1) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x^2)=
      (Fintype.card (Module.Dual F V):ℚ)*((Fintype.card F:ℚ)-1) := by
  simp_rw [form_score_square_dim,sum_add_distrib,←mul_sum,first_dim f0 x hx hd,mul_zero,zero_add,
    sum_const,nsmul_eq_mul,card_univ]


/- No reference affine chart is needed: a nonzero projected vector has zero mean. -/
set_option maxHeartbeats 3000000 in
theorem unnormalized_first (x:V) (hx:x≠0) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x)=0:=by
  obtain ⟨f0,hf0⟩:=Module.Projective.exists_dual_eq_one F hx
  exact first_dim f0 x hf0 hd

set_option maxHeartbeats 3000000 in
theorem unnormalized_second (x:V) (hx:x≠0) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x^2)=
      (Fintype.card F:ℚ)^(Module.finrank F V)*((Fintype.card F:ℚ)-1):=by
  obtain ⟨f0,hf0⟩:=Module.Projective.exists_dual_eq_one F hx
  rw [second_dim f0 x hf0 hd,Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
  push_cast
  rfl

set_option maxHeartbeats 3000000 in
theorem unnormalized_independent (x y:V) (hx:x≠0)
    (hy:y∉span F ({x}:Set V)) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x*formScore f y)=0:=by
  have hLI:LinearIndependent F ![x,y]:=(LinearIndependent.pair_iff' hx).mpr
    (fun a ha=> hy (mem_span_singleton.mpr ⟨a,ha⟩))
  obtain ⟨f0,hf0⟩:=Module.exists_dual_forall_apply_eq_one hLI.linearIndepOn_univ
  have h0:f0 x=1:=by simpa using hf0 0 (Set.mem_univ _)
  have h1:f0 y=1:=by simpa using hf0 1 (Set.mem_univ _)
  have hxy:x≠y:=by intro h;apply hy;rw [←h];exact subset_span (Set.mem_singleton _)
  exact pair_dim f0 x y h0 h1 hxy hd

set_option maxHeartbeats 3000000 in
theorem unnormalized_pair (x y:V) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x*formScore f y)=
      if x=0 then (if y=0 then (Fintype.card F:ℚ)^(Module.finrank F V)*((Fintype.card F:ℚ)-1)^2 else 0)
      else if y≠0∧y∈span F ({x}:Set V) then
        (Fintype.card F:ℚ)^(Module.finrank F V)*((Fintype.card F:ℚ)-1) else 0:=by
  classical
  by_cases hx:x=0
  · subst x
    by_cases hy:y=0
    · subst y
      change (∑ f:Module.Dual F V,formScore f 0*formScore f 0)=_
      simp only [formScore,map_zero,if_true,sum_const,nsmul_eq_mul,card_univ]
      rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
      push_cast
      ring
    · simp only [if_true,if_neg hy]
      have hsum:∑ f:Module.Dual F V,formScore f 0*formScore f y=
        (1-(Fintype.card F:ℚ))*(∑ f:Module.Dual F V,formScore f y):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro f hf
        simp [formScore]
      rw [hsum,unnormalized_first y hy hd,mul_zero]
  · rw [if_neg hx]
    by_cases hy:y=0
    · subst y
      simp only [ne_eq,not_true_eq_false,false_and,if_false]
      have hsum:∑ f:Module.Dual F V,formScore f x*formScore f 0=
        (1-(Fintype.card F:ℚ))*(∑ f:Module.Dual F V,formScore f x):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro f hf
        simp [formScore]
        ring
      rw [hsum,unnormalized_first x hx hd,mul_zero]
    · by_cases hs:y∈span F ({x}:Set V)
      · rw [if_pos ⟨hy,hs⟩]
        obtain ⟨a,ha⟩:=mem_span_singleton.mp hs
        have ha0:a≠0:=by intro h;apply hy;rw [←ha,h,zero_smul]
        have hh(f:Module.Dual F V):formScore f y=formScore f x:=by
          rw [←ha]
          simp [formScore,ha0]
        simp_rw [hh,←pow_two]
        exact unnormalized_second x hx hd
      · rw [if_neg (fun hh=> hs hh.2)]
        exact unnormalized_independent x y hx hs hd


end Green68QuadH1_SignedProjectionKernel

end

-- Verified helper Green68SignedGroupedMoment, original source SHA256 c3974f8795ed4571d68eb4329617601228c2539e0bd4e13439aca4413a5f5073.
section
/-! Credit @eetswa7 (AI-assisted). Generic grouped projection moment
for any label function L, no reference chart; uses previously verified
bilinear sum assembly from Green68WeightedFourthSynthesis. -/
namespace Green68QuadH1_SignedGroupedMoment
open Finset Submodule Green68QuadH1_SignedProjectionKernel 
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]
variable {H:Type*} [Fintype H]
set_option maxHeartbeats 3000000 in
theorem bilinear_sum_on {I J L : Type*} (T:Finset L) (A:Finset I) (B:Finset J)
    (u:I→ℚ) (v:J→ℚ) (s:L→I→ℚ) (t:L→J→ℚ) :
    (∑ h∈T,(∑ i∈A,u i*s h i)*(∑ j∈B,v j*t h j)) =
      ∑ i∈A,∑ j∈B,(u i*v j)*(∑ h∈T,s h i*t h j) := by
  classical
  calc
    _ = ∑ h∈T,∑ i∈A,∑ j∈B,(u i*s h i)*(v j*t h j) := by
      simp_rw [sum_mul,mul_sum]
    _ = ∑ i∈A,∑ j∈B,∑ h∈T,(u i*s h i)*(v j*t h j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      ring

set_option maxHeartbeats 3000000 in
theorem bilinear_sum {I J : Type*} (A:Finset I) (B:Finset J)
    (u:I→ℚ) (v:J→ℚ) (s:H→I→ℚ) (t:H→J→ℚ) :
    (∑ h:H,(∑ i∈A,u i*s h i)*(∑ j∈B,v j*t h j)) =
      ∑ i∈A,∑ j∈B,(u i*v j)*(∑ h:H,s h i*t h j) :=
  bilinear_sum_on univ A B u v s t

private noncomputable def score (B:Finset (γ)) (L:γ→V) (f:Module.Dual F V):ℚ:=
  ∑ x∈B,formScore f (L x)

private noncomputable def zeroFibre (B:Finset (γ)) (L:γ→V):Finset (γ):=
  B.filter fun x=> L x=0

private noncomputable def rayFibre (B:Finset (γ)) (L:γ→V) (v:V):Finset (γ):=
  B.filter fun x=> L x≠0∧L x∈span F ({v}:Set V)

set_option maxHeartbeats 3000000 in
theorem score_zero (B:Finset (γ)) (L:γ→V):
    score B L (0:Module.Dual F V)=(1-(Fintype.card F:ℚ))*(B.card:ℚ):=by
  simp only [score,formScore,LinearMap.zero_apply,if_true,sum_const,nsmul_eq_mul]
  ring

set_option maxHeartbeats 3000000 in
theorem score_total (B:Finset (γ)) (L:γ→V) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,score B L f)=
      (1-(Fintype.card F:ℚ))*(Fintype.card F:ℚ)^(Module.finrank F V)*((zeroFibre B L).card:ℚ):=by
  classical
  unfold score
  rw [sum_comm]
  have hh (x:γ):∑ f:Module.Dual F V,formScore f (L x)=
      if L x=0 then (1-(Fintype.card F:ℚ))*(Fintype.card F:ℚ)^(Module.finrank F V) else 0:=by
    by_cases hx:L x=0
    · rw [hx,if_pos rfl]
      simp only [formScore,map_zero,if_true,sum_const,nsmul_eq_mul,card_univ]
      rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
      push_cast
      ring
    · rw [if_neg hx,unnormalized_first _ hx hd]
  simp_rw [hh,←sum_filter,sum_const,nsmul_eq_mul]
  unfold zeroFibre
  ring

set_option maxHeartbeats 3000000 in
theorem nonzero_score_mean (B:Finset (γ)) (L:γ→V) (hd:2≤ Module.finrank F V):
    (∑ f∈(univ:Finset (Module.Dual F V)).erase 0,score B L f)≤
      ((Fintype.card F:ℚ)-1)*(B.card:ℚ):=by
  classical
  have h:=score_total B L hd
  rw [←sum_erase_add _ _ (mem_univ (0:Module.Dual F V)),score_zero] at h
  have hn:0≤((Fintype.card F:ℚ)-1):=sub_nonneg.mpr (by exact_mod_cast (show 1≤ Fintype.card F from Nat.succ_le_of_lt Fintype.card_pos))
  have hneg:(1-(Fintype.card F:ℚ))*(Fintype.card F:ℚ)^(Module.finrank F V)*((zeroFibre B L).card:ℚ)≤0:=by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  linarith only [h,hneg]

set_option maxHeartbeats 3000000 in
theorem score_energy_general (B:Finset (γ)) (L:γ→V)
    (hd:2≤ Module.finrank F V) (C:ℕ)
    (hc:∀v:V,v≠0→(rayFibre (F:=F) B L v).card≤ C):
    (∑ f:Module.Dual F V,(score B L f)^2)≤
      (Fintype.card F:ℚ)^(Module.finrank F V)*((Fintype.card F:ℚ)-1)*
      ((B.card:ℚ)*C+((Fintype.card F:ℚ)-1)*((zeroFibre B L).card:ℚ)^2):=by
  classical
  let q:ℚ:=Fintype.card F
  let c:ℚ:=q^(Module.finrank F V)*(q-1)
  let z:ℚ:=(zeroFibre B L).card
  have hq:1≤ q:=by dsimp [q];exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hc0:0≤ c:=by dsimp [c];exact mul_nonneg (by positivity) (by linarith)
  have hrow (x:γ):
      (∑ y∈B,∑ f:Module.Dual F V,formScore f (L x)*formScore f (L y))≤
      (if L x=0 then z*c*(q-1) else (C:ℚ)*c):=by
    simp_rw [unnormalized_pair _ _ hd]
    by_cases hx:L x=0
    · simp only [hx,if_true]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      dsimp [z,c,q,zeroFibre]
      ring_nf
      exact le_rfl
    · simp only [if_neg hx]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      change ((rayFibre (F:=F) B L (L x)).card:ℚ)*c≤(C:ℚ)*c
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc _ hx) hc0
  have hsum:(∑ f:Module.Dual F V,(score B L f)^2)=
      ∑ x∈B,∑ y∈B,∑ f:Module.Dual F V,formScore f (L x)*formScore f (L y):=by
    simpa [score,pow_two] using
      (bilinear_sum B B (fun _=>(1:ℚ)) (fun _=>(1:ℚ))
        (fun f x=> formScore f (L x)) (fun f x=> formScore f (L x)))
  rw [hsum]
  calc
    _≤∑ x∈B,(if L x=0 then z*c*(q-1) else (C:ℚ)*c):=sum_le_sum (fun x _=> hrow x)
    _≤∑ x∈B,((C:ℚ)*c+(if L x=0 then z*c*(q-1) else 0)):=by
      apply sum_le_sum
      intro x hx
      split_ifs <;> linarith only [show 0≤(C:ℚ)*c by positivity]
    _=c*((B.card:ℚ)*C+(q-1)*z^2):=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
      dsimp [z,zeroFibre]
      ring


end Green68QuadH1_SignedGroupedMoment

end

-- Verified helper Green68SignedRankBudget, original source SHA256 e76535774ee8527cce82a2b96c8f1294283ea13a268f0f9e6e23e9f1c5ac6139.
section

/-! Credit @eetswa7 (AI-assisted). Exact signed missing-fraction budget
in rank three/four, vector representatives (no division by p−1). -/
namespace Green68QuadH1_SignedRankBudget
open Finset Green68QuadH1_SignedGroupedMoment 
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]

set_option maxHeartbeats 3000000 in
theorem rank_four_energy (B:Finset γ) (L:γ→V) (hd:Module.finrank F V=4)
    (hz:(zeroFibre B L).card≤2) (hc:∀v:V,v≠0→(rayFibre (F:=F) B L v).card≤2)
    (hn:2*Fintype.card F≤ B.card):
    (∑ f:Module.Dual F V,(score B L f)^2)≤4*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  let q:ℚ:=Fintype.card F
  let n:ℚ:=B.card
  let z:ℚ:=(zeroFibre B L).card
  have hq:1≤ q:=by dsimp [q];exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hz':z≤2:=by dsimp [z];exact_mod_cast hz
  have hz0:0≤ z:=by dsimp [z];positivity
  have hn':2*q≤ n:=by dsimp [n,q];exact_mod_cast hn
  have h:=score_energy_general B L (by omega) 2 hc
  rw [hd] at h
  change _≤ q^4*(q-1)*(n*2+(q-1)*z^2) at h
  apply h.trans
  calc
    q^4*(q-1)*(n*2+(q-1)*z^2)≤ q^4*q*(n*2+q*2^2):=by
      gcongr
      · linarith
      · linarith
    _=q^5*(2*n+4*q):=by ring
    _≤4*q^5*n:=by
      rw [show 4*q^5*n=q^5*(4*n) by ring]
      gcongr
      linarith

end Green68QuadH1_SignedRankBudget

end

-- Verified helper Green68SignedAffineRankCap, original source SHA256 20fe8d7c3c962965aeb519fc7b35ad79d1fb8f7a01547b2af1ca7a59452604c1.
section

/-! Credit @eetswa7 (AI-assisted). Narrow standalone rank-two and
rank-three affine cap section bounds, using difference directions rather
than the heavier archived secant trace. Predicate/lift are definitionally
identical to the exact project Green68SecantProjectiveCap. -/
namespace Green68QuadH1_SignedAffineRankCap
open Finset Submodule
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
private abbrev X (F:Type*):=Fin 4→F
private abbrev AV (F:Type*):=F×X F
private def liftP (x:X F):AV F:=(1,x)
private def IsCap (A:Finset (X F)):Prop:=
  ∀ a∈A,∀ b∈A,a≠b→∀ t:F,t≠0→t≠1→(1-t)•a+t•b∉A

set_option maxHeartbeats 3000000 in
theorem rank_cap_directions (B:Finset (X F)) (cap:IsCap B)
    (S:Submodule F (AV F)) (hs:∀x∈B,liftP x∈S) (hne:B.Nonempty):
    (B.card-1)*(Fintype.card F-1)≤
      Fintype.card F^(Module.finrank F S-1)-1:=by
  classical
  obtain ⟨x0,hx0⟩:=hne
  let s0:S:=⟨liftP x0,hs x0 hx0⟩
  let f:S→ₗ[F] F:=(LinearMap.fst F F (X F)).comp S.subtype
  have hsurj:Function.Surjective f:=by
    intro a
    refine ⟨a•s0,?_⟩
    simp [f,s0,liftP]
  have hrange:Module.finrank F (LinearMap.range f)=1:=by
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self]
  have hker:Module.finrank F (LinearMap.ker f)=Module.finrank F S-1:=by
    have he:=LinearMap.finrank_range_add_finrank_ker f
    omega
  let P:Finset (X F×F):=(B.erase x0).product ((univ:Finset F).erase 0)
  have hm (a:P):a.val.1∈B.erase x0∧a.val.2∈(univ:Finset F).erase 0:=
    mem_product.mp a.property
  let g:P→LinearMap.ker f:=fun a=>
    ⟨⟨a.val.2•(liftP a.val.1-liftP x0),
       smul_mem S _ (sub_mem (hs _ (mem_erase.mp (hm a).1).2) (hs x0 hx0))⟩,
       by apply LinearMap.mem_ker.mpr; simp [f,liftP]⟩
  have heq (a b:P) (h:g a=g b):
      a.val.2•(a.val.1-x0)=b.val.2•(b.val.1-x0):=
    congrArg (fun z:LinearMap.ker f=>((z.val:S).val).2) h
  have hinj:Function.Injective g:=by
    intro a b h
    have he:=heq a b h
    have ha0:a.val.2≠0:=(mem_erase.mp (hm a).2).1
    have hb0:b.val.2≠0:=(mem_erase.mp (hm b).2).1
    have hax:a.val.1≠x0:=(mem_erase.mp (hm a).1).1
    by_cases hab:a.val.1=b.val.1
    · apply Subtype.ext
      refine Prod.ext hab ?_
      rw [←hab] at he
      exact smul_left_injective F (sub_ne_zero.mpr hax) he
    · let t:=a.val.2/b.val.2
      have ht0:t≠0:=div_ne_zero ha0 hb0
      have hrel:b.val.1-x0=t•(a.val.1-x0):=by
        have hh:b.val.2•(t•(a.val.1-x0))=a.val.2•(a.val.1-x0):=by
          rw [smul_smul,show b.val.2*t=a.val.2 by dsimp [t];field_simp [hb0]]
        exact smul_right_injective _ hb0 (he.symm.trans hh.symm)
      have ht1:t≠1:=by
        intro ht
        rw [ht,one_smul] at hrel
        exact hab (sub_left_inj.mp hrel.symm)
      have hxy:b.val.1=(1-t)•x0+t•a.val.1:=by
        rw [←sub_add_cancel b.val.1 x0,hrel]
        module
      exact False.elim (cap x0 hx0 a.val.1 (mem_erase.mp (hm a).1).2 hax.symm t ht0 ht1
        (hxy ▸ (mem_erase.mp (hm b).1).2))
  have hnonzero (a:P):g a≠0:=by
    intro h
    have he:=congrArg (fun z:LinearMap.ker f=>((z.val:S).val).2) h
    change a.val.2•(a.val.1-x0)=0 at he
    exact (smul_ne_zero (mem_erase.mp (hm a).2).1 (sub_ne_zero.mpr (mem_erase.mp (hm a).1).1)) he
  letI : Finite S := Module.finite_of_finite F
  letI : Fintype S := Fintype.ofFinite _
  letI : Finite (LinearMap.ker f) := Module.finite_of_finite F
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have hsub:P.attach.image g⊆(univ:Finset (LinearMap.ker f)).erase 0:=by
    intro a ha
    obtain ⟨z,hz,rfl⟩:=mem_image.mp ha
    exact mem_erase.mpr ⟨hnonzero z,mem_univ _⟩
  have h:=card_le_card hsub
  rw [card_image_of_injective _ hinj,card_attach,card_erase_of_mem (mem_univ _),card_univ,
    Module.card_eq_pow_finrank (K:=F),hker] at h
  simpa [P,card_product,card_erase_of_mem hx0] using h

set_option maxHeartbeats 3000000 in
theorem cap_rank_two (B:Finset (X F)) (cap:IsCap B) (S:Submodule F (AV F))
    (hS:Module.finrank F S≤2) (hs:∀x∈B,liftP x∈S) (hq:2≤ Fintype.card F):
    B.card≤2:=by
  classical
  by_cases h:B.Nonempty
  · have hh:=rank_cap_directions B cap S hs h
    have hp: Fintype.card F^(Module.finrank F S-1)≤ Fintype.card F^1:=
      Nat.pow_le_pow_right (by omega) (by omega)
    have he:(B.card-1)*(Fintype.card F-1)≤ Fintype.card F-1:=by
      exact hh.trans (Nat.sub_le_sub_right (by simpa using hp) 1)
    have hh':B.card-1≤1:=Nat.le_of_mul_le_mul_right (by simpa using he) (by omega)
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end Green68QuadH1_SignedAffineRankCap

end

-- Verified helper Green68SignedProjectionMoment, original source SHA256 144016b3fb6ffc9b72de733a60563b565b66488106986bcdb6b98a8cb14ce3cb.
section

/-! Credit @eetswa7 (AI-assisted). Actual projected cap moment without
discarding the zero fibre or normalizing to a single chart. -/
namespace Green68QuadH1_SignedProjectionMoment
open Finset Submodule
open Green68QuadH1_SignedAffineRankCap Green68QuadH1_SignedProjectionKernel
open  Green68QuadH1_SignedRankBudget
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

set_option maxHeartbeats 3000000 in
theorem preimage_ray_dimension (L:AV F→ₗ[F] V) (v:V) (hv:v≠0):
    Module.finrank F (Submodule.comap L (span F ({v}:Set V)))≤
      Module.finrank F (LinearMap.ker L)+1:=by
  let S:=Submodule.comap L (span F ({v}:Set V))
  let g:S→ₗ[F] V:=L.comp S.subtype
  have hle:LinearMap.ker L≤ S:=by
    intro z hz
    change L z∈span F ({v}:Set V)
    rw [LinearMap.mem_ker.mp hz]
    exact zero_mem _
  have he:LinearMap.ker g=Submodule.comap S.subtype (LinearMap.ker L):=by
    ext z
    simp [g]
  have hgk:Module.finrank F (LinearMap.ker g)=Module.finrank F (LinearMap.ker L):=by
    rw [he,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  have hgr:LinearMap.range g≤ span F ({v}:Set V):=by
    rintro z ⟨x,rfl⟩
    exact x.property
  have hr:Module.finrank F (LinearMap.range g)≤1:=by
    have h:=Submodule.finrank_mono hgr
    rw [finrank_span_singleton hv] at h
    exact h
  have hh:=LinearMap.finrank_range_add_finrank_ker g
  rw [hgk] at hh
  change Module.finrank F S≤ _
  omega

private def proj (L:AV F→ₗ[F] V) (x:X F):V:=L (liftP x)

private noncomputable def zeroFibre (B:Finset (X F)) (L:AV F→ₗ[F] V):Finset (X F):=
  B.filter fun x=> proj L x=0

private noncomputable def rayFibre (B:Finset (X F)) (L:AV F→ₗ[F] V) (v:V):Finset (X F):=
  B.filter fun x=> proj L x≠0∧proj L x∈span F ({v}:Set V)

set_option maxHeartbeats 3000000 in
theorem zero_bound (B:Finset (X F)) (cap:IsCap (F:=F) B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2):(zeroFibre B L).card≤2:=by
  apply cap_rank_two _ _ (LinearMap.ker L) hk _ (Fintype.one_lt_card)
  · intro a ha b hb hab r hr0 hr1 hc
    exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab r hr0 hr1 (mem_filter.mp hc).1
  · intro x hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hx).2

set_option maxHeartbeats 3000000 in
theorem ray_bound_four (B:Finset (X F)) (cap:IsCap (F:=F) B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤1) (v:V) (hv:v≠0):
    (rayFibre B L v).card≤2:=by
  apply cap_rank_two _ _ (Submodule.comap L (span F ({v}:Set V))) _ _ (Fintype.one_lt_card)
  · intro a ha b hb hab r hr0 hr1 hc
    exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab r hr0 hr1 (mem_filter.mp hc).1
  · have h:=preimage_ray_dimension L v hv
    omega
  · intro x hx
    exact (mem_filter.mp hx).2.2

/- Actual arbitrary cap projection, rank three, no choice of chart. -/
end Green68QuadH1_SignedProjectionMoment

end

-- Verified helper Green68SignedCanonicalBranch, original source SHA256 a781efffb63f7e20a4cc873a0b8affd3d62397868c5d91389fde3766030103a6.
section

/-! Credit @eetswa7 (AI-assisted). Exact canonical rank-three/four
signed-deficit branch and actual low-score H1 tail closure when a
dual subspace is sufficiently filled by the maximal good band.
No claim that such a subspace is forced. -/
namespace Green68QuadH1_SignedCanonicalBranch
open Finset Submodule
open Green68QuadH1_SignedAffineRankCap Green68QuadH1_SignedProjectionKernel
open Green68QuadH1_SignedProjectionMoment
open scoped Classical

section CanonicalDefinitions
variable {F:Type*} [Field F] [Fintype F]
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

end CanonicalDefinitions

end Green68QuadH1_SignedCanonicalBranch

end

-- Verified helper Green68SphereMixedTest, original source SHA256 bf20ef7aa20b3206db715d8c17c7008f516de74091ab51256789e55e0062b8ca.
section

/-! Credit @eetswa7 (AI-assisted). Mixed signed discrepancy against
a rank-four test pattern with at most two points on each nonzero ray.
The exact split sphere supplies the test profile mathematically;
this module verifies the conditional mixed inequality. -/
namespace Green68QuadH1_SphereMixedTest
open Finset Submodule
open Green68QuadH1_SignedProjectionKernel Green68QuadH1_SignedGroupedMoment
open Green68QuadH1_SignedProjectionMoment Green68QuadH1_SignedAffineRankCap
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

private noncomputable def D (A:Finset V) (f:Module.Dual F V):ℚ:=
  score A (id:V→V) f

set_option maxHeartbeats 3000000 in
theorem mixed_total_bound (A B:Finset V) (hd:Module.finrank F V=4)
    (hb0:(0:V)∉B) (hc:∀v:V,v≠0→(rayFibre (F:=F) B id v).card≤2):
    (∑ f:Module.Dual F V,D A f*D B f)≤
      2*(Fintype.card F:ℚ)^4*((Fintype.card F:ℚ)-1)*(A.card:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let C:ℚ:=q^4*(q-1)
  have hq:1≤ q:=by dsimp [q];exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hC:0≤ C:=mul_nonneg (pow_nonneg (by positivity) _) (by linarith)
  have hrow (x:V):
      (∑ y∈B,∑ f:Module.Dual F V,formScore f x*formScore f y)≤2*C:=by
    by_cases hx:x=0
    · have hz:∑ y∈B,∑ f:Module.Dual F V,formScore f x*formScore f y=0:=by
        apply sum_eq_zero
        intro y hy
        have hy0:y≠0:=fun h=> hb0 (h ▸ hy)
        rw [unnormalized_pair x y (by omega),if_pos hx,if_neg hy0]
      rw [hz]
      positivity
    · simp_rw [unnormalized_pair _ _ (by omega:2≤ Module.finrank F V),if_neg hx]
      rw [hd,←sum_filter,sum_const,nsmul_eq_mul]
      change ((rayFibre (F:=F) B id x).card:ℚ)*C≤2*C
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc x hx) hC
  have hs:(∑ f:Module.Dual F V,D A f*D B f)=
      ∑ x∈A,∑ y∈B,∑ f:Module.Dual F V,formScore f x*formScore f y:=by
    simpa [D,score] using
      (bilinear_sum A B (fun _=>(1:ℚ)) (fun _=>(1:ℚ))
        (fun f x=> formScore f x) (fun f x=> formScore f x))
  rw [hs]
  calc
    _≤∑ _x∈A,2*C:=sum_le_sum (fun x _=> hrow x)
    _=_:=by simp [C,q];ring

set_option maxHeartbeats 3000000 in
theorem sphere_profile_upper (A B:Finset V) (hd:Module.finrank F V=4)
    (hq:2≤ Fintype.card F)
    (hb0:(0:V)∉B) (hc:∀v:V,v≠0→(rayFibre (F:=F) B id v).card≤2)
    (hcardB:(B.card:ℚ)=(Fintype.card F:ℚ)^3-(Fintype.card F:ℚ))
    (T:Finset (Module.Dual F V)) (hT: (0:Module.Dual F V)∉T)
    (hprofile:∀f:Module.Dual F V,f≠0→D B f=
      (if f∈T then 2*(Fintype.card F:ℚ)^2 else 0)-
        ((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ))):
    (∑ f∈T,D A f)≤((Fintype.card F:ℚ)-1)*(Fintype.card F:ℚ)^2*(A.card:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let S:Finset (Module.Dual F V):=univ.erase 0
  have hq':2≤ q:=by dsimp [q];exact_mod_cast hq
  have hn:0≤ n:=by dsimp [n];positivity
  have hTS:T⊆S:=by
    intro f hf
    exact mem_erase.mpr ⟨fun h=> hT (h ▸ hf),mem_univ _⟩
  have hmix:=mixed_total_bound A B hd hb0 hc
  rw [←sum_erase_add _ _ (mem_univ (0:Module.Dual F V))] at hmix
  have hzeroA:D A (0:Module.Dual F V)=(1-q)*n:=score_zero A id
  have hzeroB:D B (0:Module.Dual F V)=(1-q)*(q^3-q):=by
    unfold D
    rw [score_zero,hcardB]
  rw [hzeroA,hzeroB] at hmix
  change (∑ f∈S,D A f*D B f)+(1-q)*n*((1-q)*(q^3-q))≤2*q^4*(q-1)*n at hmix
  have hrel:(∑ f∈S,D A f*D B f)=
      2*q^2*(∑ f∈T,D A f)-(q^2+q)*(∑ f∈S,D A f):=by
    have he(f:Module.Dual F V) (hf:f∈S):
        D A f*D B f=(if f∈T then 2*q^2*D A f else 0)-(q^2+q)*D A f:=by
      rw [hprofile f (mem_erase.mp hf).1]
      change D A f*((if f∈T then 2*q^2 else 0)-(q^2+q))=_
      split_ifs <;> ring
    calc
      _=∑ f∈S,((if f∈T then 2*q^2*D A f else 0)-(q^2+q)*D A f):=sum_congr rfl he
      _=_:=by
        rw [sum_sub_distrib,←sum_filter,←mul_sum,←mul_sum]
        congr 2
        have hh:S.filter (fun f=> f∈T)=T:=by ext f; simp [mem_filter]; exact fun hf=> hTS hf
        rw [hh]
  rw [hrel] at hmix
  have hm:∑ f∈S,D A f≤(q-1)*n:=nonzero_score_mean A id (by omega)
  have hb:=mul_le_mul_of_nonneg_left hm (show 0≤ q^2+q by positivity)
  have hU:2*q^2*(∑ f∈T,D A f)≤ q^2*(q-1)*(q^2+q+2)*n:=by
    nlinarith only [hmix,hb]
  have hq2:q^2+q+2≤2*q^2:=by nlinarith only [mul_nonneg (show 0≤ q-2 by linarith) (show 0≤ q+1 by positivity)]
  have hu:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 (show 0≤ q-1 by linarith)) hn
  apply le_of_mul_le_mul_left _ (show 0<2*q^2 by positivity)
  calc
    _≤ _:=hU
    _≤ q^2*((q-1)*(2*q^2)*n):=by
      have hh:=mul_le_mul_of_nonneg_left hu (sq_nonneg q)
      nlinarith only [hh]
    _=_:=by ring

end Green68QuadH1_SphereMixedTest

end

-- Verified helper Green68SphereNearPattern, original source SHA256 5d1185f541e1be1f349d8689021f424199a677cacaaa764d90db6615ac5b8466.
section

/-! Credit @eetswa7 (AI-assisted). Near-full positive split-sphere
test pattern forces a bounded field via the two original scale
constraints. Uses vector representatives. The sphere-profile
hypotheses are explicit; not a general low-score theorem. -/
namespace Green68QuadH1_SphereNearPattern
open Finset Submodule
open Green68QuadH1_SphereMixedTest Green68QuadH1_SignedGroupedMoment Green68QuadH1_SignedRankBudget
open Green68QuadH1_SignedProjectionMoment Green68QuadH1_SignedAffineRankCap
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

set_option maxHeartbeats 3000000 in
theorem bounded_scale (q n t:ℚ) (hq:0< q) (hn:0< n) (ht:0< t)
    (hqt:q*t≤4*n) (hlarge:n^2≤384*q^3*t) (hvar:q*n≤73728*t^2):
    q≤1811939328:=by
  have h1:=mul_le_mul_of_nonneg_left hqt (show 0≤384*q^2 by positivity)
  have hnU:n≤1536*q^2:=by
    apply le_of_mul_le_mul_right _ hn
    nlinarith only [hlarge,h1]
  have hs:=pow_le_pow_left₀ (show 0≤ q*t by positivity) hqt 2
  have h2:=mul_le_mul_of_nonneg_right hvar (sq_nonneg q)
  have h3:=mul_le_mul_of_nonneg_left hs (show 0≤(73728:ℚ) by norm_num)
  have hnL:q^3≤1179648*n:=by
    apply le_of_mul_le_mul_right _ hn
    nlinarith only [h2,h3]
  have h4:=mul_le_mul_of_nonneg_left hnU (show 0≤(1179648:ℚ) by norm_num)
  apply le_of_mul_le_mul_right _ (show 0< q^2 by positivity)
  nlinarith only [hnL,h4]

set_option maxHeartbeats 3000000 in
theorem near_pattern_lower (A:Finset V) (T G:Finset (Module.Dual F V))
    (hG:G⊆T) (t:ℚ) (ht:0< t)
    (hpos:∀f∈G,t≤ D A f)
    (hcard:((Fintype.card F:ℚ)-1)*(Fintype.card F:ℚ)^3/2≤(T.card:ℚ))
    (hnear:(256*73728:ℚ)*((T\G).card:ℚ)≤(T.card:ℚ))
    (hvar:(Fintype.card F:ℚ)*(A.card:ℚ)≤73728*t^2)
    (henergy:(∑ f:Module.Dual F V,(D A f)^2)≤4*(Fintype.card F:ℚ)^5*(A.card:ℚ))
    (hq:2≤ Fintype.card F):
    (T.card:ℚ)*t/2≤∑ f∈T,D A f:=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let M:ℚ:=T.card
  let K:ℚ:=(T\G).card
  let Z:ℚ:=∑ f∈T\G,D A f
  have hq':2≤ q:=by dsimp [q];exact_mod_cast hq
  have hn:0≤ n:=by dsimp [n];positivity
  have hM:0≤ M:=by dsimp [M];positivity
  have hK:0≤ K:=by dsimp [K];positivity
  have hcard':(q-1)*q^3/2≤ M:=hcard
  have hM4:q^4≤4*M:=by
    have hh:=mul_le_mul_of_nonneg_right (show q≤2*(q-1) by linarith) (show 0≤ q^3 by positivity)
    linarith only [hcard',hh]
  have hnear':(256*73728:ℚ)*K≤ M:=hnear
  have hvar':q*n≤73728*t^2:=hvar
  have hE:∑ f∈T\G,(D A f)^2≤4*q^5*n:=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=> sq_nonneg _)).trans henergy
  have hcs:=sum_mul_sq_le_sq_mul_sq (T\G) (fun f=> D A f) (fun _=>(1:ℚ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  change Z^2≤(∑ f∈T\G,(D A f)^2)*K at hcs
  have hZE:Z^2≤4*q^5*n*K:=hcs.trans (mul_le_mul_of_nonneg_right hE hK)
  have hR:16*(4*q^5*n*K)≤ M^2*t^2:=by
    have hh1:=mul_le_mul_of_nonneg_right hnear' (show 0≤ q^5*n by positivity)
    have hh2:=mul_le_mul_of_nonneg_left hvar' (show 0≤ M*q^4 by positivity)
    have hh3:=mul_le_mul_of_nonneg_right hM4 (show 0≤ M*73728*t^2 by positivity)
    nlinarith only [hh1,hh2,hh3]
  have hZ:-(M*t/4)≤ Z:=by
    by_contra! hh
    have hlt:M*t/4< -Z:=by linarith
    have hs:=pow_lt_pow_left₀ hlt (show 0≤ M*t/4 by positivity) (by decide:2≠0)
    nlinarith only [hs,hR,hZE]
  have hGc:(G.card:ℚ)=M-K:=by
    dsimp [M,K]
    rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)]
    ring
  have hGM:(G.card:ℚ)≥3*M/4:=by
    rw [hGc]
    linarith only [hnear',hK]
  have hgs:(G.card:ℚ)*t≤∑ f∈G,D A f:=by
    simpa using (sum_le_sum hpos : (∑ _f∈G,t)≤∑ f∈G,D A f)
  have hsplit:Z+∑ f∈G,D A f=∑ f∈T,D A f:=sum_sdiff hG
  have hgm:=mul_le_mul_of_nonneg_right hGM ht.le
  change M*t/2≤ _
  linarith only [hsplit,hgm,hgs,hZ]

set_option maxHeartbeats 3000000 in
theorem test_pattern_bounded_prime (A B:Finset V) (hd:Module.finrank F V=4)
    (hq:2≤ Fintype.card F) (hn:0< A.card)
    (hb0:(0:V)∉B) (hc:∀v:V,v≠0→(rayFibre (F:=F) B id v).card≤2)
    (hcardB:(B.card:ℚ)=(Fintype.card F:ℚ)^3-(Fintype.card F:ℚ))
    (T G:Finset (Module.Dual F V)) (hT:(0:Module.Dual F V)∉T) (hG:G⊆T)
    (hprofile:∀f:Module.Dual F V,f≠0→D B f=
      (if f∈T then 2*(Fintype.card F:ℚ)^2 else 0)-
        ((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)))
    (t:ℚ) (ht:0< t) (hpos:∀f∈G,t≤ D A f)
    (hcard:((Fintype.card F:ℚ)-1)*(Fintype.card F:ℚ)^3/2≤(T.card:ℚ))
    (hnear:(256*73728:ℚ)*((T\G).card:ℚ)≤(T.card:ℚ))
    (hvar:(Fintype.card F:ℚ)*(A.card:ℚ)≤73728*t^2)
    (hlarge:(A.card:ℚ)^2≤384*(Fintype.card F:ℚ)^3*t)
    (henergy:(∑ f:Module.Dual F V,(D A f)^2)≤4*(Fintype.card F:ℚ)^5*(A.card:ℚ)):
    Fintype.card F≤1811939328:=by
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  have hq':2≤ q:=by dsimp [q];exact_mod_cast hq
  have hn':0< n:=by dsimp [n];exact_mod_cast hn
  have hl:=near_pattern_lower A T G hG t ht hpos hcard hnear hvar henergy hq
  have hu:=sphere_profile_upper A B hd hq hb0 hc hcardB T hT hprofile
  have hcard':(q-1)*q^3/2≤(T.card:ℚ):=hcard
  have h1:=mul_le_mul_of_nonneg_right hcard' (show 0≤ t/2 by positivity)
  have hqt:q*t≤4*n:=by
    apply le_of_mul_le_mul_left _ (show 0<(q-1)*q^2 by exact mul_pos (by linarith) (pow_pos (by linarith) _))
    nlinarith only [h1,hl,hu]
  have hh:=bounded_scale q n t (by positivity) hn' ht hqt hlarge hvar
  dsimp [q] at hh
  exact_mod_cast hh

-- Instance-neutral constructor for the concrete profile and missing cardinality.
set_option maxHeartbeats 3000000 in
theorem test_pattern_bounded_prime_no_decEq (A B:Finset V) (hd:Module.finrank F V=4)
    (hq:2≤ Fintype.card F) (hn:0< A.card)
    (hb0:(0:V)∉B) (hc:∀v:V,v≠0→(rayFibre (F:=F) B id v).card≤2)
    (hcardB:(B.card:ℚ)=(Fintype.card F:ℚ)^3-(Fintype.card F:ℚ))
    (T G:Finset (Module.Dual F V)) (hT:(0:Module.Dual F V)∉T) (hG:G⊆T)
    (hprofilePos:∀f:Module.Dual F V,f≠0→f∈T→D B f=
      2*(Fintype.card F:ℚ)^2-((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)))
    (hprofileNeg:∀f:Module.Dual F V,f≠0→f∉T→D B f=
      -((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)))
    (t:ℚ) (ht:0< t) (hpos:∀f∈G,t≤ D A f)
    (hcard:((Fintype.card F:ℚ)-1)*(Fintype.card F:ℚ)^3/2≤(T.card:ℚ))
    (hnear:(256*73728:ℚ)*((T.card:ℚ)-(G.card:ℚ))≤(T.card:ℚ))
    (hvar:(Fintype.card F:ℚ)*(A.card:ℚ)≤73728*t^2)
    (hlarge:(A.card:ℚ)^2≤384*(Fintype.card F:ℚ)^3*t)
    (henergy:(∑ f:Module.Dual F V,(D A f)^2)≤4*(Fintype.card F:ℚ)^5*(A.card:ℚ)):
    Fintype.card F≤1811939328 :=by
  classical
  have hp:∀f:Module.Dual F V,f≠0→D B f=
      (if f∈T then 2*(Fintype.card F:ℚ)^2 else 0)-
        ((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)):=by
    intro f hf
    by_cases hm:f∈T
    · rw [if_pos hm]
      exact hprofilePos f hf hm
    · rw [if_neg hm,zero_sub]
      exact hprofileNeg f hf hm
  have hh:(256*73728:ℚ)*((T\G).card:ℚ)≤(T.card:ℚ):=by
    rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)]
    exact hnear
  exact test_pattern_bounded_prime A B hd hq hn hb0 hc hcardB T G hT hG hp t ht hpos hcard hh hvar hlarge henergy

set_option maxHeartbeats 3000000 in
theorem affine_cap_energy [Fintype (Module.Dual F (X F))] (A:Finset (X F)) (cap:IsCap A)
    (hn:2*Fintype.card F≤ A.card):
    (∑ f:Module.Dual F (X F),(D A f)^2)≤4*(Fintype.card F:ℚ)^5*(A.card:ℚ):=by
  classical
  let L:AV F→ₗ[F] X F:=LinearMap.snd F F (X F)
  have hdim:Module.finrank F (X F)=4:=by simp
  have hr:LinearMap.range L=⊤:=LinearMap.range_eq_top.mpr (fun x=>⟨(0,x),rfl⟩)
  have hker:Module.finrank F (LinearMap.ker L)=1:=by
    have hAV:Module.finrank F (AV F)=5:=by simp [AV,Module.finrank_prod,hdim]
    have hh:=LinearMap.finrank_range_add_finrank_ker L
    rw [hr,finrank_top,hdim,hAV] at hh
    omega
  have he:proj L=(id:X F→X F):=by funext x;rfl
  have hz:(zeroFibre A (id:X F→X F)).card≤2:=by
    rw [←he]
    exact zero_bound A cap L (by omega)
  have hc:∀v:X F,v≠0→(rayFibre (F:=F) A id v).card≤2:=by
    intro v hv
    rw [←he]
    exact ray_bound_four A cap L (by omega) v hv
  exact rank_four_energy A id hdim hz hc hn

end Green68QuadH1_SphereNearPattern

end

-- Verified helper Green68SplitSphereCount, original source SHA256 1052226c5e2fa681541608d59cde5fea195721900fa2a13aa95ccafd8ef49fcf.
section

/-! Credit @eetswa7 (AI-assisted). Exact split quadratic sphere
cardinality and radial fibres. Sphere itself is NOT a cap. -/
namespace Green68QuadH1_SplitSphereCount
open Finset Submodule Green68QuadH1_SignedGroupedMoment
open scoped Classical
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private def Q (x:Fin 4→F):F:=x 0*x 1+x 2*x 3
private def sphere:Finset (Fin 4→F):=univ.filter fun x=> Q x=1
private def linearSlice (a b c:F):Finset (F×F):=univ.filter fun xy=> a*xy.1+b*xy.2=c

set_option maxHeartbeats 3000000 in
theorem line_card (a b c:F) (hab:a≠0∨b≠0):(linearSlice a b c).card=Fintype.card F:=by
  classical
  rcases hab with ha|hb
  · let f:F→F×F:=fun y=>((c-b*y)/a,y)
    have hinj:Function.Injective f:=fun x y h=> congrArg Prod.snd h
    have hEq:linearSlice a b c=(univ:Finset F).image f:=by
      ext xy
      constructor
      · intro hh
        have h: a*xy.1+b*xy.2=c:=(mem_filter.mp hh).2
        refine mem_image.mpr ⟨xy.2,mem_univ _,Prod.ext ?_ rfl⟩
        dsimp [f]
        field_simp [ha]
        linear_combination -h
      · intro hh
        obtain ⟨y,hy,rfl⟩:=mem_image.mp hh
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        dsimp [f]
        field_simp [ha]
        ring
    rw [hEq,card_image_of_injective _ hinj,card_univ]
  · let f:F→F×F:=fun x=>(x,(c-a*x)/b)
    have hinj:Function.Injective f:=fun x y h=> congrArg Prod.fst h
    have hEq:linearSlice a b c=(univ:Finset F).image f:=by
      ext xy
      constructor
      · intro hh
        have h:a*xy.1+b*xy.2=c:=(mem_filter.mp hh).2
        refine mem_image.mpr ⟨xy.1,mem_univ _,Prod.ext rfl ?_⟩
        dsimp [f]
        field_simp [hb]
        linear_combination -h
      · intro hh
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hh
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        dsimp [f]
        field_simp [hb]
        ring
    rw [hEq,card_image_of_injective _ hinj,card_univ]

set_option maxHeartbeats 3000000 in
theorem sphere_fibre_card (a b:F) (h:(a,b)≠(0,0)):
    ((sphere (F:=F)).filter fun x=>(x 0,x 2)=(a,b)).card=Fintype.card F:=by
  classical
  let f:F×F→Fin 4→F:=fun yz=>![a,yz.1,b,yz.2]
  have hinj:Function.Injective f:=by
    intro x y he
    exact Prod.ext (congrFun he 1) (congrFun he 3)
  have hEq:((sphere (F:=F)).filter fun x=>(x 0,x 2)=(a,b))=(linearSlice a b 1).image f:=by
    ext x
    constructor
    · intro hx
      have hh:Q x=1:=(mem_filter.mp (mem_filter.mp hx).1).2
      have h0:x 0=a:=congrArg Prod.fst (mem_filter.mp hx).2
      have h2:x 2=b:=congrArg Prod.snd (mem_filter.mp hx).2
      refine mem_image.mpr ⟨(x 1,x 3),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa [Q,h0,h2] using hh
      · funext i
        fin_cases i <;> simp [f,h0,h2]
    · intro hx
      obtain ⟨yz,hy,rfl⟩:=mem_image.mp hx
      have hh:=(mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [Q,f] using hh⟩,rfl⟩
  rw [hEq,card_image_of_injective _ hinj]
  apply line_card
  by_contra! he
  exact h (Prod.ext he.1 he.2)

set_option maxHeartbeats 3000000 in
theorem sphere_card:(sphere (F:=F)).card=Fintype.card F^3-Fintype.card F:=by
  classical
  let U:Finset (F×F):=univ.erase (0,0)
  have hsub:∀x∈sphere (F:=F),(x 0,x 2)∈U:=by
    intro x hx
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro he
    have h0:x 0=0:=congrArg Prod.fst he
    have h2:x 2=0:=congrArg Prod.snd he
    have hh:=(mem_filter.mp hx).2
    simp [Q,h0,h2] at hh
  rw [card_eq_sum_card_fiberwise hsub]
  calc
    _=∑ _v∈U,Fintype.card F:=sum_congr rfl (fun v hv=> sphere_fibre_card v.1 v.2 (by simpa using (mem_erase.mp hv).1))
    _=_:=by
      simp [U,card_erase_of_mem (mem_univ _),Fintype.card_prod]
      have hp:0< Fintype.card F:=Fintype.card_pos
      rw [Nat.sub_mul]
      ring

set_option maxHeartbeats 3000000 in
theorem sphere_zero : (0:Fin 4→F)∉sphere (F:=F):=by
  intro h
  have hh:Q (0:Fin 4→F)=1:=(mem_filter.mp h).2
  change (0:F)*0+0*0=1 at hh
  simp at hh

set_option maxHeartbeats 3000000 in
theorem Q_smul (a:F) (x:Fin 4→F):Q (a•x)=a^2*Q x:=by
  simp [Q]
  ring

set_option maxHeartbeats 3000000 in
theorem sphere_radial_bound (v:Fin 4→F) (hv:v≠0):
    (rayFibre (F:=F) (sphere (F:=F)) id v).card≤2:=by
  classical
  let U:=(sphere (F:=F)).filter fun x=> x≠0∧x∈span F ({v}:Set (Fin 4→F))
  have hEq:U=rayFibre (F:=F) (sphere (F:=F)) id v:=by
    ext x
    simp [U,rayFibre]
  rw [←hEq]
  by_cases he:U.Nonempty
  · obtain ⟨x,hx⟩:=he
    have hxray:x∈span F ({v}:Set (Fin 4→F)):=(mem_filter.mp hx).2.2
    obtain ⟨b,hb⟩:=mem_span_singleton.mp hxray
    have hX:Q x=1:=(mem_filter.mp (mem_filter.mp hx).1).2
    have hx0:x≠0:=(mem_filter.mp hx).2.1
    have hb0:b≠0:=by intro h;apply hx0;rw [←hb,h,zero_smul]
    have hQv:Q v≠0:=by
      intro h
      rw [←hb,Q_smul,h,mul_zero] at hX
      exact zero_ne_one hX
    have hsub:U⊆{x,-x}:=by
      intro y hy
      have hyray:y∈span F ({v}:Set (Fin 4→F)):=(mem_filter.mp hy).2.2
      obtain ⟨a,ha⟩:=mem_span_singleton.mp hyray
      have hY:Q y=1:=(mem_filter.mp (mem_filter.mp hy).1).2
      rw [←ha,Q_smul] at hY
      rw [←hb,Q_smul] at hX
      have hsq:a^2=b^2:=mul_right_cancel₀ hQv (hY.trans hX.symm)
      have hmul:(a-b)*(a+b)=0:=by linear_combination hsq
      rcases mul_eq_zero.mp hmul with hh|hh
      · have h:=sub_eq_zero.mp hh
        exact mem_insert.mpr (Or.inl (by rw [←ha,←hb,h]))
      · have h:a= -b:=eq_neg_of_add_eq_zero_left hh
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [←ha,←hb,h,neg_smul])))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

end Green68QuadH1_SplitSphereCount

end

-- Verified helper Green68SplitSphereLevel, original source SHA256 3f25ac67d11295dd59efceca6d106365ca04540be585f621696fb72841a7cfd6.
section

/-! Credit @eetswa7 (AI-assisted). Exact split quadratic level counts
and product fibres, including the isotropic level. -/
namespace Green68QuadH1_SplitSphereLevel
open Finset Green68QuadH1_SplitSphereCount
open scoped Classical
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private def level (c:F):Finset (Fin 4→F):=univ.filter fun x=> Q x=c

set_option maxHeartbeats 3000000 in
theorem level_fibre_card (c a b:F) (h:(a,b)≠(0,0)):
    ((level c).filter fun x=>(x 0,x 2)=(a,b)).card=Fintype.card F:=by
  classical
  let f:F×F→Fin 4→F:=fun yz=>![a,yz.1,b,yz.2]
  have hinj:Function.Injective f:=by
    intro x y he
    exact Prod.ext (congrFun he 1) (congrFun he 3)
  have hEq:((level c).filter fun x=>(x 0,x 2)=(a,b))=(linearSlice a b c).image f:=by
    ext x
    constructor
    · intro hx
      have hh:Q x=c:=(mem_filter.mp (mem_filter.mp hx).1).2
      have h0:x 0=a:=congrArg Prod.fst (mem_filter.mp hx).2
      have h2:x 2=b:=congrArg Prod.snd (mem_filter.mp hx).2
      refine mem_image.mpr ⟨(x 1,x 3),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa [Q,h0,h2] using hh
      · funext i
        fin_cases i <;> simp [f,h0,h2]
    · intro hx
      obtain ⟨yz,hy,rfl⟩:=mem_image.mp hx
      have hh:=(mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [Q,f] using hh⟩,rfl⟩
  rw [hEq,card_image_of_injective _ hinj]
  apply line_card
  by_contra! he
  exact h (Prod.ext he.1 he.2)

set_option maxHeartbeats 3000000 in
theorem level_zero_fibre (c:F):
    ((level c).filter fun x=>(x 0,x 2)=((0,0):F×F)).card=
      if c=0 then Fintype.card F^2 else 0:=by
  classical
  by_cases hc:c=0
  · subst c
    rw [if_pos rfl]
    let f:F×F→Fin 4→F:=fun yz=>![0,yz.1,0,yz.2]
    have hi:Function.Injective f:=fun x y he=> Prod.ext (congrFun he 1) (congrFun he 3)
    have hEq:((level (0:F)).filter fun x=>(x 0,x 2)=((0,0):F×F))=(univ:Finset (F×F)).image f:=by
      ext x
      constructor
      · intro hx
        have h0:x 0=0:=congrArg Prod.fst (mem_filter.mp hx).2
        have h2:x 2=0:=congrArg Prod.snd (mem_filter.mp hx).2
        refine mem_image.mpr ⟨(x 1,x 3),mem_univ _,?_⟩
        funext i
        fin_cases i <;> simp [f,h0,h2]
      · intro hx
        obtain ⟨yz,hy,rfl⟩:=mem_image.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp [Q,f]⟩,rfl⟩
    rw [hEq,card_image_of_injective _ hi,card_univ,Fintype.card_prod,pow_two]
  · rw [if_neg hc]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h0:x 0=0:=congrArg Prod.fst (mem_filter.mp hx).2
    have h2:x 2=0:=congrArg Prod.snd (mem_filter.mp hx).2
    have h:Q x=c:=(mem_filter.mp (mem_filter.mp hx).1).2
    rw [Q,h0,h2,zero_mul,zero_mul,zero_add] at h
    exact hc h.symm

set_option maxHeartbeats 3000000 in
theorem level_card (c:F):(level c).card=Fintype.card F^3-Fintype.card F+
    (if c=0 then Fintype.card F^2 else 0):=by
  classical
  rw [show (level c).card=∑ ab:F×F,((level c).filter fun x=>(x 0,x 2)=ab).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→F=>(x 0,x 2)) (fun _ _=> mem_univ _)]
  rw [←sum_erase_add _ _ (mem_univ ((0,0):F×F)),level_zero_fibre]
  have hh:∑ ab∈(univ:Finset (F×F)).erase (0,0),((level c).filter fun x=>(x 0,x 2)=ab).card=
      Fintype.card F^3-Fintype.card F:=by
    calc
      _=∑ _ab∈(univ:Finset (F×F)).erase (0,0),Fintype.card F:=
        sum_congr rfl (fun ab hab=> level_fibre_card c ab.1 ab.2 (by simpa using (mem_erase.mp hab).1))
      _=_:=by
        simp [card_erase_of_mem (mem_univ _),Fintype.card_prod]
        rw [Nat.sub_mul]
        ring
  rw [hh]

private def mulSlice (d:F):Finset (F×F):=univ.filter fun yz=> yz.1*yz.2=d

set_option maxHeartbeats 3000000 in
theorem mul_nonzero_card (d:F) (hd:d≠0):(mulSlice d).card=Fintype.card F-1:=by
  classical
  let f:F→F×F:=fun y=>(y,d/y)
  have hi:Function.Injective f:=fun _ _ h=> congrArg Prod.fst h
  have he:mulSlice d=((univ:Finset F).erase 0).image f:=by
    ext yz
    constructor
    · intro hy
      have hh:yz.1*yz.2=d:=(mem_filter.mp hy).2
      have hz:yz.1≠0:=by intro h;apply hd;rw [h,zero_mul] at hh;exact hh.symm
      refine mem_image.mpr ⟨yz.1,mem_erase.mpr ⟨hz,mem_univ _⟩,Prod.ext rfl ?_⟩
      dsimp [f]
      field_simp [hz]
      linear_combination -hh
    · intro hy
      obtain ⟨y,hy0,rfl⟩:=mem_image.mp hy
      have hz:y≠0:=(mem_erase.mp hy0).1
      exact mem_filter.mpr ⟨mem_univ _,by dsimp [f];field_simp [hz]⟩
  rw [he,card_image_of_injective _ hi,card_erase_of_mem (mem_univ _),card_univ]

set_option maxHeartbeats 3000000 in
theorem mul_zero_card:(mulSlice (0:F)).card=2*Fintype.card F-1:=by
  classical
  let A:Finset (F×F):=univ.image (fun z:F=>(0,z))
  let B:Finset (F×F):=(univ.erase 0).image (fun y:F=>(y,0))
  have hA:A.card=Fintype.card F:=by
    rw [show A=univ.image (fun z:F=>(0,z)) from rfl,card_image_of_injective _ (fun x y h=> congrArg Prod.snd h),card_univ]
  have hB:B.card=Fintype.card F-1:=by
    rw [show B=(univ.erase 0).image (fun y:F=>(y,0)) from rfl,
      card_image_of_injective _ (fun x y h=> congrArg Prod.fst h),card_erase_of_mem (mem_univ _),card_univ]
  have hd:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z,hz,hx⟩:=mem_image.mp hx
    obtain ⟨y,hy,hy'⟩:=mem_image.mp hy
    exact (mem_erase.mp hy).1 (congrArg Prod.fst (hy'.trans hx.symm))
  have he:mulSlice (0:F)=A∪B:=by
    ext x
    constructor
    · intro hx
      have hh:x.1*x.2=0:=(mem_filter.mp hx).2
      by_cases h0:x.1=0
      · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x.2,mem_univ _,Prod.ext h0.symm rfl⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x.1,mem_erase.mpr ⟨h0,mem_univ _⟩,
          Prod.ext rfl ((mul_eq_zero.mp hh).resolve_left h0).symm⟩))
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _,by simp⟩
      · obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _,by simp⟩
  rw [he,card_union_of_disjoint hd,hA,hB]
  have hp:0< Fintype.card F:=Fintype.card_pos
  omega

set_option maxHeartbeats 3000000 in
theorem mul_card (d:F):(mulSlice d).card=(Fintype.card F-1)+(if d=0 then Fintype.card F else 0):=by
  by_cases hd:d=0
  · subst d
    rw [if_pos rfl,mul_zero_card]
    have hp:0< Fintype.card F:=Fintype.card_pos
    omega
  · rw [if_neg hd,mul_nonzero_card d hd,add_zero]

end Green68QuadH1_SplitSphereLevel

end

-- Verified helper Green68SplitSphereHyperplane, original source SHA256 fc0323a66bf3eb669bd99fcb5e17dc96e0c58238a856fafef777ebd72494d819.
section

/-! Credit @eetswa7 (AI-assisted). Exact split sphere hyperplane intersections. -/
namespace Green68QuadH1_SplitSphereHyperplane
open Finset Green68QuadH1_SplitSphereCount Green68QuadH1_SplitSphereLevel
open scoped Classical
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private def dot (a x:Fin 4→F):F:=a 0*x 0+a 1*x 1+a 2*x 2+a 3*x 3

private def hit (a:Fin 4→F):Finset (Fin 4→F):=sphere.filter fun x=> dot a x=0

private def P (a:Fin 4→F) (t:F):F:=1+Q a/(a 0)^2*t^2

private def pack (a:Fin 4→F) (t:F) (yz:F×F):Fin 4→F:=
  ![-(a 1*t+a 2*(yz.1+a 3/a 0*t)+a 3*(yz.2+a 2/a 0*t))/a 0,t,
    yz.1+a 3/a 0*t,yz.2+a 2/a 0*t]

set_option maxHeartbeats 3000000 in
theorem dot_pack (a:Fin 4→F) (ha:a 0≠0) (t:F) (yz:F×F):dot a (pack a t yz)=0:=by
  simp [dot,pack]
  field_simp [ha]
  ring

set_option maxHeartbeats 3000000 in
theorem Q_pack (a:Fin 4→F) (ha:a 0≠0) (t:F) (yz:F×F):
    Q (pack a t yz)=yz.1*yz.2-Q a/(a 0)^2*t^2:=by
  simp [Q,pack]
  field_simp [ha]
  ring

set_option maxHeartbeats 3000000 in
theorem hit_fibre (a:Fin 4→F) (ha:a 0≠0) (t:F):
    ((hit a).filter fun x=> x 1=t).card=(mulSlice (P a t)).card:=by
  classical
  have hi:Function.Injective (pack a t):=by
    intro yz yz' h
    have h2:=congrFun h 2
    have h3:=congrFun h 3
    simp [pack] at h2 h3
    exact Prod.ext h2 h3
  have he:((hit a).filter fun x=> x 1=t)=(mulSlice (P a t)).image (pack a t):=by
    ext x
    constructor
    · intro hx
      have h1:x 1=t:=(mem_filter.mp hx).2
      have hd:dot a x=0:=(mem_filter.mp (mem_filter.mp hx).1).2
      have hQ:Q x=1:=(mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      let yz:F×F:=(x 2-a 3/a 0*t,x 3-a 2/a 0*t)
      have hp:pack a t yz=x:=by
        funext i
        fin_cases i
        · simp [pack,yz]
          simp [dot,h1] at hd
          field_simp [ha]
          linear_combination -hd
        · simpa [pack] using h1.symm
        · simp [pack,yz]
        · simp [pack,yz]
      refine mem_image.mpr ⟨yz,mem_filter.mpr ⟨mem_univ _,?_⟩,hp⟩
      have hh:=Q_pack a ha t yz
      rw [hp,hQ] at hh
      unfold P
      linear_combination -hh
    · intro hx
      obtain ⟨yz,hy,hx'⟩:=mem_image.mp hx
      have hz:yz.1*yz.2=P a t:=(mem_filter.mp hy).2
      rw [←hx']
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,dot_pack a ha t yz⟩,?_⟩
      · rw [Q_pack a ha,hz,P];ring
      · simp [pack]
  rw [he,card_image_of_injective _ hi]

private def roots (a:Fin 4→F):Finset F:=univ.filter fun t=> P a t=0

set_option maxHeartbeats 3000000 in
theorem hit_card_pivot (a:Fin 4→F) (ha:a 0≠0):
    (hit a).card=Fintype.card F*(Fintype.card F-1)+Fintype.card F*(roots a).card:=by
  classical
  rw [show (hit a).card=∑ t:F,((hit a).filter fun x=> x 1=t).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→F=> x 1) (fun _ _=> mem_univ _)]
  simp_rw [hit_fibre a ha,mul_card,sum_add_distrib]
  rw [sum_const,card_univ,nsmul_eq_mul,←sum_filter]
  simp [roots,mul_comm]

set_option maxHeartbeats 3000000 in
theorem roots_card (a:Fin 4→F) (ha:a 0≠0) (h2:(2:F)≠0):
    (roots a).card=if Q a=0 ∨ ¬IsSquare (-Q a) then 0 else 2:=by
  classical
  by_cases hQ:Q a=0
  · rw [if_pos (Or.inl hQ)]
    simp [roots,P,hQ]
  by_cases hsq:IsSquare (-Q a)
  · rw [if_neg (by simp [hQ,hsq])]
    obtain ⟨e,he⟩:=hsq
    have he0:e≠0:=by intro h;apply hQ;simpa [h] using he
    have ht0:a 0/e≠0:=div_ne_zero ha he0
    have heq:roots a={a 0/e,-(a 0/e)}:=by
      ext t
      simp only [roots,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro ht
        have hh:(e*t-a 0)*(e*t+a 0)=0:=by
          unfold P at ht
          field_simp [ha] at ht
          linear_combination -ht - t^2*he
        rcases mul_eq_zero.mp hh with h|h
        · left;field_simp [he0];linear_combination h
        · right;field_simp [he0];linear_combination h
      · intro ht
        rcases ht with h|h <;> rw [h] <;> unfold P <;> field_simp [ha,he0] <;> linear_combination -he
    rw [heq,card_insert_of_notMem]
    · simp
    · simp only [mem_singleton]
      intro hh
      apply h2
      have hmul:(2:F)*(a 0/e)=0:=by linear_combination hh
      exact (mul_eq_zero.mp hmul).resolve_right ht0
  · rw [if_pos (Or.inr hsq)]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hh:P a t=0:=(mem_filter.mp ht).2
    have ht0:t≠0:=by intro h;simpa [P,h] using hh
    apply hsq
    refine ⟨a 0/t,?_⟩
    unfold P at hh
    field_simp [ha] at hh
    field_simp [ht0]
    linear_combination -hh

end Green68QuadH1_SplitSphereHyperplane

end

-- Verified helper Green68SplitSphereDualProfile, original source SHA256 c2012a8b3a94b3d85bd5efb9727932a4c9462133e49f06432925c9de19ab086e.
section

/-! Credit @eetswa7 (AI-assisted). Exact positive central hyperplane pattern. -/
namespace Green68QuadH1_SplitSphereDualProfile
open Finset Green68QuadH1_SplitSphereCount Green68QuadH1_SplitSphereLevel Green68QuadH1_SplitSphereHyperplane
open Green68QuadH1_SphereMixedTest Green68QuadH1_SignedGroupedMoment Green68QuadH1_SignedProjectionKernel
open scoped Classical
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private def s01 (x:Fin 4→F):Fin 4→F:=![x 1,x 0,x 2,x 3]
private def sb (x:Fin 4→F):Fin 4→F:=![x 2,x 3,x 0,x 1]
private def s03 (x:Fin 4→F):Fin 4→F:=![x 3,x 2,x 1,x 0]

set_option maxHeartbeats 3000000 in
theorem perm_hit (s:(Fin 4→F)→(Fin 4→F)) (hs:Function.Involutive s)
    (hQ:∀x,Q (s x)=Q x) (hd:∀x y,dot (s x) (s y)=dot x y) (a:Fin 4→F):
    (hit (s a)).card=(hit a).card:=by
  classical
  have he:hit (s a)=(hit a).image s:=by
    ext x
    constructor
    · intro hx
      refine mem_image.mpr ⟨s x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,hs x⟩
      · rw [hQ];exact (mem_filter.mp (mem_filter.mp hx).1).2
      · have hh:=hd a (s x)
        rw [hs x] at hh
        rw [←hh];exact (mem_filter.mp hx).2
    · intro hx
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [hQ];exact (mem_filter.mp (mem_filter.mp hy).1).2
      · rw [hd];exact (mem_filter.mp hy).2
  rw [he,card_image_of_injective _ hs.injective]

set_option maxHeartbeats 3000000 in
theorem hit_card (a:Fin 4→F) (ha:a≠0) (h2:(2:F)≠0):
    (hit a).card=Fintype.card F*(Fintype.card F-1)+Fintype.card F*(if Q a=0∨¬IsSquare (-Q a) then 0 else 2):=by
  classical
  have pivot (x:Fin 4→F) (hx:x 0≠0):
      (hit x).card=Fintype.card F*(Fintype.card F-1)+Fintype.card F*(if Q x=0∨¬IsSquare (-Q x) then 0 else 2):=by
    rw [hit_card_pivot x hx,roots_card x hx h2]
  by_cases h0:a 0≠0
  · exact pivot a h0
  by_cases h1:a 1≠0
  · have h:=perm_hit s01 (by intro x;funext i;fin_cases i <;> rfl)
        (by intro x;simp [Q,s01];ring) (by intro x y;simp [dot,s01];ring) a
    rw [←h, pivot (s01 a) (by simpa [s01] using h1)]
    congr 2
    simp [Q,s01,mul_comm]
  by_cases h3:a 2≠0
  · have h:=perm_hit sb (by intro x;funext i;fin_cases i <;> rfl)
        (by intro x;simp [Q,sb];ring) (by intro x y;simp [dot,sb];ring) a
    rw [←h, pivot (sb a) (by simpa [sb] using h3)]
    congr 2
    simp [Q,sb,add_comm]
  have h4:a 3≠0:=by
    intro hh;apply ha;funext i;fin_cases i <;> simp_all
  have h:=perm_hit s03 (by intro x;funext i;fin_cases i <;> rfl)
      (by intro x;simp [Q,s03];ring) (by intro x y;simp [dot,s03];ring) a
  rw [←h,pivot (s03 a) (by simpa [s03] using h4)]
  congr 2
  simp [Q,s03,mul_comm,add_comm]

private def posVec:Finset (Fin 4→F):=univ.filter fun a=> a≠0∧(Q a=0∨¬IsSquare (-Q a))

private def toDual (a:Fin 4→F):Module.Dual F (Fin 4→F) where
  toFun:=dot a
  map_add' x y:=by simp [dot];ring
  map_smul' s x:=by simp [dot];ring

set_option maxHeartbeats 3000000 in
theorem toDual_inj:Function.Injective (toDual (F:=F)):=by
  intro a b h
  funext i
  have he:=congrArg (fun f:Module.Dual F (Fin 4→F)=> f (Pi.single i 1)) h
  fin_cases i <;> simpa [toDual,dot,Pi.single_apply] using he

set_option maxHeartbeats 3000000 in
theorem toDual_surj:Function.Surjective (toDual (F:=F)):=by
  intro f
  refine ⟨fun i=> f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  change dot (fun i=> f (Pi.single i 1)) x=f x
  have hx:x=x 0•Pi.single 0 1+x 1•Pi.single 1 1+x 2•Pi.single 2 1+x 3•Pi.single 3 1:=by
    funext i;fin_cases i <;> simp [Pi.single_apply]
  conv_rhs=> rw [hx]
  simp [dot,mul_comm]

set_option maxHeartbeats 3000000 in
theorem toDual_zero:toDual (0:Fin 4→F)=0:=by ext x;simp [toDual,dot]

private noncomputable def T:Finset (Module.Dual F (Fin 4→F)):=posVec.image toDual

set_option maxHeartbeats 3000000 in
theorem T_zero:(0:Module.Dual F (Fin 4→F))∉T:=by
  intro h
  obtain ⟨a,ha,he⟩:=mem_image.mp h
  have hz:a=0:=toDual_inj (he.trans toDual_zero.symm)
  exact (mem_filter.mp ha).2.1 hz

set_option maxHeartbeats 3000000 in
theorem card_cast_sphere:((sphere (F:=F)).card:ℚ)=(Fintype.card F:ℚ)^3-(Fintype.card F:ℚ):=by
  rw [sphere_card,Nat.cast_sub]
  · push_cast;rfl
  · have hp:0< Fintype.card F:=Fintype.card_pos
    exact Nat.le_pow (by decide : 0 < 3)

set_option maxHeartbeats 3000000 in
theorem score_hit [Fintype (Module.Dual F (Fin 4→F))] (a:Fin 4→F):
    D (sphere (F:=F)) (toDual a)=((sphere (F:=F)).card:ℚ)-(Fintype.card F:ℚ)*((hit a).card:ℚ):=by
  classical
  unfold D score formScore
  simp only [id_eq]
  rw [Finset.sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  congr 1
  calc
    _=∑ x∈hit a,(Fintype.card F:ℚ) := by
      unfold hit
      rw [sum_filter]
      apply sum_congr rfl
      intro x hx
      by_cases h:dot a x=0 <;> simp [toDual,h]
    _=_ := by simp [mul_comm]

set_option maxHeartbeats 3000000 in
theorem profile [Fintype (Module.Dual F (Fin 4→F))] (h2:(2:F)≠0)
    (f:Module.Dual F (Fin 4→F)) (hf:f≠0):
    D sphere f=(if f∈T then 2*(Fintype.card F:ℚ)^2 else 0)-
        ((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)):=by
  classical
  obtain ⟨a,rfl⟩:=toDual_surj f
  have ha:a≠0:=by intro h;apply hf;rw [h,toDual_zero]
  have ht:toDual a∈T↔Q a=0∨¬IsSquare (-Q a):=by
    constructor
    · intro h;obtain ⟨b,hb,he⟩:=mem_image.mp h
      rw [←toDual_inj he];exact (mem_filter.mp hb).2.2
    · intro h;exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha,h⟩,rfl⟩
  rw [score_hit,card_cast_sphere,hit_card a ha h2]
  have hp:1≤ Fintype.card F:=Nat.succ_le_of_lt Fintype.card_pos
  push_cast [Nat.cast_sub hp]
  rw [if_congr ht rfl rfl]
  split_ifs <;> push_cast <;> ring

end Green68QuadH1_SplitSphereDualProfile

end

-- Verified helper Green68SplitSphereDualCount, original source SHA256 072e9bb1a84983f06c6c2b01284a01e08e0aef09615c3674771116fb253e8e47.
section

/-! Credit @eetswa7 (AI-assisted). Positive split-sphere vector normal count
and concrete near-pattern bounded-prime theorem for an actual cap. -/
namespace Green68QuadH1_SplitSphereDualCount
open Finset Green68QuadH1_SplitSphereCount Green68QuadH1_SplitSphereLevel Green68QuadH1_SplitSphereHyperplane
open Green68QuadH1_SplitSphereDualProfile Green68QuadH1_SphereMixedTest Green68QuadH1_SphereNearPattern
open Green68QuadH1_SignedAffineRankCap
open scoped Classical
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]

private def labels:Finset F:=univ.filter (fun s:F=>¬IsSquare (-s))

set_option maxHeartbeats 3000000 in
theorem labels_card_twice (hchar:ringChar F≠2):2*(labels (F:=F)).card=Fintype.card F-1:=by
  classical
  let U:=univ.filter (fun s:F=>¬IsSquare s)
  have hEq:labels (F:=F)=U.image (fun x=>-x):=by
    ext s;constructor
    · intro hs
      exact mem_image.mpr ⟨-s,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,neg_neg _⟩
    · intro hs
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hs
      exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hx).2⟩
  rw [hEq,card_image_of_injective _ neg_injective]
  have hU0:(0:F)∉U:=by simp [U]
  have hSum:∑ x:F,quadraticChar F x=0:=quadraticChar_sum_zero hchar
  have hterm:∀ x:F,quadraticChar F x=(if x=0 then 0 else 1)-(if x∈U then 2 else 0):=by
    intro x
    by_cases hx:x=0
    · simp [hx,hU0]
    · by_cases hsq:IsSquare x
      · rw [(quadraticChar_one_iff_isSquare hx).mpr hsq]
        simp only [hx,if_false,U,mem_filter,mem_univ,true_and,hsq,not_true_eq_false,sub_zero]
      · simp [hx,U,hsq,quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  have hsum:∑ x:F,((if x=0 then 0 else 1)-(if x∈U then 2 else 0):ℤ)=0:=by
    calc
      _=∑ x:F,quadraticChar F x:=sum_congr rfl (fun x _=>(hterm x).symm)
      _=0:=hSum
  rw [sum_sub_distrib] at hsum
  have h1:∑ x:F,(if x=0 then 0 else 1:ℤ)=((Fintype.card F:ℤ)-1):=by
    have heq:∑ x:F,(if x=0 then 0 else 1:ℤ)=∑ x:F,(if x≠0 then 1 else 0:ℤ):=by
      apply sum_congr rfl
      intro x hx
      by_cases h:x=0 <;> simp [h]
    rw [heq,←sum_filter]
    have hset:univ.filter (fun x:F=> x≠0)=univ.erase 0:=by ext x;simp
    rw [hset]
    simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ]
    rw [Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one]
  have h2:∑ x:F,(if x∈U then 2 else 0:ℤ)=2*(U.card:ℤ):=by
    rw [←sum_filter]
    simp [mul_comm]
  rw [h1,h2] at hsum
  omega

set_option maxHeartbeats 3000000 in
theorem posVec_card:(posVec (F:=F)).card=(Fintype.card F^3-Fintype.card F+Fintype.card F^2-1)+
    (labels (F:=F)).card*(Fintype.card F^3-Fintype.card F):=by
  classical
  have hzero: (0:Fin 4→F)∈level 0:=mem_filter.mpr ⟨mem_univ _,by simp [Q]⟩
  have hl0:(0:F)∉labels (F:=F):=by simp [labels]
  let A:Finset (Fin 4→F):=(level 0).erase 0
  let B:Finset (Fin 4→F):=univ.filter fun a=> Q a∈labels (F:=F)
  have hEq:posVec (F:=F)=A∪B:=by
    ext x
    have hQ0:Q (0:Fin 4→F)=0:=by simp [Q]
    constructor
    · intro hx
      rcases (mem_filter.mp hx).2 with ⟨hn,hz|hs⟩
      · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hz⟩⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hs⟩⟩))
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hx).1,Or.inl (mem_filter.mp (mem_erase.mp hx).2).2⟩
      · have hz:Q x∈labels (F:=F):=(mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,(fun h=> hl0 (by simpa [h,hQ0] using hz)),Or.inr (mem_filter.mp hz).2⟩
  have hd:Disjoint A B:=by
    rw [disjoint_left]
    intro x hx hy
    have hh:Q x=0:=(mem_filter.mp (mem_erase.mp hx).2).2
    exact hl0 (hh ▸ (mem_filter.mp hy).2)
  have hA:A.card=Fintype.card F^3-Fintype.card F+Fintype.card F^2-1:=by
    dsimp [A];rw [card_erase_of_mem hzero,level_card,if_pos rfl]
  have hB:B.card=(labels (F:=F)).card*(Fintype.card F^3-Fintype.card F):=by
    rw [show B.card=∑ c∈labels (F:=F),(B.filter fun a=> Q a=c).card from
      card_eq_sum_card_fiberwise (f:=Q) (fun x (hx:x∈B)=>(mem_filter.mp hx).2)]
    calc
      _=∑ _c∈labels (F:=F),(Fintype.card F^3-Fintype.card F):=by
        apply sum_congr rfl
        intro c hc
        have hne:c≠0:=fun h=> hl0 (h ▸ hc)
        have h:(B.filter fun a=> Q a=c)=level c:=by
          ext x;simp [B,level];intro h;exact h ▸ hc
        rw [h,level_card,if_neg hne,add_zero]
      _=_:=by simp
  rw [hEq,card_union_of_disjoint hd,hA,hB]

set_option maxHeartbeats 3000000 in
theorem T_card_lower [Fintype (Module.Dual F (Fin 4→F))] (hchar:ringChar F≠2):
    ((Fintype.card F:ℚ)-1)*(Fintype.card F:ℚ)^3/2≤((T (F:=F)).card:ℚ):=by
  classical
  have hp:1≤ Fintype.card F:=Nat.succ_le_of_lt Fintype.card_pos
  have hq:1≤(Fintype.card F:ℚ):=by exact_mod_cast hp
  have hsub:Fintype.card F≤ Fintype.card F^3:=Nat.le_pow (by decide : 0<3)
  have hsub2:1≤ Fintype.card F^3-Fintype.card F+Fintype.card F^2:=by
    have hp2:1≤ Fintype.card F^2:=hp.trans (Nat.le_pow (by decide : 0<2))
    omega
  unfold T
  rw [card_image_of_injective _ toDual_inj,posVec_card]
  push_cast [Nat.cast_sub hsub,Nat.cast_sub hsub2]
  have hL:2*((labels (F:=F)).card:ℚ)=(Fintype.card F:ℚ)-1:=by
    exact_mod_cast (show 2*(labels (F:=F)).card=Fintype.card F-1 from labels_card_twice hchar)
  have hmul:=congrArg (fun r:ℚ=> r*((Fintype.card F:ℚ)^3-(Fintype.card F:ℚ))) hL
  have hq2:1≤(Fintype.card F:ℚ)^2:=by nlinarith
  nlinarith only [hmul,hq,hq2,mul_nonneg (show 0≤(Fintype.card F:ℚ)-1 by linarith) (show 0≤(Fintype.card F:ℚ)^2 by positivity)]

set_option maxHeartbeats 3000000 in
theorem actual_sphere_pattern_bounded_prime [Fintype (Module.Dual F (X F))]
    (A:Finset (X F)) (cap:IsCap A) (hchar:ringChar F≠2) (h2:(2:F)≠0)
    (hq:2≤ Fintype.card F) (hn:2*Fintype.card F≤ A.card)
    (G:Finset (Module.Dual F (X F))) (hG:G⊆T) (t:ℚ) (ht:0< t)
    (hpos:∀f∈G,t≤ D A f)
    (hnear:(256*73728:ℚ)*((T\G).card:ℚ)≤((T (F:=F)).card:ℚ))
    (hvar:(Fintype.card F:ℚ)*(A.card:ℚ)≤73728*t^2)
    (hlarge:(A.card:ℚ)^2≤384*(Fintype.card F:ℚ)^3*t):
    Fintype.card F≤1811939328:=by
  classical
  have hd:Module.finrank F (X F)=4:=by simp [X]
  have hn0:0<A.card:=by omega
  have hprofilePos:∀ f:Module.Dual F (X F), f≠0 → f∈(T (F:=F)) →
      D (sphere (F:=F)) f=2*(Fintype.card F:ℚ)^2-((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)):=by
    intro f hf hm
    rw [profile h2 f hf,if_pos hm]
  have hprofileNeg:∀ f:Module.Dual F (X F), f≠0 → f∉(T (F:=F)) →
      D (sphere (F:=F)) f=-((Fintype.card F:ℚ)^2+(Fintype.card F:ℚ)):=by
    intro f hf hm
    rw [profile h2 f hf,if_neg hm,zero_sub]
  have hh:(256*73728:ℚ)*(((T (F:=F)).card:ℚ)-(G.card:ℚ))≤((T (F:=F)).card:ℚ):=by
    rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)] at hnear
    exact hnear
  have hc:=affine_cap_energy A cap hn
  have hcard:=T_card_lower hchar
  exact test_pattern_bounded_prime_no_decEq (F:=F) (V:=X F) A sphere hd hq hn0
    sphere_zero sphere_radial_bound card_cast_sphere T G T_zero hG hprofilePos hprofileNeg t ht hpos
    hcard hh hvar hlarge hc

end Green68QuadH1_SplitSphereDualCount

end

-- Verified helper Green68SphereCanonicalCenter, original source SHA256 d75fb596fcab567e5426c0de1cf9b9619db7904d4472a254b2abac39590e2f3b.
section

/-! Credit @eetswa7 (AI-assisted). Actual central rank-four normal pattern
adapter, arbitrary affine centre, in canonical Green68 band notation. -/
namespace Green68QuadH1_SphereCanonicalCenter
open Finset Green68QuadH1_SignedAffineRankCap Green68QuadH1_SignedCanonicalBranch
open Green68QuadH1_SplitSphereDualProfile Green68QuadH1_SplitSphereDualCount
open Green68QuadH1_SphereMixedTest Green68QuadH1_SplitSphereHyperplane
open scoped Classical
variable (p:ℕ) [Fact p.Prime]
private abbrev F := ZMod p

private def translate (c:X (F p)) (A:Finset (X (F p))):Finset (X (F p)):=A.image fun x=> x-c

set_option maxHeartbeats 3000000 in
theorem translate_card (c:X (F p)) (A:Finset (X (F p))):
    (translate p c A).card=A.card:=card_image_of_injective _ (fun _ _ h=> sub_left_inj.mp h)

set_option maxHeartbeats 3000000 in
theorem translate_cap (c:X (F p)) (A:Finset (X (F p))) (cap:IsCap A):IsCap (translate p c A):=by
  classical
  intro a ha b hb hab t ht ht1 h
  obtain ⟨a',ha',rfl⟩:=mem_image.mp ha
  obtain ⟨b',hb',rfl⟩:=mem_image.mp hb
  obtain ⟨d,hd,he⟩:=mem_image.mp h
  apply cap a' ha' b' hb' (fun h=> hab (by rw [h])) t ht ht1
  have hh:d=(1-t)•a'+t•b':=by
    have he' : d-c = (1-t)•(a'-c)+t•(b'-c):=he
    rw [←sub_add_cancel d c,he']
    module
  exact hh ▸ hd

private def affineAt (c:X (F p)) (f:Module.Dual (F p) (X (F p))):AH (F p):=
  (fun i=> f (Pi.single i 1),-f c)

set_option maxHeartbeats 3000000 in
theorem affineAt_eval (c x:X (F p)) (f:Module.Dual (F p) (X (F p))):
    (∑ i:Fin 4,(affineAt p c f).1 i*x i)+(affineAt p c f).2=f (x-c):=by
  obtain ⟨a,rfl⟩:=toDual_surj f
  simp [affineAt,toDual,dot,map_sub,Fin.sum_univ_four,Pi.single_apply]
  ring

set_option maxHeartbeats 3000000 in
theorem canonical_score (c:X (F p)) (A:Finset (X (F p))) (f:Module.Dual (F p) (X (F p))):
    Green68QuadH1_SphereMixedTest.D (translate p c A) f=(Green68QuadH1_SignedCanonicalBranch.D p A (affineAt p c f):ℚ):=by
  classical
  unfold Green68QuadH1_SphereMixedTest.D Green68QuadH1_SignedGroupedMoment.score translate
  rw [sum_image (fun x _ y _ h=> sub_left_inj.mp h)]
  unfold Green68QuadH1_SignedCanonicalBranch.D
  push_cast
  apply sum_congr rfl
  intro x hx
  unfold Green68QuadH1_SignedProjectionKernel.formScore Green68QuadH1_SignedCanonicalBranch.I
  rw [affineAt_eval,ZMod.card]
  simp only [id_eq]
  split_ifs <;> push_cast <;> ring

end Green68QuadH1_SphereCanonicalCenter

end

-- Verified helper Green68SphereCanonicalTail, original source SHA256 0377d7db087a7490d54d02ece4e76ed5220e32dceca84d222849c990e586c699.
section

/-! Credit @eetswa7 (AI-assisted). Actual rank-four central subspace and
bounded-prime tail for the concrete split-sphere normal pattern. -/
namespace Green68QuadH1_SphereCanonicalTail
open Finset Submodule Green68QuadH1_SignedAffineRankCap Green68QuadH1_SignedCanonicalBranch
open Green68QuadH1_SphereCanonicalCenter Green68QuadH1_SplitSphereDualProfile
open scoped Classical
variable (p:ℕ) [Fact p.Prime]

set_option maxHeartbeats 3000000 in
theorem bounded_prime_budget (hp:p≤1811939328) (A:Finset (X (F p))) (B:Finset (AH (F p))):
    (A.card:ℤ)*(B.card:ℤ)^2≤((1811939328^6:ℕ):ℤ)*(p:ℤ)^8:=by
  have hA:A.card≤ p^4:=by simpa [F,ZMod.card] using card_le_univ A
  have hB:B.card≤ p^5:=by simpa [F,Fintype.card_prod,ZMod.card,pow_succ] using card_le_univ B
  have h1:(A.card:ℤ)≤(p:ℤ)^4:=by exact_mod_cast hA
  have h2:(B.card:ℤ)≤(p:ℤ)^5:=by exact_mod_cast hB
  have h3:((B.card:ℤ)^2)≤(p:ℤ)^10:=by
    simpa only [←pow_mul] using pow_le_pow_left₀ (show 0≤(B.card:ℤ) by positivity) h2 2
  have h4:=mul_le_mul h1 h3 (show 0≤(B.card:ℤ)^2 by positivity) (show 0≤(p:ℤ)^4 by positivity)
  have hp':(p:ℤ)≤1811939328:=by exact_mod_cast hp
  have h5:((p:ℤ)^6)≤1811939328^6:=pow_le_pow_left₀ (by positivity) hp' 6
  have h6:=mul_le_mul_of_nonneg_right h5 (show 0≤(p:ℤ)^8 by positivity)
  calc
    _≤(p:ℤ)^4*(p:ℤ)^10:=h4
    _=(p:ℤ)^6*(p:ℤ)^8:=by rw [←pow_add,←pow_add]
    _≤1811939328^6*(p:ℤ)^8:=h6
    _=(((1811939328^6:ℕ):ℤ))*(p:ℤ)^8:=by norm_num

set_option maxHeartbeats 3000000 in
theorem bounded_tail (hp:p≤1811939328) (A:Finset (X (F p))) (B:Finset (AH (F p)))
    (j:ℕ) (s:ℤ) (hs:0< s):
    let X:=A.filter fun x=> s≤∑ h∈B,I p h x
    ((X.card:ℤ)*s^4)^j≤((((1811939328^6:ℕ):ℤ))*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  intro C
  have hb:=bounded_prime_budget p hp A B
  have hC:(C.card:ℤ)≤ A.card:=by exact_mod_cast card_le_card (filter_subset (fun x=> s≤∑ h∈B,I p h x) A)
  have ht:(C.card:ℤ)*s^4≤((1811939328^6:ℕ):ℤ)*(p:ℤ)^8*(B.card:ℤ)^2:=by
    by_cases he:C.Nonempty
    · obtain ⟨x,hx⟩:=he
      have hscore:s≤∑ h∈B,I p h x:=(mem_filter.mp hx).2
      have hsum:∑ h∈B,I p h x≤(B.card:ℤ):=by
        calc
          _≤∑ _h∈B,(1:ℤ):=sum_le_sum fun h _=> by unfold I;split <;> omega
          _=_:=by simp
      have h4:=pow_le_pow_left₀ hs.le (hscore.trans hsum) 4
      have h1:=mul_le_mul_of_nonneg_right hC (show 0≤ s^4 by positivity)
      have h2:=mul_le_mul_of_nonneg_left h4 (show 0≤(A.card:ℤ) by positivity)
      have h3:=mul_le_mul_of_nonneg_right hb (show 0≤(B.card:ℤ)^2 by positivity)
      nlinarith only [h1,h2,h3]
    · have hz:C.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      rw [hz,Nat.cast_zero,zero_mul]
      positivity
  have hpow:=pow_le_pow_left₀ (show 0≤(C.card:ℤ)*s^4 by positivity) ht j
  have hp1:1≤(p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  exact hpow.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp1 (show 0≤((((1811939328^6:ℕ):ℤ))*(p:ℤ)^8*(B.card:ℤ)^2)^j by positivity))

end Green68QuadH1_SphereCanonicalTail

end

-- Verified helper Green68SphereAffineTransport, original source SHA256 4397f32c0e112332a37b1324e5db19b163cad62c0ccc1181f2cf7717a52213cb.
section

/-! Credit @eetswa7 (AI-assisted). General invertible affine coordinates
in the concrete split-sphere normal pattern. -/
namespace Green68QuadH1_SphereAffineTransport
open Finset Green68QuadH1_SignedAffineRankCap Green68QuadH1_SignedCanonicalBranch
open Green68QuadH1_SphereCanonicalCenter Green68QuadH1_SphereCanonicalTail
open Green68QuadH1_SplitSphereDualProfile Green68QuadH1_SplitSphereDualCount
open scoped Classical
variable (p:ℕ) [Fact p.Prime]

private def linearImage (L:X (F p)≃ₗ[F p] X (F p)) (A:Finset (X (F p))):Finset (X (F p)):=A.image L

set_option maxHeartbeats 3000000 in
theorem linearImage_card (L:X (F p)≃ₗ[F p] X (F p)) (A:Finset (X (F p))):
    (linearImage p L A).card=A.card:=card_image_of_injective _ L.injective

set_option maxHeartbeats 3000000 in
theorem linearImage_cap (L:X (F p)≃ₗ[F p] X (F p)) (A:Finset (X (F p))) (cap:IsCap A):
    IsCap (linearImage p L A):=by
  classical
  intro a ha b hb hab t ht ht1 h
  obtain ⟨a',ha',rfl⟩:=mem_image.mp ha
  obtain ⟨b',hb',rfl⟩:=mem_image.mp hb
  obtain ⟨d,hd,he⟩:=mem_image.mp h
  apply cap a' ha' b' hb' (fun hh=> hab (by rw [hh])) t ht ht1
  have he':L d=L ((1-t)•a'+t•b'):=by simpa using he
  exact L.injective he' ▸ hd

private def affineImage (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))):Finset (X (F p)):=
  linearImage p L (translate p c A)

set_option maxHeartbeats 3000000 in
theorem affineImage_card (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))):
    (affineImage p L c A).card=A.card:=by rw [affineImage,linearImage_card,translate_card]

set_option maxHeartbeats 3000000 in
theorem affineImage_cap (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))) (cap:IsCap A):
    IsCap (affineImage p L c A):=linearImage_cap p L _ (translate_cap p c A cap)

private def pull (L:X (F p)≃ₗ[F p] X (F p)) (f:Module.Dual (F p) (X (F p))):Module.Dual (F p) (X (F p)):=f.comp L.toLinearMap

private def affineAtL (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (f:Module.Dual (F p) (X (F p))):AH (F p):=
  affineAt p c (pull p L f)

set_option maxHeartbeats 3000000 in
theorem linear_score (L:X (F p)≃ₗ[F p] X (F p)) (A:Finset (X (F p))) (f:Module.Dual (F p) (X (F p))):
    Green68QuadH1_SphereMixedTest.D (linearImage p L A) f=Green68QuadH1_SphereMixedTest.D A (pull p L f):=by
  classical
  unfold Green68QuadH1_SphereMixedTest.D Green68QuadH1_SignedGroupedMoment.score linearImage
  rw [sum_image (fun x _ y _ h=> L.injective h)]
  apply sum_congr rfl
  intro x hx
  rfl

set_option maxHeartbeats 3000000 in
theorem affine_score (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))) (f:Module.Dual (F p) (X (F p))):
    Green68QuadH1_SphereMixedTest.D (affineImage p L c A) f=(D p A (affineAtL p L c f):ℚ):=by
  rw [affineImage,linear_score,canonical_score,affineAtL]

private noncomputable def goodL [Fintype (Module.Dual (F p) (X (F p)))]
    (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))) (t:ℤ):Finset (Module.Dual (F p) (X (F p))):=
  T.filter fun f=> affineAtL p L c f∈R p A t

set_option maxHeartbeats 3000000 in
theorem affine_rank_four_pattern_bounded_prime [Fintype (Module.Dual (F p) (X (F p)))]
    (L:X (F p)≃ₗ[F p] X (F p)) (A:Finset (X (F p))) (cap:IsCap A) (c:X (F p)) (hp:p≠2) (hn:2*p≤ A.card)
    (t:ℤ) (ht:0< t)
    (hnear:(256*73728:ℚ)*(((T (F:=F p))\goodL p L c A t).card:ℚ)≤((T (F:=F p)).card:ℚ))
    (hvar:(p:ℚ)*(A.card:ℚ)≤73728*(t:ℚ)^2)
    (hlarge:(A.card:ℚ)^2≤384*(p:ℚ)^3*(t:ℚ)):
    p≤1811939328:=by
  classical
  have hq:2≤ p:=(Fact.out:p.Prime).two_le
  have hchar:ringChar (F p)≠2:=by simpa [F,ZMod.ringChar_zmod_n] using hp
  have h2:(2:F p)≠0:=by
    intro h
    have hh:p∣2:=by simpa [F] using (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle:=Nat.le_of_dvd (by decide:0<2) hh
    omega
  have hG:goodL p L c A t⊆T:=filter_subset _ _
  have hpos:∀f∈goodL p L c A t,(t:ℚ)≤ Green68QuadH1_SphereMixedTest.D (affineImage p L c A) f:=by
    intro f hf
    have hh:affineAtL p L c f∈R p A t:=(mem_filter.mp hf).2
    rw [affine_score]
    exact_mod_cast (mem_filter.mp hh).2.1
  have hcap:=affineImage_cap p L c A cap
  have hcard:=affineImage_card p L c A
  have h:=actual_sphere_pattern_bounded_prime (affineImage p L c A) hcap hchar h2
    (by simpa [F,ZMod.card] using hq) (by simpa [F,ZMod.card,hcard] using hn)
    (goodL p L c A t) hG (t:ℚ) (by exact_mod_cast ht) hpos hnear
    (by simpa [F,ZMod.card,hcard] using hvar) (by simpa [F,ZMod.card,hcard] using hlarge)
  simpa [F,ZMod.card] using h

end Green68QuadH1_SphereAffineTransport

end

open Finset Submodule
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1
open Green68QuadH1_SignedCanonicalBranch Green68QuadH1_SignedAffineRankCap
open Green68QuadH1_SphereAffineTransport Green68QuadH1_SplitSphereDualProfile
open Green68QuadH1_SphereCanonicalCenter Green68QuadH1_SphereCanonicalTail

-- These are definitionally the original private parent predicates, reproduced exactly.
private def HalfOccupied (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (r=3∨r=4) ∧ Module.finrank (ZMod p) W=r ∧
    (p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ)

private def LargeMissing (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (p:ℚ)^(2*r-3)*(t:ℚ)^6 <
    ((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6

/-- In the actual band, no affine-centred split quadratic normal test pattern
is nearly complete. Arbitrary invertible linear coordinates are allowed. -/
private noncomputable def SplitFar (p:ℕ) [Fact p.Prime] (A:Finset (X (ZMod p))) (t:ℤ):Prop:=by
  letI : Finite (Module.Dual (ZMod p) (X (ZMod p))) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) (X (ZMod p))) := Fintype.ofFinite _
  exact ∀ (L:X (ZMod p)≃ₗ[ZMod p] X (ZMod p)) (c:X (ZMod p)),
    ((T (F:=ZMod p)).card:ℚ)< (256*73728:ℚ)*(((T (F:=ZMod p))\goodL p L c A t).card:ℚ)

/-- Half-occupied rank-three geometry, with all affine split quadratic normal patterns far from complete. -/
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
        (p:ℤ) * (((R t).filter fun h=> h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      4*t < 3*(A.card:ℤ) →
      226492416 ≤ p → 2*(A.card:ℤ)≤(p:ℤ)*t →
      (∃ r W, HalfOccupied p A t r W) →
      (∀ r W, HalfOccupied p A t r W → LargeMissing p A t r W) →
      1811939328 < p → SplitFar p A t →
      (∃ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 3 W) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

/-- Dense rank-four only local geometry: all rank-three subspaces below
half occupancy, while some rank-four subspace is half-filled. The
affine split quadratic normal pattern exclusion is retained. -/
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
        (p:ℤ) * (((R t).filter fun h=> h.2*z.1+∑ i:Fin 4,h.1 i*z.2 i=0).card:ℤ)^j <
          ((R t).card:ℤ)^j) →
      4*t < 3*(A.card:ℤ) →
      226492416 ≤ p → 2*(A.card:ℤ)≤(p:ℤ)*t →
      (∃ r W, HalfOccupied p A t r W) →
      (∀ r W, HalfOccupied p A t r W → LargeMissing p A t r W) →
      1811939328 < p → SplitFar p A t →
      (∀ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))),
        Module.finrank (ZMod p) W=3 → 2*((Rsub p A t W).card:ℚ)<(p:ℚ)^3-1) →
      (∃ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 4 W) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

-- The concrete split quadratic test pattern theorem proves the strict
-- missing fraction outside a bounded field range.
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1.H1
  intro j hj
  obtain ⟨L1,hL1,f1⟩:=h1 j hj
  obtain ⟨L2,hL2,f2⟩:=h2 j hj
  let L:=1811939328^6+1+L1+L2
  refine ⟨L,by unfold L;omega,?_⟩
  intro p inst A hcap hlarge hp I D P R good t ht hm hs hv hnc hlo hpOld hscaleInt hhalf hholes
  have ht0:0< t:=by have :=ht.1;omega
  have hmass:P≤64*((R t).card:ℤ)*t^2:=ht.2.2
  have h96:P≤96*((R t).card:ℤ)*t^2:=by
    nlinarith only [hmass,show 0≤((R t).card:ℤ)*t^2 by positivity]
  have hc:IsCap A:=OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.canonical_isCap p A hcap
  have hn:2*p^2≤ A.card:=by exact_mod_cast hlarge
  have hn2:2*p≤ A.card:=by
    have he:p≤ p^2:=Nat.le_pow (by decide : 0<2)
    omega
  have hsRat:(A.card:ℚ)^2≤384*(p:ℚ)^3*(t:ℚ):=by exact_mod_cast hs
  have hvRat:(p:ℚ)*(A.card:ℚ)≤73728*(t:ℚ)^2:=by exact_mod_cast hv
  have hhalf':∃ r W,HalfOccupied p A t r W:=hhalf
  have hholes':∀ r W,HalfOccupied p A t r W→LargeMissing p A t r W:=hholes
  by_cases hpSmall:p≤1811939328
  · refine ⟨R t,Subset.rfl,h96,?_⟩
    intro s hs hhigh X
    have hb:=Green68QuadH1_SphereCanonicalTail.bounded_tail p hpSmall A (R t) j s hs
    exact hb.trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p (1811939328^6) L (by unfold L;omega) (R t) j)
  · have hpBig:1811939328 < p:=lt_of_not_ge hpSmall
    have hpOdd:p≠2:=by omega
    have hsf:SplitFar p A t:=by
      letI : Finite (Module.Dual (ZMod p) (X (ZMod p))) := Module.finite_of_finite (ZMod p)
      letI : Fintype (Module.Dual (ZMod p) (X (ZMod p))) := Fintype.ofFinite _
      unfold SplitFar
      intro E c
      by_contra! hnear
      exact hpSmall (affine_rank_four_pattern_bounded_prime p E A hc c hpOdd hn2 t ht0 hnear hvRat hsRat)
    by_cases h3:∃ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 3 W
    · obtain ⟨B,hB,hBm,hBT⟩:=f1 p A hcap hlarge hp t ht hm hs hv hnc hlo hpOld hscaleInt hhalf' hholes' hpBig hsf h3
      refine ⟨B,hB,hBm,?_⟩
      intro s hs hhigh X
      exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p L1 L (by unfold L;omega) B j)
    · have hbelow:∀ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))),
          Module.finrank (ZMod p) W=3 → 2*((Rsub p A t W).card:ℚ)<(p:ℚ)^3-1:=by
        intro W hW
        apply lt_of_not_ge
        intro hh
        exact h3 ⟨W,Or.inl rfl,hW,hh⟩
      have h4:∃ W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 4 W:=by
        obtain ⟨r,W,hr,hW,hh⟩:=hhalf'
        rcases hr with rfl|rfl
        · exact False.elim (h3 ⟨W,Or.inl rfl,hW,hh⟩)
        · exact ⟨W,Or.inr rfl,hW,hh⟩
      obtain ⟨B,hB,hBm,hBT⟩:=f2 p A hcap hlarge hp t ht hm hs hv hnc hlo hpOld hscaleInt hhalf' hholes' hpBig hsf hbelow h4
      refine ⟨B,hB,hBm,?_⟩
      intro s hs hhigh X
      exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p L2 L (by unfold L;omega) B j)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1
