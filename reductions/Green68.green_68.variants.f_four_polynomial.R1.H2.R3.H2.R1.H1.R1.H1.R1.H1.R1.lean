import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted). Rank-three high-variance rich double-cap chart.
-- Exact helper Green68LowRich_SignedProjectionKernel, source SHA256 6e61e30db6c8556e792d0fa5e844d0e777cbb9f27dd93e9f1b5324c4f28c2399.
section
/-! Credit @eetswa7 (AI-assisted). Standalone narrow projected-ray kernel.
Copies the exact previously verified vanishing count/rank kernel and
normalized small-rank lemmas from Green68WeightedAffineFourthKernel
and Green68RankThreeAvoidance; extends to arbitrary projected rays. -/
open Finset Submodule
open scoped Classical
namespace Green68LowRich_SignedProjectionKernel
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V] [Fintype (Module.Dual F V)]
private noncomputable def formScore (f : Module.Dual F V) (v : V) : ℚ :=
  1 - if f v=0 then (Fintype.card F:ℚ) else 0

private noncomputable def spanOf {ι:Type*} (v : ι→ V) (s : Finset ι) : Submodule F V :=
  span F (v '' (s:Set ι))

theorem vanishing_count {ι:Type*} (v : ι→ V) (s : Finset ι) :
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

theorem product_indicator {ι:Type*} (f : Module.Dual F V) (v : ι→ V) (s : Finset ι) :
    (∏ i∈s, (if f (v i)=0 then (Fintype.card F:ℚ) else 0)) =
      if ∀i∈s,f (v i)=0 then (Fintype.card F:ℚ)^s.card else 0 := by
  classical
  split_ifs with h
  · calc
      _ = ∏ i∈s,(Fintype.card F:ℚ) := prod_congr rfl (fun i hi=>if_pos (h i hi))
      _ = _ := prod_const _
  · push_neg at h
    obtain ⟨i,hi,hne⟩:=h
    exact prod_eq_zero hi (by simp [hne])

theorem rank_kernel {ι:Type*} (v : ι→ V) (s : Finset ι) :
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

theorem normalized_kernel_zero_dim (f0:Module.Dual F V) (P:Finset V)
    (hP:∀ x∈P,f0 x=1) (hP0:P.Nonempty) (hP2:P.card≤2)
    (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,∏ x∈P,formScore f x)=0 := by
  classical
  change (∑ f:Module.Dual F V,∏ x∈P,formScore f (id x))=0
  rw [rank_kernel id P]
  have hr (T:Finset V) (hT:T∈P.powerset):
      Module.finrank F (spanOf (F:=F) id T)=T.card :=
    normalized_small_rank f0 T (fun x hx=>hP x (mem_powerset.mp hT hx))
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
      have hn:0<P.card:=card_pos.mpr hP0
      have hz:(∑ T∈P.powerset,(-1:ℚ)^T.card)=0:=by
        simpa [prod_const,hn.ne',zero_pow,one_pow] using h.symm
      rw [hz,zero_mul]

theorem form_score_square_dim (f:Module.Dual F V) (x:V) :
    formScore f x^2=(2-(Fintype.card F:ℚ))*formScore f x+((Fintype.card F:ℚ)-1) := by
  unfold formScore
  split_ifs <;> ring

theorem first_dim (f0:Module.Dual F V) (x:V) (hx:f0 x=1) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x)=0 := by
  simpa using normalized_kernel_zero_dim f0 {x} (by simpa) (by simp) (by simp) hd

theorem pair_dim (f0:Module.Dual F V) (x y:V) (hx:f0 x=1) (hy:f0 y=1) (hxy:x≠y) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x*formScore f y)=0 := by
  classical
  simpa [hxy] using normalized_kernel_zero_dim f0 {x,y}
    (by simp [hx,hy]) (by simp) (by simp [hxy]) hd

theorem second_dim (f0:Module.Dual F V) (x:V) (hx:f0 x=1) (hd:2≤ Module.finrank F V) :
    (∑ f:Module.Dual F V,formScore f x^2)=
      (Fintype.card (Module.Dual F V):ℚ)*((Fintype.card F:ℚ)-1) := by
  simp_rw [form_score_square_dim,sum_add_distrib,←mul_sum,first_dim f0 x hx hd,mul_zero,zero_add,
    sum_const,nsmul_eq_mul,card_univ]


/- No reference affine chart is needed: a nonzero projected vector has zero mean. -/
theorem unnormalized_first (x:V) (hx:x≠0) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x)=0:=by
  obtain ⟨f0,hf0⟩:=Module.Projective.exists_dual_eq_one F hx
  exact first_dim f0 x hf0 hd

theorem unnormalized_second (x:V) (hx:x≠0) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x^2)=
      (Fintype.card F:ℚ)^(Module.finrank F V)*((Fintype.card F:ℚ)-1):=by
  obtain ⟨f0,hf0⟩:=Module.Projective.exists_dual_eq_one F hx
  rw [second_dim f0 x hf0 hd,Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
  push_cast
  rfl

theorem unnormalized_independent (x y:V) (hx:x≠0)
    (hy:y∉span F ({x}:Set V)) (hd:2≤ Module.finrank F V):
    (∑ f:Module.Dual F V,formScore f x*formScore f y)=0:=by
  have hLI:LinearIndependent F ![x,y]:=(LinearIndependent.pair_iff' hx).mpr
    (fun a ha=>hy (mem_span_singleton.mpr ⟨a,ha⟩))
  obtain ⟨f0,hf0⟩:=Module.exists_dual_forall_apply_eq_one hLI.linearIndepOn_univ
  have h0:f0 x=1:=by simpa using hf0 0 (Set.mem_univ _)
  have h1:f0 y=1:=by simpa using hf0 1 (Set.mem_univ _)
  have hxy:x≠y:=by intro h;apply hy;rw [←h];exact subset_span (Set.mem_singleton _)
  exact pair_dim f0 x y h0 h1 hxy hd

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
      · rw [if_neg (fun hh=>hs hh.2)]
        exact unnormalized_independent x y hx hs hd


end Green68LowRich_SignedProjectionKernel

end

-- Exact helper Green68LowRich_SignedSubsetCovariance, source SHA256 b38ea73e86d31b8d11a932f76e9b2c10f81ef8c3edcebc061363bc8e52bf828a.
section

/-! Credit @eetswa7 (AI-assisted). Centered-indicator upper budget on
any positive-score subset, with the gain given by its missing fraction. -/
namespace Green68LowRich_SignedSubsetCovariance
open Finset
variable {γ:Type*} [DecidableEq γ]

theorem subset_covariance (S T:Finset γ) (hsub:T⊆S) (D:γ→ℚ) (t mu:ℚ)
    (hpos:∀ x∈T,t≤ D x) (hmean:∑ x∈S,D x≤(S.card:ℚ)*mu) (ht:mu≤ t):
    (S.card:ℚ)*(T.card:ℚ)*(t-mu)^2 ≤ ((S\T).card:ℚ)*(∑ x∈S,(D x)^2):=by
  classical
  let F:ℚ:=S.card
  let M:ℚ:=T.card
  let K:ℚ:=(S\T).card
  let w:γ→ℚ:=fun x=>if x∈T then F-M else -M
  have hF:F=M+K:=by
    dsimp [F,M,K]
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    ring
  have hM0:0≤ M:=by dsimp [M];positivity
  have hK0:0≤ K:=by dsimp [K];positivity
  have hF0:0≤ F:=by dsimp [F];positivity
  have hSplit (f:γ→ℚ):∑ x∈S\T,f x+∑ x∈T,f x=∑ x∈S,f x:=sum_sdiff hsub
  have hW:∑ x∈S,w x*D x=F*(∑ x∈T,D x)-M*(∑ x∈S,D x):=by
    rw [←hSplit (fun x=>w x*D x),←hSplit D]
    have hA:∑ x∈S\T,w x*D x=(-M)*(∑ x∈S\T,D x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      simp [w,(mem_sdiff.mp hx).2]
    have hB:∑ x∈T,w x*D x=(F-M)*(∑ x∈T,D x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      simp [w,hx]
    rw [hA,hB]
    ring
  have hW2:∑ x∈S,(w x)^2=F*M*K:=by
    rw [←hSplit (fun x=>(w x)^2)]
    have hA:∑ x∈S\T,(w x)^2=K*M^2:=by
      calc
        _=∑ _x∈S\T,M^2:=by
          apply sum_congr rfl
          intro x hx
          simp [w,(mem_sdiff.mp hx).2]
        _=_:=by simp [K]
    have hB:∑ x∈T,(w x)^2=M*(F-M)^2:=by
      calc
        _=∑ _x∈T,(F-M)^2:=by
          apply sum_congr rfl
          intro x hx
          simp [w,hx]
        _=_:=by simp [M]
    rw [hA,hB,hF]
    ring
  have hT:(M*t)≤∑ x∈T,D x:=by
    calc
      _=∑ _x∈T,t:=by simp [M]
      _≤ _:=sum_le_sum hpos
  have hLo:F*M*(t-mu)≤∑ x∈S,w x*D x:=by
    rw [hW]
    have h1:=mul_le_mul_of_nonneg_left hT hF0
    have h2:=mul_le_mul_of_nonneg_left hmean hM0
    change M*(∑ x∈S,D x)≤ M*(F*mu) at h2
    linarith
  have hLo0:0≤ F*M*(t-mu):=mul_nonneg (mul_nonneg hF0 hM0) (sub_nonneg.mpr ht)
  have hSq: (F*M*(t-mu))^2≤(∑ x∈S,w x*D x)^2:=pow_le_pow_left₀ hLo0 hLo 2
  have hCS:=sum_mul_sq_le_sq_mul_sq S w D
  rw [hW2] at hCS
  have hB:=hSq.trans hCS
  change F*M*(t-mu)^2≤ K*(∑ x∈S,(D x)^2)
  by_cases hm:M=0
  · simp [hm]
    positivity
  have hMp:0<M:=lt_of_le_of_ne hM0 (Ne.symm hm)
  have hFM:0<F*M:=mul_pos (by linarith only [hF,hMp,hK0]) hMp
  apply le_of_mul_le_mul_left _ hFM
  calc
    F*M*(F*M*(t-mu)^2)=(F*M*(t-mu))^2:=by ring
    _≤ F*M*K*(∑ x∈S,D x^2):=hB
    _=F*M*(K*(∑ x∈S,D x^2)):=by ring

theorem half_gap_budget (S T:Finset γ) (hsub:T⊆S) (D:γ→ℚ) (t mu E:ℚ)
    (hpos:∀ x∈T,t≤ D x) (hmean:∑ x∈S,D x≤(S.card:ℚ)*mu)
    (ht:0≤ t) (hgap:2*mu≤ t) (hE:∑ x∈S,(D x)^2≤ E):
    (S.card:ℚ)*(T.card:ℚ)*t^2 ≤ 4*((S\T).card:ℚ)*E:=by
  have h:=subset_covariance S T hsub D t mu hpos hmean (by linarith)
  have hsq: (t/2)^2≤(t-mu)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hh:=mul_le_mul_of_nonneg_left hsq (show 0≤(S.card:ℚ)*(T.card:ℚ) by positivity)
  have hEE:=mul_le_mul_of_nonneg_left hE (show 0≤((S\T).card:ℚ) by positivity)
  linarith only [hh,h,hEE]

end Green68LowRich_SignedSubsetCovariance

end

-- Exact helper Green68LowRich_SignedGroupedMoment, source SHA256 c3974f8795ed4571d68eb4329617601228c2539e0bd4e13439aca4413a5f5073.
section
/-! Credit @eetswa7 (AI-assisted). Generic grouped projection moment
for any label function L, no reference chart; uses previously verified
bilinear sum assembly from Green68WeightedFourthSynthesis. -/
namespace Green68LowRich_SignedGroupedMoment
open Finset Submodule Green68LowRich_SignedProjectionKernel Green68LowRich_SignedSubsetCovariance
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]
variable {H:Type*} [Fintype H]
theorem bilinear_sum_on {I J L : Type*} (T:Finset L) (A:Finset I) (B:Finset J)
    (u:I→ℚ) (v:J→ℚ) (s:L→ I→ℚ) (t:L→ J→ℚ) :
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

theorem bilinear_sum {I J : Type*} (A:Finset I) (B:Finset J)
    (u:I→ℚ) (v:J→ℚ) (s:H→ I→ℚ) (t:H→ J→ℚ) :
    (∑ h:H,(∑ i∈A,u i*s h i)*(∑ j∈B,v j*t h j)) =
      ∑ i∈A,∑ j∈B,(u i*v j)*(∑ h:H,s h i*t h j) :=
  bilinear_sum_on univ A B u v s t

private noncomputable def score (B:Finset (γ)) (L:γ→ V) (f:Module.Dual F V):ℚ:=
  ∑ x∈B,formScore f (L x)

private noncomputable def zeroFibre (B:Finset (γ)) (L:γ→ V):Finset (γ):=
  B.filter fun x=>L x=0

private noncomputable def rayFibre (B:Finset (γ)) (L:γ→ V) (v:V):Finset (γ):=
  B.filter fun x=>L x≠0∧L x∈span F ({v}:Set V)

theorem score_zero (B:Finset (γ)) (L:γ→ V):
    score B L (0:Module.Dual F V)=(1-(Fintype.card F:ℚ))*(B.card:ℚ):=by
  simp only [score,formScore,LinearMap.zero_apply,if_true,sum_const,nsmul_eq_mul]
  ring

theorem score_total (B:Finset (γ)) (L:γ→ V) (hd:2≤ Module.finrank F V):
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

theorem nonzero_score_mean (B:Finset (γ)) (L:γ→ V) (hd:2≤ Module.finrank F V):
    (∑ f∈(univ:Finset (Module.Dual F V)).erase 0,score B L f)≤
      ((Fintype.card F:ℚ)-1)*(B.card:ℚ):=by
  classical
  have h:=score_total B L hd
  rw [←sum_erase_add _ _ (mem_univ (0:Module.Dual F V)),score_zero] at h
  have hn:0≤((Fintype.card F:ℚ)-1):=sub_nonneg.mpr (by exact_mod_cast (show 1≤ Fintype.card F from Nat.succ_le_of_lt Fintype.card_pos))
  have hneg:(1-(Fintype.card F:ℚ))*(Fintype.card F:ℚ)^(Module.finrank F V)*((zeroFibre B L).card:ℚ)≤0:=by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  linarith only [h,hneg]

theorem score_energy_general (B:Finset (γ)) (L:γ→ V)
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
        (fun f x=>formScore f (L x)) (fun f x=>formScore f (L x)))
  rw [hsum]
  calc
    _≤∑ x∈B,(if L x=0 then z*c*(q-1) else (C:ℚ)*c):=sum_le_sum (fun x _=>hrow x)
    _≤∑ x∈B,((C:ℚ)*c+(if L x=0 then z*c*(q-1) else 0)):=by
      apply sum_le_sum
      intro x hx
      split_ifs <;> linarith only [show 0≤(C:ℚ)*c by positivity]
    _=c*((B.card:ℚ)*C+(q-1)*z^2):=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
      dsimp [z,zeroFibre]
      ring


end Green68LowRich_SignedGroupedMoment

end

-- Exact helper Green68LowRich_SignedRankBudget, source SHA256 e76535774ee8527cce82a2b96c8f1294283ea13a268f0f9e6e23e9f1c5ac6139.
section

/-! Credit @eetswa7 (AI-assisted). Exact signed missing-fraction budget
in rank three/four, vector representatives (no division by p−1). -/
namespace Green68LowRich_SignedRankBudget
open Finset Green68LowRich_SignedGroupedMoment Green68LowRich_SignedSubsetCovariance
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]

theorem rank_three_energy (B:Finset γ) (L:γ→ V) (hd:Module.finrank F V=3)
    (hz:(zeroFibre B L).card≤2) (hc:∀v:V,v≠0→(rayFibre (F:=F) B L v).card≤5*Fintype.card F)
    (hn:2≤ B.card):
    (∑ f:Module.Dual F V,(score B L f)^2)≤7*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  let q:ℚ:=Fintype.card F
  let n:ℚ:=B.card
  let z:ℚ:=(zeroFibre B L).card
  have hq:1≤ q:=by dsimp [q];exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hz':z≤2:=by dsimp [z];exact_mod_cast hz
  have hz0:0≤ z:=by dsimp [z];positivity
  have hn':2≤ n:=by dsimp [n];exact_mod_cast hn
  have h:=score_energy_general B L (by omega) (5*Fintype.card F) hc
  rw [hd] at h
  push_cast at h
  change _≤ q^3*(q-1)*(n*(5*q)+(q-1)*z^2) at h
  apply h.trans
  calc
    q^3*(q-1)*(n*(5*q)+(q-1)*z^2)≤ q^3*q*(n*(5*q)+q*2^2):=by
      gcongr
      · linarith
      · linarith
    _=q^5*(5*n+4):=by ring
    _≤7*q^5*n:=by
      rw [show 7*q^5*n=q^5*(7*n) by ring]
      gcongr
      linarith

theorem rank_four_energy (B:Finset γ) (L:γ→ V) (hd:Module.finrank F V=4)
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

theorem signed_budget (B:Finset γ) (L:γ→ V) (hd:2≤ Module.finrank F V)
    (T:Finset (Module.Dual F V)) (t E:ℚ) (ht:0<t)
    (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀ f∈T,t≤ score B L f)
    (hE:(∑ f:Module.Dual F V,(score B L f)^2)≤ E):
    let S:=(univ:Finset (Module.Dual F V)).erase 0
    (S.card:ℚ)*(T.card:ℚ)*t^2≤4*((S\T).card:ℚ)*E:=by
  classical
  intro S
  let q:ℚ:=Fintype.card F
  let n:ℚ:=B.card
  have hq:1≤ q:=by dsimp [q];exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hq0:0<q:=by linarith
  have hsub:T⊆S:=by
    intro f hf
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro he
    have hh:=hpos f hf
    rw [he,score_zero] at hh
    change t≤(1-q)*n at hh
    have hneg: (1-q)*n≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [n];positivity)
    linarith
  have hcard:(S.card:ℚ)=q^(Module.finrank F V)-1:=by
    dsimp [S,q]
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
    rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
    push_cast
    ring
  have hq2:q^2≤ q^(Module.finrank F V):=pow_le_pow_right₀ hq hd
  have hmean:∑ f∈S,score B L f≤(S.card:ℚ)*(n/q):=by
    have h:=nonzero_score_mean B L hd
    apply h.trans
    change (q-1)*n≤(S.card:ℚ)*(n/q)
    rw [hcard]
    have hqmul:q*(q-1)≤ q^(Module.finrank F V)-1:=by nlinarith
    calc
      (q-1)*n=(q*(q-1))*(n/q):=by field_simp [ne_of_gt hq0]
      _≤ _:=mul_le_mul_of_nonneg_right hqmul (by dsimp [n];positivity)
  have hEs:∑ f∈S,(score B L f)^2≤ E:=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>sq_nonneg _)).trans hE
  have hgap:2*(n/q)≤ t:=by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hq0).mpr (by simpa [n,q,mul_comm] using hscale)
  exact half_gap_budget S T hsub (score B L) t (n/q) E hpos hmean ht.le hgap hEs

end Green68LowRich_SignedRankBudget

end

-- Exact helper Green68LowRich_SignedAffineRankCap, source SHA256 20fe8d7c3c962965aeb519fc7b35ad79d1fb8f7a01547b2af1ca7a59452604c1.
section

/-! Credit @eetswa7 (AI-assisted). Narrow standalone rank-two and
rank-three affine cap section bounds, using difference directions rather
than the heavier archived secant trace. Predicate/lift are definitionally
identical to the exact project Green68SecantProjectiveCap. -/
namespace Green68LowRich_SignedAffineRankCap
open Finset Submodule
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
private abbrev X (F:Type*):=Fin 4→ F
private abbrev AV (F:Type*):=F×X F
private def liftP (x:X F):AV F:=(1,x)
private def IsCap (A:Finset (X F)):Prop:=
  ∀ a∈A,∀ b∈A,a≠b→∀ t:F,t≠0→ t≠1→(1-t)•a+t•b∉A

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
  let g:P→ LinearMap.ker f:=fun a=>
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

theorem cap_rank_three (B:Finset (X F)) (cap:IsCap B) (S:Submodule F (AV F))
    (hS:Module.finrank F S≤3) (hs:∀x∈B,liftP x∈S) (hq:2≤ Fintype.card F):
    B.card≤5*Fintype.card F:=by
  classical
  by_cases h:B.Nonempty
  · have hh:=rank_cap_directions B cap S hs h
    let p:=Fintype.card F
    have hp:p^(Module.finrank F S-1)≤ p^2:=Nat.pow_le_pow_right (by omega) (by omega)
    have he:(B.card-1)*(p-1)≤ p^2-1:=hh.trans (Nat.sub_le_sub_right hp 1)
    have hfactor:p^2-1=(p+1)*(p-1):=by
      rw [Nat.mul_sub_left_distrib]
      have hp1:1≤ p:=by omega
      have hh:p^2+p=(p+1)*p:=by ring
      rw [←hh]
      omega
    rw [hfactor] at he
    have hh':B.card-1≤ p+1:=Nat.le_of_mul_le_mul_right he (by omega)
    dsimp [p] at hh'
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end Green68LowRich_SignedAffineRankCap

end

-- Exact helper Green68LowRich_SignedProjectionMoment, source SHA256 144016b3fb6ffc9b72de733a60563b565b66488106986bcdb6b98a8cb14ce3cb.
section

/-! Credit @eetswa7 (AI-assisted). Actual projected cap moment without
discarding the zero fibre or normalizing to a single chart. -/
namespace Green68LowRich_SignedProjectionMoment
open Finset Submodule
open Green68LowRich_SignedAffineRankCap Green68LowRich_SignedProjectionKernel
open Green68LowRich_SignedSubsetCovariance Green68LowRich_SignedRankBudget
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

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
  B.filter fun x=>proj L x=0

private noncomputable def rayFibre (B:Finset (X F)) (L:AV F→ₗ[F] V) (v:V):Finset (X F):=
  B.filter fun x=>proj L x≠0∧proj L x∈span F ({v}:Set V)

theorem zero_bound (B:Finset (X F)) (cap:IsCap (F:=F) B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2):(zeroFibre B L).card≤2:=by
  apply cap_rank_two _ _ (LinearMap.ker L) hk _ (Fintype.one_lt_card)
  · intro a ha b hb hab r hr0 hr1 hc
    exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab r hr0 hr1 (mem_filter.mp hc).1
  · intro x hx
    exact LinearMap.mem_ker.mpr (mem_filter.mp hx).2

theorem ray_bound_three (B:Finset (X F)) (cap:IsCap (F:=F) B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2) (v:V) (hv:v≠0) (hq:2≤ Fintype.card F):
    (rayFibre B L v).card≤5*Fintype.card F:=by
  apply cap_rank_three _ _ (Submodule.comap L (span F ({v}:Set V))) _ _ hq
  · intro a ha b hb hab r hr0 hr1 hc
    exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab r hr0 hr1 (mem_filter.mp hc).1
  · have h:=preimage_ray_dimension L v hv
    omega
  · intro x hx
    exact (mem_filter.mp hx).2.2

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
theorem rank_three_actual (B:Finset (X F)) (cap:IsCap (F:=F) B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=2)
    (hd:Module.finrank F V=3) (T:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0<t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68LowRich_SignedGroupedMoment.score B (proj L) f)
    (hq:2≤ Fintype.card F) (hn:2≤ B.card):
    let S:=(univ:Finset (Module.Dual F V)).erase 0
    (S.card:ℚ)*(T.card:ℚ)*t^2≤28*((S\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  have hz: (Green68LowRich_SignedGroupedMoment.zeroFibre B (proj L)).card≤2:=zero_bound B cap L (by omega)
  have hc: ∀v:V,v≠0→(Green68LowRich_SignedGroupedMoment.rayFibre (F:=F) B (proj L) v).card≤5*Fintype.card F:=
    fun v hv=>ray_bound_three B cap L (by omega) v hv hq
  have hE:=rank_three_energy B (proj L) hd hz hc hn
  have h:=signed_budget B (proj L) (by omega) T t _ ht hscale hpos hE
  dsimp at h ⊢
  calc
    _≤ _:=h
    _=_:=by ring

theorem rank_four_actual (B:Finset (X F)) (cap:IsCap (F:=F) B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=1)
    (hd:Module.finrank F V=4) (T:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0<t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68LowRich_SignedGroupedMoment.score B (proj L) f)
    (hn:2*Fintype.card F≤ B.card):
    let S:=(univ:Finset (Module.Dual F V)).erase 0
    (S.card:ℚ)*(T.card:ℚ)*t^2≤16*((S\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  have hz: (Green68LowRich_SignedGroupedMoment.zeroFibre B (proj L)).card≤2:=zero_bound B cap L (by omega)
  have hc: ∀v:V,v≠0→(Green68LowRich_SignedGroupedMoment.rayFibre (F:=F) B (proj L) v).card≤2:=
    fun v hv=>ray_bound_four B cap L (by omega) v hv
  have hE:=rank_four_energy B (proj L) hd hz hc hn
  have h:=signed_budget B (proj L) (by omega) T t _ ht hscale hpos hE
  dsimp at h ⊢
  calc
    _≤ _:=h
    _=_:=by ring

end Green68LowRich_SignedProjectionMoment

end

-- Exact helper Green68LowRich_SignedCanonicalBranch, source SHA256 a781efffb63f7e20a4cc873a0b8affd3d62397868c5d91389fde3766030103a6.
section

/-! Credit @eetswa7 (AI-assisted). Exact canonical rank-three/four
signed-deficit branch and actual low-score H1 tail closure when a
dual subspace is sufficiently filled by the maximal good band.
No claim that such a subspace is forced. -/
namespace Green68LowRich_SignedCanonicalBranch
open Finset Submodule
open Green68LowRich_SignedAffineRankCap Green68LowRich_SignedProjectionKernel
open Green68LowRich_SignedProjectionMoment
open scoped Classical

section CanonicalDefinitions
variable {F:Type*} [Field F] [Fintype F]
private abbrev AH (F:Type*) := (Fin 4→ F)×F

private def affineToDual (h : AH F) : Module.Dual F (AV F) :=
  { toFun := fun x=>h.2*x.1+∑ i:Fin 4,h.1 i*x.2 i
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

private def dualToAffine (f : Module.Dual F (AV F)) : AH F :=
  (fun i => f (0,Pi.single i 1), f (1,0))

theorem toDual_left (h:AH F) : dualToAffine (affineToDual h)=h := by
  classical
  apply Prod.ext
  · funext i
    change h.2*0 + ∑ j:Fin 4,h.1 j*((Pi.single i (1:F) : Fin 4→ F) j) = h.1 i
    simp [Pi.single_apply,sum_ite_eq']
  · simp [dualToAffine,affineToDual]

theorem affine_decompose (x:AV F) :
    x=x.1 • ((1,0):AV F)+∑ i:Fin 4,x.2 i • ((0,Pi.single i 1):AV F) := by
  classical
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext j
    simp [Prod.snd_sum,Pi.single_apply,sum_ite_eq']

theorem toDual_right (f:Module.Dual F (AV F)) :
    affineToDual (dualToAffine f)=f := by
  classical
  apply LinearMap.ext
  intro x
  have hh := congrArg f (affine_decompose x)
  rw [map_add,map_sum,map_smul] at hh
  simp_rw [map_smul] at hh
  change f (1,0)*x.1 + ∑ i:Fin 4,f (0,Pi.single i 1)*x.2 i = f x
  rw [hh]
  simp only [smul_eq_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i hi
    ring

private noncomputable def affineFormEquiv : AH F ≃ Module.Dual F (AV F) :=
  ⟨affineToDual,dualToAffine,toDual_left,toDual_right⟩

private noncomputable def affineScore (h:AH F) (x:Fin 4→ F) : ℚ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (Fintype.card F:ℚ) else 0

theorem eval_at_lift (h:AH F) (x:Fin 4→ F) :
    formScore (affineToDual h) (liftP x)=affineScore h x := by
  unfold formScore affineScore affineToDual liftP
  simp [add_comm]

/- Evaluation of a lifted point on all forms in a dual subspace. -/
private def evalOn (W:Submodule F (Module.Dual F (AV F))) :
    AV F→ₗ[F] Module.Dual F W :=
  W.subtype.dualMap.comp (Module.Dual.eval F (AV F))

theorem evalOn_apply (W:Submodule F (Module.Dual F (AV F)))
    (x:AV F) (w:W) : evalOn W x w=w.val x := rfl

theorem ker_evalOn (W:Submodule F (Module.Dual F (AV F))) :
    LinearMap.ker (evalOn W)=W.dualCoannihilator := by
  ext x
  rw [LinearMap.mem_ker,Submodule.mem_dualCoannihilator]
  constructor
  · intro h w hw
    have he:=congrArg (fun f:Module.Dual F W=>f ⟨w,hw⟩) h
    simpa [evalOn_apply] using he
  · intro h
    ext w
    exact h w.val w.property

private def bandForm (W:Submodule F (Module.Dual F (AV F)))
    (U:Finset (AH F)) (hU:∀ h∈U,affineToDual h∈W) (a:U) :
    Module.Dual F (Module.Dual F W) :=
  Module.Dual.eval F W ⟨affineToDual a.val,hU a.val a.property⟩

theorem bandForm_eval (W:Submodule F (Module.Dual F (AV F)))
    (U:Finset (AH F)) (hU:∀ h∈U,affineToDual h∈W) (a:U) (x:AV F) :
    bandForm W U hU a (evalOn W x)=affineToDual a.val x := rfl

theorem bandForm_injective (W:Submodule F (Module.Dual F (AV F)))
    (U:Finset (AH F)) (hU:∀ h∈U,affineToDual h∈W) :
    Function.Injective (bandForm W U hU) := by
  intro a b h
  apply Subtype.ext
  apply (affineFormEquiv (F:=F)).injective
  apply LinearMap.ext
  intro x
  exact congrArg (fun f:Module.Dual F (Module.Dual F W)=>f (evalOn W x)) h

private noncomputable def I (p:ℕ) [Fact p.Prime] (h:AH (ZMod p)) (x:Fin 4→ ZMod p) : ℤ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0

private noncomputable def D (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ ZMod p)) (h:AH (ZMod p)) : ℤ :=
  ∑ x∈B,I p h x

private noncomputable def R (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ ZMod p)) (t:ℤ) : Finset (AH (ZMod p)) :=
  univ.filter fun h=>t≤ D p B h ∧ D p B h<2*t

private noncomputable def Rsub (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ ZMod p)) (t:ℤ)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Finset (AH (ZMod p)) :=
  (R p B t).filter fun h=>affineToDual h∈W

theorem affineScore_cast (p:ℕ) [Fact p.Prime] (h:AH (ZMod p)) (x:Fin 4→ ZMod p) :
    affineScore h x=(I p h x:ℚ) := by
  unfold affineScore I
  rw [ZMod.card]
  split_ifs <;> push_cast <;> ring

end CanonicalDefinitions

theorem rank_evalOn_general {F:Type*} [Field F] [Fintype F]
    (W:Submodule F (Module.Dual F (AV F))) (r:ℕ) (hW:Module.finrank F W=r):
    Module.finrank F (LinearMap.ker (evalOn W))=5-r∧
      Module.finrank F (Module.Dual F W)=r:=by
  have hAV:Module.finrank F (AV F)=5:=by
    simp [AV,Module.finrank_prod,Module.finrank_pi_fintype]
  have h:=Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW,hAV] at h
  refine ⟨?_,(Subspace.dual_finrank_eq (K:=F) (V:=W)).trans hW⟩
  rw [ker_evalOn]
  omega

end Green68LowRich_SignedCanonicalBranch

end

-- Exact helper Green68LowRich_SparseFibreCollision, source SHA256 f2c37c319b746747255ffae395b259883dee65f6deb517f6dbf8ae1ac4c0a44c.
section

/-! Credit @eetswa7 (AI-assisted). Averaged sparse plane-fibre
interpolation collisions, using the actual no-three-collinear predicate.
Unlike pointwise sumset estimates, counts all nontrivial interpolation
parameters together, with only cubic (not quartic) collision budget. -/
namespace Green68LowRich_SparseFibreCollision
open Finset Submodule
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private def Cap (A:Finset V):Prop:=∀a∈A,∀b∈A,a≠b→∀t:F,t≠0→ t≠1→(1-t)•a+t•b∉A

private def interp (t:F) (z:V×V):V:=(1-t)•z.1+t•z.2

private noncomputable def offPairs (A:Finset V):Finset (V×V):=(A.product A).filter fun z=>z.1≠z.2

private noncomputable def collisions (A B:Finset V) (t:F):Finset ((V×V)×(V×V)):=
    ((A.product B).product (A.product B)).filter fun z=>z.1≠z.2∧interp t z.1=interp t z.2

private noncomputable def allCollisions (A B:Finset V) (T:Finset F):Finset (F×((V×V)×(V×V))):=
    (T.product ((A.product B).product (A.product B))).filter fun z=>z.2.1≠z.2.2∧interp z.1 z.2.1=interp z.1 z.2.2

theorem same_direction_unique (B:Finset V) (cap:Cap (F:=F) B) (d:V) (hd:d≠0)
    (b u v:V) (hb:b∈B) (hu:u∈B) (hv:v∈B) (hu0:u≠b) (hv0:v≠b)
    (huLine:u-b∈span F ({d}:Set V)) (hvLine:v-b∈span F ({d}:Set V)):u=v:=by
  obtain ⟨a,ha⟩:=mem_span_singleton.mp huLine
  obtain ⟨e,he⟩:=mem_span_singleton.mp hvLine
  have ha0:a≠0:=by intro h;apply hu0;rw [h,zero_smul] at ha;exact sub_eq_zero.mp ha.symm
  have he0:e≠0:=by intro h;apply hv0;rw [h,zero_smul] at he;exact sub_eq_zero.mp he.symm
  by_contra! hne
  let t:=e/a
  have ht0:t≠0:=div_ne_zero he0 ha0
  have ht1:t≠1:=by
    intro h
    have hh:e=a:= (div_eq_iff ha0).mp (by simpa [t] using h)
      |>.trans (one_mul _)
    apply hne
    rw [hh,ha] at he
    exact sub_left_inj.mp he
  have hh:v-b=t•(u-b):=by rw [←he,←ha,smul_smul,show t*a=e by dsimp [t];field_simp [ha0]]
  have hmix:v=(1-t)•b+t•u:=by rw [←sub_add_cancel v b,hh];module
  exact cap b hb u hu hu0.symm t ht0 ht1 (hmix ▸ hv)

theorem collision_ne {t:F} (ht0:t≠0) (ht1:t≠1) {z w:V×V} (hne:z≠w)
    (he:interp t z=interp t w):z.1≠w.1∧z.2≠w.2:=by
  have h10:1-t≠0:=sub_ne_zero.mpr (Ne.symm ht1)
  constructor
  · intro h
    apply hne
    have hh:=he
    unfold interp at hh
    rw [h] at hh
    exact Prod.ext h ((smul_right_injective _ ht0) (add_left_cancel hh))
  · intro h
    apply hne
    have hh:=he
    unfold interp at hh
    rw [h] at hh
    exact Prod.ext ((smul_right_injective _ h10) (add_right_cancel hh)) h

theorem collision_parallel {t:F} (ht0:t≠0) {z w:V×V} (he:interp t z=interp t w):
    w.2-z.2∈span F ({z.1-w.1}:Set V):=by
  refine mem_span_singleton.mpr ⟨(1-t)/t,?_⟩
  have hh:(1-t)•(z.1-w.1)=t•(w.2-z.2):=by
    have h':(1-t)•(z.1-w.1)-t•(w.2-z.2)=0:=by
      calc
        _=interp t z-interp t w:=by unfold interp;module
        _=0:=sub_eq_zero.mpr he
    exact sub_eq_zero.mp h'
  apply smul_right_injective _ ht0
  change t•(((1-t)/t)•(z.1-w.1))=t•(w.2-z.2)
  rw [smul_smul,show t*((1-t)/t)=1-t by field_simp [ht0]]
  exact hh

theorem collision_t_unique {t u:F} (ht0:t≠0) (hu0:u≠0) {z w:V×V} (hne:z.1≠w.1)
    (ht:interp t z=interp t w) (hu:interp u z=interp u w):t=u:=by
  have rel (s:F) (hs:s≠0) (h:interp s z=interp s w):((1-s)/s)•(z.1-w.1)=w.2-z.2:=by
    have hh:(1-s)•(z.1-w.1)=s•(w.2-z.2):=by
      have h':(1-s)•(z.1-w.1)-s•(w.2-z.2)=0:=by
        calc
          _=interp s z-interp s w:=by unfold interp;module
          _=0:=sub_eq_zero.mpr h
      exact sub_eq_zero.mp h'
    apply smul_right_injective _ hs
    change s•(((1-s)/s)•(z.1-w.1))=s•(w.2-z.2)
    rw [smul_smul,show s*((1-s)/s)=1-s by field_simp [hs]]
    exact hh
  have hh:(1-t)/t=(1-u)/u:=smul_left_injective F (sub_ne_zero.mpr hne) ((rel t ht0 ht).trans (rel u hu0 hu).symm)
  field_simp [ht0,hu0] at hh
  linear_combination -hh

theorem offPairs_card (A:Finset V):(offPairs A).card=A.card*(A.card-1):=by
  classical
  have he:(offPairs A).card=∑a∈A,(A.erase a).card:=by
    have hsub:∀z∈offPairs A,z.1∈A:=fun z hz=>(mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise hsub]
    apply sum_congr rfl
    intro a ha
    have hEq:((offPairs A).filter fun z=>z.1=a)=(A.erase a).image (fun b=>(a,b)):=by
      ext z;constructor
      · intro hz
        have hh:z.1=a:=(mem_filter.mp hz).2
        have hzn:z.1≠z.2:=(mem_filter.mp (mem_filter.mp hz).1).2
        have hzA:z.2∈A:=(mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
        exact mem_image.mpr ⟨z.2,mem_erase.mpr ⟨fun h=>hzn (hh.trans h.symm),hzA⟩,Prod.ext hh.symm rfl⟩
      · intro hz
        obtain ⟨b,hb,rfl⟩:=mem_image.mp hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,(mem_erase.mp hb).2⟩,(mem_erase.mp hb).1.symm⟩,rfl⟩
    rw [hEq,card_image_of_injective _ (fun b c h=>congrArg Prod.snd h)]
  rw [he]
  calc
    _=∑_a∈A,(A.card-1):=sum_congr rfl (fun a ha=>card_erase_of_mem ha)
    _=_:=by simp

theorem collision_total_bound (A B:Finset V) (capB:Cap (F:=F) B) (T:Finset F)
    (hT:∀t∈T,t≠0∧t≠1):
    (allCollisions A B T).card≤ A.card*(A.card-1)*B.card:=by
  classical
  let f:F×((V×V)×(V×V))→(V×V)×V:=fun z=>((z.2.1.1,z.2.2.1),z.2.1.2)
  have h:=card_le_card_of_injOn (f:=f) (s:=allCollisions A B T) (t:=(offPairs A).product B) ?_ ?_
  · simpa [offPairs_card,card_product] using h
  · intro z hz
    have ht:=hT _ (mem_product.mp (mem_filter.mp hz).1).1
    have hcol: z.2.1≠z.2.2∧interp z.1 z.2.1=interp z.1 z.2.2:=(mem_filter.mp hz).2
    have hne:=collision_ne ht.1 ht.2 hcol.1 hcol.2
    have hmem:=mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hmem.1).1,(mem_product.mp hmem.2).1⟩,hne.1⟩,(mem_product.mp hmem.1).2⟩
  · intro z hz w hw he
    have ht:=hT _ (mem_product.mp (mem_filter.mp hz).1).1
    have hu:=hT _ (mem_product.mp (mem_filter.mp hw).1).1
    have hcol: z.2.1≠z.2.2∧interp z.1 z.2.1=interp z.1 z.2.2:=(mem_filter.mp hz).2
    have hcol':w.2.1≠w.2.2∧interp w.1 w.2.1=interp w.1 w.2.2:=(mem_filter.mp hw).2
    have hn:=collision_ne ht.1 ht.2 hcol.1 hcol.2
    have hn':=collision_ne hu.1 hu.2 hcol'.1 hcol'.2
    have h1:z.2.1.1=w.2.1.1:=congrArg (fun x=>(x.1.1)) he
    have h2:z.2.2.1=w.2.2.1:=congrArg (fun x=>(x.1.2)) he
    have h3:z.2.1.2=w.2.1.2:=congrArg (fun x:(V×V)×V=>x.2) he
    have hp:=collision_parallel ht.1 hcol.2
    have hp':=collision_parallel hu.1 hcol'.2
    rw [←h1,←h2,←h3] at hp'
    have hzmem:=mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2
    have hwmem:=mem_product.mp (mem_product.mp (mem_filter.mp hw).1).2
    have h4:z.2.2.2=w.2.2.2:=same_direction_unique B capB (z.2.1.1-z.2.2.1) (sub_ne_zero.mpr hn.1)
      z.2.1.2 z.2.2.2 w.2.2.2 (mem_product.mp hzmem.1).2 (mem_product.mp hzmem.2).2 (mem_product.mp hwmem.2).2
      hn.2.symm (by rw [h3];exact hn'.2.symm) hp hp'
    have hP:z.2=w.2:=Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
    have hcol'':interp w.1 z.2.1=interp w.1 z.2.2:=by rw [hP];exact hcol'.2
    exact Prod.ext (collision_t_unique ht.1 hu.1 hn.1 hcol.2 hcol'') hP

end Green68LowRich_SparseFibreCollision

end

-- Exact helper Green68LowRich_RadialSecantMass, source SHA256 43d50fd8beb8873de8534940f09778c6ab88eb6630c1ebe47ecd54a465a451bb.
section

/-! Credit @eetswa7 (AI-assisted). Radial affine fibre secant mass:
every point in a cap arc outside the common radical line has at least
m-2 distinct radial secant centres, provided its parallel fibre has
at most two points. -/
namespace Green68LowRich_RadialSecantMass
open Finset Green68LowRich_SparseFibreCollision
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private noncomputable def cross (S:Finset V) (L:V→ₗ[F] F) (a:V) : Finset V :=
  S.filter fun b=>L b≠L a
private noncomputable def ratio (L:V→ₗ[F] F) (a b:V):F:=L a/(L a-L b)
private noncomputable def centre (L:V→ₗ[F] F) (a b:V):V:=interp (ratio L a b) (a,b)
private noncomputable def centres (S:Finset V) (L:V→ₗ[F] F) (a:V):Finset V:=(cross S L a).image (centre L a)

theorem ratio_ne (L:V→ₗ[F] F) (a b:V) (ha:L a≠0) (hb:L b≠0)(hab:L b≠L a):
  ratio L a b≠0 ∧ ratio L a b≠1 := by
  have hd:L a-L b≠0:=sub_ne_zero.mpr hab.symm
  refine ⟨div_ne_zero ha hd,?_⟩
  intro h
  unfold ratio at h
  have e: L a = L a-L b := by
    simpa using (div_eq_iff hd).mp h
  exact hb (by linear_combination e)

theorem centre_zero (L:V→ₗ[F] F) (a b:V) (hab:L b≠L a):
    L (centre L a b)=0:=by
  have hd:L a-L b≠0:=sub_ne_zero.mpr hab.symm
  unfold centre interp ratio
  simp only [map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem centre_injective (S:Finset V) (cap:Cap (F:=F) S) (L:V→ₗ[F] F)
    (a:V)(ha:a∈S)(ha0:L a≠0)(hS:∀b∈S,L b≠0):
    Set.InjOn (centre L a) ↑(cross S L a):=by
  intro b hb c hc h
  have hb':b∈S∧L b≠L a:=mem_filter.mp hb
  have hc':c∈S∧L c≠L a:=mem_filter.mp hc
  have ht:=ratio_ne L a b ha0 (hS b hb'.1) hb'.2
  have hu:=ratio_ne L a c ha0 (hS c hc'.1) hc'.2
  have hab:b≠a:=fun e=>hb'.2 (congrArg L e)
  have hac:c≠a:=fun e=>hc'.2 (congrArg L e)
  have e : (ratio L a b) • (b-a) = (ratio L a c) • (c-a) := by
    have e':centre L a b - centre L a c = 0 := sub_eq_zero.mpr h
    unfold centre interp at e'
    apply sub_eq_zero.mp
    calc
      (ratio L a b) • (b-a) - (ratio L a c) • (c-a) =
        ((1-ratio L a b)•a+ratio L a b•b)-((1-ratio L a c)•a+ratio L a c•c) := by module
      _ = 0 := e'
  by_contra hbc
  let t:=ratio L a b / ratio L a c
  have ht0:t≠0:=div_ne_zero ht.1 hu.1
  have ee:c-a=t•(b-a):=by
    apply smul_right_injective _ hu.1
    change ratio L a c • (c-a) = ratio L a c • (t•(b-a))
    rw [smul_smul,show ratio L a c*t=ratio L a b by dsimp [t];field_simp [hu.1]]
    exact e.symm
  have ht1:t≠1:=by intro ht1;rw [ht1,one_smul] at ee; exact hbc (sub_left_inj.mp ee.symm)
  have ec:c=(1-t)•a+t•b:=by rw [←sub_add_cancel c a,ee];module
  exact cap a ha b hb'.1 hab.symm t ht0 ht1 (ec ▸ hc'.1)

theorem centre_card_lower (S:Finset V)(cap:Cap (F:=F) S)(L:V→ₗ[F] F)
    (hS:∀b∈S,L b≠0)(a:V)(ha:a∈S)
    (hsame: (S.filter fun b=>L b=L a).card≤2):
    S.card≤(centres S L a).card+2:=by
  classical
  rw [centres,card_image_of_injOn (centre_injective S cap L a ha (hS a ha) hS)]
  have h:=card_filter_add_card_filter_not (s:=S) (p:=fun b=>L b=L a)
  change (S.filter fun b=>L b=L a).card+(cross S L a).card=S.card at h
  omega

/- Each summand is the number of endpoints matched through one radial centre. -/
private noncomputable def matched (S:Finset V) (L:V→ₗ[F] F) (c:V):Finset V:=
  S.filter fun a=>c∈centres S L a

theorem fibre_mass (S C:Finset V) (cap:Cap (F:=F) S) (L:V→ₗ[F] F)
    (hS:∀b∈S,L b≠0)
    (hsame:∀a∈S,(S.filter fun b=>L b=L a).card≤2)
    (hC:∀a∈S,centres S L a⊆C):
    S.card*(S.card-2)≤∑ c∈C,(matched S L c).card:=by
  classical
  have hsum : (∑ c∈C,(matched S L c).card)= ∑ a∈S,(centres S L a).card := by
    have eqc (c:V):(matched S L c).card=∑ a∈S,if c∈centres S L a then (1:ℕ) else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    simp_rw [eqc]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he:C.filter (fun c=>c∈centres S L a)=centres S L a:=by
      ext c;constructor
      · exact fun h=>(mem_filter.mp h).2
      · exact fun h=>mem_filter.mpr ⟨hC a ha h,h⟩
    rw [he];norm_cast
  rw [hsum]
  calc
    S.card*(S.card-2)=∑ a∈S,(S.card-2):=by simp
    _≤ _:= by
      apply sum_le_sum
      intro a ha
      have hh:=centre_card_lower S cap L hS a ha (hsame a ha)
      omega

/- Summing over fibres and taking the common radical centre gives a
single exterior centre with many matched endpoints. -/
theorem common_centre {I:Type*}(J:Finset I)(C:Finset V)(hC0:C.Nonempty)
    (S:I→ Finset V)(L:I→ V→ₗ[F] F)
    (hcap:∀i∈J,Cap (F:=F) (S i))
    (hS:∀i∈J,∀b∈S i,L i b≠0)
    (hsame:∀i∈J,∀a∈S i,((S i).filter fun b=>L i b=L i a).card≤2)
    (hC:∀i∈J,∀a∈S i,centres (S i) (L i) a⊆C):
    ∃c∈C, (∑ i∈J,(S i).card*((S i).card-2))≤ C.card*(∑ i∈J,(matched (S i) (L i) c).card):=by
  classical
  have H:(∑ i∈J,(S i).card*((S i).card-2))≤∑ c∈C,∑ i∈J,(matched (S i) (L i) c).card:=by
    rw [sum_comm]
    exact sum_le_sum fun i hi=>fibre_mass (S i) C (hcap i hi) (L i) (hS i hi) (hsame i hi) (hC i hi)
  obtain ⟨c,hc,hm⟩:=exists_max_image C (fun c=>∑ i∈J,(matched (S i) (L i) c).card) hC0
  refine ⟨c,hc,H.trans ?_⟩
  calc
    _≤∑ _x∈C,∑ i∈J,(matched (S i) (L i) c).card:=sum_le_sum hm
    _=_:=by simp

end Green68LowRich_RadialSecantMass

end

-- Exact helper Green68LowRich_SparseFibreImageBound, source SHA256 f4f5775cf48ee0d6f0645cb4e038e955cac969b4cea0cf58a04b77e76476eec6.
section

/-! Credit @eetswa7 (AI-assisted). Exact collision-to-image conversion
and occupied-position average for sparse fibre interpolations. -/
namespace Green68LowRich_SparseFibreImageBound
open Finset Green68LowRich_SparseFibreCollision
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private noncomputable def imageInterp (A B:Finset V) (t:F):Finset V:=(A.product B).image (interp t)

theorem mem_offPairs (P:Finset (V×V)) (z:(V×V)×(V×V)):
    z∈offPairs P↔z.1∈P∧z.2∈P∧z.1≠z.2:=by
  classical
  letI : DecidableEq (V×V) := Classical.decEq _
  unfold offPairs
  rw [mem_filter]
  simp only [product_eq_sprod,mem_product]
  tauto

theorem mem_collisions (A B:Finset V) (t:F) (z:(V×V)×(V×V)):
    z∈collisions A B t↔z.1∈A.product B∧z.2∈A.product B∧z.1≠z.2∧interp t z.1=interp t z.2:=by
  classical
  unfold collisions
  rw [mem_filter]
  simp only [product_eq_sprod,mem_product]
  tauto

theorem mem_allCollisions (A B:Finset V) (T:Finset F) (z:F×((V×V)×(V×V))):
    z∈allCollisions A B T↔z.1∈T∧z.2∈collisions A B z.1:=by
  classical
  unfold allCollisions
  rw [mem_filter,mem_collisions]
  simp only [product_eq_sprod,mem_product]
  tauto

theorem collisions_fibre (A B:Finset V) (t:F) (s:V):
    ((collisions A B t).filter fun z=>interp t z.1=s)=offPairs ((A.product B).filter fun z=>interp t z=s):=by
  classical
  ext z
  simp only [mem_filter,mem_collisions,mem_offPairs]
  constructor
  · rintro ⟨⟨ha,hb,hn,he⟩,h1⟩
    exact ⟨⟨ha,h1⟩,⟨hb,he.symm.trans h1⟩,hn⟩
  · rintro ⟨⟨ha,h1⟩,⟨hb,h2⟩,hn⟩
    exact ⟨⟨ha,hb,hn,h1.trans h2.symm⟩,h1⟩

theorem image_loss (A B:Finset V) (t:F):
    2*(A.card*B.card)≤2*(imageInterp A B t).card+(collisions A B t).card:=by
  classical
  let P:=A.product B
  let I:=imageInterp A B t
  let r:V→ℕ:=fun s=>(P.filter fun z=>interp t z=s).card
  have hP:P.card=∑s∈I,r s:=card_eq_sum_card_fiberwise (f:=interp t) (fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩)
  have hC:(collisions A B t).card=∑s∈I,r s*(r s-1):=by
    have hsub:∀z∈collisions A B t,interp t z.1∈I:=fun z hz=>mem_image.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,rfl⟩
    rw [card_eq_sum_card_fiberwise hsub]
    apply sum_congr rfl
    intro s hs
    rw [collisions_fibre,offPairs_card]
  have hr:∀s∈I,0<r s:=by
    intro s hs
    obtain ⟨x,hx,hxs⟩:=mem_image.mp hs
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxs⟩⟩
  have hb:∑s∈I,2*r s≤∑s∈I,(2+r s*(r s-1)):=by
    apply sum_le_sum
    intro s hs
    have hp:=hr s hs
    by_cases hh:r s=1
    · simp [hh]
    · have h2:2≤ r s:=by omega
      have hsub:r s-1+1=r s:=by omega
      have hm:=Nat.mul_le_mul_right (r s-1) h2
      nlinarith only [hm,hsub]
  rw [←mul_sum,←hP,sum_add_distrib,←hC,sum_const,nsmul_eq_mul] at hb
  simpa [P,I,card_product,mul_comm] using hb

theorem allCollisions_sum (A B:Finset V) (T:Finset F):
    (allCollisions A B T).card=∑t∈T,(collisions A B t).card:=by
  classical
  have hsub:∀z∈allCollisions A B T,z.1∈T:=fun z hz=>(mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise hsub]
  apply sum_congr rfl
  intro t ht
  have he:((allCollisions A B T).filter fun z=>z.1=t)=(collisions A B t).image (fun z=>(t,z)):=by
    ext z
    constructor
    · intro hz
      have hh:z.1=t:=(mem_filter.mp hz).2
      have hzC:= (mem_allCollisions A B T z).mp (mem_filter.mp hz).1
      rw [hh] at hzC
      exact mem_image.mpr ⟨z.2,hzC.2,Prod.ext hh.symm rfl⟩
    · intro hz
      obtain ⟨uv,huv,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨(mem_allCollisions A B T (t,uv)).mpr ⟨ht,huv⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)]

theorem averaged_image_bound (A B:Finset V) (capB:Cap (F:=F) B) (T:Finset F)
    (hT:∀t∈T,t≠0∧t≠1):
    2*T.card*A.card*B.card≤2*(∑t∈T,(imageInterp A B t).card)+A.card*(A.card-1)*B.card:=by
  classical
  have hh:∑t∈T,2*(A.card*B.card)≤∑t∈T,(2*(imageInterp A B t).card+(collisions A B t).card):=sum_le_sum (fun t _=>image_loss A B t)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←allCollisions_sum] at hh
  have hC:=collision_total_bound A B capB T hT
  nlinarith only [hh,hC]

end Green68LowRich_SparseFibreImageBound

end

-- Exact helper Green68LowRich_SharedSourceSecantOverlap, source SHA256 69315b70ef4cfdaedbca9557ef3d40dbbc3347d0c422ce14556a9753a7be80a6.
section

/-! Credit @eetswa7 (AI-assisted). Independent cross-base-pair overlap
bound for two projected secants sharing one source base. After projection
to the same third base position, a collision forces the other endpoint
onto a single affine line; cap uniqueness bounds its multiplicity by two. -/
namespace Green68LowRich_SharedSourceSecantOverlap
open Finset Submodule Green68LowRich_SparseFibreCollision
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private noncomputable def crossFibre (C:Finset V) (T:Finset F) (lambda:F) (a a' b:V):Finset (F×V):=
  (T.product C).filter fun z=>interp (lambda*z.1) (a,b)=interp z.1 (a',z.2)

private noncomputable def crossAll (A B C:Finset V) (T:Finset F) (lambda:F):Finset (((V×V)×V)×(F×V)):=
  (((offPairs A).product B).product (T.product C)).filter fun z=>
    interp (lambda*z.2.1) (z.1.1.1,z.1.2)=interp z.2.1 (z.1.1.2,z.2.2)

theorem cross_formula (lambda s:F) (a a' b c:V) (hs:s≠0)
    (he:interp (lambda*s) (a,b)=interp s (a',c)):
    c=a'+lambda•(b-a)+s⁻¹•(a-a'):=by
  have h:s•c=s•a'+(lambda*s)•(b-a)+(a-a'):=by
    have hh:s•c-(s•a'+(lambda*s)•(b-a)+(a-a'))=0:=by
      calc
        _=interp s (a',c)-interp (lambda*s) (a,b):=by unfold interp;module
        _=0:=sub_eq_zero.mpr he.symm
    exact sub_eq_zero.mp hh
  apply smul_right_injective _ hs
  change s•c=s•(a'+lambda•(b-a)+s⁻¹•(a-a'))
  rw [smul_add,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hs,one_smul,mul_comm s lambda]
  exact h

theorem line_cap_card (C:Finset V) (cap:Cap (F:=F) C) (o d:V) (hd:d≠0):
    (C.filter fun c=>c-o∈span F ({d}:Set V)).card≤2:=by
  classical
  let U:=C.filter fun c=>c-o∈span F ({d}:Set V)
  by_cases h:U.Nonempty
  · obtain ⟨b,hb⟩:=h
    by_cases h':(U.erase b).Nonempty
    · obtain ⟨u,hu⟩:=h'
      have huU:u∈U:=(mem_erase.mp hu).2
      have hu0:u≠b:=(mem_erase.mp hu).1
      have hbC:b∈C:=(mem_filter.mp hb).1
      have huC:u∈C:=(mem_filter.mp huU).1
      have hline(c:V)(hc:c∈U):c-b∈span F ({d}:Set V):=by
        have hh:=sub_mem (mem_filter.mp hc).2 (mem_filter.mp hb).2
        simpa [sub_sub_sub_cancel_right] using hh
      have hsub:U⊆{b,u}:=by
        intro c hc
        by_cases h:c=b
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (same_direction_unique C cap d hd b c u hbC
            (mem_filter.mp hc).1 huC h hu0 (hline c hc) (hline u huU))))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    · have hz:U.erase b=∅:=not_nonempty_iff_eq_empty.mp h'
      have hh:=card_erase_of_mem hb
      rw [hz,card_empty] at hh
      change U.card≤2
      omega
  · change U.card≤2
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem crossFibre_card (C:Finset V) (cap:Cap (F:=F) C) (T:Finset F) (lambda:F)
    (hT:∀s∈T,s≠0) (a a' b:V) (hne:a≠a'):
    (crossFibre C T lambda a a' b).card≤2:=by
  classical
  let o:=a'+lambda•(b-a)
  let d:=a-a'
  have hd:d≠0:=sub_ne_zero.mpr hne
  have hsub:(crossFibre C T lambda a a' b).card≤(C.filter fun c=>c-o∈span F ({d}:Set V)).card:=by
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      have hzM:=mem_product.mp (mem_filter.mp hz).1
      have he:=cross_formula lambda z.1 a a' b z.2 (hT z.1 hzM.1) (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨hzM.2,mem_span_singleton.mpr ⟨z.1⁻¹,by change z.1⁻¹•(a-a')=z.2-o;rw [he];dsimp [o];abel⟩⟩
    · intro z hz w hw he
      have hzs:=hT _ (mem_product.mp (mem_filter.mp hz).1).1
      have hws:=hT _ (mem_product.mp (mem_filter.mp hw).1).1
      have hzF:=cross_formula lambda z.1 a a' b z.2 hzs (mem_filter.mp hz).2
      have hwF:=cross_formula lambda w.1 a a' b w.2 hws (mem_filter.mp hw).2
      have hh:z.1⁻¹•d=w.1⁻¹•d:=by
        apply add_left_cancel (a:=o)
        change a'+lambda•(b-a)+z.1⁻¹•(a-a')=a'+lambda•(b-a)+w.1⁻¹•(a-a')
        rw [←hzF,←hwF,he]
      have hi:z.1⁻¹=w.1⁻¹:=smul_left_injective F hd hh
      exact Prod.ext (inv_injective hi) he
  exact hsub.trans (line_cap_card C cap o d hd)

theorem cross_total_bound (A B C:Finset V) (capC:Cap (F:=F) C) (T:Finset F) (lambda:F)
    (hT:∀s∈T,s≠0):
    (crossAll A B C T lambda).card≤2*A.card*(A.card-1)*B.card:=by
  classical
  let P:Finset ((V×V)×V):=(offPairs A).product B
  have hsub:∀z∈crossAll A B C T lambda,z.1∈P:=fun z hz=>(mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise hsub]
  calc
    _≤∑ _x∈P,2:=by
      apply sum_le_sum
      intro x hx
      have hne:x.1.1≠x.1.2:=(mem_filter.mp (mem_product.mp hx).1).2
      have he:((crossAll A B C T lambda).filter fun z=>z.1=x)=(crossFibre C T lambda x.1.1 x.1.2 x.2).image (fun z=>(x,z)):=by
        ext z
        constructor
        · intro hz
          have hh:z.1=x:=(mem_filter.mp hz).2
          have hzM: z.2∈T.product C:=(mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
          have hzQ:interp (lambda*z.2.1) (z.1.1.1,z.1.2)=interp z.2.1 (z.1.1.2,z.2.2):=(mem_filter.mp (mem_filter.mp hz).1).2
          rw [hh] at hzQ
          exact mem_image.mpr ⟨z.2,mem_filter.mpr ⟨hzM,hzQ⟩,Prod.ext hh.symm rfl⟩
        · intro hz
          obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2⟩,rfl⟩
      rw [he,card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)]
      exact crossFibre_card C capC T lambda hT x.1.1 x.1.2 x.2 hne
    _=_:=by simp [P,card_product,offPairs_card];ring

end Green68LowRich_SharedSourceSecantOverlap

end

-- Exact helper Green68LowRich_RadialSecantProjection, source SHA256 93a9a6ef32c346ea0f5bc12a1acb917e4e921e5479d067e201d79bf6e1be58db.
section

/-! Credit @eetswa7 (AI-assisted). Actual arbitrary cap radial linear
projection to a quotient with one-dimensional kernel: all ray-plane
fibres yield simultaneously many secant endpoints through a common
kernel point. -/
namespace Green68LowRich_RadialSecantProjection
open Finset Submodule Green68LowRich_RadialSecantMass Green68LowRich_SparseFibreCollision
open Green68LowRich_SharedSourceSecantOverlap
open scoped Classical
variable {F V Z:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z]

theorem cap_subset {A S:Finset V} (h:S⊆A) (cap:Cap (F:=F) A):Cap (F:=F) S:=by
  intro a ha b hb hab t ht0 ht1 hm
  exact cap a (h ha) b (h hb) hab t ht0 ht1 (h hm)

private noncomputable def radical (v:V):Finset V:=(univ:Finset F).image fun a=>a•v

theorem radical_card (v:V)(hv:v≠0):(radical (F:=F) v).card=Fintype.card F:=by
  classical
  unfold radical
  rw [card_image_of_injective _ (fun a b h=>smul_left_injective F hv h),card_univ]

theorem radial_projection {I:Type*}(J:Finset I)(A:Finset V)(cap:Cap (F:=F) A)
    (P:V→ₗ[F] Z)(v:V)(hv:v≠0)(hker:LinearMap.ker P=span F ({v}:Set V))
    (S:I→ Finset V)(L:I→ V→ₗ[F] F)(d:I→ Z)
    (hsub:∀i∈J,S i⊆A)
    (hS:∀i∈J,∀a∈S i,L i a≠0)
    (hP:∀i∈J,∀a∈S i,P a=L i a•d i):
    ∃c∈radical (F:=F) v,
      (∑ i∈J,(S i).card*((S i).card-2))≤
        Fintype.card F*(∑ i∈J,(matched (S i) (L i) c).card):=by
  classical
  have hC0:(radical (F:=F) v).Nonempty:=⟨0,by
    unfold radical;exact mem_image.mpr ⟨0,mem_univ _,zero_smul _ _⟩⟩
  have hsame:∀i∈J,∀a∈S i,((S i).filter fun b=>L i b=L i a).card≤2 := by
    intro i hi a ha
    have hle:( (S i).filter fun b=>L i b=L i a)⊆(S i).filter (fun b=>b-a∈span F ({v}:Set V)):=by
      intro b hb
      have e:=mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨e.1,?_⟩
      rw [←hker,LinearMap.mem_ker,map_sub,hP i hi b e.1,hP i hi a ha,e.2,sub_self]
    exact (card_le_card hle).trans (line_cap_card (S i) (cap_subset (hsub i hi) cap) a v hv)
  have hcent:∀i∈J,∀a∈S i,centres (S i) (L i) a⊆radical (F:=F) v := by
    intro i hi a ha c hc
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hc
    have hb':b∈S i ∧ L i b≠L i a:=mem_filter.mp hb
    have hz:P (centre (L i) a b)=0:=by
      have e: (L i) (centre (L i) a b)=0:=centre_zero (L i) a b hb'.2
      unfold centre interp at e ⊢
      simp only [map_smul,map_add] at e
      simp only [map_smul,map_add,hP i hi a ha,hP i hi b hb'.1,smul_smul]
      rw [←add_smul]
      simp only [smul_eq_mul] at e
      rw [e]
      exact zero_smul _ _
    have hk:centre (L i) a b∈LinearMap.ker P:=LinearMap.mem_ker.mpr hz
    rw [hker] at hk
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hk
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩

  obtain ⟨c,hc,hh⟩:=common_centre J (radical (F:=F) v) hC0 S L
    (fun i hi=>cap_subset (hsub i hi) cap) hS hsame hcent
  rw [radical_card v hv] at hh
  exact ⟨c,hc,hh⟩

end Green68LowRich_RadialSecantProjection

end

-- Exact helper Green68LowRich_RankThreeRadialChart, source SHA256 2cf4e003cdb9199ecc3c42a5e86368af7e80efc6f65c36c3241ec0226d00b0a7.
section

/-! Credit @eetswa7 (AI-assisted). Exact canonical rank-three chart
when the constant affine form is missing: translation by an affine
radical point identifies all nonzero projected rays with linear
projection rays of a quotient with one-dimensional kernel. -/
namespace Green68LowRich_RankThreeRadialChart
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

private def spatial (W:Submodule F (Module.Dual F (AV F))):X F→ₗ[F] Module.Dual F W :=
  (evalOn W).comp (LinearMap.inr F F (X F))

theorem radical_anchor (W:Submodule F (Module.Dual F (AV F)))
    (hconst:LinearMap.fst F F (X F)∉W):
    ∃a:X F,evalOn W (liftP a)=0:=by
  classical
  have hx:∃x∈LinearMap.ker (evalOn W),x.1≠0:=by
    by_contra! h
    apply hconst
    rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),Submodule.mem_dualAnnihilator]
    intro x hx
    exact h x (by rw [ker_evalOn];exact hx)
  obtain ⟨x,hx,hx0⟩:=hx
  let a:=x.1⁻¹•x.2
  refine ⟨a,?_⟩
  have he:liftP a=x.1⁻¹•x:=by
    apply Prod.ext
    · simp [liftP,smul_eq_mul,hx0]
    · rfl
  rw [he,map_smul,LinearMap.mem_ker.mp hx,smul_zero]

theorem translated_eval (W:Submodule F (Module.Dual F (AV F))) (a x:X F)
    (ha:evalOn W (liftP a)=0):
    evalOn W (liftP x)=spatial W (x-a):=by
  have hh:liftP x=liftP a+(0,x-a):=by simp [liftP,Prod.add_def]
  rw [hh,map_add,ha,zero_add]
  rfl

theorem radial_chart (W:Submodule F (Module.Dual F (AV F)))
    (hW:Module.finrank F W=3)
    (hconst:LinearMap.fst F F (X F)∉W):
    ∃ a:X F, ∃v:X F,v≠0∧evalOn W (liftP a)=0∧
      LinearMap.ker (spatial W)=span F ({v}:Set (X F)) ∧
      ∀x:X F,evalOn W (liftP x)=spatial W (x-a):=by
  classical
  obtain ⟨a,ha⟩:=radical_anchor W hconst
  obtain ⟨hk,hr⟩:=rank_evalOn_general W 3 hW
  have hdim:Module.finrank F (AV F)=5:=by simp [AV,Module.finrank_prod,Module.finrank_pi_fintype]
  have hfull:LinearMap.range (evalOn W)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    have h:=LinearMap.finrank_range_add_finrank_ker (evalOn W)
    rw [hdim,hk] at h
    omega
  have hs:Function.Surjective (spatial W):=by
    intro z
    obtain ⟨x,hx⟩:=LinearMap.range_eq_top.mp hfull z
    refine ⟨x.2-x.1•a,?_⟩
    have he:x=x.1•liftP a+(0,x.2-x.1•a):=by
      apply Prod.ext <;> simp [liftP,Prod.add_def,smul_eq_mul]
    rw [he,map_add,map_smul,ha,smul_zero,zero_add] at hx
    exact hx
  have hk1:Module.finrank F (LinearMap.ker (spatial W))=1:=by
    have h:=LinearMap.finrank_range_add_finrank_ker (spatial W)
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,hr] at h
    have hdim':Module.finrank F (X F)=4:=by simp [X,Module.finrank_pi_fintype]
    omega
  obtain ⟨v,hv,hall⟩:=finrank_eq_one_iff'.mp hk1
  have hv':(v:X F)≠0:=by intro h;apply hv;exact Subtype.ext h
  refine ⟨a,v,hv',ha,?_,fun x=>translated_eval W a x ha⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht⟩:=hall ⟨x,hx⟩
    exact mem_span_singleton.mpr ⟨t,congrArg Subtype.val ht⟩
  · intro hx
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hx
    rw [←ht]
    exact smul_mem _ _ v.property

end Green68LowRich_RankThreeRadialChart

end

-- Exact helper Green68LowRich_RankThreeRadialNative, source SHA256 9d7ea1cce05827b16cf8bbd605a8655bcb2c99dfc2349ab868e60aabfc61d316.
section

/-! Credit @eetswa7 (AI-assisted). The radial secant mass estimate
on the actual nonzero projective fibres of the rank-three affine dual chart. -/
namespace Green68LowRich_RankThreeRadialNative
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeRadialChart Green68LowRich_RadialSecantProjection Green68LowRich_RadialSecantMass
open Green68LowRich_SparseFibreCollision
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

private noncomputable def lowRichTranslate (A:Finset (X F)) (a:X F):Finset (X F):=
  A.image (fun x=>x-a)

theorem translate_card (A:Finset (X F)) (a:X F):(lowRichTranslate A a).card=A.card:=by
  classical
  unfold lowRichTranslate
  exact card_image_of_injective _ (fun x y h=>sub_left_inj.mp h)

theorem translate_cap (A:Finset (X F)) (a:X F) (cap:IsCap A):
    Cap (F:=F) (lowRichTranslate A a):=by
  classical
  intro x hx y hy hxy t ht0 ht1 hz
  obtain ⟨x',hx',rfl⟩:=mem_image.mp hx
  obtain ⟨y',hy',rfl⟩:=mem_image.mp hy
  obtain ⟨z',hz',he⟩:=mem_image.mp hz
  have hxy':x'≠y':=fun h=>hxy (by rw [h])
  have ez:z'=(1-t)•x'+t•y':=by
    calc
      z'=z'-a+a:=by abel
      _=(1-t)•(x'-a)+t•(y'-a)+a:=by rw [he]
      _=(1-t)•x'+t•y':=by module
  exact cap x' hx' y' hy' hxy' t ht0 ht1 (ez ▸ hz')

private noncomputable def fibre (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))
    (d:Module.Dual F W):Finset (X F):=
  A.filter fun x=>evalOn W (liftP x)≠0 ∧ evalOn W (liftP x)∈span F ({d}:Set (Module.Dual F W))

theorem native_radial (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))
    (cap:IsCap A) (hW:Module.finrank F W=3)
    (hconst:LinearMap.fst F F (X F)∉W)
    (J:Finset (Module.Dual F W)) (hJ:∀d∈J,d≠0):
    ∃ a v c:X F, ∃L:Module.Dual F W→ X F→ₗ[F] F,
      evalOn W (liftP a)=0 ∧ v≠0 ∧
      c∈radical (F:=F) v ∧ LinearMap.ker (spatial W)=span F ({v}:Set (X F)) ∧
      (∑ d∈J,(fibre W A d).card*((fibre W A d).card-2)) ≤
      Fintype.card F*(∑ d∈J,(matched (lowRichTranslate (fibre W A d) a) (L d) c).card):=by
  classical
  obtain ⟨a,v,hv,ha,hker,htrans⟩:=radial_chart W hW hconst
  have hchoose:∀d:Module.Dual F W,∃f:Module.Dual F (Module.Dual F W),d≠0→ f d=1:=by
    intro d
    by_cases hd:d=0
    · exact ⟨0,fun h=>False.elim (h hd)⟩
    · obtain ⟨g,hg⟩:=Module.Projective.exists_dual_eq_one F hd
      exact ⟨g,fun _=>hg⟩
  choose g hg using hchoose
  let L (d:Module.Dual F W):X F→ₗ[F] F := (g d).comp (spatial W)
  let S (d:Module.Dual F W):Finset (X F):=lowRichTranslate (fibre W A d) a
  have hsub:∀d∈J,S d⊆lowRichTranslate A a:=by
    intro d hd x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩
  have hP:∀d∈J,∀x∈S d,spatial W x=L d x•d:=by
    intro d hd x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    have hym:evalOn W (liftP y)∈span F ({d}:Set (Module.Dual F W)):=(mem_filter.mp hy).2.2
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hym
    have hsp:spatial W (y-a)=t•d:=by rw [←htrans y,ht]
    have hL:L d (y-a)=t:=by
      change g d (spatial W (y-a))=t
      rw [hsp,map_smul,hg d (hJ d hd),smul_eq_mul,mul_one]
    rw [hL,hsp]
  have hS:∀d∈J,∀x∈S d,L d x≠0:=by
    intro d hd x hx h0
    have hp:=hP d hd x hx
    rw [h0,zero_smul] at hp
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    rw [←htrans y] at hp
    exact (mem_filter.mp hy).2.1 hp
  obtain ⟨c,hc,hm⟩:=radial_projection J (lowRichTranslate A a) (translate_cap A a cap)
    (spatial W) v hv hker S L id hsub hS hP
  refine ⟨a,v,c,L,ha,hv,hc,hker,?_⟩
  simpa only [S,translate_card] using hm

end Green68LowRich_RankThreeRadialNative

end

-- Exact helper Green68LowRich_ExteriorParallelChart, source SHA256 f3b9711320c102dbb8f4fb382ec8fc808e268d34e97a656eb2a892254ab69f53.
section

/-! Credit @eetswa7 (AI-assisted). Projective rechart of a finite affine cap
by an arbitrary nonzero linear denominator. Every pair aligned with the
excluded origin survives together and becomes a parallel two-point fibre. -/
namespace Green68LowRich_ExteriorParallelChart
open Finset Green68LowRich_SparseFibreCollision Green68LowRich_SharedSourceSecantOverlap
open Green68LowRich_RadialSecantProjection
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private noncomputable def retained (A:Finset V)(f:V→ₗ[F] F):Finset V:=A.filter (fun x=>f x≠0)
private noncomputable def chart (f:V→ₗ[F] F) (x:V):V×F:=((f x)⁻¹•x,(f x)⁻¹)
private noncomputable def rechart (A:Finset V)(f:V→ₗ[F] F):Finset (V×F):=(retained A f).image (chart f)
private noncomputable def paired (A:Finset V):Finset V:=A.filter fun x=>∃ y∈A, ∃ t:F,t≠0∧t≠1∧x≠y∧ y=t•x

theorem chart_injective (A:Finset V)(f:V→ₗ[F] F):
    Set.InjOn (chart f) ↑(retained A f):=by
  classical
  intro a ha b hb h
  have ha0: f a≠0:=(mem_filter.mp ha).2
  have e: (f a)⁻¹=(f b)⁻¹:=congrArg Prod.snd h
  have e': (f a)⁻¹•a=(f b)⁻¹•b:=congrArg Prod.fst h
  rw [←e] at e'
  exact smul_right_injective V (inv_ne_zero ha0) e'

theorem chart_card (A:Finset V)(f:V→ₗ[F] F):
    (rechart A f).card=(retained A f).card:=by
  classical
  unfold rechart
  exact card_image_of_injOn (chart_injective A f)

theorem chart_cap (A:Finset V)(cap:Cap (F:=F) A)(f:V→ₗ[F] F):
    Cap (F:=F) (rechart A f):=by
  classical
  intro x hx y hy hxy t ht0 ht1 hz
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
  obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
  obtain ⟨d,hd,he⟩:=mem_image.mp hz
  have ha0:f a≠0:=(mem_filter.mp ha).2
  have hb0:f b≠0:=(mem_filter.mp hb).2
  have hd0:f d≠0:=(mem_filter.mp hd).2
  have hab:a≠b:=fun h=>hxy (by rw [h])
  have e0: (f d)⁻¹•d=(1-t)•((f a)⁻¹•a)+t•((f b)⁻¹•b):=congrArg Prod.fst he
  have e1: (f d)⁻¹=(1-t)*(f a)⁻¹+t*(f b)⁻¹:=congrArg Prod.snd he
  let s:F:=f d*t*(f b)⁻¹
  let r:F:=f d*(1-t)*(f a)⁻¹
  have hr:r+s=1:=by
    calc
      r+s=f d*((1-t)*(f a)⁻¹+t*(f b)⁻¹):=by dsimp [r,s];ring
      _=f d*(f d)⁻¹:=by rw [←e1]
      _=1:=mul_inv_cancel₀ hd0
  have hr0:r≠0:=mul_ne_zero (mul_ne_zero hd0 (sub_ne_zero.mpr (Ne.symm ht1))) (inv_ne_zero ha0)
  have hs0:s≠0:=mul_ne_zero (mul_ne_zero hd0 ht0) (inv_ne_zero hb0)
  have hs1:s≠1:=by intro h;rw [h,add_eq_right] at hr;exact hr0 hr
  have hdab:d=(1-s)•a+s•b:=by
    calc
      d=f d•((f d)⁻¹•d):=by rw [smul_smul,mul_inv_cancel₀ hd0,one_smul]
      _=f d•((1-t)•((f a)⁻¹•a)+t•((f b)⁻¹•b)):=by rw [e0]
      _=r•a+s•b:=by simp only [smul_add,smul_smul,r,s]; ring_nf
      _=(1-s)•a+s•b:=by rw [show r=1-s by linear_combination hr]
  exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab s hs0 hs1
    (hdab ▸ (mem_filter.mp hd).1)

theorem chart_aligned (f:V→ₗ[F] F)(x y:V)(t:F)(ht:t≠0)(hx:f x≠0)(hy:y=t•x):
    (chart f x).1=(chart f y).1:=by
  rw [hy]
  change (f x)⁻¹•x=(f (t•x))⁻¹•(t•x)
  rw [map_smul,smul_eq_mul,smul_smul,mul_inv_rev]
  congr 1
  field_simp

theorem chart_paired (A:Finset V)(f:V→ₗ[F] F)(x:V)(hx:x∈paired (F:=F) A)(hn:f x≠0):
    ∃ y∈rechart A f,y≠chart f x ∧ y.1=(chart f x).1:=by
  classical
  obtain ⟨hxA,y,hyA,t,ht0,ht1,hxy,he⟩:=mem_filter.mp hx
  have hy0:f y≠0:=by rw [he,map_smul,smul_eq_mul];exact mul_ne_zero ht0 hn
  have hxr:x∈retained A f:=mem_filter.mpr ⟨hxA,hn⟩
  have hyr:y∈retained A f:=mem_filter.mpr ⟨hyA,hy0⟩
  refine ⟨chart f y,mem_image.mpr ⟨y,hyr,rfl⟩,?_,(chart_aligned f x y t ht0 hn he).symm⟩
  intro h
  exact hxy (chart_injective A f hxr hyr h.symm)

theorem vertical_fibre_card (B:Finset (V×F))(cap:Cap (F:=F) B)(w:V):
    (B.filter (fun x=>x.1=w)).card≤2:=by
  classical
  have hle:(B.filter fun x=>x.1=w)⊆B.filter (fun x=>x-(w,0)∈Submodule.span F ({(0,1)}:Set (V×F))):=by
    intro x hx
    have hx':x∈B∧x.1=w:=mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨hx'.1,Submodule.mem_span_singleton.mpr ⟨x.2,?_⟩⟩
    apply Prod.ext <;> simp [hx'.2,smul_eq_mul]
  exact (card_le_card hle).trans (line_cap_card B cap (w,0) (0,1) (by simp))

theorem chart_two_fibres (A:Finset V)(cap:Cap (F:=F) A)(f:V→ₗ[F] F)(x:V)
    (hx:x∈paired (F:=F) A)(hn:f x≠0):
    ((rechart A f).filter fun y=>y.1=(chart f x).1).card=2:=by
  classical
  obtain ⟨y,hy,hne,he⟩:=chart_paired A f x hx hn
  have hxA:x∈A:=(mem_filter.mp hx).1
  have hx':chart f x∈rechart A f:=mem_image.mpr ⟨x,mem_filter.mpr ⟨hxA,hn⟩,rfl⟩
  have hsub:({chart f x,y}:Finset (V×F))⊆(rechart A f).filter (fun z=>z.1=(chart f x).1):=by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_filter.mpr ⟨hx',rfl⟩
    · exact mem_filter.mpr ⟨hy,he⟩
  have hlo:=card_le_card hsub
  have hup:=vertical_fibre_card (rechart A f) (chart_cap A cap f) (chart f x).1
  simp [Ne.symm hne] at hlo
  omega

end Green68LowRich_ExteriorParallelChart

end

-- Exact helper Green68LowRich_RankThreeFibreEnergy, source SHA256 6f4b7c47bf7f860004b11454baab55467cb07777cf2ac8f141981752451e0895.
section

/-! Credit @eetswa7 (AI-assisted). Exact rank-three projected energy and
sharp elementary plane-fibre bound q+2, valid for arbitrary actual caps. -/
namespace Green68LowRich_RankThreeFibreEnergy
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedProjectionMoment
open Green68LowRich_SignedProjectionKernel Green68LowRich_SignedGroupedMoment
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem cap_rank_three_sharp (B:Finset (X F)) (cap:IsCap B) (S:Submodule F (AV F))
    (hS:Module.finrank F S≤3) (hs:∀x∈B,liftP x∈S) (hq:2≤ Fintype.card F):
    B.card≤ Fintype.card F+2:=by
  classical
  by_cases h:B.Nonempty
  · have hh:=rank_cap_directions B cap S hs h
    let p:=Fintype.card F
    have hp:p^(Module.finrank F S-1)≤ p^2:=Nat.pow_le_pow_right (by omega) (by omega)
    have he:(B.card-1)*(p-1)≤ p^2-1:=hh.trans (Nat.sub_le_sub_right hp 1)
    have hfactor:p^2-1=(p+1)*(p-1):=by
      rw [Nat.mul_sub_left_distrib]
      have hp1:1≤ p:=by omega
      have hh:p^2+p=(p+1)*p:=by ring
      rw [←hh];omega
    rw [hfactor] at he
    have hh':B.card-1≤ p+1:=Nat.le_of_mul_le_mul_right he (by omega)
    dsimp [p] at hh'
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem ray_bound_sharp (B:Finset (X F)) (cap:IsCap B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2) (v:V) (hv:v≠0) (hq:2≤ Fintype.card F):
    (Green68LowRich_SignedGroupedMoment.rayFibre (F:=F) B (proj L) v).card≤ Fintype.card F+2:=by
  apply cap_rank_three_sharp _ _ (Submodule.comap L (span F ({v}:Set V))) _ _ hq
  · intro a ha b hb hab r hr0 hr1 hc
    exact cap a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab r hr0 hr1 (mem_filter.mp hc).1
  · have h:=preimage_ray_dimension L v hv
    omega
  · intro x hx
    exact (mem_filter.mp hx).2.2

private noncomputable def rayWeight (B:Finset (X F)) (L:AV F→ₗ[F] V) (x:X F):ℕ:=
    if proj L x=0 then 0 else (Green68LowRich_SignedGroupedMoment.rayFibre (F:=F) B (proj L) (proj L x)).card

private noncomputable def rayEnergy (B:Finset (X F)) (L:AV F→ₗ[F] V):ℕ:=∑x∈B,rayWeight B L x

theorem rayWeight_bound (B:Finset (X F)) (cap:IsCap B) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2) (hq:2≤ Fintype.card F) (x:X F):
    rayWeight B L x≤ Fintype.card F+2:=by
  classical
  unfold rayWeight
  split_ifs with h
  · omega
  · exact ray_bound_sharp B cap L hk _ h hq

theorem exact_projection_energy (B:Finset (X F)) (L:AV F→ₗ[F] V)
    (hd:Module.finrank F V=3):
    (∑f:Module.Dual F V,(score B (proj L) f)^2)=
      (Fintype.card F:ℚ)^3*((Fintype.card F:ℚ)-1)*((rayEnergy B L:ℚ)+
      ((Fintype.card F:ℚ)-1)*((Green68LowRich_SignedGroupedMoment.zeroFibre B (proj L)).card:ℚ)^2):=by
  classical
  let q:ℚ:=Fintype.card F
  let c:ℚ:=q^3*(q-1)
  let z:ℚ:=(Green68LowRich_SignedGroupedMoment.zeroFibre B (proj L)).card
  have hrow (x:X F):
      (∑y∈B,∑f:Module.Dual F V,formScore f (proj L x)*formScore f (proj L y))=
      c*((rayWeight B L x:ℚ)+(if proj L x=0 then (q-1)*z else 0)):=by
    simp_rw [unnormalized_pair _ _ (by omega:2≤ Module.finrank F V)]
    by_cases hx:proj L x=0
    · simp only [hx,if_true]
      rw [hd,←sum_filter,sum_const,nsmul_eq_mul]
      simp [rayWeight,hx,z,c,q,Green68LowRich_SignedGroupedMoment.zeroFibre]
      ring
    · simp only [if_neg hx]
      rw [hd,←sum_filter,sum_const,nsmul_eq_mul]
      change ((Green68LowRich_SignedGroupedMoment.rayFibre (F:=F) B (proj L) (proj L x)).card:ℚ)*c=c*((rayWeight B L x:ℚ)+0)
      simp [rayWeight,hx,mul_comm]
  have hs:(∑f:Module.Dual F V,(score B (proj L) f)^2)=
      ∑x∈B,∑y∈B,∑f:Module.Dual F V,formScore f (proj L x)*formScore f (proj L y):=by
    simpa [score,pow_two] using (bilinear_sum B B (fun _=>(1:ℚ)) (fun _=>(1:ℚ))
      (fun f x=>formScore f (proj L x)) (fun f x=>formScore f (proj L x)))
  rw [hs]
  simp_rw [hrow,←mul_sum,sum_add_distrib]
  have hR:(∑x∈B,(rayWeight B L x:ℚ))=(rayEnergy B L:ℚ):=by unfold rayEnergy;push_cast;rfl
  rw [hR,←sum_filter,sum_const,nsmul_eq_mul]
  change c*((rayEnergy B L:ℚ)+z*((q-1)*z))=_
  ring

end Green68LowRich_RankThreeFibreEnergy

end

-- Exact helper Green68LowRich_RankThreeFibreConcentration, source SHA256 62240f2c8be17480986f0eac574c84a0fd1512623c4559d8c79d33b96bdc4de4.
section

/-! Credit @eetswa7 (AI-assisted). Actual rank-three high-variance half
band forces positive-mass concentration in dense plane fibres. -/
namespace Green68LowRich_RankThreeFibreConcentration
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedGroupedMoment
open Green68LowRich_SignedProjectionMoment Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedSubsetCovariance
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]
theorem half_band_fibre_budget (A:Finset (X F)) (L:AV F→ₗ[F] V) (hd:Module.finrank F V=3) (t:ℚ) (ht:0<t)
    (hq:24≤ Fintype.card F) (hscale:2*(A.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (G:Finset (Module.Dual F V)) (hG:G⊆univ.erase 0)
    (hhalf:(Fintype.card F:ℚ)^3-1≤2*(G.card:ℚ))
    (hpos:∀f∈G,t≤ score A (proj L) f):
    5*t^2≤6*((Fintype.card F:ℚ)-1)*((rayEnergy A L:ℚ)+((Fintype.card F:ℚ)-1)*((Green68LowRich_SignedGroupedMoment.zeroFibre A (proj L)).card:ℚ)^2):=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let S:Finset (Module.Dual F V):=univ.erase 0
  let M:ℚ:=G.card
  let J:ℚ:=(S\G).card
  let mu:ℚ:=n/q^2
  let E:ℚ:=∑ f∈S,(score A (proj L) f)^2
  have hq':24≤ q:=by dsimp [q];exact_mod_cast hq
  have hq0:0<q:=by linarith
  have hn:0≤ n:=by dsimp [n];positivity
  have hS:(S.card:ℚ)=q^3-1:=by
    dsimp [S,q]
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),
      Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq,hd]
    push_cast;rfl
  have hSpos:0<(S.card:ℚ):=by rw [hS];nlinarith [show 576≤ q^2 by nlinarith]
  have hhalf':(S.card:ℚ)≤2*M:=by rw [hS];exact hhalf
  have hMpos:0<M:=by linarith
  have hJ:J≤ M:=by
    dsimp [J,M]
    rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)]
    linarith only [hhalf']
  have hmean:∑ f∈S,score A (proj L) f≤(S.card:ℚ)*mu:=by
    have h:=nonzero_score_mean (F:=F) A (proj L) (by omega:2≤ Module.finrank F V)
    change ∑ f∈S,score A (proj L) f≤(q-1)*n at h
    apply h.trans
    rw [hS]
    change (q-1)*n≤(q^3-1)*(n/q^2)
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hq0 _)).mpr
    have hq3:1≤ q^2:=by nlinarith [mul_nonneg (show 0≤ q-1 by linarith) (show 0≤ q+1 by positivity)]
    nlinarith only [mul_nonneg (show 0≤ q^2-1 by linarith) hn]
  have hscale':2*n≤ q*t:=hscale
  have hq2:16≤ q:=by linarith
  have hmu:32*mu≤ t:=by
    dsimp [mu]
    have h1:=mul_le_mul_of_nonneg_right hscale' (show 0≤ q by positivity)
    have h2:=mul_le_mul_of_nonneg_right hq2 hn
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hq0 _)).mpr
    nlinarith only [h1,h2]
  have hcov:=subset_covariance S G hG (score A (proj L)) t mu hpos hmean (by linarith)
  change (S.card:ℚ)*M*(t-mu)^2≤ J*E at hcov
  have hE0:0≤ E:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hElo:(S.card:ℚ)*(t-mu)^2≤ E:=by
    apply le_of_mul_le_mul_right _ hMpos
    have hh:=mul_le_mul_of_nonneg_right hJ hE0
    nlinarith only [hh,hcov]
  have hSup:E≤ q^3*(q-1)*((rayEnergy A L:ℚ)+(q-1)*((Green68LowRich_SignedGroupedMoment.zeroFibre A (proj L)).card:ℚ)^2):=by
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>sq_nonneg _)).trans_eq (exact_projection_energy A L hd)
  have hSlo:31*q^3/32≤(S.card:ℚ):=by
    rw [hS]
    have hq4:32≤ q^3:=by nlinarith [mul_nonneg (show 0≤ q-24 by linarith) (show 0≤ q^2 by positivity),show 576≤ q^2 by nlinarith]
    linarith
  have htlo:(31*t/32)^2≤(t-mu)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h1:=mul_le_mul_of_nonneg_right hSlo (sq_nonneg (31*t/32))
  have h2:=mul_le_mul_of_nonneg_left htlo hSpos.le
  have h3:5*q^3*t^2≤6*E:=by
    nlinarith only [h1,h2,hElo,show 0≤ q^3*t^2 by positivity]
  have h4:=mul_le_mul_of_nonneg_left hSup (show 0≤(6:ℚ) by norm_num)
  apply le_of_mul_le_mul_left _ (show 0<q^3 by positivity)
  nlinarith only [h3,h4]


end Green68LowRich_RankThreeFibreConcentration

end

-- Exact helper Green68LowRich_RankThreeDenseFibreMass, source SHA256 7f46eeb1740c83990aff89ebc713b444ec916d67b1228a8abba8474d49f8fc56.
section

/-! Credit @eetswa7 (AI-assisted). Quantitative actual dense-fibre mass
for arbitrary rank-three projected cap, valid even when the kernel meets A. -/
namespace Green68LowRich_RankThreeDenseFibreMass
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedGroupedMoment
open Green68LowRich_SignedProjectionMoment Green68LowRich_RankThreeFibreEnergy Green68LowRich_RankThreeFibreConcentration
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

private noncomputable def densePoints (A:Finset (X F)) (L:AV F→ₗ[F] V):Finset (X F):=
    A.filter fun x=>(Fintype.card F:ℚ)≤4*(rayWeight A L x:ℚ)

theorem high_rank3_ray_energy (A:Finset (X F)) (cap:IsCap A) (L:AV F→ₗ[F] V)
    (hd:Module.finrank F V=3) (hk:Module.finrank F (LinearMap.ker L)≤2)
    (t:ℚ) (ht:0<t) (hq:24≤ Fintype.card F)
    (hscale:2*(A.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hhigh:3*(Fintype.card F:ℚ)*((Fintype.card F:ℚ)-1)*(A.card:ℚ)≤4*t^2)
    (G:Finset (Module.Dual F V)) (hG:G⊆univ.erase 0)
    (hhalf:(Fintype.card F:ℚ)^3-1≤2*(G.card:ℚ)) (hpos:∀f∈G,t≤ score A (proj L) f):
    5*(Fintype.card F:ℚ)*(A.card:ℚ)/8-4*(Fintype.card F:ℚ)≤(rayEnergy A L:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let R:ℚ:=rayEnergy A L
  let z:ℚ:=(Green68LowRich_SignedGroupedMoment.zeroFibre A (proj L)).card
  have hq':24≤ q:=by dsimp [q];exact_mod_cast hq
  have hz:z≤2:=by dsimp [z];exact_mod_cast (zero_bound A cap L hk)
  have hz0:0≤ z:=by dsimp [z];positivity
  have hq0:0<q-1:=by linarith
  have h:=half_band_fibre_budget A L hd t ht hq hscale G hG hhalf hpos
  change 5*t^2≤6*(q-1)*(R+(q-1)*z^2) at h
  have hZ:z^2≤4:=by nlinarith only [mul_nonneg hz0 (show 0≤2-z by linarith)]
  have h1:=mul_le_mul_of_nonneg_left hZ (show 0≤(q-1)^2 by positivity)
  have hhigh':3*q*(q-1)*n≤4*t^2:=hhigh
  have hR:5*q*(q-1)*n/8≤(q-1)*(R+4*(q-1)):=by nlinarith only [h,h1,hhigh']
  apply le_of_mul_le_mul_left _ hq0
  nlinarith only [hR,show 0≤ q-1 by linarith]

theorem dense_mass_from_energy (A:Finset (X F)) (cap:IsCap A) (L:AV F→ₗ[F] V)
    (hk:Module.finrank F (LinearMap.ker L)≤2) (hq:24≤ Fintype.card F)
    (hn:2*Fintype.card F^2≤ A.card)
    (hR:5*(Fintype.card F:ℚ)*(A.card:ℚ)/8-4*(Fintype.card F:ℚ)≤(rayEnergy A L:ℚ)):
    (A.card:ℚ)≤3*((densePoints A L).card:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let H:=densePoints A L
  let m:ℚ:=H.card
  let R:ℚ:=rayEnergy A L
  have hq':24≤ q:=by dsimp [q];exact_mod_cast hq
  have hn':2*q^2≤ n:=by dsimp [q,n];exact_mod_cast hn
  have hsubset:H⊆A:=filter_subset _ _
  have hm0:0≤ m:=by dsimp [m];positivity
  have hnm:(A\H).card=A.card-H.card:=card_sdiff_of_subset hsubset
  have hnm':((A\H).card:ℚ)=n-m:=by rw [hnm,Nat.cast_sub (card_le_card hsubset)]
  have hsum:R=(∑x∈A,(rayWeight A L x:ℚ)):=by dsimp [R,rayEnergy];push_cast;rfl
  have hpart:∑x∈A,(rayWeight A L x:ℚ)=∑x∈A\H,(rayWeight A L x:ℚ)+∑x∈H,(rayWeight A L x:ℚ):=(sum_sdiff hsubset).symm
  have hH:∑x∈H,(rayWeight A L x:ℚ)≤ m*(q+2):=by
    calc
      _≤∑_x∈H,(q+2):=sum_le_sum (fun x hx=>by change (rayWeight A L x:ℚ)≤(Fintype.card F:ℚ)+2;exact_mod_cast rayWeight_bound A cap L hk (by omega) x)
      _=_:=by simp [m];ring
  have hK:∑x∈A\H,(rayWeight A L x:ℚ)≤(n-m)*(q/4):=by
    calc
      _≤∑_x∈A\H,q/4:=by
        apply sum_le_sum
        intro x hx
        have hnH:x∉H:=(mem_sdiff.mp hx).2
        have hh:¬(q≤4*(rayWeight A L x:ℚ)):=fun h=>hnH (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
        linarith
      _=_:=by simp [hnm']
  have hRup:R≤ q*n/4+(3*q/4+2)*m:=by linarith only [hsum,hpart,hH,hK]
  change 5*q*n/8-4*q≤ R at hR
  have hD:0≤3*q/4+2:=by positivity
  by_contra! hh
  have hlt:m<n/3:=by linarith
  have hh1:=mul_lt_mul_of_pos_right hlt (show 0<3*q/4+2 by positivity)
  have hn0:0≤ n:=by linarith [sq_nonneg q]
  have hn4:96≤ n:=by nlinarith [show 576≤ q^2 by nlinarith]
  have hq1:0≤ q-24:=by linarith
  have hh2:0≤(q-24)*(n-96):=mul_nonneg hq1 (by linarith)
  nlinarith only [hR,hRup,hh1,hh2,hq',hn4]

end Green68LowRich_RankThreeDenseFibreMass

end

-- Exact helper Green68LowRich_RankThreeRadialEnergyExterior, source SHA256 43c6d15c4837997e2fe28a710251b5cb52a91b44d7f2804e550398fb93152460.
section

/-! Credit @eetswa7 (AI-assisted). Actual ray energy directly bounds
the number of distinct endpoints paired through a shared affine radical centre,
without making or weighting a choice of projective representatives. -/
namespace Green68LowRich_RankThreeRadialEnergyExterior
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeRadialChart Green68LowRich_RankThreeRadialNative
open Green68LowRich_RadialSecantProjection Green68LowRich_RadialSecantMass
open Green68LowRich_SparseFibreCollision Green68LowRich_SharedSourceSecantOverlap
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment Green68LowRich_RankThreeDenseFibreMass Green68LowRich_SignedProjectionKernel
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

theorem common_radial_energy_exterior (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))
    (cap:IsCap A) (hW:Module.finrank F W=3)
    (hconst:LinearMap.fst F F (X F)∉W):
    ∃ a v c:X F, ∃ L:X F→ X F→ₗ[F] F, ∃ M:Finset (X F),
      v≠0 ∧ evalOn W (liftP a)=0 ∧ c∈radical (F:=F) v ∧
      LinearMap.ker (spatial W)=span F ({v}:Set (X F)) ∧
      (∀ x:X F, x∈M ↔ x∈A ∧ evalOn W (liftP x)≠0 ∧
          c∈centres (lowRichTranslate (fibre W A (evalOn W (liftP x))) a) (L x) (x-a)) ∧
      rayEnergy A (evalOn W) ≤ 2*A.card + Fintype.card F * M.card ∧
      (2*A.card<rayEnergy A (evalOn W) → c∉lowRichTranslate A a) :=by
  classical
  obtain ⟨a,v,hv,ha,hker,htrans⟩:=radial_chart W hW hconst
  let d (x:X F):Module.Dual F W:=evalOn W (liftP x)
  have hchoose:∀ x:X F,∃g:Module.Dual F (Module.Dual F W),d x≠0→ g (d x)=1:=by
    intro x
    by_cases hd:d x=0
    · exact ⟨0,fun h=>False.elim (h hd)⟩
    · obtain ⟨g,hg⟩:=Module.Projective.exists_dual_eq_one F hd
      exact ⟨g,fun _=>hg⟩
  choose g hg using hchoose
  let L (x:X F):X F→ₗ[F] F:=(g x).comp (spatial W)
  let S (x:X F):Finset (X F):=lowRichTranslate (fibre W A (d x)) a
  let C (x:X F):Finset (X F):=if d x=0 then ∅ else centres (S x) (L x) (x-a)
  let R:=radical (F:=F) v
  have hsub (x:X F):S x⊆lowRichTranslate A a:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,rfl⟩
  have hP (x:X F)(hd:d x≠0):∀ y∈S x,spatial W y=L x y•d x:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    have hzm:evalOn W (liftP z)∈span F ({d x}:Set (Module.Dual F W)):=(mem_filter.mp hz).2.2
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hzm
    have hsp:spatial W (z-a)=t•d x:=by rw [←htrans z,ht]
    have hL:L x (z-a)=t:=by
      change g x (spatial W (z-a))=t
      rw [hsp,map_smul,hg x hd,smul_eq_mul,mul_one]
    rw [hL,hsp]
  have hS (x:X F)(hd:d x≠0):∀ y∈S x,L x y≠0:=by
    intro y hy h0
    have hp:=hP x hd y hy
    rw [h0,zero_smul] at hp
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    rw [←htrans z] at hp
    exact (mem_filter.mp hz).2.1 hp
  have hxa (x:X F)(hx:x∈A)(hd:d x≠0):x-a∈S x:=by
    apply mem_image.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,hd,?_⟩,rfl⟩
    exact mem_span_singleton_self (d x)
  have hcap (x:X F):Cap (F:=F) (S x):=cap_subset (hsub x) (translate_cap A a cap)
  have hs (x:X F)(hd:d x≠0)(y:X F)(hy:y∈S x):
      ((S x).filter fun b=>L x b=L x y).card≤2:=by
    have hle:((S x).filter fun b=>L x b=L x y)⊆(S x).filter (fun b=>b-y∈span F ({v}:Set (X F))):=by
      intro b hb
      obtain ⟨hb,hbe⟩:=mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨hb,?_⟩
      rw [←hker,LinearMap.mem_ker,map_sub,hP x hd b hb,hP x hd y hy,hbe,sub_self]
    exact (card_le_card hle).trans (line_cap_card (S x) (hcap x) y v hv)
  have hC (x:X F)(hx:x∈A):C x⊆R:=by
    by_cases hd:d x=0
    · simp [C,hd]
    · intro c hc
      have hc':c∈centres (S x) (L x) (x-a):=by simpa [C,hd] using hc
      obtain ⟨b,hb,rfl⟩ : ∃ b∈cross (S x) (L x) (x-a), centre (L x) (x-a) b=c := by
        simpa only [centres,mem_image] using hc'
      have hb':b∈S x ∧ L x b≠L x (x-a):=mem_filter.mp hb
      have hz:spatial W (centre (L x) (x-a) b)=0:=by
        have e: L x (centre (L x) (x-a) b)=0:=centre_zero (L x) (x-a) b hb'.2
        unfold centre interp at e ⊢
        simp only [map_smul,map_add] at e
        simp only [map_smul,map_add,hP x hd (x-a) (hxa x hx hd),hP x hd b hb'.1,smul_smul]
        rw [←add_smul]
        simp only [smul_eq_mul] at e
        rw [e]
        exact zero_smul _ _
      have hk:centre (L x) (x-a) b∈LinearMap.ker (spatial W):=LinearMap.mem_ker.mpr hz
      rw [hker] at hk
      obtain ⟨t,ht⟩:=mem_span_singleton.mp hk
      simp only [R,radical,mem_image,mem_univ,true_and]
      exact ⟨t,ht⟩
  have hrow (x:X F)(hx:x∈A):rayWeight A (evalOn W) x≤(C x).card+2:=by
    by_cases hd:d x=0
    · simp [rayWeight,proj,C,d] at *
      simp [hd]
    · have hh:=centre_card_lower (S x) (hcap x) (L x) (hS x hd) (x-a) (hxa x hx hd)
        (hs x hd (x-a) (hxa x hx hd))
      have he:rayWeight A (evalOn W) x=(S x).card:=by
        change (if d x=0 then 0 else (fibre W A (d x)).card)=(S x).card
        rw [if_neg hd,show S x=lowRichTranslate (fibre W A (d x)) a from rfl,translate_card]
      rw [he]
      simpa only [C,if_neg hd] using hh
  let M (c:X F):Finset (X F):=A.filter (fun x=>c∈C x)
  have hsum:(∑ x∈A,(C x).card)=∑ c∈R,(M c).card:=by
    have eqc (c:X F):(M c).card=∑ x∈A,if c∈C x then (1:ℕ) else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
    simp_rw [eqc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he:R.filter (fun c=>c∈C x)=C x:=by
      ext c
      constructor
      · exact fun h=>(mem_filter.mp h).2
      · exact fun h=>mem_filter.mpr ⟨hC x hx h,h⟩
    rw [he]
    norm_cast
  have hR0:R.Nonempty:=by
    refine ⟨0,?_⟩
    simp only [R,radical,mem_image,mem_univ,true_and]
    exact ⟨0,zero_smul _ _⟩
  obtain ⟨c,hc,hm⟩:=exists_max_image R (fun c=> (M c).card) hR0
  have hmass:(∑ x∈A,(C x).card)≤ Fintype.card F*(M c).card:=by
    rw [hsum,←radical_card v hv]
    calc
      _≤∑ _z∈R,(M c).card:=sum_le_sum hm
      _=_:=by simp [R]
  have hfinal:rayEnergy A (evalOn W)≤2*A.card+Fintype.card F*(M c).card:=by
    unfold rayEnergy
    calc
      _≤∑ x∈A,((C x).card+2):=sum_le_sum hrow
      _=(∑ x∈A,(C x).card)+2*A.card:=by rw [sum_add_distrib];simp [mul_comm]
      _≤ _:=by omega
  refine ⟨a,v,c,L,M c,hv,ha,hc,hker,?_,hfinal,?_⟩
  · intro x
    change x∈M c ↔ x∈A ∧ d x≠0 ∧ c∈centres (S x) (L x) (x-a)
    by_cases hd:d x=0 <;> simp [M,C,hd]
  · intro hgt hcA
    have hm0:0<(M c).card:=by
      by_contra! hh
      have hz:(M c).card=0:=by omega
      rw [hz,mul_zero,add_zero] at hfinal
      omega
    obtain ⟨x,hx⟩:=card_pos.mp hm0
    obtain ⟨hxA,hxc⟩:=mem_filter.mp hx
    have hd:d x≠0:=by intro hd;simpa [C,hd] using hxc
    have hc':c∈centres (S x) (L x) (x-a):=by simpa [C,hd] using hxc
    obtain ⟨b,hb,hbc⟩ : ∃ b∈cross (S x) (L x) (x-a), centre (L x) (x-a) b=c := by
      simpa only [centres,mem_image] using hc'
    obtain ⟨hbS,hbL⟩:=mem_filter.mp hb
    have hxb:x-a≠b:=fun he=>hbL (congrArg (L x) he.symm)
    have ht:=ratio_ne (L x) (x-a) b (hS x hd (x-a) (hxa x hxA hd)) (hS x hd b hbS) hbL
    have hbad:centre (L x) (x-a) b∈lowRichTranslate A a:=hbc.symm ▸ hcA
    exact translate_cap A a cap (x-a) (hsub x (hxa x hxA hd)) b (hsub x hbS) hxb _ ht.1 ht.2 hbad

theorem canonical_energy_lower (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:24≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:3*(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ)):
    5*(p:ℚ)*(A.card:ℚ)/8-4*(p:ℚ)≤(rayEnergy A (evalOn W):ℚ):=by
  classical
  let U:=Rsub p A t W
  have hU:∀h∈U,affineToDual h∈W:=fun h hh=>(mem_filter.mp hh).2
  have hUR:U⊆R p A t:=filter_subset _ _
  obtain ⟨hker,hdim⟩:=rank_evalOn_general W 3 hW
  letI : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) W) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Fintype.ofFinite _
  let G:Finset (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)):=U.attach.image (bandForm W U hU)
  have hGc:G.card=U.card:=by
    rw [show G=U.attach.image (bandForm W U hU) from rfl,card_image_of_injective _ (bandForm_injective W U hU),card_attach]
  have hpos:∀ f∈G,(t:ℚ)≤ Green68LowRich_SignedGroupedMoment.score A (proj (evalOn W)) f:=by
    intro f hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hf
    have hR:a.val∈R p A t:=hUR a.property
    have hh:t≤ D p A a.val:=(mem_filter.mp hR).2.1
    have hsum:Green68LowRich_SignedGroupedMoment.score A (proj (evalOn W)) (bandForm W U hU a)=(D p A a.val:ℚ):=by
      unfold Green68LowRich_SignedGroupedMoment.score
      have he (x:Fin 4→ ZMod p):Green68LowRich_SignedProjectionKernel.formScore (bandForm W U hU a)
          (proj (evalOn W) x)=formScore (affineToDual a.val) (liftP x):=by
        unfold formScore proj
        rw [bandForm_eval]
      simp_rw [he,eval_at_lift,affineScore_cast]
      simp [D]
    rw [hsum]
    exact_mod_cast hh
  have hGsub:G⊆univ.erase 0:=by
    intro f hf
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have h:=hpos f hf
    rw [he,Green68LowRich_SignedGroupedMoment.score_zero,ZMod.card] at h
    have hn0:0≤(A.card:ℚ):=by positivity
    have hp1:1≤(p:ℚ):=by exact_mod_cast (Fact.out:p.Prime).one_le
    have ht0:0<(t:ℚ):=by exact_mod_cast ht
    have hbad:((1:ℚ)-p)*(A.card:ℚ)≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0
    linarith
  have hh:(Fintype.card (ZMod p):ℚ)^3-1≤2*(G.card:ℚ):=by rw [ZMod.card,hGc];exact hhalf
  have hp':24≤ Fintype.card (ZMod p):=by simpa [ZMod.card] using hp
  have hn':2*Fintype.card (ZMod p)^2≤ A.card:=by simpa [ZMod.card] using hn
  have hscale':2*(A.card:ℚ)≤(Fintype.card (ZMod p):ℚ)*(t:ℚ):=by simpa [ZMod.card] using hscale
  have hhigh':3*(Fintype.card (ZMod p):ℚ)*((Fintype.card (ZMod p):ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2:=by simpa [ZMod.card] using hhigh
  have hE:=high_rank3_ray_energy A cap (evalOn W) hdim (by omega) (t:ℚ) (by exact_mod_cast ht) hp' hscale' hhigh' G (by intro f hf; simpa only [mem_erase] using hGsub hf) hh hpos
  simpa [ZMod.card] using hE

end Green68LowRich_RankThreeRadialEnergyExterior

end

-- Exact helper Green68LowRich_ExteriorParallelMass, source SHA256 cf0b54b292be46c12c003d868735ef96df45adc46b3cad3dab52e7d47ff16a08.
section

/-! Credit @eetswa7 (AI-assisted). A common exterior secant centre
can be moved to infinity, retaining almost every matched endpoint.
The resulting cap has many full parallel two-point fibres. -/
namespace Green68LowRich_ExteriorParallelMass
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_RankThreeRadialNative
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantMass Green68LowRich_ExteriorParallelChart
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

set_option maxHeartbeats 4000000 in
theorem paired_from_radial (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))
    (a c x:X F)(L:X F→ₗ[F] F)
    (hx:x∈A)(hext:c∉lowRichTranslate A a)
    (hxc:c∈centres (lowRichTranslate (fibre W A (Green68LowRich_SignedCanonicalBranch.evalOn W (liftP x))) a) L (x-a)):
    x-a-c∈paired (F:=F) (lowRichTranslate (lowRichTranslate A a) c):=by
  classical
  let S:=lowRichTranslate (fibre W A (Green68LowRich_SignedCanonicalBranch.evalOn W (liftP x))) a
  obtain ⟨b,hb,hbc⟩ : ∃ b∈cross S L (x-a), centre L (x-a) b=c :=by
    simpa only [centres,mem_image] using hxc
  have hbS:b∈S:=(mem_filter.mp hb).1
  obtain ⟨y,hy,hyb⟩:=mem_image.mp hbS
  have hbA:b∈lowRichTranslate A a:=mem_image.mpr ⟨y,(mem_filter.mp hy).1,hyb⟩
  have hxA:x-a∈lowRichTranslate A a:=mem_image.mpr ⟨x,hx,rfl⟩
  have hxy:x-a≠b:=fun h=>(mem_filter.mp hb).2 (congrArg L h.symm)
  let r:=ratio L (x-a) b
  have hce:(1-r)•(x-a)+r•b=c:=hbc
  have hr0:r≠0:=by
    intro h
    rw [h,sub_zero,one_smul,zero_smul,add_zero] at hce
    exact hext (hce ▸ hxA)
  have hr1:r≠1:=by
    intro h
    rw [h,sub_self,zero_smul,one_smul,zero_add] at hce
    exact hext (hce ▸ hbA)
  let t:F:=-(1-r)/r
  have ht0:t≠0:=div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hr1))) hr0
  have ht1:t≠1:=by
    intro h
    have hh:-(1-r)=r:=by simpa using (div_eq_iff hr0).mp h
    exact one_ne_zero (show (1:F)=0 by linear_combination -hh)
  have he:b-c=t•(x-a-c):=by
    apply smul_right_injective _ hr0
    change r•(b-c)=r•(t•(x-a-c))
    rw [smul_smul,show r*t=-(1-r) by dsimp [t];field_simp [hr0]]
    calc
      r•(b-c)=((1-r)•(x-a)+r•b)-((1-r)•(x-a))-r•c:=by module
      _=c-(1-r)•(x-a)-r•c:=by rw [hce]
      _=(-(1-r))•(x-a-c):=by module
  have hxb:x-a-c≠b-c:=fun h=>hxy (sub_left_inj.mp h)
  simp only [paired,mem_filter]
  exact ⟨mem_image.mpr ⟨x-a,hxA,rfl⟩,b-c,mem_image.mpr ⟨b,hbA,rfl⟩,t,ht0,ht1,hxb,he⟩

set_option maxHeartbeats 4000000 in
theorem paired_mass (W:Submodule F (Module.Dual F (AV F))) (A M:Finset (X F))
    (a c:X F)(L:X F→ X F→ₗ[F] F)(hext:c∉lowRichTranslate A a)
    (hM:∀x∈M,x∈A∧c∈centres (lowRichTranslate (fibre W A (Green68LowRich_SignedCanonicalBranch.evalOn W (liftP x))) a) (L x) (x-a)):
    M.card≤(paired (F:=F) (lowRichTranslate (lowRichTranslate A a) c)).card:=by
  have hsub:lowRichTranslate (lowRichTranslate M a) c⊆paired (F:=F) (lowRichTranslate (lowRichTranslate A a) c):=by
    intro u hu
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    exact paired_from_radial W A a c x (L x) (hM x hx).1 hext (hM x hx).2
  simpa only [translate_card] using card_le_card hsub

/- Averaging over dual forms gives denominator off-zero on at least 1−1/q
of an arbitrary chosen collection of nonzero vectors. -/
set_option maxHeartbeats 4000000 in
theorem choose_denominator (Q:Finset (X F))(hQ:∀x∈Q,x≠0):
    ∃ f:X F→ₗ[F] F,(Fintype.card F:ℚ)*(Q.card:ℚ)≤
      (Fintype.card F:ℚ)*((retained Q f).card:ℚ)+(Q.card:ℚ):=by
  classical
  letI : Finite (Module.Dual F (X F)) := Module.finite_of_finite F
  letI : Fintype (Module.Dual F (X F)) := Fintype.ofFinite _
  let D:Finset (Module.Dual F (X F)):=univ
  let q:ℚ:=Fintype.card F
  let n:ℚ:=Q.card
  have hd:2≤ Module.finrank F (X F):=by simp [X]
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=F)
  have hrow (x:X F)(hx:x∈Q): ∑ f∈D,(if f x≠0 then q else 0)=(q-1)*(D.card:ℚ):=by
    have hh:=Green68LowRich_SignedProjectionKernel.unnormalized_first x (hQ x hx) hd
    change ∑ f∈D,Green68LowRich_SignedProjectionKernel.formScore f x=0 at hh
    have he (f:Module.Dual F (X F)):(if f x≠0 then q else 0)=Green68LowRich_SignedProjectionKernel.formScore f x+(q-1):=by
      by_cases h:f x=0 <;> simp [Green68LowRich_SignedProjectionKernel.formScore,h,q]
    simp_rw [he,sum_add_distrib,hh,sum_const,nsmul_eq_mul]
    ring
  have hsum:(∑ f∈D,q*((retained Q f).card:ℚ))=(q-1)*(D.card:ℚ)*n:=by
    have he (f:Module.Dual F (X F)):q*((retained Q f).card:ℚ)=∑ x∈Q,(if f x≠0 then q else 0):=by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      simp [retained,mul_comm]
    simp_rw [he]
    rw [sum_comm]
    calc
      _=∑ x∈Q,(q-1)*(D.card:ℚ):=sum_congr rfl fun x hx=>hrow x hx
      _=_:=by simp [n];ring
  obtain ⟨f,hf,hm⟩:=exists_max_image D (fun f=>(retained Q f).card) (by simp [D])
  have hle:(q-1)*(D.card:ℚ)*n≤(D.card:ℚ)*(q*((retained Q f).card:ℚ)):=by
    rw [←hsum]
    calc
      _≤∑ _g∈D,q*((retained Q f).card:ℚ):=sum_le_sum fun g hg=>mul_le_mul_of_nonneg_left (by exact_mod_cast hm g hg) hq.le
      _=_:=by simp
  have hD:0<(D.card:ℚ):=by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨f,hf⟩)
  have he:(q-1)*n≤ q*((retained Q f).card:ℚ):=by
    apply le_of_mul_le_mul_left _ hD
    nlinarith only [hle]
  refine ⟨f,?_⟩
  change q*n≤ q*((retained Q f).card:ℚ)+n
  linarith

set_option maxHeartbeats 4000000 in
theorem paired_chart_mass (B:Finset (X F))(cap:Cap (F:=F) B)(h0:0∉B):
    ∃ f:X F→ₗ[F] F, ∃ U:Finset (X F×F),
      U⊆rechart B f ∧ Cap (F:=F) (rechart B f) ∧
      (∀x∈U,∃ T:Finset (X F×F), T.card=2 ∧ ∀ y, y∈T ↔ y∈rechart B f ∧ y.1=x.1) ∧
      (Fintype.card F:ℚ)*((paired (F:=F) B).card:ℚ)≤
        (Fintype.card F:ℚ)*(U.card:ℚ)+((paired (F:=F) B).card:ℚ):=by
  classical
  let Q:=paired (F:=F) B
  have hQB:∀x∈Q,x∈B:=by intro x hx;exact (show x∈B ∧ _ by simpa only [Q,paired,mem_filter] using hx).1
  have hQ:∀x∈Q,x≠0:=by intro x hx he; exact h0 (he ▸ hQB x hx)
  obtain ⟨f,hf⟩:=choose_denominator Q hQ
  let U:=rechart Q f
  have hsub:U⊆rechart B f:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈retained Q f, chart f y=x:=by simpa only [U,rechart,mem_image] using hx
    simp only [rechart,mem_image]
    exact ⟨y,mem_filter.mpr ⟨hQB y (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,rfl⟩
  refine ⟨f,U,hsub,chart_cap B cap f,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈retained Q f, chart f y=x:=by simpa only [U,rechart,mem_image] using hx
    have hh:=chart_two_fibres B cap f y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    refine ⟨(rechart B f).filter (fun z=>z.1=(chart f y).1),?_,?_⟩
    · convert hh using 1
      congr 1
      ext z
      simp only [mem_filter]
    · intro z; simp only [mem_filter]
  · simpa only [U,chart_card,Q] using hf

end Green68LowRich_ExteriorParallelMass

end

-- Exact helper Green68LowRich_RankThreeParallelDoubleCap, source SHA256 78aadfe45ab7b88befc2e0cf4b4b593fb44a1fdde0aeed8ea685b9968891bff4.
section

/-! Credit @eetswa7 (AI-assisted). Exact high-variance nonconstant
rank-three half-band reduction to a large cap in an affine four-plane
whose parallel fibres all have exactly two points. -/
namespace Green68LowRich_RankThreeParallelDoubleCap
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeRadialNative Green68LowRich_RankThreeRadialEnergyExterior
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection
open Green68LowRich_ExteriorParallelChart Green68LowRich_ExteriorParallelMass
open scoped Classical

variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

set_option maxHeartbeats 4000000 in
theorem paired_closed (B:Finset V):paired (F:=F) B⊆paired (F:=F) (paired (F:=F) B):=by
  classical
  intro x hx
  obtain ⟨hxB,y,hyB,t,ht0,ht1,hxy,he⟩:=mem_filter.mp hx
  have hti:t⁻¹≠1:=by intro h;apply ht1; simpa using congrArg Inv.inv h
  have he':x=t⁻¹•y:=by rw [he,smul_smul,inv_mul_cancel₀ ht0,one_smul]
  have hy: y∈paired (F:=F) B:=mem_filter.mpr ⟨hyB,x,hxB,t⁻¹,inv_ne_zero ht0,hti,hxy.symm,he'⟩
  exact mem_filter.mpr ⟨hx,y,hy,t,ht0,ht1,hxy,he⟩

set_option maxHeartbeats 4000000 in
theorem chart_plane (B:Finset V)(f:V→ₗ[F] F) (x:V×F) (hx:x∈rechart B f):f x.1=1:=by
  classical
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
  change f ((f y)⁻¹•y)=1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (mem_filter.mp hy).2]

end Green68LowRich_RankThreeParallelDoubleCap

end

-- Exact helper Green68LowRich_RankThreeParallelEnergy, source SHA256 dbf50901113bf46361cf0255ffe60745b352dfeb1cd9f0870e6b7b13947a1652.
section

/-! Credit @eetswa7 (AI-assisted). When the rank-three dual subspace
contains the constant affine form, projective ray fibres are parallel
affine plane fibres. Actual secant directions give shared double fibres. -/
namespace Green68LowRich_RankThreeParallelEnergy
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeRadialEnergyExterior Green68LowRich_SparseFibreCollision
open Green68LowRich_RadialSecantProjection Green68LowRich_SharedSourceSecantOverlap
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

set_option maxHeartbeats 4000000 in
private noncomputable def equalFibre (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(x:X F):Finset (X F):=
  A.filter fun y=>evalOn W (liftP y)=evalOn W (liftP x)

set_option maxHeartbeats 4000000 in
theorem constant_ray_eq (W:Submodule F (Module.Dual F (AV F)))
    (hconst:LinearMap.fst F F (X F)∈W)(A:Finset (X F))(x:X F):
    rayWeight A (evalOn W) x=(equalFibre W A x).card:=by
  classical
  let f:W:=⟨LinearMap.fst F F (X F),hconst⟩
  have hone (y:X F):evalOn W (liftP y) f=1:=rfl
  have hn (y:X F):evalOn W (liftP y)≠0:=by
    intro h
    have he:=congrArg (fun g:Module.Dual F W=>g f) h
    simpa [hone y] using he
  unfold rayWeight proj
  rw [if_neg (hn x)]
  congr 1
  ext y
  simp only [Green68LowRich_SignedGroupedMoment.rayFibre,equalFibre,mem_filter]
  constructor
  · intro h
    obtain ⟨t,ht⟩:=mem_span_singleton.mp h.2.2
    have he:=congrArg (fun g:Module.Dual F W=>g f) ht
    have ht1:t=1:=by simpa [hone x,hone y,smul_eq_mul] using he
    rw [ht1,one_smul] at ht
    exact ⟨h.1,ht.symm⟩
  · intro h
    exact ⟨h.1,hn y,by rw [h.2];exact mem_span_singleton_self _⟩

set_option maxHeartbeats 4000000 in
private noncomputable def dirSet (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(x:X F):Finset (X F):=
  (((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)).image (fun z=>z.2•(z.1-x))

set_option maxHeartbeats 4000000 in
theorem dirSet_card (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(cap:IsCap A)
    (x:X F)(hx:x∈A):
    (dirSet W A x).card=((equalFibre W A x).card-1)*(Fintype.card F-1):=by
  classical
  let P:=((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)
  have hinj:Set.InjOn (fun z:X F×F=>z.2•(z.1-x)) ↑P:=by
    intro a ha b hb h
    have ha':a.1∈equalFibre W A x∧a.1≠x∧a.2≠0:=by
      have hh:=mem_product.mp ha
      exact ⟨(mem_erase.mp hh.1).2,(mem_erase.mp hh.1).1,(mem_erase.mp hh.2).1⟩
    have hb':b.1∈equalFibre W A x∧b.1≠x∧b.2≠0:=by
      have hh:=mem_product.mp hb
      exact ⟨(mem_erase.mp hh.1).2,(mem_erase.mp hh.1).1,(mem_erase.mp hh.2).1⟩
    change a.2•(a.1-x)=b.2•(b.1-x) at h
    by_cases hab:a.1=b.1
    · refine Prod.ext hab ?_
      rw [←hab] at h
      exact smul_left_injective F (sub_ne_zero.mpr ha'.2.1) h
    · let t:=a.2/b.2
      have ht0:t≠0:=div_ne_zero ha'.2.2 hb'.2.2
      have hrel:b.1-x=t•(a.1-x):=by
        apply smul_right_injective _ hb'.2.2
        change b.2•(b.1-x)=b.2•(t•(a.1-x))
        rw [smul_smul,show b.2*t=a.2 by dsimp [t];field_simp [hb'.2.2]]
        exact h.symm
      have ht1:t≠1:=by
        intro ht
        rw [ht,one_smul] at hrel
        exact hab (sub_left_inj.mp hrel.symm)
      have hbinter:b.1=(1-t)•x+t•a.1:=by
        rw [←sub_add_cancel b.1 x,hrel]
        module
      exact False.elim (cap x hx a.1 (mem_filter.mp ha'.1).1 ha'.2.1.symm t ht0 ht1
        (hbinter ▸ (mem_filter.mp hb'.1).1))
  unfold dirSet
  rw [card_image_of_injOn (s:=P) hinj]
  dsimp [P]
  rw [card_product,card_erase_of_mem (mem_univ _),card_univ,
    card_erase_of_mem (show x∈equalFibre W A x from mem_filter.mpr ⟨hx,rfl⟩)]

set_option maxHeartbeats 4000000 in
theorem dirSet_nonzero (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(x d:X F)
    (hd:d∈dirSet W A x):d≠0:=by
  classical
  obtain ⟨z,hz,rfl⟩ : ∃ z∈(((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)),z.2•(z.1-x)=d:=by
    simpa only [dirSet,mem_image] using hd
  obtain ⟨hz1,hz2⟩:=mem_product.mp hz
  exact smul_ne_zero (mem_erase.mp hz2).1 (sub_ne_zero.mpr (mem_erase.mp hz1).1)

end Green68LowRich_RankThreeParallelEnergy

end

-- Exact helper Green68LowRich_RankThreeDenseMatched, source SHA256 05949318577754c73b5a1c8c23fdd28ff3953590ae60caf81a9fdb34fd9e399e.
section

/-! Credit @eetswa7 (AI-assisted). Saturate dense rank-three ray fibres,
retain their quantitative energy, and trim thin matched fibres without
losing more than one eighth of the original point set. -/
namespace Green68LowRich_RankThreeDenseMatched
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeRadialEnergyExterior
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

set_option maxHeartbeats 4000000 in
private noncomputable def label (L:AV F→ₗ[F] V)(x:X F):Submodule F V:=span F ({proj L x}:Set V)

set_option maxHeartbeats 4000000 in
theorem label_eq_of_ray (L:AV F→ₗ[F] V)(x y:X F)(hy:proj L y≠0)
    (h:proj L y∈span F ({proj L x}:Set V)):label L y=label L x:=by
  obtain ⟨t,ht⟩:=mem_span_singleton.mp h
  have ht0:t≠0:=fun e=>hy (by rw [←ht,e,zero_smul])
  unfold label
  apply le_antisymm
  · exact span_le.mpr (Set.singleton_subset_iff.mpr h)
  · apply span_le.mpr
    apply Set.singleton_subset_iff.mpr
    refine mem_span_singleton.mpr ⟨t⁻¹,?_⟩
    rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]

set_option maxHeartbeats 4000000 in
theorem label_nonzero (L:AV F→ₗ[F] V)(x y:X F)(hx:proj L x≠0)
    (he:label L y=label L x):proj L y≠0:=by
  intro hy
  have hm:proj L x∈label L x:=mem_span_singleton_self _
  rw [←he] at hm
  have hz:label L y=⊥:=by simp [label,hy]
  rw [hz,mem_bot] at hm
  exact hx hm

set_option maxHeartbeats 4000000 in
theorem rayWeight_label (A:Finset (X F))(L:AV F→ₗ[F] V)(x:X F)(hx:proj L x≠0):
    rayWeight A L x=(A.filter fun y=>label L y=label L x).card:=by
  classical
  unfold rayWeight
  rw [if_neg hx]
  congr 1
  ext y
  simp only [Green68LowRich_SignedGroupedMoment.rayFibre,mem_filter]
  constructor
  · intro h
    exact ⟨h.1,label_eq_of_ray L x y h.2.1 h.2.2⟩
  · intro h
    refine ⟨h.1,label_nonzero L x y hx h.2,?_⟩
    change proj L y∈label L x
    rw [←h.2]
    exact mem_span_singleton_self _

set_option maxHeartbeats 4000000 in
private noncomputable def dense (A:Finset (X F))(L:AV F→ₗ[F] V):Finset (X F):=
  A.filter fun x=>Fintype.card F≤4*rayWeight A L x

set_option maxHeartbeats 4000000 in
theorem dense_label (A:Finset (X F))(L:AV F→ₗ[F] V)(x:X F)(hx:x∈dense A L):
    proj L x≠0∧∀ y∈A,label L y=label L x→ y∈dense A L:=by
  classical
  have hx':x∈A∧Fintype.card F≤4*rayWeight A L x:=mem_filter.mp hx
  have hnx:proj L x≠0:=by
    intro h
    have hh:=hx'.2
    rw [rayWeight,if_pos h,mul_zero] at hh
    have hp:0<Fintype.card F:=Fintype.card_pos
    omega
  refine ⟨hnx,?_⟩
  intro y hy he
  have hny:=label_nonzero L x y hnx he
  have hr:rayWeight A L y=rayWeight A L x:=by
    rw [rayWeight_label A L x hnx,rayWeight_label A L y hny,he]
  exact mem_filter.mpr ⟨hy,hr ▸ hx'.2⟩

set_option maxHeartbeats 4000000 in
theorem dense_weight_eq (A:Finset (X F))(L:AV F→ₗ[F] V)(x:X F)(hx:x∈dense A L):
    rayWeight (dense A L) L x=rayWeight A L x:=by
  classical
  obtain ⟨hnx,hclosed⟩:=dense_label A L x hx
  rw [rayWeight_label A L x hnx,rayWeight_label (dense A L) L x hnx]
  congr 1
  ext y
  simp only [mem_filter]
  exact ⟨fun h=>⟨(mem_filter.mp h.1).1,h.2⟩,fun h=>⟨hclosed y h.1 h.2,h.2⟩⟩

set_option maxHeartbeats 4000000 in
theorem dense_energy (A:Finset (X F))(L:AV F→ₗ[F] V)
    (hE:5*(Fintype.card F:ℚ)*(A.card:ℚ)/8-4*(Fintype.card F:ℚ)≤(rayEnergy A L:ℚ)):
    3*(Fintype.card F:ℚ)*(A.card:ℚ)/8-4*(Fintype.card F:ℚ)≤
      (rayEnergy (dense A L) L:ℚ):=by
  classical
  let B:=dense A L
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  have hsub:B⊆A:=filter_subset _ _
  have hEeq:(rayEnergy A L:ℚ)=(∑x∈A,(rayWeight A L x:ℚ)):=by unfold rayEnergy;push_cast;rfl
  have hBeq:(rayEnergy B L:ℚ)=(∑x∈B,(rayWeight A L x:ℚ)):=by
    unfold rayEnergy
    push_cast
    apply sum_congr rfl
    intro x hx
    rw [dense_weight_eq A L x hx]
  have hpart:(∑x∈A,(rayWeight A L x:ℚ))=
      (∑x∈A\B,(rayWeight A L x:ℚ))+(∑x∈B,(rayWeight A L x:ℚ)):=(sum_sdiff hsub).symm
  have hsmall:(∑x∈A\B,(rayWeight A L x:ℚ))≤ q*n/4:=by
    calc
      _≤∑ _x∈A\B,q/4:=by
        apply sum_le_sum
        intro x hx
        have he:¬Fintype.card F≤4*rayWeight A L x:=fun h=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
        have he':4*(rayWeight A L x:ℚ)<q:=by
          dsimp [q]
          exact_mod_cast (Nat.lt_of_not_ge he)
        linarith
      _≤ n*(q/4):=by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [n]
        exact_mod_cast card_le_card (sdiff_subset : A\B⊆A)
      _=_:=by ring
  change 5*q*n/8-4*q≤(rayEnergy A L:ℚ) at hE
  change 3*q*n/8-4*q≤(rayEnergy B L:ℚ)
  linarith only [hE,hEeq,hBeq,hpart,hsmall]

/- For dense saturated fibres every occupied label has at least q/4
points; retaining only matched fibres with ≥ q/32 points costs ≤|B|/8. -/
set_option maxHeartbeats 4000000 in
private noncomputable def rich {I:Type*}(q:ℕ)(M:Finset (X F))(D:X F→ I):Finset (X F):=
  M.filter fun x=>q≤32*(M.filter fun y=>D y=D x).card

set_option maxHeartbeats 4000000 in
theorem rich_trim {I:Type*}(q:ℕ)(hq:0<q)(B M:Finset (X F))(D:X F→ I)(hMB:M⊆B)
    (hB:∀x∈B,q≤4*(B.filter fun y=>D y=D x).card):
    8*M.card≤8*(rich q M D).card+B.card:=by
  classical
  let R:=rich q M D
  let N:=M\R
  let J:=B.image D
  have hR:R⊆M:=filter_subset _ _
  have hN:N⊆B:=sdiff_subset.trans hMB
  have hsumN:N.card=∑ d∈J,(N.filter fun x=>D x=d).card:=by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_image.mpr ⟨x,hN hx,rfl⟩
  have hsumB:B.card=∑ d∈J,(B.filter fun x=>D x=d).card:=by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_image.mpr ⟨x,hx,rfl⟩
  have hrow (d:I)(hd:d∈J):8*(N.filter fun x=>D x=d).card≤(B.filter fun x=>D x=d).card:=by
    by_cases he:(N.filter fun x=>D x=d).Nonempty
    · obtain ⟨x,hx⟩:=he
      have hxN:x∈N:=(mem_filter.mp hx).1
      have hxd:D x=d:=(mem_filter.mp hx).2
      have hxM:x∈M:=(mem_sdiff.mp hxN).1
      have hxR:x∉R:=(mem_sdiff.mp hxN).2
      have hs:32*(M.filter fun y=>D y=D x).card<q:=Nat.lt_of_not_ge
        (fun hh=>hxR (mem_filter.mpr ⟨hxM,hh⟩))
      have hb:=hB x (hMB hxM)
      rw [hxd] at hs hb
      have hh:(N.filter fun y=>D y=d).card≤(M.filter fun y=>D y=d).card:=by
        apply card_le_card
        intro y hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]
  have ht:8*N.card≤ B.card:=by
    rw [hsumN,hsumB,mul_sum]
    exact sum_le_sum hrow
  have hcard:N.card=M.card-R.card:=card_sdiff_of_subset hR
  change 8*M.card≤8*R.card+B.card
  have hle:R.card≤ M.card:=card_le_card hR
  omega

end Green68LowRich_RankThreeDenseMatched

end

-- Exact helper Green68LowRich_RankThreeDenseParallel, source SHA256 408c9c457850126244122bf7744fb173604ad374d581b426392cef2f842d7a2d.
section
/-! Credit @eetswa7 (AI-assisted). Preserve the actual canonical ray labels
in the constant-containing parallel-direction match, so dense native
plane fibres survive as rich full double fibres. -/
namespace Green68LowRich_RankThreeDenseParallel
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeRadialEnergyExterior Green68LowRich_RankThreeParallelEnergy
open Green68LowRich_RankThreeDenseMatched Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
set_option maxHeartbeats 4000000 in
theorem parallel_energy_labelled (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(cap:IsCap A)
    (hW:Module.finrank F W=3)(hconst:LinearMap.fst F F (X F)∈W)(hq:2≤ Fintype.card F):
    ∃ v:X F, ∃ M:Finset (X F),
      v≠0 ∧ Green68LowRich_RankThreeRadialChart.spatial W v=0 ∧ M⊆A ∧
      (∀x∈M,∃ y∈M,y≠x∧y-x∈span F ({v}:Set (X F))∧evalOn W (liftP y)=evalOn W (liftP x)) ∧
      rayEnergy A (evalOn W)≤ A.card+(Fintype.card F+1)*M.card:=by
  classical
  let K:=LinearMap.ker (evalOn W)
  letI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite _
  let f:W:=⟨LinearMap.fst F F (X F),hconst⟩
  have hK (z:K):z.val.1=0:=by
    have hz:evalOn W z.val=0:=LinearMap.mem_ker.mp z.property
    exact congrArg (fun g:Module.Dual F W=>g f) hz
  let C:Finset (X F):=(univ:Finset K).image (fun z=>z.val.2)
  let R:=C.erase 0
  have hC0:0∈C:=mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have hCcard:C.card=Fintype.card F^2:=by
    have hi:Function.Injective (fun z:K=>z.val.2):=by
      intro z w h
      apply Subtype.ext
      exact Prod.ext ((hK z).trans (hK w).symm) h
    obtain ⟨hk,_⟩:=rank_evalOn_general W 3 hW
    rw [show C=(univ:Finset K).image (fun z=>z.val.2) from rfl,card_image_of_injective _ hi,card_univ,
      Module.card_eq_pow_finrank (K:=F)]
    exact congrArg (fun k:ℕ=>(Fintype.card F)^k) hk
  have hRcard:R.card=Fintype.card F^2-1:=by
    rw [show R=C.erase 0 from rfl,card_erase_of_mem hC0,hCcard]
  have hR0:R.Nonempty:=by
    apply card_pos.mp
    rw [hRcard]
    have hp:2^2≤ Fintype.card F^2:=Nat.pow_le_pow_left hq 2
    omega
  have hR (x:X F):dirSet W A x⊆R:=by
    intro d hd
    have hn:=dirSet_nonzero W A x d hd
    obtain ⟨z,hz,rfl⟩ : ∃ z∈(((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)),z.2•(z.1-x)=d:=by
      simpa only [dirSet,mem_image] using hd
    have hz':evalOn W (liftP z.1)=evalOn W (liftP x):=
      (mem_filter.mp (mem_erase.mp (mem_product.mp hz).1).2).2
    let w:K:=⟨z.2•(liftP z.1-liftP x),by
      apply LinearMap.mem_ker.mpr
      rw [map_smul,map_sub,hz',sub_self,smul_zero]⟩
    have hw:w.val.2=z.2•(z.1-x):=rfl
    simp only [R,mem_erase]
    refine ⟨hn,?_⟩
    simp only [C,mem_image,mem_univ,true_and]
    exact ⟨w,hw⟩
  let M (v:X F):Finset (X F):=A.filter fun x=>v∈dirSet W A x
  have hsum:(∑ x∈A,(dirSet W A x).card)=∑ v∈R,(M v).card:=by
    have h (v:X F):(M v).card=∑ x∈A,if v∈dirSet W A x then (1:ℕ) else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he:R.filter (fun v=>v∈dirSet W A x)=dirSet W A x:=by
      ext v
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hR x h,h⟩⟩
    rw [he]
    norm_cast
  obtain ⟨v,hv,hm⟩:=exists_max_image R (fun v=>(M v).card) hR0
  have hmass:(∑ x∈A,(dirSet W A x).card)≤(Fintype.card F^2-1)*(M v).card:=by
    rw [hsum,←hRcard]
    calc
      _≤∑ _w∈R,(M v).card:=sum_le_sum hm
      _=_:=by simp
  have hrow (x:X F)(hx:x∈A):(dirSet W A x).card+(Fintype.card F-1)=rayWeight A (evalOn W) x*(Fintype.card F-1):=by
    rw [dirSet_card W A cap x hx,constant_ray_eq W hconst A x]
    have hpos:1≤(equalFibre W A x).card:=card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    calc
      _=((equalFibre W A x).card-1+1)*(Fintype.card F-1):=by rw [add_mul,one_mul]
      _=_:=by rw [show (equalFibre W A x).card-1+1=(equalFibre W A x).card by omega]
  have hreal:(∑ x∈A,(dirSet W A x).card)+A.card*(Fintype.card F-1)=rayEnergy A (evalOn W)*(Fintype.card F-1):=by
    have he:=sum_congr rfl hrow
    rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul] at he
    exact he
  have hfactor:Fintype.card F^2-1=(Fintype.card F+1)*(Fintype.card F-1):=by
    rw [Nat.mul_sub_left_distrib]
    have hh:Fintype.card F^2+Fintype.card F=(Fintype.card F+1)*Fintype.card F:=by ring
    rw [←hh]
    omega
  rw [hfactor] at hmass
  have hh:rayEnergy A (evalOn W)*(Fintype.card F-1)≤
      (A.card+(Fintype.card F+1)*(M v).card)*(Fintype.card F-1):=by
    rw [←hreal,add_mul,mul_right_comm (Fintype.card F+1) (M v).card]
    omega
  have hv0:v≠0:=(mem_erase.mp hv).1
  have hMsub:M v⊆A:=filter_subset _ _
  have hvK:Green68LowRich_RankThreeRadialChart.spatial W v=0:=by
    have he:v∈C:=(mem_erase.mp hv).2
    obtain ⟨z,hz,hzv⟩ : ∃ z∈(univ:Finset K), z.val.2=v:=by simpa only [C,mem_image] using he
    have hz0:evalOn W z.val=0:=LinearMap.mem_ker.mp z.property
    have he2:z.val=(0,v):=Prod.ext (hK z) hzv
    rw [he2] at hz0
    exact hz0
  refine ⟨v,M v,hv0,hvK,hMsub,?_,Nat.le_of_mul_le_mul_right hh (by omega)⟩
  intro x hx
  have hxA:x∈A:=(mem_filter.mp hx).1
  have hd:v∈dirSet W A x:=(mem_filter.mp hx).2
  obtain ⟨z,hz,hzv⟩ : ∃ z∈(((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)),z.2•(z.1-x)=v:=by
    simpa only [dirSet,mem_image] using hd
  have hz1:=mem_erase.mp (mem_product.mp hz).1
  have hz2:=mem_erase.mp (mem_product.mp hz).2
  have hzA:z.1∈A:=(mem_filter.mp hz1.2).1
  have hze:= (mem_filter.mp hz1.2).2
  have hrev:v∈dirSet W A z.1:=by
    simp only [dirSet,mem_image]
    refine ⟨(x,-z.2),mem_product.mpr ⟨?_,mem_erase.mpr ⟨neg_ne_zero.mpr hz2.1,mem_univ _⟩⟩,?_⟩
    · exact mem_erase.mpr ⟨hz1.1.symm,mem_filter.mpr ⟨hxA,hze.symm⟩⟩
    · change (-z.2)•(x-z.1)=v
      rw [←hzv]
      module
  have he:z.1-x∈span F ({v}:Set (X F)):=by
    refine mem_span_singleton.mpr ⟨z.2⁻¹,?_⟩
    rw [←hzv,smul_smul,inv_mul_cancel₀ hz2.1,one_smul]
  exact ⟨z.1,mem_filter.mpr ⟨hzA,hrev⟩,hz1.1,he,hze⟩


set_option maxHeartbeats 4000000 in
theorem rich_closed {I:Type*}(q:ℕ)(M:Finset (X F))(D:X F→ I)(x y:X F)
    (hx:x∈rich q M D)(hy:y∈M)(he:D y=D x):y∈rich q M D:=by
  classical
  have hh:q≤32*(M.filter fun z=>D z=D x).card:=(mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨hy,?_⟩
  rw [he]
  exact hh

set_option maxHeartbeats 4000000 in
theorem rich_fibre {I:Type*}(q:ℕ)(M:Finset (X F))(D:X F→ I)(x:X F)
    (hx:x∈rich q M D):q≤32*((rich q M D).filter fun y=>D y=D x).card:=by
  classical
  have he:(rich q M D).filter (fun y=>D y=D x)=M.filter (fun y=>D y=D x):=by
    ext y
    simp only [mem_filter]
    exact ⟨fun h=>⟨(mem_filter.mp h.1).1,h.2⟩,fun h=>⟨rich_closed q M D x y hx h.1 h.2,h.2⟩⟩
  rw [he]
  exact (mem_filter.mp hx).2


set_option maxHeartbeats 4000000 in
theorem dense_native_card (W:Submodule F (Module.Dual F (AV F)))(A:Finset (X F))(x:X F)
    (hx:x∈dense A (evalOn W)):
    Fintype.card F≤4*((dense A (evalOn W)).filter fun y=>label (evalOn W) y=label (evalOn W) x).card:=by
  have hn:proj (evalOn W) x≠0:=(dense_label A (evalOn W) x hx).1
  rw [←rayWeight_label _ _ _ hn,dense_weight_eq _ _ _ hx]
  exact (mem_filter.mp hx).2

set_option maxHeartbeats 4000000 in
theorem canonical_rich_parallel (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:24≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:3*(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ))
    (hconst:LinearMap.fst (ZMod p) (ZMod p) (X (ZMod p))∈W):
    ∃ v:X (ZMod p), ∃ U:Finset (X (ZMod p)),
      v≠0 ∧ Green68LowRich_RankThreeRadialChart.spatial W v=0 ∧ U⊆A ∧
      A.card≤8*U.card ∧
      (∀ x∈U,p≤32*(U.filter fun y=>label (evalOn W) y=label (evalOn W) x).card) ∧
      (∀x∈U,∃ y∈U,y≠x∧y-x∈span (ZMod p) ({v}:Set (X (ZMod p)))∧evalOn W (liftP y)=evalOn W (liftP x)):=by
  classical
  let B:=dense A (evalOn W)
  let D:=label (evalOn W)
  have hb:B⊆A:=filter_subset _ _
  have hBE:=dense_energy A (evalOn W) (by simpa only [ZMod.card] using canonical_energy_lower p A cap hp hn t ht hscale hhigh W hW hhalf)
  rw [ZMod.card] at hBE
  obtain ⟨v,M,hv,hvK,hMsub,hM,hup⟩:=parallel_energy_labelled W B (cap_subset hb cap) hW hconst (by simpa only [ZMod.card] using (show 2≤ p by omega))
  rw [ZMod.card] at hup
  have hup':(rayEnergy B (evalOn W):ℚ)≤(B.card:ℚ)+((p:ℚ)+1)*(M.card:ℚ):=by exact_mod_cast hup
  have hBcard:(B.card:ℚ)≤(A.card:ℚ):=by exact_mod_cast card_le_card hb
  have hp':24≤(p:ℚ):=by exact_mod_cast hp
  have hn':2*(p:ℚ)^2≤(A.card:ℚ):=by exact_mod_cast hn
  have hn0:0≤(A.card:ℚ):=by positivity
  have hpn:4*(p:ℚ)≤(A.card:ℚ):=by nlinarith [sq_nonneg ((p:ℚ)-1)]
  have hdelta:0≤((p:ℚ)-24)*(A.card:ℚ):=mul_nonneg (by linarith) hn0
  have hmain:((p:ℚ)+1)*(A.card:ℚ)/4≤((p:ℚ)+1)*(M.card:ℚ):=by
    change 3*(p:ℚ)*(A.card:ℚ)/8-4*(p:ℚ)≤(rayEnergy B (evalOn W):ℚ) at hBE
    nlinarith only [hBE,hup',hpn,hdelta,hn0,hBcard]
  have hMlarge:A.card≤4*M.card:=by
    by_contra! h
    have hh:4*(M.card:ℚ)<(A.card:ℚ):=by exact_mod_cast h
    have he:=mul_lt_mul_of_pos_left hh (show 0<(p:ℚ)+1 by linarith)
    linarith
  have hB (x:X (ZMod p))(hx:x∈B):p≤4*(B.filter fun y=>D y=D x).card:=by
    simpa only [B,D,ZMod.card] using dense_native_card W A x hx
  let U:=rich p M D
  have htrim:=rich_trim p (Fact.out:p.Prime).pos B M D hMsub hB
  change 8*M.card≤8*U.card+B.card at htrim
  have hUsub:U⊆M:=filter_subset _ _
  have hbcard:=card_le_card hb
  refine ⟨v,U,hv,hvK,hUsub.trans (hMsub.trans hb),by omega,?_,?_⟩
  · intro x hx
    exact rich_fibre p M D x hx
  · intro x hx
    obtain ⟨y,hy,hne,hspan,he⟩:=hM x (hUsub hx)
    have hlabel:D y=D x:=by simp [D,label,proj,he]
    exact ⟨y,rich_closed p M D x y hx hy hlabel,hne,hspan,he⟩

end Green68LowRich_RankThreeDenseParallel

end

-- Exact helper Green68LowRich_RankThreeDenseRadial, source SHA256 7a77c2429ce696f2b891f95b4495c4f8daf5f2d9af3ecd2a8987e918d1292e7e.
section

/-! Credit @eetswa7 (AI-assisted). Nonconstant rank-three chart:
after translating the common exterior radical centre to the origin,
a large radial-paired subcap has every occupied projected ray rich. -/
namespace Green68LowRich_RankThreeDenseRadial
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeRadialEnergyExterior Green68LowRich_RankThreeRadialNative
open Green68LowRich_RankThreeRadialChart Green68LowRich_RankThreeDenseMatched Green68LowRich_RankThreeDenseParallel
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection Green68LowRich_ExteriorParallelChart
open Green68LowRich_ExteriorParallelMass Green68LowRich_RankThreeParallelDoubleCap
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

set_option maxHeartbeats 4000000 in
private noncomputable def spatialLabel (W:Submodule F (Module.Dual F (AV F)))(x:X F):Submodule F (Module.Dual F W):=
  span F ({spatial W x}:Set (Module.Dual F W))

set_option maxHeartbeats 4000000 in
theorem translated_rich_label (W:Submodule F (Module.Dual F (AV F)))(B:Finset (X F))
    (a c:X F)(ha:evalOn W (liftP a)=0)(hc:spatial W c=0)
    (x:X F)(hx:x∈B):
    ((lowRichTranslate (lowRichTranslate B a) c).filter (fun y=>spatialLabel W y=spatialLabel W (x-a-c))).card=
       (B.filter fun y=>label (evalOn W) y=label (evalOn W) x).card:=by
  classical
  let e (x:X F):X F:=x-a-c
  have hinj:Function.Injective e:=fun x y h=>sub_left_inj.mp (sub_left_inj.mp h)
  have hmap:lowRichTranslate (lowRichTranslate B a) c=B.image e:=by
    simp [lowRichTranslate,image_image,e,Function.comp_def]
  have hl (y:X F):spatialLabel W (e y)=label (evalOn W) y:=by
    unfold spatialLabel label proj
    change span F ({spatial W (y-a-c)}:Set (Module.Dual F W))=span F ({evalOn W (liftP y)}:Set (Module.Dual F W))
    rw [map_sub,hc,sub_zero,←translated_eval W a y ha]
  rw [hmap]
  have he:(B.image e).filter (fun y=>spatialLabel W y=spatialLabel W (e x))=
      (B.filter fun y=>label (evalOn W) y=label (evalOn W) x).image e:=by
    ext y
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hD⟩
      exact ⟨z,⟨hz,by simpa only [hl] using hD⟩,rfl⟩
    · rintro ⟨z,⟨hz,hD⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by simpa only [hl] using hD⟩
  change ((B.image e).filter (fun y=>spatialLabel W y=spatialLabel W (e x))).card=_
  rw [he,card_image_of_injective _ hinj]

set_option maxHeartbeats 4000000 in
theorem canonical_rich_radial (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:24≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:3*(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ))
    (hconst:LinearMap.fst (ZMod p) (ZMod p) (X (ZMod p))∉W):
    ∃ a v c:X (ZMod p), ∃ U:Finset (X (ZMod p)),
      v≠0 ∧ evalOn W (liftP a)=0 ∧ spatial W c=0 ∧
      LinearMap.ker (spatial W)=span (ZMod p) ({v}:Set (X (ZMod p))) ∧
      U⊆lowRichTranslate (lowRichTranslate A a) c ∧ Cap (F:=ZMod p) U ∧ A.card≤8*U.card ∧
      (∀ x∈U,spatial W x≠0 ∧ p≤32*(U.filter fun y=>spatialLabel W y=spatialLabel W x).card) ∧
      (∀x∈U,∃ y∈U,∃ r:ZMod p,r≠0∧r≠1∧y≠x∧y=r•x∧spatialLabel W y=spatialLabel W x):=by
  classical
  let B:=dense A (evalOn W)
  have hBA:B⊆A:=filter_subset _ _
  have hBcap:Cap (F:=ZMod p) B:=cap_subset hBA cap
  have hlo:=canonical_energy_lower p A cap hp hn t ht hscale hhigh W hW hhalf
  have hBE:=dense_energy A (evalOn W) (by simpa only [ZMod.card] using hlo)
  rw [ZMod.card] at hBE
  obtain ⟨a,v,c,L,M,hv,ha,hc,hker,hM,hup,hext⟩:=common_radial_energy_exterior W B hBcap hW hconst
  rw [ZMod.card] at hup
  have hup':(rayEnergy B (evalOn W):ℚ)≤2*(B.card:ℚ)+(p:ℚ)*(M.card:ℚ):=by exact_mod_cast hup
  have hBcard:(B.card:ℚ)≤(A.card:ℚ):=by exact_mod_cast card_le_card hBA
  have hp':24≤(p:ℚ):=by exact_mod_cast hp
  have hn':2*(p:ℚ)^2≤(A.card:ℚ):=by exact_mod_cast hn
  have hn0:0≤(A.card:ℚ):=by positivity
  have hpn:96≤(A.card:ℚ):=by nlinarith
  have hdelta:0≤((p:ℚ)-24)*(A.card:ℚ):=mul_nonneg (by linarith) hn0
  have hmass:(p:ℚ)*(A.card:ℚ)/4≤(p:ℚ)*(M.card:ℚ):=by
    change 3*(p:ℚ)*(A.card:ℚ)/8-4*(p:ℚ)≤(rayEnergy B (evalOn W):ℚ) at hBE
    -- For p≥32 this follows immediately; for 24≤ p it still follows since n≥2p².
    have hq:0≤((p:ℚ)-24)*((A.card:ℚ)-32):=mul_nonneg (by linarith) (by linarith)
    nlinarith only [hBE,hup',hBcard,hpn,hq]
  have hMlarge:A.card≤4*M.card:=by
    by_contra! h
    have hh:4*(M.card:ℚ)<(A.card:ℚ):=by exact_mod_cast h
    have he:=mul_lt_mul_of_pos_left hh (show 0<(p:ℚ) by linarith)
    linarith
  have hgt':2*(B.card:ℚ)<(rayEnergy B (evalOn W):ℚ):=by
    have hq:0≤((p:ℚ)-24)*((A.card:ℚ)-32):=mul_nonneg (by linarith) (by linarith)
    change 3*(p:ℚ)*(A.card:ℚ)/8-4*(p:ℚ)≤(rayEnergy B (evalOn W):ℚ) at hBE
    have hpos:0<(p:ℚ)*(A.card:ℚ):=mul_pos (by linarith) (by linarith)
    nlinarith only [hBE,hBcard,hpn,hq,hpos]
  have hgt:2*B.card<rayEnergy B (evalOn W):=by exact_mod_cast hgt'
  have hcext:=hext hgt
  have hck:spatial W c=0:=by
    obtain ⟨r,hr⟩ : ∃ r:ZMod p,r•v=c:=by simpa only [radical,mem_image,mem_univ,true_and] using hc
    have hh:c∈LinearMap.ker (spatial W):=by rw [hker];exact mem_span_singleton.mpr ⟨r,hr⟩
    exact LinearMap.mem_ker.mp hh
  let E:=lowRichTranslate (lowRichTranslate B a) c
  let Q:=paired (F:=ZMod p) E
  let D:=spatialLabel W
  have hQE:Q⊆E:=by intro x hx;exact (show x∈E ∧ _ by simpa only [Q,paired,mem_filter] using hx).1
  have hQmass:M.card≤ Q.card:=by
    apply paired_mass W B M a c L hcext
    intro x hx
    exact ⟨((hM x).mp hx).1,((hM x).mp hx).2.2⟩
  have hEcap:Cap (F:=ZMod p) E:=translate_cap (lowRichTranslate B a) c (translate_cap B a hBcap)
  have hEsub:E⊆lowRichTranslate (lowRichTranslate A a) c:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈lowRichTranslate B a,y-c=x:=by simpa only [E,lowRichTranslate,mem_image] using hx
    obtain ⟨z,hz,rfl⟩ : ∃ z∈B,z-a=y:=by simpa only [lowRichTranslate,mem_image] using hy
    simp only [lowRichTranslate,mem_image]
    exact ⟨z-a,⟨z,hBA hz,rfl⟩,rfl⟩
  have hEcard:E.card=B.card:=by simp only [E,translate_card]
  have hE (x:X (ZMod p))(hx:x∈E):p≤4*(E.filter fun y=>D y=D x).card:=by
    obtain ⟨y,hy,rfl⟩ : ∃ y∈lowRichTranslate B a,y-c=x:=by simpa only [E,lowRichTranslate,mem_image] using hx
    obtain ⟨z,hz,rfl⟩ : ∃ z∈B,z-a=y:=by simpa only [lowRichTranslate,mem_image] using hy
    have hcard:=translated_rich_label W B a c ha hck z hz
    change p≤4*((lowRichTranslate (lowRichTranslate B a) c).filter fun y=>spatialLabel W y=spatialLabel W (z-a-c)).card
    rw [hcard]
    simpa only [ZMod.card] using dense_native_card W A z hz
  let U:=rich p Q D
  have hUQ:U⊆Q:=filter_subset _ _
  have htrim:=rich_trim p (Fact.out:p.Prime).pos E Q D hQE hE
  change 8*Q.card≤8*U.card+E.card at htrim
  have hbcard:=card_le_card hBA
  refine ⟨a,v,c,U,hv,ha,hck,hker,hUQ.trans (hQE.trans hEsub),
    cap_subset (hUQ.trans hQE) hEcap,by omega,?_,?_⟩
  · intro x hx
    have hxE:=hQE (hUQ hx)
    obtain ⟨y,hy,rfl⟩ : ∃ y∈lowRichTranslate B a,y-c=x:=by simpa only [E,lowRichTranslate,mem_image] using hxE
    obtain ⟨z,hz,rfl⟩ : ∃ z∈B,z-a=y:=by simpa only [lowRichTranslate,mem_image] using hy
    have hnz:proj (evalOn W) z≠0:=(dense_label A (evalOn W) z hz).1
    refine ⟨?_,rich_fibre p Q D (z-a-c) hx⟩
    rw [map_sub,hck,sub_zero,←translated_eval W a z ha]
    exact hnz
  · intro x hx
    have hpairs:x∈paired (F:=ZMod p) Q:=paired_closed E (hUQ hx)
    obtain ⟨hxQ,y,hy,r,hr0,hr1,hxy,he⟩ : x∈Q∧∃ y∈Q,∃ r:ZMod p,r≠0∧r≠1∧x≠y∧y=r•x:=by
      simpa only [paired,mem_filter] using hpairs
    have hlabel:D y=D x:=by
      unfold D spatialLabel
      rw [he,map_smul,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr0)]
    exact ⟨y,rich_closed p Q D x y hx hy hlabel,r,hr0,hr1,hxy.symm,he,hlabel⟩

end Green68LowRich_RankThreeDenseRadial

end

-- Exact helper Green68LowRich_RankThreeRichChart, source SHA256 e538b9df3bcddae843731fa0aebeb5437a91ddf6181bbcd8217a2cfb7bf96fdf.
section
/-! Credit @eetswa7 (AI-assisted). Rechart the radial double cap by a
denominator lifted from its shared rank-three spatial projection:
entire rich ray fibres survive or are removed together. -/
namespace Green68LowRich_RankThreeRichChart
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeRadialChart Green68LowRich_RankThreeRadialNative Green68LowRich_RankThreeDenseRadial
open Green68LowRich_RankThreeDenseParallel Green68LowRich_SparseFibreCollision
open Green68LowRich_ExteriorParallelChart Green68LowRich_RankThreeParallelDoubleCap
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

set_option maxHeartbeats 4000000 in
theorem projected_denominator {Z:Type*} [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F Z] [Fintype Z] [Fintype (Module.Dual F Z)]
    (P:X F→ₗ[F] Z)(Q:Finset (X F))(hQ:∀x∈Q,P x≠0)(hd:2≤ Module.finrank F Z):
    ∃ g:Module.Dual F Z,(Fintype.card F:ℚ)*(Q.card:ℚ)≤
      (Fintype.card F:ℚ)*((retained Q (g.comp P)).card:ℚ)+(Q.card:ℚ):=by
  classical
  let D:Finset (Module.Dual F Z):=univ
  let q:ℚ:=Fintype.card F
  let n:ℚ:=Q.card
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=F)
  have hrow (x:X F)(hx:x∈Q): ∑ f∈D,(if f (P x)≠0 then q else 0)=(q-1)*(D.card:ℚ):=by
    have hh:=Green68LowRich_SignedProjectionKernel.unnormalized_first (P x) (hQ x hx) hd
    change ∑ f∈D,Green68LowRich_SignedProjectionKernel.formScore f (P x)=0 at hh
    have he (f:Module.Dual F Z):(if f (P x)≠0 then q else 0)=Green68LowRich_SignedProjectionKernel.formScore f (P x)+(q-1):=by
      by_cases h:f (P x)=0 <;> simp [Green68LowRich_SignedProjectionKernel.formScore,h,q]
    simp_rw [he,sum_add_distrib,hh,sum_const,nsmul_eq_mul]
    ring
  have hsum:(∑ f∈D,q*((retained Q (f.comp P)).card:ℚ))=(q-1)*(D.card:ℚ)*n:=by
    have he (f:Module.Dual F Z):q*((retained Q (f.comp P)).card:ℚ)=∑ x∈Q,(if f (P x)≠0 then q else 0):=by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      simp [retained,mul_comm]
    simp_rw [he]
    rw [sum_comm]
    calc
      _=∑ x∈Q,(q-1)*(D.card:ℚ):=sum_congr rfl fun x hx=>hrow x hx
      _=_:=by simp [n];ring
  obtain ⟨f,hf,hm⟩:=exists_max_image D (fun f=>(retained Q (f.comp P)).card) (by simp [D])
  have hle:(q-1)*(D.card:ℚ)*n≤(D.card:ℚ)*(q*((retained Q (f.comp P)).card:ℚ)):=by
    rw [←hsum]
    calc
      _≤∑ _g∈D,q*((retained Q (f.comp P)).card:ℚ):=sum_le_sum fun g hg=>mul_le_mul_of_nonneg_left (by exact_mod_cast hm g hg) hq.le
      _=_:=by simp
  have hD:0<(D.card:ℚ):=by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨f,hf⟩)
  have he:(q-1)*n≤ q*((retained Q (f.comp P)).card:ℚ):=by
    apply le_of_mul_le_mul_left _ hD
    nlinarith only [hle]
  refine ⟨f,?_⟩
  change q*n≤ q*((retained Q (f.comp P)).card:ℚ)+n
  linarith


set_option maxHeartbeats 4000000 in
theorem same_ray_chart {Z:Type*}[AddCommGroup Z][Module F Z]
    (P:X F→ₗ[F] Z)(g:Module.Dual F Z)(x y:X F)
    (hx:g (P x)≠0)(hy:P y≠0)(hspan:span F ({P y}:Set Z)=span F ({P x}:Set Z)):
    g (P y)≠0 ∧ P (chart (g.comp P) y).1=P (chart (g.comp P) x).1:=by
  have hm:P y∈span F ({P x}:Set Z):=hspan ▸ mem_span_singleton_self (P y)
  obtain ⟨t,ht⟩:=mem_span_singleton.mp hm
  have ht0:t≠0:=fun e=>hy (by rw [←ht,e,zero_smul])
  have hg:g (P y)=t*g (P x):=by rw [←ht,map_smul,smul_eq_mul]
  have hy0:g (P y)≠0:=by rw [hg];exact mul_ne_zero ht0 hx
  refine ⟨hy0,?_⟩
  change P ((g (P y))⁻¹•y)=P ((g (P x))⁻¹•x)
  rw [map_smul,map_smul,hg,←ht,smul_smul,mul_inv_rev]
  congr 1
  field_simp

set_option maxHeartbeats 4000000 in
theorem rich_radial_chart (W:Submodule F (Module.Dual F (AV F)))(hW:Module.finrank F W=3)
    (Q:Finset (X F))(cap:Cap (F:=F) Q)
    (hQ:∀x∈Q,spatial W x≠0 ∧ Fintype.card F≤32*(Q.filter fun y=>spatialLabel W y=spatialLabel W x).card)
    (hpair:Q⊆paired (F:=F) Q):
    ∃ g:Module.Dual F (Module.Dual F W), ∃ U:Finset (X F×F),
      Cap (F:=F) U ∧ (∀x∈U,g (spatial W x.1)=1) ∧
      (∀x∈U,∃ T:Finset (X F×F), T.card=2 ∧ ∀y,y∈T↔y∈U∧y.1=x.1) ∧
      (∀x∈U,∃ T:Finset (X F×F),Fintype.card F≤32*T.card ∧ ∀y,y∈T↔y∈U∧spatial W y.1=spatial W x.1) ∧
      (Fintype.card F:ℚ)*(U.card:ℚ)≥((Fintype.card F:ℚ)-1)*(Q.card:ℚ):=by
  classical
  letI : Finite (Module.Dual F W):=Module.finite_of_finite F
  letI : Fintype (Module.Dual F W):=Fintype.ofFinite _
  letI : Finite (Module.Dual F (Module.Dual F W)):=Module.finite_of_finite F
  letI : Fintype (Module.Dual F (Module.Dual F W)):=Fintype.ofFinite _
  have hd:2≤ Module.finrank F (Module.Dual F W):=by
    obtain ⟨_,hr⟩:=rank_evalOn_general W 3 hW
    omega
  obtain ⟨g,hg⟩:=projected_denominator (spatial W) Q (fun x hx=>(hQ x hx).1) hd
  let f:=g.comp (spatial W)
  let U:=rechart Q f
  have hmass:(Fintype.card F:ℚ)*(U.card:ℚ)≥((Fintype.card F:ℚ)-1)*(Q.card:ℚ):=by
    rw [show U=rechart Q f from rfl,chart_card]
    change (Fintype.card F:ℚ)*((retained Q (g.comp (spatial W))).card:ℚ)≥ _
    linarith
  refine ⟨g,U,chart_cap Q cap f,fun x hx=>chart_plane Q f x hx,?_,?_,hmass⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈retained Q f,chart f y=x:=by simpa only [U,rechart,mem_image] using hx
    have hh:=chart_two_fibres Q cap f y (hpair (mem_filter.mp hy).1) (mem_filter.mp hy).2
    refine ⟨U.filter (fun z=>z.1=(chart f y).1),?_,?_⟩
    · convert hh using 1
      congr 1
      ext z
      simp only [mem_filter,U]
    · intro z;simp only [mem_filter]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈retained Q f,chart f y=x:=by simpa only [U,rechart,mem_image] using hx
    let D:=Q.filter fun z=>spatialLabel W z=spatialLabel W y
    let T:=U.filter fun z=>spatial W z.1=spatial W (chart f y).1
    have hyQ:y∈Q:=(mem_filter.mp hy).1
    have hy0:g (spatial W y)≠0:=(mem_filter.mp hy).2
    have hDsub:D⊆retained Q f:=by
      intro z hz
      have hzQ:z∈Q:=(mem_filter.mp hz).1
      have hsp:spatialLabel W z=spatialLabel W y:=(mem_filter.mp hz).2
      have he:=same_ray_chart (spatial W) g y z hy0 (hQ z hzQ).1 hsp
      exact mem_filter.mpr ⟨hzQ,he.1⟩
    have hinc:D.image (chart f)⊆T:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩ : ∃w∈D,chart f w=z:=by simpa only [mem_image] using hz
      have hwQ:w∈Q:=(mem_filter.mp hw).1
      have hsp:spatialLabel W w=spatialLabel W y:=(mem_filter.mp hw).2
      have he:=same_ray_chart (spatial W) g y w hy0 (hQ w hwQ).1 hsp
      apply mem_filter.mpr
      refine ⟨?_,he.2⟩
      simp only [U,rechart,mem_image]
      exact ⟨w,hDsub hw,rfl⟩
    have hinj:Set.InjOn (chart f) ↑D:=fun w hw z hz he=>chart_injective Q f (hDsub hw) (hDsub hz) he
    have hcard:D.card≤ T.card:=by
      have h:=card_le_card hinc
      rwa [card_image_of_injOn hinj] at h
    refine ⟨T,?_,?_⟩
    · have hh:Fintype.card F≤32*D.card:=(hQ y hyQ).2
      omega
    · intro z;simp only [T,mem_filter]

end Green68LowRich_RankThreeRichChart

end

-- Exact helper Green68LowRich_RankThreeUnifiedRich, source SHA256 a89b9531e991f6c51c9543af0860c90c19870d55ad7005b5604d0c124f17991e.
section
/-! Credit @eetswa7 (AI-assisted). Unified native high-variance
rank-three inverse to a cap with two nested fibres: every projected
plane fibre has ≥ p/32 points, every vertical fibre exactly two points. -/
namespace Green68LowRich_RankThreeUnifiedRich
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection
open Green68LowRich_RankThreeRadialChart Green68LowRich_RankThreeRadialNative
open Green68LowRich_RankThreeRadialEnergyExterior Green68LowRich_RankThreeFibreEnergy
open Green68LowRich_RankThreeDenseMatched Green68LowRich_RankThreeDenseParallel Green68LowRich_RankThreeDenseRadial
open Green68LowRich_RankThreeRichChart Green68LowRich_RankThreeParallelEnergy
open Green68LowRich_SignedProjectionMoment Green68LowRich_ExteriorParallelChart
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
set_option maxHeartbeats 4000000 in
theorem parallel_place_rich {Z:Type*}[AddCommGroup Z][Module F Z]
    (M:Finset V)(cap:Cap (F:=F) M)(v:V)(hv:v≠0)
    (f:V→ₗ[F] F)(hf:f v=1)
    (hM:∀x∈M,∃ y∈M,y≠x∧y-x∈span F ({v}:Set V))
    (D:V→ Z)(P:V→ₗ[F] Z)(g:Module.Dual F Z)(hgp:∀x,g (P x)=f x)
    (hP:∀x,P (v+x-f x•v)=D x)
    (hRich:∀x∈M,Fintype.card F≤32*(M.filter fun y=>D y=D x).card):
    ∃ U:Finset (V×F), U.card=M.card ∧ Cap (F:=F) U ∧
      (∀x∈U,g (P x.1)=1) ∧
      (∀x∈U,∃ T:Finset (V×F), T.card=2 ∧ ∀ y, y∈T ↔ y∈U ∧ y.1=x.1) ∧
      (∀x∈U,∃ T:Finset (V×F),Fintype.card F≤32*T.card∧∀y,y∈T↔y∈U∧P y.1=P x.1):=by
  classical
  let phi (x:V):V×F := (v+x-f x•v,f x)
  let recov (z:V×F):V := z.1-v+z.2•v
  have hinv (x:V):recov (phi x)=x:=by dsimp [recov,phi];module
  have hi:Function.Injective phi:=fun a b h=>by
    have he:=congrArg recov h
    simpa only [hinv] using he
  let U:=M.image phi
  have hcard:U.card=M.card:=card_image_of_injective _ hi
  have hcap:Cap (F:=F) U:=by
    intro x hx y hy hxy t ht0 ht1 hz
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hy
    obtain ⟨d,hd,he⟩:=mem_image.mp hz
    have hab:a≠b:=fun h=>hxy (congrArg phi h)
    have hrec:recov ((1-t)•phi a+t•phi b)=(1-t)•a+t•b:=by
      dsimp [recov,phi]
      module
    have h:=congrArg recov he
    rw [hinv,hrec] at h
    exact cap a ha b hb hab t ht0 ht1 (h ▸ hd)
  have hplane:∀x∈U,f x.1=1:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    change f (v+a-f a•v)=1
    rw [map_sub,map_add,map_smul,hf,smul_eq_mul,mul_one,add_sub_cancel_right]
  refine ⟨U,hcard,hcap,fun x hx=>by rw [hgp,hplane x hx],?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨b,hb,hba,hspan⟩:=hM a ha
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hspan
    have he:b=a+t•v:=by rw [add_comm,ht,sub_add_cancel]
    have hp:(phi b).1=(phi a).1:=by
      change v+b-f b•v=v+a-f a•v
      rw [he,map_add,map_smul,hf,smul_eq_mul,mul_one]
      module
    have hphi:phi b≠phi a:=fun h=>hba (hi h)
    let T:=U.filter (fun z=>z.1=(phi a).1)
    have hsub:({phi a,phi b}:Finset (V×F))⊆T:=by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨hx,rfl⟩
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,rfl⟩,hp⟩
    have hlow:=card_le_card hsub
    have hup:=vertical_fibre_card U hcap (phi a).1
    simp [Ne.symm hphi] at hlow
    refine ⟨T,?_,?_⟩
    · change T.card≤2 at hup
      omega
    · intro y; simp only [T,mem_filter]


  · intro x hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    let S:=M.filter fun y=>D y=D a
    let T:=U.filter fun y=>P y.1=P (phi a).1
    have hsub:S.image phi⊆T:=by
      intro z hz
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hz
      refine mem_filter.mpr ⟨mem_image.mpr ⟨b,(mem_filter.mp hb).1,rfl⟩,?_⟩
      change P (v+b-f b•v)=P (v+a-f a•v)
      rw [hP,hP]
      exact (mem_filter.mp hb).2
    have hcard':S.card≤ T.card:=by
      have hh:=card_le_card hsub
      rwa [card_image_of_injective _ hi] at hh
    refine ⟨T,?_,?_⟩
    · have hh:Fintype.card F≤32*S.card:=hRich a ha
      omega
    · intro z;simp only [T,mem_filter]


set_option maxHeartbeats 4000000 in
theorem evalOn_surj (W:Submodule F (Module.Dual F (AV F)))(hW:Module.finrank F W=3):
    Function.Surjective (evalOn W):=by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  obtain ⟨hk,hr⟩:=rank_evalOn_general W 3 hW
  have hh:=LinearMap.finrank_range_add_finrank_ker (evalOn W)
  have hdim:Module.finrank F (AV F)=5:=by simp [AV,Module.finrank_prod]
  rw [hdim,hk] at hh
  omega

set_option maxHeartbeats 4000000 in
theorem spatial_surj (W:Submodule F (Module.Dual F (AV F)))(hW:Module.finrank F W=3)
    (v:X F)(hv:v≠0)(hker:LinearMap.ker (spatial W)=span F ({v}:Set (X F))):
    Function.Surjective (spatial W):=by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  obtain ⟨_,hr⟩:=rank_evalOn_general W 3 hW
  have hh:=LinearMap.finrank_range_add_finrank_ker (spatial W)
  have hdim:Module.finrank F (X F)=4:=by simp [X]
  rw [hdim,hker,finrank_span_singleton hv] at hh
  omega

set_option maxHeartbeats 4000000 in
theorem constant_rich_chart (W:Submodule F (Module.Dual F (AV F)))(hW:Module.finrank F W=3)
    (hconst:LinearMap.fst F F (X F)∈W)
    (M:Finset (X F))(cap:Cap (F:=F) M)(v:X F)(hv:v≠0)(hvK:spatial W v=0)
    (hM:∀x∈M,∃ y∈M,y≠x∧y-x∈span F ({v}:Set (X F)))
    (hRich:∀x∈M,Fintype.card F≤32*(M.filter fun y=>label (evalOn W) y=label (evalOn W) x).card):
    ∃ (P:X F→ₗ[F] Module.Dual F W) (g:Module.Dual F (Module.Dual F W)) (U:Finset (X F×F)),
      Function.Surjective P ∧ U.card=M.card ∧ Cap (F:=F) U ∧ (∀x∈U,g (P x.1)=1) ∧
      (∀x∈U,∃ T:Finset (X F×F),T.card=2∧∀y,y∈T↔y∈U∧y.1=x.1) ∧
      (∀x∈U,∃ T:Finset (X F×F),Fintype.card F≤32*T.card∧∀y,y∈T↔y∈U∧P y.1=P x.1):=by
  classical
  obtain ⟨f,hf⟩:=Module.Projective.exists_dual_eq_one F hv
  let z0:=evalOn W (liftP (0:X F))
  let P:X F→ₗ[F] Module.Dual F W:=spatial W+LinearMap.smulRight f z0
  let g:=Module.Dual.eval F W ⟨LinearMap.fst F F (X F),hconst⟩
  have hgs (x:X F):g (spatial W x)=0:=rfl
  have hgz:g z0=1:=rfl
  have hgp (x:X F):g (P x)=f x:=by
    change g (spatial W x+f x•z0)=f x
    rw [map_add,map_smul,hgs,hgz,smul_eq_mul,mul_one,zero_add]
  have hD (x:X F):evalOn W (liftP x)=spatial W x+z0:=by
    have h:liftP x=(0,x)+liftP 0:=by simp [liftP,Prod.add_def]
    rw [h,map_add]
    rfl
  have hP (x:X F):P (v+x-f x•v)=evalOn W (liftP x):=by
    change spatial W (v+x-f x•v)+f (v+x-f x•v)•z0=evalOn W (liftP x)
    rw [hD]
    simp only [map_sub,map_add,map_smul,hvK,smul_zero,zero_add,sub_zero,hf,smul_eq_mul,mul_one,add_sub_cancel_right,one_smul]
  have hsurj:Function.Surjective P:=by
    intro d
    obtain ⟨z,hz⟩:=evalOn_surj W hW d
    refine ⟨z.2+(z.1-f z.2)•v,?_⟩
    have he:z=(0,z.2)+z.1•liftP 0:=by
      apply Prod.ext <;> simp [liftP,Prod.add_def,smul_eq_mul]
    have hz':spatial W z.2+z.1•z0=d:=by
      calc
        _=evalOn W ((0,z.2)+z.1•liftP 0):=by rw [map_add,map_smul];rfl
        _=d:=by rw [←he,hz]
    rw [←hz']
    change spatial W (z.2+(z.1-f z.2)•v)+f (z.2+(z.1-f z.2)•v)•z0=spatial W z.2+z.1•z0
    simp only [map_add,map_smul,hvK,smul_zero,add_zero,hf,smul_eq_mul,mul_one]
    rw [show f z.2+(z.1-f z.2)=z.1 by ring]
  have hRich' (x:X F)(hx:x∈M):Fintype.card F≤32*(M.filter fun y=>evalOn W (liftP y)=evalOn W (liftP x)).card:=by
    have hnx:proj (evalOn W) x≠0:=by
      intro h
      have he:g (proj (evalOn W) x)=1:=rfl
      rw [h,map_zero] at he
      exact zero_ne_one he
    have he:rayWeight M (evalOn W) x=(M.filter fun y=>evalOn W (liftP y)=evalOn W (liftP x)).card:=constant_ray_eq W hconst M x
    rw [←he,rayWeight_label M (evalOn W) x hnx]
    exact hRich x hx
  obtain ⟨U,hcard,hcap,hplane,hfib,hwide⟩:=parallel_place_rich M cap v hv f hf hM
    (fun x=>evalOn W (liftP x)) P g hgp hP hRich'
  exact ⟨P,g,U,hsurj,hcard,hcap,hplane,hfib,hwide⟩

set_option maxHeartbeats 4000000 in
theorem canonical_rich_double (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:24≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:3*(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ)):
    ∃ (P:X (ZMod p)→ₗ[ZMod p] Module.Dual (ZMod p) W) (g:Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) (U:Finset (X (ZMod p)×ZMod p)),
      Function.Surjective P ∧ Cap (F:=ZMod p) U ∧ (∀x∈U,g (P x.1)=1) ∧
      (∀x∈U,∃ T:Finset (X (ZMod p)×ZMod p),T.card=2∧∀y,y∈T↔y∈U∧y.1=x.1) ∧
      (∀x∈U,∃ T:Finset (X (ZMod p)×ZMod p),p≤32*T.card∧∀y,y∈T↔y∈U∧P y.1=P x.1) ∧
      A.card≤16*U.card:=by
  classical
  by_cases hconst:LinearMap.fst (ZMod p) (ZMod p) (X (ZMod p))∈W
  · obtain ⟨v,M,hv,hvK,hMsub,hMmass,hRich,hM⟩:=canonical_rich_parallel p A cap hp hn t ht hscale hhigh W hW hhalf hconst
    obtain ⟨P,g,U,hsurj,hcard,hcap,hplane,hfib,hwide⟩:=constant_rich_chart W hW hconst M (cap_subset hMsub cap) v hv hvK
      (fun x hx=>by obtain ⟨y,hy,hne,he,_⟩:=hM x hx;exact ⟨y,hy,hne,he⟩)
      (by simpa only [ZMod.card] using hRich)
    refine ⟨P,g,U,hsurj,hcap,hplane,hfib,?_,by omega⟩
    simpa only [ZMod.card] using hwide
  · obtain ⟨a,v,c,Q,hv,ha,hck,hker,hQsub,hQcap,hQmass,hRich,hpair⟩:=
      canonical_rich_radial p A cap hp hn t ht hscale hhigh W hW hhalf hconst
    have hQpair:Q⊆paired (F:=ZMod p) Q:=by
      intro x hx
      obtain ⟨y,hy,r,hr0,hr1,hne,he,_⟩:=hpair x hx
      simp only [paired,mem_filter]
      exact ⟨hx,y,hy,r,hr0,hr1,hne.symm,he⟩
    obtain ⟨g,U,hcap,hplane,hfib,hwide,hmass⟩:=rich_radial_chart W hW Q hQcap
      (by simpa only [ZMod.card] using hRich) hQpair
    rw [ZMod.card] at hmass
    have hp':2≤(p:ℚ):=by exact_mod_cast (show 2≤ p by omega)
    have hQ0:0≤(Q.card:ℚ):=by positivity
    have htwo:Q.card≤2*U.card:=by
      by_contra! h
      have hh:2*(U.card:ℚ)<(Q.card:ℚ):=by exact_mod_cast h
      have he:=mul_lt_mul_of_pos_left hh (show 0<(p:ℚ) by linarith)
      have he2:=mul_nonneg (show 0≤(p:ℚ)-2 by linarith) hQ0
      nlinarith only [he,he2,hmass]
    refine ⟨spatial W,g,U,spatial_surj W hW v hv hker,hcap,hplane,hfib,?_,by omega⟩
    simpa only [ZMod.card] using hwide

end Green68LowRich_RankThreeUnifiedRich

end

-- Exact helper Green68LowRich_DirectRichAverage, source SHA256 15f1de100ac09ae249aa2c5810eab1c12e9a736be4f873a3dcf530afe315ae66.
section

/-! Credit @eetswa7 (AI-assisted). Per-fibre direct rich-centre averaging.
Instead of trimming dense rays in a separate stage, retain at each
center precisely the matched fibres of size ≥ q/32. This gives the
linear loss (q+11)m/5 directly on each fibre. -/
namespace Green68LowRich_DirectRichAverage
open Finset Green68LowRich_RankThreeDenseMatched
open scoped Classical

set_option maxHeartbeats 3000000 in
private noncomputable def richLabels {X I:Type*}(q:ℕ)(M:Finset X)(D:X→ I):Finset X:=
  M.filter fun x=>q≤32*(M.filter fun y=>D y=D x).card

set_option maxHeartbeats 3000000 in
theorem richLabels_fibre {X I:Type*}(q:ℕ)(M:Finset X)(D:X→ I)(d:I):
    (richLabels q M D).filter (fun x=>D x=d)=
      if q≤32*(M.filter fun x=>D x=d).card then M.filter (fun x=>D x=d) else ∅:=by
  classical
  by_cases h:q≤32*(M.filter fun x=>D x=d).card
  · rw [if_pos h]
    ext x
    simp only [richLabels,mem_filter]
    constructor
    · exact fun hh=>⟨hh.1.1,hh.2⟩
    · intro hh
      refine ⟨⟨hh.1,?_⟩,hh.2⟩
      rw [hh.2]
      exact h
  · rw [if_neg h]
    ext x
    simp only [richLabels,mem_filter,notMem_empty,iff_false]
    intro hh
    exact h (hh.2 ▸ hh.1.2)

set_option maxHeartbeats 3000000 in
theorem per_label_rich {C:Type*}(q k m:ℕ)(S:Finset C)(r:C→ℕ)
    (hS:S.card≤ k*(q+1))(hm:k*m*(m-2)≤∑ c∈S,r c):
    5*k*m^2≤ k*(q+11)*m+5*(∑c∈S,if q≤32*r c then r c else 0):=by
  classical
  let T:=∑ c∈S,if q≤32*r c then r c else 0
  let N:=∑ c∈S,if q≤32*r c then 0 else r c
  have hsplit:(∑c∈S,r c)=T+N:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro c hc
    split_ifs <;> simp
  by_cases hsmall:5*m≤ q+1
  · have hh:=Nat.mul_le_mul_right (k*m) hsmall
    have he:5*k*m^2≤ k*(q+1)*m:=by nlinarith only [hh]
    change 5*k*m^2≤ k*(q+11)*m+5*T
    nlinarith only [he,show 0≤10*k*m+5*T by positivity]
  · have hbig:q+1<5*m:=Nat.lt_of_not_ge hsmall
    have hN:5*N≤ S.card*m:=by
      calc
        _=∑ c∈S,5*(if q≤32*r c then 0 else r c):=by rw [←mul_sum]
        _≤∑ _c∈S,m:=by
          apply sum_le_sum
          intro c hc
          split_ifs with hh
          · simp
          · omega
        _=_:=by simp
    have hN':5*N≤ k*(q+1)*m:=hN.trans (Nat.mul_le_mul_right m hS)
    have hm' : k*m^2≤ T+N+2*k*m:=by
      rw [hsplit] at hm
      by_cases ht:m<2
      · interval_cases m <;> simp
        omega
      · have he:m-2+2=m:=by omega
        have hh:k*m^2=k*m*(m-2)+2*k*m:=by
          calc
            _=k*m*((m-2)+2):=by rw [he];ring
            _=_:=by ring
        -- split the exact subtraction by adding 2 before multiplication.
        rw [hh]
        omega
    change 5*k*m^2≤ k*(q+11)*m+5*T
    nlinarith only [hm',hN']

set_option maxHeartbeats 3000000 in
theorem direct_rich_average {X I C:Type*}(q k:ℕ)(hk:0<k)
    (A:Finset X)(D:X→ I)(S:Finset C)(hS0:S.Nonempty)(hS:S.card≤ k*(q+1))
    (M:C→ Finset X)(hM:∀c∈S,M c⊆A)
    (hMass:∀ d∈A.image D,k*(A.filter fun x=>D x=d).card*((A.filter fun x=>D x=d).card-2)≤
        ∑ c∈S,((M c).filter fun x=>D x=d).card):
    ∃ c∈S,5*(∑d∈A.image D,((A.filter fun x=>D x=d).card)^2)≤
      (q+11)*A.card+5*(q+1)*(richLabels q (M c) D).card:=by
  classical
  let J:=A.image D
  let m (d:I):ℕ:=(A.filter fun x=>D x=d).card
  let r (d:I)(c:C):ℕ:=((M c).filter fun x=>D x=d).card
  let T (c:C):Finset X:=richLabels q (M c) D
  have hsumA:A.card=∑ d∈J,m d:=card_eq_sum_card_fiberwise (fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩)
  have hsumT (c:C)(hc:c∈S):(T c).card=∑ d∈J,if q≤32*r d c then r d c else 0:=by
    have hmap:∀ x∈T c,D x∈J:=by
      intro x hx
      exact mem_image.mpr ⟨x,hM c hc (mem_filter.mp hx).1,rfl⟩
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro d hd
    rw [show T c=richLabels q (M c) D from rfl,richLabels_fibre]
    split_ifs <;> simp [r]
  have hrow (d:I)(hd:d∈J):5*k*(m d)^2≤ k*(q+11)*m d+5*(∑ c∈S,if q≤32*r d c then r d c else 0):=
    per_label_rich q k (m d) S (r d) hS (hMass d hd)
  have h:=sum_le_sum (fun d hd=>hrow d hd)
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,←hsumA,sum_comm] at h
  have he:(∑ c∈S,∑ d∈J,if q≤32*r d c then r d c else 0)=∑ c∈S,(T c).card:=
    sum_congr rfl fun c hc=>(hsumT c hc).symm
  rw [he] at h
  obtain ⟨c,hc,hm⟩:=exists_max_image S (fun c=>(T c).card) hS0
  have hmax:(∑ z∈S,(T z).card)≤ k*(q+1)*(T c).card:=by
    calc
      _≤∑ _z∈S,(T c).card:=sum_le_sum hm
      _=S.card*(T c).card:=by simp
      _≤ _:=Nat.mul_le_mul_right _ hS
  have hfin:5*k*(∑ d∈J,(m d)^2)≤ k*(q+11)*A.card+5*(k*(q+1)*(T c).card):=h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmax) _)
  refine ⟨c,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  change k*(5*(∑d∈J,(m d)^2))≤ k*((q+11)*A.card+5*(q+1)*(T c).card)
  nlinarith only [hfin]

end Green68LowRich_DirectRichAverage

end

-- Exact helper Green68LowRich_RankThreeQuarterPartition, source SHA256 4cfbbd35c5483aee2abf865ac9f6f0bfd3543152843d0d14a2a47a2cd8845313.
section

/-! Credit @eetswa7 (AI-assisted). Exact ray-label partition of actual
cap energy and direct rich-match double counting from per-endpoint
secant direction or centre counts. -/
namespace Green68LowRich_RankThreeQuarterPartition
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_RankThreeDenseMatched Green68LowRich_DirectRichAverage
open scoped Classical

variable {F V:Type*}[Field F][Fintype F][AddCommGroup V][Module F V]

set_option maxHeartbeats 4000000 in
private noncomputable def nz (A:Finset (X F))(L:AV F→ₗ[F] V):Finset (X F):=A.filter fun x=>proj L x≠0

set_option maxHeartbeats 4000000 in
theorem nz_label_card (A:Finset (X F))(L:AV F→ₗ[F] V)(x:X F)(hx:proj L x≠0):
    ((nz A L).filter fun y=>label L y=label L x).card=rayWeight A L x:=by
  classical
  rw [rayWeight_label A L x hx]
  congr 1
  ext y
  simp only [nz,mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,label_nonzero L x y hx h.2⟩,h.2⟩⟩

set_option maxHeartbeats 4000000 in
theorem ray_energy_partition (A:Finset (X F))(L:AV F→ₗ[F] V):
    rayEnergy A L=∑ d∈(nz A L).image (label L),((nz A L).filter fun x=>label L x=d).card^2:=by
  classical
  let B:=nz A L
  let J:=B.image (label L)
  have hB:∑x∈B,rayWeight A L x=∑x∈A,rayWeight A L x:=by
    rw [show B=A.filter (fun x=>proj L x≠0) from rfl,sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases h:proj L x=0 <;> simp [rayWeight,h]
  have hmap:∀ x∈B,label L x∈J:=fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩
  have hsum:=sum_fiberwise_of_maps_to hmap (fun x=>rayWeight A L x)
  unfold rayEnergy
  rw [←hB,←hsum]
  apply sum_congr rfl
  intro d hd
  calc
    _=∑ _x∈B.filter (fun x=>label L x=d),(B.filter fun x=>label L x=d).card:=by
      apply sum_congr rfl
      intro x hx
      have hxB:x∈B:=(mem_filter.mp hx).1
      have hx0:proj L x≠0:=(mem_filter.mp hxB).2
      rw [←nz_label_card A L x hx0]
      rw [(mem_filter.mp hx).2]
    _=_:=by simp [pow_two,B]

set_option maxHeartbeats 4000000 in
theorem label_mass_from_rows {X I C:Type*}(k:ℕ)(A:Finset X)(D:X→ I)
    (S:Finset C)(M:C→ Finset X)(Z:X→ Finset C)
    (hZ:∀x∈A,Z x⊆S)(hM:∀x∈A,∀ c∈Z x,x∈M c)
    (hrow:∀x∈A,k*((A.filter fun y=>D y=D x).card-2)≤(Z x).card):
    ∀ d∈A.image D,k*(A.filter fun x=>D x=d).card*((A.filter fun x=>D x=d).card-2)≤
      ∑ c∈S,((M c).filter fun x=>D x=d).card:=by
  classical
  intro d hd
  let B:=A.filter fun x=>D x=d
  have hB:B⊆A:=filter_subset _ _
  have hsum:∑x∈B,(Z x).card=∑c∈S,(B.filter fun x=>c∈Z x).card:=by
    have he (c:C):(B.filter fun x=>c∈Z x).card=∑x∈B,if c∈Z x then (1:ℕ) else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hm:S.filter (fun c=>c∈Z x)=Z x:=by
      ext c
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hZ x (hB hx) h,h⟩⟩
    rw [hm]
    norm_cast
  have hsumlow:k*B.card*(B.card-2)≤∑x∈B,(Z x).card:=by
    calc
      _=∑_x∈B,k*(B.card-2):=by simp;ring
      _≤ _:=by
        apply sum_le_sum
        intro x hx
        have hh:=hrow x (hB hx)
        rw [(mem_filter.mp hx).2] at hh
        exact hh
  change k*B.card*(B.card-2)≤ _
  rw [hsum] at hsumlow
  exact hsumlow.trans (sum_le_sum fun c hc=>card_le_card (by
    intro x hx
    obtain ⟨hxB,hxc⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨hM x (hB hxB) c hxc,(mem_filter.mp hxB).2⟩))

end Green68LowRich_RankThreeQuarterPartition

end

-- Exact helper Green68LowRich_RankThreeQuarterParallel, source SHA256 ea66618297488689ea21271985d84d94fa2fcd1d93fa8098844c567e9eb4886b.
section
/-! Credit @eetswa7 (AI-assisted). Direct rich-direction selection for
constant-containing rank-three affine chart. -/
namespace Green68LowRich_RankThreeQuarterParallel
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeFibreEnergy Green68LowRich_SignedProjectionMoment
open Green68LowRich_RankThreeRadialEnergyExterior Green68LowRich_RankThreeParallelEnergy
open Green68LowRich_RankThreeDenseMatched Green68LowRich_RankThreeDenseParallel
open Green68LowRich_RankThreeQuarterPartition Green68LowRich_DirectRichAverage
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
set_option maxHeartbeats 4000000 in
theorem parallel_rich_energy (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))(cap:IsCap A)
    (hW:Module.finrank F W=3)(hconst:LinearMap.fst F F (X F)∈W)(hq:2≤ Fintype.card F):
    ∃ v:X F, ∃ M:Finset (X F),
      v≠0 ∧ Green68LowRich_RankThreeRadialChart.spatial W v=0 ∧ M⊆A ∧
      (∀x∈M,∃ y∈M,y≠x∧y-x∈span F ({v}:Set (X F))∧evalOn W (liftP y)=evalOn W (liftP x)) ∧
      (∀x∈M,Fintype.card F≤32*(M.filter fun y=>label (evalOn W) y=label (evalOn W) x).card) ∧
      5*rayEnergy A (evalOn W)≤(Fintype.card F+11)*A.card+5*(Fintype.card F+1)*M.card:=by
  classical
  let K:=LinearMap.ker (evalOn W)
  letI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite _
  let f:W:=⟨LinearMap.fst F F (X F),hconst⟩
  have hK (z:K):z.val.1=0:=by
    have hz:evalOn W z.val=0:=LinearMap.mem_ker.mp z.property
    exact congrArg (fun g:Module.Dual F W=>g f) hz
  let C:Finset (X F):=(univ:Finset K).image (fun z=>z.val.2)
  let R:=C.erase 0
  have hC0:0∈C:=mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have hCcard:C.card=Fintype.card F^2:=by
    have hi:Function.Injective (fun z:K=>z.val.2):=by
      intro z w h
      apply Subtype.ext
      exact Prod.ext ((hK z).trans (hK w).symm) h
    obtain ⟨hk,_⟩:=rank_evalOn_general W 3 hW
    rw [show C=(univ:Finset K).image (fun z=>z.val.2) from rfl,card_image_of_injective _ hi,card_univ,
      Module.card_eq_pow_finrank (K:=F)]
    exact congrArg (fun k:ℕ=>(Fintype.card F)^k) hk
  have hRcard:R.card=Fintype.card F^2-1:=by
    rw [show R=C.erase 0 from rfl,card_erase_of_mem hC0,hCcard]
  have hR0:R.Nonempty:=by
    apply card_pos.mp
    rw [hRcard]
    have hp:2^2≤ Fintype.card F^2:=Nat.pow_le_pow_left hq 2
    omega
  have hR (x:X F):dirSet W A x⊆R:=by
    intro d hd
    have hn:=dirSet_nonzero W A x d hd
    obtain ⟨z,hz,rfl⟩ : ∃ z∈(((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)),z.2•(z.1-x)=d:=by
      simpa only [dirSet,mem_image] using hd
    have hz':evalOn W (liftP z.1)=evalOn W (liftP x):=
      (mem_filter.mp (mem_erase.mp (mem_product.mp hz).1).2).2
    let w:K:=⟨z.2•(liftP z.1-liftP x),by
      apply LinearMap.mem_ker.mpr
      rw [map_smul,map_sub,hz',sub_self,smul_zero]⟩
    have hw:w.val.2=z.2•(z.1-x):=rfl
    simp only [R,mem_erase]
    refine ⟨hn,?_⟩
    simp only [C,mem_image,mem_univ,true_and]
    exact ⟨w,hw⟩
  let M (v:X F):Finset (X F):=A.filter fun x=>v∈dirSet W A x

  let D:=label (evalOn W)
  let q:=Fintype.card F
  let k:=q-1
  have hk:0<k:=by dsimp [k,q];omega
  have hA0:nz A (evalOn W)=A:=by
    ext x
    simp only [nz,mem_filter]
    refine ⟨fun h=>h.1,fun h=>⟨h,?_⟩⟩
    intro hz
    have hh:evalOn W (liftP x) f=1:=rfl
    have hz':evalOn W (liftP x)=0:=hz
    rw [hz',LinearMap.zero_apply] at hh
    exact zero_ne_one hh
  have hrow (x:X F)(hx:x∈A):k*((A.filter fun y=>D y=D x).card-2)≤(dirSet W A x).card:=by
    have hx0:proj (evalOn W) x≠0:=by
      intro hz
      have hh:evalOn W (liftP x) f=1:=rfl
      have hz':evalOn W (liftP x)=0:=hz
      rw [hz',LinearMap.zero_apply] at hh
      exact zero_ne_one hh
    have he:(A.filter fun y=>D y=D x).card=(equalFibre W A x).card:=by
      rw [←constant_ray_eq W hconst A x,rayWeight_label A (evalOn W) x hx0]
    rw [he,dirSet_card W A cap x hx]
    change (Fintype.card F-1)*((equalFibre W A x).card-2)≤((equalFibre W A x).card-1)*(Fintype.card F-1)
    rw [mul_comm (Fintype.card F-1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hMass:=label_mass_from_rows k A D R M (dirSet W A) (fun x hx=>hR x)
    (fun x hx v hv=>mem_filter.mpr ⟨hx,hv⟩) hrow
  have hRC:R.card≤ k*(q+1):=by
    rw [hRcard]
    dsimp [k,q]
    rw [Nat.sub_mul]
    have hh:Fintype.card F*(Fintype.card F+1)=Fintype.card F^2+Fintype.card F:=by ring
    rw [hh,one_mul]
    omega
  obtain ⟨v,hv,havg⟩:=direct_rich_average q k hk A D R hR0 hRC M (fun v hv=>filter_subset _ _) hMass
  let U:=rich q (M v) D
  have he:rayEnergy A (evalOn W)=∑ d∈A.image D,(A.filter fun y=>D y=d).card^2:=by
    rw [ray_energy_partition,hA0]
  have hUeq:U=richLabels q (M v) D:=by ext x;simp only [U,rich,richLabels,mem_filter]
  rw [←hUeq] at havg
  have havg':5*rayEnergy A (evalOn W)≤(q+11)*A.card+5*(q+1)*U.card:=by
    rw [he]
    convert havg using 1
    congr 1
  have hUsub:U⊆M v:=filter_subset _ _
  have hv0:v≠0:=(mem_erase.mp hv).1
  have hMsub:M v⊆A:=filter_subset _ _
  have hvK:Green68LowRich_RankThreeRadialChart.spatial W v=0:=by
    have he:v∈C:=(mem_erase.mp hv).2
    obtain ⟨z,hz,hzv⟩ : ∃ z∈(univ:Finset K), z.val.2=v:=by simpa only [C,mem_image] using he
    have hz0:evalOn W z.val=0:=LinearMap.mem_ker.mp z.property
    have he2:z.val=(0,v):=Prod.ext (hK z) hzv
    rw [he2] at hz0
    exact hz0
  refine ⟨v,U,hv0,hvK,hUsub.trans hMsub,?_,?_,havg'⟩
  · intro x hx
    have hxA:x∈A:=(mem_filter.mp (hUsub hx)).1
    have hd:v∈dirSet W A x:=(mem_filter.mp (hUsub hx)).2
    obtain ⟨z,hz,hzv⟩ : ∃ z∈(((equalFibre W A x).erase x).product ((univ:Finset F).erase 0)),z.2•(z.1-x)=v:=by
      simpa only [dirSet,mem_image] using hd
    have hz1:=mem_erase.mp (mem_product.mp hz).1
    have hz2:=mem_erase.mp (mem_product.mp hz).2
    have hzA:z.1∈A:=(mem_filter.mp hz1.2).1
    have hze:= (mem_filter.mp hz1.2).2
    have hrev:v∈dirSet W A z.1:=by
      simp only [dirSet,mem_image]
      refine ⟨(x,-z.2),mem_product.mpr ⟨?_,mem_erase.mpr ⟨neg_ne_zero.mpr hz2.1,mem_univ _⟩⟩,?_⟩
      · exact mem_erase.mpr ⟨hz1.1.symm,mem_filter.mpr ⟨hxA,hze.symm⟩⟩
      · change (-z.2)•(x-z.1)=v
        rw [←hzv]
        module
    have he:z.1-x∈span F ({v}:Set (X F)):=by
      refine mem_span_singleton.mpr ⟨z.2⁻¹,?_⟩
      rw [←hzv,smul_smul,inv_mul_cancel₀ hz2.1,one_smul]
    have hlabel:D z.1=D x:=by simp [D,label,proj,hze]
    exact ⟨z.1,rich_closed q (M v) D x z.1 hx (mem_filter.mpr ⟨hzA,hrev⟩) hlabel,hz1.1,he,hze⟩
  · intro x hx
    exact rich_fibre q (M v) D x hx


section Energy
variable {V:Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]
open Green68LowRich_SignedProjectionKernel Green68LowRich_SignedGroupedMoment Green68LowRich_RankThreeFibreConcentration
set_option maxHeartbeats 4000000 in
theorem quarter_rank3_ray_energy (A:Finset (X F)) (cap:IsCap A) (L:AV F→ₗ[F] V)
    (hd:Module.finrank F V=3) (hk:Module.finrank F (LinearMap.ker L)≤2)
    (t:ℚ) (ht:0<t) (hq:24≤ Fintype.card F)
    (hscale:2*(A.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hhigh:(Fintype.card F:ℚ)*((Fintype.card F:ℚ)-1)*(A.card:ℚ)≤4*t^2)
    (G:Finset (Module.Dual F V)) (hG:G⊆univ.erase 0)
    (hhalf:(Fintype.card F:ℚ)^3-1≤2*(G.card:ℚ)) (hpos:∀f∈G,t≤ score A (proj L) f):
    5*(Fintype.card F:ℚ)*(A.card:ℚ)/24-4*(Fintype.card F:ℚ)≤(rayEnergy A L:ℚ):=by
  classical
  let q:ℚ:=Fintype.card F
  let n:ℚ:=A.card
  let R:ℚ:=rayEnergy A L
  let z:ℚ:=(Green68LowRich_SignedGroupedMoment.zeroFibre A (proj L)).card
  have hq':24≤ q:=by dsimp [q];exact_mod_cast hq
  have hz:z≤2:=by dsimp [z];exact_mod_cast (zero_bound A cap L hk)
  have hz0:0≤ z:=by dsimp [z];positivity
  have hq0:0<q-1:=by linarith
  have h:=half_band_fibre_budget A L hd t ht hq hscale G hG hhalf hpos
  change 5*t^2≤6*(q-1)*(R+(q-1)*z^2) at h
  have hZ:z^2≤4:=by nlinarith only [mul_nonneg hz0 (show 0≤2-z by linarith)]
  have h1:=mul_le_mul_of_nonneg_left hZ (show 0≤(q-1)^2 by positivity)
  have hhigh':q*(q-1)*n≤4*t^2:=hhigh
  have hR:5*q*(q-1)*n/24≤(q-1)*(R+4*(q-1)):=by nlinarith only [h,h1,hhigh']
  apply le_of_mul_le_mul_left _ hq0
  nlinarith only [hR,show 0≤ q-1 by linarith]

set_option maxHeartbeats 4000000 in
theorem canonical_quarter_energy (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:24≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ)):
    5*(p:ℚ)*(A.card:ℚ)/24-4*(p:ℚ)≤(rayEnergy A (evalOn W):ℚ):=by
  classical
  let U:=Rsub p A t W
  have hU:∀h∈U,affineToDual h∈W:=fun h hh=>(mem_filter.mp hh).2
  have hUR:U⊆R p A t:=filter_subset _ _
  obtain ⟨hker,hdim⟩:=rank_evalOn_general W 3 hW
  letI : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) W) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Fintype.ofFinite _
  let G:Finset (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)):=U.attach.image (bandForm W U hU)
  have hGc:G.card=U.card:=by
    rw [show G=U.attach.image (bandForm W U hU) from rfl,card_image_of_injective _ (bandForm_injective W U hU),card_attach]
  have hpos:∀ f∈G,(t:ℚ)≤ Green68LowRich_SignedGroupedMoment.score A (proj (evalOn W)) f:=by
    intro f hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hf
    have hR:a.val∈R p A t:=hUR a.property
    have hh:t≤ D p A a.val:=(mem_filter.mp hR).2.1
    have hsum:Green68LowRich_SignedGroupedMoment.score A (proj (evalOn W)) (bandForm W U hU a)=(D p A a.val:ℚ):=by
      unfold Green68LowRich_SignedGroupedMoment.score
      have he (x:Fin 4→ ZMod p):Green68LowRich_SignedProjectionKernel.formScore (bandForm W U hU a)
          (proj (evalOn W) x)=formScore (affineToDual a.val) (liftP x):=by
        unfold formScore proj
        rw [bandForm_eval]
      simp_rw [he,eval_at_lift,affineScore_cast]
      simp [D]
    rw [hsum]
    exact_mod_cast hh
  have hGsub:G⊆univ.erase 0:=by
    intro f hf
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have h:=hpos f hf
    rw [he,Green68LowRich_SignedGroupedMoment.score_zero,ZMod.card] at h
    have hn0:0≤(A.card:ℚ):=by positivity
    have hp1:1≤(p:ℚ):=by exact_mod_cast (Fact.out:p.Prime).one_le
    have ht0:0<(t:ℚ):=by exact_mod_cast ht
    have hbad:((1:ℚ)-p)*(A.card:ℚ)≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0
    linarith
  have hh:(Fintype.card (ZMod p):ℚ)^3-1≤2*(G.card:ℚ):=by rw [ZMod.card,hGc];exact hhalf
  have hp':24≤ Fintype.card (ZMod p):=by simpa [ZMod.card] using hp
  have hn':2*Fintype.card (ZMod p)^2≤ A.card:=by simpa [ZMod.card] using hn
  have hscale':2*(A.card:ℚ)≤(Fintype.card (ZMod p):ℚ)*(t:ℚ):=by simpa [ZMod.card] using hscale
  have hhigh':(Fintype.card (ZMod p):ℚ)*((Fintype.card (ZMod p):ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2:=by simpa [ZMod.card] using hhigh
  have hE:=quarter_rank3_ray_energy A cap (evalOn W) hdim (by omega) (t:ℚ) (by exact_mod_cast ht) hp' hscale' hhigh' G (by intro f hf; simpa only [mem_erase] using hGsub hf) hh hpos
  simpa [ZMod.card] using hE

end Energy

set_option maxHeartbeats 4000000 in
theorem quarter_rich_parallel (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:1024≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ))
    (hconst:LinearMap.fst (ZMod p) (ZMod p) (X (ZMod p))∈W):
    ∃ v:X (ZMod p), ∃ U:Finset (X (ZMod p)),
      v≠0 ∧ Green68LowRich_RankThreeRadialChart.spatial W v=0 ∧ U⊆A ∧
      A.card≤256*U.card ∧
      (∀ x∈U,p≤32*(U.filter fun y=>label (evalOn W) y=label (evalOn W) x).card) ∧
      (∀x∈U,∃ y∈U,y≠x∧y-x∈span (ZMod p) ({v}:Set (X (ZMod p)))∧evalOn W (liftP y)=evalOn W (liftP x)):=by
  classical
  have hlo:=canonical_quarter_energy p A cap (by omega) hn t ht hscale hhigh W hW hhalf
  obtain ⟨v,U,hv,hvK,hsub,hpair,hRich,hup⟩:=parallel_rich_energy W A cap hW hconst (by simpa only [ZMod.card] using (show 2≤ p by omega))
  rw [ZMod.card] at hup
  have hRich':∀x∈U,p≤32*(U.filter fun y=>label (evalOn W) y=label (evalOn W) x).card:=by
    simpa only [ZMod.card] using hRich
  have hup':5*(rayEnergy A (evalOn W):ℚ)≤((p:ℚ)+11)*(A.card:ℚ)+5*((p:ℚ)+1)*(U.card:ℚ):=by exact_mod_cast hup
  have hp':1024≤(p:ℚ):=by exact_mod_cast hp
  have hn':2*(p:ℚ)^2≤(A.card:ℚ):=by exact_mod_cast hn
  have hn0:0≤(A.card:ℚ):=by positivity
  have hpn:20*(p:ℚ)≤(A.card:ℚ):=by nlinarith [sq_nonneg ((p:ℚ)-1)]
  have hdelta:0≤((p:ℚ)-1024)*(A.card:ℚ):=mul_nonneg (by linarith) hn0
  have hmain:((p:ℚ)+1)*(A.card:ℚ)/256≤((p:ℚ)+1)*(U.card:ℚ):=by
    nlinarith only [hlo,hup',hpn,hdelta,hn0]
  have hmass:A.card≤256*U.card:=by
    by_contra! h
    have hh:256*(U.card:ℚ)<(A.card:ℚ):=by exact_mod_cast h
    have he:=mul_lt_mul_of_pos_left hh (show 0<(p:ℚ)+1 by linarith)
    linarith
  exact ⟨v,U,hv,hvK,hsub,hmass,hRich',hpair⟩

end Green68LowRich_RankThreeQuarterParallel

end

-- Exact helper Green68LowRich_RankThreeQuarterRadial, source SHA256 dc150a007b996de325be6736560b334e2bec4b79a7a86c89419be2856d8f1b42.
section
/-! Credit @eetswa7 (AI-assisted). Direct rich-centre averaging for
nonconstant native chart. Select rich matched ray fibres at the centre
itself rather than imposing dense-ray cut before matching. -/
namespace Green68LowRich_RankThreeQuarterRadial
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_SignedProjectionMoment Green68LowRich_RankThreeFibreEnergy
open Green68LowRich_RankThreeRadialChart Green68LowRich_RankThreeRadialNative
open Green68LowRich_RadialSecantProjection Green68LowRich_RadialSecantMass
open Green68LowRich_SparseFibreCollision Green68LowRich_SharedSourceSecantOverlap
open Green68LowRich_RankThreeDenseMatched Green68LowRich_RankThreeDenseParallel Green68LowRich_RankThreeDenseRadial
open Green68LowRich_RankThreeQuarterPartition Green68LowRich_DirectRichAverage Green68LowRich_RankThreeQuarterParallel
open Green68LowRich_ExteriorParallelChart Green68LowRich_ExteriorParallelMass Green68LowRich_RankThreeParallelDoubleCap
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]

set_option maxHeartbeats 4000000 in
theorem radial_quarter_rich (W:Submodule F (Module.Dual F (AV F))) (A:Finset (X F))
    (cap:IsCap A) (hW:Module.finrank F W=3)
    (hconst:LinearMap.fst F F (X F)∉W)
    (hq:1024≤ Fintype.card F)(hn:2*Fintype.card F^2≤ A.card)
    (hE:5*(Fintype.card F:ℚ)*(A.card:ℚ)/24-4*(Fintype.card F:ℚ)≤(rayEnergy A (evalOn W):ℚ)):
    ∃ a v c:X F, ∃ U:Finset (X F),
      v≠0 ∧ evalOn W (liftP a)=0 ∧ spatial W c=0 ∧
      LinearMap.ker (spatial W)=span F ({v}:Set (X F)) ∧
      U⊆lowRichTranslate (lowRichTranslate A a) c ∧ Cap (F:=F) U ∧ A.card≤256*U.card ∧
      (∀ x∈U,spatial W x≠0 ∧ Fintype.card F≤32*(U.filter fun y=>spatialLabel W y=spatialLabel W x).card) ∧
      (∀x∈U,∃ y∈U,∃ r:F,r≠0∧r≠1∧y≠x∧y=r•x∧spatialLabel W y=spatialLabel W x):=by
  classical
  let B:=nz A (evalOn W)
  have hBA:B⊆A:=filter_subset _ _
  have capB:Cap (F:=F) B:=cap_subset hBA cap
  obtain ⟨a,v,hv,ha,hker,htrans⟩:=radial_chart W hW hconst
  let d (x:X F):Module.Dual F W:=evalOn W (liftP x)
  have hchoose:∀ x:X F,∃g:Module.Dual F (Module.Dual F W),d x≠0→ g (d x)=1:=by
    intro x
    by_cases hd:d x=0
    · exact ⟨0,fun h=>False.elim (h hd)⟩
    · obtain ⟨g,hg⟩:=Module.Projective.exists_dual_eq_one F hd
      exact ⟨g,fun _=>hg⟩
  choose g hg using hchoose
  let L (x:X F):X F→ₗ[F] F:=(g x).comp (spatial W)
  let S (x:X F):Finset (X F):=lowRichTranslate (fibre W B (d x)) a
  let C (x:X F):Finset (X F):=if d x=0 then ∅ else centres (S x) (L x) (x-a)
  let R:=radical (F:=F) v
  have hsub (x:X F):S x⊆lowRichTranslate B a:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,rfl⟩
  have hP (x:X F)(hd:d x≠0):∀ y∈S x,spatial W y=L x y•d x:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    have hzm:evalOn W (liftP z)∈span F ({d x}:Set (Module.Dual F W)):=(mem_filter.mp hz).2.2
    obtain ⟨t,ht⟩:=mem_span_singleton.mp hzm
    have hsp:spatial W (z-a)=t•d x:=by rw [←htrans z,ht]
    have hL:L x (z-a)=t:=by
      change g x (spatial W (z-a))=t
      rw [hsp,map_smul,hg x hd,smul_eq_mul,mul_one]
    rw [hL,hsp]
  have hS (x:X F)(hd:d x≠0):∀ y∈S x,L x y≠0:=by
    intro y hy h0
    have hp:=hP x hd y hy
    rw [h0,zero_smul] at hp
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
    rw [←htrans z] at hp
    exact (mem_filter.mp hz).2.1 hp
  have hxa (x:X F)(hx:x∈B)(hd:d x≠0):x-a∈S x:=by
    apply mem_image.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,hd,?_⟩,rfl⟩
    exact mem_span_singleton_self (d x)
  have hcap (x:X F):Cap (F:=F) (S x):=cap_subset (hsub x) (translate_cap B a capB)
  have hs (x:X F)(hd:d x≠0)(y:X F)(hy:y∈S x):
      ((S x).filter fun b=>L x b=L x y).card≤2:=by
    have hle:((S x).filter fun b=>L x b=L x y)⊆(S x).filter (fun b=>b-y∈span F ({v}:Set (X F))):=by
      intro b hb
      obtain ⟨hb,hbe⟩:=mem_filter.mp hb
      apply mem_filter.mpr
      refine ⟨hb,?_⟩
      rw [←hker,LinearMap.mem_ker,map_sub,hP x hd b hb,hP x hd y hy,hbe,sub_self]
    exact (card_le_card hle).trans (line_cap_card (S x) (hcap x) y v hv)
  have hC (x:X F)(hx:x∈B):C x⊆R:=by
    by_cases hd:d x=0
    · simp [C,hd]
    · intro c hc
      have hc':c∈centres (S x) (L x) (x-a):=by simpa [C,hd] using hc
      obtain ⟨b,hb,rfl⟩ : ∃ b∈cross (S x) (L x) (x-a), centre (L x) (x-a) b=c := by
        simpa only [centres,mem_image] using hc'
      have hb':b∈S x ∧ L x b≠L x (x-a):=mem_filter.mp hb
      have hz:spatial W (centre (L x) (x-a) b)=0:=by
        have e: L x (centre (L x) (x-a) b)=0:=centre_zero (L x) (x-a) b hb'.2
        unfold centre interp at e ⊢
        simp only [map_smul,map_add] at e
        simp only [map_smul,map_add,hP x hd (x-a) (hxa x hx hd),hP x hd b hb'.1,smul_smul]
        rw [←add_smul]
        simp only [smul_eq_mul] at e
        rw [e]
        exact zero_smul _ _
      have hk:centre (L x) (x-a) b∈LinearMap.ker (spatial W):=LinearMap.mem_ker.mpr hz
      rw [hker] at hk
      obtain ⟨t,ht⟩:=mem_span_singleton.mp hk
      simp only [R,radical,mem_image,mem_univ,true_and]
      exact ⟨t,ht⟩

  let D:=label (evalOn W)
  let q:=Fintype.card F
  let M (c:X F):Finset (X F):=B.filter fun x=>c∈C x
  have hrow (x:X F)(hx:x∈B):1*((B.filter fun y=>D y=D x).card-2)≤(C x).card:=by
    have hd:d x≠0:=(mem_filter.mp hx).2
    have hh:=centre_card_lower (S x) (hcap x) (L x) (hS x hd) (x-a) (hxa x hx hd)
      (hs x hd (x-a) (hxa x hx hd))
    have he:(S x).card=(B.filter fun y=>D y=D x).card:=by
      rw [show S x=lowRichTranslate (fibre W B (d x)) a from rfl,translate_card]
      have hw:rayWeight B (evalOn W) x=(fibre W B (d x)).card:=by
        unfold rayWeight proj
        rw [if_neg hd]
        rfl
      rw [←hw,rayWeight_label B (evalOn W) x hd]
    rw [he] at hh
    simp only [one_mul,C,if_neg hd]
    omega
  have hR0:R.Nonempty:=by
    refine ⟨0,?_⟩
    simp only [R,radical,mem_image,mem_univ,true_and]
    exact ⟨0,zero_smul _ _⟩
  have hRC:R.card≤1*(q+1):=by rw [show R=radical (F:=F) v from rfl,radical_card v hv];omega
  have hMass:=label_mass_from_rows 1 B D R M C hC (fun x hx c hc=>mem_filter.mpr ⟨hx,hc⟩) hrow
  obtain ⟨c,hc,havg⟩:=direct_rich_average q 1 (by decide) B D R hR0 hRC M (fun c hc=>filter_subset _ _) hMass
  let U0:=rich q (M c) D
  have hUeq:U0=richLabels q (M c) D:=by ext x;simp only [U0,rich,richLabels,mem_filter]
  rw [←hUeq] at havg
  have he:rayEnergy A (evalOn W)=∑ d∈B.image D,(B.filter fun y=>D y=d).card^2:=ray_energy_partition A (evalOn W)
  have havg':5*rayEnergy A (evalOn W)≤(q+11)*B.card+5*(q+1)*U0.card:=by
    rw [he]
    convert havg using 1
    congr 1
  have hBcard:=card_le_card hBA
  have hup:5*rayEnergy A (evalOn W)≤(q+11)*A.card+5*(q+1)*U0.card:=havg'.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hBcard) _)
  have hup':5*(rayEnergy A (evalOn W):ℚ)≤((q:ℚ)+11)*(A.card:ℚ)+5*((q:ℚ)+1)*(U0.card:ℚ):=by exact_mod_cast hup
  have hq':1024≤(q:ℚ):=by exact_mod_cast hq
  have hn':2*(q:ℚ)^2≤(A.card:ℚ):=by exact_mod_cast hn
  have hn0:0≤(A.card:ℚ):=by positivity
  have hpn:20*(q:ℚ)≤(A.card:ℚ):=by nlinarith [sq_nonneg ((q:ℚ)-1)]
  have hdelta:0≤((q:ℚ)-1024)*(A.card:ℚ):=mul_nonneg (by linarith) hn0
  have hmain:((q:ℚ)+1)*(A.card:ℚ)/256≤((q:ℚ)+1)*(U0.card:ℚ):=by
    change 5*(q:ℚ)*(A.card:ℚ)/24-4*(q:ℚ)≤(rayEnergy A (evalOn W):ℚ) at hE
    nlinarith only [hE,hup',hpn,hdelta,hn0]
  have hmass:A.card≤256*U0.card:=by
    by_contra! h
    have hh:256*(U0.card:ℚ)<(A.card:ℚ):=by exact_mod_cast h
    have ee:=mul_lt_mul_of_pos_left hh (show 0<(q:ℚ)+1 by linarith)
    linarith
  have hU0sub:U0⊆M c:=filter_subset _ _
  have hMsub:M c⊆B:=filter_subset _ _
  have hU0B:U0⊆B:=hU0sub.trans hMsub
  have hU0pos:0<U0.card:=by
    have hq2:2≤ Fintype.card F:=by omega
    have hn2:2^2≤ Fintype.card F^2:=Nat.pow_le_pow_left hq2 2
    omega
  have hcext:c∉lowRichTranslate B a:=by
    intro hcA
    obtain ⟨x,hx⟩:=card_pos.mp hU0pos
    have hxB:x∈B:=hU0B hx
    have hd:d x≠0:=(mem_filter.mp hxB).2
    have hxc:c∈C x:=(mem_filter.mp (hU0sub hx)).2
    have hc':c∈centres (S x) (L x) (x-a):=by simpa [C,hd] using hxc
    obtain ⟨b,hb,hbc⟩ : ∃ b∈cross (S x) (L x) (x-a), centre (L x) (x-a) b=c := by
      simpa only [centres,mem_image] using hc'
    obtain ⟨hbS,hbL⟩:=mem_filter.mp hb
    have hxb:x-a≠b:=fun he=>hbL (congrArg (L x) he.symm)
    have ht:=ratio_ne (L x) (x-a) b (hS x hd (x-a) (hxa x hxB hd)) (hS x hd b hbS) hbL
    have hbad:centre (L x) (x-a) b∈lowRichTranslate B a:=hbc.symm ▸ hcA
    exact translate_cap B a capB (x-a) (hsub x (hxa x hxB hd)) b (hsub x hbS) hxb _ ht.1 ht.2 hbad
  have hck:spatial W c=0:=by
    obtain ⟨r,hr⟩ : ∃ r:F,r•v=c:=by simpa only [R,radical,mem_image,mem_univ,true_and] using hc
    have hh:c∈LinearMap.ker (spatial W):=by rw [hker];exact mem_span_singleton.mpr ⟨r,hr⟩
    exact LinearMap.mem_ker.mp hh
  let E:=lowRichTranslate (lowRichTranslate B a) c
  let Q:=paired (F:=F) E
  let U:=Q.filter fun x=>spatialLabel W x∈U0.image D
  have hQE:Q⊆E:=by intro x hx;exact (show x∈E ∧ _ by simpa only [Q,paired,mem_filter] using hx).1
  have hUQ:U⊆Q:=filter_subset _ _
  have hl (x:X F):spatialLabel W (x-a-c)=D x:=by
    unfold spatialLabel D label proj
    rw [map_sub,hck,sub_zero,←translated_eval W a x ha]
  have hshift:lowRichTranslate (lowRichTranslate U0 a) c⊆U:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩ : ∃ z∈lowRichTranslate U0 a,z-c=y:=by simpa only [lowRichTranslate,mem_image] using hy
    obtain ⟨x,hx,rfl⟩ : ∃ x∈U0,x-a=z:=by simpa only [lowRichTranslate,mem_image] using hz
    have hxB:x∈B:=hU0B hx
    have hd:d x≠0:=(mem_filter.mp hxB).2
    have hxc:c∈C x:=(mem_filter.mp (hU0sub hx)).2
    have hc':c∈centres (S x) (L x) (x-a):=by simpa [C,hd] using hxc
    have hpair:x-a-c∈Q:=paired_from_radial W B a c x (L x) hxB hcext hc'
    apply mem_filter.mpr
    refine ⟨hpair,?_⟩
    rw [hl]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  have hUcard:U0.card≤ U.card:=by simpa only [translate_card] using card_le_card hshift
  have hEsub:E⊆lowRichTranslate (lowRichTranslate A a) c:=by
    intro x hx
    obtain ⟨y,hy,rfl⟩ : ∃ y∈lowRichTranslate B a,y-c=x:=by simpa only [E,lowRichTranslate,mem_image] using hx
    obtain ⟨z,hz,rfl⟩ : ∃ z∈B,z-a=y:=by simpa only [lowRichTranslate,mem_image] using hy
    simp only [lowRichTranslate,mem_image]
    exact ⟨z-a,⟨z,hBA hz,rfl⟩,rfl⟩
  have hEcap:Cap (F:=F) E:=translate_cap (lowRichTranslate B a) c (translate_cap B a capB)
  refine ⟨a,v,c,U,hv,ha,hck,hker,hUQ.trans (hQE.trans hEsub),
    cap_subset (hUQ.trans hQE) hEcap,by omega,?_,?_⟩
  · intro x hx
    have hxE:=hQE (hUQ hx)
    have hnx:spatial W x≠0:=by
      obtain ⟨y,hy,rfl⟩ : ∃ y∈lowRichTranslate B a,y-c=x:=by simpa only [E,lowRichTranslate,mem_image] using hxE
      obtain ⟨z,hz,rfl⟩ : ∃ z∈B,z-a=y:=by simpa only [lowRichTranslate,mem_image] using hy
      rw [map_sub,hck,sub_zero,←translated_eval W a z ha]
      exact (mem_filter.mp hz).2
    obtain ⟨z,hz,hlabel⟩:=mem_image.mp (mem_filter.mp hx).2
    have hcard:=translated_rich_label W U0 a c ha hck z hz
    have hcard':q≤32*((lowRichTranslate (lowRichTranslate U0 a) c).filter fun y=>spatialLabel W y=spatialLabel W x).card:=by
      rw [←hlabel,←hl z,hcard]
      exact rich_fibre q (M c) D z hz
    have hle:((lowRichTranslate (lowRichTranslate U0 a) c).filter fun y=>spatialLabel W y=spatialLabel W x).card≤
        (U.filter fun y=>spatialLabel W y=spatialLabel W x).card:=by
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨hshift (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    exact ⟨hnx,hcard'.trans (Nat.mul_le_mul_left 32 hle)⟩
  · intro x hx
    have hpairs:x∈paired (F:=F) Q:=paired_closed E (hUQ hx)
    obtain ⟨hxQ,y,hy,r,hr0,hr1,hxy,he⟩ : x∈Q∧∃ y∈Q,∃ r:F,r≠0∧r≠1∧x≠y∧y=r•x:=by
      simpa only [paired,mem_filter] using hpairs
    have hlabel:spatialLabel W y=spatialLabel W x:=by
      unfold spatialLabel
      rw [he,map_smul,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr0)]
    have hyU:y∈U:=mem_filter.mpr ⟨hy,by rw [hlabel];exact (mem_filter.mp hx).2⟩
    exact ⟨y,hyU,r,hr0,hr1,hxy.symm,he,hlabel⟩

end Green68LowRich_RankThreeQuarterRadial

end

-- Exact helper Green68LowRich_RankThreeQuarterUnified, source SHA256 8b43b65546ffe6b983fad8f998afccead960e91316def4ece71bc4d3f95f3b1a.
section
/-! Credit @eetswa7 (AI-assisted). Direct rich averaging lowers the
canonical rank-three threshold to t²≥ p(p−1)n/4 while preserving exactly
the same rich double-fibre cap model (n≤512|U|). -/
namespace Green68LowRich_RankThreeQuarterUnified
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_RankThreeQuarterParallel Green68LowRich_RankThreeQuarterRadial
open Green68LowRich_RankThreeUnifiedRich Green68LowRich_RankThreeRichChart
open Green68LowRich_RankThreeDenseRadial Green68LowRich_RankThreeRadialChart
open Green68LowRich_SparseFibreCollision Green68LowRich_RadialSecantProjection
open Green68LowRich_ExteriorParallelChart
open scoped Classical
set_option maxHeartbeats 4000000 in
theorem canonical_quarter_rich_double (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p))
    (cap:IsCap A) (hp:1024≤ p) (hn:2*p^2≤ A.card) (t:ℤ) (ht:0<t)
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hhigh:(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) (hW:Module.finrank (ZMod p) W=3)
    (hhalf:(p:ℚ)^3-1≤2*((Rsub p A t W).card:ℚ)):
    ∃ (P:X (ZMod p)→ₗ[ZMod p] Module.Dual (ZMod p) W) (g:Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) (U:Finset (X (ZMod p)×ZMod p)),
      Function.Surjective P ∧ Cap (F:=ZMod p) U ∧ (∀x∈U,g (P x.1)=1) ∧
      (∀x∈U,∃ T:Finset (X (ZMod p)×ZMod p),T.card=2∧∀y,y∈T↔y∈U∧y.1=x.1) ∧
      (∀x∈U,∃ T:Finset (X (ZMod p)×ZMod p),p≤32*T.card∧∀y,y∈T↔y∈U∧P y.1=P x.1) ∧
      A.card≤512*U.card:=by
  classical
  by_cases hconst:LinearMap.fst (ZMod p) (ZMod p) (X (ZMod p))∈W
  · obtain ⟨v,M,hv,hvK,hMsub,hMmass,hRich,hM⟩:=quarter_rich_parallel p A cap hp hn t ht hscale hhigh W hW hhalf hconst
    obtain ⟨P,g,U,hsurj,hcard,hcap,hplane,hfib,hwide⟩:=constant_rich_chart W hW hconst M (cap_subset hMsub cap) v hv hvK
      (fun x hx=>by obtain ⟨y,hy,hne,he,_⟩:=hM x hx;exact ⟨y,hy,hne,he⟩)
      (by simpa only [ZMod.card] using hRich)
    refine ⟨P,g,U,hsurj,hcap,hplane,hfib,?_,by omega⟩
    simpa only [ZMod.card] using hwide
  · obtain ⟨a,v,c,Q,hv,ha,hck,hker,hQsub,hQcap,hQmass,hRich,hpair⟩:=
      radial_quarter_rich W A cap hW hconst (by simpa only [ZMod.card] using hp)
        (by simpa only [ZMod.card] using hn)
        (by simpa only [ZMod.card] using canonical_quarter_energy p A cap (by omega) hn t ht hscale hhigh W hW hhalf)
    have hQpair:Q⊆paired (F:=ZMod p) Q:=by
      intro x hx
      obtain ⟨y,hy,r,hr0,hr1,hne,he,_⟩:=hpair x hx
      simp only [paired,mem_filter]
      exact ⟨hx,y,hy,r,hr0,hr1,hne.symm,he⟩
    obtain ⟨g,U,hcap,hplane,hfib,hwide,hmass⟩:=rich_radial_chart W hW Q hQcap
      (by simpa only [ZMod.card] using hRich) hQpair
    rw [ZMod.card] at hmass
    have hp':2≤(p:ℚ):=by exact_mod_cast (show 2≤ p by omega)
    have hQ0:0≤(Q.card:ℚ):=by positivity
    have htwo:Q.card≤2*U.card:=by
      by_contra! h
      have hh:2*(U.card:ℚ)<(Q.card:ℚ):=by exact_mod_cast h
      have he:=mul_lt_mul_of_pos_left hh (show 0<(p:ℚ) by linarith)
      have he2:=mul_nonneg (show 0≤(p:ℚ)-2 by linarith) hQ0
      nlinarith only [he,he2,hmass]
    refine ⟨spatial W,g,U,spatial_surj W hW v hv hker,hcap,hplane,hfib,?_,by omega⟩
    simpa only [ZMod.card] using hwide



end Green68LowRich_RankThreeQuarterUnified

end

-- Exact helper Green68LowRich_QuarterTailArithmetic, source SHA256 3a76d3782ffc8629bb7f45c5207d1cd12b7ac69e7822245c8fd625fc6bc12d81.
section

/-! Credit @eetswa7 (AI-assisted). Exact native high-variance tail
bound from a cubic point-count moment. Only the original score ≤1,
the positive-band mass, and high variance are required. -/
namespace Green68LowRich_QuarterTailArithmetic
open Finset
open scoped Classical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem quarter_variance_tail {X H:Type*}(A:Finset X)(R:Finset H)(I:H→ X→ℤ)
    (p j K:ℕ)(hp:2≤ p)(ht:ℤ)(htpos:0<ht)
    (hI:∀h∈R,∀x∈A,I h x≤1)
    (hhigh:(p:ℤ)*((p:ℤ)-1)*(A.card:ℤ)≤4*ht^2)
    (hmass:(p:ℤ)^3*(A.card:ℤ)^2≤64*(R.card:ℤ)*ht^2)
    (hcube:((A.card:ℤ)^3)^j≤((K:ℤ)*(p:ℤ)^6)^j*(p:ℤ)):
    ∃ B⊆R,(p:ℤ)^3*(A.card:ℤ)^2≤96*(B.card:ℤ)*ht^2 ∧
      ∀ s:ℤ,0<s→(p:ℤ)^2*(B.card:ℤ)<s^2→
        let T:=A.filter (fun x=>s≤∑ h∈B,I h x)
        ((T.card:ℤ)*s^4)^j≤((K:ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  classical
  let n:ℤ:=A.card
  have hn0:0≤ n:=by positivity
  have hp0:0≤(p:ℤ):=by positivity
  have hp2:2≤(p:ℤ):=by exact_mod_cast hp
  have ht2:0≤ ht^2:=sq_nonneg _
  have hpn:0≤(p:ℤ)*n:=mul_nonneg hp0 hn0
  have hhi: (p:ℤ)^2*n≤96*ht^2:=by
    have hh:0≤((p:ℤ)-2)*((p:ℤ)*n):=mul_nonneg (by omega) hpn
    change (p:ℤ)*((p:ℤ)-1)*n≤4*ht^2 at hhigh
    nlinarith only [hhigh,hh,ht2]
  have hmasspn:(p:ℤ)^3*n^2≤96*((p:ℤ)*n)*ht^2:=by
    have he:=mul_le_mul_of_nonneg_left hhi hpn
    nlinarith only [he]
  let b:=min R.card (p*A.card)
  obtain ⟨B,hBR,hBcard⟩:=exists_subset_card_eq (show b≤ R.card by exact min_le_left _ _)
  have hb:B.card≤ p*A.card:=hBcard ▸ min_le_right _ _
  have hb':(B.card:ℤ)≤(p:ℤ)*n:=by dsimp [n];exact_mod_cast hb
  have hb0:0≤(B.card:ℤ):=by positivity
  have hBmass:(p:ℤ)^3*n^2≤96*(B.card:ℤ)*ht^2:=by
    by_cases he:R.card≤ p*A.card
    · have hcard:B.card=R.card:=by rw [hBcard,show b=R.card from min_eq_left he]
      rw [hcard]
      exact hmass.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by decide : (64:ℤ)≤96) (Int.ofNat_nonneg _)) ht2)
    · have hcard:B.card=p*A.card:=by rw [hBcard,show b=p*A.card from min_eq_right (by omega)]
      rw [hcard,Nat.cast_mul]
      exact hmasspn
  refine ⟨B,hBR,hBmass,?_⟩
  intro s hs hs2 T
  have hTA:T⊆A:=filter_subset _ _
  have hTcard:(T.card:ℤ)≤ n:=by dsimp [n];exact_mod_cast card_le_card hTA
  by_cases hT:T.Nonempty
  · obtain ⟨x,hx⟩:=hT
    have hxA:x∈A:=hTA hx
    have hscore:s≤∑ h∈B,I h x:=(mem_filter.mp hx).2
    have hscoreup:(∑ h∈B,I h x)≤(B.card:ℤ):=calc
      _≤∑ _h∈B,(1:ℤ):=sum_le_sum fun h hh=>hI h (hBR hh) x hxA
      _=_:=by simp
    have hsb:s≤(B.card:ℤ):=hscore.trans hscoreup
    have h1:(T.card:ℤ)*s^4≤ n*(B.card:ℤ)^4:=
      mul_le_mul hTcard (pow_le_pow_left₀ hs.le hsb _) (pow_nonneg hs.le _) hn0
    have hb2:(B.card:ℤ)^2≤((p:ℤ)*n)^2:=pow_le_pow_left₀ hb0 hb' _
    have h2:n*(B.card:ℤ)^4≤(p:ℤ)^2*n^3*(B.card:ℤ)^2:=by
      calc
        _=(n*(B.card:ℤ)^2)*(B.card:ℤ)^2:=by ring
        _≤(n*(B.card:ℤ)^2)*((p:ℤ)*n)^2:=mul_le_mul_of_nonneg_left hb2 (by positivity)
        _=_:=by ring
    have hpow:=pow_le_pow_left₀ (show 0≤(T.card:ℤ)*s^4 by positivity) (h1.trans h2) j
    calc
      _≤((p:ℤ)^2*n^3*(B.card:ℤ)^2)^j:=hpow
      _=((p:ℤ)^2*(B.card:ℤ)^2)^j*(n^3)^j:=by
        rw [←mul_pow]
        congr 1
        ring
      _≤((p:ℤ)^2*(B.card:ℤ)^2)^j*(((K:ℤ)*(p:ℤ)^6)^j*(p:ℤ)):=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _=(((p:ℤ)^2*(B.card:ℤ)^2)*((K:ℤ)*(p:ℤ)^6))^j*(p:ℤ):=by rw [←mul_assoc,←mul_pow]
      _=_:=by congr 2;ring
  · have hz:T.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hT)
    rw [hz,Nat.cast_zero,zero_mul]
    by_cases hj:j=0
    · simp [hj]
      omega
    · rw [zero_pow hj]
      positivity

end Green68LowRich_QuarterTailArithmetic

end


-- Credit @eetswa7 (AI-assisted). High variance forces a uniform rich double-cap chart.
namespace Green68LowRich_RankThreeRichPredicates
open Finset Submodule Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open scoped Classical
section
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
private def Q (x:Fin 4→ F):F:=x 0*x 1+x 2*x 3
private def dot (a x:Fin 4→ F):F:=a 0*x 0+a 1*x 1+a 2*x 2+a 3*x 3
private def posVec:Finset (Fin 4→ F):=univ.filter fun a=> a≠0∧(Q a=0∨¬IsSquare (-Q a))

private def toDual (a:Fin 4→ F):Module.Dual F (Fin 4→ F) where
  toFun:=dot a
  map_add' x y:=by simp [dot];ring
  map_smul' s x:=by simp [dot];ring
private noncomputable def T:Finset (Module.Dual F (Fin 4→ F)):=posVec.image toDual
end
section
variable (p:ℕ) [Fact p.Prime]
private abbrev F := ZMod p
private def affineAt (c:X (F p)) (f:Module.Dual (F p) (X (F p))):AH (F p):=
  (fun i=> f (Pi.single i 1),-f c)
private def pull (L:X (F p)≃ₗ[F p] X (F p)) (f:Module.Dual (F p) (X (F p))):Module.Dual (F p) (X (F p)):=f.comp L.toLinearMap

private def affineAtL (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (f:Module.Dual (F p) (X (F p))):AH (F p):=
  affineAt p c (pull p L f)
private noncomputable def goodL [Fintype (Module.Dual (F p) (X (F p)))]
    (L:X (F p)≃ₗ[F p] X (F p)) (c:X (F p)) (A:Finset (X (F p))) (t:ℤ):Finset (Module.Dual (F p) (X (F p))):=
  T.filter fun f=> affineAtL p L c f∈R p A t
end
private def HalfOccupied (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (r=3∨r=4) ∧ Module.finrank (ZMod p) W=r ∧
    (p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ)

private def LargeMissing (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (p:ℚ)^(2*r-3)*(t:ℚ)^6 <
    ((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6

/- In the actual band, no affine-centred split quadratic normal test pattern
is nearly complete. Arbitrary invertible linear coordinates are allowed. -/
private noncomputable def SplitFar (p:ℕ) [Fact p.Prime] (A:Finset (X (ZMod p))) (t:ℤ):Prop:=by
  letI : Finite (Module.Dual (ZMod p) (X (ZMod p))) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) (X (ZMod p))) := Fintype.ofFinite _
  exact ∀ (L:X (ZMod p)≃ₗ[ZMod p] X (ZMod p)) (c:X (ZMod p)),
    ((T (F:=ZMod p)).card:ℚ)< (256*73728:ℚ)*(((T (F:=ZMod p))\goodL p L c A t).card:ℚ)
end Green68LowRich_RankThreeRichPredicates

open Finset Submodule
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1
open Green68LowRich_SignedAffineRankCap Green68LowRich_SignedCanonicalBranch
open Green68LowRich_SparseFibreCollision Green68LowRich_RankThreeRichPredicates
open Green68LowRich_RankThreeQuarterUnified Green68LowRich_QuarterTailArithmetic

/- Original native rank-three tail assertion, restricted to the low-variance branch. -/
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
      4*t^2 < (p:ℤ)*((p:ℤ)-1)*(A.card:ℤ) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

/- Rich double-cap point-count problem in a rank-three quotient:
every point lies over an affine quotient hyperplane, every occupied vertical
fibre is exactly two points, and every occupied quotient fibre is large. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 24 ≤ p →
    ∀ (W : Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))),
      Module.finrank (ZMod p) W=3 →
    ∀ (P : X (ZMod p)→ₗ[ZMod p] Module.Dual (ZMod p) W)
      (g : Module.Dual (ZMod p) (Module.Dual (ZMod p) W))
      (U : Finset (X (ZMod p)×ZMod p)),
      Function.Surjective P → Cap (F:=ZMod p) U →
      (∀ x∈U,g (P x.1)=1) →
      (∀ x∈U,∃ T:Finset (X (ZMod p)×ZMod p), T.card=2 ∧ ∀ y,y∈T ↔ y∈U∧y.1=x.1) →
      (∀ x∈U,∃ T:Finset (X (ZMod p)×ZMod p), p≤32*T.card ∧ ∀ y,y∈T ↔ y∈U∧P y.1=P x.1) →
      ((U.card:ℤ)^3)^j ≤ ((C:ℤ)*(p:ℤ)^6)^j*(p:ℤ)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1
  intro j hj
  obtain ⟨L1,hL1,f1⟩:=h1 j hj
  obtain ⟨C,hC,f2⟩:=h2 j hj
  let K:=512^3*C
  let L:=L1+K
  refine ⟨L,by unfold L;omega,?_⟩
  intro p inst A hcap hlarge hp I D P R good t ht hm hs hv hnc hlo hpOld hscaleInt hhalf hholes hpBig hsf h3
  by_cases hlow:4*t^2 < (p:ℤ)*((p:ℤ)-1)*(A.card:ℤ)
  · obtain ⟨B,hB,hBm,hBT⟩:=f1 p A hcap hlarge hp t ht hm hs hv hnc hlo hpOld hscaleInt hhalf hholes hpBig hsf h3 hlow
    refine ⟨B,hB,hBm,?_⟩
    intro s hs hhigh X
    exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p L1 L (by unfold L;omega) B j)
  · have hhigh:(p:ℤ)*((p:ℤ)-1)*(A.card:ℤ)≤4*t^2:=le_of_not_gt hlow
    have hhighQ:(p:ℚ)*((p:ℚ)-1)*(A.card:ℚ)≤4*(t:ℚ)^2:=by exact_mod_cast hhigh
    have ht0:0<t:=by have hh:=ht.1;omega
    have hn:2*p^2≤ A.card:=by exact_mod_cast hlarge
    have hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ):=by exact_mod_cast hscaleInt
    have hc:IsCap A:=OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.canonical_isCap p A hcap
    have h3':∃ W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))), HalfOccupied p A t 3 W:=h3
    obtain ⟨W,_,hWdim,hWocc⟩:=h3'
    obtain ⟨Q,g,U,hQ,hUcap,hplane,hfib,hrich,hmass⟩:=canonical_quarter_rich_double p A hc (by omega) hn t ht0 hscale hhighQ W hWdim hWocc
    have hbound:=f2 p hp W hWdim Q g U hQ hUcap hplane hfib hrich
    have hnU:(A.card:ℤ)≤512*(U.card:ℤ):=by exact_mod_cast hmass
    have hcub:((A.card:ℤ)^3)^j≤((K:ℤ)*(p:ℤ)^6)^j*(p:ℤ):=by
      calc
        _≤((512*(U.card:ℤ))^3)^j:=pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnU 3) j
        _=(512^3:ℤ)^j*((U.card:ℤ)^3)^j:=by rw [mul_pow,mul_pow]
        _≤(512^3:ℤ)^j*(((C:ℤ)*(p:ℤ)^6)^j*(p:ℤ)):=mul_le_mul_of_nonneg_left hbound (by positivity)
        _=((K:ℤ)*(p:ℤ)^6)^j*(p:ℤ):=by rw [←mul_assoc,←mul_pow];push_cast [K];ring
    have hI:∀ h∈R t,∀ x∈A,I h x≤1:=by
      intro h hh x hx
      dsimp [I]
      split_ifs <;> omega
    obtain ⟨B,hB,hBm,hBT⟩:=quarter_variance_tail A (R t) I p j K (by omega) t ht0 hI hhigh ht.2.2 hcub
    refine ⟨B,hB,hBm,?_⟩
    intro s hs hhigh X
    exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p K L (by unfold L;omega) B j)
end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1
