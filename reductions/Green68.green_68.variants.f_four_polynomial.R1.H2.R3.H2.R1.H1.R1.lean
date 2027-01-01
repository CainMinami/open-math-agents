import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1
import Mathlib

-- Credit @eetswa7 (AI-assisted). Exact signed missing-fraction low-score reduction.

-- Verified helper Green68SignedSubsetCovariance, original source SHA256 b38ea73e86d31b8d11a932f76e9b2c10f81ef8c3edcebc061363bc8e52bf828a.
section

/-! Credit @eetswa7 (AI-assisted). Centered-indicator upper budget on
any positive-score subset, with the gain given by its missing fraction. -/
namespace Green68SignedSubsetCovariance
open Finset
variable {γ:Type*} [DecidableEq γ]

theorem subset_covariance (S T:Finset γ) (hsub:T⊆S) (D:γ→ℚ) (t mu:ℚ)
    (hpos:∀ x∈T,t≤ D x) (hmean:∑ x∈S,D x≤(S.card:ℚ)*mu) (ht:mu≤ t):
    (S.card:ℚ)*(T.card:ℚ)*(t-mu)^2 ≤ ((S\T).card:ℚ)*(∑ x∈S,(D x)^2):=by
  classical
  let F:ℚ:=S.card
  let M:ℚ:=T.card
  let K:ℚ:=(S\T).card
  let w:γ→ℚ:=fun x=> if x∈T then F-M else -M
  have hF:F=M+K:=by
    dsimp [F,M,K]
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    ring
  have hM0:0≤ M:=by dsimp [M];positivity
  have hK0:0≤ K:=by dsimp [K];positivity
  have hF0:0≤ F:=by dsimp [F];positivity
  have hSplit (f:γ→ℚ):∑ x∈S\T,f x+∑ x∈T,f x=∑ x∈S,f x:=sum_sdiff hsub
  have hW:∑ x∈S,w x*D x=F*(∑ x∈T,D x)-M*(∑ x∈S,D x):=by
    rw [←hSplit (fun x=> w x*D x),←hSplit D]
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
  have hMp:0< M:=lt_of_le_of_ne hM0 (Ne.symm hm)
  have hFM:0< F*M:=mul_pos (by linarith only [hF,hMp,hK0]) hMp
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

end Green68SignedSubsetCovariance

end

-- Verified helper Green68SignedProjectionKernel, original source SHA256 6e61e30db6c8556e792d0fa5e844d0e777cbb9f27dd93e9f1b5324c4f28c2399.
section
/-! Credit @eetswa7 (AI-assisted). Standalone narrow projected-ray kernel.
Copies the exact previously verified vanishing count/rank kernel and
normalized small-rank lemmas from Green68WeightedAffineFourthKernel
and Green68RankThreeAvoidance; extends to arbitrary projected rays. -/
open Finset Submodule
open scoped Classical
namespace Green68SignedProjectionKernel
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [FiniteDimensional F V] [Fintype (Module.Dual F V)]
private noncomputable def formScore (f : Module.Dual F V) (v : V) : ℚ :=
  1 - if f v=0 then (Fintype.card F:ℚ) else 0

private noncomputable def spanOf {ι:Type*} (v : ι→V) (s : Finset ι) : Submodule F V :=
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


/-- No reference affine chart is needed: a nonzero projected vector has zero mean. -/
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
    (fun a ha=> hy (mem_span_singleton.mpr ⟨a,ha⟩))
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
      · rw [if_neg (fun hh=> hs hh.2)]
        exact unnormalized_independent x y hx hs hd


end Green68SignedProjectionKernel

end

-- Verified helper Green68SignedGroupedMoment, original source SHA256 c3974f8795ed4571d68eb4329617601228c2539e0bd4e13439aca4413a5f5073.
section
/-! Credit @eetswa7 (AI-assisted). Generic grouped projection moment
for any label function L, no reference chart; uses previously verified
bilinear sum assembly from Green68WeightedFourthSynthesis. -/
namespace Green68SignedGroupedMoment
open Finset Submodule Green68SignedProjectionKernel Green68SignedSubsetCovariance
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]
variable {H:Type*} [Fintype H]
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

theorem score_zero (B:Finset (γ)) (L:γ→V):
    score B L (0:Module.Dual F V)=(1-(Fintype.card F:ℚ))*(B.card:ℚ):=by
  simp only [score,formScore,LinearMap.zero_apply,if_true,sum_const,nsmul_eq_mul]
  ring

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


end Green68SignedGroupedMoment

end

-- Verified helper Green68SignedRankBudget, original source SHA256 e76535774ee8527cce82a2b96c8f1294283ea13a268f0f9e6e23e9f1c5ac6139.
section

/-! Credit @eetswa7 (AI-assisted). Exact signed missing-fraction budget
in rank three/four, vector representatives (no division by p−1). -/
namespace Green68SignedRankBudget
open Finset Green68SignedGroupedMoment Green68SignedSubsetCovariance
open scoped Classical
variable {F V γ:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)] [DecidableEq γ]

theorem rank_three_energy (B:Finset γ) (L:γ→V) (hd:Module.finrank F V=3)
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

theorem signed_budget (B:Finset γ) (L:γ→V) (hd:2≤ Module.finrank F V)
    (T:Finset (Module.Dual F V)) (t E:ℚ) (ht:0< t)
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
  have hq0:0< q:=by linarith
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
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=> sq_nonneg _)).trans hE
  have hgap:2*(n/q)≤ t:=by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hq0).mpr (by simpa [n,q,mul_comm] using hscale)
  exact half_gap_budget S T hsub (score B L) t (n/q) E hpos hmean ht.le hgap hEs

end Green68SignedRankBudget

end

-- Verified helper Green68SignedTailArithmetic, original source SHA256 f7ffc0323c7b9906e022540cd426071bf7007ce5a217543f20798784be1d9cbc.
section

/-! Credit @eetswa7 (AI-assisted). Pure arithmetic conversion to the
trivial exact H1 tail budget when enough good rays fill a rank3/4
subspace and its missing count is small. Draft, not checked yet. -/
namespace Green68SignedTailArithmetic

theorem missing_implies_cap (p n t K S M:ℚ) (r:ℕ)
    (hp:2≤ p) (hn:0< n) (ht:0< t) (hK:0≤ K)
    (hr:3≤ r) (hS:S=p^r-1) (hM:S≤2*M)
    (hb:S*M*t^2≤28*K*p^5*n)
    (hsmall:K*n^6≤ p^(2*r-3)*t^6):
    n^5≤224*p^2*t^4:=by
  have hp0:0< p:=by linarith
  have hpr:2≤ p^r:=by
    have h1:p^1≤ p^r:=pow_le_pow_right₀ (by linarith) (by omega)
    exact hp.trans (by simpa using h1)
  have hs:p^r≤2*S:=by linarith
  have hM0:0≤ M:=by linarith
  have hS0:0≤ S:=by linarith
  have hlow:p^(2*r)≤8*(S*M):=by
    rw [show 2*r=r+r by omega,pow_add]
    have h1:=mul_le_mul_of_nonneg_right hs (show 0≤ p^r by positivity)
    have h2:=mul_le_mul_of_nonneg_left hs (show 0≤2*S by positivity)
    have h3:=mul_le_mul_of_nonneg_left hM (show 0≤4*S by positivity)
    nlinarith only [h1,h2,h3]
  have hh:=mul_le_mul_of_nonneg_right hlow (sq_nonneg t)
  have hbig:p^(2*r)*t^2≤224*K*p^5*n:=by
    nlinarith only [hh,hb]
  have h1:=mul_le_mul_of_nonneg_right hbig (show 0≤ n^5 by positivity)
  have h2:=mul_le_mul_of_nonneg_right hsmall (show 0≤224*p^5 by positivity)
  have hpow:p^(2*r-3)*p^5=p^(2*r)*p^2:=by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have h3:p^(2*r)*t^2*n^5≤ p^(2*r)*t^2*(224*p^2*t^4):=by
    calc
      _≤224*K*p^5*n*n^5:=h1
      _=(K*n^6)*(224*p^5):=by ring
      _≤(p^(2*r-3)*t^6)*(224*p^5):=h2
      _=p^(2*r)*t^2*(224*p^2*t^4):=by
        calc
          _=224*(p^(2*r-3)*p^5)*t^6:=by ring
          _=_:=by rw [hpow];ring
  exact le_of_mul_le_mul_left h3 (mul_pos (pow_pos hp0 _) (pow_pos ht _))

theorem minimal_form_budget (p n t b:ℚ)
    (hp:0≤ p) (hn:0< n) (ht:0< t) (hb0:0≤ b)
    (hn5:n^5≤224*p^2*t^4)
    (hb:96*b*t^2≤2*p^3*n^2):
    n*b^2≤ p^8:=by
  have hsq:=pow_le_pow_left₀ (show 0≤96*b*t^2 by positivity) hb 2
  have h1:=mul_le_mul_of_nonneg_right hsq hn.le
  have h2:=mul_le_mul_of_nonneg_left hn5 (show 0≤4*p^6 by positivity)
  have h3:96^2*t^4*(n*b^2)≤96^2*t^4*p^8:=by
    calc
      _=(96*b*t^2)^2*n:=by ring
      _≤(2*p^3*n^2)^2*n:=h1
      _=4*p^6*n^5:=by ring
      _≤4*p^6*(224*p^2*t^4):=h2
      _=896*p^8*t^4:=by ring
      _≤ _:=by nlinarith only [show 0≤ p^8*t^4 by positivity]
  exact le_of_mul_le_mul_left h3 (by positivity)

end Green68SignedTailArithmetic

end

-- Verified helper Green68SignedAffineRankCap, original source SHA256 20fe8d7c3c962965aeb519fc7b35ad79d1fb8f7a01547b2af1ca7a59452604c1.
section

/-! Credit @eetswa7 (AI-assisted). Narrow standalone rank-two and
rank-three affine cap section bounds, using difference directions rather
than the heavier archived secant trace. Predicate/lift are definitionally
identical to the exact project Green68SecantProjectiveCap. -/
namespace Green68SignedAffineRankCap
open Finset Submodule
open scoped Classical
variable {F:Type*} [Field F] [Fintype F]
private abbrev X (F:Type*):=Fin 4→F
private abbrev AV (F:Type*):=F×X F
private def liftP (x:X F):AV F:=(1,x)
private def IsCap (A:Finset (X F)):Prop:=
  ∀ a∈A,∀ b∈A,a≠b→∀ t:F,t≠0→t≠1→(1-t)•a+t•b∉A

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

end Green68SignedAffineRankCap

end

-- Verified helper Green68SignedProjectionMoment, original source SHA256 144016b3fb6ffc9b72de733a60563b565b66488106986bcdb6b98a8cb14ce3cb.
section

/-! Credit @eetswa7 (AI-assisted). Actual projected cap moment without
discarding the zero fibre or normalizing to a single chart. -/
namespace Green68SignedProjectionMoment
open Finset Submodule
open Green68SignedAffineRankCap Green68SignedProjectionKernel
open Green68SignedSubsetCovariance Green68SignedRankBudget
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
  B.filter fun x=> proj L x=0

private noncomputable def rayFibre (B:Finset (X F)) (L:AV F→ₗ[F] V) (v:V):Finset (X F):=
  B.filter fun x=> proj L x≠0∧proj L x∈span F ({v}:Set V)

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

/-- Actual arbitrary cap projection, rank three, no choice of chart. -/
theorem rank_three_actual (B:Finset (X F)) (cap:IsCap (F:=F) B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=2)
    (hd:Module.finrank F V=3) (T:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hq:2≤ Fintype.card F) (hn:2≤ B.card):
    let S:=(univ:Finset (Module.Dual F V)).erase 0
    (S.card:ℚ)*(T.card:ℚ)*t^2≤28*((S\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  have hz: (Green68SignedGroupedMoment.zeroFibre B (proj L)).card≤2:=zero_bound B cap L (by omega)
  have hc: ∀v:V,v≠0→(Green68SignedGroupedMoment.rayFibre (F:=F) B (proj L) v).card≤5*Fintype.card F:=
    fun v hv=> ray_bound_three B cap L (by omega) v hv hq
  have hE:=rank_three_energy B (proj L) hd hz hc hn
  have h:=signed_budget B (proj L) (by omega) T t _ ht hscale hpos hE
  dsimp at h ⊢
  calc
    _≤ _:=h
    _=_:=by ring

theorem rank_four_actual (B:Finset (X F)) (cap:IsCap (F:=F) B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=1)
    (hd:Module.finrank F V=4) (T:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hn:2*Fintype.card F≤ B.card):
    let S:=(univ:Finset (Module.Dual F V)).erase 0
    (S.card:ℚ)*(T.card:ℚ)*t^2≤16*((S\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  have hz: (Green68SignedGroupedMoment.zeroFibre B (proj L)).card≤2:=zero_bound B cap L (by omega)
  have hc: ∀v:V,v≠0→(Green68SignedGroupedMoment.rayFibre (F:=F) B (proj L) v).card≤2:=
    fun v hv=> ray_bound_four B cap L (by omega) v hv
  have hE:=rank_four_energy B (proj L) hd hz hc hn
  have h:=signed_budget B (proj L) (by omega) T t _ ht hscale hpos hE
  dsimp at h ⊢
  calc
    _≤ _:=h
    _=_:=by ring

end Green68SignedProjectionMoment

end

-- Verified helper Green68SignedProjectionOn, original source SHA256 9f3c4a7af6da81858cf6e491b8ceee67db73501edcb59fabc224e58c2936c1b8.
section
/-! Credit @eetswa7 (AI-assisted). Extensional adapter for the full
nonzero form family, independent of its Fintype/DecidableEq representation. -/
namespace Green68SignedProjectionOn
open Finset Green68SignedAffineRankCap Green68SignedProjectionMoment
open scoped Classical
variable {F V:Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem rank_three_actual_on (B:Finset (X F)) (cap:IsCap B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=2)
    (hd:Module.finrank F V=3) (T Q:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hq:2≤ Fintype.card F) (hn:2≤ B.card)
    (hQ:∀ f, f∈Q↔f≠0):
    (Q.card:ℚ)*(T.card:ℚ)*t^2≤28*((Q\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  classical
  have he:Q=(univ:Finset (Module.Dual F V)).erase 0:=by
    ext f
    simp [hQ]
  rw [he]
  exact rank_three_actual B cap L hk hd T t ht hscale hpos hq hn

theorem rank_four_actual_on (B:Finset (X F)) (cap:IsCap B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=1)
    (hd:Module.finrank F V=4) (T Q:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hn:2*Fintype.card F≤ B.card)
    (hQ:∀ f,f∈Q↔f≠0):
    (Q.card:ℚ)*(T.card:ℚ)*t^2≤16*((Q\T).card:ℚ)*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  classical
  have he:Q=(univ:Finset (Module.Dual F V)).erase 0:=by
    ext f
    simp [hQ]
  rw [he]
  exact rank_four_actual B cap L hk hd T t ht hscale hpos hn

theorem rank_three_actual_count (B:Finset (X F)) (cap:IsCap B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=2)
    (hd:Module.finrank F V=3) (T Q:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hq:2≤ Fintype.card F) (hn:2≤ B.card)
    (hQ:∀ f, f∈Q↔f≠0) (hT:T⊆Q):
    (Q.card:ℚ)*(T.card:ℚ)*t^2≤28*((Q.card:ℚ)-(T.card:ℚ))*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  classical
  have h:=rank_three_actual_on B cap L hk hd T Q t ht hscale hpos hq hn hQ
  have hc:((Q\T).card:ℚ)=(Q.card:ℚ)-(T.card:ℚ):=by
    rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
  rw [hc] at h
  exact h

theorem rank_four_actual_count (B:Finset (X F)) (cap:IsCap B)
    (L:AV F→ₗ[F] V) (hk:Module.finrank F (LinearMap.ker L)=1)
    (hd:Module.finrank F V=4) (T Q:Finset (Module.Dual F V)) (t:ℚ)
    (ht:0< t) (hscale:2*(B.card:ℚ)≤(Fintype.card F:ℚ)*t)
    (hpos:∀f∈T,t≤ Green68SignedGroupedMoment.score B (proj L) f)
    (hn:2*Fintype.card F≤ B.card)
    (hQ:∀ f,f∈Q↔f≠0) (hT:T⊆Q):
    (Q.card:ℚ)*(T.card:ℚ)*t^2≤16*((Q.card:ℚ)-(T.card:ℚ))*(Fintype.card F:ℚ)^5*(B.card:ℚ):=by
  classical
  have h:=rank_four_actual_on B cap L hk hd T Q t ht hscale hpos hn hQ
  have hc:((Q\T).card:ℚ)=(Q.card:ℚ)-(T.card:ℚ):=by
    rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
  rw [hc] at h
  exact h

end Green68SignedProjectionOn

end

-- Verified helper Green68SignedCanonicalBranch, original source SHA256 a781efffb63f7e20a4cc873a0b8affd3d62397868c5d91389fde3766030103a6.
section

/-! Credit @eetswa7 (AI-assisted). Exact canonical rank-three/four
signed-deficit branch and actual low-score H1 tail closure when a
dual subspace is sufficiently filled by the maximal good band.
No claim that such a subspace is forced. -/
namespace Green68SignedCanonicalBranch
open Finset Submodule
open Green68SignedAffineRankCap Green68SignedProjectionKernel
open Green68SignedProjectionMoment Green68SignedTailArithmetic Green68SignedProjectionOn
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

private def dualToAffine (f : Module.Dual F (AV F)) : AH F :=
  (fun i => f (0,Pi.single i 1), f (1,0))

theorem toDual_left (h:AH F) : dualToAffine (affineToDual h)=h := by
  classical
  apply Prod.ext
  · funext i
    change h.2*0 + ∑ j:Fin 4,h.1 j*((Pi.single i (1:F) : Fin 4→F) j) = h.1 i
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

private noncomputable def affineScore (h:AH F) (x:Fin 4→F) : ℚ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (Fintype.card F:ℚ) else 0

theorem eval_at_lift (h:AH F) (x:Fin 4→F) :
    formScore (affineToDual h) (liftP x)=affineScore h x := by
  unfold formScore affineScore affineToDual liftP
  simp [add_comm]

/-- Evaluation of a lifted point on all forms in a dual subspace. -/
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
    have he:=congrArg (fun f:Module.Dual F W=> f ⟨w,hw⟩) h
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
  exact congrArg (fun f:Module.Dual F (Module.Dual F W)=> f (evalOn W x)) h

private noncomputable def I (p:ℕ) [Fact p.Prime] (h:AH (ZMod p)) (x:Fin 4→ZMod p) : ℤ :=
  1-if (∑ i:Fin 4,h.1 i*x i)+h.2=0 then (p:ℤ) else 0

private noncomputable def D (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (h:AH (ZMod p)) : ℤ :=
  ∑ x∈B,I p h x

private noncomputable def R (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (t:ℤ) : Finset (AH (ZMod p)) :=
  univ.filter fun h=> t≤ D p B h ∧ D p B h<2*t

private noncomputable def Rsub (p:ℕ) [Fact p.Prime] (B:Finset (Fin 4→ZMod p)) (t:ℤ)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Finset (AH (ZMod p)) :=
  (R p B t).filter fun h=> affineToDual h∈W

theorem affineScore_cast (p:ℕ) [Fact p.Prime] (h:AH (ZMod p)) (x:Fin 4→ZMod p) :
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

set_option maxHeartbeats 3000000 in
theorem canonical_signed_budget (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p))
    (hcap:Green68SignedAffineRankCap.IsCap A) (t:ℤ) (ht:0< t)
    (hn:2*p≤ A.card) (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))))
    (r:ℕ) (hr:r=3∨r=4) (hW:Module.finrank (ZMod p) W=r):
    let m:ℚ:=(Rsub p A t W).card
    let S:ℚ:=(p:ℚ)^r-1
    m≤ S∧S*m*(t:ℚ)^2≤28*(S-m)*(p:ℚ)^5*(A.card:ℚ):=by
  classical
  intro m S
  let U:=Rsub p A t W
  have hU:∀h∈U,affineToDual h∈W:=fun h hh=>(mem_filter.mp hh).2
  have hUR:U⊆R p A t:=filter_subset _ _
  have hc:IsCap A:=hcap
  have hp2:2≤ p:=(Fact.out:p.Prime).two_le
  have hq:2≤ Fintype.card (ZMod p):=by simpa [ZMod.card] using hp2
  obtain ⟨hker,hdim⟩:=rank_evalOn_general W r hW
  letI : Finite (Module.Dual (ZMod p) W) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) W) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)) := Fintype.ofFinite _
  let T:Finset (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)):=
    U.attach.image (bandForm W U hU)
  let Q:Finset (Module.Dual (ZMod p) (Module.Dual (ZMod p) W)):=
    univ.erase 0
  have hTc:T.card=U.card:=by
    rw [show T=U.attach.image (bandForm W U hU) from rfl,
      card_image_of_injective _ (bandForm_injective W U hU),card_attach]
  have hQc:(Q.card:ℚ)=S:=by
    dsimp [Q,S]
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
    rw [Module.card_eq_pow_finrank (K:=ZMod p),Subspace.dual_finrank_eq,hdim,ZMod.card]
    push_cast
    ring
  have hTr:(T.card:ℚ)=m:=by rw [hTc]
  have hpos:∀ f∈T,(t:ℚ)≤ Green68SignedGroupedMoment.score A (proj (evalOn W)) f:=by
    intro f hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hf
    have hR:a.val∈R p A t:=hUR a.property
    have hh:t≤ D p A a.val:=(mem_filter.mp hR).2.1
    have hsum:Green68SignedGroupedMoment.score A (proj (evalOn W)) (bandForm W U hU a)=(D p A a.val:ℚ):=by
      unfold Green68SignedGroupedMoment.score
      have he (x:Fin 4→ZMod p):Green68SignedProjectionKernel.formScore (bandForm W U hU a)
          (proj (evalOn W) x)=formScore (affineToDual a.val) (liftP x):=by
        unfold formScore proj
        rw [bandForm_eval]
      simp_rw [he,eval_at_lift,affineScore_cast]
      simp [D]
    rw [hsum]
    exact_mod_cast hh
  have hTsub:T⊆Q:=by
    intro f hf
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have h:=hpos f hf
    rw [he,Green68SignedGroupedMoment.score_zero,ZMod.card] at h
    have hn0:0≤(A.card:ℚ):=by positivity
    have hp1:1≤(p:ℚ):=by exact_mod_cast (Fact.out:p.Prime).one_le
    have hneg:(1-(p:ℚ))*(A.card:ℚ)≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) hn0
    have ht0:0<(t:ℚ):=by exact_mod_cast ht
    linarith
  have hM:m≤ S:=by rw [←hTr,←hQc];exact_mod_cast card_le_card hTsub
  have hK:((Q\T).card:ℚ)=S-m:=by
    rw [card_sdiff_of_subset hTsub,Nat.cast_sub (card_le_card hTsub),hTr,hQc]
  have hscale':2*(A.card:ℚ)≤(Fintype.card (ZMod p):ℚ)*(t:ℚ):=by
    simpa [ZMod.card] using hscale
  have ht':0<(t:ℚ):=by exact_mod_cast ht
  refine ⟨hM,?_⟩
  rcases hr with hr|hr
  · subst r
    have hk3:Module.finrank (ZMod p) (LinearMap.ker (evalOn W))=2:=by omega
    have hn2:2≤ A.card:=by omega
    have h:=rank_three_actual_count A hc (evalOn W) hk3 (by omega) T Q (t:ℚ) ht' hscale' hpos hq hn2 (by intro f; simp [Q]) hTsub
    rw [hQc,hTr,ZMod.card] at h
    exact h
  · subst r
    have hk4:Module.finrank (ZMod p) (LinearMap.ker (evalOn W))=1:=by omega
    have hn4:2*Fintype.card (ZMod p)≤ A.card:=by simpa [ZMod.card] using hn
    have h:=rank_four_actual_count A hc (evalOn W) hk4 (by omega) T Q (t:ℚ) ht' hscale' hpos hn4 (by intro f; simp [Q]) hTsub
    rw [hQc,hTr,ZMod.card] at h
    exact h.trans (by gcongr <;> norm_num)

theorem canonical_cap_bound (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p))
    (hcap:Green68SignedAffineRankCap.IsCap A) (t:ℤ) (ht:0< t)
    (hn:2*p≤ A.card) (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))))
    (r:ℕ) (hr:r=3∨r=4) (hW:Module.finrank (ZMod p) W=r)
    (hfull:(p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ))
    (hsmall:((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6≤
      (p:ℚ)^(2*r-3)*(t:ℚ)^6):
    (A.card:ℚ)^5≤224*(p:ℚ)^2*(t:ℚ)^4:=by
  have h:=canonical_signed_budget p A hcap t ht hn hscale W r hr hW
  dsimp at h
  have hp2:2≤ p:=(Fact.out:p.Prime).two_le
  exact missing_implies_cap (p:ℚ) (A.card:ℚ) (t:ℚ)
    ((p:ℚ)^r-1-((Rsub p A t W).card:ℚ)) ((p:ℚ)^r-1)
    ((Rsub p A t W).card:ℚ) r
    (by exact_mod_cast (Fact.out:p.Prime).two_le) (by exact_mod_cast (by omega:0< A.card))
    (by exact_mod_cast ht) (sub_nonneg.mpr h.1) (by omega) rfl hfull h.2 hsmall

theorem minimal_subfamily (p:ℕ) [Fact p.Prime] (S:Finset (AH (ZMod p))) (n:ℕ) (t:ℤ)
    (hp:24≤ p) (hn:0< n) (ht:0< t) (htn:t≤(n:ℤ))
    (hg:(p:ℤ)^3*(n:ℤ)^2≤64*(S.card:ℤ)*t^2):
    ∃ B⊆S, (p:ℤ)^3*(n:ℤ)^2≤96*(B.card:ℤ)*t^2 ∧
       (96:ℚ)*(B.card:ℚ)*(t:ℚ)^2≤2*(p:ℚ)^3*(n:ℚ)^2:=by
  classical
  let q:ℚ:=p
  let a:ℚ:=n
  let u:ℚ:=t
  let μ:ℚ:=q^3*a^2/(96*u^2)
  have hq:24≤ q:=by dsimp [q];exact_mod_cast hp
  have ha:0< a:=by dsimp [a];exact_mod_cast hn
  have hu:0< u:=by dsimp [u];exact_mod_cast ht
  have hua:u≤ a:=by dsimp [u,a];exact_mod_cast htn
  have hden:0<96*u^2:=by positivity
  have hμ:1≤μ:=by
    dsimp [μ]
    apply (le_div_iff₀ hden).mpr
    have hh:u^2≤ a^2:=pow_le_pow_left₀ hu.le hua 2
    have hq3:96≤ q^3:= (by norm_num: (96:ℚ)≤24^3).trans (pow_le_pow_left₀ (by norm_num) hq 3)
    nlinarith only [mul_le_mul_of_nonneg_left hh (by norm_num:0≤(96:ℚ)),
      mul_le_mul_of_nonneg_right hq3 (sq_nonneg a)]
  have hμS:μ≤(S.card:ℚ):=by
    dsimp [μ]
    apply (div_le_iff₀ hden).mpr
    have hh:q^3*a^2≤64*(S.card:ℚ)*u^2:=by dsimp [q,a,u];exact_mod_cast hg
    nlinarith only [hh,show 0≤(S.card:ℚ)*u^2 by positivity]
  let b:ℕ:=⌈μ⌉₊
  have hb:b≤ S.card:=Nat.ceil_le.mpr hμS
  obtain ⟨B,hBS,hBc⟩:=exists_subset_card_eq hb
  have hbge:μ≤(B.card:ℚ):=by rw [hBc];exact Nat.le_ceil μ
  have hble:(B.card:ℚ)≤2*μ:=by
    rw [hBc]
    have hh:=Nat.ceil_lt_add_one (show 0≤μ by linarith)
    linarith
  refine ⟨B,hBS,?_,?_⟩
  · have hh: q^3*a^2≤(B.card:ℚ)*(96*u^2):=(div_le_iff₀ hden).mp hbge
    have hh':q^3*a^2≤96*(B.card:ℚ)*u^2:=by linarith
    dsimp [q,a,u] at hh'
    exact_mod_cast hh'
  · have hh:((B.card:ℚ)/2)≤μ:=by linarith
    have hmul:= (le_div_iff₀ hden).mp hh
    change (B.card:ℚ)/2*(96*u^2)≤ q^3*a^2 at hmul
    linarith

theorem canonical_low_score_branch (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p))
    (hcap:Green68SignedAffineRankCap.IsCap A) (t:ℤ) (ht:0< t)
    (hp:24≤ p) (hn:2*p^2≤ A.card) (htn:t≤(A.card:ℤ))
    (hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ))
    (hg:(p:ℤ)^3*(A.card:ℤ)^2≤64*((R p A t).card:ℤ)*t^2)
    (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p))))
    (r:ℕ) (hr:r=3∨r=4) (hW:Module.finrank (ZMod p) W=r)
    (hfull:(p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ))
    (hsmall:((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6≤
      (p:ℚ)^(2*r-3)*(t:ℚ)^6):
    ∃ B⊆R p A t, (p:ℤ)^3*(A.card:ℤ)^2≤96*(B.card:ℤ)*t^2∧
      ∀ (j:ℕ) (s:ℤ),0< s→
        let X:=A.filter fun x=> s≤∑ h∈B,I p h x
        ((X.card:ℤ)*s^4)^j≤((p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ):=by
  have hn2:2*p≤ A.card:=by nlinarith
  have hnpos:0< A.card:=by omega
  have hn5:=canonical_cap_bound p A hcap t ht hn2 hscale W r hr hW hfull hsmall
  obtain ⟨B,hB,hBm,hsize⟩:=minimal_subfamily p (R p A t) A.card t hp hnpos ht htn hg
  have hb:=minimal_form_budget (p:ℚ) (A.card:ℚ) (t:ℚ) (B.card:ℚ)
    (by positivity) (by exact_mod_cast hnpos) (by exact_mod_cast ht)
    (by positivity) hn5 hsize
  have hb':(A.card:ℤ)*(B.card:ℤ)^2≤(p:ℤ)^8:=by exact_mod_cast hb
  refine ⟨B,hB,hBm,?_⟩
  intro j s hs X
  have hX:(X.card:ℤ)≤ A.card:=by exact_mod_cast card_le_card (filter_subset (fun x=> s≤∑ h∈B,I p h x) A)
  have htail:(X.card:ℤ)*s^4≤(p:ℤ)^8*(B.card:ℤ)^2:=by
    by_cases he:X.Nonempty
    · obtain ⟨x,hx⟩:=he
      have hscore:s≤∑ h∈B,I p h x:=(mem_filter.mp hx).2
      have hsum:∑ h∈B,I p h x≤(B.card:ℤ):=by
        calc
          _≤∑ _h∈B,(1:ℤ):=sum_le_sum fun h _=> by unfold I;split <;> omega
          _=_:=by simp
      have h4:=pow_le_pow_left₀ hs.le (hscore.trans hsum) 4
      have h1:=mul_le_mul_of_nonneg_right hX (show 0≤ s^4 by positivity)
      have h2:=mul_le_mul_of_nonneg_left h4 (show 0≤(A.card:ℤ) by positivity)
      have h3:=mul_le_mul_of_nonneg_right hb' (show 0≤(B.card:ℤ)^2 by positivity)
      nlinarith only [h1,h2,h3]
    · have hz:X.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
      rw [hz,Nat.cast_zero,zero_mul]
      positivity
  have hpow:=pow_le_pow_left₀ (show 0≤(X.card:ℤ)*s^4 by positivity) htail j
  have hp1:1≤(p:ℤ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  exact hpow.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp1 (show 0≤((p:ℤ)^8*(B.card:ℤ)^2)^j by positivity))

end Green68SignedCanonicalBranch

end

-- Verified helper Green68SignedScaleBound, original source SHA256 328ad3fbdaa2f27a505681bbfdc4ddbb2446b6e36eb14c2bc667ea1e9fd29102.
section

/-! Credit @eetswa7 (AI-assisted). Bounded-prime escape from the two
original H1 scale constraints. Draft, not yet checked. -/
namespace Green68SignedScaleBound
theorem scale_or_small (p n t:ℚ) (hp:0< p) (hn:0< n) (ht:0< t)
    (hlarge:n^2≤384*p^3*t) (hvar:p*n≤73728*t^2):
    2*n≤ p*t ∨ p<226492416:=by
  by_cases h:2*n≤ p*t
  · exact Or.inl h
  · right
    have hlt:p*t<2*n:=lt_of_not_ge h
    have h1:=mul_lt_mul_of_pos_left hlt (show 0<384*p^2 by positivity)
    have hn':n<768*p^2:=by
      apply lt_of_mul_lt_mul_right _ hn.le
      nlinarith only [hlarge,h1]
    have hs:(p*t)^2<(2*n)^2:=pow_lt_pow_left₀ hlt (by positivity) (by decide:2≠0)
    have h2:=mul_le_mul_of_nonneg_right hvar (sq_nonneg p)
    have h3:=mul_lt_mul_of_pos_left hs (show 0<(73728:ℚ) by norm_num)
    have h4:p^3*n<294912*n^2:=by nlinarith only [h2,h3]
    have h5:p^3<294912*n:=by
      apply lt_of_mul_lt_mul_right _ hn.le
      nlinarith only [h4]
    have h6:=mul_lt_mul_of_pos_left hn' (show 0<(294912:ℚ) by norm_num)
    apply lt_of_mul_lt_mul_right _ (sq_nonneg p)
    nlinarith only [h5,h6]
end Green68SignedScaleBound

end

open Finset Submodule
open scoped Classical
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1
open Green68SignedCanonicalBranch Green68SignedAffineRankCap Green68SignedScaleBound

/-- A rank-three or rank-four family containing at least half its nonzero forms
in the actual positive band. All cardinalities count vector representatives. -/
private def HalfOccupied (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (r=3∨r=4) ∧ Module.finrank (ZMod p) W=r ∧
    (p:ℚ)^r-1≤2*((Rsub p A t W).card:ℚ)

private def TinyMissing (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  ((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6≤
    (p:ℚ)^(2*r-3)*(t:ℚ)^6

private def LargeMissing (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)) (t:ℤ)
    (r:ℕ) (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))) : Prop :=
  (p:ℚ)^(2*r-3)*(t:ℚ)^6<
    ((p:ℚ)^r-1-((Rsub p A t W).card:ℚ))*(A.card:ℚ)^6

/-- Dense local geometry with genuinely large missing fraction at every
half-occupied rank-three/four subspace. The tiny missing case is already proved. -/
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
      4*t < 3*(A.card:ℤ) →
      226492416 ≤ p → 2*(A.card:ℤ)≤(p:ℤ)*t →
      (∃ r W, HalfOccupied p A t r W) →
      (∀ r W, HalfOccupied p A t r W → LargeMissing p A t r W) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)

/-- Sparse local geometry: every rank-three/four subspace is below half filled.
This is disjoint from the first remaining branch. -/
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
      4*t < 3*(A.card:ℤ) →
      226492416 ≤ p → 2*(A.card:ℤ)≤(p:ℤ)*t →
      (∀ r (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))),
        (r=3∨r=4) → Module.finrank (ZMod p) W=r →
        2*((Rsub p A t W).card:ℚ)<(p:ℚ)^r-1) →
      ∃ B ⊆ R t, P ≤ 96 * (B.card : ℤ) * t^2 ∧
        ∀ s : ℤ, 0 < s → (p : ℤ)^2 * (B.card : ℤ) < s^2 →
          let X := A.filter fun x => s ≤ ∑ h ∈ B, I h x
          ((X.card : ℤ) * s^4)^j ≤ ((L : ℤ) * (p : ℤ)^8 * (B.card : ℤ)^2)^j * (p : ℤ)


theorem bounded_prime_budget (p:ℕ) [Fact p.Prime] (hp:p<226492416)
    (A:Finset (Fin 4→ZMod p)) (B:Finset ((Fin 4→ZMod p)×ZMod p)):
    (A.card:ℤ)*(B.card:ℤ)^2≤((226492416^6:ℕ):ℤ)*(p:ℤ)^8:=by
  have hA:A.card≤p^4:=by simpa [ZMod.card] using card_le_univ A
  have hB:B.card≤p^5:=by
    simpa [Fintype.card_prod,ZMod.card,pow_succ] using card_le_univ B
  have h1:(A.card:ℤ)≤(p:ℤ)^4:=by exact_mod_cast hA
  have h2:(B.card:ℤ)≤(p:ℤ)^5:=by exact_mod_cast hB
  have h3:((B.card:ℤ)^2)≤(p:ℤ)^10:=by
    simpa only [←pow_mul] using pow_le_pow_left₀ (show 0≤(B.card:ℤ) by positivity) h2 2
  have h4:=mul_le_mul h1 h3 (show 0≤(B.card:ℤ)^2 by positivity)
    (show 0≤(p:ℤ)^4 by positivity)
  have hp':(p:ℤ)≤226492416:=by exact_mod_cast hp.le
  have h5:((p:ℤ)^6)≤226492416^6:=pow_le_pow_left₀ (by positivity) hp' 6
  have h6:=mul_le_mul_of_nonneg_right h5 (show 0≤(p:ℤ)^8 by positivity)
  calc
    _≤(p:ℤ)^4*(p:ℤ)^10:=h4
    _=(p:ℤ)^6*(p:ℤ)^8:=by rw [←pow_add,←pow_add]
    _≤226492416^6*(p:ℤ)^8:=h6
    _=(((226492416^6:ℕ):ℤ))*(p:ℤ)^8:=by norm_num

/- Handle bounded primes, then use the verified near-full signed missing-mass
bound. Both open children retain the exact original diffuse hypotheses. -/
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.H1
  intro j hj
  obtain ⟨L1,hL1,f1⟩:=h1 j hj
  obtain ⟨L2,hL2,f2⟩:=h2 j hj
  let L:=226492416^6+1+L1+L2
  refine ⟨L,by unfold L;omega,?_⟩
  intro p inst A hcap hlarge hp I D P R good t ht hm hs hvar hnc hlo
  have ht0:0<t:=by have :=ht.1;omega
  have htn:t≤(A.card:ℤ):=ht.2.1
  have hmass:P≤64*((R t).card:ℤ)*t^2:=ht.2.2
  by_cases hpSmall:p<226492416
  · have hb:=bounded_prime_budget p hpSmall A (R t)
    have h96:P≤96*((R t).card:ℤ)*t^2:=by
      nlinarith only [hmass,show 0≤((R t).card:ℤ)*t^2 by positivity]
    refine ⟨R t,Subset.rfl,h96,?_⟩
    intro s hs hhigh X
    exact (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.bounded_tail p A (R t) (226492416^6) hb j s hs).trans
      (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p (226492416^6) L (by unfold L;omega) (R t) j)
  · have hpLarge:226492416≤p:=le_of_not_gt hpSmall
    have hp0:0<(p:ℚ):=by exact_mod_cast (by omega:0<p)
    have hn0:0<(A.card:ℚ):=by
      have hp2:2*(p:ℤ)^2>0:=by positivity
      have hn':0<(A.card:ℤ):=lt_of_lt_of_le hp2 hlarge
      exact_mod_cast hn'
    have htq:0<(t:ℚ):=by exact_mod_cast ht0
    have hsRat:(A.card:ℚ)^2≤384*(p:ℚ)^3*(t:ℚ):=by exact_mod_cast hs
    have hvarRat:(p:ℚ)*(A.card:ℚ)≤73728*(t:ℚ)^2:=by exact_mod_cast hvar
    have hscale:2*(A.card:ℚ)≤(p:ℚ)*(t:ℚ):=by
      rcases scale_or_small (p:ℚ) (A.card:ℚ) (t:ℚ) hp0 hn0 htq hsRat hvarRat with h|h
      · exact h
      · exact False.elim (hpSmall (by exact_mod_cast h))
    have hscaleInt:2*(A.card:ℤ)≤(p:ℤ)*t:=by exact_mod_cast hscale
    by_cases hsolved:∃ r W,HalfOccupied p A t r W∧TinyMissing p A t r W
    · obtain ⟨r,W,hhalf,htiny⟩:=hsolved
      obtain ⟨hr,hW,hfull⟩:=hhalf
      have hc:IsCap A:=OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.canonical_isCap p A hcap
      have hn:2*p^2≤A.card:=by exact_mod_cast hlarge
      obtain ⟨B,hB,hBm,hBT⟩:=canonical_low_score_branch p A hc t ht0 hp hn htn hscale hmass W r hr hW hfull htiny
      refine ⟨B,hB,hBm,?_⟩
      intro s hs hhigh X
      have h:=hBT j s hs
      exact h.trans (by simpa only [Nat.cast_one,one_mul] using
        (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p 1 L (by unfold L;omega) B j))
    · by_cases hhalf:∃ r W,HalfOccupied p A t r W
      · have hholes:∀ r W,HalfOccupied p A t r W→LargeMissing p A t r W:=by
          intro r W hW
          unfold LargeMissing
          apply lt_of_not_ge
          intro hle
          exact hsolved ⟨r,W,hW,hle⟩
        obtain ⟨B,hB,hBm,hBT⟩:=f1 p A hcap hlarge hp t ht hm hs hvar hnc hlo hpLarge hscaleInt hhalf hholes
        refine ⟨B,hB,hBm,?_⟩
        intro s hs hhigh X
        exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p L1 L (by unfold L;omega) B j)
      · have hbelow:∀ r (W:Submodule (ZMod p) (Module.Dual (ZMod p) (AV (ZMod p)))),
            (r=3∨r=4)→Module.finrank (ZMod p) W=r→
            2*((Rsub p A t W).card:ℚ)<(p:ℚ)^r-1:=by
          intro r W hr hW
          apply lt_of_not_ge
          intro hh
          exact hhalf ⟨r,W,hr,hW,hh⟩
        obtain ⟨B,hB,hBm,hBT⟩:=f2 p A hcap hlarge hp t ht hm hs hvar hnc hlo hpLarge hscaleInt hbelow
        refine ⟨B,hB,hBm,?_⟩
        intro s hs hhigh X
        exact (hBT s hs hhigh).trans (OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1.enlarge_tail_constant p L2 L (by unfold L;omega) B j)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R3_H2_R1_H1_R1
