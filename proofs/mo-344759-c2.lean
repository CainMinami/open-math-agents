import OMAStatements.S_mo_344759_c2
namespace OMA.S_mo_344759_c2
noncomputable section
open Submodule
variable {n : ℕ}

private def restrictOne (L : (ℝ × P n) →ₗ[ℝ] ℝ) : P n →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x => L (1,x)) (L.comp (LinearMap.inr ℝ ℝ (P n))) 0 (by
    intro x
    change L (1,x) = L (0,x - 0) + L (1,0)
    rw [← map_add]
    simp)

private lemma localExt (S : Set (P n)) (hc : Convex ℝ S) (u : P n → ℝ)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      u (a • x + b • y) = a * u x + b * u y) :
    ∃ f : P n →ᵃ[ℝ] ℝ, ∀ x ∈ S, f x = u x := by
  obtain h | ⟨o,ho⟩ := S.eq_empty_or_nonempty
  · subst S
    exact ⟨0, by simp⟩
  let G := fun x : P n => (((1 : ℝ),x),u x)
  let C := fun z => ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ S, z = a • G x
  have cz : C 0 := ⟨0, le_rfl, o, ho, by simp⟩
  have cs : ∀ {z} {t : ℝ}, 0 ≤ t → C z → C (t • z) := by
    rintro z t ht ⟨a,ha,x,hx,rfl⟩
    exact ⟨t*a,mul_nonneg ht ha,x,hx,smul_smul _ _ _⟩
  have ca : ∀ {z w}, C z → C w → C (z+w) := by
    rintro z w ⟨a,ha,x,hx,rfl⟩ ⟨b,hb,y,hy,rfl⟩
    by_cases e : a+b = 0
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      simpa [h1,h2] using cz
    have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm e)
    have p := div_nonneg ha hp.le
    have q := div_nonneg hb hp.le
    have r : a/(a+b)+b/(a+b)=1 := by rw [← add_div, div_self e]
    refine ⟨a+b,hp.le,_,hc hx hy p q r,?_⟩
    have eg : G ((a/(a+b)) • x + (b/(a+b)) • y) =
        (a/(a+b)) • G x + (b/(a+b)) • G y := by
      simp [G, Prod.smul_mk, Prod.mk_add_mk, r, hu x hx y hy _ _ p q r]
    rw [eg, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ e, mul_div_cancel₀ _ e]
  let W := span ℝ (G '' S)
  have diff : ∀ z ∈ W, ∃ v w, C v ∧ C w ∧ z = v-w := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,hx,rfl⟩ := hz
      exact ⟨G x,0,⟨1,zero_le_one,x,hx,by simp⟩,cz,by simp⟩
    | zero => exact ⟨0,0,cz,cz,by simp⟩
    | add z w _ _ ih jh =>
      obtain ⟨v,t,hv,ht,rfl⟩ := ih
      obtain ⟨s,r,hs,hr,rfl⟩ := jh
      exact ⟨_,_,ca hv hs,ca ht hr,by abel⟩
    | smul a z _ ih =>
      obtain ⟨v,t,hv,ht,rfl⟩ := ih
      rcases le_total 0 a with h|h
      · exact ⟨_,_,cs h hv,cs h ht,smul_sub _ _ _⟩
      · exact ⟨_,_,cs (neg_nonneg.mpr h) ht,cs (neg_nonneg.mpr h) hv,by
          rw [smul_sub,neg_smul,neg_smul]; abel⟩
  have nv : ((0,1) : (ℝ × P n) × ℝ) ∉ W := by
    intro h
    obtain ⟨_,_,⟨a,ha,x,_,rfl⟩,⟨b,hb,y,_,rfl⟩,e⟩ := diff _ h
    have e1 := congrArg (fun z => z.1.1) e
    have e2 := congrArg (fun z => z.1.2) e
    have e3 := congrArg Prod.snd e
    simp [G] at e1 e2 e3
    have ab : a = b := by linarith
    subst b
    by_cases h0 : a = 0
    · simp [h0] at e3
    have xy : x = y := smul_right_injective _ h0 (sub_eq_zero.mp e2.symm)
    simp [xy] at e3
  obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem nv
  refine ⟨restrictOne ((- (L (0,1))⁻¹) • (L.comp (LinearMap.inl ℝ (ℝ × P n) ℝ))), ?_⟩
  intro x hx
  have h : L (G x) = 0 := hL (subset_span (Set.mem_image_of_mem G hx))
  rw [show G x = ((1,x),0) + u x • ((0,1) : (ℝ × P n) × ℝ) by simp [G],
    map_add,map_smul,smul_eq_mul] at h
  change -(L (0,1))⁻¹ * L ((1,x),0) = u x
  field_simp
  linarith

variable {A : Set (Set (P n))} {B : Set (P n)}

private def reachable (A : Set (Set (P n))) (B : Set (P n)) :
    Submodule ℝ (P n →₀ ℝ) where
  carrier := {w | Reach A B w}
  zero_mem' := Reach.start
  add_mem' := by
    intro v w hv hw
    change Reach A B v at hv
    change Reach A B w at hw
    change Reach A B (v+w)
    induction hw with
    | start => simpa using hv
    | pin _ hx c ih => rw [← add_assoc]; exact ih.pin hx c
    | split _ hs hx hy ha hb hab c ih =>
      rw [← add_assoc]; exact ih.split hs hx hy ha hb hab c
  smul_mem' := by
    intro t w hw
    change Reach A B w at hw
    change Reach A B (t • w)
    induction hw with
    | start => rw [smul_zero]; exact Reach.start
    | pin _ hx c ih => rw [smul_add,smul_smul]; exact ih.pin hx _
    | split _ hs hx hy ha hb hab c ih =>
      rw [smul_add,smul_smul]; exact ih.split hs hx hy ha hb hab _

private lemma interpolate (hi : LinearIndependent ℝ (fun x : B => ((1 : ℝ), x.val)))
    (u : P n → ℝ) : ∃ g : P n →ᵃ[ℝ] ℝ, ∀ x ∈ B, g x = u x := by
  let v := fun x : B => ((1 : ℝ), x.val)
  obtain ⟨L,hL⟩ := ((Finsupp.linearCombination ℝ (fun x : B => u x.val)).comp
    hi.repr).exists_extend
  refine ⟨restrictOne L, fun x hx => ?_⟩
  let i : B := ⟨x,hx⟩
  let w : span ℝ (Set.range v) := ⟨v i,subset_span (Set.mem_range_self i)⟩
  have h := LinearMap.congr_fun hL w
  rw [LinearMap.comp_apply, LinearMap.comp_apply,hi.repr_eq_single i w rfl,
    Finsupp.linearCombination_single,one_smul] at h
  exact h

private lemma combo (g : P n →ᵃ[ℝ] ℝ) (x y : P n) {a b : ℝ} (h : a+b=1) :
    g (a • x + b • y) = a * g x + b * g y := by
  simpa only [AffineMap.lineMap_apply_module, show 1-b=a by linarith, smul_eq_mul]
    using g.apply_lineMap x y b

end
end OMA.S_mo_344759_c2
open OMA.S_mo_344759_c2 Submodule

theorem OMA.solution : type_of% @OMA.S_mo_344759_c2.main := by
  classical
  intro n A hc
  constructor
  · intro ext
    let v := fun x : ↥(⋃₀ A) => ((1 : ℝ), x.val)
    obtain ⟨κ,i,_,hs,hi⟩ := exists_linearIndependent' ℝ v
    let z := fun j : κ => (i j).val
    let B := Set.range z
    have : Finite κ := hi.finite
    have sub : B ⊆ ⋃₀ A := by
      rintro _ ⟨j,rfl⟩
      exact (i j).property
    have ind : LinearIndependent ℝ (fun x : B => ((1 : ℝ), x.val)) := by
      choose t ht using fun x : B => (show ∃ j, z j = x.val from x.property)
      have inj : Function.Injective t := by
        intro x y e
        exact Subtype.ext ((ht x).symm.trans ((congrArg z e).trans (ht y)))
      rw [show (fun x : B => ((1 : ℝ), x.val)) = (v ∘ i) ∘ t from ?_ ]
      · exact hi.comp t inj
      funext x
      exact Prod.ext rfl (ht x).symm
    refine ⟨B,Set.finite_range z,sub,ind,?_⟩
    intro x hx
    change unitMass x ∈ reachable A B
    by_contra bad
    obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem bad
    let u := fun y => L (unitMass y)
    have loc : ∀ S : A, ∃ f : P n →ᵃ[ℝ] ℝ, ∀ y ∈ S.val, f y = u y := by
      intro S
      apply localExt S.val (hc _ S.property)
      intro y hy w hw a b ha hb hab
      have e := Reach.split (Reach.start (A := A) (B := B)) S.property hy hw ha hb hab 1
      rw [one_smul,zero_add] at e
      have he := LinearMap.mem_ker.mp (hL e)
      rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
      exact (sub_eq_zero.mp he).symm
    choose f hf using loc
    obtain ⟨g,hg⟩ := ext f (fun s t y hy ht => (hf s y hy).trans (hf t y ht).symm)
    have gu : ∀ y ∈ ⋃₀ A, g y = u y := by
      rintro y ⟨s,hs,hy⟩
      exact (hg ⟨s,hs⟩ y hy).trans (hf ⟨s,hs⟩ y hy)
    let D : (ℝ × P n) →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ (P n)).smulRight (g 0) + g.linear.comp (LinearMap.snd ℝ ℝ (P n))
    have dg : ∀ y : P n, D (1,y) = g y := by
      intro y
      change (1 : ℝ) • g 0 + g.linear y = g y
      rw [one_smul,add_comm]
      exact (congrFun g.decomp y).symm
    have le : span ℝ (Set.range (v ∘ i)) ≤ LinearMap.ker D := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change D (1,z j) = 0
      rw [dg,gu _ (i j).property]
      have e := Reach.pin (Reach.start (A := A) (B := B)) (Set.mem_range_self (f := z) j) 1
      rw [one_smul,zero_add] at e
      exact hL e
    rw [hs] at le
    apply hn
    change u x = 0
    rw [← gu x hx,← dg]
    exact le (subset_span (Set.mem_range_self (f := v) ⟨x,hx⟩))
  · rintro ⟨B,_,sub,ind,gen⟩ f compat
    let u := fun x : P n => if h : x ∈ ⋃₀ A then
      f ⟨h.choose,h.choose_spec.1⟩ x else 0
    have uf : ∀ S : A, ∀ x ∈ S.val, u x = f S x := by
      intro S x hx
      have h : x ∈ ⋃₀ A := ⟨_,S.property,hx⟩
      unfold u
      rw [dif_pos h]
      exact compat _ S x h.choose_spec.2 hx
    obtain ⟨g,hg⟩ := interpolate ind u
    let L := Finsupp.linearCombination ℝ (fun y => u y - g y)
    have ev : ∀ y, L (unitMass y) = u y - g y := by
      intro y
      simp [unitMass,L]
    have inv : ∀ w, Reach A B w → L w = 0 := by
      intro w hw
      induction hw with
      | start => exact map_zero L
      | pin _ hx c ih => simp [map_add,map_smul,ih,ev,hg _ hx]
      | @split w _ S hs x y hx hy a b ha hb hab c ih =>
        have hxy := hc S hs hx hy ha hb hab
        rw [map_add,ih,map_smul,map_sub,map_add,map_smul,map_smul,ev,ev,ev,
          uf ⟨S,hs⟩ _ hx,uf ⟨S,hs⟩ _ hy,uf ⟨S,hs⟩ _ hxy,
          combo (f ⟨S,hs⟩) x y hab,combo g x y hab]
        simp only [smul_eq_mul]
        ring
    refine ⟨g,fun S x hx => ?_⟩
    have e := inv _ (gen x ⟨_,S.property,hx⟩)
    rw [ev,uf S x hx] at e
    exact (sub_eq_zero.mp e).symm
