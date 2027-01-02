import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1

-- Reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H4.R1 of step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H4
-- Credit: @0thomas

/- This uses the projection and width lemmas of #423532, over the earlier
reductions of @bigdog69-lab (#400483) and @mrjohnson27. A fixed-support
finite-dimensional maximization turns the mixed test into two projected
tests with explicit orbital bounds. The variables a and b are masses, not
amplitudes. The vacant projection has mass a and the occupied one mass b. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset ExteriorCuts
namespace CriticalPurity

/- Maximize on a fixed face. All variations used below remain on that face. -/
theorem face_max {k d : ℕ} (U : (Fin (k+k) → Fin d) → ℂ)
    (hu : Antisymmetric U) (hn : ∑ f, ‖U f‖^2 = 1) :
    ∃ V : (Fin (k+k) → Fin d) → ℂ, Antisymmetric V ∧ (∑ f, ‖V f‖^2) = 1 ∧
      (∀ f, U f = 0 → V f = 0) ∧ purity U ≤ purity V ∧
      ∀ X : (Fin (k+k) → Fin d) → ℂ, Antisymmetric X →
        (∀ f, V f = 0 → X f = 0) → purity X ≤ purity V * (∑ f, ‖X f‖^2)^2 := by
  classical
  let S := {V : (Fin (k+k) → Fin d) → ℂ |
    Antisymmetric V ∧ (∑ f, ‖V f‖^2) = 1 ∧ (∀ f, U f = 0 → V f = 0)}
  have hc : IsClosed S := by
    refine IsClosed.inter ?_ (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_)
    · change IsClosed {V : (Fin (k+k) → Fin d) → ℂ | Antisymmetric V}
      unfold Antisymmetric
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro σ
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro f
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · change IsClosed {V : (Fin (k+k) → Fin d) → ℂ | ∀ f, U f = 0 → V f = 0}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro f
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro _
      exact isClosed_eq (by fun_prop) continuous_const
  have hs : IsCompact S := by
    apply (isCompact_closedBall (0 : (Fin (k+k) → Fin d) → ℂ) 1).of_isClosed_subset hc
    intro V hV
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro f
    have hh := single_le_sum (f := fun i => ‖V i‖^2) (fun i _ => sq_nonneg _) (mem_univ f)
    rw [hV.2.1] at hh
    nlinarith
  have hp : Continuous (fun V : (Fin (k+k) → Fin d) → ℂ => purity V) := by
    unfold purity rdm
    fun_prop
  have hU : U ∈ S := ⟨hu,hn,fun _ h => h⟩
  obtain ⟨V,hV,hm⟩ := hs.exists_isMaxOn ⟨U,hU⟩ hp.continuousOn
  refine ⟨V,hV.1,hV.2.1,hV.2.2,hm hU,?_⟩
  intro X hx hsub
  by_cases he : ∃ f, X f ≠ 0
  · obtain ⟨f,hf⟩ := he
    let a := ∑ i, ‖X i‖^2
    have ha : 0 < a := mass_pos X hf
    let c : ℂ := ((Real.sqrt a:ℝ):ℂ)⁻¹
    have hca : ‖c‖^2 = a⁻¹ := inv_mass a ha
    have h' : (fun i => c * X i) ∈ S := by
      refine ⟨scale_anti X hx c,?_,?_⟩
      · rw [mass_scale,hca]
        exact inv_mul_cancel₀ ha.ne'
      · intro i hi
        exact mul_eq_zero_of_right c (hsub i (hV.2.2 i hi))
    have ht : purity (fun i => c * X i) ≤ purity V := hm h'
    rw [normalize_purity,hca,inv_pow,← div_eq_inv_mul] at ht
    exact (div_le_iff₀ (pow_pos ha 2)).mp ht
  · push Not at he
    simp [purity,rdm,he]


/- Remove an orbital on which the vector vanishes. The two traces, including
the internal summation in each matrix entry, are unchanged. -/
theorem omit_vacant {k d : ℕ} (U : (Fin (k+k) → Fin d) → ℂ)
    (hu : Antisymmetric U) (hn : ∑ f, ‖U f‖^2 = 1) (z : Fin d)
    (hno : ∀ f, U f ≠ 0 → z ∉ univ.image f) :
    ∃ e < d, ∃ V : (Fin (k+k) → Fin e) → ℂ, Antisymmetric V ∧
      (∑ f, ‖V f‖^2) = 1 ∧ purity V = purity U := by
  classical
  let S := univ.erase z
  let j : Fin #S → Fin d := fun i => (S.equivFin.symm i).val
  have hj : Function.Injective j := by
    intro x y he
    exact S.equivFin.symm.injective (Subtype.ext he)
  have miss {m : ℕ} (I : Fin m → Fin d)
      (hi : I ∉ Set.range (fun F : Fin m → Fin #S => j ∘ F)) :
      z ∈ univ.image I := by
    by_contra hb
    have hc (i) : I i ∈ S := mem_erase.mpr
      ⟨fun h => hb (mem_image.mpr ⟨i,mem_univ _,h⟩),mem_univ _⟩
    apply hi
    refine ⟨fun i => S.equivFin ⟨I i,hc i⟩,?_⟩
    funext i
    simp [j]
  have lift_sum {m : ℕ} {R : Type} [AddCommMonoid R]
      (g : (Fin m → Fin d) → R) (hg : ∀ I, z ∈ univ.image I → g I = 0) :
      ∑ I : Fin m → Fin #S, g (j ∘ I) = ∑ I, g I :=
    Fintype.sum_of_injective (fun I => j ∘ I) hj.comp_left _ g
      (fun I hi => hg I (miss I hi)) (fun _ => rfl)
  let V := fun I : Fin (k+k) → Fin #S => U (j ∘ I)
  have ze I (hi : z ∈ univ.image I) : U I = 0 :=
    Classical.byContradiction fun h => hno I h hi
  have app (I L : Fin k → Fin #S) :
      j ∘ Fin.append I L = Fin.append (j ∘ I) (j ∘ L) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  have entry (I J : Fin k → Fin #S) :
      rdm V I J = rdm U (j ∘ I) (j ∘ J) := by
    simp only [rdm,V,app]
    apply lift_sum (fun L => U (Fin.append (j ∘ I) L) * star (U (Fin.append (j ∘ J) L)))
    intro L hl
    rw [ze _ (by rw [image_append]; exact mem_union_right _ hl),zero_mul]
  have hd : #S < d := by
    simpa [S] using card_erase_lt_of_mem (mem_univ z)
  refine ⟨#S,hd,V,?_,?_,?_⟩
  · intro σ f
    exact hu σ (j ∘ f)
  · refine Eq.trans (lift_sum (fun f => ‖U f‖^2) ?_) hn
    intro I hi
    simp [ze I hi]
  · have row (I : Fin k → Fin d) :
        (∑ J : Fin k → Fin #S, ‖rdm U I (j ∘ J)‖^2) = ∑ J, ‖rdm U I J‖^2 := by
      apply lift_sum (fun J => ‖rdm U I J‖^2)
      intro J hj'
      simp [vacant_rdm z U hno I J (Or.inr hj')]
    simp only [purity,entry,row]
    apply lift_sum (fun I => ∑ J, ‖rdm U I J‖^2)
    intro I hi
    apply sum_eq_zero
    intro J _
    simp [vacant_rdm z U hno I J (Or.inl hi)]


/- An interior contact of two quadratics forces their linear terms to agree.
The test point is chosen explicitly so that no differentiability is needed. -/
theorem tangent {M a b P Q Z : ℝ} (hab : a+b=1) (hm : M=P+Q+2*Z)
    (test : ∀ t : ℝ, 0 ≤ t → t^2*P+Q+2*t*Z ≤ M*(t*a+b)^2) :
    P+Z = M*a ∧ Q+Z = M*b := by
  let L := P+Z-M*a
  let D := M*a^2-P
  have h (s : ℝ) (hs : -1 ≤ s) : 0 ≤ s^2*D - 2*s*L := by
    have hu := test (s+1) (by linarith)
    rw [add_mul,one_mul,add_assoc (s*a) a b,hab] at hu
    unfold D L
    linear_combination hu + hm
  have hz : L = 0 := by
    by_contra hl
    let N := |D| + |L| + 1
    have hn : 0 < N := by unfold N; positivity
    have hs : -1 ≤ L/N := by
      apply (le_div_iff₀ hn).mpr
      unfold N
      linarith [neg_le_abs L,abs_nonneg D]
    have ht : 0 ≤ L^2 * (D - 2*N) := by
      calc
        _ ≤ ((L/N)^2 * D - 2*(L/N)*L)*N^2 :=
          mul_nonneg (h _ hs) (sq_nonneg _)
        _ = _ := by field_simp
    have hneg : D - 2*N < 0 := by
      unfold N
      linarith [le_abs_self D,abs_nonneg D,abs_nonneg L]
    exact ht.not_gt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hl) hneg)
  have he : P+Z=M*a := sub_eq_zero.mp hz
  exact ⟨he,by linear_combination -hm - he - M * hab⟩

theorem contact {k d : ℕ} (z : Fin d) (X Y : (Fin (k+k) → Fin d) → ℂ)
    (hx : Antisymmetric X) (hy : Antisymmetric Y)
    (hno : ∀ f, X f ≠ 0 → z ∉ univ.image f)
    (has : ∀ f, Y f ≠ 0 → z ∈ univ.image f)
    (hn : ∑ f, ‖(X+Y) f‖^2 = 1)
    (hmax : ∀ V : (Fin (k+k) → Fin d) → ℂ, Antisymmetric V →
      (∀ f, (X+Y) f = 0 → V f = 0) → purity V ≤ purity (X+Y)*(∑ f, ‖V f‖^2)^2) :
    let B : ℝ := ((k+k).choose k : ℝ)
    let M := B * purity (X+Y)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    P+Z = M*a ∧ Q+Z = M*b := by
  intro B M a b P Q Z
  rw [split_mass z X Y hno has] at hn
  apply tangent hn
  · unfold M P Q Z
    rw [split_purity z X Y hx hy hno has]
    ring
  intro t ht
  let c : ℂ := ↑(Real.sqrt t)
  have hc : ‖c‖^2=t := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht]
  let U := fun f => c * X f
  let V := fun f => (1:ℂ) * Y f
  have ha : Antisymmetric U := scale_anti X hx c
  have hb : Antisymmetric V := scale_anti Y hy 1
  have h₁ : ∀ f, U f ≠ 0 → z ∉ univ.image f := fun f h => hno f (right_ne_zero_of_mul h)
  have h₂ : ∀ f, V f ≠ 0 → z ∈ univ.image f := fun f h => has f (right_ne_zero_of_mul h)
  have hs : Antisymmetric (U + V) := by
    intro σ f
    rw [Pi.add_apply,Pi.add_apply,ha,hb,mul_add]
  have sub : ∀ f, (X+Y) f = 0 → (U+V) f = 0 := by
    intro f hf
    rw [Pi.add_apply] at hf
    have hz : X f = 0 := by
      by_contra h
      have hyz : Y f = 0 := Classical.byContradiction (fun g => hno f h (has f g))
      exact h (by simpa [hyz] using hf)
    have hyz : Y f = 0 := by simpa [hz] using hf
    simp [U,V,hz,hyz]
  have hh := hmax (U+V) hs sub
  rw [split_mass z U V h₁ h₂,split_purity z U V ha hb h₁ h₂] at hh
  unfold U V at hh
  rw [mass_scale,mass_scale,normalize_purity,normalize_purity,cross_scale,hc,norm_one] at hh
  have hB : 0 ≤ B := by unfold B; positivity
  unfold M P Q Z
  linear_combination B * hh


/- A projection of small weight is particularly restrictive. Write e = M-1.
Then (b+e)² ≤ 2Q and b² ≥ e²+2ea, with the symmetric estimates as well. -/
theorem one_side {a b P Q Z e : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he : 0 < e)
    (hab : a+b=1) (hp : P ≤ a^2) (hq : 0 ≤ Q)
    (hu : P+Z = (1+e)*a) (hv : Q+Z = (1+e)*b)
    (hcs : Z^2 ≤ 2*P*Q) :
    a*b < Z ∧ (b+e)^2 ≤ 2*Q ∧ e^2+2*e*a ≤ b^2 := by
  have hl : a*(b+e) ≤ Z := by linear_combination hp - hu + a * hab
  have hy : (b+e)^2 ≤ 2*Q := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    calc
      _ = (a*(b+e))^2 := (mul_pow _ _ _).symm
      _ ≤ Z^2 := pow_le_pow_left₀ (by positivity) hl _
      _ ≤ 2*P*Q := hcs
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hp hq]
  refine ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) ha) hl,hy,?_⟩
  have hdiff : b^2-Q = a^2-P+e*(a-b) := by
    linear_combination hu - hv + (b-a)*hab
  nlinarith only [hdiff,hp,hy]

theorem rank_obstruction {d n b e : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (he : 0 < e) (hw : e^2+2*e*(1-b) ≤ b^2) (hmin : d*b ≤ n) :
    e^2*d^2+2*e*d*(d-n) ≤ n^2 := by
  have h := mul_le_mul_of_nonneg_left hw (sq_nonneg d)
  have h' := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 2*e*d by positivity)
  have h'' := pow_le_pow_left₀ (mul_nonneg hd hb) hmin 2
  nlinarith only [h,h',h'']

theorem occupations {n d : ℕ} (U : (Fin n → Fin d) → ℂ)
    (hu : Antisymmetric U) (hn : ∑ f, ‖U f‖^2 = 1) :
    (∑ z : Fin d, ∑ f, ‖if z ∈ univ.image f then U f else 0‖^2) = (n:ℝ) := by
  classical
  rw [sum_comm]
  have term (f : Fin n → Fin d) :
      (∑ z : Fin d, ‖if z ∈ univ.image f then U f else 0‖^2) = (n:ℝ)*‖U f‖^2 := by
    by_cases h : U f = 0
    · simp [h]
    have hi : Function.Injective f := by
      intro i j hh
      by_contra hij
      exact h (FermionReduction.zero_of_repeat hu _ hij hh)
    have hx : univ.filter (fun z => z ∈ univ.image f) = univ.image f := by ext; simp
    simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (show 2 ≠ (0:ℕ) by decide),
      ← sum_filter,hx,sum_const,card_image_of_injective _ hi,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [term]
  rw [← mul_sum,hn,mul_one]


/- Simultaneous criticality holds on every genuine orbital split. The strictly
occupied coordinates, including those with b = 1, all contribute to the rank. -/
set_option maxHeartbeats 1300000 in
theorem critical {k d : ℕ} (U : (Fin (k+k) → Fin d) → ℂ)
    (hu : Antisymmetric U) (hn : ∑ f, ‖U f‖^2=1)
    (hmin : ∀ X : (Fin (k+k) → Fin d) → ℂ, Antisymmetric X → (∃ i, X i ≠ 0) →
      (univ.filter (fun f => X f ≠ 0)) ⊂ (univ.filter (fun f => U f ≠ 0)) →
      ((k+k).choose k : ℝ) * purity X ≤ (∑ f, ‖X f‖^2)^2)
    (hmax : ∀ V : (Fin (k+k) → Fin d) → ℂ, Antisymmetric V →
      (∀ f, U f = 0 → V f = 0) → purity V ≤ purity U*(∑ f, ‖V f‖^2)^2)
    (e : ℝ) (he : 0 < e) (hval : ((k+k).choose k : ℝ)*purity U = 1+e)
    (z : Fin d) (used : ∃ J, U J ≠ 0 ∧ z ∈ univ.image J) :
    let X := fun f => if z ∉ univ.image f then U f else 0
    let Y := fun f => if z ∈ univ.image f then U f else 0
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := ∑ f, ‖X f‖^2
    let b := ∑ f, ‖Y f‖^2
    let P := B * purity X
    let Q := B * purity Y
    let Z := 2*B*(∑ I, ∑ J, (rdm X I J * star (rdm Y I J)).re)
    a+b=1 ∧ 0<b ∧ (0<a →
      (P ≤ a^2 ∧ Q ≤ b^2 ∧ b*(P+Z) = a*(Q+Z) ∧ a*b < Z ∧
      a^2 < 2*P ∧ b^2 < 2*Q ∧
      (∃ I J K L : Fin k → Fin d, X (Fin.append I J) ≠ 0 ∧
        Y (Fin.append I K) ≠ 0 ∧ Y (Fin.append J L) ≠ 0)) ∧
      P+Z = (1+e)*a ∧ Q+Z = (1+e)*b ∧
      (a+e)^2 ≤ 2*P ∧ (b+e)^2 ≤ 2*Q ∧ e^2+2*e*a ≤ b^2 ∧ e^2+2*e*b ≤ a^2) := by
  intro X Y B a b P Q Z
  obtain ⟨J,hj,hzj⟩ := used
  have hx : Antisymmetric X := projection (fun S => z ∉ S) U hu
  have hy : Antisymmetric Y := projection (fun S => z ∈ S) U hu
  have yj : Y J ≠ 0 := by unfold Y; rwa [if_pos hzj]
  have hno : ∀ f, X f ≠ 0 → z ∉ univ.image f := by
    intro f hf hf'
    exact hf (if_neg (not_not.mpr hf'))
  have has : ∀ f, Y f ≠ 0 → z ∈ univ.image f := by
    intro f hf
    by_contra hf'
    exact hf (if_neg hf')
  have eq : X + Y = U := by
    funext f
    simp only [Pi.add_apply,X,Y]
    by_cases hz : z ∈ univ.image f
    · simp only [if_neg (not_not.mpr hz),if_pos hz,zero_add]
    · simp only [if_neg hz, if_pos hz, add_zero]
  have hab : a+b=1 := (split_mass z X Y hno has).symm.trans (by rw [eq,hn])
  have hb : 0<b := mass_pos Y yj
  refine ⟨hab,hb,?_⟩
  intro ha
  have hex : ∃ I, X I ≠ 0 := by
    by_contra! h
    simp [a,h] at ha
  obtain ⟨I,xi⟩ := hex
  have hzi := hno I xi
  have hi : U I ≠ 0 := by simpa only [X,if_pos hzi] using xi
  have hs : P ≤ a^2 := hmin X hx ⟨I,xi⟩ (smaller (fun S => z ∉ S) U hj (not_not.mpr hzj))
  have ht : Q ≤ b^2 := hmin Y hy ⟨J,yj⟩ (smaller (fun S => z ∈ S) U hi hzi)
  have hc : Z^2 ≤ 2*P*Q := by
    have hh := overlap_bound z X Y hy hno has
    unfold Z P Q
    linear_combination 2*B^2 * hh
  have hp : 0 ≤ P := by unfold P B purity; positivity
  have hq : 0 ≤ Q := by unfold Q B purity; positivity
  have hm : B * purity (X+Y) = 1+e := by rw [eq]; exact hval
  have ho : P+Z = (1+e)*a ∧ Q+Z = (1+e)*b := by
    rw [← hm]
    exact contact z X Y hx hy hno has (by rw [eq,hn]) (by rw [eq]; exact hmax)
  obtain ⟨hot,hq',hr⟩ := one_side ha hb.le he hab hs hq ho.1 ho.2 hc
  obtain ⟨_,hp',hr'⟩ := one_side hb ha.le he (by linarith : b+a=1) ht hp ho.2 ho.1
    (by nlinarith only [hc])
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  have hbig := large_overlap (a:=a) (b:=b) (B:=B) ha.le hb.le hB
    (show 0 ≤ purity Y by unfold purity; positivity) hs ht hot
  refine ⟨⟨hs,ht,?_,hot,?_,?_,double_cover z X Y hx hy hno has hbig⟩,
    ho.1,ho.2,hp',hq',hr,hr'⟩
  · rw [ho.1,ho.2]; ring
  · exact lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : a < a+e) ha.le (by decide)) hp'
  · exact lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : b < b+e) hb.le (by decide)) hq'


/- First minimize dimension, then minimize support, then maximize within
that support. These choices do not require a compactness assertion in
unbounded dimension. -/
theorem extremizer {k : ℕ}
    (bad : ∃ d : ℕ, ∃ U : (Fin (k+k) → Fin d) → ℂ, Antisymmetric U ∧
      (∑ f, ‖U f‖^2) = 1 ∧ 1 / ((k+k).choose k : ℝ) < purity U) :
    ∃ d : ℕ, ∃ U : (Fin (k+k) → Fin d) → ℂ, Antisymmetric U ∧
      (∑ f, ‖U f‖^2) = 1 ∧ 1 / ((k+k).choose k : ℝ) < purity U ∧
      (∀ z : Fin d, ∃ J, U J ≠ 0 ∧ z ∈ univ.image J) ∧
      (∀ X : (Fin (k+k) → Fin d) → ℂ, Antisymmetric X → (∃ i, X i ≠ 0) →
        (univ.filter (fun f => X f ≠ 0)) ⊂ (univ.filter (fun f => U f ≠ 0)) →
        ((k+k).choose k : ℝ) * purity X ≤ (∑ f, ‖X f‖^2)^2) ∧
      (∀ V : (Fin (k+k) → Fin d) → ℂ, Antisymmetric V →
        (∀ f, U f = 0 → V f = 0) → purity V ≤ purity U*(∑ f, ‖V f‖^2)^2) := by
  classical
  let d := Nat.find bad
  obtain ⟨Ψ,hΨ,hΨn,hΨb⟩ := Nat.find_spec bad
  obtain ⟨X,hx,hxn,hxb,_,hm⟩ := minimize Ψ hΨ hΨn hΨb
  obtain ⟨U,hu,hun,hsub,hge,hmax⟩ := face_max X hx hxn
  have hb := lt_of_lt_of_le hxb hge
  refine ⟨d,U,hu,hun,hb,?_,?_,hmax⟩
  · intro z
    by_contra! hno
    obtain ⟨s,hlt,V,hv,hvn,he⟩ := omit_vacant U hu hun z hno
    exact hlt.not_ge (Nat.find_min' bad (m:=s) ⟨V,hv,hvn,by rwa [he]⟩)
  · intro V hv he hs
    apply hm V hv he
    apply Finset.ssubset_of_ssubset_of_subset hs
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hf).2 (hsub f h)⟩


end CriticalPurity

open Finset ExteriorCuts CriticalPurity

namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1

/- The high-occupation test concerns at most 4k orbitals. The second test
compares two marginal deficits to tolerance δ. Each k and precision index
t has a finite dimension bound. No uniformity in k or t is assumed.
In both tests every orbital has positive occupation and each nontrivial
split satisfies a stationary equation. A least occupied orbital is used
for the conclusion. -/

/-- Dense case. Bound the occupied contribution at a least occupied orbital. -/
def H1 : Prop := ∀ d k : ℕ, 73 ≤ k → k+k+24 ≤ d → d ≤ 2*(k+k) →
    ∀ U : (Fin (k+k) → Fin d) → ℂ, Antisymmetric U → (∑ f, ‖U f‖^2) = 1 →
    (∃ r, r ≤ k ∧ Even r ∧ 24 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, U I ≠ 0 ∧ U J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    let X := fun z : Fin d => fun f => if z ∉ univ.image f then U f else 0
    let Y := fun z : Fin d => fun f => if z ∈ univ.image f then U f else 0
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := fun z => ∑ f, ‖X z f‖^2
    let b := fun z => ∑ f, ‖Y z f‖^2
    let P := fun z => B * purity (X z)
    let Q := fun z => B * purity (Y z)
    let Z := fun z => 2*B*(∑ I, ∑ J, (rdm (X z) I J * star (rdm (Y z) I J)).re)
    (∀ z, a z+b z=1 ∧ 0<b z ∧ (0<a z →
      P z ≤ (a z)^2 ∧ Q z ≤ (b z)^2 ∧ b z*(P z+Z z) = a z*(Q z+Z z) ∧
      a z*b z < Z z ∧ (a z)^2 < 2*P z ∧ (b z)^2 < 2*Q z ∧
      (∃ I J K L : Fin k → Fin d, X z (Fin.append I J) ≠ 0 ∧
        Y z (Fin.append I K) ≠ 0 ∧ Y z (Fin.append J L) ≠ 0))) →
    ∀ z : Fin d, (∀ w, b z ≤ b w) → 0<a z →
    a z ≤ b z → Q z + Z z ≤ b z

/-- Dilute case. Compare the deficits of the two projections to finite precision. -/
def H2 : Prop := ∀ d k t : ℕ, 73 ≤ k → k+k+24 ≤ d →
    let δ : ℝ := 1 / ((t:ℝ)+1)
    let n : ℝ := ↑(k+k)
    δ^2*(d:ℝ)^2+2*δ*d*(d-n) ≤ n^2 →
    ∀ U : (Fin (k+k) → Fin d) → ℂ, Antisymmetric U → (∑ f, ‖U f‖^2) = 1 →
    (∃ r, r ≤ k ∧ Even r ∧ 24 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, U I ≠ 0 ∧ U J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) →
    let X := fun z : Fin d => fun f => if z ∉ univ.image f then U f else 0
    let Y := fun z : Fin d => fun f => if z ∈ univ.image f then U f else 0
    let B : ℝ := ((k+k).choose k : ℝ)
    let a := fun z => ∑ f, ‖X z f‖^2
    let b := fun z => ∑ f, ‖Y z f‖^2
    let P := fun z => B * purity (X z)
    let Q := fun z => B * purity (Y z)
    let Z := fun z => 2*B*(∑ I, ∑ J, (rdm (X z) I J * star (rdm (Y z) I J)).re)
    (∀ z, a z+b z=1 ∧ 0<b z ∧ (0<a z →
      P z ≤ (a z)^2 ∧ Q z ≤ (b z)^2 ∧ b z*(P z+Z z) = a z*(Q z+Z z) ∧
      a z*b z < Z z ∧ (a z)^2 < 2*P z ∧ (b z)^2 < 2*Q z ∧
      (∃ I J K L : Fin k → Fin d, X z (Fin.append I J) ≠ 0 ∧
        Y z (Fin.append I K) ≠ 0 ∧ Y z (Fin.append J L) ≠ 0))) →
    ∀ z : Fin d, (∀ w, b z ≤ b w) → 0<a z →
    b z < a z →
    (∀ w, 0<a w → (a w+δ)^2 < 2*P w ∧ (b w+δ)^2 < 2*Q w) →
    (b z)^2-Q z ≤ (a z)^2-P z+δ*(a z-b z)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1.H4 := by
  classical
  intro dense dilute D k hk _ v R S hR hS hR' hS' _ _
  dsimp only
  intro _ _ _
  refine necessary (k:=k) (d:=D) ?_ v R S hR hS hR' hS'
  intro Ψ hΨ hΨn
  by_contra! hΨb
  obtain ⟨d,U,hu,hun,hbad,hused,hmin,hmax⟩ :=
    extremizer (k:=k) ⟨D,Ψ,hΨ,hΨn,hΨb⟩
  obtain ⟨r,hr,heven,ht,I,J,hi,hj,hs⟩ := obstruction U hu hun hbad
  have hw : 24 ≤ r+r := by
    by_contra! h
    exact ht.not_ge (test_23 (by omega : 61 ≤ k) (by omega : r+r ≤ 23) heven)
  have hcard := card_le_univ (univ.image I ∪ univ.image J)
  rw [Fintype.card_fin] at hcard
  have hd : k+k+24 ≤ d := by omega
  have hwide : (∃ r, r ≤ k ∧ Even r ∧ 24 ≤ r+r ∧ k < (r+r-1)*(r+r) ∧
      (k+k).choose (r+r) < (k+r).choose r * k.choose r ∧
      ∃ I J, U I ≠ 0 ∧ U J ≠ 0 ∧ k+k+(r+r) ≤ #(univ.image I ∪ univ.image J)) :=
    ⟨r,hr,heven,hw,forbidden_distance hr heven ht,ht,I,J,hi,hj,hs⟩
  let X := fun z : Fin d => fun f => if z ∉ univ.image f then U f else 0
  let Y := fun z : Fin d => fun f => if z ∈ univ.image f then U f else 0
  let B : ℝ := ((k+k).choose k : ℝ)
  let a := fun z => ∑ f, ‖X z f‖^2
  let b := fun z => ∑ f, ‖Y z f‖^2
  let P := fun z => B * purity (X z)
  let Q := fun z => B * purity (Y z)
  let Z := fun z => 2*B*(∑ I, ∑ J, (rdm (X z) I J * star (rdm (Y z) I J)).re)
  have hB : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  let e := B * purity U - 1
  have he : 0 < e := by
    have hh := (div_lt_iff₀ hB).mp hbad
    unfold e
    nlinarith
  have hv : B * purity U = 1+e := by unfold e; ring
  have hc := fun z => critical U hu hun hmin hmax e he hv z (hused z)
  have hall : (∀ z, a z+b z=1 ∧ 0<b z ∧ (0<a z →
      P z ≤ (a z)^2 ∧ Q z ≤ (b z)^2 ∧ b z*(P z+Z z) = a z*(Q z+Z z) ∧
      a z*b z < Z z ∧ (a z)^2 < 2*P z ∧ (b z)^2 < 2*Q z ∧
      (∃ I J K L : Fin k → Fin d, X z (Fin.append I J) ≠ 0 ∧
        Y z (Fin.append I K) ≠ 0 ∧ Y z (Fin.append J L) ≠ 0))) := by
    intro w
    exact ⟨(hc w).1,(hc w).2.1,fun h => ((hc w).2.2 h).1⟩
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨z,_,hz⟩ := exists_min_image univ b univ_nonempty
  have hleast : ∀ w, b z ≤ b w := fun w => hz w (mem_univ _)
  let n : ℝ := ↑(k+k)
  have hsmall : (d:ℝ)*b z ≤ n := by
    have h := sum_le_sum (s:=univ) (fun w _ => hleast w)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h.trans_eq (occupations U hu hun)
  have hdn : n < (d:ℝ) := by
    unfold n
    exact_mod_cast (show k+k<d by omega)
  have hab : a z+b z=1 := (hall z).1
  have hb : 0<b z := (hall z).2.1
  have ha : 0<a z := by
    have h : b z < 1 := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg d : (0:ℝ) ≤ d)
      rw [mul_one]
      exact hsmall.trans_lt hdn
    linarith
  obtain ⟨_,hP,hQ,_,_,hrank,_⟩ := (hc z).2.2 ha
  change P z+Z z = (1+e)*a z at hP
  change Q z+Z z = (1+e)*b z at hQ
  change e^2+2*e*a z ≤ (b z)^2 at hrank
  rcases le_or_gt (a z) (b z) with hdense|hsparse
  · have hsize : d ≤ 2*(k+k) := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 2*b z by linarith)
        (Nat.cast_nonneg d : (0:ℝ) ≤ d)
      have hh' : (d:ℝ) ≤ 2*n := by nlinarith only [hh,hsmall]
      unfold n at hh'
      exact_mod_cast hh'
    have h := dense d k hk hd hsize U hu hun hwide hall z hleast ha hdense
    change Q z+Z z ≤ b z at h
    nlinarith only [h,hQ,mul_pos he hb]
  · obtain ⟨t,ht'⟩ := exists_nat_one_div_lt he
    let δ : ℝ := 1 / ((t:ℝ)+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hdlt : δ < e := ht'
    have hw' : δ^2+2*δ*(1-b z) ≤ (b z)^2 := by
      rw [show 1-b z = a z by linarith]
      nlinarith only [hrank,mul_pos (sub_pos.mpr hdlt) (show 0<e+δ+2*a z by positivity)]
    have hsize := rank_obstruction (Nat.cast_nonneg d : (0:ℝ) ≤ d) hb.le hδ hw' hsmall
    have htight (w) (h : 0<a w) :
        (a w+δ)^2 < 2*P w ∧ (b w+δ)^2 < 2*Q w := by
      obtain ⟨_,_,_,hp,hq,_,_⟩ := (hc w).2.2 h
      have h' := (hall w).2.1
      constructor
      · exact lt_of_lt_of_le (pow_lt_pow_left₀ (add_lt_add_right hdlt (a w))
          (by positivity) (by decide : (2:ℕ) ≠ 0)) hp
      · exact lt_of_lt_of_le (pow_lt_pow_left₀ (add_lt_add_right hdlt (b w))
          (by positivity) (by decide : (2:ℕ) ≠ 0)) hq
    have h := dilute d k t hk hd hsize U hu hun hwide hall z hleast ha hsparse htight
    change (b z)^2-Q z ≤ (a z)^2-P z+δ*(a z-b z) at h
    have hdiff : (b z)^2-Q z = (a z)^2-P z+e*(a z-b z) := by
      linear_combination hP - hQ + (b z-a z)*hab
    nlinarith only [h,hdiff,mul_pos (sub_pos.mpr hdlt) (sub_pos.mpr hsparse)]

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1
