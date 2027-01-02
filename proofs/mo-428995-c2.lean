import OMAStatements.S_mo_428995_c2

namespace OMA.S_mo_428995_c2
noncomputable section
open Polynomial
open scoped Pointwise
variable {F : Type} [Field F] {f : F[X]}

abbrev incl (f : F[X]) := algebraMap F[X] (Coord f)
abbrev conjI (I : Ideal (Coord f)) := Ideal.map (starRingEnd (Coord f)) I
abbrev line (f : F[X]) (v : F[X]) : Coord f := ⟨-v, 1⟩

lemma base_mem (f u v : F[X]) : incl f u ∈ rep f (u,v) :=
  Ideal.subset_span (Set.mem_range_self (f := gen f (u,v)) false)

lemma line_mem (f u v : F[X]) : line f v ∈ rep f (u,v) :=
  Ideal.subset_span (Set.mem_range_self (f := gen f (u,v)) true)

lemma star_incl (f u : F[X]) : star (incl f u) = incl f u := by
  ext <;> simp [incl]

lemma star_line (f v : F[X]) : star (line f v) = -line f (-v) := by
  ext <;> simp [line]

lemma neg_rep (f u v : F[X]) : conjI (rep f (u,v)) = rep f (u,-v) := by
  unfold conjI rep
  rw [Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    cases b
    · change star (incl f u) ∈ rep f (u,-v)
      rw [star_incl]
      exact base_mem _ _ _
    · change star (line f v) ∈ rep f (u,-v)
      rw [star_line]
      exact (rep f (u,-v)).neg_mem (line_mem _ _ _)
  · apply Ideal.span_le.mpr
    rintro _ ⟨b,rfl⟩
    rw [← Ideal.map_span]
    cases b
    · change incl f u ∈ conjI (rep f (u,v))
      rw [← star_incl]
      exact Ideal.mem_map_of_mem (starRingEnd _) (base_mem _ _ _)
    · have h : star (line f v) ∈ conjI (rep f (u,v)) :=
        Ideal.mem_map_of_mem (starRingEnd _) (line_mem _ _ _)
      rw [star_line, neg_mem_iff] at h
      exact h

lemma bezout (hf : f.Separable) (h2 : (2 : F) ≠ 0) {u v w : F[X]}
    (hw : f - v^2 = u*w) :
    ∃ a b c : F[X], a*u + b*(2*v) + c*w = 1 := by
  obtain ⟨r,s,hrs⟩ := hf
  have hc : C (2 : F) = 2 := by rw [show (2:F) = 1+1 by ring, map_add, map_one]; ring
  have ht : C ((2 : F)⁻¹) * (2 : F[X]) = 1 := by
    simpa only [map_mul, map_one, hc] using congrArg (C : F →+* F[X]) (inv_mul_cancel₀ h2)
  refine ⟨r*w+s*derivative w, r*v*C ((2 : F)⁻¹)+s*derivative v, s*derivative u, ?_⟩
  rw [sub_eq_iff_eq_add.mp hw, derivative_add, derivative_mul, derivative_pow] at hrs
  norm_num at hrs
  rw [hc] at hrs
  linear_combination hrs + r * v^2 * ht

def NormIdeal (I : Ideal (Coord f)) (u : F[X]) : Prop :=
  I * conjI I = Ideal.span {incl f u}

lemma norm_rep (hf : f.Separable) (h2 : (2 : F) ≠ 0) (u v : F[X])
    (hu : u ∣ f - v^2) : NormIdeal (rep f (u,v)) u := by
  obtain ⟨w,hw⟩ := hu
  have hm : line f v * line f (-v) = incl f (u*w) := by
    rw [← hw]
    change _ = (⟨f - v^2, 0⟩ : Coord f)
    apply QuadraticAlgebra.ext <;> simp [line]; ring
  unfold NormIdeal
  rw [neg_rep]
  apply le_antisymm
  · unfold rep
    rw [Ideal.span_mul_span', Ideal.span_le]
    intro z hz
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    cases i
    · exact dvd_mul_right _ _
    · cases j
      · exact dvd_mul_left _ _
      · change incl f u ∣ line f v * line f (-v)
        rw [hm, map_mul]
        exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := rep f (u,v) * rep f (u,-v)
    have hU : incl f (u*u) ∈ I := by
      rw [map_mul]
      exact Ideal.mul_mem_mul (base_mem _ _ _) (base_mem _ _ _)
    have hV : incl f (u*(2*v)) ∈ I := by
      have he : incl f (u*(2*v)) =
          incl f u * line f (-v) - line f v * incl f u := by
        apply QuadraticAlgebra.ext <;> simp [incl, line]; ring
      rw [he]
      exact I.sub_mem (Ideal.mul_mem_mul (base_mem _ _ _) (line_mem _ _ _))
        (Ideal.mul_mem_mul (line_mem _ _ _) (base_mem _ _ _))
    have hW : incl f (u*w) ∈ I :=
      hm ▸ Ideal.mul_mem_mul (line_mem f u v) (line_mem f u (-v))
    obtain ⟨a,b,c,h⟩ := bezout hf h2 hw
    have he : u = a*(u*u) + b*(u*(2*v)) + c*(u*w) := by
      linear_combination -u * h
    change incl f u ∈ I
    rw [he]
    rw [map_add, map_add, map_mul _ a, map_mul _ b, map_mul _ c]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ hU) (I.mul_mem_left _ hV)) (I.mul_mem_left _ hW)

lemma NormIdeal.mul {I J : Ideal (Coord f)} {u v : F[X]}
    (hi : NormIdeal I u) (hj : NormIdeal J v) : NormIdeal (I * J) (u*v) := by
  unfold NormIdeal conjI at *
  rw [Ideal.map_mul, mul_mul_mul_comm, hi, hj, Ideal.span_singleton_mul_span_singleton, map_mul]

lemma negPoint_ok (p : Point f) :
    (negPoint p).1.Monic ∧ (negPoint p).1 ∣ f - (negPoint p).2 ^ 2 := by
  cases p with
  | none => exact ⟨monic_one, one_dvd _⟩
  | some p =>
    refine ⟨monic_X_sub_C _, ?_⟩
    change X - C p.val.1 ∣ f - (-C p.val.2)^2
    rw [neg_sq, ← map_pow, p.property]
    exact X_sub_C_dvd_sub_C_eval

abbrev total {f : F[X]} (t : Jac f) (p : Point f) (d : Jac f) :=
  (rep f d.val * rep f d.val) * (rep f t.val * rep f (negPoint p))

lemma total_norm (hf : f.Separable) (h2 : (2 : F) ≠ 0)
    (t : Jac f) (p : Point f) (d : Jac f) :
    NormIdeal (total t p d) (modulus t p d) :=
  let hd := norm_rep hf h2 _ _ d.property.2.2.2
  (hd.mul hd).mul ((norm_rep hf h2 _ _ t.property.2.2.2).mul
    (norm_rep hf h2 _ _ (negPoint_ok p).2))

lemma modulus_ne (t : Jac f) (p : Point f) (d : Jac f) : modulus t p d ≠ 0 :=
  ((d.property.1.mul d.property.1).mul (t.property.1.mul (negPoint_ok p).1)).ne_zero


/- y 乘多项式的极点阶为奇数，不能与偶数阶的项抵消。 -/
lemma pole (ho : Odd f.natDegree) (z : Coord f) (hz : z ≠ 0) :
    z.norm ≠ 0 ∧ z.re.natDegree ≤ z.norm.natDegree ∧ z.im.natDegree ≤ z.norm.natDegree := by
  have hf : f ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at ho
    exact (by simp : ¬Odd 0) ho
  have he : z.norm = z.re^2 - f*z.im^2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  rw [he]
  by_cases hi : z.im = 0
  · have hr : z.re ≠ 0 := fun h => hz (QuadraticAlgebra.ext h hi)
    simp only [hi, ne_eq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      natDegree_pow, natDegree_zero]
    exact ⟨pow_ne_zero _ hr, by omega, by omega⟩
  have ha := natDegree_pow z.re 2
  have hb : (f*z.im^2).natDegree = f.natDegree + 2*z.im.natDegree := by
    rw [natDegree_mul hf (pow_ne_zero _ hi), natDegree_pow]
  obtain ⟨k,hk⟩ := ho
  have hne : (z.re^2).natDegree ≠ (f*z.im^2).natDegree := by omega
  refine ⟨sub_ne_zero.mpr (fun h => hne (congrArg natDegree h)), ?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h]
    omega

lemma NormIdeal.principal {I : Ideal (Coord f)} {U : F[X]} (hI : NormIdeal I U)
    {z : Coord f} (hz : z ∈ I) (hne : z.norm ≠ 0)
    (hdeg : z.norm.natDegree ≤ U.natDegree) : I = Ideal.span {z} := by
  have hdiv (a : Coord f) (ha : a ∈ I) : incl f U ∣ a * star z := by
    rw [← Ideal.mem_span_singleton, ← hI]
    exact Ideal.mul_mem_mul ha (Ideal.mem_map_of_mem (starRingEnd _) hz)
  have hd : U ∣ z.norm := by
    have := hdiv z hz
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at this
    exact QuadraticAlgebra.algebraMap_dvd_iff_dvd.mp this
  have hback := (associated_of_dvd_of_natDegree_le hd hne hdeg).symm.dvd
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hz)
  intro a ha
  have hd' := dvd_trans (map_dvd (incl f) hback) (hdiv a ha)
  rw [show incl f z.norm = z * star z from QuadraticAlgebra.algebraMap_norm_eq_mul_star z] at hd'
  obtain ⟨b,hb⟩ := hd'
  have hs : star z ∈ nonZeroDivisors (Coord f) := by
    rw [← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff, QuadraticAlgebra.norm_star,
      mem_nonZeroDivisors_iff_ne_zero]
    exact hne
  exact Ideal.mem_span_singleton.mpr ⟨b, (mul_cancel_right_mem_nonZeroDivisors hs).mp
    (hb.trans (mul_right_comm _ _ _))⟩

lemma NormIdeal.degree {I : Ideal (Coord f)} {U : F[X]} (hI : NormIdeal I U)
    (hu : U ≠ 0) {z : Coord f} (hz : I = Ideal.span {z}) :
    z ≠ 0 ∧ z.norm.natDegree ≤ U.natDegree := by
  unfold NormIdeal conjI at hI
  rw [hz, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
    show starRingEnd (Coord f) z = star z from rfl,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hI
  have hd : z.norm ∣ U := by
    apply (QuadraticAlgebra.algebraMap_dvd_iff_dvd (a := f) (b := 0)).mp
    rw [← Ideal.mem_span_singleton, hI]
    exact Ideal.mem_span_singleton_self _
  refine ⟨?_, natDegree_le_of_dvd hd hu⟩
  rintro rfl
  rw [QuadraticAlgebra.norm_zero, zero_dvd_iff] at hd
  exact hu hd

lemma total_span (t : Jac f) (p : Point f) (d : Jac f) :
    total t p d = Ideal.span (Set.range (products t p d)) := by
  unfold total rep
  rw [Ideal.span_mul_span', Ideal.span_mul_span', Ideal.span_mul_span']
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_range]
  constructor
  · rintro ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨_,⟨c,rfl⟩,_,⟨e,rfl⟩,rfl⟩,rfl⟩
    exact ⟨((a,b),(c,e)),rfl⟩
  · rintro ⟨⟨⟨a,b⟩,⟨c,e⟩⟩,rfl⟩
    exact ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨_,⟨c,rfl⟩,_,⟨e,rfl⟩,rfl⟩,rfl⟩

lemma rem_dvd (a U : F[X]) : U ∣ a - a % U :=
  ⟨a / U, sub_eq_iff_eq_add.mpr ((EuclideanDomain.mod_add_div a U).symm.trans
    (add_comm _ _))⟩

def reducedCoeff {U : F[X]} (hu : U ≠ 0) (a : Coord f) : Box f U.natDegree :=
  ⟨⟨a.re % U, a.im % U⟩, natDegree_le_natDegree (degree_mod_lt _ hu).le,
    natDegree_le_natDegree (degree_mod_lt _ hu).le⟩

lemma bounded_mem (t : Jac f) (p : Point f) (d : Jac f) (z : Coord f) :
    z ∈ total t p d ↔
    ∃ c : Idx → Box f (modulus t p d).natDegree,
      incl f (modulus t p d) ∣ z - ∑ j, (c j).val * products t p d j := by
  let U := modulus t p d
  have hu := modulus_ne t p d
  have hm : incl f U ∈ total t p d := by
    unfold U modulus
    rw [map_mul, map_mul, map_mul]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (base_mem _ _ _) (base_mem _ _ _))
      (Ideal.mul_mem_mul (base_mem _ _ _) (base_mem _ _ _))
  rw [total_span] at hm ⊢
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Coord f)
      (v := products t p d)).mp hz
    refine ⟨fun j => reducedCoeff hu (a j), ?_⟩
    simp only [smul_eq_mul] at ha
    rw [← ha, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    rw [QuadraticAlgebra.algebraMap_dvd_iff]
    exact ⟨rem_dvd _ _, rem_dvd _ _⟩
  · rintro ⟨c,hc⟩
    let J := Ideal.span (Set.range (products t p d))
    have hs : (∑ j, (c j).val * products t p d j) ∈ J :=
      J.sum_mem fun j _ => J.mul_mem_left _ Ideal.mem_span_range_self
    obtain ⟨w,hw⟩ := hc
    rw [sub_eq_iff_eq_add.mp hw]
    exact J.add_mem (J.mul_mem_right _ hm) hs

lemma test_iff (hf : f.Separable) (ho : Odd f.natDegree) (h2 : (2 : F) ≠ 0)
    (t : Jac f) (p : Point f) (d : Jac f) :
    FiberPoint t p d ↔ smallSolution t p d := by
  have hi := total_norm hf h2 t p d
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hne,hdeg⟩ := hi.degree (modulus_ne t p d) hz
    obtain ⟨_,hr,hum⟩ := pole ho z hne
    have hmem : z ∈ total t p d := by
      unfold total
      rw [hz]
      exact Ideal.mem_span_singleton_self z
    obtain ⟨c,hc⟩ := (bounded_mem t p d z).mp hmem
    exact ⟨⟨z, hr.trans hdeg, hum.trans hdeg⟩, c, hne, hdeg,
      QuadraticAlgebra.algebraMap_dvd_iff.mp hc⟩
  · rintro ⟨z,c,hne,hdeg,hc⟩
    refine ⟨z.val, hi.principal ?_ (pole ho z.val hne).1 hdeg⟩
    exact (bounded_mem t p d z.val).mpr ⟨c, QuadraticAlgebra.algebraMap_dvd_iff.mpr hc⟩

lemma rep_mul_le (f u w v : F[X]) :
    rep f (u,v) * rep f (w,v) ≤ rep f (u*w,v) := by
  rw [rep, rep, Ideal.span_mul_span', Ideal.span_le]
  intro z hz
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
  rw [SetLike.mem_coe]
  cases i
  · cases j
    · change incl f u * incl f w ∈ _
      rw [← map_mul]
      exact base_mem _ _ _
    · exact Ideal.mul_mem_left _ _ (line_mem _ _ _)
  · exact Ideal.mul_mem_right _ _ (line_mem _ _ _)

lemma rep_congr (f u v w : F[X]) (h : u ∣ v - w) :
    rep f (u,v) = rep f (u,w) := by
  have hle : ∀ a b : F[X], u ∣ a - b → rep f (u,a) ≤ rep f (u,b) := by
    intro a b hab
    rw [rep, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    cases i
    · exact base_mem _ _ _
    · have he : line f a = line f b - incl f (a-b) := by
        change _ = line f b - (⟨a-b,0⟩ : Coord f)
        apply QuadraticAlgebra.ext <;> simp [line]; ring
      change line f a ∈ rep f (u,b)
      rw [he]
      obtain ⟨r,hr⟩ := hab
      rw [hr,map_mul]
      exact (rep f (u,b)).sub_mem (line_mem _ _ _) (Ideal.mul_mem_right _ _ (base_mem _ _ _))
  exact le_antisymm (hle _ _ h) (hle _ _ (by simpa using dvd_neg.mpr h))

lemma make_half (t : Jac f) (h : F[X]) (hm : h.Monic) (hd : h ∣ t.val.1) :
    ∃ d : Jac f, d.val.1 = h ∧ rep f d.val = conjI (rep f (h,t.val.2)) := by
  let v := t.val.2
  let w := (-v) % h
  have hw : h ∣ -v - w := rem_dvd _ _
  have he : h ∣ f - w^2 := by
    have hv : h ∣ f - v^2 := hd.trans t.property.2.2.2
    rw [show f - w^2 = f - v^2 + (-v - w)*(-v + w) by ring]
    exact dvd_add hv (dvd_mul_of_dvd_left hw _)
  have hdeg := (natDegree_le_of_dvd hd t.property.1.ne_zero).trans t.property.2.1
  refine ⟨⟨(h,w),hm,hdeg,degree_mod_lt _ hm.ne_zero,he⟩,rfl,?_⟩
  rw [neg_rep]
  exact (rep_congr f h (-v) w hw).symm

lemma make_point (t : Jac f) (l : F[X]) (hl : l = 1 ∨ ∃ x : F, l = X - C x)
    (hd : l ∣ t.val.1) :
    ∃ p : Point f, (negPoint p).1 = l ∧ rep f (negPoint p) = conjI (rep f (l,t.val.2)) := by
  rcases hl with rfl | ⟨x,rfl⟩
  · refine ⟨none,rfl,?_⟩
    rw [neg_rep]
    exact rep_congr _ _ _ _ (one_dvd _)
  · have he := dvd_iff_isRoot.mp (hd.trans t.property.2.2.2)
    rw [IsRoot.def, eval_sub, eval_pow, sub_eq_zero] at he
    refine ⟨some ⟨(x,t.val.2.eval x),he.symm⟩,rfl,?_⟩
    rw [neg_rep]
    apply rep_congr
    change X - C x ∣ -C (t.val.2.eval x) - -t.val.2
    rw [neg_sub_neg]
    exact X_sub_C_dvd_sub_C_eval

/- 若 u = h² l 且 deg l ≤ 1，可以分出两个相同的有效除子。
只需理想的包含关系，因此也允许 h 与 l 有公共根。 -/
lemma has_point (hf : f.Separable) (h2 : (2 : F) ≠ 0) (t : Jac f)
    (h l : F[X]) (hm : h.Monic) (hl : l = 1 ∨ ∃ x : F, l = X - C x)
    (he : t.val.1 = (h*h)*l) : ∃ (p : Point f) (d : Jac f), FiberPoint t p d := by
  have hh : h ∣ t.val.1 := he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right h h) l
  have hd : l ∣ t.val.1 := he.symm ▸ dvd_mul_left l (h*h)
  obtain ⟨d,hd1,hdr⟩ := make_half t h hm hh
  obtain ⟨p,hp1,hpr⟩ := make_point t l hl hd
  let A := rep f (h,t.val.2)
  let B := rep f (l,t.val.2)
  have ha : NormIdeal A h := norm_rep hf h2 _ _ (hh.trans t.property.2.2.2)
  have hb : NormIdeal B l := norm_rep hf h2 _ _ (hd.trans t.property.2.2.2)
  have hs : A*A*B ≤ rep f t.val := by
    calc
      A*A*B ≤ rep f (h*h,t.val.2) * B :=
        Ideal.mul_mono (rep_mul_le _ _ _ _) le_rfl
      _ ≤ rep f (h*h*l,t.val.2) := rep_mul_le _ _ _ _
      _ = rep f t.val := by rw [← he]
  have hmemb : incl f t.val.1 ∈ total t p d := by
    have hn : (A*A*B)*conjI (A*A*B) = Ideal.span {incl f t.val.1} := by
      rw [he]
      exact (ha.mul ha).mul hb
    rw [← Ideal.span_singleton_le_iff_mem, ← hn]
    unfold total
    rw [hdr, hpr]
    change A*A*B*conjI (A*A*B) ≤ conjI A * conjI A * (rep f t.val * conjI B)
    unfold conjI
    rw [Ideal.map_mul, Ideal.map_mul]
    exact le_trans (Ideal.mul_mono hs le_rfl) (le_of_eq (by ac_rfl))
  have hn : (incl f t.val.1).norm = modulus t p d := by
    rw [QuadraticAlgebra.norm_algebraMap, modulus, hd1, hp1, pow_two]
    conv_lhs => lhs; rw [he]
    ring
  refine ⟨p,d,incl f t.val.1,(total_norm hf h2 t p d).principal hmemb ?_ ?_⟩
  · rw [hn]
    exact modulus_ne _ _ _
  · rw [hn]

lemma upper (hf : f.Separable) (h2 : (2 : F) ≠ 0) (t : Jac f) :
    emptyCover t → exceptional t := by
  rintro hempty ⟨h,hm,he⟩
  apply hempty
  rcases he with he|⟨x,he⟩
  · exact has_point hf h2 t h 1 hm (.inl rfl) (by rw [mul_one, ← pow_two, he])
  · exact has_point hf h2 t h (X-C x) hm (.inr ⟨x,rfl⟩) (by rw [← pow_two, he])

lemma family_nonempty (F : Type) [Field F] {n : ℕ} (ho : Odd n) : Nonempty (Family F n) := by
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  by_cases h : (n : F) = 0
  · have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have hlt : 1 < n := by omega
    refine ⟨⟨X^n - X, monic_X_pow_sub (by simpa using hlt), ?_, ?_⟩⟩
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt), natDegree_X_pow]
    · rw [separable_def', derivative_sub, derivative_pow, h]
      exact ⟨0,-1,by simp⟩
  · exact ⟨⟨X^n - C (1:F), monic_X_pow_sub_C _ hn, natDegree_X_pow_sub_C,
      separable_X_pow_sub_C _ h one_ne_zero⟩⟩

lemma small_degree (t : Jac f) (h : t.val.1.natDegree ≤ 1) : ¬ exceptional t := by
  intro he
  apply he
  refine ⟨1,monic_one,?_⟩
  rcases Nat.eq_zero_or_pos t.val.1.natDegree with hz|hz
  · left
    rw [one_pow]
    exact t.property.1.natDegree_eq_zero.mp hz
  · right
    refine ⟨-t.val.1.coeff 0,?_⟩
    rw [one_pow, one_mul, map_neg, sub_neg_eq_add]
    exact t.property.1.eq_X_add_C (by omega)

lemma strict_bound [Fintype F] {n : ℕ} (ho : Odd n) :
    probability (F := F) n exceptional < 1 := by
  classical
  have := family_nonempty F ho
  unfold probability
  rw [div_lt_one (by positivity)]
  calc
    _ < ∑ _f : Family F n, (1 : ℚ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro f _
      let e : Jac f.val := ⟨(1,0), monic_one, by simp, by simp, one_dvd _⟩
      have : Nonempty (Jac f.val) := ⟨e⟩
      rw [div_lt_one (by positivity), Nat.cast_lt]
      apply Finset.card_lt_univ_of_notMem (x := e)
      intro he
      exact small_degree e (by simp [e]) (Finset.mem_filter.mp he).2
    _ = _ := by simp

end
end OMA.S_mo_428995_c2

open OMA.S_mo_428995_c2

theorem OMA.solution : type_of% @OMA.S_mo_428995_c2.main := by
  classical
  intro F _ _ n h2 ho
  have htest (f : Family F n) (t : Jac f.val) (p : Point f.val) (d : Jac f.val) :
      FiberPoint t p d ↔ smallSolution t p d :=
    test_iff f.property.2.2 (by rw [f.property.2.1]; exact ho) h2 t p d
  refine ⟨htest, ?_, ?_, strict_bound ho, ?_⟩
  · unfold probability
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    have hfilter : (Finset.univ.filter (fun t : Jac f.val => emptyCover t)) =
        Finset.univ.filter (fun t : Jac f.val => failsTest t) := by
      ext t
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [emptyCover, failsTest, htest f]
    rw [hfilter]
  · unfold probability
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro f _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, upper f.property.2.2 h2 t ht.2⟩
  · intro hn
    unfold probability
    have hzero (f : Family F n) :
        (Finset.univ.filter (fun t : Jac f.val => emptyCover t)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      have hdeg := t.property.2.1
      have he := f.property.2.1
      exact small_degree t (hdeg.trans (by omega)) (upper f.property.2.2 h2 t (Finset.mem_filter.mp ht).2)
    simp only [hzero, Finset.card_empty, Nat.cast_zero, zero_div, Finset.sum_const_zero]
