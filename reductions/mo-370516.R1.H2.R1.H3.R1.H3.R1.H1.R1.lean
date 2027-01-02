import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1_H3_R1

-- Credit: @Qwert-ly

/-!
# Two trapezoidal pyramid dissections for Sydler's identity

Write T(a,b) for the staircase with steps a, ab, b. For e > b the
difference T(a,e) − T(a,b) is a pyramid over a trapezoid. We cut it
into two tetrahedra and also compute its negative using a vertical prism.

H1 asks for a zero sum of four pieces when one slope is 1. H2 compares
two pairs of pieces only in the range 1 ≤ a, 2a < b, 2d < c, where d
is the body diagonal of T(a,b). The passage from this separated range
to all triples uses symmetry and independent dyadic shifts of the three
arguments of the associativity defect. No continuity of the valuation
or division in its target group is needed.
-/

namespace OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_370516
open Filter
open scoped Topology

noncomputable section

private abbrev K : IntermediateField ℚ ℝ :=
  Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)

private def ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0

private def pw (L : List RTet) :=
  L.Pairwise fun a b => Disjoint (interior (tetSet a)) (interior (tetSet b))

private def good {Y : Type} [AddCommGroup Y] (f : RTet → Y) :=
  (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t →
    f (fun i => applyIso R b (t i)) = f t) ∧
  (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q →
    (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
  (∀ A B C w : R3, ok ![A,B,C,C+w] → ok ![A,B,B+w,C+w] → ok ![A,A+w,B+w,C+w] →
    f ![A,B,C,C+w] + f ![A,B,B+w,C+w] + f ![A,A+w,B+w,C+w] = 0)

variable {Y : Type} [AddCommGroup Y] {f : RTet → Y}

private lemma permute (hf : good f) {t s : RTet} (ht : ok t) (hs : ok s)
    (h : Set.range t = Set.range s) : f t = f s := by
  have he : tetSet t = tetSet s := by rw [tetSet, tetSet, h]
  have hh := hf.2.1 [t] [s] (by simpa using ht) (by simpa using hs)
    (by simp [pw]) (by simp [pw]) (by simp [he])
  simpa using hh

private lemma range4 (A B C D : R3) :
    Set.range ![A,B,C,D] = ({A,B,C,D} : Set R3) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private lemma weights {A B C D x : R3} (hx : x ∈ tetSet ![A,B,C,D]) :
    ∃ i j k l : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l ∧ i+j+k+l = 1 ∧
      x = i • A + j • B + k • C + l • D := by
  let S : Set R3 := {z | ∃ i j k l : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l ∧
    i+j+k+l = 1 ∧ z = i • A + j • B + k • C + l • D}
  have h : tetSet ![A,B,C,D] ⊆ S := by
    apply convexHull_min
    · rw [range4]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨1,0,0,0, by simp⟩
      · exact ⟨0,1,0,0, by simp⟩
      · exact ⟨0,0,1,0, by simp⟩
      · exact ⟨0,0,0,1, by simp⟩
    · rintro _ ⟨i,j,k,l,hi,hj,hk,hl,hs,rfl⟩ _ ⟨p,q,r,s,hp,hq,hr,ht,hu,rfl⟩
        a b ha hb hab
      refine ⟨a*i+b*p,a*j+b*q,a*k+b*r,a*l+b*s, by positivity, by positivity,
        by positivity, by positivity, ?_, ?_⟩
      · linear_combination a * hs + b * hu + hab
      · module
  exact h hx

private lemma combine {A B C D : R3} {i j k l : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l) (hs : i+j+k+l = 1) :
    i • A + j • B + k • C + l • D ∈ tetSet ![A,B,C,D] := by
  let t : RTet := ![A,B,C,D]
  let w : Fin 4 → ℝ := ![i,j,k,l]
  have hm := (convex_convexHull ℝ (Set.range t)).sum_mem
    (t := Finset.univ) (w := w) (z := t)
    (fun m _ => by fin_cases m <;> simp [w, hi, hj, hk, hl])
    (by simpa [Fin.sum_univ_four, w, add_assoc] using hs)
    (fun m _ => subset_convexHull ℝ (Set.range t) ⟨m, rfl⟩)
  simpa [tetSet, Fin.sum_univ_four, w, t, add_assoc] using hm

private lemma splitHull {A B C D M : R3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (hm : M = p • B + q • C) :
    tetSet ![A,B,C,D] = tetSet ![A,B,M,D] ∪ tetSet ![A,M,C,D] := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,j,k,l,hi,hj,hk,hl,h,rfl⟩ := weights hx
    rcases le_total (k*p) (j*q) with hle | hle
    · left
      have ht : k/q*q = k := div_mul_cancel₀ _ hq.ne'
      have hn : 0 ≤ j - k/q*p := by
        rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hq]
        exact hle
      have hu : i+(j-k/q*p)+k/q+l = 1 := by
        linear_combination h + ht - k/q * hs
      have he : i • A + j • B + k • C + l • D =
          i • A + (j-k/q*p) • B + (k/q) • M + l • D := by
        rw [hm, smul_add, smul_smul, smul_smul, ht]
        module
      rw [he]
      exact combine hi hn (by positivity) hl hu
    · right
      have ht : j/p*p = j := div_mul_cancel₀ _ hp.ne'
      have hn : 0 ≤ k - j/p*q := by
        rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hp]
        exact hle
      have hu : i+j/p+(k-j/p*q)+l = 1 := by
        linear_combination h + ht - j/p * hs
      have he : i • A + j • B + k • C + l • D =
          i • A + (j/p) • M + (k-j/p*q) • C + l • D := by
        rw [hm, smul_add, smul_smul, smul_smul, ht]
        module
      rw [he]
      exact combine hi (by positivity) hn hl hu
  · have hm' : M ∈ tetSet ![A,B,C,D] := by
      rw [hm]
      simpa using (combine (A := A) (B := B) (C := C) (D := D)
        (i := 0) (l := 0) le_rfl hp.le hq.le le_rfl (by simpa using hs))
    have hsub := subset_convexHull ℝ (Set.range ![A,B,C,D])
    rw [range4] at hsub
    unfold tetSet at hm' ⊢
    rw [range4] at hm'
    simp only [range4]
    apply Set.union_subset
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hm'
      · exact hsub (by simp)
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hm'
      · exact hsub (by simp)
      · exact hsub (by simp)

private lemma dot_add_mul (n x y : R3) (t : ℝ) :
    dot3 n (x + t • y) = dot3 n x + t * dot3 n y := by
  simp [dot3, Fin.sum_univ_three]
  ring

private lemma dot_weights (n A B C D : R3) (i j k l : ℝ) :
    dot3 n (i • A + j • B + k • C + l • D) =
      i * dot3 n A + j * dot3 n B + k * dot3 n C + l * dot3 n D := by
  simp [dot3, Fin.sum_univ_three]
  ring

private lemma separate {A B C D M n : R3}
    (ha : dot3 n A = 0) (hb : dot3 n B < 0) (hc : 0 < dot3 n C)
    (hd : dot3 n D = 0) (hm : dot3 n M = 0) :
    Disjoint (interior (tetSet ![A,B,M,D])) (interior (tetSet ![A,M,C,D])) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hpos : 0 ≤ dot3 n x := by
    obtain ⟨i,j,k,l,_,_,hk,_,_,rfl⟩ := weights (interior_subset hy)
    rw [dot_weights, ha, hm, hd]
    simpa using mul_nonneg hk hc.le
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • C ∈ tetSet ![A,B,M,D] := by
    have hcont : Continuous (fun t : ℝ => x + t • C) := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => x + t • C) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have ht' : Filter.Tendsto (fun t : ℝ => x + t • C) (𝓝[>] (0 : ℝ))
          (𝓝 (x + (0 : ℝ) • C)) := hcont.continuousWithinAt
      simpa only [zero_smul, add_zero] using ht'
    exact ht (mem_interior_iff_mem_nhds.mp hx)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht0⟩ := (he.and hp).exists
  have hneg : dot3 n (x + t • C) ≤ 0 := by
    obtain ⟨i,j,k,l,_,hj,_,_,_,h⟩ := weights ht
    rw [h, dot_weights, ha, hm, hd]
    simpa using mul_nonpos_of_nonneg_of_nonpos hj hb.le
  rw [dot_add_mul] at hneg
  exact (add_pos_of_nonneg_of_pos hpos (mul_pos ht0 hc)).not_ge hneg

private lemma edge (hf : good f) {A B C D M : R3} (n : R3) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1) (he : M = (1-r) • B + r • C)
    (ha : dot3 n A = 0) (hb : dot3 n B < 0) (hc : 0 < dot3 n C)
    (hd : dot3 n D = 0) (hm : dot3 n M = 0)
    (h : ok ![A,B,C,D]) (h₁ : ok ![A,B,M,D]) (h₂ : ok ![A,M,C,D]) :
    f ![A,B,C,D] = f ![A,B,M,D] + f ![A,M,C,D] := by
  have hu := splitHull (A := A) (D := D) (sub_pos.mpr hr') hr (by ring) he
  have hj := separate ha hb hc hd hm
  have hv : ∀ s t : RTet, (⋃ u ∈ [s,t], tetSet u) = tetSet s ∪ tetSet t := by
    intro s t
    ext x
    simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨u,hu,hx⟩
      rcases hu with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨s,Or.inl rfl,hx⟩
      · exact ⟨t,Or.inr rfl,hx⟩
  have hh := hf.2.1 [![A,B,C,D]] [![A,B,M,D],![A,M,C,D]]
    (by simpa using h) (by simp [h₁,h₂]) (by simp [pw]) (by simp [pw,hj])
    (by rw [hv]; simpa using hu)
  simpa using hh

private def pt (x y z : ℝ) : R3 := ![x,y,z]
private def O := pt 0 0 0
private def base (a : ℝ) := pt a 0 0
private abbrev foot (a b : ℝ) := pt a (a*b) 0
private abbrev tip (a b : ℝ) := pt a (a*b) b
private def stair (a b : ℝ) : RTet := ![O, base a, foot a b, tip a b]
private def posK (x : ℝ) := 0 < x ∧ x ∈ K

private lemma edges (A B C D : R3) :
    tetDet ![A,B,C,D] =
      Matrix.det !![B 0-A 0, B 1-A 1, B 2-A 2;
                    C 0-A 0, C 1-A 1, C 2-A 2;
                    D 0-A 0, D 1-A 1, D 2-A 2] := by
  unfold tetDet
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma coords {a b z : ℝ} (ha : posK a) (hb : posK b) (hz : z ∈ K) :
    ∀ i, pt a (a*b) z i ∈ K := by
  intro i
  fin_cases i
  · exact ha.2
  · exact K.mul_mem ha.2 hb.2
  · exact hz

private lemma verts {A B C D : R3}
    (hA : ∀ j, A j ∈ K) (hB : ∀ j, B j ∈ K)
    (hC : ∀ j, C j ∈ K) (hD : ∀ j, D j ∈ K)
    (h : tetDet ![A,B,C,D] ≠ 0) : ok ![A,B,C,D] := by
  refine ⟨?_, h⟩
  intro i
  fin_cases i
  · exact hA
  · exact hB
  · exact hC
  · exact hD

private lemma originK : ∀ i, O i ∈ K := by
  intro i
  fin_cases i <;> exact K.zero_mem

private lemma baseK {a : ℝ} (ha : posK a) : ∀ i, base a i ∈ K := by
  intro i
  fin_cases i
  · exact ha.2
  · exact K.zero_mem
  · exact K.zero_mem

private lemma stairDet (a b : ℝ) : tetDet (stair a b) = a^2*b^2 := by
  rw [stair, edges, Matrix.det_fin_three]
  simp [O, base, foot, tip, pt]
  ring

private lemma stairOk {a b : ℝ} (ha : posK a) (hb : posK b) : ok (stair a b) := by
  refine verts originK (baseK ha) (coords ha hb K.zero_mem) (coords ha hb hb.2) ?_
  change tetDet (stair a b) ≠ 0
  rw [stairDet]
  exact mul_ne_zero (pow_ne_zero _ ha.1.ne') (pow_ne_zero _ hb.1.ne')

private lemma swapLast {A B C D : R3} (h : ok ![A,B,C,D]) : ok ![A,B,D,C] := by
  refine verts (h.1 0) (h.1 1) (h.1 3) (h.1 2) ?_
  have he : tetDet ![A,B,D,C] = -tetDet ![A,B,C,D] := by
    rw [edges, edges, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  rw [he]
  exact neg_ne_zero.mpr h.2

private lemma swapValue (hf : good f) {A B C D : R3} (h : ok ![A,B,C,D]) :
    f ![A,B,D,C] = f ![A,B,C,D] := by
  apply permute hf (swapLast h) h
  rw [range4, range4]
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def flipR : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,-1; 0,-1,0; -1,0,0]

private lemma flipOrth : IsOrthogonal flipR := by
  unfold IsOrthogonal
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipR, Matrix.mul_apply, Fin.sum_univ_three]

private lemma flipK : ∀ i j, flipR i j ∈ K := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact K.zero_mem | exact K.neg_mem K.one_mem

private lemma flipPoint (a b x y z : ℝ) :
    applyIso flipR (tip b a) (pt x y z) = pt (b-z) (b*a-y) (a-x) := by
  ext i
  fin_cases i <;> simp [applyIso, flipR, tip, pt, Fin.sum_univ_three] <;> ring

private lemma symmetry (hf : good f) {a b : ℝ} (ha : posK a) (hb : posK b) :
    f (stair a b) = f (stair b a) := by
  have hi := hf.1 flipR (tip b a) (stair a b) flipOrth flipK
    (coords hb ha ha.2) (stairOk ha hb)
  have he : (fun i => applyIso flipR (tip b a) (stair a b i)) =
      ![tip b a, foot b a, base b, O] := by
    funext i
    fin_cases i
    · change applyIso flipR (tip b a) (pt 0 0 0) = tip b a
      rw [flipPoint]
      simp [tip]
    · change applyIso flipR (tip b a) (pt a 0 0) = foot b a
      rw [flipPoint]
      simp [foot]
    · change applyIso flipR (tip b a) (pt a (a*b) 0) = base b
      rw [flipPoint]
      simp [base, mul_comm a b]
    · change applyIso flipR (tip b a) (pt a (a*b) b) = O
      rw [flipPoint]
      simp [O, mul_comm a b]
  rw [he] at hi
  have hr : ok ![tip b a, foot b a, base b, O] := by
    refine verts (coords hb ha ha.2) (coords hb ha K.zero_mem) (baseK hb) originK ?_
    have hd : tetDet ![tip b a, foot b a, base b, O] = b^2*a^2 := by
      rw [edges, Matrix.det_fin_three]
      simp [tip, foot, base, O, pt]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ hb.1.ne') (pow_ne_zero _ ha.1.ne')
  rw [← hi]
  apply permute hf hr (stairOk hb ha)
  rw [stair, range4, range4]
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def wedge (f : RTet → Y) (a b e : ℝ) :=
  f ![O,tip a b,foot a b,tip a e] + f ![O,foot a b,foot a e,tip a e]

private def cap (f : RTet → Y) (a b e : ℝ) :=
  f ![O,tip a b,pt a (a*b) e,tip a e] +
    f ![O,pt 0 0 e,pt a (a*b) e,tip a e]

private lemma outerOk {a b e : ℝ} (ha : posK a) (hb : posK b) (he : posK e)
    (h : b < e) : ok ![O,foot a b,foot a e,tip a e] := by
  refine verts originK (coords ha hb K.zero_mem) (coords ha he K.zero_mem)
    (coords ha he he.2) ?_
  have hd : tetDet ![O,foot a b,foot a e,tip a e] = a^2*(e-b)*e := by
    rw [edges, Matrix.det_fin_three]
    simp [O, foot, tip, pt]
    ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.1.ne') (sub_pos.mpr h).ne') he.1.ne'

private lemma innerOk {a b e : ℝ} (ha : posK a) (hb : posK b) (he : posK e)
    (h : b < e) : ok ![O,tip a b,foot a b,tip a e] := by
  refine verts originK (coords ha hb hb.2) (coords ha hb K.zero_mem)
    (coords ha he he.2) ?_
  have hd : tetDet ![O,tip a b,foot a b,tip a e] = a^2*b*(e-b) := by
    rw [edges, Matrix.det_fin_three]
    simp [O, foot, tip, pt]
    ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.1.ne') hb.1.ne') (sub_pos.mpr h).ne'

private lemma mixedOk {a b e : ℝ} (ha : posK a) (hb : posK b) (he : posK e) :
    ok ![O,base a,foot a b,tip a e] := by
  refine verts originK (baseK ha) (coords ha hb K.zero_mem) (coords ha he he.2) ?_
  have hd : tetDet ![O,base a,foot a b,tip a e] = a^2*b*e := by
    rw [edges, Matrix.det_fin_three]
    simp [O, base, foot, tip, pt]
    exact Or.inl (by ring)
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.1.ne') hb.1.ne') he.1.ne'

private lemma cutBase (hf : good f) {a b e : ℝ} (ha : posK a) (hb : posK b)
    (he : posK e) (h : b < e) :
    f (stair a e) = f ![O,base a,foot a b,tip a e] + f ![O,foot a b,foot a e,tip a e] := by
  unfold stair
  refine edge hf (pt (-(b*e)) e (a*b-a*e)) (b/e) (div_pos hb.1 he.1)
    ((div_lt_one he.1).mpr h) ?_ ?_ ?_ ?_ ?_ ?_ (stairOk ha he)
    (mixedOk ha hb he) (outerOk ha hb he h)
  · have hn := he.1.ne'
    ext i
    fin_cases i <;> simp [foot, base, pt] <;> field_simp <;> ring
  · simp [dot3, Fin.sum_univ_three, O, pt]
  · have hn := mul_pos (mul_pos hb.1 he.1) ha.1
    simp [dot3, Fin.sum_univ_three, pt, base]
    linarith
  · have hn := mul_pos (mul_pos ha.1 he.1) (sub_pos.mpr h)
    simp [dot3, Fin.sum_univ_three, pt, foot]
    linarith
  · simp [dot3, Fin.sum_univ_three, pt, tip]
    ring
  · simp [dot3, Fin.sum_univ_three, pt, foot]
    ring

private lemma cutSlope (hf : good f) {a b e : ℝ} (ha : posK a) (hb : posK b)
    (he : posK e) (h : b < e) :
    f ![O,base a,foot a b,tip a e] = f (stair a b) + f ![O,tip a b,foot a b,tip a e] := by
  have h₀ := mixedOk ha hb he
  have h₁ : ok ![O,base a,foot a b,tip a b] := stairOk ha hb
  have h₂ := innerOk ha hb he h
  unfold stair
  rw [← swapValue hf h₀, ← swapValue hf h₁, ← swapValue hf h₂]
  refine edge hf (pt (-b) 1 0) (b/e) (div_pos hb.1 he.1)
    ((div_lt_one he.1).mpr h) ?_ ?_ ?_ ?_ ?_ ?_ (swapLast h₀) (swapLast h₁) (swapLast h₂)
  · have hn := he.1.ne'
    ext i
    fin_cases i <;> simp [tip, base, pt] <;> field_simp <;> ring
  · simp [dot3, Fin.sum_univ_three, O, pt]
  · have hn := mul_pos hb.1 ha.1
    simp [dot3, Fin.sum_univ_three, pt, base]
    linarith
  · have hn := mul_pos ha.1 (sub_pos.mpr h)
    simp [dot3, Fin.sum_univ_three, pt, tip]
    linarith
  · simp [dot3, Fin.sum_univ_three, pt, foot]
    ring
  · simp [dot3, Fin.sum_univ_three, pt, tip]
    ring

private lemma wedgeValue (hf : good f) {a b e : ℝ} (ha : posK a) (hb : posK b)
    (he : posK e) (h : b < e) :
    wedge f a b e = f (stair a e) - f (stair a b) := by
  rw [cutBase hf ha hb he h, cutSlope hf ha hb he h]
  unfold wedge
  abel

private lemma capValue (hf : good f) {a b e : ℝ} (ha : posK a) (hb : posK b)
    (he : posK e) (h : b < e) : wedge f a b e + cap f a b e = 0 := by
  have hp := hf.2.2 O (foot a b) (foot a e) (pt 0 0 e)
  have ho : O + pt 0 0 e = pt 0 0 e := by ext i; fin_cases i <;> simp [O, pt]
  have hg : foot a b + pt 0 0 e = pt a (a*b) e := by
    ext i
    fin_cases i <;> simp [foot, pt]
  have hc : foot a e + pt 0 0 e = tip a e := by
    ext i
    fin_cases i <;> simp [foot, tip, pt]
  rw [ho, hg, hc] at hp
  have h₁ := outerOk ha hb he h
  have h₂ : ok ![O,foot a b,pt a (a*b) e,tip a e] := by
    refine verts originK (coords ha hb K.zero_mem) (coords ha hb he.2)
      (coords ha he he.2) ?_
    have hd : tetDet ![O,foot a b,pt a (a*b) e,tip a e] = -(a^2*(e-b)*e) := by
      rw [edges, Matrix.det_fin_three]
      simp [O, foot, tip, pt]
      ring
    rw [hd]
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ ha.1.ne') (sub_pos.mpr h).ne') he.1.ne')
  have h₃ : ok ![O,pt 0 0 e,pt a (a*b) e,tip a e] := by
    refine verts originK ?_ (coords ha hb he.2) (coords ha he he.2) ?_
    · intro i
      fin_cases i
      · exact K.zero_mem
      · exact K.zero_mem
      · exact he.2
    · have hd : tetDet ![O,pt 0 0 e,pt a (a*b) e,tip a e] = a^2*(e-b)*e := by
        rw [edges, Matrix.det_fin_three]
        simp [O, tip, pt]
        ring
      rw [hd]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.1.ne') (sub_pos.mpr h).ne') he.1.ne'
  have h₄ : ok ![O,foot a b,tip a b,tip a e] := by
    refine verts originK (coords ha hb K.zero_mem) (coords ha hb hb.2)
      (coords ha he he.2) ?_
    have hd : tetDet ![O,foot a b,tip a b,tip a e] = -(a^2*b*(e-b)) := by
      rw [edges, Matrix.det_fin_three]
      simp [O, foot, tip, pt]
      ring
    rw [hd]
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ ha.1.ne') hb.1.ne') (sub_pos.mpr h).ne')
  have h₅ : ok ![O,tip a b,pt a (a*b) e,tip a e] := by
    refine verts originK (coords ha hb hb.2) (coords ha hb he.2) (coords ha he he.2) ?_
    have hd : tetDet ![O,tip a b,pt a (a*b) e,tip a e] = -(a^2*(e-b)^2) := by
      rw [edges, Matrix.det_fin_three]
      simp [O, tip, pt]
      ring
    rw [hd]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha.1.ne')
      (pow_ne_zero _ (sub_pos.mpr h).ne'))
  have hc' : f ![O,foot a b,pt a (a*b) e,tip a e] =
      f ![O,foot a b,tip a b,tip a e] + f ![O,tip a b,pt a (a*b) e,tip a e] := by
    refine edge hf (pt 0 (-1) a) (b/e) (div_pos hb.1 he.1)
      ((div_lt_one he.1).mpr h) ?_ ?_ ?_ ?_ ?_ ?_ h₂ h₄ h₅
    · have hn := he.1.ne'
      ext i
      fin_cases i <;> simp [foot, tip, pt] <;> field_simp <;> ring
    · simp [dot3, Fin.sum_univ_three, O, pt]
    · have hn := mul_pos ha.1 hb.1
      simp [dot3, Fin.sum_univ_three, foot, pt]
      linarith
    · have hn := mul_pos ha.1 (sub_pos.mpr h)
      simp [dot3, Fin.sum_univ_three, pt]
      linarith
    · simp [dot3, Fin.sum_univ_three, tip, pt]
    · simp [dot3, Fin.sum_univ_three, tip, pt]
  have hs := hp h₁ h₂ h₃
  have hv : f ![O,foot a b,tip a b,tip a e] = f ![O,tip a b,foot a b,tip a e] := by
    apply permute hf h₄ (innerOk ha hb he h)
    rw [range4, range4]
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hc', hv] at hs
  unfold wedge cap
  rw [← hs]
  abel

private def unitK (x : ℝ) := (0 < x ∧ x < 1) ∧ x ∈ K

private lemma times {x y : ℝ} (hx : unitK x) (hy : unitK y) : unitK (x*y) :=
  ⟨⟨mul_pos hx.1.1 hy.1.1,
    (mul_lt_of_lt_one_right hx.1.1 hy.1.2).trans hx.1.2⟩, K.mul_mem hx.2 hy.2⟩

private def half : ℝ := 1/2

private lemma halfUnit : unitK half :=
  ⟨by norm_num [half], K.div_mem K.one_mem
    (by rw [← one_add_one_eq_two]; exact K.add_mem K.one_mem K.one_mem)⟩

private def leg (x : ℝ) := Real.sqrt ((1-x)/x)

private lemma legSq {x : ℝ} (hx : unitK x) : leg x ^ 2 = (1-x)/x :=
  Real.sq_sqrt (div_pos (sub_pos.mpr hx.1.2) hx.1.1).le

private lemma legPos {x : ℝ} (hx : unitK x) : posK (leg x) := by
  refine ⟨Real.sqrt_pos.2 (div_pos (sub_pos.mpr hx.1.2) hx.1.1), ?_⟩
  have hs : leg x ^ 2 ∈ K := by
    rw [legSq hx]
    exact K.div_mem (K.sub_mem K.one_mem hx.2) hx.2
  change IsIntegral ℚ (leg x)
  change IsIntegral ℚ (leg x ^ 2) at hs
  exact (isAlgebraic_iff_isIntegral (K := ℚ)).mp
    (IsAlgebraic.of_pow (show 0 < 2 by decide) (isAlgebraic_iff_isIntegral.mpr hs))

private lemma diagonal {x y : ℝ} (hx : unitK x) (hy : unitK y) :
    leg (x*y)^2 = leg x^2 + leg y^2 + leg x^2*leg y^2 := by
  rw [legSq (times hx hy), legSq hx, legSq hy]
  have hn := hx.1.1.ne'
  have hm := hy.1.1.ne'
  field_simp
  ring

private lemma grow {x y : ℝ} (hx : unitK x) (hy : unitK y) :
    leg x < leg (x*y) ∧ leg y < leg (x*y) := by
  have ha := (legPos hx).1
  have hb := (legPos hy).1
  have hd := (legPos (times hx hy)).1
  have hs := diagonal hx hy
  have hp : 0 < leg x^2*leg y^2 := by positivity
  constructor <;> nlinarith [sq_nonneg (leg x), sq_nonneg (leg y)]

private lemma gap {x y : ℝ} (hx : unitK x) (hy : unitK y) (h : y < x/4) :
    2 * leg x < leg y := by
  have hsq : 4 * leg x^2 < leg y^2 := by
    rw [legSq hx, legSq hy, ← mul_div_assoc, div_lt_div_iff₀ hx.1.1 hy.1.1]
    nlinarith [mul_pos hx.1.1 hy.1.1]
  have hp := (legPos hy).1
  nlinarith

private lemma halfLeg : leg half = 1 := by
  unfold leg half
  norm_num

private def T (f : RTet → Y) (x y : ℝ) := f (stair (leg x) (leg y))

private lemma commT (hf : good f) {x y : ℝ} (hx : unitK x) (hy : unitK y) :
    T f x y = T f y x := symmetry hf (legPos hx) (legPos hy)

private def defect (f : RTet → Y) (x y z : ℝ) :=
  T f x y + T f (x*y) z - (T f x (y*z) + T f y z)

private lemma compute (hf : good f) {x y z : ℝ} (hx : unitK x) (hy : unitK y)
    (hz : unitK z) :
    defect f x y z = wedge f (leg z) (leg y) (leg (x*y)) -
      wedge f (leg x) (leg y) (leg (y*z)) := by
  rw [wedgeValue hf (legPos hz) (legPos hy) (legPos (times hx hy)) (grow hx hy).2,
      wedgeValue hf (legPos hx) (legPos hy) (legPos (times hy hz)) (grow hy hz).1]
  unfold defect
  rw [commT hf (times hx hy) hz, commT hf hy hz]
  unfold T
  abel

private def shiftRule (f : RTet → Y) :=
  ∀ x y, unitK x → unitK y → defect f half x y = 0

private lemma shiftPair (hs : shiftRule f) {x y : ℝ} (hx : unitK x) (hy : unitK y) :
    T f (half*x) y = T f half (x*y) + T f x y - T f half x := by
  have h := sub_eq_zero.mp (hs x y hx hy)
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

private lemma shiftLeft (hs : shiftRule f) {x y z : ℝ}
    (hx : unitK x) (hy : unitK y) (hz : unitK z) :
    defect f (half*x) y z = defect f x y z := by
  unfold defect
  rw [mul_assoc half x y, shiftPair hs hx hy, shiftPair hs (times hx hy) hz,
    shiftPair hs hx (times hy hz), mul_assoc x y z]
  abel

private lemma shiftMiddle (hf : good f) (hs : shiftRule f) {x y z : ℝ}
    (hx : unitK x) (hy : unitK y) (hz : unitK z) :
    defect f x (half*y) z = defect f x y z := by
  unfold defect
  rw [commT hf hx (times halfUnit hy), mul_left_comm x half y, mul_assoc half y z,
    commT hf hx (times halfUnit (times hy hz)), shiftPair hs hy hx,
    shiftPair hs (times hx hy) hz, shiftPair hs (times hy hz) hx, shiftPair hs hy hz,
    commT hf hy hx, commT hf (times hy hz) hx, mul_comm y x, mul_comm (y*z) x,
    mul_assoc x y z]
  abel

private lemma reverseDefect (hf : good f) {x y z : ℝ}
    (hx : unitK x) (hy : unitK y) (hz : unitK z) :
    defect f z y x = -defect f x y z := by
  unfold defect
  rw [commT hf hz hy, commT hf (times hz hy) hx, commT hf hz (times hy hx),
    commT hf hy hx, mul_comm z y, mul_comm y x]
  abel

private lemma shiftRight (hf : good f) (hs : shiftRule f) {x y z : ℝ}
    (hx : unitK x) (hy : unitK y) (hz : unitK z) :
    defect f x y (half*z) = defect f x y z := by
  rw [reverseDefect hf (times halfUnit hz) hy hx, shiftLeft hs hz hy hx,
    reverseDefect hf hx hy hz, neg_neg]

private lemma shrink (P : ℝ → Prop) {r : ℝ} (hr : 0 < r)
    (step : ∀ x, unitK x → P (half*x) → P x)
    (small : ∀ x, unitK x → x < r → P x) {x : ℝ} (hx : unitK x) : P x := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr halfUnit.1.2
  suffices aux : ∀ m : ℕ, ∀ u, unitK u → half^m * u < r → P u by
    exact aux n x hx ((mul_lt_of_lt_one_right (pow_pos halfUnit.1.1 n) hx.1.2).trans hn)
  intro m
  induction m with
  | zero =>
    intro u hu h
    exact small u hu (by simpa using h)
  | succ m ih =>
    intro u hu h
    apply step u hu
    apply ih _ (times halfUnit hu)
    rwa [pow_succ, mul_assoc] at h

private def separated (f : RTet → Y) :=
  ∀ x y z, unitK x → unitK y → unitK z → 1 ≤ leg x → 2*leg x < leg y →
    2*leg (x*y) < leg z → defect f x y z = 0

private lemma extendRange (hf : good f) (hs : shiftRule f) (hl : separated f)
    {x y z : ℝ} (hx : unitK x) (hy : unitK y) (hz : unitK z) :
    defect f x y z = 0 := by
  refine shrink (fun u => defect f u y z = 0) halfUnit.1.1
    (fun u hu h => (shiftLeft hs hu hy hz).symm.trans h) ?_ hx
  intro u hu hsmall
  have hu' : 1 ≤ leg u := by
    have hsq := legSq hu
    have h1 : 1 ≤ (1-u)/u := (le_div_iff₀ hu.1.1).mpr (by unfold half at hsmall; linarith)
    nlinarith [(legPos hu).1]
  refine shrink (fun v => defect f u v z = 0) (div_pos hu.1.1 (show (0:ℝ) < 4 by norm_num))
    (fun v hv h => (shiftMiddle hf hs hu hv hz).symm.trans h) ?_ hy
  intro v hv hv'
  refine shrink (fun w => defect f u v w = 0)
    (div_pos (times hu hv).1.1 (show (0:ℝ) < 4 by norm_num))
    (fun w hw h => (shiftRight hf hs hu hv hw).symm.trans h) ?_ hz
  intro w hw hw'
  exact hl u v w hu hv hw hu' (gap hu hv hv') (gap (times hu hv) hw hw')

def H1 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let p (x : ℝ) := 0 < x ∧ x ∈ K
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let pw (L : List RTet) := L.Pairwise fun a b =>
    Disjoint (interior (tetSet a)) (interior (tetSet b))
  ∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y),
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t →
      f (fun i => applyIso R b (t i)) = f t) →
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q →
      (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) →
    (∀ A B C w : R3, ok ![A,B,C,C+w] → ok ![A,B,B+w,C+w] → ok ![A,A+w,B+w,C+w] →
      f ![A,B,C,C+w] + f ![A,B,B+w,C+w] + f ![A,A+w,B+w,C+w] = 0) →
    let O : R3 := ![0,0,0]
    let W (a b e : ℝ) :=
      f ![O,![a,a*b,b],![a,a*b,0],![a,a*e,e]] +
      f ![O,![a,a*b,0],![a,a*e,0],![a,a*e,e]]
    ∀ b c d e, p b → p c → p d → p e →
      d^2 = 1 + 2*b^2 → e^2 = b^2 + c^2 + b^2*c^2 →
      W c b d + (f ![O,![1,b,b],![1,b,e],![1,e,e]] +
        f ![O,![0,0,e],![1,b,e],![1,e,e]]) = 0

def H2 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let p (x : ℝ) := 0 < x ∧ x ∈ K
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let pw (L : List RTet) := L.Pairwise fun a b =>
    Disjoint (interior (tetSet a)) (interior (tetSet b))
  ∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y),
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t →
      f (fun i => applyIso R b (t i)) = f t) →
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q →
      (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) →
    (∀ A B C w : R3, ok ![A,B,C,C+w] → ok ![A,B,B+w,C+w] → ok ![A,A+w,B+w,C+w] →
      f ![A,B,C,C+w] + f ![A,B,B+w,C+w] + f ![A,A+w,B+w,C+w] = 0) →
    let O : R3 := ![0,0,0]
    let W (a b e : ℝ) :=
      f ![O,![a,a*b,b],![a,a*b,0],![a,a*e,e]] +
      f ![O,![a,a*b,0],![a,a*e,0],![a,a*e,e]]
    ∀ a b c d e, p a → p b → p c → p d → p e →
      d^2 = a^2 + b^2 + a^2*b^2 → e^2 = b^2 + c^2 + b^2*c^2 →
      1 ≤ a → 2*a < b → 2*d < c → W c b d = W a b e

theorem main : H1 → H2 → OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1.H1
  try dsimp only
  intro Y inst f hf u v w hu hv hw
  have hg : good f := hf
  have hs : shiftRule f := by
    intro x y hx hy
    have hd := diagonal halfUnit hx
    rw [halfLeg] at hd
    have h := h₁ Y f hg.1 hg.2.1 hg.2.2 (leg x) (leg y) (leg (half*x)) (leg (x*y))
      (legPos hx) (legPos hy) (legPos (times halfUnit hx)) (legPos (times hx hy))
      (by linarith) (diagonal hx hy)
    have hp : posK 1 := ⟨one_pos, K.one_mem⟩
    have hc := capValue hg hp (legPos hx) (legPos (times hx hy)) (grow hx hy).1
    have he : wedge f (leg y) (leg x) (leg (half*x)) + cap f 1 (leg x) (leg (x*y)) = 0 := by
      simpa only [wedge, cap, pt, O, tip, foot, one_mul] using h
    rw [compute hg halfUnit hx hy, halfLeg, sub_eq_zero]
    exact add_right_cancel (he.trans hc.symm)
  have hl : separated f := by
    intro x y z hx hy hz ha hb hc
    rw [compute hg hx hy hz, sub_eq_zero]
    exact h₂ Y f hg.1 hg.2.1 hg.2.2 (leg x) (leg y) (leg z) (leg (x*y)) (leg (y*z))
      (legPos hx) (legPos hy) (legPos hz) (legPos (times hx hy)) (legPos (times hy hz))
      (diagonal hx hy) (diagonal hy hz) ha hb hc
  have hu' : unitK (u : ℝ) := ⟨hu, u.property⟩
  have hv' : unitK (v : ℝ) := ⟨hv, v.property⟩
  have hw' : unitK (w : ℝ) := ⟨hw, w.property⟩
  exact sub_eq_zero.mp (extendRange hg hs hl hu' hv' hw')

end

end OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1_R1
