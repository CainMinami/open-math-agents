import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# The unit shift

Rotate the square corner in both directions and expand in oriented
tetrahedra. Four auxiliary corners cancel. A midpoint subdivision
into two copies and two prisms handles torsion in the value group.
-/

namespace UnitShift

open OMA.S_mo_370516 Filter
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

private lemma edges (A B C D : R3) :
    tetDet ![A,B,C,D] =
      Matrix.det !![B 0-A 0, B 1-A 1, B 2-A 2;
                    C 0-A 0, C 1-A 1, C 2-A 2;
                    D 0-A 0, D 1-A 1, D 2-A 2] := by
  unfold tetDet
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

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

private lemma detLine (A B C D : R3) (r : ℝ) :
    tetDet ![A,B,(1-r) • B + r • C,D] = r * tetDet ![A,B,C,D] ∧
    tetDet ![A,(1-r) • B + r • C,C,D] = (1-r) * tetDet ![A,B,C,D] := by
  constructor <;> rw [edges, edges, Matrix.det_fin_three, Matrix.det_fin_three] <;>
    simp <;> ring

private lemma interiorCut (A B C D M : R3) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hm : M = (1-r) • B + r • C) (hn : tetDet ![A,B,C,D] ≠ 0) :
    Disjoint (interior (tetSet ![A,B,M,D])) (interior (tetSet ![A,M,C,D])) := by
  let g (x : R3) := tetDet ![A,x,M,D] / tetDet ![A,B,C,D]
  have hB : g B = r := by
    unfold g
    rw [hm, (detLine A B C D r).1, mul_div_cancel_right₀ _ hn]
  have hC : g C = -(1-r) := by
    have hs : tetDet ![A,C,M,D] = -tetDet ![A,M,C,D] := by
      rw [edges, edges, Matrix.det_fin_three, Matrix.det_fin_three]
      simp
      ring
    unfold g
    rw [hs, hm, (detLine A B C D r).2, neg_div, mul_div_cancel_right₀ _ hn]
  have hw (V : R3) (i j k l : ℝ) (h : i+j+k+l = 1) :
      g (i • A + j • V + k • M + l • D) = j * g V := by
    have hi : i = 1 - j - k - l := by linarith
    unfold g
    rw [hi, ← mul_div_assoc]
    congr 1
    rw [edges, edges, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  rw [Set.disjoint_left]
  intro x hx hy
  have hpos : 0 ≤ g x := by
    obtain ⟨i,j,k,l,_,hj,_,_,h,rfl⟩ := weights (interior_subset hx)
    rw [hw B i j k l h, hB]
    exact mul_nonneg hj hr.le
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • (B-A) ∈ tetSet ![A,M,C,D] := by
    have hcont : Continuous (fun t : ℝ => x + t • (B-A)) := by fun_prop
    have ht : Tendsto (fun t : ℝ => x + t • (B-A)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have ht' : Tendsto (fun t : ℝ => x + t • (B-A)) (𝓝[>] (0 : ℝ))
          (𝓝 (x + (0 : ℝ) • (B-A))) := hcont.continuousWithinAt
      simpa only [zero_smul, add_zero] using ht'
    exact ht (mem_interior_iff_mem_nhds.mp hy)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht0⟩ := (he.and hp).exists
  have hneg : g (x + t • (B-A)) ≤ 0 := by
    obtain ⟨i,j,k,l,_,_,hk,_,h,hh⟩ := weights ht
    rw [hh, add_right_comm (i • A) (j • M), hw C i k j l (by linarith), hC]
    exact mul_nonpos_of_nonneg_of_nonpos hk (by linarith)
  have hs : g (x + t • (B-A)) = g x + t * g B := by
    unfold g
    rw [← mul_div_assoc, ← add_div]
    congr 1
    rw [edges, edges, edges]
    simp [Matrix.det_fin_three]
    ring
  rw [hs, hB] at hneg
  exact (add_pos_of_nonneg_of_pos hpos (mul_pos ht0 hr)).not_ge hneg

private lemma divide (hf : good f) {A B C D M : R3} (r : ℝ)
    (hr : 0 < r) (hr' : r < 1) (he : M = (1-r) • B + r • C)
    (h : ok ![A,B,C,D]) (h₁ : ok ![A,B,M,D]) (h₂ : ok ![A,M,C,D]) :
    f ![A,B,C,D] = f ![A,B,M,D] + f ![A,M,C,D] := by
  have hu := splitHull (A := A) (D := D) (sub_pos.mpr hr') hr (by ring) he
  have hj := interiorCut A B C D M r hr hr' he h.2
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

-- Keep the cut parameters and the matrices in the intermediate field.
private abbrev L := ↥K
private abbrev V := Fin 3 → L
private def point (A : V) : R3 := fun i => A i
private def box (A B C D : V) : RTet := ![point A, point B, point C, point D]
private def mat (A B C D : V) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of ![B-A,C-A,D-A]
private def det (A B C D : V) := (mat A B C D).det

private lemma formula (A B C D : V) :
    det A B C D =
    (B 0-A 0)*(C 1-A 1)*(D 2-A 2) - (B 0-A 0)*(C 2-A 2)*(D 1-A 1) -
    (B 1-A 1)*(C 0-A 0)*(D 2-A 2) + (B 1-A 1)*(C 2-A 2)*(D 0-A 0) +
    (B 2-A 2)*(C 0-A 0)*(D 1-A 1) - (B 2-A 2)*(C 1-A 1)*(D 0-A 0) := by
  simp [det, mat, Matrix.det_fin_three]

private lemma castDet (A B C D : V) :
    tetDet (box A B C D) = (det A B C D : ℝ) := by
  rw [box, edges, Matrix.det_fin_three, formula]
  simp [point]

private lemma valid (A B C D : V) (h : det A B C D ≠ 0) : ok (box A B C D) := by
  refine verts (A := point A) (B := point B) (C := point C) (D := point D)
    (fun i => (A i).property) (fun i => (B i).property)
    (fun i => (C i).property) (fun i => (D i).property) ?_
  change tetDet (box A B C D) ≠ 0
  rw [castDet]
  exact fun e => h (Subtype.ext e)

private def sgn (d : L) (y : Y) : Y :=
  if (d : ℝ) = 0 then 0 else if 0 < (d : ℝ) then y else -y

private lemma sgnZero (y : Y) : sgn 0 y = 0 := by simp [sgn]

private lemma sgnNeg (d : L) (y : Y) : sgn (-d) y = -sgn d y := by
  have hn : ((-d : L) : ℝ) = -(d : ℝ) := rfl
  unfold sgn
  rw [hn]
  rcases lt_trichotomy (d : ℝ) 0 with h | h | h
  · have hp := neg_pos.mpr h
    rw [if_neg hp.ne',if_pos hp,if_neg h.ne,if_neg h.not_gt,neg_neg]
  · simp [h]
  · have hp := neg_neg_of_pos h
    rw [if_neg hp.ne,if_neg hp.not_gt,if_neg h.ne',if_pos h]

private lemma sgnMul (r d : L) (hr : 0 < (r : ℝ)) (y : Y) :
    sgn (r*d) y = sgn d y := by
  simp [sgn, hr.ne', mul_pos_iff_of_pos_left hr]

private def S (f : RTet → Y) (A B C D : V) :=
  sgn (det A B C D) (f (box A B C D))

private lemma flat {A B C D : V} (h : det A B C D = 0) : S f A B C D = 0 := by
  rw [S,h,sgnZero]

private lemma flip (hf : good f) {A B C D E F G H : V}
    (hd : det A B C D = -det E F G H)
    (he : Set.range (box A B C D) = Set.range (box E F G H)) :
    S f A B C D = -S f E F G H := by
  by_cases h : det E F G H = 0
  · rw [flat h, flat (hd.trans (by rw [h,neg_zero])), neg_zero]
  unfold S
  rw [hd, sgnNeg, permute hf (valid A B C D (by rw [hd]; exact neg_ne_zero.mpr h))
    (valid E F G H h) he]

private lemma sw1 (hf : good f) (A B C D : V) :
    S f B A C D = -S f A B C D := by
  apply flip hf
  · rw [formula, formula]
    ring
  · rw [box, box, range4, range4]
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private lemma sw2 (hf : good f) (A B C D : V) :
    S f A C B D = -S f A B C D := by
  apply flip hf
  · rw [formula, formula]
    ring
  · rw [box, box, range4, range4]
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private lemma sw3 (hf : good f) (A B C D : V) :
    S f A B D C = -S f A B C D := by
  apply flip hf
  · rw [formula, formula]
    ring
  · rw [box, box, range4, range4]
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private lemma splitIn (hf : good f) (A B C D M : V) (r : L)
    (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) < 1) (he : M = (1-r) • B + r • C) :
    S f A B C D = S f A B M D + S f A M C D := by
  have h₁ : det A B M D = r * det A B C D := by
    rw [he,formula,formula]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ : det A M C D = (1-r) * det A B C D := by
    rw [he,formula,formula]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hp : 0 < ((1-r : L) : ℝ) := by simpa using sub_pos.mpr hr'
  by_cases h : det A B C D = 0
  · rw [flat h, flat (h₁.trans (by rw [h,mul_zero])), flat (h₂.trans (by rw [h,mul_zero])),
      add_zero]
  have hm : point M = (1-(r : ℝ)) • point B + (r : ℝ) • point C := by
    rw [he]
    ext i
    simp [point]
  have h₃ : r ≠ 0 := fun e => hr.ne' (congrArg Subtype.val e)
  have h₄ : 1-r ≠ 0 := fun e => hp.ne' (congrArg Subtype.val e)
  have hv : f (box A B C D) = f (box A B M D) + f (box A M C D) :=
    divide hf r hr hr' hm (valid A B C D h)
      (valid A B M D (by rw [h₁]; exact mul_ne_zero h₃ h))
      (valid A M C D (by rw [h₂]; exact mul_ne_zero h₄ h))
  unfold S
  rw [hv,h₁,h₂,sgnMul _ _ hr,sgnMul _ _ hp]
  unfold sgn
  split_ifs <;> abel

private lemma cut (hf : good f) (A B C D M : V) (r : L)
    (he : M = (1-r) • B + r • C) :
    S f A B C D = S f A B M D + S f A M C D := by
  rcases lt_trichotomy (r : ℝ) 0 with hn | hz | hp
  · have h : 0 < 1-(r : ℝ) := by linarith
    have hu : 1-r ≠ 0 := by
      intro e
      have hh : (r : ℝ) = 1 := congrArg Subtype.val (sub_eq_zero.mp e).symm
      linarith
    have hm : B = (1-(-r/(1-r))) • M + (-r/(1-r)) • C := by
      rw [he]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp; ring
    have hh := splitIn hf A M C D B (-r/(1-r)) (by
      simpa using div_pos (neg_pos.mpr hn) h)
      (by simpa using (div_lt_one h).mpr (show -(r : ℝ) < 1-(r : ℝ) by linarith)) hm
    rw [hh,sw2 hf A B M D]
    abel
  · have h : r = 0 := Subtype.ext hz
    rw [h] at he
    simp only [sub_zero,one_smul,zero_smul,add_zero] at he
    rw [he, flat (show det A B B D = 0 by rw [formula]; ring),zero_add]
  rcases lt_trichotomy (r : ℝ) 1 with hl | hz | hl
  · exact splitIn hf A B C D M r hp hl he
  · have h : r = 1 := Subtype.ext hz
    rw [h] at he
    simp only [sub_self,zero_smul,one_smul,zero_add] at he
    rw [he, flat (show det A C C D = 0 by rw [formula]; ring),add_zero]
  have hu : r ≠ 0 := fun e => hp.ne' (congrArg Subtype.val e)
  have hm : C = (1-1/r) • B + (1/r) • M := by
    rw [he]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp; ring
  have hh := splitIn hf A B M D C (1/r) (by simpa using one_div_pos.mpr hp)
    (by simpa using (div_lt_one hp).mpr hl) hm
  rw [hh,sw2 hf A M C D]
  abel

private def half (A : V) : V := (1/2 : L) • A
private def H (f : RTet → Y) (A B C D : V) :=
  S f (half A) (half B) (half C) (half D)

private lemma ex1 (hf : good f) (A B C D : V) :
    H f B A C D = -H f A B C D :=
  sw1 hf _ _ _ _

private lemma ex2 (hf : good f) (A B C D : V) :
    H f A C B D = -H f A B C D :=
  sw2 hf _ _ _ _

private lemma ex3 (hf : good f) (A B C D : V) :
    H f A B D C = -H f A B C D :=
  sw3 hf _ _ _ _

private lemma line (hf : good f) (A B C D M : V) (r : L)
    (he : M = (1-r) • B + r • C) :
    H f A B C D = H f A B M D + H f A M C D := by
  unfold H
  apply cut hf _ _ _ _ _ r
  rw [he]
  unfold half
  module

private lemma firstLine (hf : good f) (A B C D M : V) (r : L)
    (he : M = (1-r) • A + r • B) :
    H f A B C D = H f A M C D + H f M B C D := by
  have h := line hf C A B D M r he
  rw [ex1 hf A C B D, ex2 hf A B C D, ex1 hf A C M D, ex2 hf A M C D,
    ex1 hf M C B D, ex2 hf M B C D] at h
  simpa only [neg_neg] using h

private lemma fromNeg {x y : Y} (h : -x = y) : x = -y := by rw [← h,neg_neg]

private lemma triAux (hf : good f) (A B C D X : V) (i j k : L)
    (hs : i+j+k = 1) (hp : i+j ≠ 0) (he : X = i • A + j • B + k • C) :
    H f A B C D = H f X B C D + H f A X C D + H f A B X D := by
  let M := (1-j/(i+j)) • A + (j/(i+j)) • B
  have hx : X = (1-k) • M + k • C := by
    rw [he, show 1-k = i+j by linear_combination -hs]
    funext l
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have h₁ := line hf A M C D X k hx
  have h₂ := line hf B M C D X k hx
  rw [ex1 hf M B C D,ex1 hf M B X D,ex1 hf X B C D] at h₂
  rw [firstLine hf A B C D M (j/(i+j)) rfl, firstLine hf A B X D M (j/(i+j)) rfl,
    h₁, show H f M B C D = H f M B X D + H f X B C D by
      rw [fromNeg h₂]; abel]
  abel

private lemma tri (hf : good f) (A B C D X : V) (i j k : L)
    (hs : i+j+k = 1) (he : X = i • A + j • B + k • C) :
    H f A B C D = H f X B C D + H f A X C D + H f A B X D := by
  by_cases h : i+j ≠ 0
  · exact triAux hf A B C D X i j k hs h he
  by_cases h' : i+k ≠ 0
  · have ht := triAux hf A C B D X i k j (by linear_combination hs) h'
      (by rw [he]; module)
    rw [ex2 hf A B C D,ex2 hf X B C D,ex2 hf A B X D,ex2 hf A X C D] at ht
    rw [show H f A B C D = -( -H f X B C D + -H f A B X D + -H f A X C D)
      from (fromNeg ht)]
    abel
  have hn : k+j ≠ 0 := by
    have h₀ := not_ne_iff.mp h
    have h₁ := not_ne_iff.mp h'
    intro e
    have : (2 : L) = 0 := by linear_combination h₀ + h₁ + e - 2 * hs
    norm_num at this
  have ht := triAux hf C B A D X k j i (by linear_combination hs) hn
    (by rw [he]; module)
  have rev (P Q R : V) : H f R Q P D = -H f P Q R D := by
    rw [ex1 hf Q R P D,ex2 hf Q P R D,ex1 hf P Q R D]
    abel
  rw [rev A B C,rev A B X,rev A X C,rev X B C] at ht
  rw [fromNeg ht]
  abel

private def dot (A B : V) : L := A 0*B 0 + A 1*B 1 + A 2*B 2

private def right (A B C D : V) (x y z : L) :=
  dot (B-A) (B-A) = x ∧ dot (C-B) (C-B) = y ∧ dot (D-C) (D-C) = z ∧
  dot (B-A) (C-B) = 0 ∧ dot (B-A) (D-C) = 0 ∧ dot (C-B) (D-C) = 0

private lemma gram {A B C D : V} {x y z : L} (h : right A B C D x y z) :
    mat (half A) (half B) (half C) (half D) *
      (mat (half A) (half B) (half C) (half D)).transpose =
      !![x/4,x/4,x/4; x/4,(x+y)/4,(x+y)/4; x/4,(x+y)/4,(x+y+z)/4] := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  rw [← ha,← hb,← hc]
  simp only [dot, Pi.sub_apply] at hd he hf
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three,mat,half,dot]
  · ring
  · linear_combination hd / 4
  · linear_combination (hd + he) / 4
  · linear_combination hd / 4
  · linear_combination hd / 2
  · linear_combination hd / 2 + (he + hf) / 4
  · linear_combination (hd + he) / 4
  · linear_combination hd / 2 + (he + hf) / 4
  · linear_combination (hd + he + hf) / 2

-- The algebraic matrix W U⁻¹ matches the two triples of edge vectors.
private lemma rigid (hf : good f) {A B C D E F G J : V}
    (hn : det A B C D ≠ 0)
    (hg : mat A B C D * (mat A B C D).transpose =
      mat E F G J * (mat E F G J).transpose) :
    f (box A B C D) = f (box E F G J) := by
  let U := (mat A B C D).transpose
  let W := (mat E F G J).transpose
  have hu : IsUnit U.det := by
    unfold U
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hn
  have ht : U.transpose * U = W.transpose * W := by
    simpa only [U,W,Matrix.transpose_transpose] using hg
  let R := W * U⁻¹
  have hr : R.transpose * R = 1 := by
    unfold R
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W.transpose,
      ← ht, Matrix.mul_assoc U.transpose, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.transpose_one]
  have hm : R * U = W := by
    unfold R
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (R i j : ℝ)
  let b : V := fun i => E i - ∑ j, R i j * A j
  have hT : IsOrthogonal T := by
    unfold IsOrthogonal
    ext i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) L => (M i j : ℝ)) hr
    by_cases hij : i = j <;>
      simpa [T, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hij] using h
  have hi := hf.1 T (point b) (box A B C D) hT
    (fun i j => (R i j).property) (fun i => (b i).property) (valid _ _ _ _ hn)
  have ha (P Q : V) (h : ∀ i, (∑ j, R i j * (P j-A j)) = Q i - E i) :
      applyIso T (point b) (point P) = point Q := by
    ext i
    have hh : (∑ j, R i j * P j) + b i = Q i := by
      simp only [b,Fin.sum_univ_three]
      have hx := h i
      rw [Fin.sum_univ_three] at hx
      linear_combination hx
    simpa [applyIso,T,point,Fin.sum_univ_three] using congrArg Subtype.val hh
  have hcol (j i : Fin 3) :
      (∑ k, R i k * (![B,C,D] j k - A k)) = ![F,G,J] j i - E i := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) L => M i j) hm
    fin_cases j <;> simpa [Matrix.mul_apply,U,W,mat] using h
  have he : (fun i => applyIso T (point b) (box A B C D i)) = box E F G J := by
    funext i
    fin_cases i
    · exact ha A E (by simp)
    · exact ha B F (hcol 0)
    · exact ha C G (hcol 1)
    · exact ha D J (hcol 2)
  rw [he] at hi
  exact hi.symm

private lemma halfDet (A B C D : V) :
    det (half A) (half B) (half C) (half D) = det A B C D / 8 := by
  rw [formula,formula]
  simp [half]
  ring

private lemma matchH (hf : good f) {A B C D E F G J : V} {x y z : L}
    (h : right A B C D x y z) (h' : right E F G J x y z)
    (hd : det A B C D = det E F G J) : H f A B C D = H f E F G J := by
  unfold H S
  have he := (gram h).trans (gram h').symm
  rw [halfDet, halfDet, ← hd]
  by_cases hn : det A B C D = 0
  · rw [hn,zero_div,sgnZero,sgnZero]
  rw [rigid hf (by rw [halfDet]; exact div_ne_zero hn (by norm_num)) he]

private lemma oppositeH (hf : good f) {A B C D E F G J : V} {x y z : L}
    (h : right A B C D x y z) (h' : right E F G J x y z)
    (hd : det A B C D = -det E F G J) : H f A B C D = -H f E F G J := by
  unfold H S
  have he := (gram h).trans (gram h').symm
  rw [halfDet, halfDet, hd, neg_div, sgnNeg]
  by_cases hn : det E F G J = 0
  · rw [hn,zero_div,sgnZero,sgnZero]
  rw [rigid hf (by rw [halfDet,hd]; exact div_ne_zero (neg_ne_zero.mpr hn) (by norm_num)) he]

private lemma cut03 (hf : good f) (A B C D M : V)
    (he : M = (1-(1/2 : L)) • A + (1/2 : L) • D) :
    S f A B C D = S f A B C M + S f M B C D := by
  have h := cut hf B A D C M (1/2) he
  rw [sw1 hf A B D C,
    sw3 hf A B C D,
    sw1 hf A B M C,
    sw3 hf A B C M,
    sw1 hf M B D C,
    sw3 hf M B C D] at h
  simpa only [neg_neg] using h

private lemma cut02 (hf : good f) (A B C D M : V)
    (he : M = (1-(1/2 : L)) • A + (1/2 : L) • C) :
    S f A B C D = S f A B M D + S f M B C D := by
  have h := cut hf B A C D M (1/2) he
  rw [sw1 hf A B C D,
    sw1 hf A B M D,
    sw1 hf M B C D] at h
  rw [fromNeg h]
  abel

private lemma cut01 (hf : good f) (A B C D M : V)
    (he : M = (1-(1/2 : L)) • A + (1/2 : L) • B) :
    S f A B C D = S f A M C D + S f M B C D := by
  have h := cut hf C A B D M (1/2) he
  rw [sw1 hf A C B D,
    sw2 hf A B C D,
    sw1 hf A C M D,
    sw2 hf A M C D,
    sw1 hf M C B D,
    sw2 hf M B C D] at h
  simpa only [neg_neg] using h

private lemma cut13 (hf : good f) (A B C D M : V)
    (he : M = (1-(1/2 : L)) • B + (1/2 : L) • D) :
    S f A B C D = S f A B C M + S f A M C D := by
  have h := cut hf A B D C M (1/2) he
  rw [sw3 hf A B C D,
    sw3 hf A B C M,
    sw3 hf A M C D] at h
  rw [fromNeg h]
  abel

private lemma cut23 (hf : good f) (A B C D M : V)
    (he : M = (1-(1/2 : L)) • C + (1/2 : L) • D) :
    S f A B C D = S f A B C M + S f A B M D := by
  have h := cut hf A C D B M (1/2) he
  rw [sw3 hf A C B D,
    sw2 hf A B C D,
    sw3 hf A C B M,
    sw2 hf A B C M,
    sw3 hf A M B D,
    sw2 hf A B M D] at h
  simpa only [neg_neg] using h

private lemma prism (hf : good f) (A B C w : V) :
    S f A B C (C+w) - S f A B (B+w) (C+w) + S f A (A+w) (B+w) (C+w) = 0 := by
  have h₂ : det A B (B+w) (C+w) = -det A B C (C+w) := by
    simp only [formula,Pi.add_apply]
    ring
  have h₃ : det A (A+w) (B+w) (C+w) = det A B C (C+w) := by
    simp only [formula,Pi.add_apply]
    ring
  unfold S
  rw [h₂,h₃,sgnNeg,sub_neg_eq_add]
  by_cases hn : det A B C (C+w) = 0
  · rw [hn,sgnZero,sgnZero,sgnZero,add_zero,add_zero]
  have h : f (box A B C (C+w)) + f (box A B (B+w) (C+w)) +
      f (box A (A+w) (B+w) (C+w)) = 0 :=
    hf.2.2 (point A) (point B) (point C) (point w) (valid A B C (C+w) hn)
      (valid A B (B+w) (C+w) (by rw [h₂]; exact neg_ne_zero.mpr hn))
      (valid A (A+w) (B+w) (C+w) (by rw [h₃]; exact hn))
  unfold sgn
  split
  · abel
  split
  · exact h
  rw [← neg_add,← neg_add,h,neg_zero]

private lemma translated (hf : good f) (A B C w : V) :
    S f w (A+w) (B+w) (C+w) = S f 0 A B C := by
  have hd : det w (A+w) (B+w) (C+w) = det 0 A B C := by simp [formula]
  unfold S
  rw [hd]
  by_cases h : det 0 A B C = 0
  · rw [h,sgnZero,sgnZero]
  have he : mat w (A+w) (B+w) (C+w) = mat 0 A B C := by simp [mat]
  rw [rigid hf (show det w (A+w) (B+w) (C+w) ≠ 0 by rw [hd]; exact h) (show mat w (A+w) (B+w) (C+w) *
    (mat w (A+w) (B+w) (C+w)).transpose = mat 0 A B C * (mat 0 A B C).transpose
      by rw [he])]

-- The middle six cells form prisms with translations a and c-b.
private lemma doubling (hf : good f) (A B C : V) :
    S f 0 A B C = H f 0 A B C + H f 0 A B C := by
  let a := half A
  let b := half B
  let c := half C
  let m := b+a
  let n := c+a
  let p := b+c
  have ha : a+a = A := by unfold a half; module
  have hb : b+b = B := by unfold b half; module
  have hc : c+c = C := by unfold c half; module
  have h₁ := prism hf c b a a
  rw [ha] at h₁
  change S f c b a A - S f c b m A + S f c n m A = 0 at h₁
  rw [sw2 hf c a b A,sw1 hf a c b A,sw3 hf a c A b,sw2 hf a A c b,sw3 hf a A b c,
    sw1 hf b c m A,sw3 hf b c A m,sw2 hf b A c m,sw3 hf b A m c,
    sw3 hf c n A m,sw2 hf c A n m,sw3 hf c A m n] at h₁
  have h₂ := prism hf B m b (c-b)
  rw [show b+(c-b) = c by abel,show m+(c-b) = n by unfold m n; abel,
    show B+(c-b) = p by rw [← hb]; unfold p; abel] at h₂
  rw [sw2 hf B b m c,sw1 hf b B m c,sw2 hf b m B c,
    sw3 hf B m c n,sw2 hf B c m n,sw1 hf c B m n,sw2 hf c m B n,
    sw3 hf B p c n,sw2 hf B c p n,sw1 hf c B p n,sw3 hf c B n p,sw2 hf c n B p] at h₂
  have h₃ := translated hf a b c c
  rw [hc,add_comm a c] at h₃
  change S f c n p C = S f 0 a b c at h₃
  have hm : m = (1-(1/2 : L)) • A + (1/2 : L) • B := by unfold m a b half; module
  rw [cut03 hf 0 A B C c (by unfold c half; module),
    cut02 hf 0 A B c b (by unfold b half; module),
    cut01 hf 0 A b c a (by unfold a half; module),cut hf b A B c m (1/2) hm,
    cut13 hf c A B C n (by unfold n c a half; module),cut hf c A B n m (1/2) hm,
    cut23 hf c n B C p (by unfold p b c half; module),h₃]
  have hz : half 0 = 0 := by simp [half]
  unfold H
  rw [hz]
  change _ = S f 0 a b c + S f 0 a b c
  simp only [neg_neg] at h₁ h₂
  symm
  calc
    _ = S f 0 a b c + S f 0 a b c - 0 - 0 := by abel
    _ = _ := by
      conv_lhs =>
        arg 1
        arg 2
        rw [← h₁]
      conv_lhs =>
        arg 2
        rw [← h₂]
      abel

private lemma frontTri (hf : good f) (O A B C X : V) (i k : L)
    (he : X = i • A + (1-i-k) • B + k • C) :
    H f O A B C = H f O B C X - H f O A C X + H f O A B X := by
  have h := tri hf A B C O X i (1-i-k) k (by ring) he
  have move (P Q R : V) : H f P Q R O = -H f O P Q R := by
    rw [ex3 hf P Q O R,ex2 hf P O Q R,ex1 hf O P Q R]
    abel
  rw [move A B C,move X B C,move A X C,move A B X,ex2 hf O B X C,
    ex3 hf O B C X,ex3 hf O A C X] at h
  rw [fromNeg h]
  abel

private def pt (x y z : L) : V := ![x,y,z]
private lemma coord0 (x y z : L) : pt x y z 0 = x := rfl
private lemma coord1 (x y z : L) : pt x y z 1 = y := rfl
private lemma coord2 (x y z : L) : pt x y z 2 = z := rfl

private def A := pt 1 0 0
private def B (b : L) := pt 1 b 0
private def U (b : L) := pt 1 b b
private def M (b h : L) := pt 1 b h
private def P (b h : L) := pt 1 b (b+h)
private def E (b h k : L) := pt (1-k) (b-b*k) (b+h)
private def F (b h : L) := pt 1 (b-h) (b+h)

-- Expand the two triangles in the plane x = 1 about their common line BU.
private lemma faceOne (hf : good f) (b h : L) (hb : b ≠ 0) (hh : h ≠ 0) :
    H f 0 A (M b h) (F b h) - H f 0 A (B b) (U b) =
    H f 0 (U b) (M b h) (F b h) + H f 0 A (U b) (F b h) -
    H f 0 A (B b) (M b h) := by
  have h₁ := frontTri hf 0 A (B b) (M b h) (F b h) (h/b) ((b+h)/h) (by
    funext i
    fin_cases i <;> simp [A,B,M,F,pt] <;> field_simp <;> ring)
  have h₂ := frontTri hf 0 A (B b) (U b) (F b h) (h/b) ((b+h)/b) (by
    funext i
    fin_cases i <;> simp [A,B,U,F,pt] <;> field_simp <;> ring)
  have h₃ := line hf 0 (B b) (M b h) (F b h) (U b) (b/h) (by
    funext i
    fin_cases i <;> simp [B,M,U,pt] <;> (field_simp; try ring))
  rw [h₁,h₂,h₃]
  abel

-- Expand in the plane y = bx. The line UM can collapse to a point.
private lemma faceTwo (hf : good f) (b h k : L) :
    H f 0 (U b) (E b h k) (F b h) - H f (M b h) (P b h) (E b h k) (F b h) =
    H f 0 (U b) (M b h) (F b h) + H f 0 (M b h) (E b h k) (F b h) -
    H f (U b) (P b h) (E b h k) (F b h) := by
  by_cases hn : h-b = 0
  · have h₀ : M b h = U b := by rw [sub_eq_zero.mp hn]; rfl
    have hz : H f 0 (U b) (U b) (F b h) = 0 := by
      unfold H
      apply flat
      rw [formula]
      ring
    rw [h₀,hz,zero_add]
  let t := (h+b*k)/(h-b)
  have h₁ := tri hf 0 (U b) (M b h) (F b h) (E b h k) k (1-k-t) t (by ring) (by
    funext i
    fin_cases i <;> simp [t,U,M,E,pt] <;> field_simp <;> ring)
  have h₂ := firstLine hf (U b) (M b h) (E b h k) (F b h) (P b h) (h/(h-b)) (by
    funext i
    fin_cases i <;> simp [U,M,P,pt] <;> field_simp <;> ring)
  rw [ex1 hf (U b) (E b h k) (M b h) (F b h),ex2 hf (U b) (M b h) (E b h k) (F b h),
    ex2 hf 0 (M b h) (E b h k) (F b h),h₂,
    ex1 hf (M b h) (P b h) (E b h k) (F b h)] at h₁
  rw [h₁]
  abel

private def T (f : RTet → Y) (a b : L) :=
  H f 0 (pt a 0 0) (pt a (a*b) 0) (pt a (a*b) b)

private lemma standard (a b : L) :
    right 0 (pt a 0 0) (pt a (a*b) 0) (pt a (a*b) b) (a^2) ((a*b)^2) (b^2) := by
  simp [right,dot,pt,pow_two]

private lemma rot (hf : good f) {b h e : L} (he : e^2 = b^2+h^2) :
    H f 0 A (M b h) (F b h) = T f 1 e := by
  refine matchH hf ?_ (standard 1 e) ?_
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,A,M,F,coord0,coord1,coord2,Pi.sub_apply,Pi.zero_apply]
    · ring
    · linear_combination -he
    · linear_combination -he
    · ring
    · ring
    · ring
  · simp only [formula,A,M,F,coord0,coord1,coord2,Pi.zero_apply]
    linear_combination -he

-- Here h = ±c√(1+b²) and k = bh/(1+b²).
private structure Frame (b c d e h k : L) : Prop where
  diag : d^2 = 1+2*b^2
  side : e^2 = b^2+h^2
  height : h^2 = (1+b^2)*c^2
  proj : (1+b^2)*k = b*h
  mix : h*k = b*c^2
  sq : (1+b^2)*k^2 = b^2*c^2

variable {b c d e h k : L}

private lemma reverseFrame (q : Frame b c d e h k) : Frame b c d e (-h) (-k) :=
  ⟨q.diag, by rw [neg_sq,q.side],by rw [neg_sq,q.height],
    by linear_combination -q.proj,by rw [neg_mul_neg,q.mix],by rw [neg_sq,q.sq]⟩

private lemma reverseH (hf : good f) (X Y Z W : V) :
    H f W Z Y X = H f X Y Z W := by
  rw [ex1 hf Z W Y X,ex2 hf Z Y W X,ex3 hf Z Y X W,ex1 hf Y Z X W,
    ex2 hf Y X Z W,ex1 hf X Y Z W]
  abel

private lemma outer (hf : good f) (q : Frame b c d e h k) :
    H f 0 (U b) (E b h k) (F b h) = T f c d := by
  have hr : right (F b h) (E b h k) (U b) 0 (c^2) ((c*d)^2) (d^2) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,F,E,U,coord0,coord1,coord2,Pi.sub_apply,Pi.zero_apply]
    · linear_combination q.sq + q.height - 2*b*q.mix
    · linear_combination q.sq + q.height - c^2*q.diag
    · linear_combination -q.diag
    · linear_combination -q.sq + b*q.mix
    · linear_combination q.proj
    · linear_combination -q.proj
  have hv : H f (F b h) (E b h k) (U b) 0 = T f c d := by
    refine matchH hf hr (standard c d) ?_
    simp only [formula,F,E,U,coord0,coord1,coord2,Pi.zero_apply]
    linear_combination q.height + b*q.mix - c^2*q.diag
  exact (reverseH hf 0 (U b) (E b h k) (F b h)).symm.trans hv

private lemma inner (hf : good f) (q : Frame b c d e h k) :
    H f (M b h) (P b h) (E b h k) (F b h) = T f c b := by
  have hr : right (F b h) (E b h k) (P b h) (M b h) (c^2) ((c*b)^2) (b^2) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,F,E,P,M,coord0,coord1,coord2,Pi.sub_apply]
    · linear_combination q.sq + q.height - 2*b*q.mix
    · linear_combination q.sq
    · ring
    · linear_combination -q.sq + b*q.mix
    · ring
    · ring
  have hv : H f (F b h) (E b h k) (P b h) (M b h) = T f c b := by
    refine matchH hf hr (standard c b) ?_
    simp only [formula,F,E,P,M,coord0,coord1,coord2,Pi.zero_apply]
    linear_combination b*q.mix
  exact (reverseH hf (M b h) (P b h) (E b h k) (F b h)).symm.trans hv

private def remnant (f : RTet → Y) (b h k : L) :=
  H f 0 (M b h) (E b h k) (F b h) - H f (U b) (P b h) (E b h k) (F b h) -
  H f 0 A (U b) (F b h) + H f 0 A (B b) (M b h)

private lemma aux₁ {u v : L} (s : Frame b c d e u v) :
    right 0 (M b u) (E b u v) (F b u)
      (1+b^2+u^2) (b^2*c^2+b^2) (c^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,M,E,F,coord0,coord1,coord2,Pi.sub_apply,Pi.zero_apply]
  · ring
  · linear_combination s.sq
  · linear_combination s.sq + s.height - 2*b*s.mix
  · linear_combination -s.proj
  · linear_combination s.proj
  · linear_combination -s.sq + b*s.mix

private lemma aux₂ {u v : L} (s : Frame b c d e u v) :
    right (U b) (P b u) (E b u v) (F b u) (u^2) (b^2*c^2) (c^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,U,P,E,F,coord0,coord1,coord2,Pi.sub_apply]
  · ring
  · linear_combination s.sq
  · linear_combination s.sq + s.height - 2*b*s.mix
  · ring
  · ring
  · linear_combination -s.sq + b*s.mix

private lemma aux₃ (b u : L) : right 0 A (U b) (F b u) 1 (2*b^2) (2*u^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,A,U,F,coord0,coord1,coord2,Pi.sub_apply,Pi.zero_apply] <;> ring

private lemma aux₄ (b u : L) : right 0 A (B b) (M b u) 1 (b^2) (u^2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp only [dot,A,B,M,coord0,coord1,coord2,Pi.sub_apply,Pi.zero_apply] <;> ring

private lemma oddPart (hf : good f) (q : Frame b c d e h k) :
    remnant f b (-h) (-k) = -remnant f b h k := by
  have h₁ := aux₁ (reverseFrame q)
  have h₂ := aux₂ (reverseFrame q)
  have h₃ := aux₃ b (-h)
  have h₄ := aux₄ b (-h)
  rw [neg_sq] at h₁ h₂ h₃ h₄
  unfold remnant
  rw [oppositeH hf h₁ (aux₁ q) (by simp only [formula,M,E,F,coord0,coord1,coord2,Pi.zero_apply]; ring),
    oppositeH hf h₂ (aux₂ q) (by simp only [formula,U,P,E,F,coord0,coord1,coord2]; ring),
    oppositeH hf h₃ (aux₃ b h) (by simp only [formula,A,U,F,coord0,coord1,coord2,Pi.zero_apply]; ring),
    oppositeH hf h₄ (aux₄ b h) (by simp only [formula,A,B,M,coord0,coord1,coord2,Pi.zero_apply]; ring)]
  abel

private lemma expand (hf : good f) (q : Frame b c d e h k) (hb : b ≠ 0) (hh : h ≠ 0) :
    T f c d - T f c b - (T f 1 e - T f 1 b) = remnant f b h k := by
  have h₁ := faceOne hf b h hb hh
  have h₂ := faceTwo hf b h k
  have ht : T f 1 b = H f 0 A (B b) (U b) := by simp [T,A,B,U]
  rw [rot hf q.side, ← ht] at h₁
  rw [outer hf q,inner hf q] at h₂
  rw [h₁,h₂]
  unfold remnant
  abel

private lemma twice (hf : good f) (q : Frame b c d e h k) (hb : b ≠ 0) (hh : h ≠ 0) :
    (T f c d + T f c d) - (T f c b + T f c b) =
    (T f 1 e + T f 1 e) - (T f 1 b + T f 1 b) := by
  have h₁ := expand hf q hb hh
  have h₂ := expand hf (reverseFrame q) hb (neg_ne_zero.mpr hh)
  apply sub_eq_zero.mp
  calc
    _ = (T f c d - T f c b - (T f 1 e - T f 1 b)) +
        (T f c d - T f c b - (T f 1 e - T f 1 b)) := by abel
    _ = remnant f b h k + remnant f b (-h) (-k) := congrArg₂ (· + ·) h₁ h₂
    _ = 0 := by rw [oddPart hf q,add_neg_cancel]

namespace Finish

private def pt (x y z : ℝ) : R3 := ![x,y,z]
private def O := pt 0 0 0
private def base (a : ℝ) := pt a 0 0
private abbrev foot (a b : ℝ) := pt a (a*b) 0
private abbrev tip (a b : ℝ) := pt a (a*b) b
private def stair (a b : ℝ) : RTet := ![O, base a, foot a b, tip a b]
private def posK (x : ℝ) := 0 < x ∧ x ∈ K

private lemma coords {a b z : ℝ} (ha : posK a) (hb : posK b) (hz : z ∈ K) :
    ∀ i, pt a (a*b) z i ∈ K := by
  intro i
  fin_cases i
  · exact ha.2
  · exact K.mul_mem ha.2 hb.2
  · exact hz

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
  refine divide hf (b/e) (div_pos hb.1 he.1) ((div_lt_one he.1).mpr h) ?_ (stairOk ha he)
    (mixedOk ha hb he) (outerOk ha hb he h)
  · have hn := he.1.ne'
    ext i
    fin_cases i <;> simp [foot, base, pt] <;> (field_simp; try ring)

private lemma cutSlope (hf : good f) {a b e : ℝ} (ha : posK a) (hb : posK b)
    (he : posK e) (h : b < e) :
    f ![O,base a,foot a b,tip a e] = f (stair a b) + f ![O,tip a b,foot a b,tip a e] := by
  have h₀ := mixedOk ha hb he
  have h₁ : ok ![O,base a,foot a b,tip a b] := stairOk ha hb
  have h₂ := innerOk ha hb he h
  unfold stair
  rw [← swapValue hf h₀, ← swapValue hf h₁, ← swapValue hf h₂]
  refine divide hf (b/e) (div_pos hb.1 he.1) ((div_lt_one he.1).mpr h) ?_
    (swapLast h₀) (swapLast h₁) (swapLast h₂)
  · have hn := he.1.ne'
    ext i
    fin_cases i <;> simp [tip, base, pt] <;> (field_simp; try ring)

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
    refine divide hf (b/e) (div_pos hb.1 he.1) ((div_lt_one he.1).mpr h) ?_ h₂ h₄ h₅
    · have hn := he.1.ne'
      ext i
      fin_cases i <;> simp [foot, tip, pt] <;> (field_simp; try ring)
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

private lemma full (hf : good f) (a b : L) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    f (stair a b) = T f a b + T f a b := by
  let X := UnitShift.pt a 0 0
  let Y₀ := UnitShift.pt a (a*b) 0
  let Z := UnitShift.pt a (a*b) b
  have hbox : box 0 X Y₀ Z = stair a b := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [box,point,X,Y₀,Z,UnitShift.pt,stair,O,base,foot,tip,pt]
  have hp : 0 < (det 0 X Y₀ Z : ℝ) := by
    rw [← castDet,hbox,stairDet]
    positivity
  have hh := doubling hf X Y₀ Z
  rw [S,sgn,if_neg hp.ne',if_pos hp,hbox] at hh
  exact hh

private lemma makeFrame (b c d e : L) (hd : d^2 = 1+2*b^2)
    (he : e^2 = b^2+c^2+b^2*c^2) (hc : 0 < (c : ℝ)) :
    ∃ h k, h ≠ 0 ∧ Frame b c d e h k := by
  let x := 1+(b : ℝ)^2
  have hx : 0 < x := by unfold x; positivity
  have hs : Real.sqrt x ∈ K := by
    have hm : Real.sqrt x ^ 2 ∈ K := by
      rw [Real.sq_sqrt hx.le]
      exact K.add_mem K.one_mem (K.pow_mem b.property 2)
    change IsIntegral ℚ (Real.sqrt x)
    change IsIntegral ℚ (Real.sqrt x ^ 2) at hm
    exact (isAlgebraic_iff_isIntegral (K := ℚ)).mp
      (IsAlgebraic.of_pow (show 0 < 2 by decide) (isAlgebraic_iff_isIntegral.mpr hm))
  let s : L := ⟨Real.sqrt x,hs⟩
  have hsq : s^2 = 1+b^2 := by
    apply Subtype.ext
    simpa [s,x] using Real.sq_sqrt hx.le
  have hn : s ≠ 0 := fun h => (Real.sqrt_pos.mpr hx).ne' (congrArg Subtype.val h)
  have cn : c ≠ 0 := fun h => hc.ne' (congrArg Subtype.val h)
  refine ⟨s*c,b*c/s,mul_ne_zero hn cn,hd,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,hsq]
    linear_combination he
  · rw [mul_pow,hsq]
  · rw [← hsq]
    field_simp
  · field_simp
  · rw [← hsq]
    field_simp

private lemma shift (hf : good f) {b c d e : ℝ} (hb : posK b) (hc : posK c)
    (hd : posK d) (he : posK e) (hd' : d^2 = 1+2*b^2)
    (he' : e^2 = b^2+c^2+b^2*c^2) :
    f (stair c d) - f (stair c b) = f (stair 1 e) - f (stair 1 b) := by
  let u : L := ⟨b,hb.2⟩
  let v : L := ⟨c,hc.2⟩
  let w : L := ⟨d,hd.2⟩
  let z : L := ⟨e,he.2⟩
  have hw : w^2 = 1+2*u^2 := by
    apply Subtype.ext
    push_cast [w, u]; exact hd'
  have hz : z^2 = u^2+v^2+u^2*v^2 := by
    apply Subtype.ext
    simpa [z,u,v] using he'
  obtain ⟨r,t,hr,hq⟩ := makeFrame u v w z hw hz hc.1
  have h := twice hf hq (fun h => hb.1.ne' (congrArg Subtype.val h)) hr
  rw [← full hf v w hc.1 hd.1,← full hf v u hc.1 hb.1,
    ← full hf 1 z (by simp) he.1,← full hf 1 u (by simp) hb.1] at h
  exact h

end Finish
end
end UnitShift

open UnitShift UnitShift.Finish

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1
  try dsimp only
  intro Y inst f hi hu hp b c d e hb hc hd he h₁ h₂
  have hf : good f := ⟨hi,hu,hp⟩
  have hbd : b < d := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ hd.1.le h 2]
  have hbe : b < e := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ he.1.le h 2,sq_pos_of_pos hc.1,sq_nonneg (b*c)]
  have ho : posK 1 := ⟨one_pos,K.one_mem⟩
  have hv : wedge f c b d = wedge f 1 b e := by
    rw [wedgeValue hf hc hb hd hbd,wedgeValue hf ho hb he hbe]
    exact UnitShift.Finish.shift hf hb hc hd he h₁ h₂
  have h := capValue hf ho hb he hbe
  rw [← hv] at h
  simpa only [wedge,cap,UnitShift.Finish.pt,O,tip,foot,one_mul] using h
