import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-! Credit @eetswa7 with OpenAI Dot agents. Incorporates the archived user-Codex determinant proof (DetLabel, DetCount, Determinants and DetIntersect) with new endpoint line-factor affine normalization and chart transport. -/



/-! A canonical kernel vector for a matrix with dependent columns. -/
namespace DetCap
open Finset Function Module
open scoped Classical

variable {K : Type*} [Field K] {d : ℕ}
variable {W : Type*} [AddCommGroup W] [Module K W]

private abbrev Vec (K : Type*) (d : ℕ) := Fin d → K

/-- Subspace of coordinates strictly before the pivot. -/
private def before (K : Type*) [Field K] (j : Fin d) : Submodule K (Vec K d) where
  carrier := {v | ∀ i, j ≤ i → v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i hi
    simp [hu i hi, hv i hi]
  smul_mem' := by
    intro c u hu i hi
    simp [hu i hi]

private def Pivot (L : Vec K d →ₗ[K] W) (j : Fin d) (v : Vec K d) : Prop :=
  L v = 0 ∧ v j = 1 ∧ (∀ i, j < i → v i = 0) ∧
    Injective (L.domRestrict (before K j))

lemma pivot_exists {L : Vec K d →ₗ[K] W} (hL : ¬Injective L) :
    ∃ v, ∃ j, Pivot L j v := by
  let p := fun j : Fin d => ∃ v, L v = 0 ∧ v j ≠ 0 ∧ ∀ i, j < i → v i = 0
  have last : ∀ u : Vec K d, u ≠ 0 → ∃ j, u j ≠ 0 ∧ ∀ i, j < i → u i = 0 := by
    intro u hu
    let F := univ.filter (fun j => u j ≠ 0)
    have hn : F.Nonempty := by
      by_contra hem
      apply hu
      funext i
      exact Classical.byContradiction fun h => hem ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    refine ⟨F.max' hn, (mem_filter.mp (F.max'_mem hn)).2, fun i hi => ?_⟩
    exact Classical.byContradiction fun h => hi.not_ge (F.le_max' i (mem_filter.mpr ⟨mem_univ _, h⟩))
  let J := univ.filter p
  have hn : J.Nonempty := by
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt LinearMap.ker_eq_bot.mp hL)
    obtain ⟨j, hj, ht⟩ := last v hne
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, v, LinearMap.mem_ker.mp hv, hj, ht⟩⟩
  let j := J.min' hn
  obtain ⟨v, hv, hj, ht⟩ := (mem_filter.mp (J.min'_mem hn)).2
  refine ⟨(v j)⁻¹ • v, j, by simp [hv], by simpa using inv_mul_cancel₀ hj,
    fun i hi => by simp [ht i hi], ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro w hw
  change L (w : Vec K d) = 0 at hw
  change w = 0
  by_contra he
  have hnw : (w : Vec K d) ≠ 0 := fun h => he (Subtype.ext h)
  obtain ⟨i, hi, htail⟩ := last w hnw
  have hmem : i ∈ J := mem_filter.mpr ⟨mem_univ _, w, hw, hi, htail⟩
  exact hi (w.property i (J.min'_le i hmem))

lemma Pivot.minimal {L : Vec K d →ₗ[K] W} {i j : Fin d} {u v : Vec K d}
    (hu : Pivot L i u) (hv : Pivot L j v) : i ≤ j := by
  by_contra! h
  have hm : v ∈ before K i := fun k hk => hv.2.2.1 k (lt_of_lt_of_le h hk)
  have he : (⟨v, hm⟩ : before K i) = 0 := hu.2.2.2 (by
    rw [map_zero]
    exact hv.1)
  have ez : v = 0 := congrArg Subtype.val he
  have := hv.2.1
  simp [ez] at this

lemma Pivot.unique {L : Vec K d →ₗ[K] W} {i j : Fin d} {u v : Vec K d}
    (hu : Pivot L i u) (hv : Pivot L j v) : u = v := by
  have h := le_antisymm (hu.minimal hv) (hv.minimal hu)
  subst j
  have hm : u - v ∈ before K i := by
    intro k hk
    rcases eq_or_lt_of_le hk with hk|hk
    · subst k
      simp [hu.2.1, hv.2.1]
    · simp [hu.2.2.1 k hk, hv.2.2.1 k hk]
  have he : (⟨u-v, hm⟩ : before K i) = 0 := hu.2.2.2 (by
    rw [map_zero]
    change L (u-v) = 0
    simp [hu.1, hv.1])
  exact sub_eq_zero.mp (congrArg Subtype.val he)

lemma Pivot.singular {L : Vec K d →ₗ[K] W} {i : Fin d} {u : Vec K d}
    (hu : Pivot L i u) : ¬ Injective L := by
  intro hi
  have he := hi (hu.1.trans (map_zero L).symm)
  have := hu.2.1
  simp [he] at this

private noncomputable def tag (L : Vec K d →ₗ[K] W) : Vec K d :=
  if h : ¬Injective L then (pivot_exists h).choose else 0

lemma tag_spec {L : Vec K d →ₗ[K] W} (hL : ¬Injective L) :
    ∃ i, Pivot L i (tag L) := by
  rw [tag, dif_pos hL]
  exact (pivot_exists hL).choose_spec

lemma Pivot.eq_tag {L : Vec K d →ₗ[K] W} {i : Fin d} {u : Vec K d}
    (hu : Pivot L i u) : u = tag L := by
  obtain ⟨_, hv⟩ := tag_spec hu.singular
  exact hu.unique hv

lemma before_lt (i : Fin d) : finrank K (before K i) < d := by
  have h : before K i ≠ ⊤ := by
    intro he
    have hm : (fun _ : Fin d => (1 : K)) ∈ before K i := by rw [he]; trivial
    exact one_ne_zero (hm i le_rfl)
  simpa [Vec] using Submodule.finrank_lt h

section Pencil
variable [Fintype K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Apply a left inverse at zero. Each loss of injectivity gives an eigenvector
with a different eigenvalue, even when the matrices are rectangular. -/
lemma pencil (L T : V →ₗ[K] W) (hL : Injective L) :
    #{t : K | ¬Injective (L + t • T)} ≤ finrank K V := by
  obtain ⟨B,hB⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let S := univ.filter (fun t : K => ¬Injective (L + t • T))
  have ex : ∀ t : S, ∃ v, Module.End.HasEigenvector (B.comp T) (-(t.val)⁻¹) v := by
    intro t
    have hs := (mem_filter.mp t.property).2
    have hn : t.val ≠ 0 := by intro h; simp [h,hL] at hs
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt LinearMap.ker_eq_bot.mp hs)
    have e := congrArg B (LinearMap.mem_ker.mp hv)
    have e' : B (L v) = v := by rw [← LinearMap.comp_apply, hB]; rfl
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_zero, map_add,
      map_smul, e'] at e
    refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
    change B (T v) = _
    have eq : t.val • B (T v) = -v := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
    rw [neg_smul, ← smul_neg, ← eq, inv_smul_smul₀ hn]
  choose v hv using ex
  have hi : Injective (fun t : S => -(t.val)⁻¹) := by
    intro s t h
    exact Subtype.ext (inv_injective (neg_injective h))
  have hs := (Module.End.eigenvectors_linearIndependent' (B.comp T) _ hi v hv).fintype_card_le_finrank
  change S.card ≤ _
  simpa only [Fintype.card_coe] using hs
end Pencil
end DetCap


/-! Count points of a cap on a family of singular linear maps. -/
namespace DetCap
open Finset Function Module
open scoped Classical

variable {K X W : Type*} [Field K] [Fintype K]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X] [Fintype X]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A direction at each point of a filtered set suffices if the directions
agree at enough points of the corresponding line. -/
theorem line_count (A S : Finset X) (k r : ℕ) (b : X → X)
    (hA : ∀ T ⊆ A, #T = k + 1 → ¬ Collinear K (T : Set X))
    (h0 : ∀ x ∈ A, b x ≠ 0)
    (h : ∀ x ∈ A, r ≤ #{t : K | x + t • b x ∈ S ∧ b (x + t • b x) = b x}) :
    #A * r ≤ #S * k := by
  let R := fun x y : X => b y = b x ∧ ∃ t : K, y = x + t • b x
  apply card_mul_le_card_mul R
  · intro x hx
    apply (h x hx).trans
    refine card_le_card_of_injOn (fun t : K => x + t • b x) ?_ ?_
    · intro t ht
      obtain ⟨hs,he⟩ := (mem_filter.mp ht).2
      exact (mem_filter.mpr ⟨hs, he, t, rfl⟩)
    · intro t _ u _ he
      exact (smul_left_injective K (h0 x hx)) (add_left_cancel he)
  · intro y _
    by_contra! hn
    obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show k + 1 ≤ _ from hn)
    have hs : T ⊆ A := fun _ hx => (mem_filter.mp (hT hx)).1
    apply hA T hs hc
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨y,b y,?_⟩
    intro x hx
    obtain ⟨he,t,hxy⟩ := (mem_filter.mp (hT hx)).2
    refine ⟨-t,?_⟩
    change x = (-t) • b y + y
    rw [he,hxy,neg_smul,add_comm x,← add_assoc,neg_add_cancel,zero_add]

variable {d : ℕ}

/-- A point where a linear family of maps has a nonzero kernel. -/
private noncomputable def sing (L : X → (Vec K d →ₗ[K] W)) : Finset X :=
  univ.filter fun x => ¬ Injective (L x)

/-- Dependent columns are allowed to have arbitrary corank. -/
theorem dependent_bound (T : X →ₗ[K] Vec K d →ₗ[K] W) (C : Vec K d →ₗ[K] W)
    (hX : finrank K W < finrank K X) (A : Finset X) (k : ℕ)
    (hA : ∀ B ⊆ A, #B = k + 1 → ¬ Collinear K (B : Set X))
    (hS : A ⊆ sing (fun x => C + T x)) :
    #A * (Fintype.card K + 1 - d) ≤ #(sing (fun x => C + T x)) * k := by
  let L := fun x => C + T x
  have ex : ∀ v : Vec K d, ∃ b : X, b ≠ 0 ∧ T b v = 0 := by
    intro v
    obtain ⟨b,hb,he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := T.flip v) hX)
    exact ⟨b,he,LinearMap.mem_ker.mp hb⟩
  choose D hD using ex
  let b := fun x => D (tag (L x))
  apply line_count A (sing L) k _ b hA (fun x _ => (hD _).1)
  intro x hx
  obtain ⟨i, hp⟩ := tag_spec (L := L x) (mem_filter.mp (hS hx)).2
  let U := before K i
  let P := (L x).domRestrict U
  let Q := (T (b x)).domRestrict U
  let ok := fun t : K => Injective (P + t • Q)
  have bad : #{t : K | ¬ok t} < d := by
    convert (pencil P Q hp.2.2.2).trans_lt (before_lt i) using 1
    congr 1
    congr 1
    ext t
    simp [ok]
  have many : Fintype.card K + 1 - d ≤ #{t : K | ok t} := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset K)) ok
    rw [card_univ] at h
    change #{t : K | ok t} + #{t : K | ¬ok t} = Fintype.card K at h
    omega
  apply many.trans
  apply card_le_card
  intro t ht
  have he : L (x + t • b x) = L x + t • T (b x) := by
    simp [L,add_assoc]
  have ht' : Pivot (L (x + t • b x)) i (tag (L x)) := by
    rw [he]
    refine ⟨?_, hp.2.1, hp.2.2.1, ?_⟩
    · have e : T (b x) (tag (L x)) = 0 := (hD _).2
      simp [hp.1,e]
    · exact (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,ht'.singular⟩, ?_⟩
  exact congrArg D ht'.eq_tag.symm

end DetCap


/-!
An upper bound for caps on determinantal hypersurfaces over finite fields.
See Determinants.md for the disjoint partition used here.
-/
namespace DetCap
open Finset Function Module MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {d n : ℕ}
private abbrev Sq (K : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) K

/-- The matrix pencil as a matrix over the polynomial ring. -/
private noncomputable def polynomialMatrix (T : Vec K n →ₗ[K] Sq K d) (M : Sq K d) :
    Sq (MvPolynomial (Fin n) K) d :=
  Matrix.of fun i j => C (M i j) +
    ∑ a : Fin n, X a * C (T (Pi.single a 1) i j)

lemma evaluate (T : Vec K n →ₗ[K] Sq K d) (M : Sq K d) (x : Vec K n) :
    eval x (polynomialMatrix T M).det = (M + T x).det := by
  rw [RingHom.map_det]
  congr 1
  have hx : (∑ a : Fin n, x a • Pi.single a (1 : K)) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have e : ∑ a : Fin n, x a • T (Pi.single a 1) = T x := by
    simp_rw [← map_smul,← map_sum,hx]
  ext i j
  change eval x (C (M i j) + ∑ a : Fin n, X a * C (T (Pi.single a 1) i j)) = _
  rw [← e]
  simp [Matrix.sum_apply]

lemma degree_det (T : Vec K n →ₗ[K] Sq K d) (M : Sq K d) :
    (polynomialMatrix T M).det.totalDegree ≤ d := by
  have hentry : ∀ i j, ((polynomialMatrix T M) i j).totalDegree ≤ 1 := by
    intro i j
    simp only [polynomialMatrix, Matrix.of_apply]
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro a _
    exact (totalDegree_mul _ _).trans (by simp)
  rw [Matrix.det_apply]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  exact (sum_le_sum (fun i _ => hentry (σ i) i)).trans (by simp)

variable [Fintype K]

lemma singular_size (T : Vec K (d+1) →ₗ[K] Sq K d) (M : Sq K d)
    (hn : (polynomialMatrix T M).det ≠ 0) :
    #(sing (fun x => M.mulVecLin + (T x).mulVecLin)) ≤ d * Fintype.card K ^ d := by
  have hz := schwartz_zippel_totalDegree hn (univ : Finset K)
  rw [Fintype.piFinset_univ, card_univ] at hz
  have he : sing (fun x => M.mulVecLin + (T x).mulVecLin) =
      univ.filter (fun x => eval x (polynomialMatrix T M).det = 0) := by
    ext x
    simp only [sing, mem_filter, mem_univ, true_and, evaluate, ← Matrix.mulVecLin_add,
      Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  rw [he]
  have hpos : (0 : ℚ≥0) < Fintype.card K := by positivity
  rw [div_le_div_iff₀ (pow_pos hpos _) hpos, pow_succ, ← mul_assoc] at hz
  have h := (mul_le_mul_iff_left₀ hpos).mp hz
  have h' : #{x | eval x (polynomialMatrix T M).det = 0} ≤
      (polynomialMatrix T M).det.totalDegree * Fintype.card K ^ d := by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ (degree_det T M))

/-- Main estimate. The determinant may vanish with arbitrary multiplicities. -/
theorem determinantal_bound (T : Vec K (d+1) →ₗ[K] Sq K d) (M : Sq K d)
    (hn : (polynomialMatrix T M).det ≠ 0)
    (A : Finset (Vec K (d+1))) (k : ℕ)
    (hA : ∀ B ⊆ A, #B = k + 1 → ¬ Collinear K (B : Set (Vec K (d+1))))
    (hM : ∀ x ∈ A, (M + T x).det = 0) :
    #A * (Fintype.card K + 1 - d) ≤ d * Fintype.card K ^ d * k := by
  let L : Vec K (d+1) →ₗ[K] Vec K d →ₗ[K] Vec K d := (Matrix.mulVecBilin K K).comp T
  have hX : finrank K (Vec K d) < finrank K (Vec K (d+1)) := by simp [Vec]
  apply le_trans (dependent_bound L M.mulVecLin hX A k hA ?_)
  · exact Nat.mul_le_mul_right k (singular_size T M hn)
  intro x hx
  simp only [sing, mem_filter, mem_univ, true_and]
  change ¬ Injective (M.mulVecLin + (T x).mulVecLin)
  rw [← Matrix.mulVecLin_add, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact hM x hx

/-- The four-dimensional special case with the cap condition in Green 68. -/
theorem four {p : ℕ} [Fact p.Prime]
    (T : Vec (ZMod p) 4 →ₗ[ZMod p] Sq (ZMod p) 3) (M : Sq (ZMod p) 3)
    (hn : (polynomialMatrix T M).det ≠ 0)
    (A : Finset (Vec (ZMod p) 4))
    (hA : ∀ B ⊆ A, #B = 2 + 1 → ¬ Collinear (ZMod p) (B : Set (Vec (ZMod p) 4)))
    (hM : ∀ x ∈ A, (M + T x).det = 0) :
    (p-2) * #A ≤ 6 * p ^ 3 := by
  have h := determinantal_bound T M hn A 2 hA hM
  rw [ZMod.card, show p + 1 - 3 = p - 2 by omega, Nat.mul_comm A.card] at h
  omega

end DetCap


namespace DetCap
open Finset Function Module MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {d : ℕ}

/-- Exact bridge to the upstream cap definition. -/
theorem four_det_cap {p : ℕ} [Fact p.Prime]
    (T : Vec (ZMod p) 4 →ₗ[ZMod p] Sq (ZMod p) 3) (M : Sq (ZMod p) 3)
    (hn : (polynomialMatrix T M).det ≠ 0)
    (A : Finset (Fin 4 → ZMod p))
    (hA : (∀ B ⊆ A, B.card = 2 + 1 → ¬ Collinear (ZMod p) (B : Set (Fin 4 → ZMod p))))
    (hM : ∀ x ∈ A, (M + T x).det = 0) :
    (p-2) * A.card ≤ 6*p^3 := four T M hn A hA hM

/-- In particular the cap intersection with a nonzero linear determinant hypersurface in
four-space satisfies the same exact bound, with no restriction on points outside it. -/
theorem four_det_intersection {p : ℕ} [Fact p.Prime]
    (T : Vec (ZMod p) 4 →ₗ[ZMod p] Sq (ZMod p) 3) (M : Sq (ZMod p) 3)
    (hn : (polynomialMatrix T M).det ≠ 0)
    (A : Finset (Fin 4 → ZMod p))
    (hA : (∀ B ⊆ A, B.card = 2 + 1 → ¬ Collinear (ZMod p) (B : Set (Fin 4 → ZMod p)))) :
    (p-2) * (A.filter (fun x => (M + T x).det = 0)).card ≤ 6*p^3 := by
  apply four_det_cap T M hn _
  · intro B hB hcard
    exact hA B (hB.trans (filter_subset _ _)) hcard
  · intro x hx
    exact (mem_filter.mp hx).2

end DetCap


/-!
Credit @eetswa7 with OpenAI Dot agents. Uses the independently verified
Codex DetCap.four_det_cap theorem from the archived determinant proof.
A triangular 3×3 affine matrix representation covers two endpoint-factor
families of the linear-denominator cubic graph.
-/
namespace H3Det
open Finset Matrix BigOperators
variable {K : Type*} [Field K]

-- Coefficients in order constant, r, u, v.
private def lin (a : Fin 4 → K) (r u v : K) : K := a 0+a 1*r+a 2*u+a 3*v

private def mat (L M N P : Fin 4→K) (s t : K) (x : Fin 4→K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0-lin P (x 1) (x 2) (x 3), x 2, lin M (x 1) (x 2) (x 3);
     lin N (x 1) (x 2) (x 3), x 1, -lin L (x 1) (x 2) (x 3);
     s*x 2+t*x 3, 0, 1]

theorem det_eq (L M N P : Fin 4 → K) (s t : K) (x : Fin 4→K) :
    (mat L M N P s t x).det =
      x 1*(x 0-lin P (x 1) (x 2) (x 3)) -
      x 2*(s*x 2+t*x 3)*lin L (x 1) (x 2) (x 3) -
      x 1*(s*x 2+t*x 3)*lin M (x 1) (x 2) (x 3) -
      x 2*lin N (x 1) (x 2) (x 3) := by
  rw [Matrix.det_fin_three]
  simp [mat]
  ring

private noncomputable def pencil (C : Fin 4→Matrix (Fin 3) (Fin 3) K) :
    (Fin 4→K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun x := ∑ i, x i • C i
  map_add' x y := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Pi.smul_apply,mul_smul,Finset.smul_sum]

lemma mat_pencil (L M N P : Fin 4→K) (s t : K) (x : Fin 4→K) :
    mat L M N P s t 0 +
      pencil (fun i => mat L M N P s t (Pi.single i 1) - mat L M N P s t 0) x =
      mat L M N P s t x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil,mat,lin,Fin.sum_univ_four,Matrix.sum_apply,Pi.single_apply] <;> ring

theorem bound {p : ℕ} [Fact p.Prime] (L M N P : Fin 4→ZMod p)
    (s t : ZMod p) (A : Finset (Fin 4→ZMod p))
    (hA : ∀ B ⊆ A,B.card=3→¬Collinear (ZMod p) (B:Set (Fin 4→ZMod p)))
    (h : ∀ x∈A, x 1*x 0 =
      x 2*(s*x 2+t*x 3)*lin L (x 1) (x 2) (x 3) +
      x 1*(s*x 2+t*x 3)*lin M (x 1) (x 2) (x 3) +
      x 2*lin N (x 1) (x 2) (x 3) +
      x 1*lin P (x 1) (x 2) (x 3)) :
    (p-2)*A.card≤6*p^3 := by
  let m := mat L M N P s t 0
  let T := pencil (fun i=>mat L M N P s t (Pi.single i 1)-m)
  have hmat (x : Fin 4→ZMod p) : m+T x=mat L M N P s t x :=
    mat_pencil L M N P s t x
  apply DetCap.four_det_cap T m _ A hA
  · intro x hx
    rw [hmat,det_eq]
    linear_combination h x hx
  · intro he
    let x : Fin 4→ZMod p := ![lin P 1 0 0+1,1,0,0]
    have hz := congrArg (MvPolynomial.eval x) he
    rw [DetCap.evaluate,hmat,det_eq] at hz
    simp [x] at hz

end H3Det

namespace H3Cubic
open Finset
variable {K : Type*} [Field K]

/-- All coefficients of a ternary cubic of total degree at most three. -/
private structure H3CubicData (K : Type*) where
  c000 : K
  c001 : K
  c002 : K
  c003 : K
  c010 : K
  c011 : K
  c012 : K
  c020 : K
  c021 : K
  c030 : K
  c100 : K
  c101 : K
  c102 : K
  c110 : K
  c111 : K
  c120 : K
  c200 : K
  c201 : K
  c210 : K
  c300 : K

private def eval (C : H3CubicData K) (r u v:K) : K :=
  (C.c000+(C.c001*v)+(C.c002*(v^2))+(C.c003*(v^3))+(C.c010*u)+(C.c020*(u^2))+(C.c030*(u^3))+(C.c100*r)+(C.c200*(r^2))+(C.c300*(r^3))+(C.c011*u*v)+(C.c012*u*(v^2))+(C.c021*v*(u^2))+(C.c101*r*v)+(C.c102*r*(v^2))+(C.c110*r*u)+(C.c120*r*(u^2))+(C.c201*v*(r^2))+(C.c210*u*(r^2))+(C.c111*r*u*v))

private def top (C : H3CubicData K) (r u v:K) : K :=
  ((C.c003*(v^3))+(C.c030*(u^3))+(C.c300*(r^3))+(C.c012*u*(v^2))+(C.c021*v*(u^2))+(C.c102*r*(v^2))+(C.c120*r*(u^2))+(C.c201*v*(r^2))+(C.c210*u*(r^2))+(C.c111*r*u*v))

/-- The coefficient transformation for an arbitrary affine binary base chart. -/
private def shift (C : H3CubicData K) (x0 x1 x2 x3 y0 y1 y2 y3:K) : H3CubicData K where
  c000 := (C.c000+(C.c001*y0)+(C.c002*(y0^2))+(C.c003*(y0^3))+(C.c010*x0)+(C.c020*(x0^2))+(C.c030*(x0^3))+(C.c011*x0*y0)+(C.c012*x0*(y0^2))+(C.c021*y0*(x0^2)))
  c001 := ((C.c001*y3)+(C.c010*x3)+(C.c011*x0*y3)+(C.c011*x3*y0)+(C.c012*x3*(y0^2))+(C.c021*y3*(x0^2))+(2*C.c002*y0*y3)+(2*C.c020*x0*x3)+(3*C.c003*y3*(y0^2))+(3*C.c030*x3*(x0^2))+(2*C.c012*x0*y0*y3)+(2*C.c021*x0*x3*y0))
  c002 := ((C.c002*(y3^2))+(C.c020*(x3^2))+(C.c011*x3*y3)+(C.c012*x0*(y3^2))+(C.c021*y0*(x3^2))+(3*C.c003*y0*(y3^2))+(3*C.c030*x0*(x3^2))+(2*C.c012*x3*y0*y3)+(2*C.c021*x0*x3*y3))
  c003 := ((C.c003*(y3^3))+(C.c030*(x3^3))+(C.c012*x3*(y3^2))+(C.c021*y3*(x3^2)))
  c010 := ((C.c001*y2)+(C.c010*x2)+(C.c011*x0*y2)+(C.c011*x2*y0)+(C.c012*x2*(y0^2))+(C.c021*y2*(x0^2))+(2*C.c002*y0*y2)+(2*C.c020*x0*x2)+(3*C.c003*y2*(y0^2))+(3*C.c030*x2*(x0^2))+(2*C.c012*x0*y0*y2)+(2*C.c021*x0*x2*y0))
  c011 := ((C.c011*x2*y3)+(C.c011*x3*y2)+(2*C.c002*y2*y3)+(2*C.c020*x2*x3)+(2*C.c012*x0*y2*y3)+(2*C.c012*x2*y0*y3)+(2*C.c012*x3*y0*y2)+(2*C.c021*x0*x2*y3)+(2*C.c021*x0*x3*y2)+(2*C.c021*x2*x3*y0)+(6*C.c003*y0*y2*y3)+(6*C.c030*x0*x2*x3))
  c012 := ((C.c012*x2*(y3^2))+(C.c021*y2*(x3^2))+(3*C.c003*y2*(y3^2))+(3*C.c030*x2*(x3^2))+(2*C.c012*x3*y2*y3)+(2*C.c021*x2*x3*y3))
  c020 := ((C.c002*(y2^2))+(C.c020*(x2^2))+(C.c011*x2*y2)+(C.c012*x0*(y2^2))+(C.c021*y0*(x2^2))+(3*C.c003*y0*(y2^2))+(3*C.c030*x0*(x2^2))+(2*C.c012*x2*y0*y2)+(2*C.c021*x0*x2*y2))
  c021 := ((C.c012*x3*(y2^2))+(C.c021*y3*(x2^2))+(3*C.c003*y3*(y2^2))+(3*C.c030*x3*(x2^2))+(2*C.c012*x2*y2*y3)+(2*C.c021*x2*x3*y2))
  c030 := ((C.c003*(y2^3))+(C.c030*(x2^3))+(C.c012*x2*(y2^2))+(C.c021*y2*(x2^2)))
  c100 := (C.c100+(C.c001*y1)+(C.c010*x1)+(C.c101*y0)+(C.c102*(y0^2))+(C.c110*x0)+(C.c120*(x0^2))+(C.c011*x0*y1)+(C.c011*x1*y0)+(C.c012*x1*(y0^2))+(C.c021*y1*(x0^2))+(C.c111*x0*y0)+(2*C.c002*y0*y1)+(2*C.c020*x0*x1)+(3*C.c003*y1*(y0^2))+(3*C.c030*x1*(x0^2))+(2*C.c012*x0*y0*y1)+(2*C.c021*x0*x1*y0))
  c101 := ((C.c101*y3)+(C.c110*x3)+(C.c011*x1*y3)+(C.c011*x3*y1)+(C.c111*x0*y3)+(C.c111*x3*y0)+(2*C.c002*y1*y3)+(2*C.c020*x1*x3)+(2*C.c102*y0*y3)+(2*C.c120*x0*x3)+(2*C.c012*x0*y1*y3)+(2*C.c012*x1*y0*y3)+(2*C.c012*x3*y0*y1)+(2*C.c021*x0*x1*y3)+(2*C.c021*x0*x3*y1)+(2*C.c021*x1*x3*y0)+(6*C.c003*y0*y1*y3)+(6*C.c030*x0*x1*x3))
  c102 := ((C.c102*(y3^2))+(C.c120*(x3^2))+(C.c012*x1*(y3^2))+(C.c021*y1*(x3^2))+(C.c111*x3*y3)+(3*C.c003*y1*(y3^2))+(3*C.c030*x1*(x3^2))+(2*C.c012*x3*y1*y3)+(2*C.c021*x1*x3*y3))
  c110 := ((C.c101*y2)+(C.c110*x2)+(C.c011*x1*y2)+(C.c011*x2*y1)+(C.c111*x0*y2)+(C.c111*x2*y0)+(2*C.c002*y1*y2)+(2*C.c020*x1*x2)+(2*C.c102*y0*y2)+(2*C.c120*x0*x2)+(2*C.c012*x0*y1*y2)+(2*C.c012*x1*y0*y2)+(2*C.c012*x2*y0*y1)+(2*C.c021*x0*x1*y2)+(2*C.c021*x0*x2*y1)+(2*C.c021*x1*x2*y0)+(6*C.c003*y0*y1*y2)+(6*C.c030*x0*x1*x2))
  c111 := ((C.c111*x2*y3)+(C.c111*x3*y2)+(2*C.c102*y2*y3)+(2*C.c120*x2*x3)+(2*C.c012*x1*y2*y3)+(2*C.c012*x2*y1*y3)+(2*C.c012*x3*y1*y2)+(2*C.c021*x1*x2*y3)+(2*C.c021*x1*x3*y2)+(2*C.c021*x2*x3*y1)+(6*C.c003*y1*y2*y3)+(6*C.c030*x1*x2*x3))
  c120 := ((C.c102*(y2^2))+(C.c120*(x2^2))+(C.c012*x1*(y2^2))+(C.c021*y1*(x2^2))+(C.c111*x2*y2)+(3*C.c003*y1*(y2^2))+(3*C.c030*x1*(x2^2))+(2*C.c012*x2*y1*y2)+(2*C.c021*x1*x2*y2))
  c200 := (C.c200+(C.c002*(y1^2))+(C.c020*(x1^2))+(C.c101*y1)+(C.c110*x1)+(C.c201*y0)+(C.c210*x0)+(C.c011*x1*y1)+(C.c012*x0*(y1^2))+(C.c021*y0*(x1^2))+(C.c111*x0*y1)+(C.c111*x1*y0)+(2*C.c102*y0*y1)+(2*C.c120*x0*x1)+(3*C.c003*y0*(y1^2))+(3*C.c030*x0*(x1^2))+(2*C.c012*x1*y0*y1)+(2*C.c021*x0*x1*y1))
  c201 := ((C.c201*y3)+(C.c210*x3)+(C.c012*x3*(y1^2))+(C.c021*y3*(x1^2))+(C.c111*x1*y3)+(C.c111*x3*y1)+(2*C.c102*y1*y3)+(2*C.c120*x1*x3)+(3*C.c003*y3*(y1^2))+(3*C.c030*x3*(x1^2))+(2*C.c012*x1*y1*y3)+(2*C.c021*x1*x3*y1))
  c210 := ((C.c201*y2)+(C.c210*x2)+(C.c012*x2*(y1^2))+(C.c021*y2*(x1^2))+(C.c111*x1*y2)+(C.c111*x2*y1)+(2*C.c102*y1*y2)+(2*C.c120*x1*x2)+(3*C.c003*y2*(y1^2))+(3*C.c030*x2*(x1^2))+(2*C.c012*x1*y1*y2)+(2*C.c021*x1*x2*y1))
  c300 := (C.c300+(C.c003*(y1^3))+(C.c030*(x1^3))+(C.c102*(y1^2))+(C.c120*(x1^2))+(C.c201*y1)+(C.c210*x1)+(C.c012*x1*(y1^2))+(C.c021*y1*(x1^2))+(C.c111*x1*y1))

set_option maxHeartbeats 6000000 in
lemma shift_eval (C : H3CubicData K) (x0 x1 x2 x3 y0 y1 y2 y3 r u v : K) :
    eval (shift C x0 x1 x2 x3 y0 y1 y2 y3) r u v =
    eval C r (x0+x1*r+x2*u+x3*v) (y0+y1*r+y2*u+y3*v) := by
  simp only [shift,eval]
  ring

set_option maxHeartbeats 4000000 in
lemma shift_top (C : H3CubicData K) (x0 x1 x2 x3 y0 y1 y2 y3 r u v : K) :
    top (shift C x0 x1 x2 x3 y0 y1 y2 y3) r u v =
    top C r (x1*r+x2*u+x3*v) (y1*r+y2*u+y3*v) := by
  simp only [shift,top]
  ring

lemma cubic_zero_coeff (a b c d : K) (h2 : (2:K)≠0) (h3:(3:K)≠0)
    (h:∀ t:K,a+b*t+c*t^2+d*t^3=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have ht := h 2
  have ha:a=0:=by simpa using h0
  have hc0:2*c=0:=by linear_combination h1+hm-2*h0
  have hc:c=0:=(mul_eq_zero.mp hc0).resolve_left h2
  have hd0:(2*3)*d=0:=by linear_combination ht-2*h1+h0-hc*2
  have hd:d=0:=(mul_eq_zero.mp hd0).resolve_left (mul_ne_zero h2 h3)
  have hb:b=0:=by linear_combination h1-ha-hc-hd
  exact ⟨ha,hb,hc,hd⟩

/-- Intercept endpoint line u=0. -/
lemma intercept_zero (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hd:∀ v:K, eval C 0 0 v=0) :
    C.c000=0∧C.c001=0∧C.c002=0∧C.c003=0 := by
  apply cubic_zero_coeff _ _ _ _ h2 h3
  intro v
  simpa [eval] using hd v

/-- Distinct leading endpoint line v=0. -/
lemma slope_v_zero (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hd:∀ u:K, top C 1 u 0=0) :
    C.c300=0∧C.c210=0∧C.c120=0∧C.c030=0 := by
  apply cubic_zero_coeff _ _ _ _ h2 h3
  intro u
  have hu:=hd u
  simp [top] at hu
  linear_combination hu

/-- Common leading endpoint line u=0. -/
lemma slope_u_zero (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hd:∀ v:K, top C 1 0 v=0) :
    C.c300=0∧C.c201=0∧C.c102=0∧C.c003=0 := by
  apply cubic_zero_coeff _ _ _ _ h2 h3
  intro v
  have hv:=hd v
  simp [top] at hv
  linear_combination hv

lemma distinct_endpoint_formula (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hD:∀ v:K,eval C 0 0 v=0) (hA:∀ u:K,top C 1 u 0=0) (r u v:K):
    eval C r u v =
      u*v*H3Det.lin ![0,C.c111,C.c021,C.c012] r u v +
      r*v*H3Det.lin ![0,C.c201,0,C.c102] r u v +
      u*H3Det.lin ![C.c010,0,C.c020,C.c011] r u v +
      r*H3Det.lin ![C.c100,C.c200,C.c110,C.c101] r u v := by
  obtain ⟨h0,h1,h2',h3'⟩ := intercept_zero C h2 h3 hD
  obtain ⟨h4,h5,h6,h7⟩ := slope_v_zero C h2 h3 hA
  simp [eval,H3Det.lin,h0,h1,h2',h3',h4,h5,h6,h7]
  ring

/-- All surviving coefficients of the common-factor quadratic. -/
private def quad (C:H3CubicData K) (r u v:K):K :=
  C.c010+C.c020*u+C.c011*v+C.c110*r+C.c030*u^2+C.c021*u*v+
  C.c012*v^2+C.c120*r*u+C.c111*r*v+C.c210*r^2

lemma common_endpoint_formula (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hD:∀ v:K,eval C 0 0 v=0) (hA:∀ v:K,top C 1 0 v=0) (r u v:K):
    eval C r u v = u*quad C r u v +
      r*H3Det.lin ![C.c100,C.c200,0,C.c101] r u v := by
  obtain ⟨h0,h1,h2',h3'⟩ := intercept_zero C h2 h3 hD
  obtain ⟨h4,h5,h6,h7⟩ := slope_u_zero C h2 h3 hA
  simp [eval,quad,H3Det.lin,h0,h1,h2',h3',h4,h5,h6,h7]
  ring

lemma repeated_direction_formula (C:H3CubicData K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hD:∀ v:K,eval C 0 0 v=0) (hA:∀ v:K,top C 1 0 v=0)
    (hrepeated:C.c012=0) (r u v:K):
    eval C r u v =
      u*u*H3Det.lin ![C.c020,C.c120,C.c030,C.c021] r u v +
      r*u*H3Det.lin ![C.c110,C.c210,0,C.c111] r u v +
      u*H3Det.lin ![C.c010,0,0,C.c011] r u v +
      r*H3Det.lin ![C.c100,C.c200,0,C.c101] r u v := by
  rw [common_endpoint_formula C h2 h3 hD hA]
  simp [quad,H3Det.lin,hrepeated]
  ring

end H3Cubic


/-!
Credit @eetswa7 with OpenAI Dot agents. Transform endpoint line factors
by an affine base chart, preserving exact cardinality/cap. Distinct endpoint
directions and common repeated cubic directions become determinant models.
-/
namespace H3Route
open Finset H3Cubic
variable {K : Type*} [Field K]

private def Dline (C:H3CubicData K) : Prop :=
  ∃ x y a b:K, (a≠0∨b≠0) ∧ ∀ t:K, eval C 0 (x+t*a) (y+t*b)=0

private def Aline (C:H3CubicData K) : Prop :=
  ∃ x y a b:K, (a≠0∨b≠0) ∧ ∀ t:K, top C 1 (x+t*a) (y+t*b)=0

private def baseMap (x0 x1 x2 x3 y0 y1 y2 y3:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,x0+x1*x 1+x2*x 2+x3*x 3,y0+y1*x 1+y2*x 2+y3*x 3]

private def baseDir (x1 x2 x3 y1 y2 y3:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,x1*x 1+x2*x 2+x3*x 3,y1*x 1+y2*x 2+y3*x 3]

lemma base_injective (x0 x1 x2 x3 y0 y1 y2 y3:K) (hdet:x2*y3-x3*y2≠0) :
    Function.Injective (baseMap x0 x1 x2 x3 y0 y1 y2 y3) := by
  intro a b h
  have hz:a 0=b 0:=congrFun h 0
  have hr:a 1=b 1:=congrFun h 1
  have hu:=congrFun h 2
  have hv:=congrFun h 3
  simp [baseMap] at hu hv
  rw [hr] at hu hv
  have hau : (x2*y3-x3*y2)*(a 2-b 2)=0 := by
    linear_combination y3*hu-x3*hv
  have hav : (x2*y3-x3*y2)*(a 3-b 3)=0 := by
    linear_combination x2*hv-y2*hu
  have ha':a 2=b 2:=sub_eq_zero.mp ((mul_eq_zero.mp hau).resolve_left hdet)
  have hb':a 3=b 3:=sub_eq_zero.mp ((mul_eq_zero.mp hav).resolve_left hdet)
  ext i;fin_cases i <;> assumption

lemma base_line (x0 x1 x2 x3 y0 y1 y2 y3:K) (x v:Fin 4→K) (t:K):
    baseMap x0 x1 x2 x3 y0 y1 y2 y3 (x+t•v) =
    baseMap x0 x1 x2 x3 y0 y1 y2 y3 x+t•baseDir x1 x2 x3 y1 y2 y3 v := by
  ext i;fin_cases i <;> simp [baseMap,baseDir,Pi.add_apply,Pi.smul_apply] <;> ring

variable [Fintype K] [DecidableEq K]

private noncomputable def chart (x0 x1 x2 x3 y0 y1 y2 y3:K) (hdet:x2*y3-x3*y2≠0) :
    (Fin 4→K) ≃ (Fin 4→K) :=
  Equiv.ofBijective (baseMap x0 x1 x2 x3 y0 y1 y2 y3)
    (Finite.injective_iff_bijective.mp (base_injective x0 x1 x2 x3 y0 y1 y2 y3 hdet))

theorem transport (C:H3CubicData K) (x0 x1 x2 x3 y0 y1 y2 y3:K)
    (hdet:x2*y3-x3*y2≠0) (S:Finset (Fin 4→K))
    (hcap:∀ B⊆S,B.card=3→¬Collinear K (B:Set (Fin 4→K)))
    (hg:∀ x∈S,x 1≠0 ∧ x 1*x 0=eval C (x 1) (x 2) (x 3)) :
    ∃ A:Finset (Fin 4→K), A.card=S.card ∧
      (∀ B⊆A,B.card=3→¬Collinear K (B:Set (Fin 4→K))) ∧
      ∀ x∈A,x 1≠0 ∧ x 1*x 0=eval (shift C x0 x1 x2 x3 y0 y1 y2 y3)
        (x 1) (x 2) (x 3) := by
  classical
  let c := chart x0 x1 x2 x3 y0 y1 y2 y3 hdet
  let A := S.map c.symm.toEmbedding
  refine ⟨A,by simp [A],?_,?_⟩
  · apply Green68OfficialSplitDenom.affine_equiv_cap c.symm (baseDir x1 x2 x3 y1 y2 y3)
    · intro x v t
      exact base_line x0 x1 x2 x3 y0 y1 y2 y3 x v t
    · exact hcap
  · intro x hx
    obtain ⟨o,ho,he⟩ := mem_map.mp hx
    have he' : baseMap x0 x1 x2 x3 y0 y1 y2 y3 x=o := by
      change c.symm o=x at he
      change c x=o
      rw [←he,Equiv.apply_symm_apply]
    have hh := hg o ho
    rw [←he'] at hh
    rw [shift_eval]
    exact hh

private def heightShear (P:Fin 4→K) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun := fun x=>![x 0-H3Det.lin P (x 1) (x 2) (x 3),x 1,x 2,x 3]
  invFun := fun x=>![x 0+H3Det.lin P (x 1) (x 2) (x 3),x 1,x 2,x 3]
  left_inv := by intro x;ext i;fin_cases i <;> simp
  right_inv := by intro x;ext i;fin_cases i <;> simp

lemma heightShear_line (P:Fin 4→K) (x v:Fin 4→K) (t:K):
    (heightShear P).symm (x+t•v) =
      (heightShear P).symm x+t•(![v 0+P 1*v 1+P 2*v 2+P 3*v 3,v 1,v 2,v 3]:Fin 4→K) := by
  ext i;fin_cases i <;> simp [heightShear,H3Det.lin,Pi.add_apply,Pi.smul_apply] <;> ring

theorem remove_height (C:H3CubicData K) (P:Fin 4→K) (A:Finset (Fin 4→K))
    (hcap:∀ B⊆A,B.card=3→¬Collinear K (B:Set (Fin 4→K)))
    (hg:∀ x∈A,x 1≠0 ∧ x 1*x 0=x 2*quad C (x 1) (x 2) (x 3)+
      x 1*H3Det.lin P (x 1) (x 2) (x 3)) :
    ∃ B:Finset (Fin 4→K),B.card=A.card ∧
      (∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      ∀ x∈B,x 1≠0 ∧ x 1*x 0=x 2*quad C (x 1) (x 2) (x 3) := by
  classical
  refine ⟨A.map (heightShear P).toEmbedding,by simp,?_,?_⟩
  · exact Green68OfficialSplitDenom.affine_equiv_cap (heightShear P) _
      (heightShear_line P) A hcap
  · intro x hx
    obtain ⟨o,ho,rfl⟩:=mem_map.mp hx
    have hh:=hg o ho
    refine ⟨hh.1,?_⟩
    simp [heightShear]
    linear_combination hh.2

lemma line_parallel (a b c d : K) (hab:a≠0∨b≠0) (hcd:c≠0∨d≠0)
    (h:c*b-a*d=0) : ∃ w:K,w≠0 ∧ c=w*a ∧ d=w*b := by
  by_cases ha:a=0
  · have hb:=hab.resolve_left (not_ne_iff.mpr ha)
    have hc0:c*b=0:=by simpa [ha] using h
    have hc: c=0:=(mul_eq_zero.mp hc0).resolve_right hb
    have hd:=hcd.resolve_left (not_ne_iff.mpr hc)
    refine ⟨d/b,div_ne_zero hd hb,?_,?_⟩
    · simp [ha,hc]
    · field_simp
  · have hd: d=c/a*b:=by
      field_simp
      linear_combination -h
    have hc:c≠0:=by
      intro hz
      simp [hz] at hd
      exact hcd.elim (fun he=>he hz) (fun he=>he hd)
    refine ⟨c/a,div_ne_zero hc ha,?_,hd⟩
    field_simp

lemma field_two_three {p:ℕ} [Fact p.Prime] (hp:3<p) :
    (2:ZMod p)≠0 ∧ (3:ZMod p)≠0 := by
  constructor
  · intro h
    have hd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hh:=Nat.le_of_dvd (by decide:0<2) hd
    omega
  · intro h
    have hd:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hh:=Nat.le_of_dvd (by decide:0<3) hd
    omega

/-- If both endpoints contain rational affine zero lines, the graph reduces
either to a distinct/parallel repeated determinant or a normalized common-factor
graph with a nonzero transverse v² coefficient. -/
theorem endpoint_dispatch {p:ℕ} [Fact p.Prime] (hp:3<p)
    (C:H3CubicData (ZMod p)) (S:Finset (Fin 4→ZMod p))
    (hcap:∀ B⊆S,B.card=3→¬Collinear (ZMod p) (B:Set (Fin 4→ZMod p)))
    (hg:∀ x∈S,x 1≠0 ∧ x 1*x 0=eval C (x 1) (x 2) (x 3))
    (hD:Dline C) (hA:Aline C) :
    (p-2)*S.card≤6*p^3 ∨
      ∃ (C':H3CubicData (ZMod p)) (B:Finset (Fin 4→ZMod p)),
        C'.c012≠0 ∧ B.card=S.card ∧
        (∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
        ∀ x∈B,x 1≠0 ∧ x 1*x 0=x 2*quad C' (x 1) (x 2) (x 3) := by
  classical
  obtain ⟨h2,h3⟩:=field_two_three hp
  obtain ⟨x0,y0,a,b,hab,hd⟩:=hD
  obtain ⟨x1,y1,c,d,hcd,ha⟩:=hA
  by_cases hdet:c*b-a*d=0
  · obtain ⟨w,hw,hc,hdd⟩:=line_parallel a b c d hab hcd hdet
    have ha' (v:ZMod p):top C 1 (x1+v*a) (y1+v*b)=0:=by
      have hh:=ha (v/w)
      rw [hc,hdd] at hh
      have hv:(v/w)*w=v:=div_mul_cancel₀ _ hw
      simpa [←mul_assoc,hv] using hh
    obtain ⟨e,f,hef⟩ : ∃ e f:ZMod p,e*b-a*f≠0 := by
      by_cases h:a=0
      · exact ⟨1,0,by simpa [h] using hab.resolve_left (not_ne_iff.mpr h)⟩
      · exact ⟨0,1,by simpa using h⟩
    let C' := shift C x0 x1 e a y0 y1 f b
    obtain ⟨B,hcard,hcap',hg'⟩:=transport C x0 x1 e a y0 y1 f b hef S hcap hg
    have hd' (v:ZMod p):eval C' 0 0 v=0:=by
      dsimp only [C']
      rw [shift_eval]
      simpa [mul_comm] using hd v
    have hA' (v:ZMod p):top C' 1 0 v=0:=by
      dsimp only [C']
      rw [shift_top]
      simpa [mul_comm] using ha' v
    by_cases hrep:C'.c012=0
    · left
      have hb:=H3Det.bound ![C'.c020,C'.c120,C'.c030,C'.c021]
        ![C'.c110,C'.c210,0,C'.c111] ![C'.c010,0,0,C'.c011]
        ![C'.c100,C'.c200,0,C'.c101] 1 0 B hcap' (by
          intro x hx
          have h:= (hg' x hx).2
          change x 1*x 0=eval C' (x 1) (x 2) (x 3) at h
          rw [repeated_direction_formula C' h2 h3 hd' hA' hrep] at h
          simpa using h)
      rwa [hcard] at hb
    · right
      obtain ⟨U,hU,hcapU,hgU⟩:=remove_height C' ![C'.c100,C'.c200,0,C'.c101] B hcap' (by
        intro x hx
        have h:=hg' x hx
        change x 1≠0 ∧ x 1*x 0=eval C' (x 1) (x 2) (x 3) at h
        rw [common_endpoint_formula C' h2 h3 hd' hA'] at h
        exact h)
      exact ⟨C',U,hrep,hU.trans hcard,hcapU,hgU⟩
  · let C' := shift C x0 x1 c a y0 y1 d b
    obtain ⟨B,hcard,hcap',hg'⟩:=transport C x0 x1 c a y0 y1 d b hdet S hcap hg
    have hd' (v:ZMod p):eval C' 0 0 v=0:=by
      dsimp only [C']
      rw [shift_eval]
      simpa [mul_comm] using hd v
    have hA' (u:ZMod p):top C' 1 u 0=0:=by
      dsimp only [C']
      rw [shift_top]
      simpa [mul_comm] using ha u
    left
    have hb:=H3Det.bound ![0,C'.c111,C'.c021,C'.c012]
      ![0,C'.c201,0,C'.c102] ![C'.c010,0,C'.c020,C'.c011]
      ![C'.c100,C'.c200,C'.c110,C'.c101] 0 1 B hcap' (by
        intro x hx
        have h:=(hg' x hx).2
        change x 1*x 0=eval C' (x 1) (x 2) (x 3) at h
        rw [distinct_endpoint_formula C' h2 h3 hd' hA'] at h
        simpa using h)
    rwa [hcard] at hb

end H3Route


namespace H3Ruling
open Finset H3Cubic
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma pair_partition (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (key:(Fin 4→K)→K×K) (a v:K×K→Fin 4→K)
    (hline:∀ x∈S,∃ t:K,x=t•v (key x)+a (key x)) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  have hf (k:K×K):(S.filter fun x=>key x=k).card≤2 := by
    by_contra! hn
    obtain ⟨T,hTS,hT⟩:=exists_subset_card_eq (by omega:3≤(S.filter fun x=>key x=k).card)
    apply cap T (hTS.trans (filter_subset _ _)) hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a k,v k,?_⟩
    intro x hx
    change x∈T at hx
    obtain ⟨hs,hk⟩:=mem_filter.mp (hTS hx)
    simpa [hk] using hline x hs
  rw [show S.card=∑ k:K×K,(S.filter fun x=>key x=k).card from
    card_eq_sum_card_fiberwise (f:=key) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _k:K×K,2:=sum_le_sum (fun k _=>hf k)
    _=_:=by simp [Fintype.card_prod,pow_two,mul_comm]

private def qTop (C:H3CubicData K) (u v:K):K :=
  C.c030*u^2+C.c021*u*v+C.c012*v^2+C.c120*u+C.c111*v+C.c210

private def coeff0 (C:H3CubicData K) (u v t:K) : K :=
  C.c011*t+C.c110+C.c021*u*t+2*C.c012*v*t+C.c120*u+C.c111*v

private def coeff1 (C:H3CubicData K) (t:K):K :=
  C.c012*t^2+C.c111*t+C.c210

lemma intercept_expand (C:H3CubicData K) (u v t r:K):
    quad C r u (v+t*r) = quad C 0 u v+r*coeff0 C u v t+r^2*coeff1 C t := by
  simp [quad,coeff0,coeff1]
  ring

private def slopeCoeff (C:H3CubicData K) (u v t:K):K :=
  C.c020*u+C.c011*t+C.c110+C.c021*u*v+2*C.c012*v*t+C.c111*v

lemma slope_expand (C:H3CubicData K) (u v t r:K):
    quad C r (r*u) (v+r*t) =
      quad C 0 0 v+r*slopeCoeff C u v t+r^2*qTop C u t := by
  simp [quad,slopeCoeff,qTop]
  ring

theorem intercept_bound (C:H3CubicData K) (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,x 1≠0 ∧ x 1*x 0=x 2*quad C (x 1) (x 2) (x 3))
    (hroot:∀ x∈S,∃ v:K,quad C 0 (x 2) v=0) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  let root := fun u:K=> if h:∃ v:K,quad C 0 u v=0 then Classical.choose h else 0
  have hroot' (x:Fin 4→K) (hx:x∈S):quad C 0 (x 2) (root (x 2))=0:=by
    unfold root
    rw [dif_pos (hroot x hx)]
    exact Classical.choose_spec (hroot x hx)
  let key := fun x:Fin 4→K=>(x 2,(x 3-root (x 2))/x 1)
  apply pair_partition S cap key
    (fun k=>![k.1*coeff0 C k.1 (root k.1) k.2,0,k.1,root k.1])
    (fun k=>![k.1*coeff1 C k.2,1,0,k.2])
  intro x hx
  obtain ⟨hr,he⟩:=hg x hx
  have hv:x 3=root (x 2)+(key x).2*x 1:=by
    simp [key,div_mul_cancel₀ _ hr]
  have hz:=intercept_expand C (x 2) (root (x 2)) (key x).2 (x 1)
  rw [←hv,hroot' x hx,zero_add] at hz
  have hheight:x 0=x 2*(coeff0 C (x 2) (root (x 2)) (key x).2+
      x 1*coeff1 C (key x).2):=by
    apply mul_left_cancel₀ hr
    rw [he,hz]
    ring
  refine ⟨x 1,?_⟩
  ext i;fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply]
  · rw [hheight]
    have hk:(key x).1=x 2:=rfl
    rw [hk]
    ring
  · rfl
  · have hk:(key x).1=x 2:=rfl
    rw [hk]
    exact hv.trans (by ring)

theorem slope_bound (C:H3CubicData K) (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,x 1≠0∧x 1*x 0=x 2*quad C (x 1) (x 2) (x 3))
    (hroot:∀ x∈S,∃ v:K,qTop C (x 2/x 1) v=0):
    S.card≤2*(Fintype.card K)^2:=by
  classical
  let root := fun u:K=> if h:∃ v:K,qTop C u v=0 then Classical.choose h else 0
  have hroot' (x:Fin 4→K) (hx:x∈S):qTop C (x 2/x 1) (root (x 2/x 1))=0:=by
    unfold root
    rw [dif_pos (hroot x hx)]
    exact Classical.choose_spec (hroot x hx)
  let key:=fun x:Fin 4→K=>(x 2/x 1,x 3-x 1*root (x 2/x 1))
  apply pair_partition S cap key
    (fun k=>![k.1*quad C 0 0 k.2,0,0,k.2])
    (fun k=>![k.1*slopeCoeff C k.1 k.2 (root k.1),1,k.1,root k.1])
  intro x hx
  obtain ⟨hr,he⟩:=hg x hx
  have hu:x 2=x 1*(key x).1:=by
    simp [key,mul_div_cancel₀ _ hr]
  have hv:x 3=(key x).2+x 1*root (key x).1:=by simp [key]
  have hz:=slope_expand C (key x).1 (key x).2 (root (key x).1) (x 1)
  have hrootKey:qTop C (key x).1 (root (key x).1)=0:=hroot' x hx
  rw [←hu,←hv,hrootKey,mul_zero,add_zero] at hz
  have hheight:x 0=(key x).1*(quad C 0 0 (key x).2+
      x 1*slopeCoeff C (key x).1 (key x).2 (root (key x).1)):=by
    apply mul_left_cancel₀ hr
    calc
      _=x 2*quad C (x 1) (x 2) (x 3):=he
      _=_:=by rw [hz,hu];ring
  refine ⟨x 1,?_⟩
  ext i;fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply]
  · rw [hheight]
    ring
  · exact hu
  · exact hv.trans (by ring)

/-- A common-factor quadratic graph permits removal of all points whose
intercept or leading endpoint quadratic has a rational root at the corresponding
transverse label, at total loss at most 4q². -/
theorem trim_endpoints (C:H3CubicData K) (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,x 1≠0∧x 1*x 0=x 2*quad C (x 1) (x 2) (x 3)) :
    ∃ B:Finset (Fin 4→K), B⊆S∧ S.card≤B.card+4*(Fintype.card K)^2 ∧
      (∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K)))∧
      ∀ x∈B,x 1≠0∧x 1*x 0=x 2*quad C (x 1) (x 2) (x 3) ∧
        (∀ v:K,quad C 0 (x 2) v≠0)∧
        (∀ v:K,qTop C (x 2/x 1) v≠0) := by
  classical
  let D:=S.filter (fun x=>∃ v:K,quad C 0 (x 2) v=0)
  let A:=S.filter (fun x=>∃ v:K,qTop C (x 2/x 1) v=0)
  let B:=S \ (D∪A)
  have hD:D.card≤2*(Fintype.card K)^2:=
    intercept_bound C D (fun T hT=>cap T (hT.trans (filter_subset _ _)))
      (fun x hx=>hg x ((mem_filter.mp hx).1))
      (fun x hx=> (mem_filter.mp hx).2)
  have hA:A.card≤2*(Fintype.card K)^2:=
    slope_bound C A (fun T hT=>cap T (hT.trans (filter_subset _ _)))
      (fun x hx=>hg x ((mem_filter.mp hx).1))
      (fun x hx=> (mem_filter.mp hx).2)
  have hsub:D∪A⊆S:=union_subset (filter_subset _ _) (filter_subset _ _)
  have hB:B⊆S:=sdiff_subset
  have hh:S.card=B.card+(D∪A).card:=by
    have hh':(S \ (D∪A)).card+(D∪A).card=S.card:=card_sdiff_add_card_eq_card hsub
    exact hh'.symm
  have hunion:(D∪A).card≤D.card+A.card:=card_union_le _ _
  refine ⟨B,hB,?_,fun T hT=>cap T (hT.trans hB),?_⟩
  · rw [hh]
    omega
  · intro x hx
    have hns: x∉D∪A:=(mem_sdiff.mp hx).2
    obtain ⟨hr,hg'⟩:=hg x (hB hx)
    refine ⟨hr,hg',?_,?_⟩
    · intro v hv
      exact hns (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hB hx,⟨v,hv⟩⟩)))
    · intro v hv
      exact hns (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hB hx,⟨v,hv⟩⟩)))

end H3Ruling


/-!
Credit @eetswa7 with OpenAI Dot agents. The exact H3 of #413154 is
reduced to (i) a normalized cubic whose intercept endpoint has no rational
affine zero line; (ii) a normalized common-factor graph with nonzero v²
coefficient. The other endpoint-factor cases have explicit affine 3×3
determinantal representations and the Codex determinant bound applies.
-/
namespace H3Exact
open Finset Polynomial H3Cubic H3Route
variable {K:Type*} [Field K]

private def ofParent (a c d:K) (b h l m k:Polynomial K) : H3CubicData K where
  c000 := k.coeff 0
  c001 := m.coeff 0
  c002 := h.coeff 0
  c003 := d
  c010 := l.coeff 0
  c011 := b.coeff 0
  c012 := c
  c020 := 0
  c021 := 0
  c030 := a
  c100 := k.coeff 1
  c101 := m.coeff 1
  c102 := h.coeff 1
  c110 := l.coeff 1
  c111 := b.coeff 1
  c120 := 0
  c200 := k.coeff 2
  c201 := m.coeff 2
  c210 := l.coeff 2
  c300 := k.coeff 3

lemma deg_one (f:Polynomial K) (hf:f.natDegree≤1) (r:K) :
    f.eval r=f.coeff 0+f.coeff 1*r := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf]
  simp
  ring

lemma deg_two (f:Polynomial K) (hf:f.natDegree≤2) (r:K) :
    f.eval r=f.coeff 0+f.coeff 1*r+f.coeff 2*r^2 := by
  rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree<3)]
  simp [Finset.sum_range_succ]

lemma deg_three (f:Polynomial K) (hf:f.natDegree≤3) (r:K) :
    f.eval r=f.coeff 0+f.coeff 1*r+f.coeff 2*r^2+f.coeff 3*r^3 := by
  rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree<4)]
  simp [Finset.sum_range_succ]

lemma parent_eval (a c d:K) (b h l m k:Polynomial K)
    (hb:b.natDegree≤1) (hh:h.natDegree≤1) (hl:l.natDegree≤2)
    (hm:m.natDegree≤2) (hk:k.natDegree≤3) (r u v:K):
    H3Cubic.eval (ofParent a c d b h l m k) r u v =
      (a*u^3+c*u*v^2+d*v^3)+b.eval r*u*v+h.eval r*v^2+
      l.eval r*u+m.eval r*v+k.eval r := by
  rw [deg_one b hb,deg_one h hh,deg_two l hl,deg_two m hm,deg_three k hk]
  simp [ofParent,H3Cubic.eval]
  ring

/-- Reversal of homogeneous t and r exponents. -/
private def swap (C:H3CubicData K) : H3CubicData K where
  c000 := C.c300
  c001 := C.c201
  c002 := C.c102
  c003 := C.c003
  c010 := C.c210
  c011 := C.c111
  c012 := C.c012
  c020 := C.c120
  c021 := C.c021
  c030 := C.c030
  c100 := C.c200
  c101 := C.c101
  c102 := C.c002
  c110 := C.c110
  c111 := C.c011
  c120 := C.c020
  c200 := C.c100
  c201 := C.c001
  c210 := C.c010
  c300 := C.c000

lemma swap_eval (C:H3CubicData K) (r u v:K) (hr:r≠0):
    r^3*H3Cubic.eval (swap C) r⁻¹ (u/r) (v/r) = H3Cubic.eval C r u v := by
  simp [swap,H3Cubic.eval]
  field_simp
  <;> ring

lemma swap_intercept (C:H3CubicData K) (u v:K):
    H3Cubic.eval (swap C) 0 u v=top C 1 u v := by
  simp [swap,H3Cubic.eval,top]
  ring

lemma swap_noD (C:H3CubicData K) (h:¬Aline C) : ¬Dline (swap C) := by
  intro he
  obtain ⟨x,y,a,b,hab,he⟩:=he
  apply h
  refine ⟨x,y,a,b,hab,?_⟩
  intro t
  rw [←swap_intercept]
  exact he t

/-- Exact derivative normalization inherited from the actual parent. -/
private def normalized (C:H3CubicData K) : Prop :=
    C.c030≠0 ∧ C.c021=0 ∧ C.c020=0 ∧ C.c120=0 ∧
    (C.c012≠0→C.c011=0∧C.c111=0) ∧
    (C.c012=0→C.c003≠0→C.c002=0∧C.c102=0)

lemma ofParent_normalized (a c d:K) (b h l m k:Polynomial K) (ha:a≠0)
    (hb:c≠0→b=0) (hh:c=0→d≠0→h=0): normalized (ofParent a c d b h l m k) := by
  refine ⟨ha,rfl,rfl,rfl,?_,?_⟩
  · intro hc
    simp [ofParent,hb hc]
  · intro hc hd
    simp [ofParent,hh hc hd]

lemma swap_normalized (C:H3CubicData K) (h:normalized C) : normalized (swap C) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=h
  refine ⟨h0,h1,h3,h2,?_,?_⟩
  · intro hc
    exact (h4 hc).symm
  · intro hc hd
    exact (h5 hc hd).symm

variable [Fintype K] [DecidableEq K]
theorem swap_cap (C:H3CubicData K) (S:Finset (Fin 4→K))
    (cap:∀ B⊆S,B.card=3→¬Collinear K (B:Set (Fin 4→K)))
    (hg:∀ x∈S,x 1≠0 ∧ x 1*x 0=H3Cubic.eval C (x 1) (x 2) (x 3)) :
    ∃ A:Finset (Fin 4→K),A.card=S.card∧
      (∀ B⊆A,B.card=3→¬Collinear K (B:Set (Fin 4→K)))∧
      ∀ x∈A,x 1≠0∧x 1*x 0=H3Cubic.eval (swap C) (x 1) (x 2) (x 3) := by
  classical
  let f:=fun x:Fin 4→K=>![x 0/x 1,(x 1)⁻¹,x 2/x 1,x 3/x 1]
  have hr:∀x∈S,x 1≠0:=fun x hx=>(hg x hx).1
  obtain ⟨hc,hcap⟩:=Green68OfficialSplitDenom.chart_swap_cap S cap hr
  refine ⟨S.image f,hc,hcap,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
  obtain ⟨hr,he⟩:=hg y hy
  refine ⟨inv_ne_zero hr,?_⟩
  change (y 1)⁻¹*(y 0/y 1)=H3Cubic.eval (swap C) (y 1)⁻¹ (y 2/y 1) (y 3/y 1)
  apply (mul_left_cancel₀ (pow_ne_zero 3 hr))
  rw [swap_eval C _ _ _ hr,←he]
  field_simp

end H3Exact

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1
open Finset H3Cubic H3Route H3Exact

/-- Lossless reciprocal symmetry lets us put the endpoint with no affine
zero line at the intercept chart. Retains exactly the parent's derivative
normalization and every cap point. -/
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ N:H3CubicData (ZMod p),normalized N→¬Dline N→
    (∀ x∈S,x 1≠0∧x 1*x 0=H3Cubic.eval N (x 1) (x 2) (x 3))→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- With parallel endpoint factors and a simple common transverse root,
both factors become the same coordinate and affine height terms disappear.
All other pairs of rational endpoint lines are bounded unconditionally.
Each occupied transverse label has two root-free endpoint quadratics:
the intercept at u and the leading endpoint at u/r. The discarded root
families contribute at most 4p² points. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ (a b c d e f g h i j:ZMod p),g≠0→
    (∀ x∈S,x 1≠0 ∧
      x 1*x 0=x 2*(a+b*x 2+c*x 3+d*x 1+e*x 2^2+f*x 2*x 3+
        g*x 3^2+h*x 1*x 2+i*x 1*x 3+j*x 1^2) ∧
      (∀ v:ZMod p,a+b*x 2+c*v+e*x 2^2+f*x 2*v+g*v^2≠0) ∧
      (∀ v:ZMod p,e*(x 2/x 1)^2+f*(x 2/x 1)*v+g*v^2+
        h*(x 2/x 1)+i*v+j≠0))→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1→H2→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2 ε he
  obtain ⟨C1,hB1⟩:=h1 ε he
  obtain ⟨C2,hB2⟩:=h2 ε he
  let C:=max 12 (max C1 (C2+4))
  have hC12:12≤C:=le_max_left _ _
  have hC1:C1≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hC2:C2+4≤C:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,?_⟩
  intro p hp hp3 S cap a c d b h l m k ha hb hh hl hm hk hb' hh' hg
  let N:=ofParent a c d b h l m k
  have hN:normalized N:=ofParent_normalized a c d b h l m k ha hb' hh'
  have hgraph:∀ x∈S,x 1≠0∧x 1*x 0=H3Cubic.eval N (x 1) (x 2) (x 3):=by
    intro x hx
    obtain ⟨hr,he'⟩:=hg x hx
    change x 1*x 0=(a*x 2^3+c*x 2*x 3^2+d*x 3^3)+(0:Polynomial (ZMod p)).eval (x 1)*x 2^2+
      b.eval (x 1)*x 2*x 3+h.eval (x 1)*x 3^2+l.eval (x 1)*x 2+
      m.eval (x 1)*x 3+k.eval (x 1) at he'
    simp only [Polynomial.eval_zero,zero_mul,add_zero] at he'
    refine ⟨hr,?_⟩
    exact he'.trans (parent_eval a c d b h l m k hb hh hl hm hk _ _ _).symm
  have hp1:1≤(p:ℝ):=by exact_mod_cast hp.out.one_le
  have hpow :(p:ℝ)^2≤(p:ℝ)^(2+ε):=by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  by_cases hD:Dline N
  · by_cases hA:Aline N
    · rcases endpoint_dispatch hp3 N S cap hgraph hD hA with hsmall|⟨Q,B,hQ,hcard,hcap,hB⟩
      · have hh:p*S.card≤p*(12*p^2):=calc
          p*S.card≤(2*(p-2))*S.card:=Nat.mul_le_mul_right _ (by omega)
          _=2*((p-2)*S.card):=by ring
          _≤2*(6*p^3):=Nat.mul_le_mul_left _ hsmall
          _=p*(12*p^2):=by ring
        have hh':S.card≤12*p^2:=Nat.le_of_mul_le_mul_left hh hp.out.pos
        calc
          (S.card:ℝ)≤12*(p:ℝ)^2:=by exact_mod_cast hh'
          _≤12*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left hpow (by norm_num)
          _≤C*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_right hC12 (by positivity)
      · obtain ⟨T,hTS,hTcard,hTcap,hTg⟩:=H3Ruling.trim_endpoints Q B hcap hB
        have hQ' := hB2 p hp3 T hTcap Q.c010 Q.c020 Q.c011 Q.c110 Q.c030 Q.c021 Q.c012 Q.c120 Q.c111 Q.c210 hQ (by
          intro x hx
          have hh:=hTg x hx
          refine ⟨hh.1,hh.2.1,?_,?_⟩
          · intro v
            simpa [quad] using hh.2.2.1 v
          · intro v
            exact hh.2.2.2 v)
        rw [hcard,ZMod.card] at hTcard
        have hTcard' : (S.card:ℝ)≤(T.card:ℝ)+4*(p:ℝ)^2:=by exact_mod_cast hTcard
        calc
          (S.card:ℝ)≤(T.card:ℝ)+4*(p:ℝ)^2:=hTcard'
          _≤C2*(p:ℝ)^(2+ε)+4*(p:ℝ)^(2+ε):=
            add_le_add hQ' (mul_le_mul_of_nonneg_left hpow (by norm_num))
          _=(C2+4)*(p:ℝ)^(2+ε):=by ring
          _≤C*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_right hC2 (by positivity)
    · obtain ⟨A,hcard,hcap,hgraph⟩:=swap_cap N S cap hgraph
      have hz:=hB1 p hp3 A hcap (swap N) (swap_normalized N hN) (swap_noD N hA) hgraph
      rw [hcard] at hz
      exact hz.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
  · exact (hB1 p hp3 S cap N hN hD hgraph).trans
      (mul_le_mul_of_nonneg_right hC1 (by positivity))

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1
