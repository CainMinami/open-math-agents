import OMAStatements.S_arxiv_2610_26774_c2
import Mathlib

/-!
Proof of arxiv-2610.26774-c2. Source of the question: P. Belkale and N. Fakhruddin,
https://arxiv.org/abs/2610.26774. The argument is our own; the existence and uniqueness of the duality
and of the self-dual elements follow the classical route of Kazhdan-Lusztig, Deodhar and Soergel, and
the degree bound is in the spirit of Lusztig, Cells in affine Weyl groups I.

Idea of the bound. Since the element of `A` is self-dual with coefficients in `ℤ[v]`, its coefficients
are combinations, with coefficients in `ℤ[v⁻¹]`, of the coefficients of the duals of the basis
elements `N_y`. The dual of `N_y` is obtained from `N_{A₀}` by applying the inverses of the `H_s`
along a minimal gallery from `A₀` to `y`. Fix a direction `d` in which the gallery crosses all its
hyperplanes and let `Pot e` be the number of positive roots that are positive at `e`. Each fold inside
the dominant chamber contributes at most one factor `v` and reflects the current direction so that
`Pot` drops; each fold at a wall of the chamber contributes `v⁻¹` and raises `Pot` by at most one. So
the degree in `v` never exceeds `Pot d`, which is at most the number of positive roots.
-/

open OMA.S_arxiv_2610_26774_c2
open LaurentPolynomial Polynomial

namespace KLDegree

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N}

section proof
variable (b : P.Base) (θ : ι)

lemma affRefl_apply (i : ι) (k : ℤ) (p : N) :
    affRefl P i k p = p - (P.root' i p + k) • P.coroot i := by
  simp only [affRefl, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    LinearEquiv.coe_toAffineEquiv, P.coreflection_apply]
  module

lemma affRefl_linear (i : ι) (k : ℤ) (p : N) :
    (affRefl P i k).linear p = P.coreflection i p := rfl

lemma affRefl_invol (i : ι) (k : ℤ) (p : N) : affRefl P i k (affRefl P i k p) = p := by
  rw [affRefl_apply, affRefl_apply, map_sub, map_smul, P.root'_coroot_eq_pairing, P.pairing_same]
  simp only [smul_eq_mul]
  module

lemma affRefl_mul_self (i : ι) (k : ℤ) : affRefl P i k * affRefl P i k = 1 := by
  ext p; exact affRefl_invol i k p

lemma root'_coreflection (a i : ι) (p : N) :
    P.root' i (P.coreflection a p) = P.root' (P.reflectionPerm a i) p := by
  rw [P.coreflection_apply, map_sub, map_smul, P.root'_coroot_eq_pairing]
  have : P.root' (P.reflectionPerm a i) = P.root' i - P.pairing i a • P.root' a := by
    ext q
    simp [RootPairing.root', P.root_reflectionPerm, P.reflection_apply_root]
  rw [this]; simp [mul_comm]

variable [P.IsCrystallographic]

lemma root'_affRefl (a i : ι) (m k : ℤ) (p : N) :
    P.root' i (affRefl P a m p) + k =
      P.root' (P.reflectionPerm a i) p + ((k - m * P.pairingIn ℤ i a : ℤ) : ℝ) := by
  rw [← root'_coreflection, affRefl_apply, P.coreflection_apply]
  simp only [map_sub, map_smul, P.root'_coroot_eq_pairing, smul_eq_mul]
  have : (P.pairing i a) = ((P.pairingIn ℤ i a : ℤ) : ℝ) := by
    rw [← P.algebraMap_pairingIn ℤ i a]; rfl
  rw [this]; push_cast; ring

/-- positive affine root -/
def AP (i : ι) (k : ℤ) : Prop := (0 < b.height i ∧ 0 ≤ k) ∨ (b.height i < 0 ∧ 1 ≤ k)

lemma height_neg (i : ι) : b.height (P.reflectionPerm i i) = - b.height i :=
  b.height_reflectionPerm_self i

lemma root'_neg (i : ι) (p : N) : P.root' (P.reflectionPerm i i) p = - P.root' i p := by
  rw [← root'_coreflection, P.coreflection_apply, map_sub, map_smul, P.root'_coroot_eq_pairing,
    P.pairing_same]; simp; ring

lemma AP_neg (i : ι) (k : ℤ) : AP b (P.reflectionPerm i i) (-k) ↔ ¬ AP b i k := by
  have := b.height_ne_zero i
  unfold AP; rw [height_neg]; omega

lemma AP_pos {i : ι} {k : ℤ} (h : AP b i k) {p : N} (hp : p ∈ fundAlcove b) :
    0 < P.root' i p + k := by
  rcases h with ⟨h, hk⟩ | ⟨h, hk⟩
  · have := (hp i h).1
    have : (0:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · have h2 := (hp (P.reflectionPerm i i) (by
      rw [RootPairing.Base.isPos_iff, height_neg]; omega)).2
    rw [root'_neg] at h2
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith

lemma AP_lt {i : ι} {k : ℤ} (h : ¬ AP b i k) {p : N} (hp : p ∈ fundAlcove b) :
    P.root' i p + k < 0 := by
  have := AP_pos b ((AP_neg b i k).2 h) hp
  rw [root'_neg] at this; push_cast at this; linarith

lemma AP_iff {i : ι} {k : ℤ} {p : N} (hp : p ∈ fundAlcove b) : AP b i k ↔ 0 < P.root' i p + k := by
  refine ⟨fun h => AP_pos b h hp, fun h => ?_⟩
  by_contra h'
  exact absurd (AP_lt b h' hp) (by linarith)

lemma height_le {θ : ι} (hθ : IsHighestRoot b θ) (i : ι) :
    b.height i ≤ b.height θ ∧ (b.height i = b.height θ → i = θ) := by
  obtain ⟨c, hc⟩ := hθ i
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have h1 : P.root θ = ∑ j ∈ b.support, (fun j => f j + (c j : ℤ)) j • P.root j := by
    simp only [add_smul, Finset.sum_add_distrib, ← hf, natCast_zsmul, hc]
  have h2 := RootPairing.Base.height_eq_sum h1
  have h3 := RootPairing.Base.height_eq_sum hf
  rw [Finset.sum_add_distrib, ← h3] at h2
  have h4 : 0 ≤ ∑ j ∈ b.support, (c j : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨by omega, fun h => ?_⟩
  have h5 : ∑ j ∈ b.support, (c j : ℤ) = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h5
  apply P.root.injective
  rw [hc, Finset.sum_eq_zero, add_zero]
  intro j hj
  have := h5 j hj
  rw [show c j = 0 by exact_mod_cast this, zero_smul]

variable {θ}

lemma height_theta_pos [Finite ι] (hθ : IsHighestRoot b θ) : 0 < b.height θ := by
  have h1 := height_le b hθ (P.reflectionPerm θ θ)
  rw [height_neg] at h1
  have := b.height_ne_zero θ
  omega

lemma exists_fund [Finite ι] [P.IsRootSystem] (hθ : IsHighestRoot b θ) :
    ∃ p, p ∈ fundAlcove b := by
  classical
  have hH := height_theta_pos b hθ
  let φ : M →ₗ[ℝ] ℝ := b.toWeightBasis.constr ℝ fun _ => (1 : ℝ)
  have hφ : ∀ j ∈ b.support, φ (P.root j) = 1 := by
    intro j hj
    have h1 : φ (b.toWeightBasis ⟨j, hj⟩) = 1 :=
      b.toWeightBasis.constr_basis ℝ (fun _ => (1 : ℝ)) ⟨j, hj⟩
    rwa [b.toWeightBasis_apply] at h1
  obtain ⟨q, hq⟩ := P.flip.toPerfPair.surjective φ
  have hq' : ∀ i, P.root' i q = b.height i := by
    intro i
    have h1 : P.root' i q = φ (P.root i) := by rw [← hq]; rfl
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
    rw [h1, RootPairing.Base.height_eq_sum hf, hf, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, hφ j hj]; simp
  have hH' : (0:ℝ) < b.height θ := by exact_mod_cast hH
  refine ⟨((b.height θ : ℝ) + 1)⁻¹ • q, fun i hi => ?_⟩
  rw [map_smul, hq', smul_eq_mul]
  have h1 : (0:ℝ) < b.height i := by exact_mod_cast hi
  have h2 : (b.height i : ℝ) ≤ b.height θ := by exact_mod_cast (height_le b hθ i).1
  constructor
  · positivity
  · rw [inv_mul_lt_iff₀ (by positivity)]; linarith

lemma height_refl (a i : ι) :
    b.height (P.reflectionPerm a i) = b.height i - P.pairingIn ℤ i a * b.height a := by
  have : P.root (P.reflectionPerm a i) = P.root i + (-P.pairingIn ℤ i a) • P.root a := by
    rw [P.root_reflectionPerm, neg_smul, P.reflection_apply_root' ℤ, sub_eq_add_neg]
  rw [b.height_add_zsmul this, smul_eq_mul]; ring

lemma arith_flip (a a' H k c : ℤ) (hH : 0 < H) (ha : a ≠ 0) (ha' : a' ≠ 0) (h4 : a ≤ H) (h5 : -a ≤ H)
    (h6 : a' ≤ H) (h7 : -a' ≤ H) (h1 : a' = a + c * H) (h : (0 < a ∧ 0 ≤ k) ∨ (a < 0 ∧ 1 ≤ k))
    (h' : ¬ ((0 < a' ∧ 0 ≤ k - 1 * c) ∨ (a' < 0 ∧ 1 ≤ k - 1 * c))) : a = -H ∧ k = 1 := by
  have hc1 : c ≤ 2 := by
    by_contra hc; push Not at hc; nlinarith
  have hc2 : -2 ≤ c := by
    by_contra hc; push Not at hc; nlinarith
  interval_cases c <;> omega

/-- A simple affine reflection makes only its own positive affine root negative. -/
lemma flip_eq [Finite ι] [P.IsReduced] (hθ : IsHighestRoot b θ) (s : Option b.support) {i : ι} {k : ℤ}
    (h : AP b i k)
    (h' : ¬ AP b (P.reflectionPerm (simpleAffineRoot b θ s).1 i)
      (k - (simpleAffineRoot b θ s).2 * P.pairingIn ℤ i (simpleAffineRoot b θ s).1)) :
    (i, k) = simpleAffineRoot b θ s := by
  rcases s with _ | ⟨j, hj⟩
  · simp only [simpleAffineRoot] at h' ⊢
    have hH := height_theta_pos b hθ
    have hn : b.height (P.reflectionPerm θ θ) = -b.height θ := height_neg b θ
    have h1 := height_refl b (P.reflectionPerm θ θ) i
    have h2 := b.height_ne_zero i
    have h3 := b.height_ne_zero (P.reflectionPerm (P.reflectionPerm θ θ) i)
    have h4 := (height_le b hθ i).1
    have h5 := (height_le b hθ (P.reflectionPerm i i)).1
    have h6 := (height_le b hθ (P.reflectionPerm (P.reflectionPerm θ θ) i)).1
    have h7 := (height_le b hθ (P.reflectionPerm (P.reflectionPerm (P.reflectionPerm θ θ) i)
      (P.reflectionPerm (P.reflectionPerm θ θ) i))).1
    rw [height_neg] at h5 h7
    rw [hn] at h1
    have key : b.height i = -b.height θ ∧ k = 1 :=
      arith_flip _ _ _ _ _ hH h2 h3 h4 h5 h6 h7 (by rw [h1]; ring) h h'
    have h8 := (height_le b hθ (P.reflectionPerm i i)).2 (by rw [height_neg, key.1]; ring)
    refine Prod.ext ?_ key.2
    change i = P.reflectionPerm θ θ
    apply P.root.injective
    have h9 : P.root θ = - P.root i := by
      rw [← h8, P.root_reflectionPerm, P.reflection_apply_self]
    rw [P.root_reflectionPerm, P.reflection_apply_self, h9, neg_neg]
  · simp only [simpleAffineRoot, zero_mul, sub_zero] at h' ⊢
    have h1 : b.height j = 1 := RootPairing.Base.height_one_of_mem_support hj
    by_cases hij : i = j
    · subst hij
      unfold AP at h h'
      rw [height_neg] at h'
      refine Prod.ext rfl ?_
      change k = 0
      omega
    · exfalso
      unfold AP at h h'
      rcases h with h | h
      · have := RootPairing.Base.IsPos.reflectionPerm (b := b) (i := i) (j := j) h.1 hj hij
        rw [RootPairing.Base.isPos_iff] at this
        omega
      · have := b.height_ne_zero (P.reflectionPerm j i)
        omega

end proof

section words
variable (b : P.Base) (θ : ι) [P.IsCrystallographic]

lemma aff_mul_apply (x y : N ≃ᵃ[ℝ] N) (p : N) : (x * y) p = x (y p) := rfl

lemma aff_inv_apply (x : N ≃ᵃ[ℝ] N) (p : N) : x⁻¹ (x p) = p := x.symm_apply_apply p

lemma aff_apply_inv (x : N ≃ᵃ[ℝ] N) (p : N) : x (x⁻¹ p) = p := x.apply_symm_apply p

lemma lin_inv_apply (x : N ≃ᵃ[ℝ] N) (p : N) : x⁻¹.linear (x.linear p) = p :=
  x.linear.symm_apply_apply p

lemma lin_apply_inv (x : N ≃ᵃ[ℝ] N) (p : N) : x.linear (x⁻¹.linear p) = p :=
  x.linear.apply_symm_apply p

/-- product of a word in the simple reflections -/
noncomputable def W (l : List (Option b.support)) : N ≃ᵃ[ℝ] N := (l.map (wallRefl b θ)).prod

lemma W_cons (t : Option b.support) (l : List (Option b.support)) :
    W b θ (t :: l) = wallRefl b θ t * W b θ l := by simp [W]

lemma W_append (l l' : List (Option b.support)) : W b θ (l ++ l') = W b θ l * W b θ l' := by simp [W]

lemma wallRefl_mul_self (t : Option b.support) : wallRefl b θ t * wallRefl b θ t = 1 :=
  affRefl_mul_self _ _

lemma wallRefl_inv (t : Option b.support) : (wallRefl b θ t)⁻¹ = wallRefl b θ t :=
  inv_eq_of_mul_eq_one_left (wallRefl_mul_self b θ t)

lemma W_reverse (l : List (Option b.support)) : W b θ l.reverse = (W b θ l)⁻¹ := by
  induction l with
  | nil => simp [W]
  | cons t l ih =>
    rw [List.reverse_cons, W_append, ih, W_cons b θ t l, mul_inv_rev, wallRefl_inv]; simp [W]

lemma exists_word (x : affineWeyl b θ) : ∃ l, W b θ l = x.1 := by
  obtain ⟨x, hx⟩ := x
  change ∃ l, W b θ l = x
  induction hx using Subgroup.closure_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact ⟨[s], by simp [W]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨l, rfl⟩ := h1; obtain ⟨l', rfl⟩ := h2; exact ⟨l ++ l', W_append b θ l l'⟩
  | inv x _ h => obtain ⟨l, rfl⟩ := h; exact ⟨l.reverse, W_reverse b θ l⟩

/-- `(i', k')` is the image of the affine root `(i, k)` under `x`. -/
structure Img (x : N ≃ᵃ[ℝ] N) (i : ι) (k : ℤ) (i' : ι) (k' : ℤ) : Prop where
  val : ∀ p, P.root' i (x⁻¹ p) + (k : ℝ) = P.root' i' p + (k' : ℝ)
  lin : ∀ u, P.root' i' (x.linear u) = P.root' i u
  cor : P.coroot i' = x.linear (P.coroot i)

lemma img_step {x : N ≃ᵃ[ℝ] N} {i : ι} {k : ℤ} {i' : ι} {k' : ℤ} (h : Img (P := P) x i k i' k')
    (t : Option b.support) :
    Img (P := P) (wallRefl b θ t * x) i k (P.reflectionPerm (simpleAffineRoot b θ t).1 i')
      (k' - (simpleAffineRoot b θ t).2 * P.pairingIn ℤ i' (simpleAffineRoot b θ t).1) := by
  refine ⟨fun p => ?_, fun u => ?_, ?_⟩
  · rw [mul_inv_rev, wallRefl_inv, aff_mul_apply, h.val, wallRefl, root'_affRefl]
  · have : (wallRefl b θ t * x).linear u = P.coreflection (simpleAffineRoot b θ t).1 (x.linear u) := rfl
    rw [this, ← root'_coreflection, P.coreflection_same, h.lin]
  · have : (wallRefl b θ t * x).linear (P.coroot i) =
      P.coreflection (simpleAffineRoot b θ t).1 (x.linear (P.coroot i)) := rfl
    rw [this, P.coroot_reflectionPerm, h.cor]

lemma img_word (l : List (Option b.support)) (i : ι) (k : ℤ) :
    ∃ i' k', Img (P := P) (W b θ l) i k i' k' := by
  induction l with
  | nil => exact ⟨i, k, fun p => by simp [W], fun u => rfl, rfl⟩
  | cons t l ih =>
    obtain ⟨i', k', h⟩ := ih
    rw [W_cons]
    exact ⟨_, _, img_step b θ h t⟩

lemma img_exists (x : affineWeyl b θ) (i : ι) (k : ℤ) : ∃ i' k', Img (P := P) x.1 i k i' k' := by
  obtain ⟨l, hl⟩ := exists_word b θ x
  rw [← hl]; exact img_word b θ l i k

variable {θ} [Finite ι] [P.IsReduced] [P.IsRootSystem]

lemma AP_simple (hθ : IsHighestRoot b θ) (s : Option b.support) :
    AP b (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 := by
  rcases s with _ | ⟨j, hj⟩
  · right; simp only [simpleAffineRoot]; rw [height_neg]
    have := height_theta_pos b hθ; omega
  · left; simp only [simpleAffineRoot]
    rw [RootPairing.Base.height_one_of_mem_support hj]; omega

lemma isUp_iff (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s : Option b.support} {i : ι} {k : ℤ}
    (h : Img (P := P) x.1 (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 i k) :
    IsUp b θ x s ↔ AP b i k := by
  obtain ⟨p, hp⟩ := exists_fund b hθ
  constructor
  · intro h1
    rw [AP_iff b hp, ← h.val]; exact h1 p hp
  · intro h1 q hq
    have := AP_pos b h1 hq
    rwa [← h.val] at this

lemma affEquiv_sub (x : N ≃ᵃ[ℝ] N) (p v : N) (c : ℝ) : x (p - c • v) = x p - c • x.linear v := by
  have := x.map_vadd p (-(c • v))
  simp only [vadd_eq_add, map_neg, map_smul] at this
  rw [sub_eq_neg_add, this]; abel

lemma conj_eq {x : N ≃ᵃ[ℝ] N} {s t : Option b.support} {i : ι} {k : ℤ}
    (h1 : Img (P := P) x (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 i k)
    (h3 : (i, k) = simpleAffineRoot b θ t) : x * wallRefl b θ s = wallRefl b θ t * x := by
  ext p
  rw [aff_mul_apply, aff_mul_apply]
  unfold wallRefl
  rw [affRefl_apply, affRefl_apply, affEquiv_sub, ← h1.cor, ← h3]
  have h5 := h1.val (x p)
  rw [aff_inv_apply] at h5
  rw [h5]

lemma exchange (hθ : IsHighestRoot b θ) (s : Option b.support) (l : List (Option b.support)) :
    ∀ i k, Img (P := P) (W b θ l) (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 i k →
      ¬ AP b i k → ∃ l' : List (Option b.support), l'.length < l.length ∧
        W b θ l * wallRefl b θ s = W b θ l' := by
  obtain ⟨p0, hp0⟩ := exists_fund b hθ
  induction l with
  | nil =>
    intro i k h h'
    exfalso; apply h'
    rw [AP_iff b hp0, ← h.val]
    exact AP_pos b (AP_simple b hθ s) hp0
  | cons t l ih =>
    intro i k h h'
    obtain ⟨i1, k1, h1⟩ := img_word b θ l (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
    by_cases hA : AP b i1 k1
    · have h2 := img_step b θ h1 t
      rw [← W_cons] at h2
      have h3 := flip_eq b hθ t hA (by
        rw [AP_iff b hp0, ← h2.val, h.val, ← AP_iff b hp0]; exact h')
      refine ⟨l, by simp, ?_⟩
      have h4 : W b θ l * wallRefl b θ s = wallRefl b θ t * W b θ l := by
        ext p
        rw [aff_mul_apply, aff_mul_apply]
        unfold wallRefl
        rw [affRefl_apply, affRefl_apply, affEquiv_sub, ← h1.cor, ← h3]
        have h5 := h1.val (W b θ l p)
        rw [aff_inv_apply] at h5
        rw [h5]
      rw [W_cons, mul_assoc, h4, ← mul_assoc, wallRefl_mul_self, one_mul]
    · obtain ⟨l', hl', h2⟩ := ih i1 k1 h1 hA
      exact ⟨t :: l', by simpa using hl', by rw [W_cons, W_cons, mul_assoc, h2]⟩

/-- word length -/
noncomputable def len (x : affineWeyl b θ) : ℕ := sInf {n | ∃ l, l.length = n ∧ W b θ l = x.1}

lemma len_spec (x : affineWeyl b θ) : ∃ l, l.length = len b x ∧ W b θ l = x.1 := by
  have : {n | ∃ l, l.length = n ∧ W b θ l = x.1}.Nonempty := by
    obtain ⟨l, hl⟩ := exists_word b θ x; exact ⟨_, l, rfl, hl⟩
  exact Nat.sInf_mem this

lemma len_le {x : affineWeyl b θ} {l : List (Option b.support)} (h : W b θ l = x.1) :
    len b x ≤ l.length := Nat.sInf_le ⟨l, rfl, h⟩

lemma simpleRefl_mul_self (s : Option b.support) : simpleRefl b θ s * simpleRefl b θ s = 1 :=
  Subtype.ext (wallRefl_mul_self b θ s)

lemma wallFn_refl (s : Option b.support) (p : N) :
    wallFn b θ s (wallRefl b θ s p) = - wallFn b θ s p := by
  unfold wallFn wallRefl
  rw [affRefl_apply, map_sub, map_smul, P.root'_coroot_eq_pairing, P.pairing_same]
  simp only [smul_eq_mul]; ring

/-- If `x` is dominant and `xs` is not, the wall is the wall of a simple root. -/
lemma not_dom (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s : Option b.support}
    (hx : IsDominant b θ x) (hxs : ¬ IsDominant b θ (x * simpleRefl b θ s)) :
    ∃ j ∈ b.support, Img (P := P) x.1 (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 j 0 := by
  unfold IsDominant at hxs
  push Not at hxs
  obtain ⟨p, hp, j, hj, h⟩ := hxs
  obtain ⟨i, k, hi⟩ := img_exists b θ x⁻¹ j 0
  have hA : AP b i k := by
    rw [AP_iff b hp, ← hi.val]
    simpa using hx p hp j hj
  have h2 := flip_eq b hθ s hA (by
    rw [AP_iff b hp, ← root'_affRefl, ← hi.val]
    have : (x⁻¹.1)⁻¹ (affRefl P (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 p) =
      (x * simpleRefl b θ s).1 p := by simp [simpleRefl, wallRefl]
    rw [this]; simpa using h)
  refine ⟨j, hj, fun p => ?_, fun u => ?_, ?_⟩
  · have := hi.val (x.1⁻¹ p)
    rw [← h2]
    rw [← this]
    change P.root' j (x.1 (x.1⁻¹ p)) + _ = _
    rw [aff_apply_inv]
  · rw [← h2]
    have := hi.lin (x.1.linear u)
    rw [← this]; congr 1
    exact lin_inv_apply x.1 u
  · rw [← h2]
    change _ = x.1.linear (P.coroot i)
    rw [hi.cor]
    exact (lin_apply_inv x.1 _).symm

lemma descent (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} (hx : IsDominant b θ x) (h1 : x ≠ 1) :
    ∃ (y : affineWeyl b θ) (s : Option b.support), x = y * simpleRefl b θ s ∧ IsDominant b θ y ∧
      IsUp b θ y s ∧ len b y < len b x := by
  obtain ⟨l, hl, hlx⟩ := len_spec b x
  rcases List.eq_nil_or_concat l with rfl | ⟨l', s, rfl⟩
  · exact absurd (Subtype.ext hlx.symm) h1
  have hy : W b θ l' * wallRefl b θ s = x.1 := by
    rw [← hlx, List.concat_eq_append, W_append]; simp [W]
  have hx' : x * simpleRefl b θ s * simpleRefl b θ s = x := by
    rw [mul_assoc, simpleRefl_mul_self, mul_one]
  have hy' : W b θ l' = (x * simpleRefl b θ s).1 := by
    change _ = x.1 * wallRefl b θ s
    rw [← hy, mul_assoc, wallRefl_mul_self, mul_one]
  have hlen : l'.length < len b x := by rw [← hl]; simp
  obtain ⟨i, k, hi⟩ := img_exists b θ (x * simpleRefl b θ s) (simpleAffineRoot b θ s).1
    (simpleAffineRoot b θ s).2
  have hup : IsUp b θ (x * simpleRefl b θ s) s := by
    rw [isUp_iff b hθ hi]
    by_contra hA
    rw [← hy'] at hi
    obtain ⟨l'', h2, h3⟩ := exchange b hθ s l' i k hi hA
    rw [hy] at h3
    have := len_le b h3.symm
    omega
  refine ⟨x * simpleRefl b θ s, s, hx'.symm, ?_, hup, lt_of_le_of_lt (len_le b hy') hlen⟩
  by_contra hnd
  obtain ⟨j, hj, h2⟩ := not_dom b hθ hx hnd
  obtain ⟨p, hp⟩ := exists_fund b hθ
  have h3 := hup p hp
  have h4 := h2.val p
  have h5 : (x * simpleRefl b θ s).1⁻¹ p = wallRefl b θ s (x.1⁻¹ p) := by
    change (x.1 * wallRefl b θ s)⁻¹ p = _
    rw [mul_inv_rev, wallRefl_inv]; rfl
  rw [h5, wallFn_refl] at h3
  unfold wallFn at h3
  rw [h4] at h3
  have := (hp j (RootPairing.Base.isPos_of_mem_support hj)).1
  simp at h3; linarith

/-- a positive root is positive on the dominant chamber -/
lemma pos_of_dom {q : N} (hq : ∀ j ∈ b.support, 0 < P.root' j q) {i : ι} (hi : b.IsPos i) :
    0 < P.root' i q := by
  refine hi.induction_on_add hq fun i j k h h1 h2 => ?_
  have : P.root' k q = P.root' i q + P.root' j q := by simp [RootPairing.root', h]
  have := hq j h2
  linarith

/-- crossing upwards inside the dominant chamber: the root is negative -/
lemma up_neg (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s : Option b.support} {i : ι} {k : ℤ}
    (h : Img (P := P) x.1 (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2 i k)
    (hxs : IsDominant b θ (x * simpleRefl b θ s)) (hup : IsUp b θ x s) : b.height i < 0 := by
  obtain ⟨p, hp⟩ := exists_fund b hθ
  rcases (isUp_iff b hθ h).1 hup with ⟨h1, h2⟩ | h1
  · exfalso
    have h3 := pos_of_dom b (hxs p hp) h1
    have h4 := h.val ((x * simpleRefl b θ s).1 p)
    have h5 : x.1⁻¹ ((x * simpleRefl b θ s).1 p) = wallRefl b θ s p := by
      change x.1⁻¹ (x.1 (wallRefl b θ s p)) = _
      rw [aff_inv_apply]
    rw [h5] at h4
    have h6 := wallFn_refl b (θ := θ) s p
    unfold wallFn at h6
    rw [h4] at h6
    have h7 := AP_pos b (AP_simple b hθ s) hp
    have : (0:ℝ) ≤ k := by exact_mod_cast h2
    linarith
  · exact h1.1

end words

section degrees

/-- `f` has only powers of `v` of exponent at most `c` -/
def DegLE (c : ℤ) (f : ℤ[T;T⁻¹]) : Prop := ∃ q : ℤ[X], f = T c * invert (toLaurent q)

lemma DegLE.zero (c : ℤ) : DegLE c 0 := ⟨0, by simp⟩

lemma DegLE.add {c : ℤ} {f g : ℤ[T;T⁻¹]} (hf : DegLE c f) (hg : DegLE c g) : DegLE c (f + g) := by
  obtain ⟨q, rfl⟩ := hf; obtain ⟨q', rfl⟩ := hg
  exact ⟨q + q', by simp [mul_add]⟩

lemma DegLE.neg {c : ℤ} {f : ℤ[T;T⁻¹]} (hf : DegLE c f) : DegLE c (-f) := by
  obtain ⟨q, rfl⟩ := hf; exact ⟨-q, by simp⟩

lemma DegLE.mono {c c' : ℤ} (h : c ≤ c') {f : ℤ[T;T⁻¹]} (hf : DegLE c f) : DegLE c' f := by
  obtain ⟨q, rfl⟩ := hf
  obtain ⟨n, hn⟩ := Int.le.dest h
  refine ⟨X ^ n * q, ?_⟩
  rw [map_mul, map_mul, toLaurent_X_pow, invert_T, ← mul_assoc, ← T_add]
  congr 2; omega

lemma DegLE.T_mul {c : ℤ} (k : ℤ) {f : ℤ[T;T⁻¹]} (hf : DegLE c f) : DegLE (k + c) (T k * f) := by
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [T_add, mul_assoc]⟩

lemma DegLE.inv_mul {c : ℤ} (q : ℤ[X]) {f : ℤ[T;T⁻¹]} (hf : DegLE c f) :
    DegLE c (invert (toLaurent q) * f) := by
  obtain ⟨q', rfl⟩ := hf
  exact ⟨q * q', by rw [map_mul, map_mul]; ring⟩

lemma DegLE.sum {α : Type} {c : ℤ} (S : Finset α) {f : α → ℤ[T;T⁻¹]} (hf : ∀ a ∈ S, DegLE c (f a)) :
    DegLE c (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using DegLE.zero c
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma DegLE.coeff {c : ℤ} {f : ℤ[T;T⁻¹]} (hf : DegLE c f) {k : ℤ} (hk : c < k) : f.coeff k = 0 := by
  obtain ⟨q, rfl⟩ := hf
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, map_mul, invert_C, invert_T,
      mul_left_comm, ← T_add, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply, if_neg (by omega)]

lemma DegLE.natDegree {c : ℕ} {q : ℤ[X]} (h : DegLE c (toLaurent q)) : q.natDegree ≤ c := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have := h.coeff (k := (k : ℤ)) (by exact_mod_cast hk)
  rw [coeff_toLaurent] at this
  have h2 := Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective q.toFinsupp.coeff k
  exact h2.symm.trans this

end degrees

section pot
variable (b : P.Base) [P.IsCrystallographic] [Finite ι]

/-- number of positive roots that are positive at `e` -/
noncomputable def Pot (e : N) : ℕ := {i | b.IsPos i ∧ 0 < P.root' i e}.ncard

lemma pot_le (e : N) : Pot b e ≤ Nat.card {i // b.IsPos i} := by
  have : Nat.card {i // b.IsPos i} = {i | b.IsPos i}.ncard := rfl
  rw [this]
  exact Set.ncard_le_ncard (fun i hi => hi.1) (Set.toFinite _)

lemma pot_simple [P.IsReduced] {j : ι} (hj : j ∈ b.support) (e : N) :
    Pot b (P.coreflection j e) ≤ Pot b e + 1 := by
  unfold Pot
  simp only [root'_coreflection]
  have h1 : ({i | b.IsPos i ∧ 0 < P.root' (P.reflectionPerm j i) e} \ {j}).ncard ≤
      {i | b.IsPos i ∧ 0 < P.root' i e}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (P.reflectionPerm j) ?_
      (P.reflectionPerm j).injective.injOn (Set.toFinite _)
    rintro i ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1.reflectionPerm hj h3, h2⟩
  have h2 := Set.ncard_le_ncard_sdiff_add_ncard
    {i | b.IsPos i ∧ 0 < P.root' (P.reflectionPerm j i) e} {j} (Set.toFinite _)
  rw [Set.ncard_singleton] at h2
  omega

lemma pot_lt {β : ι} (hβ : b.height β < 0) {e : N} (he : P.root' β e < 0) :
    Pot b (P.coreflection β e) < Pot b e := by
  classical
  unfold Pot
  simp only [root'_coreflection]
  have hmem : P.reflectionPerm β β ∈ {i | b.IsPos i ∧ 0 < P.root' i e} := by
    refine ⟨?_, ?_⟩
    · rw [RootPairing.Base.isPos_iff, height_neg]; omega
    · rw [root'_neg]; linarith
  have h1 : {i | b.IsPos i ∧ 0 < P.root' (P.reflectionPerm β i) e}.ncard ≤
      ({i | b.IsPos i ∧ 0 < P.root' i e} \ {P.reflectionPerm β β}).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun i => if b.IsPos (P.reflectionPerm β i) then P.reflectionPerm β i else i) ?_ ?_
      (Set.toFinite _)
    · rintro i ⟨h1, h2⟩
      split_ifs with h3
      · refine ⟨⟨h3, h2⟩, fun h4 => ?_⟩
        have h5 : i = β := (P.reflectionPerm β).injective h4
        rw [h5, RootPairing.Base.isPos_iff] at h1; omega
      · refine ⟨⟨h1, ?_⟩, fun h4 => ?_⟩
        · have h5 := height_refl b β i
          have h6 : b.height (P.reflectionPerm β i) < 0 := by
            have := b.height_ne_zero (P.reflectionPerm β i)
            rw [RootPairing.Base.isPos_iff] at h3; omega
          rw [RootPairing.Base.isPos_iff] at h1
          have h7 : P.pairingIn ℤ i β < 0 := by
            by_contra hc; push Not at hc; nlinarith
          have h9 : P.root' (P.reflectionPerm β i) e =
              P.root' i e - P.pairingIn ℤ i β * P.root' β e := by
            rw [← root'_coreflection, P.coreflection_apply, map_sub, map_smul,
              P.root'_coroot_eq_pairing, smul_eq_mul, ← P.algebraMap_pairingIn ℤ i β]
            change _ - _ * ((P.pairingIn ℤ i β : ℤ) : ℝ) = _
            ring
          rw [h9] at h2
          have h10 : ((P.pairingIn ℤ i β : ℤ) : ℝ) < 0 := by exact_mod_cast h7
          nlinarith [mul_pos_of_neg_of_neg h10 he]
        · have h5 : i = P.reflectionPerm β β := h4
          rw [h5, P.reflectionPerm_self] at h2
          linarith
    · rintro i ⟨h1, h2⟩ i' ⟨h1', h2'⟩ h
      dsimp only at h
      split_ifs at h with h3 h4 h4
      · exact (P.reflectionPerm β).injective h
      · exfalso; apply h4; rw [← h, P.reflectionPerm_self]; exact h1
      · exfalso; apply h3; rw [h, P.reflectionPerm_self]; exact h1'
      · exact h
  have h2 := Set.ncard_sdiff_singleton_lt_of_mem hmem (Set.toFinite _)
  omega

end pot

section module
variable (b : P.Base) {θ : ι} [P.IsCrystallographic] [Finite ι] [P.IsReduced] [P.IsRootSystem]

lemma simpleRefl_ne (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support) :
    x * simpleRefl b θ s ≠ x := by
  intro h
  rw [mul_eq_left] at h
  obtain ⟨p, hp⟩ := exists_fund b hθ
  have h1 := wallFn_refl b (θ := θ) s p
  have h2 : wallRefl b θ s p = p := by
    have := congrArg (fun z : affineWeyl b θ => z.1 p) h; exact this
  rw [h2] at h1
  have h3 : 0 < wallFn b θ s p := AP_pos b (AP_simple b hθ s) hp
  linarith

lemma mul_refl_refl (x : affineWeyl b θ) (s : Option b.support) :
    x * simpleRefl b θ s * simpleRefl b θ s = x := by
  rw [mul_assoc, simpleRefl_mul_self, mul_one]

open Classical in
lemma mulC_single (s : Option b.support) (x : DomAlcove b θ) (c : ℤ[T;T⁻¹]) :
    mulC b θ s (Finsupp.single x c) = c • (if h : IsDominant b θ (x.1 * simpleRefl b θ s) then
      (Finsupp.single ⟨x.1 * simpleRefl b θ s, h⟩ 1 +
        Finsupp.single x (if IsUp b θ x.1 s then T 1 else T (-1)) : Antispherical b θ)
    else 0) := by
  rw [mulC, Finsupp.linearCombination_single]

open Classical in
lemma mulC_apply (hθ : IsHighestRoot b θ) (s : Option b.support) (r : Antispherical b θ)
    (B : DomAlcove b θ) :
    mulC b θ s r B = if h : IsDominant b θ (B.1 * simpleRefl b θ s) then
      r ⟨B.1 * simpleRefl b θ s, h⟩ + (if IsUp b θ B.1 s then T 1 else T (-1)) * r B else 0 := by
  induction r using Finsupp.induction_linear with
  | zero => rw [map_zero]; split_ifs <;> simp only [Finsupp.zero_apply, mul_zero, add_zero]
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    split_ifs
    · rw [Finsupp.add_apply, Finsupp.add_apply]; ring
    · rw [Finsupp.add_apply, Finsupp.add_apply]; ring
    · rw [add_zero]
  | single x c =>
    rw [mulC_single]
    by_cases hx : IsDominant b θ (x.1 * simpleRefl b θ s)
    · rw [dif_pos hx]
      by_cases hB : B = x
      · subst hB
        have h1 : (⟨B.1 * simpleRefl b θ s, hx⟩ : DomAlcove b θ) ≠ B := fun h =>
          simpleRefl_ne b hθ B.1 s (congrArg Subtype.val h)
        rw [dif_pos hx, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h1.symm,
          Finsupp.single_eq_of_ne h1, Finsupp.single_eq_same, Finsupp.single_eq_same, smul_eq_mul]
        ring
      · by_cases hB2 : B = ⟨x.1 * simpleRefl b θ s, hx⟩
        · subst hB2
          have h1 : IsDominant b θ (x.1 * simpleRefl b θ s * simpleRefl b θ s) := by
            rw [mul_refl_refl]; exact x.2
          have h2 : (⟨x.1 * simpleRefl b θ s * simpleRefl b θ s, h1⟩ : DomAlcove b θ) = x :=
            Subtype.ext (mul_refl_refl b x.1 s)
          rw [dif_pos h1, h2, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hB, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hB,
            smul_eq_mul]
          ring
        · rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hB,
            Finsupp.single_eq_of_ne hB2]
          by_cases h1 : IsDominant b θ (B.1 * simpleRefl b θ s)
          · rw [dif_pos h1]
            have h2 : (⟨B.1 * simpleRefl b θ s, h1⟩ : DomAlcove b θ) ≠ x := fun h => by
              apply hB2
              apply Subtype.ext
              change B.1 = x.1 * simpleRefl b θ s
              rw [← h, mul_refl_refl]
            rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne hB, smul_eq_mul]; ring
          · rw [dif_neg h1, smul_eq_mul]; ring
    · rw [dif_neg hx]
      have hB : B.1 * simpleRefl b θ s ≠ x.1 := fun h => hx (by
        rw [← h, mul_refl_refl]; exact B.2)
      rw [smul_zero, Finsupp.zero_apply]
      by_cases h1 : IsDominant b θ (B.1 * simpleRefl b θ s)
      · rw [dif_pos h1]
        have h2 : (⟨B.1 * simpleRefl b θ s, h1⟩ : DomAlcove b θ) ≠ x := fun h =>
          hB (congrArg Subtype.val h)
        have h3 : B ≠ x := fun h => hx (by rw [← h]; exact h1)
        rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]; ring
      · rw [dif_neg h1]

/-- `d` is a direction in which all hyperplanes between `A₀` and `y(A₀)` are crossed -/
def Compat (p0 : N) (d : N) (y : affineWeyl b θ) : Prop :=
  ∀ i k, AP b i k → P.root' i (y.1 p0) + (k : ℝ) < 0 → P.root' i d < 0

lemma compat_step (hθ : IsHighestRoot b θ) {p0 : N} (hp0 : p0 ∈ fundAlcove b) {d : N}
    {y : affineWeyl b θ} {s : Option b.support} (hup : IsUp b θ y s)
    (h : Compat b p0 d (y * simpleRefl b θ s)) : Compat b p0 d y := by
  intro i k hA h1
  refine h i k hA ?_
  by_contra h2
  push Not at h2
  obtain ⟨i1, k1, hi⟩ := img_exists b θ y⁻¹ i k
  have hval : ∀ p, P.root' i (y.1 p) + (k : ℝ) = P.root' i1 p + (k1 : ℝ) := hi.val
  have h3 : ¬ AP b i1 k1 := by
    rw [AP_iff b hp0, ← hval]; linarith
  have h4 := flip_eq b hθ s ((AP_neg b i1 k1).2 h3) (by
    rw [AP_iff b hp0, ← root'_affRefl, root'_neg]
    have h5 := hval (wallRefl b θ s p0)
    have h6 : P.root' i ((y * simpleRefl b θ s).1 p0) = P.root' i (y.1 (wallRefl b θ s p0)) := rfl
    rw [h6, h5] at h2
    unfold wallRefl at h2
    push_cast; linarith)
  have h5 := hup p0 hp0
  unfold wallFn at h5
  rw [← h4, root'_neg] at h5
  have h6 := hval (y.1⁻¹ p0)
  rw [aff_apply_inv] at h6
  have := AP_pos b hA hp0
  push_cast at h5; linarith

open Classical in
lemma dual_bound (hθ : IsHighestRoot b θ) {p0 : N} (hp0 : p0 ∈ fundAlcove b)
    {δ : Antispherical b θ →+ Antispherical b θ} (hδ : IsDuality b θ δ) (d : N) :
    ∀ (n : ℕ) (y : DomAlcove b θ), len b y.1 = n → Compat b p0 d y.1 → ∀ B : DomAlcove b θ,
      DegLE ((Pot b d : ℤ) - Pot b (B.1.1.linear (y.1.1⁻¹.linear d))) (δ (Finsupp.single y 1) B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hc B
  by_cases hy : y.1 = 1
  · have hy' : y = baseAlcove b θ := Subtype.ext hy
    rw [hy', hδ.map_base]
    by_cases hB : B = baseAlcove b θ
    · rw [hB, Finsupp.single_eq_same]
      refine ⟨1, ?_⟩
      have : (baseAlcove b θ).1.1.linear ((baseAlcove b θ).1.1⁻¹.linear d) = d :=
        lin_apply_inv _ d
      rw [this]; simp
    · rw [Finsupp.single_eq_of_ne hB]; exact DegLE.zero _
  · obtain ⟨y', s, hys, hdom, hup, hlen⟩ := descent b hθ y.2 hy
    have hc' : Compat b p0 d y' := compat_step b hθ hp0 hup (hys ▸ hc)
    have ih' := ih _ (hn ▸ hlen) ⟨y', hdom⟩ rfl hc'
    set r := δ (Finsupp.single ⟨y', hdom⟩ 1) with hr
    have hds : IsDominant b θ (y' * simpleRefl b θ s) := hys ▸ y.2
    have hy2 : y = ⟨y' * simpleRefl b θ s, hds⟩ := Subtype.ext hys
    have h1 : δ (Finsupp.single y 1) = mulC b θ s r - (T (-1) : ℤ[T;T⁻¹]) • r := by
      have h2 := mulC_single b s ⟨y', hdom⟩ 1
      rw [dif_pos hds, if_pos hup, one_smul, ← hy2] at h2
      have h3 : (Finsupp.single (⟨y', hdom⟩ : DomAlcove b θ) (T 1) : Antispherical b θ) =
          (T 1 : ℤ[T;T⁻¹]) • Finsupp.single ⟨y', hdom⟩ 1 := by simp
      rw [hr, ← hδ.map_mulC, h2, map_add, h3, hδ.map_smul, invert_T]; abel
    rw [h1, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, mulC_apply b hθ]
    obtain ⟨γ, k, hγ⟩ := img_exists b θ y' (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
    obtain ⟨β, m, hβ⟩ := img_exists b θ B.1 (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
    set u := y'.1⁻¹.linear d with hu
    have hγd : P.root' γ d < 0 := by
      refine hc γ k ((isUp_iff b hθ hγ).1 hup) ?_
      rw [hys, ← hγ.val]
      have h2 : y'.1⁻¹ ((y' * simpleRefl b θ s).1 p0) = wallRefl b θ s p0 := aff_inv_apply y'.1 _
      have h3 := wallFn_refl b (θ := θ) s p0
      unfold wallFn at h3
      rw [h2, h3]
      have := AP_pos b (AP_simple b hθ s) hp0
      linarith
    have hau : P.root' (simpleAffineRoot b θ s).1 u < 0 := by
      rw [← hγ.lin, hu, lin_apply_inv]; exact hγd
    have hβu : P.root' β (B.1.1.linear u) < 0 := by rw [hβ.lin]; exact hau
    have he : B.1.1.linear (y.1.1⁻¹.linear d) = P.coreflection β (B.1.1.linear u) := by
      have h2 : y.1.1⁻¹.linear d = P.coreflection (simpleAffineRoot b θ s).1 u := by
        rw [hys]
        change (y'.1 * wallRefl b θ s)⁻¹.linear d = _
        rw [mul_inv_rev, wallRefl_inv]; rfl
      rw [h2, P.coreflection_apply, P.coreflection_apply, map_sub, map_smul, hβ.lin, hβ.cor]
    rw [he]
    have hB := ih' B
    split_ifs with h h2
    · have h3 := ih' ⟨B.1 * simpleRefl b θ s, h⟩
      have h4 : (B.1 * simpleRefl b θ s).1.linear u = P.coreflection β (B.1.1.linear u) := by
        change B.1.1.linear (P.coreflection (simpleAffineRoot b θ s).1 u) = _
        rw [P.coreflection_apply, P.coreflection_apply, map_sub, map_smul, hβ.lin, hβ.cor]
      change DegLE ((Pot b d : ℤ) - Pot b ((B.1 * simpleRefl b θ s).1.linear u)) _ at h3
      rw [h4] at h3
      have h5 := pot_lt b (up_neg b hθ hβ h h2) hβu
      have h6 : DegLE ((Pot b d : ℤ) - Pot b (P.coreflection β (B.1.1.linear u))) (T 1 * r B) :=
        (hB.T_mul 1).mono (by omega)
      have h7 : DegLE ((Pot b d : ℤ) - Pot b (P.coreflection β (B.1.1.linear u))) (T (-1) * r B) :=
        (hB.T_mul (-1)).mono (by omega)
      have := (h3.add h6).add h7.neg
      rwa [← sub_eq_add_neg] at this
    · have h3 := ih' ⟨B.1 * simpleRefl b θ s, h⟩
      have h4 : (B.1 * simpleRefl b θ s).1.linear u = P.coreflection β (B.1.1.linear u) := by
        change B.1.1.linear (P.coreflection (simpleAffineRoot b θ s).1 u) = _
        rw [P.coreflection_apply, P.coreflection_apply, map_sub, map_smul, hβ.lin, hβ.cor]
      change DegLE ((Pot b d : ℤ) - Pot b ((B.1 * simpleRefl b θ s).1.linear u)) _ at h3
      rw [h4] at h3
      rw [add_sub_cancel_right]; exact h3
    · obtain ⟨j, hj, h2⟩ := not_dom b hθ B.2 h
      have h3 : P.coreflection β (B.1.1.linear u) = P.coreflection j (B.1.1.linear u) := by
        rw [P.coreflection_apply, P.coreflection_apply, hβ.lin, h2.lin, hβ.cor, h2.cor]
      have h4 := pot_simple b hj (B.1.1.linear u)
      rw [h3, zero_sub]
      exact ((hB.T_mul (-1)).mono (by omega)).neg

theorem degree_bound (hθ : IsHighestRoot b θ)
    {δ : Antispherical b θ →+ Antispherical b θ} (hδ : IsDuality b θ δ) {A : DomAlcove b θ}
    {m : Antispherical b θ} (hm : IsKLElement b θ δ A m) (B : DomAlcove b θ) :
    ∃ q : ℤ[X], m B = toLaurent q ∧ q.natDegree ≤ Nat.card {i // b.IsPos i} := by
  have hpol : ∀ y, ∃ q : ℤ[X], m y = toLaurent q := by
    intro y
    by_cases hy : y = A
    · exact ⟨1, by rw [hy, hm.coeff_self]; simp⟩
    · obtain ⟨q, hq⟩ := hm.coeff_ne y hy; exact ⟨_, hq⟩
  obtain ⟨q, hq⟩ := hpol B
  refine ⟨q, hq, DegLE.natDegree ?_⟩
  rw [← hq]
  obtain ⟨p0, hp0⟩ := exists_fund b hθ
  have h1 : m = ∑ y ∈ m.support, m y • (Finsupp.single y 1 : Antispherical b θ) := by
    conv_lhs => rw [← Finsupp.sum_single m]
    simp [Finsupp.sum]
  have h2 : m B = ∑ y ∈ m.support, invert (m y) * δ (Finsupp.single y 1) B := by
    conv_lhs => rw [← hm.self_dual, h1]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hδ.map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [h2]
  refine DegLE.sum _ fun y _ => ?_
  obtain ⟨q', hq'⟩ := hpol y
  rw [hq']
  refine DegLE.inv_mul q' ?_
  have h3 := dual_bound b hθ hp0 hδ (y.1.1 p0 - p0) _ y rfl (by
    intro i k hA h
    have := AP_pos b hA hp0
    rw [map_sub]; linarith) B
  refine h3.mono ?_
  have := pot_le b (y.1.1 p0 - p0)
  omega

end module

section lengths
variable (b : P.Base) {θ : ι} [P.IsCrystallographic] [Finite ι] [P.IsReduced] [P.IsRootSystem]

lemma isUp_iff_p0 (hθ : IsHighestRoot b θ) {p0 : N} (hp0 : p0 ∈ fundAlcove b) (x : affineWeyl b θ)
    (s : Option b.support) : IsUp b θ x s ↔ 0 < wallFn b θ s (x.1⁻¹ p0) := by
  obtain ⟨i, k, hi⟩ := img_exists b θ x (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
  rw [isUp_iff b hθ hi, AP_iff b hp0, ← hi.val]; rfl

lemma wallFn_ne (hθ : IsHighestRoot b θ) {p0 : N} (hp0 : p0 ∈ fundAlcove b) (x : affineWeyl b θ)
    (s : Option b.support) : wallFn b θ s (x.1⁻¹ p0) ≠ 0 := by
  obtain ⟨i, k, hi⟩ := img_exists b θ x (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
  unfold wallFn
  rw [hi.val]
  by_cases h : AP b i k
  · exact (AP_pos b h hp0).ne'
  · exact (AP_lt b h hp0).ne

lemma up_mul (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support) :
    IsUp b θ (x * simpleRefl b θ s) s ↔ ¬ IsUp b θ x s := by
  obtain ⟨p0, hp0⟩ := exists_fund b hθ
  rw [isUp_iff_p0 b hθ hp0, isUp_iff_p0 b hθ hp0]
  have h5 : (x * simpleRefl b θ s).1⁻¹ p0 = wallRefl b θ s (x.1⁻¹ p0) := by
    change (x.1 * wallRefl b θ s)⁻¹ p0 = _
    rw [mul_inv_rev, wallRefl_inv]; rfl
  rw [h5, wallFn_refl]
  have := wallFn_ne b hθ hp0 x s
  constructor
  · intro h h'; linarith
  · intro h; push Not at h
    have := lt_of_le_of_ne h this
    linarith

lemma len_mul_le (x : affineWeyl b θ) (s : Option b.support) :
    len b (x * simpleRefl b θ s) ≤ len b x + 1 := by
  obtain ⟨l, hl, hlx⟩ := len_spec b x
  have := len_le b (x := x * simpleRefl b θ s) (l := l ++ [s]) (by
    rw [W_append, hlx]; simp [W, simpleRefl])
  simpa [hl] using this

lemma len_inv (x : affineWeyl b θ) : len b x⁻¹ = len b x := by
  have key : ∀ y : affineWeyl b θ, len b y⁻¹ ≤ len b y := by
    intro y
    obtain ⟨l, hl, hlx⟩ := len_spec b y
    have := len_le b (x := y⁻¹) (l := l.reverse) (by rw [W_reverse, hlx]; rfl)
    simpa [hl] using this
  refine le_antisymm (key x) ?_
  have := key x⁻¹
  rwa [inv_inv] at this

lemma len_down (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support)
    (h : ¬ IsUp b θ x s) : len b (x * simpleRefl b θ s) < len b x := by
  obtain ⟨l, hl, hlx⟩ := len_spec b x
  obtain ⟨i, k, hi⟩ := img_exists b θ x (simpleAffineRoot b θ s).1 (simpleAffineRoot b θ s).2
  rw [isUp_iff b hθ hi] at h
  rw [← hlx] at hi
  obtain ⟨l', h1, h2⟩ := exchange b hθ s l i k hi h
  rw [← hl]
  refine lt_of_le_of_lt (len_le b (l := l') ?_) h1
  rw [← h2, hlx]; rfl

lemma len_up (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support)
    (h : IsUp b θ x s) : len b (x * simpleRefl b θ s) = len b x + 1 := by
  have h1 : ¬ IsUp b θ (x * simpleRefl b θ s) s := by rw [up_mul b hθ]; exact not_not.2 h
  have h2 := len_down b hθ _ s h1
  rw [mul_refl_refl] at h2
  have := len_mul_le b x s
  omega

lemma up_iff_len (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support) :
    IsUp b θ x s ↔ len b x < len b (x * simpleRefl b θ s) := by
  constructor
  · intro h; rw [len_up b hθ x s h]; omega
  · intro h; by_contra h'; have := len_down b hθ x s h'; omega

lemma simpleRefl_inv (s : Option b.support) : (simpleRefl b θ s)⁻¹ = simpleRefl b θ s :=
  inv_eq_of_mul_eq_one_left (simpleRefl_mul_self b s)

lemma up_inv_iff_len (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) (s : Option b.support) :
    IsUp b θ x⁻¹ s ↔ len b x < len b (simpleRefl b θ s * x) := by
  rw [up_iff_len b hθ, len_inv, ← len_inv b (x⁻¹ * simpleRefl b θ s), mul_inv_rev, inv_inv,
    simpleRefl_inv]

lemma len_one : len b (1 : affineWeyl b θ) = 0 := by
  have := len_le b (x := (1 : affineWeyl b θ)) (l := []) (by simp [W])
  simpa using this

lemma up_one (hθ : IsHighestRoot b θ) (s : Option b.support) : IsUp b θ 1 s := by
  rw [up_iff_len b hθ, len_one]
  by_contra h
  obtain ⟨l, hl, hlx⟩ := len_spec b (1 * simpleRefl b θ s)
  have : l = [] := by rw [← List.length_eq_zero_iff]; omega
  subst this
  exact simpleRefl_ne b hθ 1 s (Subtype.ext hlx.symm)

lemma descent' (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} (h1 : x ≠ 1) :
    ∃ (y : affineWeyl b θ) (s : Option b.support), x = y * simpleRefl b θ s ∧
      IsUp b θ y s ∧ len b y < len b x := by
  obtain ⟨l, hl, hlx⟩ := len_spec b x
  rcases List.eq_nil_or_concat l with rfl | ⟨l', s, rfl⟩
  · exact absurd (Subtype.ext hlx.symm) h1
  have hy' : W b θ l' = (x * simpleRefl b θ s).1 := by
    change _ = x.1 * wallRefl b θ s
    rw [← hlx, List.concat_eq_append, W_append]
    simp [W, mul_assoc, wallRefl_mul_self]
  have hlen : len b (x * simpleRefl b θ s) < len b x := by
    refine lt_of_le_of_lt (len_le b hy') ?_
    rw [← hl]; simp
  refine ⟨x * simpleRefl b θ s, s, (mul_refl_refl b x s).symm, ?_, hlen⟩
  rw [up_iff_len b hθ, mul_refl_refl]; exact hlen

lemma up_down_conj (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s t : Option b.support}
    (h : IsUp b θ x t) (h' : ¬ IsUp b θ (simpleRefl b θ s * x) t) :
    simpleRefl b θ s * x = x * simpleRefl b θ t := by
  obtain ⟨i, k, hi⟩ := img_exists b θ x (simpleAffineRoot b θ t).1 (simpleAffineRoot b θ t).2
  have h2 := img_step b θ hi s
  have h3 := flip_eq b hθ s ((isUp_iff b hθ hi).1 h) (by
    rw [← isUp_iff b hθ (x := simpleRefl b θ s * x) h2]; exact h')
  exact Subtype.ext (conj_eq b hi h3).symm

lemma up_eq_of_ne (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s t : Option b.support}
    (hne : simpleRefl b θ s * x ≠ x * simpleRefl b θ t) :
    IsUp b θ (simpleRefl b θ s * x) t ↔ IsUp b θ x t := by
  constructor
  · intro h
    by_contra h'
    have h2 := up_down_conj b hθ (s := s) h (by
      rw [← mul_assoc, simpleRefl_mul_self, one_mul]; exact h')
    apply hne
    rw [← mul_assoc, simpleRefl_mul_self, one_mul] at h2
    conv_rhs => rw [h2]
    rw [mul_refl_refl]
  · intro h
    by_contra h'
    exact hne (up_down_conj b hθ h h')

end lengths

section hecke
variable (b : P.Base) {θ : ι} [P.IsCrystallographic] [Finite ι] [P.IsReduced] [P.IsRootSystem]

/-- `v⁻¹ - v` -/
noncomputable def qq : ℤ[T;T⁻¹] := T (-1) - T 1

variable (θ) in
/-- regular module of the Hecke algebra -/
abbrev Hk : Type := affineWeyl b θ →₀ ℤ[T;T⁻¹]

open Classical in
variable (θ) in
/-- right multiplication by `H_s` -/
noncomputable def rho (s : Option b.support) : Hk b θ →ₗ[ℤ[T;T⁻¹]] Hk b θ :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun x : affineWeyl b θ =>
    (Finsupp.single (x * simpleRefl b θ s) 1 +
      Finsupp.single x (if IsUp b θ x s then 0 else qq) : Hk b θ)

open Classical in
variable (θ) in
/-- left multiplication by `H_s` -/
noncomputable def lam (s : Option b.support) : Hk b θ →ₗ[ℤ[T;T⁻¹]] Hk b θ :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun x : affineWeyl b θ =>
    (Finsupp.single (simpleRefl b θ s * x) 1 +
      Finsupp.single x (if IsUp b θ x⁻¹ s then 0 else qq) : Hk b θ)

/-- basis vector -/
noncomputable def ee (x : affineWeyl b θ) : Hk b θ := Finsupp.single x 1

open Classical in
lemma rho_ee (s : Option b.support) (x : affineWeyl b θ) :
    rho b θ s (ee b x) = ee b (x * simpleRefl b θ s) +
      (if IsUp b θ x s then 0 else qq : ℤ[T;T⁻¹]) • ee b x := by
  rw [rho, ee, Finsupp.linearCombination_single, one_smul, ee, Finsupp.smul_single_one]

open Classical in
lemma lam_ee (s : Option b.support) (x : affineWeyl b θ) :
    lam b θ s (ee b x) = ee b (simpleRefl b θ s * x) +
      (if IsUp b θ x⁻¹ s then 0 else qq : ℤ[T;T⁻¹]) • ee b x := by
  rw [lam, ee, Finsupp.linearCombination_single, one_smul, ee, Finsupp.smul_single_one]

lemma rho_up {s : Option b.support} {x : affineWeyl b θ} (h : IsUp b θ x s) :
    rho b θ s (ee b x) = ee b (x * simpleRefl b θ s) := by
  rw [rho_ee, if_pos h, zero_smul, add_zero]

lemma lam_up {s : Option b.support} {x : affineWeyl b θ} (h : IsUp b θ x⁻¹ s) :
    lam b θ s (ee b x) = ee b (simpleRefl b θ s * x) := by
  rw [lam_ee, if_pos h, zero_smul, add_zero]

lemma ext_ee {V : Type} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] {f g : Hk b θ →ₗ[ℤ[T;T⁻¹]] V}
    (h : ∀ x, f (ee b x) = g (ee b x)) (m : Hk b θ) : f m = g m := by
  have : f = g := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    exact h x
  rw [this]

open Classical in
lemma lam_rho (hθ : IsHighestRoot b θ) (s t : Option b.support) (m : Hk b θ) :
    lam b θ s (rho b θ t m) = rho b θ t (lam b θ s m) := by
  refine ext_ee b (f := lam b θ s ∘ₗ rho b θ t) (g := rho b θ t ∘ₗ lam b θ s) (fun x => ?_) m
  change lam b θ s (rho b θ t (ee b x)) = rho b θ t (lam b θ s (ee b x))
  rw [rho_ee, lam_ee, map_add, map_add, map_smul, map_smul, rho_ee, lam_ee, lam_ee, rho_ee,
    mul_assoc]
  by_cases hne : simpleRefl b θ s * x = x * simpleRefl b θ t
  · have h1 : IsUp b θ (simpleRefl b θ s * x) t ↔ ¬ IsUp b θ x t := by rw [hne, up_mul b hθ]
    have h2 : IsUp b θ (x * simpleRefl b θ t)⁻¹ s ↔ ¬ IsUp b θ x⁻¹ s := by
      rw [← hne, mul_inv_rev, simpleRefl_inv, up_mul b hθ]
    have h3 : IsUp b θ x⁻¹ s ↔ IsUp b θ x t := by
      rw [up_inv_iff_len b hθ, up_iff_len b hθ, hne]
    by_cases h : IsUp b θ x t
    · have h3' := h3.2 h
      rw [if_pos h, if_pos h3', if_neg (fun h' => h1.1 h' h), if_neg (fun h' => h2.1 h' h3'), hne]
    · have h3' : ¬ IsUp b θ x⁻¹ s := fun h' => h (h3.1 h')
      rw [if_neg h, if_neg h3', if_pos (h1.2 h), if_pos (h2.2 h3'), hne]
  · have h1 := up_eq_of_ne b hθ hne
    have h2 : IsUp b θ (x * simpleRefl b θ t)⁻¹ s ↔ IsUp b θ x⁻¹ s := by
      rw [mul_inv_rev, simpleRefl_inv]
      refine up_eq_of_ne b hθ fun h => hne ?_
      have := congrArg (fun z => z⁻¹) h
      simp only [mul_inv_rev, simpleRefl_inv, inv_inv] at this
      exact this.symm
    have e1 : (if IsUp b θ (simpleRefl b θ s * x) t then 0 else qq : ℤ[T;T⁻¹]) =
      if IsUp b θ x t then 0 else qq := if_congr h1 rfl rfl
    have e2 : (if IsUp b θ (x * simpleRefl b θ t)⁻¹ s then 0 else qq : ℤ[T;T⁻¹]) =
      if IsUp b θ x⁻¹ s then 0 else qq := if_congr h2 rfl rfl
    rw [e1, e2]
    module

lemma rho_sq (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    rho b θ s (rho b θ s m) = m + qq • rho b θ s m := by
  refine ext_ee b (f := rho b θ s ∘ₗ rho b θ s) (g := LinearMap.id + qq • rho b θ s) (fun x => ?_) m
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
  by_cases h : IsUp b θ x s
  · have h1 : ¬ IsUp b θ (x * simpleRefl b θ s) s := by rw [up_mul b hθ]; exact not_not.2 h
    rw [rho_up b h, rho_ee, if_neg h1, mul_refl_refl]
  · have h1 : IsUp b θ (x * simpleRefl b θ s) s := by rw [up_mul b hθ]; exact h
    conv_lhs => rw [rho_ee, if_neg h, map_add, map_smul, rho_up b h1, mul_refl_refl]

/-- `H_s` acting on the right as an automorphism -/
noncomputable def rhoE (hθ : IsHighestRoot b θ) (s : Option b.support) :
    Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ :=
  LinearEquiv.ofLinearMap (rho b θ s) (rho b θ s - qq • LinearMap.id)
    (LinearMap.ext fun m => by
      change rho b θ s (rho b θ s m - qq • m) = m
      rw [map_sub, map_smul, rho_sq b hθ]; abel)
    (LinearMap.ext fun m => by
      change rho b θ s (rho b θ s m) - qq • rho b θ s m = m
      rw [rho_sq b hθ]; abel)

lemma rhoE_apply (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    rhoE b hθ s m = rho b θ s m := rfl

lemma rhoE_inv (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    (rhoE b hθ s)⁻¹ m = rho b θ s m - qq • m := rfl

/-- the group generated by the right multiplications -/
noncomputable def RR (hθ : IsHighestRoot b θ) : Subgroup (Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ) :=
  Subgroup.closure (Set.range (rhoE b hθ))

lemma RR_gen (hθ : IsHighestRoot b θ) (s : Option b.support) : rhoE b hθ s ∈ RR b hθ :=
  Subgroup.subset_closure ⟨s, rfl⟩

lemma RR_lam (hθ : IsHighestRoot b θ) {Q : Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ} (hQ : Q ∈ RR b hθ)
    (s : Option b.support) : ∀ m, Q (lam b θ s m) = lam b θ s (Q m) := by
  unfold RR at hQ
  induction hQ using Subgroup.closure_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; intro m; exact (lam_rho b hθ s t m).symm
  | one => intro m; rfl
  | mul x y _ _ h1 h2 => intro m; rw [LinearEquiv.mul_apply, h2, h1]; rfl
  | inv x _ h =>
    intro m
    have h1 := h (x⁻¹ m)
    have h2 : x (x⁻¹ m) = m := x.apply_symm_apply m
    rw [h2] at h1
    rw [← h1]; exact x.symm_apply_apply _

lemma left_induct (hθ : IsHighestRoot b θ) {C : affineWeyl b θ → Prop} (h1 : C 1)
    (h : ∀ s y, IsUp b θ y⁻¹ s → C y → C (simpleRefl b θ s * y)) (x : affineWeyl b θ) : C x := by
  induction hn : len b x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx : x = 1
  · rw [hx]; exact h1
  · obtain ⟨y, s, h2, h3, h4⟩ := descent' b hθ (x := x⁻¹) (by simpa using hx)
    have h5 : x = simpleRefl b θ s * y⁻¹ := by
      rw [← inv_inv x, h2, mul_inv_rev, simpleRefl_inv]
    rw [h5]
    refine h s _ (by rwa [inv_inv]) (ih (len b y⁻¹) ?_ _ rfl)
    rw [len_inv] at h4 ⊢; omega

lemma right_induct (hθ : IsHighestRoot b θ) {C : affineWeyl b θ → Prop} (h1 : C 1)
    (h : ∀ s y, IsUp b θ y s → C y → C (y * simpleRefl b θ s)) (x : affineWeyl b θ) : C x := by
  induction hn : len b x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx : x = 1
  · rw [hx]; exact h1
  · obtain ⟨y, s, h2, h3, h4⟩ := descent' b hθ hx
    rw [h2]
    exact h s _ h3 (ih (len b y) (by omega) _ rfl)

lemma RR_det (hθ : IsHighestRoot b θ) {Q Q' : Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ} (hQ : Q ∈ RR b hθ)
    (hQ' : Q' ∈ RR b hθ) (h : Q (ee b 1) = Q' (ee b 1)) : Q = Q' := by
  refine LinearEquiv.ext fun m => ?_
  refine ext_ee b (f := Q.toLinearMap) (g := Q'.toLinearMap) (fun x => ?_) m
  change Q (ee b x) = Q' (ee b x)
  refine left_induct b hθ (C := fun x => Q (ee b x) = Q' (ee b x)) h (fun s y hy ih => ?_) x
  rw [← lam_up b hy, RR_lam b hθ hQ, RR_lam b hθ hQ', ih]

lemma exists_RR (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) :
    ∃ Q ∈ RR b hθ, Q (ee b 1) = ee b x := by
  refine right_induct b hθ (C := fun x => ∃ Q ∈ RR b hθ, Q (ee b 1) = ee b x)
    ⟨1, one_mem _, rfl⟩ (fun s y hy ⟨Q, hQ, h⟩ => ?_) x
  refine ⟨rhoE b hθ s * Q, mul_mem (RR_gen b hθ s) hQ, ?_⟩
  rw [LinearEquiv.mul_apply, h, rhoE_apply, rho_up b hy]

/-- right multiplication by `H_x` -/
noncomputable def Rt (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) :
    Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ := (exists_RR b hθ x).choose

lemma Rt_mem (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) : Rt b hθ x ∈ RR b hθ :=
  (exists_RR b hθ x).choose_spec.1

lemma Rt_one (hθ : IsHighestRoot b θ) (x : affineWeyl b θ) : Rt b hθ x (ee b 1) = ee b x :=
  (exists_RR b hθ x).choose_spec.2

lemma Rt_1 (hθ : IsHighestRoot b θ) : Rt b hθ 1 = 1 :=
  RR_det b hθ (Rt_mem b hθ 1) (one_mem _) (Rt_one b hθ 1)

lemma Rt_up (hθ : IsHighestRoot b θ) {s : Option b.support} {x : affineWeyl b θ}
    (h : IsUp b θ x s) : Rt b hθ (x * simpleRefl b θ s) = rhoE b hθ s * Rt b hθ x := by
  refine RR_det b hθ (Rt_mem b hθ _) (mul_mem (RR_gen b hθ s) (Rt_mem b hθ x)) ?_
  rw [Rt_one, LinearEquiv.mul_apply, Rt_one, rhoE_apply, rho_up b h]

lemma lam_one (hθ : IsHighestRoot b θ) (s : Option b.support) :
    lam b θ s (ee b 1) = rho b θ s (ee b 1) := by
  rw [rho_up b (up_one b hθ s), lam_up b (by rw [inv_one]; exact up_one b hθ s), one_mul, mul_one]

lemma Rt_left (hθ : IsHighestRoot b θ) {s : Option b.support} {x : affineWeyl b θ}
    (h : IsUp b θ x⁻¹ s) : Rt b hθ (simpleRefl b θ s * x) = Rt b hθ x * rhoE b hθ s := by
  refine RR_det b hθ (Rt_mem b hθ _) (mul_mem (Rt_mem b hθ x) (RR_gen b hθ s)) ?_
  rw [Rt_one, LinearEquiv.mul_apply, rhoE_apply, ← lam_one b hθ, RR_lam b hθ (Rt_mem b hθ x),
    Rt_one, lam_up b h]

/-- semilinear extension -/
noncomputable def sl {α V : Type} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] (g : α → V) :
    (α →₀ ℤ[T;T⁻¹]) →+ V :=
  Finsupp.liftAddHom fun y =>
    ((LinearMap.toSpanSingleton ℤ[T;T⁻¹] V (g y)).toAddMonoidHom.comp
      (invert (R := ℤ)).toRingEquiv.toAddEquiv.toAddMonoidHom)

lemma sl_single {α V : Type} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] (g : α → V) (y : α)
    (c : ℤ[T;T⁻¹]) : sl g (Finsupp.single y c) = invert c • g y := by
  rw [sl, Finsupp.liftAddHom_apply_single]; rfl

lemma sl_smul {α V : Type} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] (g : α → V) (f : ℤ[T;T⁻¹])
    (m : α →₀ ℤ[T;T⁻¹]) : sl g (f • m) = invert f • sl g m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single x c => rw [Finsupp.smul_single, sl_single, sl_single, smul_eq_mul, map_mul, mul_smul]

/-- the bar involution on the regular module -/
noncomputable def bar (hθ : IsHighestRoot b θ) : Hk b θ →+ Hk b θ :=
  sl fun y => (Rt b hθ y⁻¹)⁻¹ (ee b 1)

lemma bar_ee (hθ : IsHighestRoot b θ) (y : affineWeyl b θ) :
    bar b hθ (ee b y) = (Rt b hθ y⁻¹)⁻¹ (ee b 1) := by
  have := sl_single (fun y => (Rt b hθ y⁻¹)⁻¹ (ee b 1)) y 1
  rw [map_one, one_smul] at this
  exact this

lemma bar_smul (hθ : IsHighestRoot b θ) (f : ℤ[T;T⁻¹]) (m : Hk b θ) :
    bar b hθ (f • m) = invert f • bar b hθ m := sl_smul _ _ _

lemma invert_qq : invert (qq) = - qq := by simp [qq]

lemma add_ext_ee {V : Type} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] {f g : Hk b θ →+ V}
    (hf : ∀ (c : ℤ[T;T⁻¹]) m, f (c • m) = invert c • f m)
    (hg : ∀ (c : ℤ[T;T⁻¹]) m, g (c • m) = invert c • g m)
    (h : ∀ x, f (ee b x) = g (ee b x)) (m : Hk b θ) : f m = g m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x c =>
    have : (Finsupp.single x c : Hk b θ) = c • ee b x := by simp [ee]
    rw [this, hf, hg, h]

lemma bar_rho_up (hθ : IsHighestRoot b θ) {s : Option b.support} {y : affineWeyl b θ}
    (h : IsUp b θ y s) : bar b hθ (ee b (y * simpleRefl b θ s)) =
      (rhoE b hθ s)⁻¹ (bar b hθ (ee b y)) := by
  rw [bar_ee, bar_ee, mul_inv_rev, simpleRefl_inv, Rt_left b hθ (by rwa [inv_inv]), mul_inv_rev]
  rfl

lemma bar_rho (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    bar b hθ (rho b θ s m) = rho b θ s (bar b hθ m) - qq • bar b hθ m := by
  refine add_ext_ee b (f := (bar b hθ).comp (rho b θ s).toAddMonoidHom)
    (g := ((rho b θ s - qq • LinearMap.id).toAddMonoidHom).comp (bar b hθ)) ?_ ?_ (fun y => ?_) m
  · intro c m; simp [bar_smul]
  · intro c m; simp [bar_smul, smul_sub, smul_smul, mul_comm]
  change bar b hθ (rho b θ s (ee b y)) = (rhoE b hθ s)⁻¹ (bar b hθ (ee b y))
  by_cases h : IsUp b θ y s
  · rw [rho_up b h, bar_rho_up b hθ h]
  · have h1 : IsUp b θ (y * simpleRefl b θ s) s := by rw [up_mul b hθ]; exact h
    have h2 := bar_rho_up b hθ h1
    rw [mul_refl_refl] at h2
    rw [rho_ee, if_neg h, map_add, bar_smul, invert_qq, h2]
    generalize bar b hθ (ee b (y * simpleRefl b θ s)) = X
    rw [rhoE_inv, rhoE_inv, map_sub, map_smul, rho_sq b hθ]
    module

lemma bar_lam (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    bar b hθ (lam b θ s m) = lam b θ s (bar b hθ m) - qq • bar b hθ m := by
  refine add_ext_ee b (f := (bar b hθ).comp (lam b θ s).toAddMonoidHom)
    (g := ((lam b θ s - qq • LinearMap.id).toAddMonoidHom).comp (bar b hθ)) ?_ ?_ (fun y => ?_) m
  · intro c m; simp [bar_smul]
  · intro c m; simp [bar_smul, smul_sub, smul_smul, mul_comm]
  change bar b hθ (lam b θ s (ee b y)) = lam b θ s (bar b hθ (ee b y)) - qq • bar b hθ (ee b y)
  refine right_induct b hθ (C := fun y => bar b hθ (lam b θ s (ee b y)) =
    lam b θ s (bar b hθ (ee b y)) - qq • bar b hθ (ee b y)) ?_ (fun t y hy ih => ?_) y
  · have h1 : bar b hθ (ee b 1) = ee b 1 := by
      rw [bar_ee, inv_one, Rt_1]; rfl
    rw [lam_one b hθ, bar_rho, h1, lam_one b hθ]
  · rw [← rho_up b hy, lam_rho b hθ, bar_rho, bar_rho, ih]
    simp only [map_sub, map_smul, lam_rho b hθ, smul_sub]
    abel

end hecke

section dualityExists
variable (b : P.Base) {θ : ι} [P.IsCrystallographic] [Finite ι] [P.IsReduced] [P.IsRootSystem]

lemma finite_fix : {z : affineWeyl b θ | z.1 0 = 0}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun z : affineWeyl b θ => fun i : ι => (img_exists b θ z i 0).choose) (Set.toFinite _) ?_
  intro z hz z' hz' h
  have h1 : ∀ i, z.1.linear (P.coroot i) = z'.1.linear (P.coroot i) := by
    intro i
    obtain ⟨k, hk⟩ := (img_exists b θ z i 0).choose_spec
    obtain ⟨k', hk'⟩ := (img_exists b θ z' i 0).choose_spec
    rw [← hk.cor, ← hk'.cor]
    exact congrArg P.coroot (congrFun h i)
  have h2 : z.1.linear.toLinearMap = z'.1.linear.toLinearMap := by
    refine LinearMap.ext_on_range (v := P.coroot) ?_ h1
    exact RootPairing.IsRootSystem.span_coroot_eq_top
  have key : ∀ w : affineWeyl b θ, w.1 0 = 0 → ∀ p, w.1 p = w.1.linear p := by
    intro w hw p
    have := w.1.map_vadd 0 p
    simpa [hw] using this
  apply Subtype.ext
  ext p
  rw [key z hz, key z' hz']
  exact LinearMap.congr_fun h2 p

open Classical in
variable (θ) in
/-- the sign-type element of the finite Weyl group -/
noncomputable def eW : Hk b θ :=
  Finsupp.ofSupportFinite (fun z : affineWeyl b θ => if z.1 0 = 0 then (-T 1) ^ len b z else 0)
    ((finite_fix b).subset fun z hz => by
      by_contra h
      exact hz (if_neg h))

open Classical in
lemma eW_apply (z : affineWeyl b θ) : eW b θ z = if z.1 0 = 0 then (-T 1) ^ len b z else 0 := rfl

open Classical in
lemma lam_apply (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) (x : affineWeyl b θ) :
    lam b θ s m x = m (simpleRefl b θ s * x) + (if IsUp b θ x⁻¹ s then 0 else qq) * m x := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply, mul_zero, add_zero]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, Finsupp.add_apply]; ring
  | single y c =>
    have h1 : (Finsupp.single y c : Hk b θ) = c • ee b y := by simp [ee]
    have h2 : ∀ z w : affineWeyl b θ, ee b z w = if z = w then 1 else 0 := fun z w =>
      Finsupp.single_apply
    have h3 : (simpleRefl b θ s * y = x) ↔ (y = simpleRefl b θ s * x) := by
      constructor
      · intro h; rw [← h, ← mul_assoc, simpleRefl_mul_self, one_mul]
      · intro h; rw [h, ← mul_assoc, simpleRefl_mul_self, one_mul]
    rw [h1, map_smul, lam_ee]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, h2]
    rw [if_congr h3 rfl rfl]
    by_cases h4 : y = x
    · rw [h4]; ring
    · rw [if_neg h4]; ring

open Classical in
lemma rho_apply (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) (x : affineWeyl b θ) :
    rho b θ s m x = m (x * simpleRefl b θ s) + (if IsUp b θ x s then 0 else qq) * m x := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply, mul_zero, add_zero]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, Finsupp.add_apply]; ring
  | single y c =>
    have h1 : (Finsupp.single y c : Hk b θ) = c • ee b y := by simp [ee]
    have h2 : ∀ z w : affineWeyl b θ, ee b z w = if z = w then 1 else 0 := fun z w =>
      Finsupp.single_apply
    have h3 : (y * simpleRefl b θ s = x) ↔ (y = x * simpleRefl b θ s) := by
      constructor
      · intro h; rw [← h, mul_refl_refl]
      · intro h; rw [h, mul_refl_refl]
    rw [h1, map_smul, rho_ee]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, h2]
    rw [if_congr h3 rfl rfl]
    by_cases h4 : y = x
    · rw [h4]; ring
    · rw [if_neg h4]; ring

/-- elements on which the finite part acts by the sign-type character -/
def IsAnn (h : Hk b θ) : Prop := ∀ j : b.support, lam b θ (some j) h = -((T 1 : ℤ[T;T⁻¹]) • h)

lemma simple_fix0 (j : b.support) (z : affineWeyl b θ) :
    (simpleRefl b θ (some j) * z).1 0 = 0 ↔ z.1 0 = 0 := by
  have h1 : (simpleRefl b θ (some j)).1 0 = 0 := by
    change affRefl P (j : ι) 0 0 = 0
    rw [affRefl_apply]; simp
  change (simpleRefl b θ (some j)).1 (z.1 0) = 0 ↔ _
  constructor
  · intro h; exact (simpleRefl b θ (some j)).1.injective (h.trans h1.symm)
  · intro h; rw [h, h1]

lemma TT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp

lemma eW_ann (hθ : IsHighestRoot b θ) : IsAnn b (eW b θ) := by
  classical
  intro j
  ext1 z
  rw [lam_apply b hθ, Finsupp.neg_apply, Finsupp.smul_apply, eW_apply, eW_apply, smul_eq_mul]
  by_cases h0 : z.1 0 = 0
  · rw [if_pos h0, if_pos ((simple_fix0 b j z).2 h0)]
    have h1 := up_inv_iff_len b hθ z (some j)
    have h2 : len b (simpleRefl b θ (some j) * z) = len b (z⁻¹ * simpleRefl b θ (some j)) := by
      rw [← len_inv, mul_inv_rev, simpleRefl_inv]
    by_cases h : IsUp b θ z⁻¹ (some j)
    · rw [if_pos h, h2, len_up b hθ _ _ h, len_inv, pow_succ]; ring
    · have h3 := len_down b hθ _ _ h
      have h4 := len_mul_le b (z⁻¹ * simpleRefl b θ (some j)) (some j)
      rw [mul_refl_refl] at h4
      rw [← h2, len_inv] at h3 h4
      have h5 : len b z = len b (simpleRefl b θ (some j) * z) + 1 := by omega
      rw [if_neg h, h5, pow_succ, qq]
      generalize (-T 1 : ℤ[T;T⁻¹]) ^ len b (simpleRefl b θ (some j) * z) = X
      linear_combination (-X) * TT
  · rw [if_neg h0, if_neg (fun h => h0 ((simple_fix0 b j z).1 h))]; ring

variable (θ) in
/-- restriction to the dominant alcoves -/
noncomputable def res : Hk b θ →ₗ[ℤ[T;T⁻¹]] Antispherical b θ :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

lemma res_apply (h : Hk b θ) (B : DomAlcove b θ) : res b θ h B = h B.1 := rfl

lemma dom_up_inv {B : affineWeyl b θ} (hB : IsDominant b θ B) (j : b.support) :
    IsUp b θ B⁻¹ (some j) := by
  intro p hp
  have := hB p hp j j.2
  change 0 < P.root' (j : ι) (B.1 p) + ((0 : ℤ) : ℝ)
  simpa using this

lemma nondom (hθ : IsHighestRoot b θ) {x : affineWeyl b θ} {s : Option b.support}
    (hx : IsDominant b θ x) (hxs : ¬ IsDominant b θ (x * simpleRefl b θ s)) :
    ∃ j : b.support, x * simpleRefl b θ s = simpleRefl b θ (some j) * x ∧ IsUp b θ x s := by
  obtain ⟨j, hj, h⟩ := not_dom b hθ hx hxs
  refine ⟨⟨j, hj⟩, Subtype.ext (conj_eq b h rfl), ?_⟩
  rw [isUp_iff b hθ h]
  exact AP_simple b hθ (some ⟨j, hj⟩)

lemma res_C (hθ : IsHighestRoot b θ) {h : Hk b θ} (hh : IsAnn b h) (s : Option b.support) :
    mulC b θ s (res b θ h) = res b θ (rho b θ s h + (T 1 : ℤ[T;T⁻¹]) • h) := by
  classical
  ext1 B
  rw [mulC_apply b hθ, res_apply b (rho b θ s h + (T 1 : ℤ[T;T⁻¹]) • h), Finsupp.add_apply,
    rho_apply b hθ, Finsupp.smul_apply, smul_eq_mul]
  by_cases hd : IsDominant b θ (B.1 * simpleRefl b θ s)
  · rw [dif_pos hd, res_apply, res_apply]
    by_cases hu : IsUp b θ B.1 s
    · rw [if_pos hu, if_pos hu]; ring
    · rw [if_neg hu, if_neg hu, qq]; ring
  · rw [dif_neg hd]
    obtain ⟨j, h1, h2⟩ := nondom b hθ B.2 hd
    have h3 := DFunLike.congr_fun (hh j) B.1
    rw [lam_apply b hθ, if_pos (dom_up_inv b B.2 j), Finsupp.neg_apply, Finsupp.smul_apply,
      smul_eq_mul] at h3
    rw [if_pos h2, h1]
    linear_combination -h3

lemma ann_RR (hθ : IsHighestRoot b θ) {Q : Hk b θ ≃ₗ[ℤ[T;T⁻¹]] Hk b θ} (hQ : Q ∈ RR b hθ)
    {h : Hk b θ} (hh : IsAnn b h) : IsAnn b (Q h) := by
  intro j
  rw [← RR_lam b hθ hQ, hh j, map_neg, map_smul]

/-- the projection of the Hecke algebra onto the antispherical module -/
noncomputable def ph (hθ : IsHighestRoot b θ) : Hk b θ →ₗ[ℤ[T;T⁻¹]] Antispherical b θ :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun y => res b θ (Rt b hθ y (eW b θ))

lemma ph_ee (hθ : IsHighestRoot b θ) (y : affineWeyl b θ) :
    ph b hθ (ee b y) = res b θ (Rt b hθ y (eW b θ)) := by
  rw [ph, ee, Finsupp.linearCombination_single, one_smul]

lemma ph_rho_ee (hθ : IsHighestRoot b θ) (s : Option b.support) (y : affineWeyl b θ) :
    ph b hθ (rho b θ s (ee b y)) = res b θ (rho b θ s (Rt b hθ y (eW b θ))) := by
  classical
  by_cases h : IsUp b θ y s
  · rw [rho_up b h, ph_ee, Rt_up b hθ h]; rfl
  · have h1 : IsUp b θ (y * simpleRefl b θ s) s := by rw [up_mul b hθ]; exact h
    have h2 := Rt_up b hθ h1
    rw [mul_refl_refl] at h2
    rw [rho_ee, if_neg h, map_add, map_smul, ph_ee, ph_ee, h2, LinearEquiv.mul_apply, rhoE_apply,
      rho_sq b hθ, map_add, map_smul]

lemma mulC_ph_ee (hθ : IsHighestRoot b θ) (s : Option b.support) (y : affineWeyl b θ) :
    mulC b θ s (ph b hθ (ee b y)) =
      ph b hθ (rho b θ s (ee b y)) + (T 1 : ℤ[T;T⁻¹]) • ph b hθ (ee b y) := by
  rw [ph_rho_ee, ph_ee, res_C b hθ (ann_RR b hθ (Rt_mem b hθ y) (eW_ann b hθ)), map_add, map_smul]

lemma ph_C (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    ph b hθ (rho b θ s m + (T 1 : ℤ[T;T⁻¹]) • m) = mulC b θ s (ph b hθ m) := by
  have h := ext_ee b (f := ph b hθ ∘ₗ rho b θ s + (T 1 : ℤ[T;T⁻¹]) • ph b hθ)
    (g := mulC b θ s ∘ₗ ph b hθ) (fun y => (mulC_ph_ee b hθ s y).symm) m
  rw [map_add, map_smul]
  exact h

lemma res_eW (hθ : IsHighestRoot b θ) :
    res b θ (eW b θ) = Finsupp.single (baseAlcove b θ) 1 := by
  classical
  ext1 B
  rw [res_apply, eW_apply]
  by_cases hB : B = baseAlcove b θ
  · rw [hB, Finsupp.single_eq_same]
    have h1 : (baseAlcove b θ).1 = 1 := rfl
    rw [h1, len_one, if_pos (show (1 : affineWeyl b θ).1 0 = 0 from rfl), pow_zero]
  · rw [Finsupp.single_eq_of_ne hB, if_neg]
    intro h0
    have hB1 : B.1 ≠ 1 := fun h => hB (Subtype.ext h)
    obtain ⟨y, s, h1, h2, h3⟩ := descent' b hθ (x := B.1⁻¹) (by simpa using hB1)
    have h4 : ¬ IsUp b θ B.1⁻¹ s := by rw [h1, up_mul b hθ]; exact not_not.2 h2
    rcases s with _ | j
    · obtain ⟨p0, hp0⟩ := exists_fund b hθ
      rw [isUp_iff_p0 b hθ hp0] at h4
      apply h4
      have h5 : (B.1⁻¹).1⁻¹ p0 = B.1.1 p0 := rfl
      rw [h5]
      obtain ⟨i, k, hi⟩ := img_exists b θ B.1⁻¹ (P.reflectionPerm θ θ) 1
      have hi' : ∀ p, P.root' (P.reflectionPerm θ θ) (B.1.1 p) + ((1 : ℤ) : ℝ) =
        P.root' i p + (k : ℝ) := hi.val
      have h6 := hi' 0
      rw [h0, map_zero, map_zero, zero_add, zero_add] at h6
      have h7 := hi' p0
      change 0 < P.root' (P.reflectionPerm θ θ) (B.1.1 p0) + ((1 : ℤ) : ℝ)
      rw [h7]
      refine AP_pos b ?_ hp0
      have h8 : k = 1 := by exact_mod_cast h6.symm
      have := b.height_ne_zero i
      unfold AP; omega
    · exact h4 (dom_up_inv b B.2 j)

lemma ph_one (hθ : IsHighestRoot b θ) :
    ph b hθ (ee b 1) = Finsupp.single (baseAlcove b θ) 1 := by
  rw [ph_ee, Rt_1, ← res_eW b hθ]; rfl

lemma simple_nondom (hθ : IsHighestRoot b θ) (j : b.support) :
    ¬ IsDominant b θ (simpleRefl b θ (some j)) := by
  intro h
  obtain ⟨p0, hp0⟩ := exists_fund b hθ
  have h1 := h p0 hp0 j j.2
  have h2 := wallFn_refl b (θ := θ) (some j) p0
  have h3 := (hp0 j (RootPairing.Base.isPos_of_mem_support j.2)).1
  have h4 : wallFn b θ (some j) (wallRefl b θ (some j) p0) =
    P.root' (j : ι) ((simpleRefl b θ (some j)).1 p0) + ((0 : ℤ) : ℝ) := rfl
  have h5 : wallFn b θ (some j) p0 = P.root' (j : ι) p0 + ((0 : ℤ) : ℝ) := rfl
  rw [h4, h5] at h2
  push_cast at h2; linarith

lemma ph_lam (hθ : IsHighestRoot b θ) (j : b.support) (m : Hk b θ) :
    ph b hθ (lam b θ (some j) m) = -((T 1 : ℤ[T;T⁻¹]) • ph b hθ m) := by
  classical
  refine ext_ee b (f := ph b hθ ∘ₗ lam b θ (some j)) (g := -((T 1 : ℤ[T;T⁻¹]) • ph b hθ))
    (fun y => ?_) m
  change ph b hθ (lam b θ (some j) (ee b y)) = -((T 1 : ℤ[T;T⁻¹]) • ph b hθ (ee b y))
  refine right_induct b hθ (C := fun y => ph b hθ (lam b θ (some j) (ee b y)) =
    -((T 1 : ℤ[T;T⁻¹]) • ph b hθ (ee b y))) ?_ (fun t y hy ih => ?_) y
  · have h1 := ph_C b hθ (some j) (ee b 1)
    have h2 : mulC b θ (some j) (Finsupp.single (baseAlcove b θ) 1) = 0 := by
      rw [mulC_single, dif_neg, smul_zero]
      have : (baseAlcove b θ).1 = 1 := rfl
      rw [this, one_mul]; exact simple_nondom b hθ j
    rw [ph_one, h2, map_add, map_smul] at h1
    rw [lam_one b hθ]
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 := ph_C b hθ t (lam b θ (some j) (ee b y))
    have h2 := ph_C b hθ t (ee b y)
    rw [map_add, map_smul] at h1 h2
    rw [← rho_up b hy, lam_rho b hθ, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, ih, map_neg, map_smul]
    module

variable (θ) in
/-- inclusion of the dominant alcoves -/
noncomputable def incl : Antispherical b θ →ₗ[ℤ[T;T⁻¹]] Hk b θ :=
  Finsupp.lmapDomain ℤ[T;T⁻¹] ℤ[T;T⁻¹] Subtype.val

lemma incl_single (y : DomAlcove b θ) (c : ℤ[T;T⁻¹]) :
    incl b θ (Finsupp.single y c) = c • ee b y.1 := by
  rw [incl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ee, Finsupp.smul_single_one]

/-- the duality -/
noncomputable def dual (hθ : IsHighestRoot b θ) : Antispherical b θ →+ Antispherical b θ :=
  ((ph b hθ).toAddMonoidHom.comp (bar b hθ)).comp (incl b θ).toAddMonoidHom

lemma dual_apply (hθ : IsHighestRoot b θ) (m : Antispherical b θ) :
    dual b hθ m = ph b hθ (bar b hθ (incl b θ m)) := rfl

lemma bar_C (hθ : IsHighestRoot b θ) (s : Option b.support) (m : Hk b θ) :
    bar b hθ (rho b θ s m + (T 1 : ℤ[T;T⁻¹]) • m) =
      rho b θ s (bar b hθ m) + (T 1 : ℤ[T;T⁻¹]) • bar b hθ m := by
  rw [map_add, bar_rho, bar_smul, invert_T, qq]
  module

lemma dual_smul (hθ : IsHighestRoot b θ) (f : ℤ[T;T⁻¹]) (m : Antispherical b θ) :
    dual b hθ (f • m) = invert f • dual b hθ m := by
  rw [dual_apply, dual_apply, map_smul, bar_smul, map_smul]

lemma dual_single (hθ : IsHighestRoot b θ) (y : DomAlcove b θ) :
    dual b hθ (Finsupp.single y 1) = ph b hθ (bar b hθ (ee b y.1)) := by
  rw [dual_apply, incl_single, one_smul]

lemma dual_key0 (hθ : IsHighestRoot b θ) (s : Option b.support) (x : affineWeyl b θ) :
    mulC b θ s (ph b hθ (bar b hθ (ee b x))) =
      ph b hθ (bar b hθ (rho b θ s (ee b x) + (T 1 : ℤ[T;T⁻¹]) • ee b x)) := by
  rw [bar_C, ph_C]

open Classical in
lemma dual_key1 (hθ : IsHighestRoot b θ) (s : Option b.support) (x : affineWeyl b θ) :
    rho b θ s (ee b x) + (T 1 : ℤ[T;T⁻¹]) • ee b x = ee b (x * simpleRefl b θ s) +
      (if IsUp b θ x s then T 1 else T (-1) : ℤ[T;T⁻¹]) • ee b x := by
  rw [rho_ee, add_assoc, ← add_smul]
  congr 2
  by_cases hu : IsUp b θ x s
  · rw [if_pos hu, if_pos hu, zero_add]
  · rw [if_neg hu, if_neg hu, qq, sub_add_cancel]

lemma dual_key2 (hθ : IsHighestRoot b θ) (j : b.support) (m : Hk b θ) :
    ph b hθ (bar b hθ (lam b θ (some j) m + (T 1 : ℤ[T;T⁻¹]) • m)) = 0 := by
  rw [map_add, bar_lam, bar_smul, map_add, map_sub, map_smul, map_smul, ph_lam, invert_T, qq]
  module

lemma dual_key (hθ : IsHighestRoot b θ) (s : Option b.support) (y : DomAlcove b θ) :
    dual b hθ (mulC b θ s (Finsupp.single y 1)) =
      mulC b θ s (dual b hθ (Finsupp.single y 1)) := by
  classical
  rw [dual_single, dual_key0, mulC_single, one_smul]
  by_cases hd : IsDominant b θ (y.1 * simpleRefl b θ s)
  · rw [dif_pos hd, dual_apply, dual_key1 b hθ]
    congr 2
    rw [map_add, incl_single, incl_single, one_smul]
  · rw [dif_neg hd, map_zero]
    obtain ⟨j, h2, h3⟩ := nondom b hθ y.2 hd
    rw [rho_up b h3, h2, ← lam_up b (dom_up_inv b y.2 j), dual_key2]

lemma isDuality_dual (hθ : IsHighestRoot b θ) : IsDuality b θ (dual b hθ) := by
  refine ⟨dual_smul b hθ, ?_, ?_⟩
  · have h1 : (baseAlcove b θ).1 = 1 := rfl
    have h2 : bar b hθ (ee b 1) = ee b 1 := by rw [bar_ee, inv_one, Rt_1]; rfl
    rw [dual_single, h1, h2, ph_one]
  · intro s m
    induction m using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single y c =>
      have : (Finsupp.single y c : Antispherical b θ) = c • Finsupp.single y 1 := by simp
      rw [this, map_smul, dual_smul, dual_key, dual_smul, map_smul]

end dualityExists

section kl
variable (b : P.Base) {θ : ι} [P.IsCrystallographic] [Finite ι] [P.IsReduced] [P.IsRootSystem]

lemma dual_step {δ : Antispherical b θ →+ Antispherical b θ} (hδ : IsDuality b θ δ)
    {y' : affineWeyl b θ} {s : Option b.support} (hdom : IsDominant b θ y')
    (hds : IsDominant b θ (y' * simpleRefl b θ s)) (hup : IsUp b θ y' s) :
    δ (Finsupp.single ⟨y' * simpleRefl b θ s, hds⟩ 1) = mulC b θ s (δ (Finsupp.single ⟨y', hdom⟩ 1)) -
      (T (-1) : ℤ[T;T⁻¹]) • δ (Finsupp.single ⟨y', hdom⟩ 1) := by
  have h2 := mulC_single b s ⟨y', hdom⟩ 1
  rw [dif_pos hds, if_pos hup, one_smul] at h2
  have h3 : (Finsupp.single (⟨y', hdom⟩ : DomAlcove b θ) (T 1) : Antispherical b θ) =
      (T 1 : ℤ[T;T⁻¹]) • Finsupp.single ⟨y', hdom⟩ 1 := by simp
  rw [← hδ.map_mulC, h2, map_add, h3, hδ.map_smul, invert_T]; abel

lemma dom_induct (hθ : IsHighestRoot b θ) {C : DomAlcove b θ → Prop} (h1 : C (baseAlcove b θ))
    (h : ∀ (y' : affineWeyl b θ) (s : Option b.support) (hd : IsDominant b θ y')
      (hds : IsDominant b θ (y' * simpleRefl b θ s)), IsUp b θ y' s →
      C ⟨y', hd⟩ → C ⟨y' * simpleRefl b θ s, hds⟩) (x : DomAlcove b θ) : C x := by
  induction hn : len b x.1 using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx : x.1 = 1
  · have : x = baseAlcove b θ := Subtype.ext hx
    rw [this]; exact h1
  · obtain ⟨y, s, h2, h3, h4, h5⟩ := descent b hθ x.2 hx
    have hds : IsDominant b θ (y * simpleRefl b θ s) := h2 ▸ x.2
    have : x = ⟨y * simpleRefl b θ s, hds⟩ := Subtype.ext h2
    rw [this]
    exact h y s h3 hds h4 (ih (len b y) (by omega) ⟨y, h3⟩ rfl)

lemma duality_unique (hθ : IsHighestRoot b θ) {δ δ' : Antispherical b θ →+ Antispherical b θ}
    (hδ : IsDuality b θ δ) (hδ' : IsDuality b θ δ') : δ = δ' := by
  have key : ∀ y : DomAlcove b θ, δ (Finsupp.single y 1) = δ' (Finsupp.single y 1) := by
    intro y
    refine dom_induct b hθ (C := fun y => δ (Finsupp.single y 1) = δ' (Finsupp.single y 1)) ?_ ?_ y
    · rw [hδ.map_base, hδ'.map_base]
    · intro y' s hd hds hup ih
      rw [dual_step b hδ hd hds hup, dual_step b hδ' hd hds hup, ih]
  refine AddMonoidHom.ext fun m => ?_
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single y c =>
    have : (Finsupp.single y c : Antispherical b θ) = c • Finsupp.single y 1 := by simp
    rw [this, hδ.map_smul, hδ'.map_smul, key]

open Classical in
lemma dual_tri (hθ : IsHighestRoot b θ) {δ : Antispherical b θ →+ Antispherical b θ}
    (hδ : IsDuality b θ δ) (y : DomAlcove b θ) : ∀ B : DomAlcove b θ, len b y.1 ≤ len b B.1 →
      δ (Finsupp.single y 1) B = if B = y then 1 else 0 := by
  refine dom_induct b hθ (C := fun y => ∀ B : DomAlcove b θ, len b y.1 ≤ len b B.1 →
      δ (Finsupp.single y 1) B = if B = y then 1 else 0) ?_ ?_ y
  · intro B _
    rw [hδ.map_base, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · intro y' s hd hds hup ih B hB
    have hl := len_up b hθ y' s hup
    change len b (y' * simpleRefl b θ s) ≤ _ at hB
    have hBne : B ≠ ⟨y', hd⟩ := fun h => by rw [h] at hB; change _ ≤ len b y' at hB; omega
    have h1 := ih B (by change len b y' ≤ _; omega)
    rw [if_neg hBne] at h1
    rw [dual_step b hδ hd hds hup, Finsupp.sub_apply, Finsupp.smul_apply, h1, smul_zero, sub_zero,
      mulC_apply b hθ, h1, mul_zero]
    have h4 := len_mul_le b (B.1 * simpleRefl b θ s) s
    rw [mul_refl_refl] at h4
    by_cases h : IsDominant b θ (B.1 * simpleRefl b θ s)
    · rw [dif_pos h, add_zero, ih _ (by change len b y' ≤ len b (B.1 * simpleRefl b θ s); omega)]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h5
        apply Subtype.ext
        change B.1 = y' * simpleRefl b θ s
        have h6 : B.1 * simpleRefl b θ s = y' := congrArg Subtype.val h5
        rw [← h6, mul_refl_refl]
      · intro h5
        apply Subtype.ext
        change B.1 * simpleRefl b θ s = y'
        rw [h5]; exact mul_refl_refl b y' s
    · rw [dif_neg h, if_neg]
      intro h5
      apply h
      rw [h5]
      change IsDominant b θ (y' * simpleRefl b θ s * simpleRefl b θ s)
      rw [mul_refl_refl]; exact hd

/-- the multiples of `v` in `ℤ[v]` -/
def VV (f : ℤ[T;T⁻¹]) : Prop := ∃ q : ℤ[X], f = toLaurent (X * q)

lemma VV.zero : VV 0 := ⟨0, by simp⟩
lemma VV.add {f g : ℤ[T;T⁻¹]} (hf : VV f) (hg : VV g) : VV (f + g) := by
  obtain ⟨q, rfl⟩ := hf; obtain ⟨q', rfl⟩ := hg; exact ⟨q + q', by rw [mul_add, map_add]⟩
lemma VV.sub {f g : ℤ[T;T⁻¹]} (hf : VV f) (hg : VV g) : VV (f - g) := by
  obtain ⟨q, rfl⟩ := hf; obtain ⟨q', rfl⟩ := hg; exact ⟨q - q', by rw [mul_sub, map_sub]⟩
lemma VV.C_mul (c : ℤ) {f : ℤ[T;T⁻¹]} (hf : VV f) : VV (LaurentPolynomial.C c * f) := by
  obtain ⟨q, rfl⟩ := hf
  exact ⟨Polynomial.C c * q, by rw [mul_left_comm, map_mul _ (Polynomial.C c), toLaurent_C]⟩
lemma VV.sum {α : Type} (S : Finset α) {f : α → ℤ[T;T⁻¹]} (hf : ∀ a ∈ S, VV (f a)) :
    VV (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using VV.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma VV.eq_zero {f : ℤ[T;T⁻¹]} (hf : VV f) (h : f = invert f) : f = 0 := by
  have h1 : DegLE (-1) f := by
    obtain ⟨q, rfl⟩ := hf
    refine ⟨q, ?_⟩
    rw [h, map_mul, map_mul, toLaurent_X, invert_T]
  ext k
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hk : 0 ≤ k
  · exact h1.coeff (by omega)
  · rw [h, invert_apply]; exact h1.coeff (by omega)

lemma kl_poly {δ : Antispherical b θ →+ Antispherical b θ} {A : DomAlcove b θ}
    {m : Antispherical b θ} (hm : IsKLElement b θ δ A m) (y : DomAlcove b θ) :
    ∃ q : ℤ[X], m y = toLaurent q := by
  by_cases hy : y = A
  · exact ⟨1, by rw [hy, hm.coeff_self]; simp⟩
  · obtain ⟨q, hq⟩ := hm.coeff_ne y hy; exact ⟨_, hq⟩

lemma kl_unique (hθ : IsHighestRoot b θ) {δ : Antispherical b θ →+ Antispherical b θ}
    (hδ : IsDuality b θ δ) {A : DomAlcove b θ} {m m' : Antispherical b θ}
    (hm : IsKLElement b θ δ A m) (hm' : IsKLElement b θ δ A m') : m = m' := by
  classical
  rw [← sub_eq_zero]
  by_contra hne
  have hD : δ (m - m') = m - m' := by rw [map_sub, hm.self_dual, hm'.self_dual]
  have hV : ∀ B, VV ((m - m') B) := by
    intro B
    rw [Finsupp.sub_apply]
    by_cases hB : B = A
    · rw [hB, hm.coeff_self, hm'.coeff_self, sub_self]; exact VV.zero
    · exact VV.sub (hm.coeff_ne B hB) (hm'.coeff_ne B hB)
  generalize m - m' = D at *
  obtain ⟨y, hy, hmax⟩ := D.support.exists_max_image (fun z => len b z.1)
    (Finsupp.support_nonempty_iff.2 hne)
  have h1 : D = ∑ z ∈ D.support, D z • (Finsupp.single z 1 : Antispherical b θ) := by
    conv_lhs => rw [← Finsupp.sum_single D]
    simp [Finsupp.sum]
  have h2 : D y = invert (D y) := by
    conv_lhs => rw [← hD, h1]
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
    · rw [hδ.map_smul, Finsupp.smul_apply, dual_tri b hθ hδ y y le_rfl, if_pos rfl, smul_eq_mul,
        mul_one]
    · intro z hz hzy
      rw [hδ.map_smul, Finsupp.smul_apply, dual_tri b hθ hδ z y (hmax z hz), if_neg hzy.symm,
        smul_zero]
    · intro h; exact absurd hy h
  exact (Finsupp.mem_support_iff.1 hy) ((hV y).eq_zero h2)

lemma kl_exists (hθ : IsHighestRoot b θ) {δ : Antispherical b θ →+ Antispherical b θ}
    (hδ : IsDuality b θ δ) (n : ℕ) : ∀ A : DomAlcove b θ, len b A.1 = n →
      ∃ m, IsKLElement b θ δ A m ∧ ∀ B, m B ≠ 0 → B ≠ A → len b B.1 < len b A.1 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn
  by_cases hA : A.1 = 1
  · have hA' : A = baseAlcove b θ := Subtype.ext hA
    refine ⟨Finsupp.single A 1, ⟨by rw [hA', hδ.map_base], Finsupp.single_eq_same, fun B hB =>
      ⟨0, by rw [Finsupp.single_eq_of_ne hB]; simp⟩⟩, fun B h hB => ?_⟩
    exact absurd (Finsupp.single_eq_of_ne hB) h
  obtain ⟨y, s, hys, hdom, hup, hlen⟩ := descent b hθ A.2 hA
  obtain ⟨m', hm', hs'⟩ := ih _ (hn ▸ hlen) ⟨y, hdom⟩ rfl
  have hlA : len b A.1 = len b y + 1 := by rw [hys, len_up b hθ y s hup]
  choose! kl hkl hkls using fun (B : DomAlcove b θ) (h : len b B.1 < n) => ih _ h B rfl
  set p := mulC b θ s m' with hp
  have hpA : p A = 1 := by
    have hAs : A.1 * simpleRefl b θ s = y := by rw [hys, mul_refl_refl]
    have h1 : IsDominant b θ (A.1 * simpleRefl b θ s) := by rw [hAs]; exact hdom
    have h2 : (⟨A.1 * simpleRefl b θ s, h1⟩ : DomAlcove b θ) = ⟨y, hdom⟩ := Subtype.ext hAs
    have h3 : m' A = 0 := by
      by_contra h
      have hne : A ≠ ⟨y, hdom⟩ := fun h => by rw [h] at hlA; change len b y = _ at hlA; omega
      have := hs' A h hne
      change _ < len b y at this; omega
    rw [hp, mulC_apply b hθ, dif_pos h1, h2, hm'.coeff_self, h3, mul_zero, add_zero]
  have hsupp : ∀ B, p B ≠ 0 → B ≠ A → len b B.1 < n := by
    intro B hB hBA
    have hbd : ∀ z, m' z ≠ 0 → len b z.1 ≤ len b y := fun z hz => by
      by_cases h : z = ⟨y, hdom⟩
      · rw [h]
      · exact (hs' z hz h).le
    by_contra hlt
    apply hB
    have h1 : m' B = 0 := by
      by_contra h; have := hbd B h; omega
    rw [hp, mulC_apply b hθ, h1, mul_zero]
    by_cases hd : IsDominant b θ (B.1 * simpleRefl b θ s)
    · rw [dif_pos hd, add_zero]
      by_contra h
      have hl := len_mul_le b (B.1 * simpleRefl b θ s) s
      rw [mul_refl_refl] at hl
      by_cases h3 : (⟨B.1 * simpleRefl b θ s, hd⟩ : DomAlcove b θ) = ⟨y, hdom⟩
      · apply hBA
        apply Subtype.ext
        have h6 : B.1 * simpleRefl b θ s = y := congrArg Subtype.val h3
        rw [hys, ← h6, mul_refl_refl]
      · have h4 := hs' _ h h3
        change len b (B.1 * simpleRefl b θ s) < len b y at h4
        omega
    · rw [dif_neg hd]
  have hpol : ∀ B, B ≠ A → ∃ q : ℤ[X], p B = toLaurent q := by
    intro B hBA
    rw [hp, mulC_apply b hθ]
    by_cases hd : IsDominant b θ (B.1 * simpleRefl b θ s)
    · rw [dif_pos hd]
      obtain ⟨q1, hq1⟩ := kl_poly b hm' ⟨B.1 * simpleRefl b θ s, hd⟩
      by_cases hu : IsUp b θ B.1 s
      · obtain ⟨q2, hq2⟩ := kl_poly b hm' B
        exact ⟨q1 + X * q2, by rw [if_pos hu, hq1, hq2, map_add, map_mul, toLaurent_X]⟩
      · have hBy : B ≠ ⟨y, hdom⟩ := fun h => hu (by rw [h]; exact hup)
        obtain ⟨q2, hq2⟩ := hm'.coeff_ne B hBy
        refine ⟨q1 + q2, ?_⟩
        rw [if_neg hu, hq1, hq2, map_add, map_mul, toLaurent_X, ← mul_assoc, TT, one_mul]
    · exact ⟨0, by rw [dif_neg hd, map_zero]⟩
  set S := p.support.erase A with hS
  let c : DomAlcove b θ → ℤ := fun B => (p B).coeff 0
  have hSl : ∀ B ∈ S, len b B.1 < n := fun B hB => by
    rw [hS, Finset.mem_erase, Finsupp.mem_support_iff] at hB
    exact hsupp B hB.2 hB.1
  let m : Antispherical b θ := p - ∑ B ∈ S, (LaurentPolynomial.C (c B) : ℤ[T;T⁻¹]) • kl B
  have hmB : ∀ B', m B' = p B' - ∑ B ∈ S, (LaurentPolynomial.C (c B) : ℤ[T;T⁻¹]) * kl B B' := by
    intro B'
    change (p - ∑ B ∈ S, (LaurentPolynomial.C (c B) : ℤ[T;T⁻¹]) • kl B) B' = _
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
    rfl
  have hklA : ∀ B ∈ S, kl B A = 0 := by
    intro B hB
    by_contra h
    have h1 := hSl B hB
    have h2 : A ≠ B := fun h => by rw [← h] at h1; omega
    have := hkls B h1 A h h2
    omega
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · change δ (p - ∑ B ∈ S, (LaurentPolynomial.C (c B) : ℤ[T;T⁻¹]) • kl B) = _
    rw [map_sub, map_sum, hp, hδ.map_mulC, hm'.self_dual]
    congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [hδ.map_smul, invert_C, (hkl B (hSl B hB)).self_dual]
  · rw [hmB, hpA, Finset.sum_eq_zero, sub_zero]
    intro B hB; rw [hklA B hB, mul_zero]
  · intro B' hB'
    change VV (m B')
    have h1 : VV (∑ B ∈ S, ((LaurentPolynomial.C (c B) : ℤ[T;T⁻¹]) * kl B B' -
        if B' = B then LaurentPolynomial.C (c B) else 0)) := by
      refine VV.sum _ fun B hB => ?_
      by_cases h : B' = B
      · rw [if_pos h, h, (hkl B (hSl B hB)).coeff_self, mul_one, sub_self]; exact VV.zero
      · rw [if_neg h, sub_zero]
        exact VV.C_mul _ ((hkl B (hSl B hB)).coeff_ne B' h)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq] at h1
    have h2 : VV (p B' - if B' ∈ S then LaurentPolynomial.C (c B') else 0) := by
      by_cases h : B' ∈ S
      · rw [if_pos h]
        obtain ⟨q, hq⟩ := hpol B' hB'
        have h3 : c B' = q.coeff 0 := by
          change (p B').coeff 0 = _
          rw [hq, coeff_toLaurent]
          exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective q.toFinsupp.coeff 0
        refine ⟨q.divX, ?_⟩
        rw [h3, hq, ← toLaurent_C, ← map_sub]
        congr 1
        conv_lhs => rw [← Polynomial.divX_mul_X_add q]
        simp [mul_comm]
      · rw [if_neg h, sub_zero]
        have : p B' = 0 := by
          by_contra h'
          exact h (by rw [hS, Finset.mem_erase, Finsupp.mem_support_iff]; exact ⟨hB', h'⟩)
        rw [this]; exact VV.zero
    have h3 := h2.sub h1
    rw [hmB]
    convert h3 using 1
    ring
  · intro B' hB' hne
    rw [hn]
    by_contra hlt
    apply hB'
    have h1 : p B' = 0 := by
      by_contra h; exact hlt (hsupp B' h hne)
    rw [hmB, h1, Finset.sum_eq_zero, sub_zero]
    intro B hB
    have h2 := hSl B hB
    have : kl B B' = 0 := by
      by_contra h
      by_cases h3 : B' = B
      · rw [h3] at hlt; exact hlt h2
      · have := hkls B h2 B' h h3; omega
    rw [this, mul_zero]

end kl

end KLDegree

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_26774_c2.main := by
  intro ι M N _ _ _ _ P _ _ _ _ b θ hθ
  refine ⟨⟨KLDegree.dual b hθ, KLDegree.isDuality_dual b hθ, fun δ' h =>
    KLDegree.duality_unique b hθ h (KLDegree.isDuality_dual b hθ)⟩, fun δ hδ => ⟨fun A => ?_,
    fun A m hm B => KLDegree.degree_bound b hθ hδ hm B⟩⟩
  obtain ⟨m, hm, -⟩ := KLDegree.kl_exists b hθ hδ _ A rfl
  exact ⟨m, hm, fun m' hm' => KLDegree.kl_unique b hθ hδ hm' hm⟩
