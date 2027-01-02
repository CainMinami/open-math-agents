import OMAStatements.S_arxiv_2310_17837_c2
import Mathlib

/-!
Proof of arxiv-2310.17837-c2. Source of the argument: Mao, Wan, Zhang, https://arxiv.org/abs/2310.17837, Sections 4.2
and 5.2 (after Mao and Rallis); the organisation as a finite computation is ours.

Put R = O/aO and let q be its number of elements, chi(x mod a) = psi(x/a), a primitive character of R. All the
integrals are finite sums over R (the fibres of the reduction have equal volume): J(a) = K, where K is the sum of
chi(u + v) over uv = 1, and I(a) = |a|^n times the sum of chi(tr A - N A) over the Jordan algebra over R, with
|a| q = 1. Write N = alpha (bc - p.q) - B(w). The sum over alpha forces bc - p.q = 1, and then the sum over w of
chi(B(w)) is a power of q, because B is nondegenerate. In the remaining sum over (b, c, p, q), the terms with b a unit
give a power of q times K, and for b not a unit the number of (p, q) does not depend on c, so the sum over c vanishes.
For Models 5 and 6 the integral over Y' forces A_i in aO, and the rest is the sum of Model 2 or a smaller one.
-/

namespace FL17837
open OMA.S_arxiv_2310_17837_c2

section Finite
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {χ : AddChar R ℂ}

noncomputable def Kl (χ : AddChar R ℂ) : ℂ := ∑ u : R, ∑ v : R, if u * v = 1 then χ (u + v) else 0

lemma F1 (hχ : χ.IsPrimitive) (r : R) :
    ∑ s, χ (s * r) = if r = 0 then (Fintype.card R : ℂ) else 0 := by
  have := AddChar.sum_mulShift r hχ
  simpa using this

lemma F4 {ι : Type} [Fintype ι] [DecidableEq ι] (hχ : χ.IsPrimitive) (v : ι → R) :
    ∑ p : ι → R, χ (∑ i, p i * v i) = if v = 0 then (Fintype.card R : ℂ) ^ (Fintype.card ι) else 0 := by
  have h1 : ∀ p : ι → R, χ (∑ i, p i * v i) = ∏ i, χ (p i * v i) := fun p => by
    have := map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (p i * v i)) Finset.univ
    simpa [← ofAdd_sum] using this
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i s => χ (s * v i))]
  simp_rw [F1 hχ]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by simpa using hi))

lemma H {κ : Type} [Fintype κ] [DecidableEq κ] (hχ : χ.IsPrimitive) (f : (κ → R) → (κ → R))
    (hf : ∀ w, f w = 0 ↔ w = 0) :
    ∑ w : κ → R, ∑ v : κ → R, χ (∑ i, v i * f w i) = (Fintype.card R : ℂ) ^ (Fintype.card κ) := by
  simp_rw [F4 hχ, hf]
  simp

lemma F3 {ι : Type} [Fintype ι] [DecidableEq ι] (hχ : χ.IsPrimitive) {b b' : R} (hb : b * b' = 1) :
    ∑ p : ι → R, ∑ q : ι → R, χ (b * ∑ i, p i * q i) = (Fintype.card R : ℂ) ^ (Fintype.card ι) := by
  rw [Finset.sum_comm]
  rw [← H hχ (fun q : ι → R => b • q)]
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro w
    constructor
    · intro h
      have : b' • (b • w) = 0 := by rw [h, smul_zero]
      rwa [smul_smul, mul_comm, hb, one_smul] at this
    · rintro rfl; simp

lemma T {ι : Type} [Fintype ι] [DecidableEq ι] (hχ : χ.IsPrimitive)
    (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ b : R, ∑ c : R, ∑ p : ι → R, ∑ q : ι → R,
      (if b * c - ∑ i, p i * q i = 1 then χ (b + c) else 0) =
      (Fintype.card R : ℂ) ^ (Fintype.card ι) * Kl χ := by
  rw [Kl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : IsUnit b
  · obtain ⟨b', hb'⟩ := hb.exists_right_inv
    have key : ∀ t c : R, (b * c - t = 1) ↔ (c = b' * (1 + t)) := by
      intro t c
      constructor
      · intro h; linear_combination (-c) * hb' + b' * h
      · rintro rfl; linear_combination (1 + t) * hb'
    have key2 : ∀ c : R, (b * c = 1) ↔ (c = b') := by
      intro c
      have := key 0 c
      simpa using this
    have e1 : ∑ c : R, ∑ p : ι → R, ∑ q : ι → R,
        (if b * c - ∑ i, p i * q i = 1 then χ (b + c) else 0) =
        ∑ p : ι → R, ∑ q : ι → R, χ (b + b') * χ (b' * ∑ i, p i * q i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [key]
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), ← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [e1]
    simp_rw [← Finset.mul_sum, key2]
    rw [F3 hχ (by rw [mul_comm]; exact hb'), Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    ring
  · have hnt : (1 : R) ≠ 0 := by
      intro h
      apply hb
      have : b = 1 := by rw [← mul_one b, h, mul_zero]
      rw [this]; exact isUnit_one
    have r0 : ∀ c : R, (if b * c = 1 then χ (b + c) else 0) = 0 := by
      intro c
      rw [if_neg]
      intro h
      exact hb (IsUnit.of_mul_eq_one _ h)
    simp_rw [r0]
    rw [Finset.sum_const_zero, mul_zero]
    have inner : ∀ c : R, ∑ p : ι → R, ∑ q : ι → R,
        (if b * c - ∑ i, p i * q i = 1 then χ (b + c) else 0) =
        χ (c * 1) * (χ b * ∑ p : ι → R, ∑ q : ι → R, if ∑ i, p i * q i = 1 then (1 : ℂ) else 0) := by
      intro c
      have hu : IsUnit (b * c - 1) := by
        rcases hloc (b * c) (1 - b * c) (by ring) with h | h
        · exact absurd (isUnit_of_mul_isUnit_left h) hb
        · have := h.neg; rwa [neg_sub] at this
      obtain ⟨w, hw⟩ := hu
      rw [← Equiv.sum_comp (MulAction.toPerm w : Equiv.Perm (ι → R))]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e : ∑ i, (MulAction.toPerm w : Equiv.Perm (ι → R)) p i * q i = (w : R) * ∑ i, p i * q i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Units.smul_def, mul_assoc]
      have e2 : (b * c - ∑ i, (MulAction.toPerm w : Equiv.Perm (ι → R)) p i * q i = 1) ↔ (∑ i, p i * q i = 1) := by
        rw [e]
        constructor
        · intro h
          have h3 : (w : R) * ∑ i, p i * q i = (w : R) * 1 := by rw [hw]; rw [hw] at h; linear_combination -h
          exact w.isUnit.mul_left_cancel h3
        · intro h; rw [h, hw]; ring
      simp_rw [e2]
      split_ifs
      · rw [mul_one, mul_one, ← AddChar.map_add_eq_mul, add_comm]
      · simp
    simp_rw [inner]
    rw [← Finset.sum_mul, F1 hχ, if_neg hnt, zero_mul]

lemma G {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] (hχ : χ.IsPrimitive)
    (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v)
    (B : R → R → (ι → R) → (ι → R) → W → R) (m : ℕ)
    (hB : ∀ b c p q, b * c - ∑ i, p i * q i = 1 → ∑ w, χ (B b c p q w) = (Fintype.card R : ℂ) ^ m) :
    ∑ x : R × R × (ι → R) × (ι → R) × W × R,
      χ (x.2.2.2.2.2 + (x.1 + x.2.1) - x.2.2.2.2.2 * (x.1 * x.2.1 - ∑ i, x.2.2.1 i * x.2.2.2.1 i)
        + B x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) =
      (Fintype.card R : ℂ) ^ (1 + m + Fintype.card ι) * Kl χ := by
  simp only [Fintype.sum_prod_type]
  rw [pow_add, mul_assoc, ← T (ι := ι) hχ hloc]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ w α, χ (α + (b + c) - α * (b * c - ∑ i, p i * q i) + B b c p q w) =
      χ (α * (1 - (b * c - ∑ i, p i * q i))) * (χ (b + c) * χ (B b c p q w)) := by
    intro w α
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [e, ← Finset.sum_mul, F1 hχ, ← Finset.mul_sum]
  by_cases h : b * c - ∑ i, p i * q i = 1
  · rw [if_pos h, if_pos (by rw [h, sub_self]), hB b c p q h]
    ring
  · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.mp h').symm)]
    ring

end Finite

section Models
variable {R : Type} [CommRing R]

def eMix : (R × R × (Fin 2 → R) × (Fin 2 → R) × Unit × R) ≃ Mix R where
  toFun x := (x.2.2.2.2.2, -x.2.2.1 0, x.2.2.1 1, x.1, x.2.1, x.2.2.2.1 1, x.2.2.2.1 0)
  invFun A := (A.2.2.2.1, A.2.2.2.2.1, ![-A.2.1, A.2.2.1], ![A.2.2.2.2.2.2, A.2.2.2.2.2.1], (), A.1)
  left_inv x := by
    obtain ⟨b, c, p, q, w, α⟩ := x
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;>
    · funext i; fin_cases i <;> simp
  right_inv A := by
    obtain ⟨x, a12, a13, a14, a23, a24, a34⟩ := A
    simp

def eMat : (R × R × (Fin 1 → R) × (Fin 1 → R) × ((Fin 2 → R) × (Fin 2 → R)) × R) ≃ Mat3 R where
  toFun x := ![![x.2.2.2.2.2, x.2.2.2.2.1.2 0, x.2.2.2.2.1.2 1], ![x.2.2.2.2.1.1 0, x.1, x.2.2.1 0],
    ![x.2.2.2.2.1.1 1, x.2.2.2.1 0, x.2.1]]
  invFun A := (A 1 1, A 2 2, ![A 1 2], ![A 2 1], (![A 1 0, A 2 0], ![A 0 1, A 0 2]), A 0 0)
  left_inv x := by
    obtain ⟨b, c, p, q, ⟨v, w⟩, α⟩ := x
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) rfl)))) <;>
    · funext i; fin_cases i <;> rfl
  right_inv A := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl

def eAlt : (R × R × (Fin 2 → R) × (Fin 2 → R) × ((Fin 4 → R) × (Fin 4 → R)) × R) ≃ Alt6 R where
  toFun x := (x.2.2.2.2.2, x.2.2.2.2.1.2, x.2.2.2.2.1.1, -x.2.2.1 0, x.2.2.1 1, x.1, x.2.1, x.2.2.2.1 1, x.2.2.2.1 0)
  invFun A := (A.2.2.2.2.2.1, A.2.2.2.2.2.2.1, ![-A.2.2.2.1, A.2.2.2.2.1],
    ![A.2.2.2.2.2.2.2.2, A.2.2.2.2.2.2.2.1], (A.2.2.1, A.2.1), A.1)
  left_inv x := by
    obtain ⟨b, c, p, q, w, α⟩ := x
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;>
    · funext i; fin_cases i <;> simp
  right_inv A := by
    obtain ⟨x, r, s, a12, a13, a14, a23, a24, a34⟩ := A
    simp

def eOct : ((Fin 4 → R) × (Fin 4 → R)) ≃ Oct R where
  toFun x := (x.1 0, ![-x.1 1, -x.1 2, -x.1 3], ![x.2 1, x.2 2, x.2 3], x.2 0)
  invFun y := (![y.1, -y.2.1 0, -y.2.1 1, -y.2.1 2], ![y.2.2.2, y.2.2.1 0, y.2.2.1 1, y.2.2.1 2])
  left_inv x := by
    obtain ⟨p, q⟩ := x
    refine Prod.ext ?_ ?_ <;>
    · funext i; fin_cases i <;> simp
  right_inv y := by
    obtain ⟨a, u, v, b⟩ := y
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    · funext i; fin_cases i <;> simp

lemma octNorm_eOct (p q : Fin 4 → R) : octNorm (eOct (p, q)) = ∑ i, p i * q i := by
  simp [octNorm, eOct, dotProduct, Fin.sum_univ_succ]
  ring

def eHerm : (R × R × (Fin 4 → R) × (Fin 4 → R) × (Oct R × Oct R) × R) ≃ Herm3 R where
  toFun x := (x.2.2.2.2.2, x.1, x.2.1, eOct (x.2.2.1, x.2.2.2.1), x.2.2.2.2.1.1, x.2.2.2.2.1.2)
  invFun A := (A.2.1, A.2.2.1, (eOct.symm A.2.2.2.1).1, (eOct.symm A.2.2.2.1).2, (A.2.2.2.2.1, A.2.2.2.2.2), A.1)
  left_inv x := by
    obtain ⟨b, c, p, q, w, α⟩ := x
    simp
  right_inv A := by
    obtain ⟨α, β, γ, x, y, z⟩ := A
    simp

def octConj (x : Oct R) : Oct R := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

lemma oct_ext {x y : Oct R} (h0 : x.1 = y.1) (h1 : ∀ i, x.2.1 i = y.2.1 i) (h2 : ∀ i, x.2.2.1 i = y.2.2.1 i)
    (h3 : x.2.2.2 = y.2.2.2) : x = y :=
  Prod.ext h0 (Prod.ext (funext h1) (Prod.ext (funext h2) h3))

lemma alt1 (x z : Oct R) : octMul (octMul z (octConj x)) x = octNorm x • z := by
  obtain ⟨a, u, v, b⟩ := x
  obtain ⟨a', u', v', b'⟩ := z
  refine oct_ext ?_ (fun i => ?_) (fun i => ?_) ?_ <;> try fin_cases i
  all_goals
    simp [octMul, octConj, octNorm, dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
    ring

lemma alt2 (x z : Oct R) : octMul (octMul z x) (octConj x) = octNorm x • z := by
  obtain ⟨a, u, v, b⟩ := x
  obtain ⟨a', u', v', b'⟩ := z
  refine oct_ext ?_ (fun i => ?_) (fun i => ?_) ?_ <;> try fin_cases i
  all_goals
    simp [octMul, octConj, octNorm, dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
    ring

lemma smul_octMul (c : R) (x z : Oct R) : octMul (c • z) x = c • octMul z x := by
  obtain ⟨a, u, v, b⟩ := x
  obtain ⟨a', u', v', b'⟩ := z
  refine oct_ext ?_ (fun i => ?_) (fun i => ?_) ?_ <;> try fin_cases i
  all_goals
    simp [octMul, dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
    ring

def eR (x : Oct R) (ν : R) (h : octNorm x * ν = 1) : Oct R ≃ Oct R where
  toFun z := ν • octMul z (octConj x)
  invFun z := octMul z x
  left_inv z := by
    show octMul (ν • octMul z (octConj x)) x = z
    rw [smul_octMul, alt1, smul_smul, mul_comm, h, one_smul]
  right_inv z := by
    show ν • octMul (octMul z x) (octConj x) = z
    rw [alt2, smul_smul, mul_comm, h, one_smul]

def BH (β γ : R) (x y z : Oct R) : R :=
  β * octNorm y + γ * octNorm z - octTr (octMul (octMul x y) z)

lemma BH1 (β β' γ : R) (x y z : Oct R) (e1 : β * β' = 1) (e2 : β * γ - octNorm x = 1) :
    BH β γ x (y + β' • octConj (octMul z x)) z = β * octNorm y + β' * octNorm z := by
  have : BH β γ x (y + β' • octConj (octMul z x)) z - (β * octNorm y + β' * octNorm z) =
      (octTr (octMul (octMul x y) z) + β' * octNorm z * octNorm x - γ * octNorm z) * (β * β' - 1) +
        β' * octNorm z * (β * γ - octNorm x - 1) := by
    obtain ⟨xa, xu, xv, xb⟩ := x
    obtain ⟨ya, yu, yv, yb⟩ := y
    obtain ⟨za, zu, zv, zb⟩ := z
    simp [BH, octMul, octConj, octNorm, octTr, dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
    ring
  rw [e1, e2] at this
  linear_combination this

lemma BH2 (β γ ν : R) (x y z : Oct R) (h : octNorm x * ν = 1) :
    BH β γ x y (ν • octMul z (octConj x)) = β * octNorm y + γ * ν * octNorm z - octTr (octMul y z) := by
  have : BH β γ x y (ν • octMul z (octConj x)) - (β * octNorm y + γ * ν * octNorm z - octTr (octMul y z)) =
      (γ * ν * octNorm z - octTr (octMul y z)) * (octNorm x * ν - 1) := by
    obtain ⟨xa, xu, xv, xb⟩ := x
    obtain ⟨ya, yu, yv, yb⟩ := y
    obtain ⟨za, zu, zv, zb⟩ := z
    simp [BH, octMul, octConj, octNorm, octTr, dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
    ring
  rw [h] at this
  linear_combination this

def eOO : ((Fin 8 → R) × (Fin 8 → R)) ≃ (Oct R × Oct R) where
  toFun x := ((x.2 0, ![x.2 1, x.2 2, x.2 3], ![x.1 1, x.1 2, x.1 3], x.1 0),
    (x.1 4, ![x.2 5, x.2 6, x.2 7], ![x.1 5, x.1 6, x.1 7], x.2 4))
  invFun y := (![y.1.2.2.2, y.1.2.2.1 0, y.1.2.2.1 1, y.1.2.2.1 2, y.2.1, y.2.2.2.1 0, y.2.2.2.1 1, y.2.2.2.1 2],
    ![y.1.1, y.1.2.1 0, y.1.2.1 1, y.1.2.1 2, y.2.2.2.2, y.2.2.1 0, y.2.2.1 1, y.2.2.1 2])
  left_inv x := by
    obtain ⟨p, q⟩ := x
    refine Prod.ext ?_ ?_ <;>
    · funext i; fin_cases i <;> rfl
  right_inv y := by
    obtain ⟨⟨a, u, v, b⟩, ⟨a', u', v', b'⟩⟩ := y
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)))
      (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;>
    · funext i; fin_cases i <;> rfl

/-- the linear map whose kernel decides the second case -/
def fOO (β γ' : R) (Q : Fin 8 → R) : Fin 8 → R :=
  ![β * Q 0 - Q 4, -β * Q 1 - Q 5, -β * Q 2 - Q 6, -β * Q 3 - Q 7,
    γ' * Q 4 - Q 0, -γ' * Q 5 - Q 1, -γ' * Q 6 - Q 2, -γ' * Q 7 - Q 3]

lemma fOO_zero (β γ' u : R) (hu : (β * γ' - 1) * u = 1) (Q : Fin 8 → R) : fOO β γ' Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    have E0 : β * Q 0 - Q 4 = 0 := congrFun h 0
    have E1 : -β * Q 1 - Q 5 = 0 := congrFun h 1
    have E2 : -β * Q 2 - Q 6 = 0 := congrFun h 2
    have E3 : -β * Q 3 - Q 7 = 0 := congrFun h 3
    have E4 : γ' * Q 4 - Q 0 = 0 := congrFun h 4
    have E5 : -γ' * Q 5 - Q 1 = 0 := congrFun h 5
    have E6 : -γ' * Q 6 - Q 2 = 0 := congrFun h 6
    have E7 : -γ' * Q 7 - Q 3 = 0 := congrFun h 7
    have q0 : Q 0 = 0 := by linear_combination u * γ' * E0 + u * E4 - Q 0 * hu
    have q1 : Q 1 = 0 := by linear_combination -u * γ' * E1 + u * E5 - Q 1 * hu
    have q2 : Q 2 = 0 := by linear_combination -u * γ' * E2 + u * E6 - Q 2 * hu
    have q3 : Q 3 = 0 := by linear_combination -u * γ' * E3 + u * E7 - Q 3 * hu
    have q4 : Q 4 = 0 := by rw [q0] at E0; linear_combination -E0
    have q5 : Q 5 = 0 := by rw [q1] at E1; linear_combination -E1
    have q6 : Q 6 = 0 := by rw [q2] at E2; linear_combination -E2
    have q7 : Q 7 = 0 := by rw [q3] at E3; linear_combination -E3
    funext i; fin_cases i <;> assumption
  · rintro rfl
    funext i; fin_cases i <;> simp [fOO]

variable [Fintype R] [DecidableEq R] {χ : AddChar R ℂ}

lemma sum_octNorm (hχ : χ.IsPrimitive) {b b' : R} (hb : b * b' = 1) :
    ∑ y : Oct R, χ (b * octNorm y) = (Fintype.card R : ℂ) ^ 4 := by
  rw [← Equiv.sum_comp eOct, Fintype.sum_prod_type]
  simp_rw [octNorm_eOct]
  rw [F3 hχ hb]; simp

lemma sum_BH (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v)
    (β γ : R) (x : Oct R) (h : β * γ - octNorm x = 1) :
    ∑ w : Oct R × Oct R, χ (BH β γ x w.1 w.2) = (Fintype.card R : ℂ) ^ 8 := by
  have hcase : IsUnit β ∨ IsUnit (octNorm x) := by
    rcases hloc (β * γ) (-octNorm x) (by rw [← h]; ring) with h1 | h1
    · exact Or.inl (isUnit_of_mul_isUnit_left h1)
    · exact Or.inr (by simpa using h1.neg)
  rcases hcase with hb | hx
  · obtain ⟨β', hb'⟩ := hb.exists_right_inv
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ z : Oct R, ∑ y : Oct R, χ (BH β γ x y z) =
        (Fintype.card R : ℂ) ^ 4 * χ (β' * octNorm z) := by
      intro z
      rw [← Equiv.sum_comp (Equiv.addRight (β' • octConj (octMul z x)))]
      simp only [Equiv.coe_addRight]
      simp_rw [BH1 β β' γ x _ z hb' h, AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, sum_octNorm hχ hb']
    simp_rw [this]
    rw [← Finset.mul_sum, sum_octNorm hχ (by rw [mul_comm]; exact hb')]
    ring
  · obtain ⟨ν, hν⟩ := hx.exists_right_inv
    have hu : (β * (γ * ν) - 1) * octNorm x = 1 := by
      linear_combination h + β * γ * hν
    rw [Fintype.sum_prod_type]
    have : ∀ y : Oct R, ∑ z : Oct R, χ (BH β γ x y z) =
        ∑ z : Oct R, χ (β * octNorm y + γ * ν * octNorm z - octTr (octMul y z)) := by
      intro y
      rw [← Equiv.sum_comp (eR x ν hν)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← BH2 β γ ν x y z hν]; rfl
    simp_rw [this]
    rw [← Fintype.sum_prod_type' (fun y z => χ (β * octNorm y + γ * ν * octNorm z - octTr (octMul y z))),
      ← Equiv.sum_comp eOO, Fintype.sum_prod_type]
    have H8 := H hχ (fOO β (γ * ν)) (fOO_zero β (γ * ν) _ hu)
    rw [Fintype.card_fin] at H8
    rw [← H8]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun P _ => ?_
    congr 1
    simp [eOO, fOO, octNorm, octMul, octTr, dotProduct, Fin.sum_univ_succ]
    ring

lemma sum_Mix (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ A : Mix R, χ (trMix A - nMix A) = (Fintype.card R : ℂ) ^ 3 * Kl χ := by
  have := G (ι := Fin 2) (W := Unit) hχ hloc (fun _ _ _ _ _ => 0) 0 (by intros; simp)
  rw [Fintype.card_fin] at this
  rw [← Equiv.sum_comp eMix, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨b, c, p, q, w, α⟩ := x
  congr 1
  simp [eMix, trMix, nMix, pf4, Fin.sum_univ_succ]
  ring

lemma sum_Mat (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ A : Mat3 R, χ (trMat3 A - nMat3 A) = (Fintype.card R : ℂ) ^ 4 * Kl χ := by
  have := G (ι := Fin 1) (W := (Fin 2 → R) × (Fin 2 → R)) hχ hloc
    (fun b c p q w => w.2 0 * (w.1 0 * c - p 0 * w.1 1) + w.2 1 * (b * w.1 1 - w.1 0 * q 0)) 2 (by
      intro b c p q h
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at h
      have H2 := H hχ (fun w : Fin 2 → R => ![w 0 * c - p 0 * w 1, b * w 1 - w 0 * q 0]) (by
        intro w
        constructor
        · intro hw
          have E0 : w 0 * c - p 0 * w 1 = 0 := congrFun hw 0
          have E1 : b * w 1 - w 0 * q 0 = 0 := congrFun hw 1
          have w0 : w 0 = 0 := by linear_combination b * E0 + p 0 * E1 - w 0 * h
          have w1 : w 1 = 0 := by linear_combination q 0 * E0 + c * E1 - w 1 * h
          funext i; fin_cases i <;> assumption
        · rintro rfl; funext i; fin_cases i <;> simp)
      rw [Fintype.card_fin] at H2
      rw [← H2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      congr 1
      simp [Fin.sum_univ_succ])
  rw [Fintype.card_fin] at this
  rw [← Equiv.sum_comp eMat, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨b, c, p, q, w, α⟩ := x
  congr 1
  simp [eMat, trMat3, nMat3, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

lemma sum_Alt (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ A : Alt6 R, χ (trAlt6 A - pf6 A) = (Fintype.card R : ℂ) ^ 7 * Kl χ := by
  have := G (ι := Fin 2) (W := (Fin 4 → R) × (Fin 4 → R)) hχ hloc
    (fun b c p q w => ∑ i, w.2 i * (![-(c * w.1 3 - q 1 * w.1 2 + w.1 1 * q 0),
      p 1 * w.1 3 - b * w.1 2 + w.1 0 * q 0, -(-p 0 * w.1 3 - b * w.1 1 + w.1 0 * q 1),
      -p 0 * w.1 2 - p 1 * w.1 1 + w.1 0 * c] : Fin 4 → R) i) 4 (by
      intro b c p q h
      simp only [Fin.sum_univ_two] at h
      have H2 := H hχ (fun s : Fin 4 → R => ![-(c * s 3 - q 1 * s 2 + s 1 * q 0),
        p 1 * s 3 - b * s 2 + s 0 * q 0, -(-p 0 * s 3 - b * s 1 + s 0 * q 1),
        -p 0 * s 2 - p 1 * s 1 + s 0 * c]) (by
        intro s
        constructor
        · intro hw
          have E0 : -(c * s 3 - q 1 * s 2 + s 1 * q 0) = 0 := congrFun hw 0
          have E1 : p 1 * s 3 - b * s 2 + s 0 * q 0 = 0 := congrFun hw 1
          have E2 : -(-p 0 * s 3 - b * s 1 + s 0 * q 1) = 0 := congrFun hw 2
          have E3 : -p 0 * s 2 - p 1 * s 1 + s 0 * c = 0 := congrFun hw 3
          have s0 : s 0 = 0 := by linear_combination -p 0 * E1 + p 1 * E2 + b * E3 - s 0 * h
          have s1 : s 1 = 0 := by linear_combination p 0 * E0 + c * E2 + q 1 * E3 - s 1 * h
          have s2 : s 2 = 0 := by linear_combination -p 1 * E0 - c * E1 + q 0 * E3 - s 2 * h
          have s3 : s 3 = 0 := by linear_combination -b * E0 - q 1 * E1 - q 0 * E2 - s 3 * h
          funext i; fin_cases i <;> assumption
        · rintro rfl; funext i; fin_cases i <;> simp)
      rw [Fintype.card_fin] at H2
      rw [← H2, Fintype.sum_prod_type])
  rw [Fintype.card_fin] at this
  rw [← Equiv.sum_comp eAlt, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨b, c, p, q, ⟨s, r⟩, α⟩ := x
  congr 1
  simp [eAlt, trAlt6, pf6, pf4, Fin.sum_univ_succ]
  ring

lemma sum_Herm (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ A : Herm3 R, χ (trHerm3 A - nHerm3 A) = (Fintype.card R : ℂ) ^ 13 * Kl χ := by
  have := G (ι := Fin 4) (W := Oct R × Oct R) hχ hloc
    (fun b c p q w => BH b c (eOct (p, q)) w.1 w.2) 8 (by
      intro b c p q h
      rw [← octNorm_eOct] at h
      exact sum_BH hχ hloc b c _ h)
  rw [Fintype.card_fin] at this
  rw [← Equiv.sum_comp eHerm, ← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨b, c, p, q, ⟨y, z⟩, α⟩ := x
  congr 1
  simp only [eHerm, Equiv.coe_fn_mk, trHerm3, nHerm3, BH, ← octNorm_eOct]
  ring

lemma sum_Alt_FJ (hχ : χ.IsPrimitive) (hloc : ∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) :
    ∑ A : Alt6 R, (if A.2.2.1 = 0 then χ (trAlt6 A - pf6 A) else 0) = (Fintype.card R : ℂ) ^ 7 * Kl χ := by
  have h1 : ∀ (x : R) (r : Fin 4 → R) (D : Alt4 R),
      trAlt6 (x, r, (0 : Fin 4 → R), D) - pf6 (x, r, (0 : Fin 4 → R), D) = trMix (x, D) - nMix (x, D) := by
    intro x r D
    obtain ⟨a12, a13, a14, a23, a24, a34⟩ := D
    simp [trAlt6, pf6, trMix, nMix, pf4]
  have h2 : ∑ A : Alt6 R, (if A.2.2.1 = 0 then χ (trAlt6 A - pf6 A) else 0) =
      ∑ x : R, ∑ r : Fin 4 → R, ∑ D : Alt4 R, χ (trMix (x, D) - nMix (x, D)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), h1]
  rw [h2]
  have h3 := sum_Mix hχ hloc
  rw [Fintype.sum_prod_type] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, h3]
  push_cast; ring

lemma sum_Mix_FJ (hχ : χ.IsPrimitive) :
    ∑ A : Mix R, (if A.2.2.2.2.2.1 = 0 ∧ A.2.2.2.2.2.2 = 0 then χ (trMix A - nMix A) else 0) =
      (Fintype.card R : ℂ) ^ 3 * Kl χ := by
  have h2 : ∑ A : Mix R, (if A.2.2.2.2.2.1 = 0 ∧ A.2.2.2.2.2.2 = 0 then χ (trMix A - nMix A) else 0) =
      ∑ x : R, ∑ _a : R, ∑ _b : R, ∑ c : R, ∑ d : R, χ (x + (c + d) - x * (c * d)) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp_rw [ite_and]
    rw [Finset.sum_comm]
    simp [trMix, nMix, pf4]
  rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ c : R, ∑ x : R, ∑ d : R, χ (x + (c + d) - x * (c * d)) =
      (Fintype.card R : ℂ) * ∑ d : R, if c * d = 1 then χ (c + d) else 0 := by
    intro c
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : ∀ x : R, χ (x + (c + d) - x * (c * d)) = χ (x * (1 - c * d)) * χ (c + d) := by
      intro x
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [e]
    rw [← Finset.sum_mul, F1 hχ]
    by_cases h : c * d = 1
    · rw [if_pos h, if_pos (by rw [h, sub_self])]
    · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.mp h').symm)]; ring
  simp_rw [h3]
  rw [← Finset.mul_sum, Kl]
  ring

end Models

section Analytic
open MeasureTheory

/-- `i` embeds the integral points into the ambient space, `p` reduces them; all fibres have volume `c`. -/
structure Red {X Z T : Type} [MeasureSpace X] (i : Z → X) (p : Z → T) (c : ENNReal) : Prop where
  inj : Function.Injective i
  meas : ∀ t, MeasurableSet (i '' (p ⁻¹' {t}))
  vol : ∀ t, volume (i '' (p ⁻¹' {t})) = c

lemma Red.prod {X Z T X' Z' T' : Type} [MeasureSpace X] [MeasureSpace X'] [SFinite (volume : Measure X)]
    [SFinite (volume : Measure X')]
    {i : Z → X} {p : Z → T} {c : ENNReal} {i' : Z' → X'} {p' : Z' → T'} {c' : ENNReal}
    (h : Red i p c) (h' : Red i' p' c') : Red (Prod.map i i') (Prod.map p p') (c * c') := by
  have e : ∀ t : T × T', Prod.map i i' '' (Prod.map p p' ⁻¹' {t}) =
      (i '' (p ⁻¹' {t.1})) ×ˢ (i' '' (p' ⁻¹' {t.2})) := by
    rintro ⟨t, t'⟩
    rw [← Set.prodMap_image_prod]
    congr 1
    ext ⟨a, b⟩
    simp
  refine ⟨h.inj.prodMap h'.inj, fun t => ?_, fun t => ?_⟩
  · rw [e]; exact (h.meas _).prod (h'.meas _)
  · rw [e, Measure.volume_eq_prod, Measure.prod_prod, h.vol, h'.vol]

lemma Red.pi {X Z T : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)] {i : Z → X} {p : Z → T}
    {c : ENNReal} (h : Red i p c) (k : ℕ) :
    Red (fun (z : Fin k → Z) j => i (z j)) (fun (z : Fin k → Z) j => p (z j)) (c ^ k) := by
  have e : ∀ t : Fin k → T, (fun (z : Fin k → Z) j => i (z j)) '' ((fun (z : Fin k → Z) j => p (z j)) ⁻¹' {t}) =
      Set.pi Set.univ (fun j => i '' (p ⁻¹' {t j})) := by
    intro t
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨z, hz, rfl⟩ j
      exact ⟨z j, congrFun hz j, rfl⟩
    · intro hx
      choose z hz hz' using hx
      exact ⟨z, funext hz, funext hz'⟩
  refine ⟨fun z z' hz => funext fun j => h.inj (congrFun hz j), fun t => ?_, fun t => ?_⟩
  · rw [e]; exact MeasurableSet.univ_pi fun j => h.meas _
  · rw [e, volume_pi_pi]
    simp [h.vol]

lemma Red.integral {X Z T : Type} [MeasureSpace X] [Fintype T] {i : Z → X} {p : Z → T} {c : ENNReal}
    (h : Red i p c) (hc : c ≠ ⊤) (g : X → ℂ) (G : T → ℂ) (h1 : ∀ z, g (i z) = G (p z))
    (h0 : ∀ x, x ∉ Set.range i → g x = 0) : ∫ x, g x = (c.toReal : ℂ) * ∑ t, G t := by
  classical
  have e : g = fun x => ∑ t, Set.indicator (i '' (p ⁻¹' {t})) (fun _ => G t) x := by
    funext x
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hx
      rw [h1, Finset.sum_eq_single (p z)]
      · rw [Set.indicator_of_mem (show i z ∈ i '' (p ⁻¹' {p z}) from ⟨z, rfl, rfl⟩)]
      · intro t _ ht
        rw [Set.indicator_of_notMem]
        rintro ⟨z', hz', hzz⟩
        rw [h.inj hzz] at hz'
        exact ht hz'.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [h0 x hx, Finset.sum_eq_zero]
      intro t _
      rw [Set.indicator_of_notMem]
      rintro ⟨z', _, hzz⟩
      exact hx ⟨z', hzz⟩
  rw [e, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_indicator_const _ (h.meas t), Measure.real, h.vol]
    simp
  · intro t _
    exact (integrable_indicator_iff (h.meas t)).mpr
      (integrableOn_const (by rw [h.vol]; exact hc) (by simp))

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- The ring of integers. -/
def OO (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    change ‖x‖ ≤ 1 at hx; change ‖y‖ ≤ 1 at hy; change ‖x * y‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := by intro x hx; simpa using hx

lemma exists_red [LocallyCompactSpace F] (ψ : AddChar F ℂ) (hψ : IsUnramified ψ) (a : F) (ha : a ≠ 0)
    (ha1 : ‖a‖ ≤ 1) :
    ∃ (R : Type) (_ : CommRing R) (_ : Fintype R) (_ : DecidableEq R) (mk : OO F →+* R) (χ : AddChar R ℂ),
      Function.Surjective mk ∧ (∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖a‖) ∧
      (∀ x : OO F, χ (mk x) = ψ ((x : F) / a)) ∧ χ.IsPrimitive ∧
      (∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) := by
  classical
  haveI : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let aO : OO F := ⟨a, ha1⟩
  let I : Ideal (OO F) := Ideal.span {aO}
  have hmem : ∀ x : OO F, x ∈ I ↔ ‖(x : F)‖ ≤ ‖a‖ := by
    intro x
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩
      show ‖(y : F) * a‖ ≤ ‖a‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) y.2
    · intro hx
      refine ⟨⟨(x : F) / a, ?_⟩, ?_⟩
      · show ‖(x : F) / a‖ ≤ 1
        rw [norm_div, div_le_one hapos]; exact hx
      · apply Subtype.ext
        show (x : F) / a * a = x
        field_simp
  haveI : CompactSpace (OO F) := by
    have : IsCompact ({x : F | ‖x‖ ≤ 1}) := by
      have h := isCompact_closedBall (0 : F) 1
      convert h using 1
      ext x; simp
    exact isCompact_iff_compactSpace.mp this
  haveI hfin : Finite (OO F ⧸ I) := by
    refine AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup ?_
    have : (I.toAddSubgroup : Set (OO F)) = (fun x : OO F => (x : F)) ⁻¹' {x : F | ‖x‖ ≤ ‖a‖} := by
      ext x; exact hmem x
    rw [this]
    refine IsOpen.preimage continuous_subtype_val ?_
    have h := IsUltrametricDist.isOpen_closedBall (0 : F) hapos.ne'
    convert h using 1
    ext x; simp
  have hmk : ∀ x y : OO F, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ ‖(x : F) - y‖ ≤ ‖a‖ := by
    intro x y
    rw [Ideal.Quotient.eq, hmem]; rfl
  let s : (OO F ⧸ I) → OO F := Function.surjInv Ideal.Quotient.mk_surjective
  have hs : ∀ r, Ideal.Quotient.mk I (s r) = r := Function.surjInv_eq _
  have hψeq : ∀ x y : OO F, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y → ψ ((x : F) / a) = ψ ((y : F) / a) := by
    intro x y h
    have h1 := (hmk x y).mp h
    have h2 : ψ (((x : F) - y) / a) = 1 := by
      apply hψ.1
      rw [norm_div, div_le_one hapos]; exact h1
    have h3 : (x : F) / a = ((x : F) - y) / a + (y : F) / a := by ring
    rw [h3, AddChar.map_add_eq_mul, h2, one_mul]
  let χ : AddChar (OO F ⧸ I) ℂ :=
    { toFun := fun r => ψ ((s r : F) / a)
      map_zero_eq_one' := by
        have := hψeq (s 0) 0 (by rw [hs, map_zero])
        rw [this]; simp
      map_add_eq_mul' := by
        intro r r'
        have := hψeq (s (r + r')) (s r + s r') (by rw [hs, map_add, hs, hs])
        show ψ _ = ψ _ * ψ _
        rw [this, ← AddChar.map_add_eq_mul]
        congr 1
        push_cast; ring }
  have hχ : ∀ x : OO F, χ (Ideal.Quotient.mk I x) = ψ ((x : F) / a) := by
    intro x
    exact hψeq _ _ (hs _)
  have hunit : ∀ x : OO F, ‖(x : F)‖ = 1 → IsUnit (Ideal.Quotient.mk I x) := by
    intro x hx
    apply IsUnit.map
    have hx0 : (x : F) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
    refine IsUnit.of_mul_eq_one (⟨(x : F)⁻¹, ?_⟩ : OO F) ?_
    · show ‖(x : F)⁻¹‖ ≤ 1
      rw [norm_inv, hx, inv_one]
    · apply Subtype.ext
      show (x : F) * (x : F)⁻¹ = 1
      exact mul_inv_cancel₀ hx0
  refine ⟨OO F ⧸ I, inferInstance, Fintype.ofFinite _, Classical.decEq _, Ideal.Quotient.mk I, χ,
    Ideal.Quotient.mk_surjective, hmk, hχ, ?_, ?_⟩
  · intro r hr h1
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hx : ‖a‖ < ‖(x : F)‖ := by
      by_contra h
      exact hr (Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem x).mpr (not_lt.mp h)))
    have hx0 : (x : F) ≠ 0 := norm_pos_iff.mp (hapos.trans hx)
    obtain ⟨_, w, hw0, hw1, hw, x0, hx0', hx1⟩ := hψ
    have hb : ‖a / (x : F)‖ ≤ ‖w‖ := by
      apply hw
      rw [norm_div, div_lt_one (hapos.trans hx)]; exact hx
    have hy : ‖a / (x : F) * (w⁻¹ * x0)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_inv]
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc ‖a / (x : F)‖ * (‖w‖⁻¹ * ‖x0‖) ≤ ‖w‖ * (‖w‖⁻¹ * 1) := by gcongr
        _ = 1 := by field_simp
    have h2 := DFunLike.congr_fun h1 (Ideal.Quotient.mk I ⟨a / (x : F) * (w⁻¹ * x0), hy⟩)
    rw [AddChar.mulShift_apply, ← map_mul, hχ, AddChar.one_apply] at h2
    apply hx1
    rw [← h2]
    congr 1
    show w⁻¹ * x0 = (x : F) * (a / (x : F) * (w⁻¹ * x0)) / a
    field_simp
  · intro u v huv
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hv : v = Ideal.Quotient.mk I (1 - x) := by
      rw [map_sub, map_one]; exact eq_sub_of_add_eq' huv
    by_cases hx : ‖(x : F)‖ = 1
    · exact Or.inl (hunit x hx)
    · right
      rw [hv]
      apply hunit
      have hlt : ‖(x : F)‖ < 1 := lt_of_le_of_ne x.2 hx
      show ‖(1 : F) - x‖ = 1
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : F)) (y := -(x : F))
        (by rw [norm_one, norm_neg]; exact hlt.ne')
      rw [sub_eq_add_neg, this, norm_one, norm_neg, max_eq_left hlt.le]


structure RedI {X Z T : Type} [NormedAddCommGroup X] [MeasureSpace X] (i : Z → X) (p : Z → T) (c : ENNReal) :
    Prop where
  red : Red i p c
  rng : ∀ x, ‖x‖ ≤ 1 ↔ x ∈ Set.range i
  sf : SigmaFinite (volume : Measure X)

lemma RedI.prod {X Z T X' Z' T' : Type} [NormedAddCommGroup X] [NormedAddCommGroup X'] [MeasureSpace X]
    [MeasureSpace X'] {i : Z → X} {p : Z → T} {c : ENNReal} {i' : Z' → X'} {p' : Z' → T'} {c' : ENNReal}
    (h : RedI i p c) (h' : RedI i' p' c') : RedI (Prod.map i i') (Prod.map p p') (c * c') := by
  have := h.sf
  have := h'.sf
  refine ⟨h.red.prod h'.red, fun x => ?_, ?_⟩
  · rw [Prod.norm_def, max_le_iff, h.rng, h'.rng, Set.range_prodMap, Set.mem_prod]
  · rw [Measure.volume_eq_prod]; infer_instance

lemma RedI.pi {X Z T : Type} [NormedAddCommGroup X] [MeasureSpace X] {i : Z → X} {p : Z → T}
    {c : ENNReal} (h : RedI i p c) (k : ℕ) :
    RedI (fun (z : Fin k → Z) j => i (z j)) (fun (z : Fin k → Z) j => p (z j)) (c ^ k) := by
  have := h.sf
  refine ⟨h.red.pi k, fun x => ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    simp_rw [h.rng]
    constructor
    · intro hx
      choose z hz using hx
      exact ⟨z, funext hz⟩
    · rintro ⟨z, rfl⟩ j
      exact ⟨z j, rfl⟩
  · rw [volume_pi]; infer_instance

section maps
variable {S S' : Type}
def mapV {k : ℕ} (f : S → S') : (Fin k → S) → (Fin k → S') := fun z j => f (z j)
def mapMat (f : S → S') : Mat3 S → Mat3 S' := fun z j => mapV f (z j)
def mapAlt4 (f : S → S') : Alt4 S → Alt4 S' :=
  Prod.map f (Prod.map f (Prod.map f (Prod.map f (Prod.map f f))))
def mapMix (f : S → S') : Mix S → Mix S' := Prod.map f (mapAlt4 f)
def mapAlt6 (f : S → S') : Alt6 S → Alt6 S' := Prod.map f (Prod.map (mapV f) (Prod.map (mapV f) (mapAlt4 f)))
def mapOct (f : S → S') : Oct S → Oct S' := Prod.map f (Prod.map (mapV f) (Prod.map (mapV f) f))
def mapHerm (f : S → S') : Herm3 S → Herm3 S' :=
  Prod.map f (Prod.map f (Prod.map f (Prod.map (mapOct f) (Prod.map (mapOct f) (mapOct f)))))

variable [CommRing S] [CommRing S'] (f : S →+* S')

lemma nat_Mat (A : Mat3 S) : trMat3 (mapMat f A) - nMat3 (mapMat f A) = f (trMat3 A - nMat3 A) := by
  simp [trMat3, nMat3, mapMat, mapV, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_succ]

lemma nat_Mix (A : Mix S) : trMix (mapMix f A) - nMix (mapMix f A) = f (trMix A - nMix A) := by
  obtain ⟨x, a12, a13, a14, a23, a24, a34⟩ := A
  simp [trMix, nMix, pf4, mapMix, mapAlt4]

lemma nat_Alt (A : Alt6 S) : trAlt6 (mapAlt6 f A) - pf6 (mapAlt6 f A) = f (trAlt6 A - pf6 A) := by
  obtain ⟨x, r, s, a12, a13, a14, a23, a24, a34⟩ := A
  simp [trAlt6, pf6, pf4, mapAlt6, mapAlt4, mapV]

lemma nat_Herm (A : Herm3 S) : trHerm3 (mapHerm f A) - nHerm3 (mapHerm f A) = f (trHerm3 A - nHerm3 A) := by
  obtain ⟨α, β, γ, ⟨xa, xu, xv, xb⟩, ⟨ya, yu, yv, yb⟩, ⟨za, zu, zv, zb⟩⟩ := A
  simp [trHerm3, nHerm3, mapHerm, mapOct, mapV, octMul, octNorm, octTr, dotProduct, cross_apply,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ]
end maps

section Local
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [MeasureSpace F] [BorelSpace F]
  [(volume : Measure F).IsAddHaarMeasure]

lemma norm_coe_le (x : OO F) : ‖(x : F)‖ ≤ 1 := x.2

lemma vol_ball (x0 : F) (r : ℝ) : volume {y : F | ‖y - x0‖ ≤ r} = volume {y : F | ‖y‖ ≤ r} := by
  have := measure_preimage_add_right (volume : Measure F) (-x0) {y : F | ‖y‖ ≤ r}
  rw [← this]
  congr 1
  ext y
  simp [sub_eq_add_neg]

lemma meas_ball (x0 : F) (r : ℝ) : MeasurableSet {y : F | ‖y - x0‖ ≤ r} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma nabs_eq (x : F) (hx : x ≠ 0) : nabs x = (volume {y : F | ‖y‖ ≤ ‖x‖}).toReal := by
  unfold nabs
  congr 2
  ext y
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ‖x * z‖ ≤ ‖x‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  · intro hy
    refine ⟨y / x, ?_, ?_⟩
    · show ‖y / x‖ ≤ 1
      rw [norm_div, div_le_one hp]; exact hy
    · show x * (y / x) = y
      field_simp

lemma charInt_of_le {X : Type} [Norm X] {x : X} (h : ‖x‖ ≤ 1) : charInt x = 1 :=
  Set.indicator_of_mem (s := {x : X | ‖x‖ ≤ 1}) h _

lemma charInt_of_not {X : Type} [Norm X] {x : X} (h : ¬ ‖x‖ ≤ 1) : charInt x = 0 :=
  Set.indicator_of_notMem (s := {x : X | ‖x‖ ≤ 1}) h _

lemma charInt_congr {X X' : Type} [Norm X] [Norm X'] {x : X} {x' : X'} (h : ‖x‖ ≤ 1 ↔ ‖x'‖ ≤ 1) :
    charInt x = charInt x' := by
  by_cases h' : ‖x‖ ≤ 1
  · rw [charInt_of_le h', charInt_of_le (h.mp h')]
  · rw [charInt_of_not h', charInt_of_not (fun h1 => h' (h.mpr h1))]

lemma integral_charInt (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) : ∫ x : F, charInt x = 1 := by
  have hm : MeasurableSet {x : F | ‖x‖ ≤ 1} := by simpa using meas_ball (0 : F) 1
  have : (fun x : F => charInt x) = Set.indicator {x : F | ‖x‖ ≤ 1} (fun _ => (1 : ℂ)) := by
    funext x; rfl
  rw [this, integral_indicator_const _ hm, Measure.real, hvol]
  simp

lemma integral_charInt_pi [LocallyCompactSpace F] (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (k : ℕ) :
    ∫ x : Fin k → F, charInt x = 1 := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hm : MeasurableSet {x : F | ‖x‖ ≤ 1} := by simpa using meas_ball (0 : F) 1
  have e : {x : Fin k → F | ‖x‖ ≤ 1} = Set.pi Set.univ (fun _ => {x : F | ‖x‖ ≤ 1}) := by
    ext x
    simp [pi_norm_le_iff_of_nonneg]
  have : (fun x : Fin k → F => charInt x) = Set.indicator {x : Fin k → F | ‖x‖ ≤ 1} (fun _ => (1 : ℂ)) := by
    funext x; rfl
  rw [this, integral_indicator_const _ (by rw [e]; exact MeasurableSet.univ_pi fun _ => hm), Measure.real, e,
    volume_pi_pi]
  simp [hvol]

lemma charSL_upper (x : F) : charSL (upper x) = charInt x := by
  unfold charSL charInt
  rw [Set.indicator_apply, Set.indicator_apply]
  congr 1
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp [upper, Fin.forall_fin_two]

lemma charSL_negUpper (x : F) : charSL (negUpper x) = charInt x := by
  unfold charSL charInt
  rw [Set.indicator_apply, Set.indicator_apply]
  congr 1
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp [negUpper, Fin.forall_fin_two]

lemma orbJPlus_eq (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (ψ : AddChar F ℂ) (hψ : IsUnramified ψ) :
    orbJPlus ψ charSL = 1 := by
  unfold orbJPlus
  rw [← integral_charInt hvol]
  congr 1; funext x
  rw [charSL_upper]
  by_cases h : ‖x‖ ≤ 1
  · rw [hψ.1 x h, mul_one]
  · rw [charInt_of_not h, zero_mul]

lemma orbJMinus_eq (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (ψ : AddChar F ℂ) (hψ : IsUnramified ψ) :
    orbJMinus ψ charSL = 1 := by
  unfold orbJMinus
  rw [← integral_charInt hvol]
  congr 1; funext x
  rw [charSL_negUpper]
  by_cases h : ‖x‖ ≤ 1
  · rw [hψ.1 x h, mul_one]
  · rw [charInt_of_not h, zero_mul]

lemma charSL_mul (a : Fˣ) (x y : F) : charSL (upper x * weyl a * upper y) =
    if (‖x * a‖ ≤ 1 ∧ ‖x * a * y - (a : F)⁻¹‖ ≤ 1) ∧ ‖(a : F)‖ ≤ 1 ∧ ‖(a : F) * y‖ ≤ 1 then 1 else 0 := by
  have e : (upper x * weyl a * upper y).1 = !![x * a, x * a * y - (a : F)⁻¹; (a : F), (a : F) * y] := by
    show (!![1, x; 0, 1] * !![0, -((a⁻¹ : Fˣ) : F); (a : F), 0] * !![1, y; 0, 1] : Matrix _ _ F) = _
    simp [Matrix.mul_fin_two, sub_eq_add_neg, add_comm]
  unfold charSL
  rw [Set.indicator_apply]
  congr 1
  rw [Set.mem_ofPred_eq, e]
  simp [Fin.forall_fin_two]

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {mk : OO F →+* R} {χ : AddChar R ℂ} {ψ : AddChar F ℂ}

lemma red_base [LocallyCompactSpace F] (hs : Function.Surjective mk) {a : F}
    (hmk : ∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖a‖) (ha1 : ‖a‖ ≤ 1) :
    RedI (⇑(OO F).subtype) (⇑mk) (volume {y : F | ‖y‖ ≤ ‖a‖}) := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have e : ∀ x0 : OO F, (⇑(OO F).subtype) '' (⇑mk ⁻¹' {mk x0}) = {y : F | ‖y - x0‖ ≤ ‖a‖} := by
    intro x0
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmk z x0).mp hz
    · intro hy
      have hy1 : ‖y‖ ≤ 1 := by
        have h := IsUltrametricDist.norm_add_le_max (y - x0) (x0 : F)
        rw [sub_add_cancel] at h
        exact h.trans (max_le ((show ‖y - x0‖ ≤ ‖a‖ from hy).trans ha1) x0.2)
      exact ⟨⟨y, hy1⟩, (hmk ⟨y, hy1⟩ x0).mpr hy, rfl⟩
  refine ⟨⟨Subtype.val_injective, fun t => ?_, fun t => ?_⟩, fun x => ?_, inferInstance⟩
  · obtain ⟨x0, rfl⟩ := hs t
    rw [e]; exact meas_ball _ _
  · obtain ⟨x0, rfl⟩ := hs t
    rw [e]; exact vol_ball _ _
  · constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨z, rfl⟩; exact z.2

lemma red_J (hs : Function.Surjective mk) {a : F} (ha : a ≠ 0) (ha1 : ‖a‖ ≤ 1)
    (hmk : ∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖a‖) :
    Red (fun z : OO F => a⁻¹ * (z : F)) (⇑mk) (volume {y : F | ‖y‖ ≤ 1}) := by
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have key : ∀ y x0 : F, ‖a * y - x0‖ ≤ ‖a‖ ↔ ‖y - a⁻¹ * x0‖ ≤ 1 := by
    intro y x0
    have : a * y - x0 = a * (y - a⁻¹ * x0) := by field_simp
    rw [this, norm_mul]
    constructor
    · intro h; exact le_of_mul_le_mul_left (by simpa using h) hp
    · intro h; exact mul_le_of_le_one_right (norm_nonneg _) h
  have e : ∀ x0 : OO F, (fun z : OO F => a⁻¹ * (z : F)) '' (⇑mk ⁻¹' {mk x0}) = {y : F | ‖y - a⁻¹ * x0‖ ≤ 1} := by
    intro x0
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      show ‖a⁻¹ * (z : F) - a⁻¹ * x0‖ ≤ 1
      rw [← key, mul_inv_cancel_left₀ ha]
      exact (hmk z x0).mp hz
    · intro hy
      have hy' := (key y x0).mpr hy
      have hy1 : ‖a * y‖ ≤ 1 := by
        have h := IsUltrametricDist.norm_add_le_max (a * y - x0) (x0 : F)
        rw [sub_add_cancel] at h
        exact h.trans (max_le (hy'.trans ha1) x0.2)
      exact ⟨⟨a * y, hy1⟩, (hmk ⟨a * y, hy1⟩ x0).mpr hy', inv_mul_cancel_left₀ ha y⟩
  refine ⟨fun z z' h => Subtype.ext (mul_left_cancel₀ (inv_ne_zero ha) h), fun t => ?_, fun t => ?_⟩
  · obtain ⟨x0, rfl⟩ := hs t
    rw [e]; exact meas_ball _ _
  · obtain ⟨x0, rfl⟩ := hs t
    rw [e]; exact vol_ball _ _

lemma orbJ_eq (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (hs : Function.Surjective mk) (a : Fˣ)
    (hmk : ∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖(a : F)‖)
    (hχ : ∀ x : OO F, χ (mk x) = ψ ((x : F) / a)) (ha1 : ‖(a : F)‖ ≤ 1) :
    orbJ ψ charSL a = Kl χ := by
  have ha : (a : F) ≠ 0 := a.ne_zero
  have hp : 0 < ‖(a : F)‖ := norm_pos_iff.mpr ha
  have hr := red_J hs ha ha1 hmk
  rw [hvol] at hr
  unfold orbJ
  rw [hr.integral ENNReal.one_ne_top _ (fun u => ∑ v : R, if u * v = 1 then χ (u + v) else 0)]
  · simp [Kl]
  · intro z1
    rw [hr.integral ENNReal.one_ne_top _ (fun v => if mk z1 * v = 1 then χ (mk z1 + v) else 0)]
    · simp
    · intro z2
      rw [charSL_mul]
      have c1 : (a : F)⁻¹ * (z1 : F) * a = z1 := by field_simp
      have c2 : (a : F) * ((a : F)⁻¹ * (z2 : F)) = z2 := by field_simp
      have c3 : (z1 : F) * ((a : F)⁻¹ * z2) - (a : F)⁻¹ = (a : F)⁻¹ * ((z1 : F) * z2 - 1) := by ring
      have c4 : ‖(a : F)⁻¹ * ((z1 : F) * z2 - 1)‖ ≤ 1 ↔ mk z1 * mk z2 = 1 := by
        rw [← map_mul, ← map_one mk, hmk, norm_mul, norm_inv, inv_mul_le_one₀ hp]
        rfl
      have c5 : ψ ((a : F)⁻¹ * (z1 : F) + (a : F)⁻¹ * (z2 : F)) = χ (mk z1 + mk z2) := by
        rw [← map_add, hχ]
        congr 1
        push_cast; ring
      simp only [c1, c2, c3, c4, c5]
      have h1 : ‖(z1 : F)‖ ≤ 1 := z1.2
      have h2 : ‖(z2 : F)‖ ≤ 1 := z2.2
      simp [h1, h2, ha1]
    · intro y hy
      rw [charSL_mul, if_neg, zero_mul]
      rintro ⟨-, -, h⟩
      exact hy ⟨⟨_, h⟩, inv_mul_cancel_left₀ ha y⟩
  · intro x hx
    have : ∀ y, charSL (upper x * weyl a * upper y) * ψ (x + y) = 0 := by
      intro y
      rw [charSL_mul, if_neg, zero_mul]
      rintro ⟨⟨h, -⟩, -⟩
      refine hx ⟨⟨_, h⟩, ?_⟩
      show (a : F)⁻¹ * (x * a) = x
      field_simp
    simp_rw [this]
    simp

lemma orbJ_zero (a : Fˣ) (ha1 : ¬ ‖(a : F)‖ ≤ 1) : orbJ ψ charSL a = 0 := by
  have : ∀ x y, charSL (upper x * weyl a * upper y) * ψ (x + y) = 0 := by
    intro x y
    rw [charSL_mul, if_neg, zero_mul]
    rintro ⟨-, h, -⟩
    exact ha1 h
  unfold orbJ
  simp_rw [this]
  simp

lemma charInt_pair {X : Type} [NormedAddCommGroup X] {a : F} (ha1 : ‖a‖ ≤ 1) (A : X) :
    charInt (a, A) = charInt A := by
  apply charInt_congr
  rw [Prod.norm_def, max_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha1, h⟩⟩

lemma charInt_pair_zero {X : Type} [NormedAddCommGroup X] {a : F} (ha1 : ¬ ‖a‖ ≤ 1) (A : X) :
    charInt (a, A) = 0 := by
  apply charInt_of_not
  rw [Prod.norm_def, max_le_iff]
  exact fun h => ha1 h.1

lemma orbI_eq {J JO JR : Type} [NormedAddCommGroup J] [MeasureSpace J] [Fintype JR] {iJ : JO → J} {pJ : JO → JR}
    {c : ENNReal} (hJ : RedI iJ pJ c) (hc : c ≠ ⊤) {a : F} (ha1 : ‖a‖ ≤ 1)
    (hχ : ∀ x : OO F, χ (mk x) = ψ ((x : F) / a)) (tr N : J → F) (PO : JO → OO F) (PR : JR → R)
    (h1 : ∀ z, tr (iJ z) - N (iJ z) = (OO F).subtype (PO z)) (h2 : ∀ z, PR (pJ z) = mk (PO z)) :
    orbI ψ tr N charInt a = (c.toReal : ℂ) * ∑ A, χ (PR A) := by
  unfold orbI
  refine hJ.red.integral hc _ _ (fun z => ?_) (fun x hx => ?_)
  · rw [charInt_pair ha1, charInt_of_le ((hJ.rng _).mpr ⟨z, rfl⟩), one_mul, h1, h2, hχ]; rfl
  · rw [charInt_pair ha1, charInt_of_not (fun h => hx ((hJ.rng _).mp h)), zero_mul]

lemma orbIFJ_eq [LocallyCompactSpace F] {J JO JR : Type} [NormedAddCommGroup J] [MeasureSpace J] [Fintype JR]
    {iJ : JO → J} {pJ : JO → JR} {k : ℕ}
    {c : ENNReal} (hJ : RedI iJ pJ c) (hc : c ≠ ⊤) {a : F} (ha : a ≠ 0) (ha1 : ‖a‖ ≤ 1)
    {d : ENNReal} (hb : RedI (⇑(OO F).subtype) (⇑mk) d) (hd : d ≠ ⊤) (hdc : (d.toReal : ℂ) * Fintype.card R = 1)
    (hmk : ∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖a‖)
    (hψ : ∀ x : F, ‖x‖ ≤ 1 → ψ x = 1) (hprim : χ.IsPrimitive) (h2' : ‖(2 : F)‖ = 1)
    (hχ : ∀ x : OO F, χ (mk x) = ψ ((x : F) / a)) (tr N : J → F) (PO : JO → OO F) (PR : JR → R)
    (h1 : ∀ z, tr (iJ z) - N (iJ z) = (OO F).subtype (PO z)) (h2 : ∀ z, PR (pJ z) = mk (PO z))
    (pY : (Fin k → F) → J → F) (pA : J → F) (sO : JO → Fin k → OO F) (s : JR → Fin k → R)
    (h3 : ∀ Y z, pY Y (iJ z) = ∑ i, Y i * (sO z i : F)) (h4 : ∀ z i, s (pJ z) i = mk (sO z i))
    (h5 : ∀ z, (∀ i, ‖(sO z i : F)‖ ≤ ‖a‖) → ‖pA (iJ z)‖ ≤ ‖a‖ ^ 2) :
    orbIFJ ψ tr N pY pA charInt charInt a = (c.toReal : ℂ) * ∑ A, if s A = 0 then χ (PR A) else 0 := by
  unfold orbIFJ
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine hJ.red.integral hc _ _ (fun z => ?_) (fun x hx => ?_)
  · have hbk := hb.pi k
    rw [hbk.red.integral (ENNReal.pow_ne_top hd) _
      (fun Y => χ (PR (pJ z)) * ψ (-(pA (iJ z) / (2 * a ^ 2))) * χ (∑ i, Y i * (-s (pJ z)) i))
      (fun Y => ?_) (fun Y hY => ?_)]
    · rw [← Finset.mul_sum, F4 hprim]
      by_cases hz : s (pJ z) = 0
      · rw [if_pos (by rw [hz, neg_zero]), if_pos hz]
        have hle : ‖pA (iJ z)‖ ≤ ‖a‖ ^ 2 := by
          apply h5
          intro i
          have := congrFun hz i
          rw [h4, Pi.zero_apply, ← map_zero mk, hmk] at this
          simpa using this
        have : ψ (-(pA (iJ z) / (2 * a ^ 2))) = 1 := by
          apply hψ
          rw [norm_neg, norm_div, norm_mul, h2', one_mul, norm_pow, div_le_one (by positivity)]
          exact hle
        rw [this, mul_one, ENNReal.toReal_pow, Fintype.card_fin]
        push_cast
        calc (d.toReal : ℂ) ^ k * (χ (PR (pJ z)) * (Fintype.card R : ℂ) ^ k)
            = χ (PR (pJ z)) * ((d.toReal : ℂ) * Fintype.card R) ^ k := by rw [mul_pow]; ring
          _ = _ := by rw [hdc, one_pow, mul_one]
      · rw [if_neg (by rwa [neg_eq_zero]), if_neg hz]; ring
    · rw [charInt_pair ha1, charInt_of_le ((hJ.rng _).mpr ⟨z, rfl⟩), charInt_of_le ((hbk.rng _).mpr ⟨Y, rfl⟩),
        mul_one, mul_one, h1, h2, h3]
      have e : ∑ i, mk (Y i) * (-s (pJ z)) i = mk (-∑ i, Y i * sO z i) := by
        rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.neg_apply, h4, map_mul, mul_neg]
      rw [e, hχ, hχ, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      simp only [Subring.coe_subtype]
      ring
    · rw [charInt_of_not (fun h => hY ((hbk.rng _).mp h)), mul_zero]
  · rw [charInt_pair ha1, charInt_of_not (fun h => hx ((hJ.rng _).mp h))]
    simp

lemma orbIFJSing_eq [LocallyCompactSpace F] (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (hψ : ∀ x : F, ‖x‖ ≤ 1 → ψ x = 1)
    {J : Type} [NormedAddCommGroup J] {k : ℕ}
    (emb : (Fin k → F) → J) (dot : (Fin k → F) → (Fin k → F) → F)
    (h1 : ∀ r, ‖emb r‖ ≤ 1 ↔ ‖r‖ ≤ 1)
    (h2 : ∀ Y r : Fin k → OO F, ‖2 * dot (fun i => (Y i : F)) (fun i => (r i : F))‖ ≤ 1) :
    orbIFJSing ψ emb dot charInt charInt = 1 := by
  unfold orbIFJSing
  have e : ∀ r Y : Fin k → F, charInt ((0 : F), emb r) * charInt Y * ψ (2 * dot Y r) = charInt r * charInt Y := by
    intro r Y
    rw [charInt_pair (by simp), charInt_congr (h1 r)]
    by_cases hr : ‖r‖ ≤ 1
    · by_cases hY : ‖Y‖ ≤ 1
      · rw [hψ, mul_one]
        have hr' := fun i => (norm_le_pi_norm r i).trans hr
        have hY' := fun i => (norm_le_pi_norm Y i).trans hY
        exact h2 (fun i => ⟨Y i, hY' i⟩) (fun i => ⟨r i, hr' i⟩)
      · rw [charInt_of_not hY]; ring
    · rw [charInt_of_not hr]; ring
  simp_rw [e, integral_const_mul, integral_charInt_pi hvol]
  simp [integral_charInt_pi hvol]

end Local
end Analytic

end FL17837

open MeasureTheory FL17837 OMA.S_arxiv_2310_17837_c2

lemma FL17837.main_aux {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (hvol : volume {x : F | ‖x‖ ≤ 1} = 1) (ψ : AddChar F ℂ) (hψ : IsUnramified ψ) :
    (FundamentalLemma ψ trMat3 nMat3 oneMat3 9 ∧
      FundamentalLemma ψ trMix nMix oneMix 7 ∧
      FundamentalLemma ψ trAlt6 pf6 oneAlt6 15 ∧
      FundamentalLemma ψ trHerm3 nHerm3 oneHerm3 27) ∧
    (‖(2 : F)‖ = 1 →
      FundamentalLemmaFJ ψ trAlt6 pf6 pairY5 pairA5 emb5 dot5 15 ∧
      FundamentalLemmaFJ ψ trMix nMix pairY6 pairA6 emb6 dot6 7) := by
  have jp := orbJPlus_eq hvol ψ hψ
  have jm := orbJMinus_eq hvol ψ hψ
  have zer : ∀ {J : Type} [NormedAddCommGroup J] [MeasureSpace J] (tr N : J → F) (a : F), ¬ ‖a‖ ≤ 1 →
      orbI ψ tr N charInt a = 0 := by
    intro J _ _ tr N a ha
    unfold orbI
    simp_rw [charInt_pair_zero ha]
    simp
  have zerFJ : ∀ {J Y' : Type} [NormedAddCommGroup J] [MeasureSpace J] [NormedAddCommGroup Y'] [MeasureSpace Y']
      (tr N : J → F) (pY : Y' → J → F) (pA : J → F) (a : F), ¬ ‖a‖ ≤ 1 →
      orbIFJ ψ tr N pY pA charInt charInt a = 0 := by
    intro J Y' _ _ _ _ tr N pY pA a ha
    unfold orbIFJ
    simp_rw [charInt_pair_zero ha]
    simp
  -- the basic facts for one a
  have base : ∀ a : Fˣ, ‖(a : F)‖ ≤ 1 → ∃ (R : Type) (_ : CommRing R) (_ : Fintype R) (_ : DecidableEq R)
      (mk : OO F →+* R) (χ : AddChar R ℂ) (d : ENNReal),
      (∀ x y : OO F, mk x = mk y ↔ ‖(x : F) - y‖ ≤ ‖(a : F)‖) ∧
      (∀ x : OO F, χ (mk x) = ψ ((x : F) / a)) ∧ χ.IsPrimitive ∧
      (∀ u v : R, u + v = 1 → IsUnit u ∨ IsUnit v) ∧
      RedI (⇑(OO F).subtype) (⇑mk) d ∧ d ≠ ⊤ ∧ d.toReal = nabs (a : F) ∧
      (d.toReal : ℂ) * Fintype.card R = 1 ∧ orbJ ψ charSL a = Kl χ := by
    intro a ha1
    obtain ⟨R, _, _, _, mk, χ, hs, hmk, hχ, hprim, hloc⟩ := exists_red ψ hψ (a : F) a.ne_zero ha1
    have hr := red_base hs hmk ha1
    have hd : volume {y : F | ‖y‖ ≤ ‖(a : F)‖} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← hvol]
      exact measure_mono (fun y hy => le_trans (show ‖y‖ ≤ ‖(a : F)‖ from hy) ha1)
    refine ⟨R, _, _, _, mk, χ, _, hmk, hχ, hprim, hloc, hr, hd, (nabs_eq _ a.ne_zero).symm, ?_,
      orbJ_eq hvol hs a hmk hχ ha1⟩
    have h1 := hr.red.integral hd charInt (fun _ => 1)
      (fun z => charInt_of_le ((hr.rng _).mpr ⟨z, rfl⟩))
      (fun x hx => charInt_of_not (fun h => hx ((hr.rng _).mp h)))
    rw [integral_charInt hvol] at h1
    rw [h1]; simp
  have rMix : ∀ {R : Type} {p : OO F → R} {d : ENNReal}, RedI (⇑(OO F).subtype) p d →
      RedI (mapMix (⇑(OO F).subtype)) (mapMix p) (d * (d * (d * (d * (d * (d * d)))))) := fun h =>
    h.prod (h.prod (h.prod (h.prod (h.prod (h.prod h)))))
  have rAlt : ∀ {R : Type} {p : OO F → R} {d : ENNReal}, RedI (⇑(OO F).subtype) p d →
      RedI (mapAlt6 (⇑(OO F).subtype)) (mapAlt6 p)
        (d * (d ^ 4 * (d ^ 4 * (d * (d * (d * (d * (d * d)))))))) := fun h =>
    h.prod ((h.pi 4).prod ((h.pi 4).prod (h.prod (h.prod (h.prod (h.prod (h.prod h)))))))
  have rOct : ∀ {R : Type} {p : OO F → R} {d : ENNReal}, RedI (⇑(OO F).subtype) p d →
      RedI (mapOct (⇑(OO F).subtype)) (mapOct p) (d * (d ^ 3 * (d ^ 3 * d))) := fun h =>
    h.prod ((h.pi 3).prod ((h.pi 3).prod h))
  refine ⟨⟨⟨?_, ?_, fun a => ?_⟩, ⟨?_, ?_, fun a => ?_⟩, ⟨?_, ?_, fun a => ?_⟩, ⟨?_, ?_, fun a => ?_⟩⟩,
    fun h2 => ⟨⟨?_, ?_, fun a => ?_⟩, ⟨?_, ?_, fun a => ?_⟩⟩⟩
  -- Model 1
  · rw [jp]; apply charInt_of_le
    simp only [Prod.norm_def, norm_zero, max_le_iff, zero_le_one, true_and]
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, oneMat3]
    intro i j; split_ifs <;> simp
  · rw [jm]; apply charInt_of_le
    simp only [Prod.norm_def, norm_zero, max_le_iff, zero_le_one, true_and, norm_neg]
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, oneMat3]
    intro i j; split_ifs <;> simp
  · by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have hc : (d ^ 3) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top hd)
      have key := orbI_eq (ψ := ψ) (χ := χ) (mk := mk) ((hr.pi 3).pi 3) hc ha1 hχ trMat3 nMat3
        (fun z => trMat3 z - nMat3 z) (fun z => trMat3 z - nMat3 z) (nat_Mat (OO F).subtype) (nat_Mat mk)
      rw [key, sum_Mat hprim hloc, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 5 * ((d.toReal : ℂ) * Fintype.card R) ^ 4 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zer _ _ _ ha1, orbJ_zero a ha1, mul_zero]
  -- Model 2
  · rw [jp]; apply charInt_of_le
    simp [Prod.norm_def, oneMix]
  · rw [jm]; apply charInt_of_le
    simp [Prod.norm_def, oneMix]
  · by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have key := orbI_eq (ψ := ψ) (χ := χ) (mk := mk) (rMix hr) (by finiteness) ha1 hχ trMix nMix
        (fun z => trMix z - nMix z) (fun z => trMix z - nMix z) (nat_Mix (OO F).subtype) (nat_Mix mk)
      rw [key, sum_Mix hprim hloc, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 4 * ((d.toReal : ℂ) * Fintype.card R) ^ 3 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zer _ _ _ ha1, orbJ_zero a ha1, mul_zero]
  -- Model 3
  · rw [jp]; apply charInt_of_le
    simp [Prod.norm_def, oneAlt6]
  · rw [jm]; apply charInt_of_le
    simp [Prod.norm_def, oneAlt6]
  · by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have key := orbI_eq (ψ := ψ) (χ := χ) (mk := mk) (rAlt hr) (by finiteness) ha1 hχ trAlt6 pf6
        (fun z => trAlt6 z - pf6 z) (fun z => trAlt6 z - pf6 z) (nat_Alt (OO F).subtype) (nat_Alt mk)
      rw [key, sum_Alt hprim hloc, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 8 * ((d.toReal : ℂ) * Fintype.card R) ^ 7 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zer _ _ _ ha1, orbJ_zero a ha1, mul_zero]
  -- Model 4
  · rw [jp]; apply charInt_of_le
    simp [Prod.norm_def, oneHerm3]
  · rw [jm]; apply charInt_of_le
    simp [Prod.norm_def, oneHerm3]
  · by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have key := orbI_eq (ψ := ψ) (χ := χ) (mk := mk)
        (hr.prod (hr.prod (hr.prod ((rOct hr).prod ((rOct hr).prod (rOct hr)))))) (by finiteness) ha1 hχ trHerm3 nHerm3
        (fun z => trHerm3 z - nHerm3 z) (fun z => trHerm3 z - nHerm3 z) (nat_Herm (OO F).subtype) (nat_Herm mk)
      rw [key, sum_Herm hprim hloc, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 14 * ((d.toReal : ℂ) * Fintype.card R) ^ 13 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zer _ _ _ ha1, orbJ_zero a ha1, mul_zero]
  -- Model 5
  · rw [jp]
    refine orbIFJSing_eq hvol hψ.1 _ _ (fun r => ?_) (fun Y r => ?_)
    · simp [Prod.norm_def, emb5]
    · have h := norm_coe_le (2 * ((r 0 - Y 3) * (r 3 - Y 0) + (r 1 - Y 2) * (r 2 - Y 1)) : OO F)
      push_cast at h; exact h
  · rw [jm]
    refine orbIFJSing_eq hvol hψ.1 _ _ (fun r => ?_) (fun Y r => ?_)
    · simp [Prod.norm_def, emb5]
    · have h := norm_coe_le (2 * ((r 0 - Y 3) * (r 3 - Y 0) + (r 1 - Y 2) * (r 2 - Y 1)) : OO F)
      push_cast at h; exact h
  · have h4 : nabs (4 : F) = 1 := by
      have e4 : ‖(4 : F)‖ = 1 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this, norm_mul, h2, one_mul]
      rw [nabs_eq _ (norm_pos_iff.mp (by rw [e4]; exact zero_lt_one)), e4, hvol]; rfl
    rw [h4]
    by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have key := orbIFJ_eq (ψ := ψ) (χ := χ) (mk := mk) (k := 4) (rAlt hr) (by finiteness) a.ne_zero ha1 hr hd hdc
        hmk hψ.1 hprim h2 hχ trAlt6 pf6
        (fun z => trAlt6 z - pf6 z) (fun z => trAlt6 z - pf6 z) (nat_Alt (OO F).subtype) (nat_Alt mk)
        pairY5 pairA5 (fun z => z.2.2.1) (fun z => z.2.2.1) (fun Y z => rfl) (fun z i => rfl) (by
          intro z hz
          have t : ∀ i j, ‖(z.2.2.1 i : F) * (z.2.2.1 j : F)‖ ≤ ‖(a : F)‖ ^ 2 := by
            intro i j
            rw [norm_mul, sq]
            exact mul_le_mul (hz i) (hz j) (norm_nonneg _) (norm_nonneg _)
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t 0 3) (t 1 2)))
      rw [key, sum_Alt_FJ hprim hloc, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 8 * ((d.toReal : ℂ) * Fintype.card R) ^ 7 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zerFJ _ _ _ _ _ ha1, orbJ_zero a ha1, mul_zero]
  -- Model 6
  · rw [jp]
    refine orbIFJSing_eq hvol hψ.1 _ _ (fun r => ?_) (fun Y r => ?_)
    · simp [Prod.norm_def, emb6, pi_norm_le_iff_of_nonneg, Fin.forall_fin_two]
    · have h := norm_coe_le (2 * ((r 0 - Y 1) * (r 1 - Y 0)) : OO F)
      push_cast at h; exact h
  · rw [jm]
    refine orbIFJSing_eq hvol hψ.1 _ _ (fun r => ?_) (fun Y r => ?_)
    · simp [Prod.norm_def, emb6, pi_norm_le_iff_of_nonneg, Fin.forall_fin_two]
    · have h := norm_coe_le (2 * ((r 0 - Y 1) * (r 1 - Y 0)) : OO F)
      push_cast at h; exact h
  · have h4 : nabs (4 : F) = 1 := by
      have e4 : ‖(4 : F)‖ = 1 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this, norm_mul, h2, one_mul]
      rw [nabs_eq _ (norm_pos_iff.mp (by rw [e4]; exact zero_lt_one)), e4, hvol]; rfl
    rw [h4]
    by_cases ha1 : ‖(a : F)‖ ≤ 1
    · obtain ⟨R, _, _, _, mk, χ, d, hmk, hχ, hprim, hloc, hr, hd, hn, hdc, hJ⟩ := base a ha1
      have key := orbIFJ_eq (ψ := ψ) (χ := χ) (mk := mk) (k := 2) (rMix hr) (by finiteness) a.ne_zero ha1 hr hd hdc
        hmk hψ.1 hprim h2 hχ trMix nMix
        (fun z => trMix z - nMix z) (fun z => trMix z - nMix z) (nat_Mix (OO F).subtype) (nat_Mix mk)
        pairY6 pairA6 (fun z => ![z.2.2.2.2.2.1, z.2.2.2.2.2.2]) (fun z => ![z.2.2.2.2.2.1, z.2.2.2.2.2.2])
        (fun Y z => by rw [Fin.sum_univ_two]; rfl) (fun z i => by fin_cases i <;> rfl) (by
          intro z hz
          have t0 : ‖(z.2.2.2.2.2.1 : F)‖ ≤ ‖(a : F)‖ := hz 0
          have t1 : ‖(z.2.2.2.2.2.2 : F)‖ ≤ ‖(a : F)‖ := hz 1
          show ‖(z.2.2.2.2.2.1 : F) * (z.2.2.2.2.2.2 : F)‖ ≤ _
          rw [norm_mul, sq]
          exact mul_le_mul t0 t1 (norm_nonneg _) (norm_nonneg _))
      have e : ∀ A : Mix R, (![A.2.2.2.2.2.1, A.2.2.2.2.2.2] = (0 : Fin 2 → R)) ↔
          (A.2.2.2.2.2.1 = 0 ∧ A.2.2.2.2.2.2 = 0) := by
        intro A
        rw [funext_iff, Fin.forall_fin_two]; rfl
      simp_rw [e] at key
      rw [key, sum_Mix_FJ hprim, hJ, ← hn]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
      push_cast
      calc _ = (d.toReal : ℂ) ^ 4 * ((d.toReal : ℂ) * Fintype.card R) ^ 3 * Kl χ := by ring
        _ = _ := by rw [hdc]; norm_num
    · rw [zerFJ _ _ _ _ _ ha1, orbJ_zero a ha1, mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837_c2.main := by
  intro F _ _ _ _ _ _ hvol ψ hψ
  exact FL17837.main_aux hvol ψ hψ
