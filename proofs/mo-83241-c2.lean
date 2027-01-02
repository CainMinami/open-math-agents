import OMAStatements.S_mo_83241_c2

/-!
在增广理想中选取生成元 xᵢ，使其个数和高度总和依次达到最小值。
设 q = p^m。若 xᵢ^q 非零，则 xⱼ^q 满足的任一多项式关系在原点的第 i 个
偏导都为零。否则可利用完美性对系数开 q 次根，再替换 xᵢ 以降低高度。

通过余乘法平移这些原点处的导数，得到 Frobenius 像上的导子。
由增广理想的幂零性可知，对仍未消失的变量求偏导会保持关系。
最后在截断范围内对多项式总次数归纳，证明这些关系全为零。
-/

open MvPolynomial Coalgebra
open Bialgebra (counitAlgHom comulAlgHom)
open scoped TensorProduct
noncomputable section
namespace Waterhouse

variable {k A ι : Type} [Field k] [CommRing A]

section Coordinates
variable [Algebra k A] (ε : A →ₐ[k] k)

-- 每次只改变一个坐标，保留一次项以逐次提高逼近的精度。
lemma taylor (x z : ι → A) (i : ι) (n : ℕ) (hx : ∀ j, ε (x j) = 0)
    (hz : ∀ j, ε (z j) = 0) (h : ∀ j, j ≠ i → z j = x j)
    (hd : x i - z i ∈ (RingHom.ker ε) ^ n) (f : MvPolynomial ι k) :
    aeval x f - aeval z f ∈ (RingHom.ker ε) ^ n ∧
    aeval x f - aeval z f -
      (x i - z i) * algebraMap k A (ε (aeval x (pderiv i f))) ∈ (RingHom.ker ε) ^ (n+1) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add]
    constructor
    · convert ((RingHom.ker ε) ^ n).add_mem hf.1 hg.1 using 1
      ring
    · convert ((RingHom.ker ε) ^ (n+1)).add_mem hf.2 hg.2 using 1
      ring
  | mul_X f j hf =>
    have hj : x j - z j ∈ (RingHom.ker ε) ^ n := by
      by_cases e : j = i
      · subst j; exact hd
      · simp [h j e]
    have hu : aeval x f - algebraMap k A (ε (aeval x f)) ∈ (RingHom.ker ε) := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have hv : z j ∈ (RingHom.ker ε) := hz j
    have ht : aeval x f * x j - aeval z f * z j =
        (aeval x f - aeval z f) * z j + (x j - z j) * aeval x f := by ring
    rw [map_mul, map_mul, aeval_X, aeval_X, ht]
    refine ⟨((RingHom.ker ε) ^ n).add_mem (Ideal.mul_mem_right _ _ hf.1) (Ideal.mul_mem_right _ _ hj), ?_⟩
    rw [pow_succ]
    have he := ((RingHom.ker ε) ^ n * (RingHom.ker ε)).add_mem (Ideal.mul_mem_mul hf.1 hv) (Ideal.mul_mem_mul hj hu)
    rw [pderiv_mul, map_add, map_mul, aeval_X, map_add, map_mul, hx, mul_zero, zero_add]
    by_cases e : j = i
    · subst j
      rw [pderiv_X_self, map_mul, map_one, mul_one]
      convert he using 1
      ring
    · simp only [pderiv_X_of_ne e, map_zero, mul_zero, sub_zero]
      simpa only [h j e, sub_self, zero_mul, add_zero] using he

lemma range_eval {B : Subalgebra k A} {x : ι → A} (hx : ∀ j, x j ∈ B)
    (f : MvPolynomial ι k) : aeval x f ∈ B := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => rw [map_add]; exact B.add_mem hf hg
  | mul_X f j hf => rw [map_mul, aeval_X]; exact B.mul_mem hf (hx j)

lemma replace_gen (hnil : IsNilpotent (RingHom.ker ε)) (x : ι → A) (hx : ∀ j, ε (x j) = 0)
    (hs : Function.Surjective (aeval (R := k) x)) (i : ι) (f : MvPolynomial ι k)
    (hc : ε (aeval x (pderiv i f)) ≠ 0) (B : Subalgebra k A)
    (hB : ∀ j, j ≠ i → x j ∈ B) (hf : aeval x f ∈ B) : ∀ a, a ∈ B := by
  classical
  let c := ε (aeval x (pderiv i f))
  have approx (n : ℕ) : ∃ b ∈ B, x i - b ∈ (RingHom.ker ε) ^ (n+1) := by
    induction n with
    | zero => exact ⟨0, B.zero_mem, by rw [zero_add, pow_one, sub_zero]; exact hx i⟩
    | succ n ih =>
      obtain ⟨b, hb, hd⟩ := ih
      have eb : ε b = 0 := by
        have he := RingHom.mem_ker.mp (Ideal.pow_le_self (Nat.succ_ne_zero n) hd)
        rwa [map_sub, hx, zero_sub, neg_eq_zero] at he
      let z := Function.update x i b
      have hz (j) : ε (z j) = 0 := by
        by_cases e : j = i <;> simp [z, e, eb, hx]
      have hzb (j) : z j ∈ B := by
        by_cases e : j = i
        · simpa [z, e]
        · simpa [z, e] using hB j e
      have he := (taylor ε x z i (n+1) hx hz
        (fun j hj => Function.update_of_ne hj _ _) (by simpa [z]) f).2
      rw [show z i = b by simp [z]] at he
      refine ⟨b + algebraMap k A c⁻¹ * (aeval x f - aeval z f),
        B.add_mem hb (B.mul_mem (B.algebraMap_mem _) (B.sub_mem hf (range_eval hzb f))), ?_⟩
      have hc' : algebraMap k A c⁻¹ * algebraMap k A c = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      convert Ideal.mul_mem_left _ (-algebraMap k A c⁻¹) he using 1
      change x i - _ = _ * (_ - (x i - b) * algebraMap k A c)
      linear_combination (b - x i) * hc'
  obtain ⟨n, hn⟩ := hnil
  obtain ⟨b, hb, hd⟩ := approx n
  rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at hd
  intro a
  obtain ⟨g, rfl⟩ := hs a
  apply range_eval _ g
  intro j
  by_cases e : j = i
  · rwa [e, hd]
  · exact hB j e

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP A p] [PerfectRing k p]

omit [PerfectRing k p] in
lemma evalFrob (x : ι → A) (m : ℕ) (f : MvPolynomial ι k) :
    aeval (x ^ (p ^ m)) (MvPolynomial.map (iterateFrobenius k p m) f) =
      (aeval x f) ^ (p ^ m) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [map_C, aeval_C, aeval_C, iterateFrobenius_def, map_pow]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_pow_char_pow]
  | mul_X f j hf => rw [map_mul, map_mul, map_mul, map_X, aeval_X, aeval_X, hf, Pi.pow_apply, mul_pow]

omit [CharP k p] [CharP A p] [PerfectRing k p] in
lemma exists_gen [FiniteDimensional k A] (hnil : IsNilpotent (RingHom.ker ε)) :
    ∃ (σ : Type) (_ : Fintype σ) (x : σ → A) (e : σ → ℕ),
      Function.Surjective (aeval (R := k) x) ∧ ∀ i, x i ^ p ^ e i = 0 := by
  classical
  obtain ⟨n, hn⟩ := hnil
  let b := Module.finBasis k A
  let x := fun i => b i - algebraMap k A (ε (b i))
  refine ⟨_, inferInstance, x, fun _ => n, ?_, ?_⟩
  · intro a
    let B := (aeval (R := k) x).range
    have h : Submodule.span k (Set.range b) ≤ B.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change b i ∈ B
      have hi : x i ∈ B := ⟨X i, aeval_X x i⟩
      simpa [x] using B.add_mem hi (B.algebraMap_mem (ε (b i)))
    rw [b.span_eq] at h
    exact h (Submodule.mem_top (x := a))
  · intro i
    have hi : x i ∈ (RingHom.ker ε) := by simp [x, RingHom.mem_ker]
    have hh := Ideal.pow_mem_pow hi n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hh
    exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hh

-- 先使生成元个数最少，再使高度总和最小。第一次极小化排除零变量。
lemma optimal [FiniteDimensional k A] (hnil : IsNilpotent (RingHom.ker ε)) :
    ∃ (σ : Type) (_ : Fintype σ) (x : σ → A) (e : σ → ℕ),
      (∀ i, 0 < e i) ∧ Function.Surjective (aeval (R := k) x) ∧
      (∀ i, x i ^ p ^ e i = 0) ∧
      ∀ m i, m < e i → ∀ f : MvPolynomial σ k,
        aeval (x ^ (p ^ m)) f = 0 →
        ε (aeval (x ^ (p ^ m)) (pderiv i f)) = 0 := by
  classical
  let P := fun n => ∃ (σ : Type) (_ : Fintype σ) (x : σ → A) (e : σ → ℕ),
    Fintype.card σ = n ∧ Function.Surjective (aeval (R := k) x) ∧ ∀ i, x i ^ p ^ e i = 0
  have hP : ∃ n, P n := by
    obtain ⟨σ, t, x, e, hs, he⟩ := exists_gen ε p hnil
    exact ⟨_, σ, t, x, e, rfl, hs, he⟩
  obtain ⟨σ, t, x₀, e₀, hc, hs₀, he₀⟩ := Nat.find_spec hP
  let Q := fun n => ∃ (x : σ → A) (e : σ → ℕ), (∑ i, e i) = n ∧
    Function.Surjective (aeval (R := k) x) ∧ ∀ i, x i ^ p ^ e i = 0
  have hQ : ∃ n, Q n := ⟨_, x₀, e₀, rfl, hs₀, he₀⟩
  obtain ⟨x, e, hsum, hs, he⟩ := Nat.find_spec hQ
  refine ⟨σ, t, x, e, ?_, hs, he, ?_⟩
  · intro i
    by_contra! hi
    have hi' : x i = 0 := by simpa [Nat.eq_zero_of_le_zero hi] using he i
    let y : {j : σ // j ≠ i} → A := fun j => x j
    have hy : Function.Surjective (aeval (R := k) y) := by
      intro a
      obtain ⟨g, rfl⟩ := hs a
      change aeval x g ∈ (aeval (R := k) y).range
      apply range_eval _ g
      intro j
      by_cases hj : j = i
      · rw [hj, hi']; exact Subalgebra.zero_mem _
      · exact ⟨X ⟨j, hj⟩, aeval_X y _⟩
    have hl : Fintype.card {j : σ // j ≠ i} < Fintype.card σ :=
      Fintype.card_subtype_lt (x := i) (by simp)
    rw [hc] at hl
    exact (Nat.find_min hP hl) ⟨_, inferInstance, y, fun j => e j, rfl, hy, fun j => he j⟩
  · intro m i hi f hf
    obtain ⟨g, rfl⟩ := MvPolynomial.map_surjective (iterateFrobenius k p m)
      (bijective_iterateFrobenius k p m).2 f
    rw [evalFrob] at hf
    rw [pderiv_map, evalFrob, map_pow]
    by_contra hc'
    have hn : ε (aeval x (pderiv i g)) ≠ 0 := by
      intro hh
      exact hc' (by rw [hh, zero_pow (pow_pos hp.out.pos m).ne'])
    have hx (j) : ε (x j) = 0 := by
      apply eq_zero_of_pow_eq_zero (n := p ^ e j)
      rw [← map_pow, he, map_zero]
    let z := Function.update x i (aeval x g)
    let d := Function.update e i m
    have hz : Function.Surjective (aeval (R := k) z) := by
      have hr (j) : z j ∈ (aeval (R := k) z).range := ⟨X j, aeval_X z j⟩
      exact replace_gen ε hnil x hx hs i g hn (aeval (R := k) z).range
        (fun j hj => by simpa [z, hj] using hr j) (by simpa [z] using hr i)
    have hd (j) : z j ^ p ^ d j = 0 := by
      by_cases hj : j = i
      · simpa [z, d, hj] using hf
      · simpa [z, d, hj] using he j
    have hl : ∑ j, d j < ∑ j, e j := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · simpa [d, hj] using hi.le
        · simp [d, hj]
      · exact ⟨i, Finset.mem_univ _, by simpa [d]⟩
    rw [hsum] at hl
    exact (Nat.find_min hQ hl) ⟨z, d, rfl, hz, hd⟩

end Coordinates

-- 将原点处的偏导从多项式环下降到评价像，再线性延拓到 A。
lemma factor {V : Type} [AddCommGroup V] [Module k V] [Algebra k A]
    (u : V →ₗ[k] A) (v : V →ₗ[k] k) (h : ∀ a, u a = 0 → v a = 0) :
    ∃ d : A →ₗ[k] k, ∀ a, d (u a) = v a := by
  have hk : u.ker ≤ v.ker := fun a ha => h a ha
  obtain ⟨d, hd⟩ := ((u.ker.liftQ v hk).comp u.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨d, fun a => ?_⟩
  have hh := LinearMap.congr_fun hd (u.quotKerEquivRange (u.ker.mkQ a))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at hh
  exact hh

section Translation
variable [Bialgebra k A]

def slice (d : A →ₗ[k] k) : A ⊗[k] A →ₗ[k] A :=
  TensorProduct.lift (LinearMap.lsmul k A ∘ₗ d)

@[simp] lemma slice_tmul (d : A →ₗ[k] k) (a b : A) :
    slice d (a ⊗ₜ[k] b) = d a • b := rfl

lemma slice_counit (a : A) : slice (counitAlgHom k A).toLinearMap (comulAlgHom k A a) = a :=
  LinearMap.congr_fun (lift_lsmul_comp_counit_comp_comul (R := k) (A := A)) a

lemma translate_at_one (d : A →ₗ[k] k) (a : A) : counitAlgHom k A (slice d (comulAlgHom k A a)) = d a := by
  have h (t : A ⊗[k] A) : counitAlgHom k A (slice d t) = d ((TensorProduct.rid k A)
      ((Coalgebra.counit (R := k) (A := A)).lTensor A t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c =>
      simp only [slice_tmul, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        smul_eq_mul]
      exact mul_comm _ _
  rw [h]
  change d (TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A (comul a))) = d a
  rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP A p]

-- 在 Frobenius 像上使用 Leibniz 公式，无需对线性延拓在像外的值作任何假设。
omit [CharP A p] in
lemma slice_mul (m : ℕ) (d : A →ₗ[k] k)
    (hd : ∀ a b : A, d (a ^ p ^ m * b ^ p ^ m) =
      d (a ^ p ^ m) * counitAlgHom k A (b ^ p ^ m) + counitAlgHom k A (a ^ p ^ m) * d (b ^ p ^ m))
    (u v : A ⊗[k] A) :
    slice d (u ^ p ^ m * v ^ p ^ m) =
      slice d (u ^ p ^ m) * slice (counitAlgHom k A).toLinearMap (v ^ p ^ m) +
      slice (counitAlgHom k A).toLinearMap (u ^ p ^ m) * slice d (v ^ p ^ m) := by
  have : Nontrivial (A ⊗[k] A) := Bialgebra.nontrivial k
  have : CharP (A ⊗[k] A) p := (Algebra.charP_iff k _ p).mp inferInstance
  have hpos : p ^ m ≠ 0 := (pow_pos hp.out.pos m).ne'
  induction u using TensorProduct.induction_on with
  | zero => simp [zero_pow hpos]
  | add a b ha hb =>
    rw [add_pow_char_pow, add_mul, map_add, map_add, map_add, ha, hb]
    ring
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp [zero_pow hpos]
    | add u v hu hv =>
      rw [add_pow_char_pow, mul_add, map_add, map_add, map_add, hu, hv]
      ring
    | tmul c t =>
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp only [slice_tmul, AlgHom.toLinearMap_apply, hd, Algebra.smul_def, map_add, map_mul]
      ring

variable [PerfectRing k p]

lemma translated [Fintype ι] (x : ι → A) (hs : Function.Surjective (aeval (R := k) x))
    (m : ℕ) (i : ι) (h : ∀ f : MvPolynomial ι k, aeval (x ^ p ^ m) f = 0 →
      counitAlgHom k A (aeval (x ^ p ^ m) (pderiv i f)) = 0) :
    ∃ D : A →ₗ[k] A, (∀ j, counitAlgHom k A (D ((x ^ p ^ m) j)) = counitAlgHom k A (aeval (x ^ p ^ m)
      (pderiv i (X j : MvPolynomial ι k)))) ∧
      ∀ f : MvPolynomial ι k, D (aeval (x ^ p ^ m) f) =
        ∑ j, D ((x ^ p ^ m) j) * aeval (x ^ p ^ m) (pderiv j f) := by
  classical
  let y := x ^ p ^ m
  let u := aeval (R := k) y
  obtain ⟨d, hd⟩ := factor u.toLinearMap
    ((counitAlgHom k A).toLinearMap.comp (u.toLinearMap.comp (pderiv i).toLinearMap)) h
  change ∀ f, d (u f) = counitAlgHom k A (u (pderiv i f)) at hd
  have hd' (a b : A) : d (a ^ p ^ m * b ^ p ^ m) =
      d (a ^ p ^ m) * counitAlgHom k A (b ^ p ^ m) + counitAlgHom k A (a ^ p ^ m) * d (b ^ p ^ m) := by
    obtain ⟨f, rfl⟩ := hs a
    obtain ⟨g, rfl⟩ := hs b
    rw [← evalFrob p x m f, ← evalFrob p x m g]
    let F := MvPolynomial.map (iterateFrobenius k p m) f
    let G := MvPolynomial.map (iterateFrobenius k p m) g
    change d (u F * u G) = d (u F) * counitAlgHom k A (u G) + counitAlgHom k A (u F) * d (u G)
    rw [← map_mul, hd, hd, hd, pderiv_mul, map_add, map_mul, map_mul,
      map_add, map_mul, map_mul]
  let D := (slice d).comp (comulAlgHom k A).toLinearMap
  have hD (a b : A) : D (a ^ p ^ m * b ^ p ^ m) =
      D (a ^ p ^ m) * b ^ p ^ m + a ^ p ^ m * D (b ^ p ^ m) := by
    simp only [D, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow]
    rw [slice_mul p m d hd', ← map_pow, ← map_pow, slice_counit, slice_counit]
  have h1 : D 1 = 0 := by
    have h' := hD 1 1
    simp at h'
    exact h'
  have hmul (f : MvPolynomial ι k) (j : ι) :
      D (u f * y j) = D (u f) * y j + u f * D (y j) := by
    obtain ⟨g, rfl⟩ := MvPolynomial.map_surjective (iterateFrobenius k p m)
      (bijective_iterateFrobenius k p m).2 f
    dsimp only [u, y]
    rw [evalFrob, Pi.pow_apply]
    exact hD _ _
  refine ⟨D, ?_, ?_⟩
  · intro j
    change counitAlgHom k A (slice d (comulAlgHom k A (y j))) = counitAlgHom k A (u (pderiv i (X j)))
    rw [translate_at_one, ← hd]
    simp [u]
  · intro f
    change D (u f) = ∑ j, D (y j) * u (pderiv j f)
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hC : u (C c) = c • (1 : A) := by simp [u, Algebra.smul_def]
      simp [hC, h1]
    | add f g hf hg =>
      simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
    | mul_X f j hf =>
      have hX : u (X j) = y j := aeval_X _ _
      rw [map_mul, hX, hmul, hf]
      simp only [pderiv_mul, map_add, map_mul, hX, pderiv_X, Pi.single_apply, apply_ite u,
        map_zero, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, ← mul_assoc]
      rw [mul_comm (u f)]

-- 平移后得到的系数矩阵模增广理想为单位矩阵。逐次提升到其各次幂。
lemma stable [Fintype ι] (hnil : IsNilpotent (RingHom.ker (counitAlgHom k A)))
    (x : ι → A) (hs : Function.Surjective (aeval (R := k) x)) (e : ι → ℕ)
    (he : ∀ i, x i ^ p ^ e i = 0)
    (h : ∀ m i, m < e i → ∀ f : MvPolynomial ι k, aeval (x ^ p ^ m) f = 0 →
      counitAlgHom k A (aeval (x ^ p ^ m) (pderiv i f)) = 0)
    (m : ℕ) (f : MvPolynomial ι k) (hf : aeval (x ^ p ^ m) f = 0) :
    ∀ i, m < e i → aeval (x ^ p ^ m) (pderiv i f) = 0 := by
  classical
  let I := RingHom.ker (counitAlgHom k A)
  let y := x ^ p ^ m
  let v := fun j => aeval y (pderiv j f)
  have aux (n : ℕ) : ∀ i, m < e i → v i ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      obtain ⟨D, hD, hDf⟩ := translated p x hs m i (h m i hi)
      have heq : (∑ j, D (y j) * v j) = 0 := (hDf f).symm.trans (by rw [hf, map_zero])
      have hmem : ∑ j, ((if j = i then 1 else 0) - D (y j)) * v j ∈ I ^ (n+1) := by
        rw [pow_succ']
        apply Ideal.sum_mem
        intro j _
        by_cases hj : m < e j
        · apply Ideal.mul_mem_mul _ (ih j hj)
          change counitAlgHom k A ((if j = i then 1 else 0) - D ((x ^ p ^ m) j)) = 0
          rw [map_sub, hD]
          by_cases hji : j = i
          · simp [hji]
          · simp [hji, pderiv_X_of_ne hji]
        · have hz : y j = 0 := pow_eq_zero_of_le
            (Nat.pow_le_pow_right hp.out.pos (le_of_not_gt hj)) (he j)
          have hji : j ≠ i := by rintro rfl; contradiction
          simp [hji, hz]
      simpa only [sub_mul, Finset.sum_sub_distrib, heq, sub_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] using hmem
  obtain ⟨n, hn⟩ := hnil
  intro i hi
  have hv := aux n i hi
  change I ^ n = 0 at hn
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hv
  exact hv

end Translation

section Relations

lemma deriv_support (f : MvPolynomial ι k) (i : ι) (d : ι →₀ ℕ)
    (hd : d ∈ (pderiv i f).support) : d + Finsupp.single i 1 ∈ f.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

lemma deriv_lt (f : MvPolynomial ι k) (hf : 0 < f.totalDegree) (i : ι) :
    (pderiv i f).totalDegree < f.totalDegree := by
  apply Nat.lt_of_le_pred hf
  apply Finset.sup_le
  intro d hd
  have h : Finsupp.degree (d + Finsupp.single i 1) ≤ f.totalDegree :=
    le_totalDegree (deriv_support f i d hd)
  rw [map_add, Finsupp.degree_single] at h
  change Finsupp.degree d ≤ f.totalDegree - 1
  omega

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

-- 导数为零时，每个非零系数的对应指数都被 p 整除。
omit hp in
lemma dvd_exp (f : MvPolynomial ι k) (i : ι) (h : pderiv i f = 0)
    (d : ι →₀ ℕ) (hd : d ∈ f.support) : p ∣ d i := by
  classical
  by_cases hi : d i = 0
  · simp [hi]
  have h' := coeff_pderiv (i := i) f (d - Finsupp.single i 1)
  rw [h, coeff_zero, Finsupp.sub_add_single_one_cancel hi] at h'
  have he : (d - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = d i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  rw [← Nat.cast_one (R := k), ← Nat.cast_add, he] at h'
  exact (CharP.cast_eq_zero_iff k p _).mp
    ((mul_eq_zero.mp h'.symm).resolve_left (mem_support_iff.mp hd))

omit [Fact p.Prime] [CharP k p] in
lemma compress [Fintype ι] (f : MvPolynomial ι k)
    (h : ∀ d ∈ f.support, ∀ i, p ∣ d i) : ∃ g, expand p g = f := by
  classical
  change f ∈ (expand p (R := k) (σ := ι)).range
  rw [f.as_sum]
  apply Subalgebra.sum_mem
  intro d hd
  choose r hr using h d hd
  let a := Finsupp.equivFunOnFinite.symm r
  have ha : p • a = d := by
    ext i
    rw [Finsupp.smul_apply, smul_eq_mul, hr]
    rfl
  refine ⟨monomial a (coeff d f), ?_⟩
  change expand p (monomial a (coeff d f)) = monomial d (coeff d f)
  rw [expand_monomial, ha]

variable [Algebra k A] [Nontrivial A]

-- 对总次数归纳。若所有偏导均消失，就把每个指数除以 p，进入下一层。
lemma reduced_zero [Fintype ι] (x : ι → A) (e : ι → ℕ)
    (hstable : ∀ m (f : MvPolynomial ι k), aeval (x ^ p ^ m) f = 0 →
      ∀ i, m < e i → aeval (x ^ p ^ m) (pderiv i f) = 0)
    (n : ℕ) (m : ℕ) (f : MvPolynomial ι k) (hdeg : f.totalDegree = n)
    (hb : ∀ d ∈ f.support, ∀ i, p ^ m * d i < p ^ e i)
    (hf : aeval (x ^ p ^ m) f = 0) : f = 0 := by
  classical
  induction n using Nat.strong_induction_on generalizing m f with
  | h n ih =>
    by_cases h0 : f.totalDegree = 0
    · have hC := totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hf
      have hc := (algebraMap k A).injective (hf.trans (map_zero _).symm)
      rw [hC, hc, map_zero]
    have hder (i : ι) (hi : m < e i) : pderiv i f = 0 := by
      refine ih _ (hdeg ▸ deriv_lt f (Nat.pos_of_ne_zero h0) i) m _ rfl ?_ (hstable m f hf i hi)
      intro d hd j
      apply lt_of_le_of_lt _ (hb _ (deriv_support f i d hd) j)
      exact Nat.mul_le_mul_left _ (by rw [Finsupp.add_apply]; omega)
    have hdvd (d) (hd : d ∈ f.support) (i) : p ∣ d i := by
      by_cases hi : m < e i
      · exact dvd_exp p f i (hder i hi) d hd
      have hz : d i = 0 := by
        by_contra hz'
        exact (hb d hd i).not_ge ((Nat.pow_le_pow_right hp.out.pos (le_of_not_gt hi)).trans
          (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz')))
      simp [hz]
    obtain ⟨g, rfl⟩ := compress p f hdvd
    rw [totalDegree_expand] at hdeg h0
    have hg : g.totalDegree < n := by
      rw [← hdeg]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)) hp.out.one_lt
    rw [aeval_expand, ← pow_mul, ← pow_succ] at hf
    suffices g = 0 by rw [this, map_zero]
    apply ih _ hg (m+1) g rfl _ hf
    intro d hd i
    have hh := hb (p • d) (by
      rw [support_expand _ hp.out.ne_zero]
      exact Finset.mem_image_of_mem _ hd) i
    simpa [pow_succ, mul_assoc] using hh

lemma kernel_eq [Fintype ι] (x : ι → A) (e : ι → ℕ)
    (he : ∀ i, x i ^ p ^ e i = 0)
    (hstable : ∀ m (f : MvPolynomial ι k), aeval (x ^ p ^ m) f = 0 →
      ∀ i, m < e i → aeval (x ^ p ^ m) (pderiv i f) = 0) :
    RingHom.ker (aeval (R := k) x) =
      Ideal.span (Set.range fun i => (X i : MvPolynomial ι k) ^ (p ^ e i)) := by
  classical
  let J := Ideal.span (Set.range fun i => (X i : MvPolynomial ι k) ^ (p ^ e i))
  have hJ : J ≤ RingHom.ker (aeval (R := k) x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval x ((X i : MvPolynomial ι k) ^ (p ^ e i)) = 0
    rw [map_pow, aeval_X, he]
  refine le_antisymm ?_ hJ
  intro f hf
  rw [RingHom.mem_ker] at hf
  let small := fun d : ι →₀ ℕ => ∀ i, d i < p ^ e i
  let term := fun d => monomial d (coeff d f)
  let g := ∑ d ∈ f.support.filter small, term d
  have hfg : f - g ∈ J := by
    have heq : f - g = ∑ d ∈ f.support.filter (fun d => ¬small d), term d := by
      apply sub_eq_iff_eq_add'.mpr
      exact f.as_sum.trans (Finset.sum_filter_add_sum_filter_not f.support small term).symm
    rw [heq]
    apply Ideal.sum_mem
    intro d hd
    have h := (Finset.mem_filter.mp hd).2
    unfold small at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hu : J = Ideal.span ((fun b => monomial b (1 : k)) ''
        Set.range (fun j => Finsupp.single j (p ^ e j))) := by
      simp only [J, X_pow_eq_monomial, ← Set.range_comp, Function.comp_def]
    rw [hu, mem_ideal_span_monomial_image]
    intro b hb
    have hb' : b = d := Finset.mem_singleton.mp (support_monomial_subset hb)
    subst b
    exact ⟨_, Set.mem_range_self i, Finsupp.single_le_iff.mpr hi⟩
  have hg : aeval x g = 0 := by
    have hh := RingHom.mem_ker.mp (hJ hfg)
    rwa [map_sub, hf, zero_sub, neg_eq_zero] at hh
  have hg0 : g = 0 := by
    refine reduced_zero p x e hstable _ 0 g rfl ?_ (by simpa using hg)
    intro d hd i
    obtain ⟨b, hb, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
    have heq : d = b := Finset.mem_singleton.mp (support_monomial_subset hd')
    subst d
    simpa using (Finset.mem_filter.mp hb).2 i
  rw [hg0, sub_zero] at hfg
  exact hfg

end Relations
end Waterhouse

theorem OMA.solution : type_of% @OMA.S_mo_83241_c2.main := by
  intro k _ p hp _ _ A _ _ _ _
  have : CharP A p := (Algebra.charP_iff k A p).mp inferInstance
  let ε := counitAlgHom k A
  have hnil : IsNilpotent (RingHom.ker ε) := by
    have : IsArtinianRing A := isArtinian_of_tower k inferInstance
    have hmax := RingHom.ker_isMaximal_of_surjective ε
      (fun c => ⟨algebraMap k A c, by simp [ε]⟩)
    rw [IsLocalRing.eq_maximalIdeal hmax, ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨ι, t, x, e, hpos, hs, he, h⟩ := Waterhouse.optimal ε p hnil
  have hker := Waterhouse.kernel_eq p x e he (Waterhouse.stable p hnil x hs e he h)
  exact ⟨ι, t, e, hpos, ⟨(Ideal.quotientKerAlgEquivOfSurjective hs).symm.trans
    (Ideal.quotientEquivAlgOfEq k hker)⟩⟩

