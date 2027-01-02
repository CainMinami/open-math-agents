import OMAStatements.S_arxiv_2608_00387

-- Credit: @Qwert-ly

/-!
# Recovering joint masses from mixed surjection moments

For each surjection to G, mark an ordered independent j-tuple in the
2-torsion of its kernel. This counts each j-plane with its ordered bases.
Equivalently one can mark an epimorphism of the kernel onto K = (C₂)^j,
since the kernel modulo squares and its 2-torsion have the same rank.
In the latter description the quotient by the kernel of the marking is
an extension of G by K. H2 asks for this finite double count and the
normalization of its extension weights. The normalization comes from
the equal orders of Ext¹(G,K) and Hom(G,K).

With bases included the Gaussian coefficient simplifies to the reciprocal
of a product of Mersenne numbers, with alternating sign. We telescope the
partial sums, detect trivial kernels, and use one-sided bounds in both
coordinates. Only finite sums enter the arithmetic limit H1. The scalar
Euler identity H3 is used afterwards to remove the truncations.
-/

namespace OMA.R_arxiv_2608_00387_R2

open OMA.S_arxiv_2608_00387 Filter
open scoped Classical Topology

private theorem sample_finite (d : ℕ+) : Finite (correctedClassGroup d) := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ -((d : ℕ) : ℚ) + 0 * r) :=
    ⟨by
      intro r h
      have hd : (0 : ℚ) < ((d : ℕ) : ℚ) := by exact_mod_cast d.pos
      nlinarith [sq_nonneg r]⟩
  let : NumberField (ImaginaryQuadratic d) := {}
  have : Finite (IdealClassGroup d) := inferInstance
  infer_instance

private theorem sample_two (d : ℕ+) : IsPGroup 2 (correctedClassGroup d) := by
  unfold correctedClassGroup
  apply IsPGroup.map
  exact CommGroup.primaryComponent.isPGroup

private noncomputable def denom (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((2 : ℝ) ^ (i + 1) - 1)

private noncomputable def coeff (j : ℕ) : ℝ := (-1 : ℝ) ^ j / denom j

private noncomputable def frames (x : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - 2 ^ i)

private noncomputable def shifted (x : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - 2 ^ (i + 1))

private theorem factor_pos (i : ℕ) : 0 < (2 : ℝ) ^ (i + 1) - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero i))

private theorem denom_pos (j : ℕ) : 0 < denom j := by
  unfold denom
  exact Finset.prod_pos fun i _ => factor_pos i

private theorem coeff_step (n : ℕ) :
    coeff (n + 1) * (2 ^ (n + 1) - 1) = -coeff n := by
  unfold coeff denom
  rw [Finset.prod_range_succ, pow_succ (-1 : ℝ), ← div_div,
    div_mul_cancel₀ _ (factor_pos n).ne', mul_neg_one, neg_div]

private theorem telescope (x : ℝ) (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), coeff j * frames x j) =
      coeff L * shifted x L := by
  induction L with
  | zero => simp [frames, shifted]
  | succ n ih =>
    have hf : frames x (n + 1) = shifted x n * (x - 1) := by
      unfold frames shifted
      rw [Finset.prod_range_succ', pow_zero]
    have hs : shifted x (n + 1) = shifted x n * (x - 2 ^ (n + 1)) := by
      unfold shifted
      rw [Finset.prod_range_succ]
    rw [Finset.sum_range_succ, ih, hf, hs]
    linear_combination shifted x n * coeff_step n

private theorem shifted_nonneg (r L : ℕ) : 0 ≤ shifted (2 ^ (r + 1)) L := by
  unfold shifted
  by_cases hr : r < L
  · apply le_of_eq
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by simp)
  · apply Finset.prod_nonneg
    intro i hi
    apply sub_nonneg.mpr
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ
      ((Finset.mem_range.mp hi).le.trans (le_of_not_gt hr)))

private theorem signs (r n : ℕ) :
    coeff (2 * n + 1) * shifted (2 ^ (r + 1)) (2 * n + 1) ≤ 0 ∧
    0 ≤ coeff (2 * n) * shifted (2 ^ (r + 1)) (2 * n) := by
  constructor
  · apply mul_nonpos_of_nonpos_of_nonneg _ (shifted_nonneg r _)
    apply div_nonpos_of_nonpos_of_nonneg _ (denom_pos _).le
    rw [pow_succ, pow_mul]
    norm_num
  · apply mul_nonneg _ (shifted_nonneg r _)
    apply div_nonneg _ (denom_pos _).le
    rw [pow_mul]
    norm_num

private abbrev Epi (A G : Type) [CommGroup A] [CommGroup G] :=
  { f : A →* G // Function.Surjective f }

private noncomputable def torsionSize (K : Type) [CommGroup K] : ℕ :=
  Nat.card (powMonoidHom (α := K) 2).ker

/- A trivial square kernel forces a finite 2-group to be trivial. -/
private theorem trivial_of_size {K : Type} [CommGroup K] (hK : IsPGroup 2 K)
    (h : torsionSize K = 1) (y : K) : y = 1 := by
  have : Subsingleton (powMonoidHom (α := K) 2).ker :=
    (Nat.card_eq_one_iff_unique.mp h).1
  have step : ∀ z : K, z ^ 2 = 1 → z = 1 := by
    intro z hz
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨z, hz⟩ : (powMonoidHom (α := K) 2).ker) 1)
  obtain ⟨n, hn⟩ := hK y
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, pow_mul] at hn
    exact ih (step _ hn)

private theorem size_of_injective {A G : Type} [CommGroup A] [CommGroup G]
    (f : A →* G) (hf : Function.Injective f) : torsionSize f.ker = 1 := by
  have : Subsingleton f.ker := by
    constructor
    intro x y
    exact Subtype.ext (hf ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm))
  exact Nat.card_unique

private theorem size_of_no_iso {A G : Type} [CommGroup A] [Finite A] [CommGroup G]
    (hA : IsPGroup 2 A) (h : ¬Nonempty (A ≃* G)) (f : Epi A G) :
    ∃ r : ℕ, (torsionSize f.val.ker : ℝ) = 2 ^ (r + 1) := by
  have hk := hA.to_subgroup f.val.ker
  obtain ⟨k, he⟩ := (hk.to_subgroup (powMonoidHom (α := ↥f.val.ker) 2).ker).exists_card_eq
  change torsionSize f.val.ker = 2 ^ k at he
  cases k with
  | zero =>
    exfalso
    apply h
    refine ⟨MulEquiv.ofBijective f.val ⟨(injective_iff_map_eq_one f.val).mpr ?_, f.property⟩⟩
    intro a ha
    exact congrArg Subtype.val (trivial_of_size hk (he.trans (pow_zero _)) ⟨a, ha⟩)
  | succ r => exact ⟨r, by exact_mod_cast he⟩

private theorem count_epi {A G : Type} [CommGroup A] [Finite A] [CommGroup G]
    (e : A ≃* G) : Nat.card (Epi A G) = Nat.card (G ≃* G) := by
  let lift : Epi A G → A ≃* G := fun f =>
    MulEquiv.ofBijective f.val
      ⟨(Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr f.property, f.property⟩
  apply Nat.card_congr
  exact
    { toFun := fun f => e.symm.trans (lift f)
      invFun := fun g => ⟨(e.trans g).toMonoidHom, (e.trans g).surjective⟩
      left_inv := by
        intro f
        apply Subtype.ext
        apply MonoidHom.ext
        intro a
        change f.val (e.symm (e a)) = f.val a
        rw [e.symm_apply_apply]
      right_inv := by
        intro g
        apply MulEquiv.ext
        intro b
        change g (e (e.symm b)) = g b
        rw [e.apply_symm_apply] }

private noncomputable def marked (A G : Type) [CommGroup A] [CommGroup G] (j : ℕ) : ℝ :=
  ∑ᶠ f : Epi A G, frames (torsionSize f.val.ker) j

private noncomputable def hit (G : Type) [CommGroup G] (d : ℕ+) : ℝ :=
  if Nonempty (correctedClassGroup d ≃* G) then 1 else 0

private noncomputable def weight (G : Type) [CommGroup G] (j : ℕ) : ℝ :=
  coeff j / (Nat.card (G ≃* G) : ℝ)

private noncomputable def cut (G : Type) [CommGroup G] (L : ℕ) (d : ℕ+) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), weight G j * marked (correctedClassGroup d) G j

private noncomputable def mass (G : Type) [CommGroup G] (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), weight G j

private theorem sum_formula (A G : Type) [CommGroup A] [CommGroup G]
    [Fintype (Epi A G)] (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), weight G j * marked A G j) =
      (∑ f : Epi A G, coeff L * shifted (torsionSize f.val.ker) L) /
        (Nat.card (G ≃* G) : ℝ) := by
  simp only [weight, marked, finsum_eq_sum_of_fintype, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [telescope]

private theorem aut_pos (G : Type) [CommGroup G] [Finite G] :
    0 < (Nat.card (G ≃* G) : ℝ) := by
  have : Nonempty (G ≃* G) := ⟨MulEquiv.refl G⟩
  exact_mod_cast (Nat.card_pos (α := G ≃* G))

private theorem exact_cut {A G : Type} [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    [Fintype (Epi A G)] (e : A ≃* G) (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), weight G j * marked A G j) = 1 := by
  rw [sum_formula]
  have he : ∀ f : Epi A G, coeff L * shifted (torsionSize f.val.ker) L = 1 := by
    intro f
    have hi : Function.Injective f.val :=
      (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr f.property
    rw [size_of_injective f.val hi, Nat.cast_one, ← telescope, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.succ_pos L))]
    · simp [coeff, denom, frames]
    · intro j _ hj
      have hf : frames 1 j = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hj)) (by simp)
      rw [hf, mul_zero]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, count_epi e, div_self (aut_pos G).ne']

private theorem sandwich (G : Type) [CommGroup G] [Finite G] (n : ℕ) (d : ℕ+) :
    cut G (2 * n + 1) d ≤ hit G d ∧ hit G d ≤ cut G (2 * n) d := by
  have : Finite (correctedClassGroup d) := sample_finite d
  have : Finite (correctedClassGroup d →* G) := FunLike.finite _
  let := Fintype.ofFinite (Epi (correctedClassGroup d) G)
  unfold cut hit
  split
  · rename_i h
    obtain ⟨e⟩ := h
    exact ⟨(exact_cut e _).le, (exact_cut e _).ge⟩
  · rename_i h
    rw [sum_formula, sum_formula]
    constructor
    · apply div_nonpos_of_nonpos_of_nonneg _ (aut_pos G).le
      apply Finset.sum_nonpos
      intro f _
      obtain ⟨r, hr⟩ := size_of_no_iso (sample_two d) h f
      rw [hr]
      exact (signs r n).1
    · apply div_nonneg _ (aut_pos G).le
      apply Finset.sum_nonneg
      intro f _
      obtain ⟨r, hr⟩ := size_of_no_iso (sample_two d) h f
      rw [hr]
      exact (signs r n).2

/- Averaging is linear even for an empty family, with division in ℝ. -/
private def twist (d₀ : ℕ) (hd₀ : 1 < d₀) (d : ℕ+) : ℕ+ :=
  ⟨d₀ * (d : ℕ), Nat.mul_pos (Nat.zero_lt_of_lt hd₀) d.pos⟩

private noncomputable def mean (d₀ : ℕ) (u : ℕ+ → ℝ) (X : ℕ) : ℝ :=
  (∑ i ∈ family d₀ X, u ⟨i.val + 1, Nat.succ_pos i.val⟩) / ((family d₀ X).card : ℝ)

private noncomputable def pairAvg (d₀ : ℕ) (hd₀ : 1 < d₀) (u v : ℕ+ → ℝ) : ℕ → ℝ :=
  mean d₀ fun d => u d * v (twist d₀ hd₀ d)

private theorem mean_linear {ι : Type} (s : Finset ι) (w : ι → ℝ) (u : ι → ℕ+ → ℝ)
    (d₀ X : ℕ) :
    mean d₀ (fun d => ∑ i ∈ s, w i * u i d) X =
      ∑ i ∈ s, w i * mean d₀ (u i) X := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [Finset.mul_sum, ← mul_div_assoc]

private def paired (d₀ : ℕ) (hd₀ : 1 < d₀) (u : ℕ+ → ℝ) (a : ℝ)
    (v : ℕ+ → ℝ) (b : ℝ) : Prop :=
  Tendsto (pairAvg d₀ hd₀ u v) atTop (𝓝 (a * b))

private theorem left_sum {d₀ : ℕ} {hd₀ : 1 < d₀} {ι : Type} (s : Finset ι)
    (w : ι → ℝ) (u : ι → ℕ+ → ℝ) {v : ℕ+ → ℝ} {b : ℝ}
    (h : ∀ i, paired d₀ hd₀ (u i) 1 v b) :
    paired d₀ hd₀ (fun d => ∑ i ∈ s, w i * u i d) (∑ i ∈ s, w i) v b := by
  unfold paired at h
  have ht : Tendsto (fun X => ∑ i ∈ s, w i * pairAvg d₀ hd₀ (u i) v X)
      atTop (𝓝 (∑ i ∈ s, w i * (1 * b))) :=
    tendsto_finsetSum s fun i _ => (h i).const_mul (w i)
  have he : pairAvg d₀ hd₀ (fun d => ∑ i ∈ s, w i * u i d) v =
      fun X => ∑ i ∈ s, w i * pairAvg d₀ hd₀ (u i) v X := by
    funext X
    simp only [pairAvg, Finset.sum_mul, mul_assoc]
    exact mean_linear s w (fun i d => u i d * v (twist d₀ hd₀ d)) d₀ X
  unfold paired
  rw [he, Finset.sum_mul]
  simpa only [one_mul] using ht

private theorem right_sum {d₀ : ℕ} {hd₀ : 1 < d₀} {ι : Type} (s : Finset ι)
    (w : ι → ℝ) (v : ι → ℕ+ → ℝ) {u : ℕ+ → ℝ} {a : ℝ}
    (h : ∀ i, paired d₀ hd₀ u a (v i) 1) :
    paired d₀ hd₀ u a (fun d => ∑ i ∈ s, w i * v i d) (∑ i ∈ s, w i) := by
  unfold paired at h
  have ht : Tendsto (fun X => ∑ i ∈ s, w i * pairAvg d₀ hd₀ u (v i) X)
      atTop (𝓝 (∑ i ∈ s, w i * (a * 1))) :=
    tendsto_finsetSum s fun i _ => (h i).const_mul (w i)
  have he : pairAvg d₀ hd₀ u (fun d => ∑ i ∈ s, w i * v i d) =
      fun X => ∑ i ∈ s, w i * pairAvg d₀ hd₀ u (v i) X := by
    funext X
    unfold pairAvg
    simp only [Finset.mul_sum]
    have swap (d : ℕ+) (i : ι) (x : ℝ) : u d * (w i * x) = w i * (u d * x) :=
      mul_left_comm _ _ _
    simp only [swap]
    exact mean_linear s w (fun i d => u d * v i (twist d₀ hd₀ d)) d₀ X
  unfold paired
  rw [he, mul_comm a, Finset.sum_mul]
  simpa only [mul_one] using ht

private theorem joint_as_pair (d₀ : ℕ) (hd₀ : 1 < d₀) (G H : Type)
    [CommGroup G] [CommGroup H] (X : ℕ) :
    jointMass d₀ hd₀ G H X = pairAvg d₀ hd₀ (hit G) (hit H) X := by
  simp only [jointMass, pairAvg, mean, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let d : ℕ+ := ⟨i.val + 1, Nat.succ_pos i.val⟩
  show (if Nonempty (correctedClassGroup d ≃* G) ∧
      Nonempty (correctedClassGroup (twist d₀ hd₀ d) ≃* H) then (1 : ℝ) else 0) =
    hit G d * hit H (twist d₀ hd₀ d)
  unfold hit
  by_cases hp : Nonempty (correctedClassGroup d ≃* G) <;>
    by_cases hq : Nonempty (correctedClassGroup (twist d₀ hd₀ d) ≃* H) <;>
    simp [hp, hq]

private theorem hit_nonneg (G : Type) [CommGroup G] (d : ℕ+) : 0 ≤ hit G d := by
  unfold hit
  split <;> norm_num

/- The odd bounds may be negative. Use them only against the opposite
even bounds, retaining the product of the two nonnegative errors. -/
private theorem rectangle {l x u m y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : l ≤ x ∧ x ≤ u) (k : m ≤ y ∧ y ≤ v) :
    l * v + u * m - u * v ≤ x * y ∧ x * y ≤ u * v := by
  have hu := hx.trans h.2
  have hv := hy.trans k.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.1 hv, mul_le_mul_of_nonneg_left k.1 hu,
      mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr k.2)]
  · exact mul_le_mul h.2 k.2 hy hu

private noncomputable def moment (d₀ : ℕ) (hd₀ : 1 < d₀)
    (G H : Type) [CommGroup G] [CommGroup H] (j k : ℕ) : ℕ → ℝ :=
  pairAvg d₀ hd₀ (cut G j) (cut H k)

private theorem joint_bounds (d₀ : ℕ) (hd₀ : 1 < d₀) (G H : Type)
    [CommGroup G] [Finite G] [CommGroup H] [Finite H] (n X : ℕ) :
    moment d₀ hd₀ G H (2 * n + 1) (2 * n) X +
      moment d₀ hd₀ G H (2 * n) (2 * n + 1) X -
      moment d₀ hd₀ G H (2 * n) (2 * n) X ≤ jointMass d₀ hd₀ G H X ∧
    jointMass d₀ hd₀ G H X ≤ moment d₀ hd₀ G H (2 * n) (2 * n) X := by
  have h (d : ℕ+) := rectangle (hit_nonneg G d) (hit_nonneg H (twist d₀ hd₀ d))
    (sandwich G n d) (sandwich H n (twist d₀ hd₀ d))
  rw [joint_as_pair]
  unfold moment pairAvg mean
  rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun i _ => (h ⟨i.val + 1, Nat.succ_pos i.val⟩).1
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun i _ => (h ⟨i.val + 1, Nat.succ_pos i.val⟩).2

private theorem two_limits {f : ℕ → ℝ} {l u : ℕ → ℕ → ℝ} {a b : ℕ → ℝ} {c : ℝ}
    (bounds : ∀ n X, l n X ≤ f X ∧ f X ≤ u n X)
    (low : ∀ n, Tendsto (l n) atTop (𝓝 (a n)))
    (high : ∀ n, Tendsto (u n) atTop (𝓝 (b n)))
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ha).1 y hy).exists
    exact ((tendsto_order.mp (low n)).1 y hn).mono fun X hX => hX.trans_le (bounds n X).1
  · intro y hy
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hb).2 y hy).exists
    exact ((tendsto_order.mp (high n)).2 y hn).mono fun X hX => (bounds n X).2.trans_lt hX

private noncomputable def sur (E : Type) [CommGroup E] (d : ℕ+) : ℝ :=
  Nat.card (Epi (correctedClassGroup d) E)

private noncomputable def flagCount (G : Type) [CommGroup G] (j : ℕ) (d : ℕ+) : ℝ :=
  marked (correctedClassGroup d) G j

def H1 : Prop :=
  ∀ (d₀ : ℕ) (hd₀ : 1 < d₀), Squarefree d₀ →
    ∀ (E F : Type) [CommGroup E] [Finite E] [CommGroup F] [Finite F],
      IsPGroup 2 E → IsPGroup 2 F →
      Tendsto (fun X : ℕ =>
        (∑ i ∈ family d₀ X,
          let d : ℕ+ := ⟨i.val + 1, Nat.succ_pos i.val⟩
          let e : ℕ+ := ⟨d₀ * (d : ℕ), Nat.mul_pos (Nat.zero_lt_of_lt hd₀) d.pos⟩
          (Nat.card { f : correctedClassGroup d →* E // Function.Surjective f } : ℝ) *
          (Nat.card { g : correctedClassGroup e →* F // Function.Surjective g } : ℝ)) /
        ((family d₀ X).card : ℝ)) atTop (𝓝 1)

def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G], IsPGroup 2 G → ∀ j : ℕ,
    ∃ (n : ℕ) (E : Fin n → CommGrpCat.{0}) (w : Fin n → ℝ),
      (∀ i, Finite (E i) ∧ IsPGroup 2 (E i)) ∧
      (∀ i, w i =
        (Nat.card (Σ p : { p : E i →* G // Function.Surjective p },
          (↥p.val.ker ≃* (Fin j → Multiplicative (ZMod 2)))) : ℝ) /
        (Nat.card (E i ≃* E i) : ℝ)) ∧
      (∑ i, w i) = 1 ∧
      ∀ (A : Type) [CommGroup A] [Finite A], IsPGroup 2 A →
        (∑ᶠ f : { f : A →* G // Function.Surjective f },
          ∏ k ∈ Finset.range j,
            ((Nat.card (powMonoidHom (α := ↥f.val.ker) 2).ker : ℝ) - 2 ^ k)) =
        ∑ i, w i * (Nat.card { g : A →* E i // Function.Surjective g } : ℝ)

def H3 : Prop :=
  Tendsto (fun L : ℕ => ∑ j ∈ Finset.range (L + 1),
    (-1 : ℝ) ^ j / ∏ i ∈ Finset.range j, ((2 : ℝ) ^ (i + 1) - 1))
    atTop (𝓝 (∏' i : ℕ, (1 - 1 / (2 : ℝ) ^ (i + 1))))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2608_00387.main := by
  intro arithmetic extensions euler d₀ hd₀ hsq G H _ _ _ _ hG hH
  have expand (T : Type) [CommGroup T] [Finite T] (hT : IsPGroup 2 T) (j : ℕ) :
      ∃ (n : ℕ) (E : Fin n → CommGrpCat.{0}) (w : Fin n → ℝ),
        (∀ i, Finite (E i) ∧ IsPGroup 2 (E i)) ∧ (∑ i, w i) = 1 ∧
        flagCount T j = fun d => ∑ i, w i * sur (E i) d := by
    obtain ⟨n, E, w, hE, _, hw, hcount⟩ := extensions T hT j
    refine ⟨n, E, w, hE, hw, ?_⟩
    funext d
    have : Finite (correctedClassGroup d) := sample_finite d
    exact hcount (correctedClassGroup d) (sample_two d)
  have mixed (j k : ℕ) :
      paired d₀ hd₀ (flagCount G j) 1 (flagCount H k) 1 := by
    obtain ⟨m, E, w, hE, hw, he⟩ := expand G hG j
    obtain ⟨n, F, z, hF, hz, hf⟩ := expand H hH k
    have base (i : Fin m) (r : Fin n) : paired d₀ hd₀ (sur (E i)) 1 (sur (F r)) 1 := by
      have : Finite (E i) := (hE i).1
      have : Finite (F r) := (hF r).1
      unfold paired
      rw [one_mul]
      exact arithmetic d₀ hd₀ hsq (E i) (F r) (hE i).2 (hF r).2
    have row (i : Fin m) : paired d₀ hd₀ (sur (E i)) 1 (flagCount H k) 1 := by
      have hr := right_sum Finset.univ z (fun r => sur (F r)) (base i)
      rw [hz] at hr
      rw [hf]
      exact hr
    have hm := left_sum Finset.univ w (fun i => sur (E i)) row
    rw [hw] at hm
    rw [he]
    exact hm
  have fixed (L M : ℕ) :
      Tendsto (moment d₀ hd₀ G H L M) atTop (𝓝 (mass G L * mass H M)) := by
    have row (j : ℕ) : paired d₀ hd₀ (flagCount G j) 1 (cut H M) (mass H M) :=
      right_sum (Finset.range (M + 1)) (weight H) (flagCount H) (mixed j)
    exact left_sum (Finset.range (L + 1)) (weight G) (flagCount G) row
  unfold H3 at euler
  have limitMass (T : Type) [CommGroup T] :
      Tendsto (mass T) atTop (𝓝 (clMass T)) := by
    have he : mass T = fun L =>
        (∑ j ∈ Finset.range (L + 1), coeff j) / (Nat.card (T ≃* T) : ℝ) := by
      funext L
      exact (Finset.sum_div _ _ _).symm
    rw [he]
    exact euler.div_const (Nat.card (T ≃* T) : ℝ)
  have evenTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have oddTop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have ge : Tendsto (fun n => mass G (2 * n)) atTop (𝓝 (clMass G)) :=
    (limitMass G).comp evenTop
  have go : Tendsto (fun n => mass G (2 * n + 1)) atTop (𝓝 (clMass G)) :=
    (limitMass G).comp oddTop
  have he : Tendsto (fun n => mass H (2 * n)) atTop (𝓝 (clMass H)) :=
    (limitMass H).comp evenTop
  have ho : Tendsto (fun n => mass H (2 * n + 1)) atTop (𝓝 (clMass H)) :=
    (limitMass H).comp oddTop
  refine two_limits
    (l := fun n X => moment d₀ hd₀ G H (2 * n + 1) (2 * n) X +
      moment d₀ hd₀ G H (2 * n) (2 * n + 1) X - moment d₀ hd₀ G H (2 * n) (2 * n) X)
    (u := fun n => moment d₀ hd₀ G H (2 * n) (2 * n))
    (a := fun n => mass G (2 * n + 1) * mass H (2 * n) +
      mass G (2 * n) * mass H (2 * n + 1) - mass G (2 * n) * mass H (2 * n))
    (b := fun n => mass G (2 * n) * mass H (2 * n))
    (joint_bounds d₀ hd₀ G H) ?_ (fun n => fixed (2 * n) (2 * n)) ?_ (ge.mul he)
  · intro n
    exact ((fixed (2 * n + 1) (2 * n)).add
      (fixed (2 * n) (2 * n + 1))).sub (fixed (2 * n) (2 * n))
  · simpa only [add_sub_cancel_right] using ((go.mul he).add (ge.mul ho)).sub (ge.mul he)

end OMA.R_arxiv_2608_00387_R2
