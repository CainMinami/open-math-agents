import OMAStatements.S_mo_310624_c2

open OMA.S_mo_310624_c2 Set
open scoped ContDiff

noncomputable section
namespace FiberCalculation

private lemma splitLeft (F : V → W) (p q : Frame) (z : V) (A B C : Set V)
    (hd : Disjoint A B) (hf : (hits z (A ∪ B) C).Finite) :
    linking F p q z (A ∪ B) C = linking F p q z A C + linking F p q z B C := by
  have e : hits z (A ∪ B) C = hits z A C ∪ hits z B C := by
    ext x
    simp [hits, or_and_right]
  have d : Disjoint (hits z A C) (hits z B C) :=
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha.1 hb.1
  rw [e, Set.finite_union] at hf
  unfold linking
  rw [e, finsum_mem_union d hf.1 hf.2]

private lemma splitRight (F : V → W) (p q : Frame) (z : V) (A C D : Set V)
    (hd : Disjoint C D) (hf : (hits z A (C ∪ D)).Finite) :
    linking F p q z A (C ∪ D) = linking F p q z A C + linking F p q z A D := by
  have e : hits z A (C ∪ D) = hits z A C ∪ hits z A D := by
    ext x
    simp [hits, and_or_left]
  have d : Disjoint (hits z A C) (hits z A D) :=
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha.2 hb.2
  rw [e, Set.finite_union] at hf
  unfold linking
  rw [e, finsum_mem_union d hf.1 hf.2]

lemma total (F : V → W) (p q : Frame) (z : V) (A B C D : Set V)
    (h : Admissible F p q z A B C D) :
    hopf F p q z = linking F p q z A C + linking F p q z A D +
      linking F p q z B C + linking F p q z B D := by
  obtain ⟨_, _, _, _, ⟨e, d, _⟩, ⟨e', d', _⟩, _, _, _, hf, _⟩ := h
  unfold hopf
  rw [e, e'] at hf ⊢
  rw [splitLeft F p q z A B _ d hf,
    splitRight F p q z A C D d' (hf.subset fun _ hx => ⟨Or.inl hx.1, hx.2⟩),
    splitRight F p q z B C D d' (hf.subset fun _ hx => ⟨Or.inr hx.1, hx.2⟩),
    ← add_assoc]

/- 反例。把 ℝ⁴ 写成两个平面向量 (a,b) 与 (c,d)。
   目标射线 (0,k,1) 的原像由两张斜率为 ±√k 的去心平面组成。 -/
def exampleMap (x : V) : W :=
  ![x 0 * x 3 - x 1 * x 2, x 2 ^ 2 + x 3 ^ 2, x 0 ^ 2 + x 1 ^ 2]

def point (k : ℝ) : Frame where
  u := ![1,0,0]
  v := ![0,1,-k]
  w := ![0,0,1]
  pos := by simp [Matrix.det_fin_three]

def sheet (t : ℝ) : Set V :=
  {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ x 2 = t * x 0 ∧ x 3 = t * x 1}

lemma smooth : SmoothSphereMap exampleMap := by
  intro x hx
  refine ⟨ContDiff.contDiffAt ?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [exampleMap] <;> fun_prop
  · intro e
    have h := congrFun e 1
    have g := congrFun e 2
    simp [exampleMap] at h g
    apply hx
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2), sq_nonneg (x 3)]
  · intro r _
    funext i
    fin_cases i <;> simp [exampleMap] <;> ring

lemma inRay (k : ℝ) (y : W) :
    y ∈ ray (point k) ↔ y 0 = 0 ∧ y 1 - k * y 2 = 0 ∧ 0 < y 2 := by
  simp [ray, point, coord, Fin.sum_univ_succ, sub_eq_add_neg]

lemma sheet_sub (t : ℝ) : sheet t ⊆ fiber exampleMap (point (t^2)) := by
  rintro x ⟨h, e, g⟩
  refine ⟨?_, (inRay _ _).mpr ?_⟩
  · rintro rfl
    simp at h
  · simp [exampleMap, e, g, h]
    constructor <;> ring

lemma proportional (x : V) (t : ℝ) (hp : 0 < x 0 ^ 2 + x 1 ^ 2)
    (h : x 0 * x 3 - x 1 * x 2 = 0)
    (g : x 0 * x 2 + x 1 * x 3 = t * (x 0 ^ 2 + x 1 ^ 2)) : x ∈ sheet t := by
  refine ⟨hp, mul_left_cancel₀ hp.ne' ?_, mul_left_cancel₀ hp.ne' ?_⟩
  · linear_combination x 0 * g - x 1 * h
  · linear_combination x 1 * g + x 0 * h

lemma sheets (t : ℝ) :
    fiber exampleMap (point (t^2)) = sheet t ∪ sheet (-t) := by
  refine le_antisymm ?_ (union_subset (sheet_sub t) (by simpa using sheet_sub (-t)))
  rintro x ⟨_, h⟩
  obtain ⟨e, g, hp⟩ := (inRay _ _).mp h
  simp [exampleMap] at e g hp
  have E : (x 0 * x 2 + x 1 * x 3)^2 = (t * (x 0 ^ 2 + x 1 ^ 2))^2 := by
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * g - (x 0 * x 3 - x 1 * x 2) * e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp E with d | d
  · exact Or.inl (proportional x t hp e d)
  · exact Or.inr (proportional x (-t) hp e (by rw [neg_mul, d]))

lemma positive (a b : ℝ) (h : ¬ (a = 0 ∧ b = 0)) : 0 < a^2 + b^2 := by
  by_contra! hn
  exact h ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg a]⟩

lemma sheet_connected (t : ℝ) : IsConnected (sheet t) := by
  let L : ℂ → V := fun z => ![z.re, z.im, t * z.re, t * z.im]
  have hc : Continuous L := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [L] <;> fun_prop
  have he : sheet t = L '' ({0}ᶜ : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨h, e, g⟩
      refine ⟨⟨x 0, x 1⟩, ?_, ?_⟩
      · change (⟨x 0, x 1⟩ : ℂ) ≠ 0
        intro hz
        have a := congrArg Complex.re hz
        have b := congrArg Complex.im hz
        simp at a b
        simp [a,b] at h
      · funext i
        fin_cases i <;> simp [L, e, g]
    · rintro ⟨z, hz, rfl⟩
      change z ≠ 0 at hz
      exact ⟨positive z.re z.im (fun h => hz (Complex.ext h.1 h.2)), rfl, rfl⟩
  rw [he]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Complex.finrank_real_complex]))
    (0 : ℂ)).image L hc.continuousOn

lemma sheet_closed (t : ℝ) : IsClosed (insert 0 (sheet t)) := by
  have e : insert 0 (sheet t) =
      {x : V | x 2 = t * x 0} ∩ {x : V | x 3 = t * x 1} := by
    ext x
    constructor
    · rintro (rfl | ⟨_, a, b⟩)
      · simp
      · exact ⟨a, b⟩
    · rintro ⟨(a : x 2 = t * x 0), (b : x 3 = t * x 1)⟩
      by_cases h : x 0 = 0 ∧ x 1 = 0
      · left
        funext i
        fin_cases i <;> simp [a, b, h.1, h.2]
      · exact Or.inr ⟨positive _ _ h, a, b⟩
  rw [e]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

lemma two (t : ℝ) (ht : t ≠ 0) :
    TwoComponents (fiber exampleMap (point (t^2))) (sheet t) (sheet (-t)) := by
  refine ⟨sheets t, disjoint_left.mpr ?_, sheet_connected _, sheet_connected _,
    sheet_closed _, sheet_closed _⟩
  rintro x ⟨h,a,b⟩ ⟨_,c,d⟩
  have e : t * x 0 = 0 := by linarith
  have g : t * x 1 = 0 := by linarith
  simp [(mul_eq_zero.mp e).resolve_left ht, (mul_eq_zero.mp g).resolve_left ht] at h

/- 沿各坐标线限制后为二次多项式，直接求其在零处的导数。 -/
lemma diffQuad (a b c : ℝ) :
    deriv (fun r : ℝ => a + r * b + r * r * c) 0 = b := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa [Pi.add_def] using (((h.mul_const b).const_add a).add ((h.mul h).mul_const c)).deriv

lemma gradU (k : ℝ) (x : V) (i : Fin 4) :
    partialAt (coord (point k).u ∘ exampleMap) x i =
      ![x 3, -x 2, -x 1, x 0] i := by
  unfold partialAt
  refine Eq.trans ?_ (diffQuad (x 0 * x 3 - x 1 * x 2) _ 0)
  congr 1
  funext r
  fin_cases i <;>
    simp [coord, point, exampleMap, Fin.sum_univ_succ] <;> ring

lemma gradV (k : ℝ) (x : V) (i : Fin 4) :
    partialAt (coord (point k).v ∘ exampleMap) x i =
      ![-2*k*x 0, -2*k*x 1, 2*x 2, 2*x 3] i := by
  unfold partialAt
  refine Eq.trans ?_ (diffQuad (x 2 ^ 2 + x 3 ^ 2 - k * (x 0 ^ 2 + x 1 ^ 2)) _
    (![-k,-k,1,1] i))
  congr 1
  funext r
  fin_cases i <;>
    simp [coord, point, exampleMap, Fin.sum_univ_succ] <;> ring

lemma rankTwo (t : ℝ) (ht : t ≠ 0) (x : V) (hx : x ∈ sheet t) :
    minor exampleMap (point (t^2)) x 2 3 ≠ 0 := by
  obtain ⟨h, a, b⟩ := hx
  have e : minor exampleMap (point (t^2)) x 2 3 = -2 * t * (x 0 ^ 2 + x 1 ^ 2) := by
    simp [minor, gradU, gradV, a, b]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ht) h.ne'

lemma regularPoint (t : ℝ) (ht : t ≠ 0) : Regular exampleMap (point (t^2)) := by
  intro x hx
  refine ⟨2, 3, ?_⟩
  rw [sheets] at hx
  rcases hx with h | h
  · exact rankTwo t ht x h
  · simpa using rankTwo (-t) (neg_ne_zero.mpr ht) x h


def direction : V := ![0,0,1,0]

def crossPoint (t s : ℝ) : V := ![1 / (t-s), 0, t * (1 / (t-s)), 0]

lemma uniqueHit (t s : ℝ) (hne : t ≠ s) :
    hits direction (sheet t) (sheet s) = {crossPoint t s} := by
  have hd := sub_ne_zero.mpr hne
  ext x
  constructor
  · rintro ⟨⟨_, e, f⟩, ⟨_, g, h⟩⟩
    simp [direction] at g h
    have ha : x 0 = 1 / (t-s) := by
      apply (eq_div_iff hd).mpr
      linear_combination g - e
    have hb : x 1 = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination h - f
    change x = crossPoint t s
    funext i
    fin_cases i <;> simp [crossPoint, e, f, ha, hb]
  · rintro (rfl : x = crossPoint t s)
    have hp : 0 < (1 / (t-s)) ^ 2 := sq_pos_of_ne_zero (one_div_ne_zero hd)
    have e : t * (1 / (t-s)) - 1 = s * (1 / (t-s)) := by
      field_simp
      ring
    simp [hits, sheet, crossPoint, direction] at hp e ⊢
    exact ⟨hp, e⟩

lemma signedDet (t s : ℝ) (hne : t ≠ s) :
    jac exampleMap (point (t^2)) (point (s^2)) direction (crossPoint t s) =
      4 * t * s * (t-s)^2 * (1 / (t-s))^4 := by
  have hd := sub_ne_zero.mpr hne
  have e : crossPoint t s - direction =
      (![1 / (t-s), 0, s * (1 / (t-s)), 0] : V) := by
    funext i
    fin_cases i <;> simp [crossPoint, direction]
    field_simp
    ring
  unfold jac
  rw [e]
  simp [minor, gradU, gradV, crossPoint]
  field_simp
  ring

lemma count (t s : ℝ) (hne : t ≠ s) :
    linking exampleMap (point (t^2)) (point (s^2)) direction (sheet t) (sheet s) =
      if 0 < 4 * t * s * (t-s)^2 * (1 / (t-s))^4 then (1 : ℤ) else -1 := by
  unfold linking
  rw [uniqueHit t s hne, finsum_mem_singleton, signedDet t s hne]


lemma transversePair (t s : ℝ) (ht : t ≠ 0) (hs : s ≠ 0) (hne : t ≠ s) :
    (hits direction (sheet t) (sheet s)).Finite ∧
    ∀ x ∈ hits direction (sheet t) (sheet s),
      jac exampleMap (point (t^2)) (point (s^2)) direction x ≠ 0 := by
  rw [uniqueHit t s hne]
  refine ⟨finite_singleton _, ?_⟩
  rintro x (rfl : x = crossPoint t s)
  rw [signedDet t s hne]
  have hd := sub_ne_zero.mpr hne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht) hs)
    (pow_ne_zero _ hd)) (pow_ne_zero _ (one_div_ne_zero hd))

lemma valid : Admissible exampleMap (point 1) (point 4) direction
    (sheet 1) (sheet (-1)) (sheet 2) (sheet (-2)) := by
  have h₁ := two 1 (by norm_num)
  have h₂ := two 2 (by norm_num)
  have r₁ := regularPoint 1 (by norm_num)
  have r₂ := regularPoint 2 (by norm_num)
  norm_num at h₁ h₂ r₁ r₂
  refine ⟨smooth, ?_, r₁, r₂, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro y ha hb
    rw [inRay] at ha hb
    linarith [ha.2.1, ha.2.2, hb.2.1]
  · intro e
    have := congrFun e 2
    simp [direction] at this
  · simp [h₁.1, sheet, direction]
  · simp [h₂.1, sheet, direction]
  · have ac := transversePair 1 2 (by norm_num) (by norm_num) (by norm_num)
    have ad := transversePair 1 (-2) (by norm_num) (by norm_num) (by norm_num)
    have bc := transversePair (-1) 2 (by norm_num) (by norm_num) (by norm_num)
    have bd := transversePair (-1) (-2) (by norm_num) (by norm_num) (by norm_num)
    norm_num at ac ad bc bd
    have E : hits direction (fiber exampleMap (point 1)) (fiber exampleMap (point 4)) =
        (hits direction (sheet 1) (sheet 2) ∪ hits direction (sheet 1) (sheet (-2))) ∪
        (hits direction (sheet (-1)) (sheet 2) ∪ hits direction (sheet (-1)) (sheet (-2))) := by
      rw [h₁.1, h₂.1]
      ext x
      simp only [hits, mem_setOf, mem_union]
      tauto
    rw [E]
    refine ⟨(ac.1.union ad.1).union (bc.1.union bd.1), ?_⟩
    rintro x ((h | h) | (h | h))
    · exact ac.2 x h
    · exact ad.2 x h
    · exact bc.2 x h
    · exact bd.2 x h

end FiberCalculation
end

open FiberCalculation in
theorem OMA.solution : type_of% @OMA.S_mo_310624_c2.main := by
  refine ⟨total, exampleMap, point 1, point 4, direction,
    sheet 1, sheet (-1), sheet 2, sheet (-2), valid, ?_⟩
  have ac := count 1 2 (by norm_num)
  have ad := count 1 (-2) (by norm_num)
  have bc := count (-1) 2 (by norm_num)
  have bd := count (-1) (-2) (by norm_num)
  norm_num at ac ad bc bd
  rw [total _ _ _ _ _ _ _ _ valid, ac, ad, bc, bd]
  norm_num
