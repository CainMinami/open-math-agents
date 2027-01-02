import OMAStatements.S_arxiv_1807_09640_c2
import Mathlib

namespace P180709640

open MvPolynomial OMA.S_arxiv_1807_09640_c2

lemma sqrt_ex (x : ℂ) : ∃ w : ℂ, x = w ^ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
  exact ⟨w, hw.symm⟩

lemma sg (r : ℕ) : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by
  rw [← mul_pow]; norm_num

lemma ev_aeval (p : Fin 3 → ℂ) (P : Polynomial ℂ) :
    eval p (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P) = P.eval (p 2) := by
  have h := Polynomial.hom_eval₂ P (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) (eval p) (X 2)
  rw [Polynomial.aeval_def, h]
  have : (eval p).comp (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) = RingHom.id ℂ := by
    ext x; simp [MvPolynomial.algebraMap_eq]
  rw [this, MvPolynomial.eval_X]; rfl

lemma ev_surface (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    eval p (surface r P) = p 1 ^ 2 + p 2 * (p 0 ^ 2 - 4 * (-1) ^ r * P.eval (p 2)) := by
  simp [surface, ev_aeval]

lemma d_aeval (p : Fin 3 → ℂ) (P : Polynomial ℂ) (i : Fin 3) :
    eval p (pderiv i (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P)) =
      P.derivative.eval (p 2) * eval p (pderiv i (X 2 : MvPolynomial (Fin 3) ℂ)) := by
  rw [Derivation.map_aeval]; simp [ev_aeval]

lemma sing_iff (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    p ∈ singular (surface r P) ↔ p 1 = 0 ∧ p 2 * p 0 = 0 ∧
      p 2 * (p 0 ^ 2 - 4 * (-1) ^ r * P.eval (p 2)) = 0 ∧
      p 0 ^ 2 = 4 * (-1) ^ r * (P.eval (p 2) + p 2 * P.derivative.eval (p 2)) := by
  have h0 : eval p (pderiv 0 (surface r P)) = 2 * (p 2 * p 0) := by
    simp [surface, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
    ring
  have h1 : eval p (pderiv 1 (surface r P)) = 2 * p 1 := by
    simp [surface, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
  have h2 : eval p (pderiv 2 (surface r P)) =
      p 0 ^ 2 - 4 * (-1) ^ r * (P.eval (p 2) + p 2 * P.derivative.eval (p 2)) := by
    simp [surface, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, ev_aeval, pderiv_X,
      Pi.single_apply]
    ring
  simp only [singular, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
    and_true, ev_surface]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2]
  constructor
  · rintro ⟨a, b, c, d⟩
    have c' : p 1 = 0 := by simpa using c
    refine ⟨c', by simpa using b, by simpa [c'] using a, by linear_combination d⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨by rw [a, c]; ring, by rw [b]; ring, by rw [a]; ring, by linear_combination d⟩

/-! The quotient map. -/

lemma quotient_part (r : ℕ) (P : Polynomial ℂ) :
    Set.image (quot r) (fibre P) = {q | eval q (surface r P) = 0} ∧
      ∀ p ∈ fibre P, sym r p ∈ fibre P ∧
        ∀ p' ∈ fibre P, quot r p = quot r p' ↔ p' = p ∨ p' = sym r p := by
  have hs := sg r
  constructor
  · ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, ev_surface]
    constructor
    · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
      simp only [fibre, Set.mem_ofPred_eq] at hp
      simp only [quot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hp]
      linear_combination (z ^ 2 * (x - (-1) ^ r * y) ^ 2) * Complex.I_sq
    · intro hq
      obtain ⟨z, hz⟩ := sqrt_ex ( (q 2))
      obtain ⟨d, hd1, hd2⟩ : ∃ d : ℂ, Complex.I * (z * d) = q 1 ∧
          d ^ 2 = q 0 ^ 2 - 4 * (-1) ^ r * P.eval (q 2) := by
        by_cases h0 : z = 0
        · obtain ⟨d, hd⟩ := sqrt_ex
            ( (q 0 ^ 2 - 4 * (-1) ^ r * P.eval (q 2)))
          refine ⟨d, ?_, hd.symm⟩
          have : q 2 = 0 := by rw [hz, h0]; ring
          rw [this] at hq
          have h1 : q 1 = 0 := by simpa using hq
          rw [h0, h1]; ring
        · have hI := Complex.I_ne_zero
          refine ⟨-Complex.I * q 1 / z, ?_, ?_⟩
          · field_simp
            linear_combination (-q 1) * Complex.I_sq
          · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero _ h0
            apply mul_left_cancel₀ hz2
            have : z ^ 2 * (-Complex.I * q 1 / z) ^ 2 = Complex.I ^ 2 * q 1 ^ 2 := by
              field_simp
            rw [this, Complex.I_sq, ← hz]
            linear_combination -hq
      refine ⟨((q 0 + d) / 2, (-1) ^ r * (q 0 - d) / 2, z), ?_, ?_⟩
      · simp only [fibre, Set.mem_ofPred_eq]
        rw [← hz]
        linear_combination (-(-1 : ℂ) ^ r / 4) * hd2 + P.eval (q 2) * hs
      · have e1 : (q 0 + d) / 2 + (-1) ^ r * ((-1) ^ r * (q 0 - d) / 2) = q 0 := by
          linear_combination ((q 0 - d) / 2) * hs
        have e2 : (q 0 + d) / 2 - (-1) ^ r * ((-1) ^ r * (q 0 - d) / 2) = d := by
          linear_combination (-(q 0 - d) / 2) * hs
        funext i
        fin_cases i
        · simpa [quot] using e1
        · simp only [quot]; simp only [e2]; simpa using hd1
        · simpa [quot] using hz.symm
  · rintro ⟨x, y, z⟩ hp
    simp only [fibre, Set.mem_ofPred_eq] at hp
    refine ⟨?_, ?_⟩
    · simp only [fibre, sym, Set.mem_ofPred_eq]
      rw [neg_sq, ← hp]; linear_combination (x * y) * hs
    · rintro ⟨x', y', z'⟩ hp'
      simp only [fibre, Set.mem_ofPred_eq] at hp'
      have hs0 : ((-1 : ℂ) ^ r) ≠ 0 := by intro h; rw [h] at hs; simp at hs
      constructor
      · intro h
        have a0 : x + (-1) ^ r * y = x' + (-1) ^ r * y' := by simpa [quot] using congrFun h 0
        have a1 : z * (x - (-1) ^ r * y) = z' * (x' - (-1) ^ r * y') := by
          simpa [quot] using congrFun h 1
        have a2 : z ^ 2 = z' ^ 2 := by simpa [quot] using congrFun h 2
        rw [← a2, ← hp] at hp'
        have key : ∀ t : ℂ, t * t = 1 → z' = t * z →
            x' - (-1) ^ r * y' = t * (x - (-1) ^ r * y) →
            ((x', y', z') : ℂ × ℂ × ℂ) = (x, y, z) ∨ (x', y', z') = sym r (x, y, z) := by
          intro t ht h1 h2
          rcases mul_self_eq_one_iff.mp ht with rfl | rfl
          · left
            have hx : x' = x := by linear_combination (-a0 + h2) / 2
            have hy : y' = y := by
              apply mul_left_cancel₀ hs0; linear_combination (-a0 - h2) / 2
            rw [hx, hy, h1, one_mul]
          · right
            have hx : x' = (-1) ^ r * y := by linear_combination (-a0 + h2) / 2
            have hy : y' = (-1) ^ r * x := by
              apply mul_left_cancel₀ hs0; linear_combination (-a0 - h2) / 2 - x * hs
            simp only [sym]
            rw [hx, hy, h1, neg_one_mul]
        by_cases hz : z = 0
        · have hz' : z' = 0 := by
            have : z' ^ 2 = 0 := by rw [← a2, hz]; ring
            simpa using this
          have : (x' - (-1) ^ r * y') ^ 2 = (x - (-1) ^ r * y) ^ 2 := by
            linear_combination (-(x + (-1) ^ r * y + x' + (-1) ^ r * y')) * a0 -
              4 * (-1) ^ r * hp'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h3 | h3
          · exact key 1 (by ring) (by rw [hz, hz']; ring) (by rw [h3]; ring)
          · exact key (-1) (by ring) (by rw [hz, hz']; ring) (by rw [h3]; ring)
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp a2.symm with h3 | h3
          · refine key 1 (by ring) (by rw [h3]; ring) ?_
            apply mul_left_cancel₀ hz; rw [h3] at a1; linear_combination -a1
          · refine key (-1) (by ring) (by rw [h3]; ring) ?_
            apply mul_left_cancel₀ hz; rw [h3] at a1; linear_combination a1
      · rintro (h | h)
        · rw [h]
        · rw [h]
          funext i
          fin_cases i
          · simp [quot, sym]; linear_combination -x * hs
          · simp [quot, sym]; linear_combination (-Complex.I * z * x) * hs
          · simp [quot, sym]

/-! Factoring `P` at a point. -/

lemma split_at {r : ℕ} (h : Fin r → ℂ) (z : ℂ) :
    ∃ Q : Polynomial ℂ, Q.eval z ≠ 0 ∧
      ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2)) =
        (Polynomial.X - Polynomial.C z) ^ (Finset.univ.filter fun i => h i ^ 2 = z).card * Q := by
  classical
  refine ⟨∏ i ∈ Finset.univ.filter (fun i => ¬ h i ^ 2 = z),
    (Polynomial.X - Polynomial.C (h i ^ 2)), ?_, ?_⟩
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp only [Finset.mem_filter] at hi
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact fun h0 => hi.2 (sub_eq_zero.mp h0).symm
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => h i ^ 2 = z)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => Polynomial.X - Polynomial.C z), Finset.prod_const]
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [hi.2]

/-! Roots. -/

lemma unit_cases (s : ℤˣ) : s = 1 ∨ s = -1 := Int.units_eq_one_or s

lemma root_apply {r : ℕ} {i j : Ix r} (s t : ℤˣ) (l : Ix r) :
    (e i s + e j t) l = (if l = i then (s : ℤ) else 0) + (if l = j then (t : ℤ) else 0) := by
  simp [e, Pi.single_apply]

lemma e_apply {r : ℕ} (i : Ix r) (s : ℤˣ) (l : Ix r) :
    e i s l = if l = i then (s : ℤ) else 0 := by
  simp [e, Pi.single_apply]

lemma root_sum {r : ℕ} {i j : Ix r} (s t : ℤˣ) (H : Ix r → ℂ) :
    ∑ l, (((e i s + e j t) l : ℤ) : ℂ) * H l = (s : ℤ) * H i + (t : ℤ) * H j := by
  simp_rw [root_apply]
  push_cast
  simp [add_mul, Finset.sum_add_distrib]

/-- Roots vanishing at `(h,0,0)` and supported on coordinates with square `z`. -/
def cls {r : ℕ} (h : Fin r → ℂ) (z : ℂ) : Set (Ix r → ℤ) :=
  {α ∈ vanishing h | ∀ i, α i ≠ 0 → (Sum.elim h 0 i : ℂ) ^ 2 = z}

lemma mem_cls {r : ℕ} (h : Fin r → ℂ) (z : ℂ) (α : Ix r → ℤ) :
    α ∈ cls h z ↔ ∃ i j s t, i ≠ j ∧ α = e i s + e j t ∧
      (Sum.elim h 0 i : ℂ) ^ 2 = z ∧ (Sum.elim h 0 j : ℂ) ^ 2 = z ∧
      ((s : ℤ) : ℂ) * (Sum.elim h 0 i : ℂ) + ((t : ℤ) : ℂ) * (Sum.elim h 0 j : ℂ) = 0 := by
  constructor
  · rintro ⟨⟨⟨i, j, s, t, hij, rfl⟩, h0⟩, h1⟩
    refine ⟨i, j, s, t, hij, rfl, h1 i ?_, h1 j ?_, ?_⟩
    · simp [e_apply, hij]
    · simp [e_apply, hij.symm]
    · rw [← root_sum]; exact h0
  · rintro ⟨i, j, s, t, hij, rfl, hi, hj, h0⟩
    refine ⟨⟨⟨i, j, s, t, hij, rfl⟩, ?_⟩, ?_⟩
    · rw [root_sum]; exact h0
    · intro l hl
      by_cases h1 : l = i
      · rw [h1]; exact hi
      · by_cases h2 : l = j
        · rw [h2]; exact hj
        · simp [e_apply, h1, h2] at hl

lemma card_cls {r : ℕ} (h : Fin r → ℂ) (z : ℂ) :
    Fintype.card {i : Ix r // (Sum.elim h 0 i : ℂ) ^ 2 = z} =
      (Finset.univ.filter fun i => h i ^ 2 = z).card + if z = 0 then 2 else 0 := by
  classical
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, Fintype.card_subtype]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, Ne.symm hz]

lemma cls_rootA {r : ℕ} (h : Fin r → ℂ) (z : ℂ) (hz : z ≠ 0) (k : ℕ)
    (hk : Fintype.card {i : Ix r // (Sum.elim h 0 i : ℂ) ^ 2 = z} = k + 1) :
    RootA k (cls h z) := by
  classical
  obtain ⟨w, hw⟩ := sqrt_ex ( z)
  have hw0 : w ≠ 0 := by rintro rfl; exact hz (by rw [hw]; ring)
  have hs : ∀ i : {i : Ix r // (Sum.elim h 0 i : ℂ) ^ 2 = z},
      ∃ s : ℤˣ, (Sum.elim h 0 i.1 : ℂ) = ((s : ℤ) : ℂ) * w := by
    rintro ⟨i, hi⟩
    rw [hw] at hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h1 | h1
    · exact ⟨1, by simpa using h1⟩
    · exact ⟨-1, by simpa using h1⟩
  choose s hs using hs
  let E := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨E.toEmbedding.trans (Function.Embedding.subtype _), fun a => s (E a), ?_⟩
  ext α
  rw [mem_cls]
  simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  have neg_e : ∀ (i : Ix r) (t : ℤˣ), e i (-t) = - e i t := by
    intro i t; ext l; simp [e, Pi.single_apply]; split_ifs <;> simp
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, h0⟩
    have hi' := hs ⟨i, hi⟩
    have hj' := hs ⟨j, hj⟩
    obtain ⟨a, ha⟩ := E.surjective ⟨i, hi⟩
    obtain ⟨b, hb⟩ := E.surjective ⟨j, hj⟩
    have hab : a ≠ b := by
      rintro rfl; rw [ha] at hb; exact hij (congrArg Subtype.val hb)
    simp only at hi' hj'
    rw [hi', hj'] at h0
    have h1 : ((σ * s ⟨i, hi⟩ + τ * s ⟨j, hj⟩ : ℤ) : ℂ) = 0 := by
      apply mul_right_cancel₀ hw0; push_cast; linear_combination h0
    have h2 : (σ * s ⟨i, hi⟩ + τ * s ⟨j, hj⟩ : ℤ) = 0 := by exact_mod_cast h1
    rcases unit_cases (s ⟨i, hi⟩) with h3 | h3 <;> rcases unit_cases (s ⟨j, hj⟩) with h4 | h4 <;>
      rcases unit_cases σ with h5 | h5 <;> rcases unit_cases τ with h6 | h6 <;>
      simp [h3, h4, h5, h6] at h2
    all_goals first
      | (refine ⟨a, b, hab, ?_⟩; rw [ha, hb, h3, h4, h5, h6]; simp [neg_e, sub_eq_add_neg]; done)
      | (refine ⟨b, a, hab.symm, ?_⟩; rw [ha, hb, h3, h4, h5, h6]
         simp [neg_e, sub_eq_add_neg, add_comm]; done)
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨(E a).1, (E b).1, s (E a), -s (E b), ?_, ?_, (E a).2, (E b).2, ?_⟩
    · intro h1; exact hab (E.injective (Subtype.ext h1))
    · rw [neg_e, sub_eq_add_neg]
    · rw [hs (E a), hs (E b)]
      rcases unit_cases (s (E a)) with h3 | h3 <;> rcases unit_cases (s (E b)) with h4 | h4 <;>
        simp [h3, h4]

lemma cls_rootD {r : ℕ} (h : Fin r → ℂ) (m : ℕ)
    (hm : Fintype.card {i : Ix r // (Sum.elim h 0 i : ℂ) ^ 2 = 0} = m) :
    RootD m (cls h 0) := by
  classical
  let E := (Fintype.equivFinOfCardEq hm).symm
  refine ⟨E.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext α
  rw [mem_cls]
  simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, h0⟩
    obtain ⟨a, ha⟩ := E.surjective ⟨i, hi⟩
    obtain ⟨b, hb⟩ := E.surjective ⟨j, hj⟩
    refine ⟨a, b, σ, τ, ?_, by rw [ha, hb]⟩
    rintro rfl; rw [ha] at hb; exact hij (congrArg Subtype.val hb)
  · rintro ⟨a, b, σ, τ, hab, rfl⟩
    refine ⟨(E a).1, (E b).1, σ, τ, ?_, rfl, (E a).2, (E b).2, ?_⟩
    · intro h1; exact hab (E.injective (Subtype.ext h1))
    · have h1 := (E a).2
      have h2 := (E b).2
      rw [pow_eq_zero_iff two_ne_zero] at h1 h2
      rw [h1, h2]; ring

/-- When no `h i` is zero, the roots at `z = 0` are `± e ± e'` on the last two coordinates. -/
lemma cls_zero {r : ℕ} (h : Fin r → ℂ) (h0 : ∀ i, h i ≠ 0) (α : Ix r → ℤ) :
    α ∈ cls h 0 ↔ ∃ s t, α = e (Sum.inr 0) s + e (Sum.inr 1) t := by
  rw [mem_cls]
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, -⟩
    rcases i with i | i
    · simp [h0 i] at hi
    rcases j with j | j
    · simp [h0 j] at hj
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact ⟨σ, τ, rfl⟩
    · exact ⟨τ, σ, add_comm _ _⟩
    · simp at hij
  · rintro ⟨s, t, rfl⟩
    exact ⟨_, _, s, t, by simp, rfl, by simp, by simp, by simp⟩

lemma val0 {r : ℕ} (s t : ℤˣ) :
    (e (Sum.inr 0) s + e (Sum.inr 1) t : Ix r → ℤ) (Sum.inr 0) = s := by simp [e]

lemma val1 {r : ℕ} (s t : ℤˣ) :
    (e (Sum.inr 0) s + e (Sum.inr 1) t : Ix r → ℤ) (Sum.inr 1) = t := by simp [e]

lemma e_neg {r : ℕ} (i : Ix r) (t : ℤˣ) : e i (-t) = - e i t := by
  ext l; simp only [e_apply, Pi.neg_apply]; split_ifs <;> simp

def em (r : ℕ) : Fin 2 ↪ Ix r := ⟨![Sum.inr 0, Sum.inr 1], by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩

lemma last_rootA {r : ℕ} (h : Fin r → ℂ) (h0 : ∀ i, h i ≠ 0) (u : ℤˣ) :
    RootA 1 {α ∈ cls h 0 | α (Sum.inr 0) * α (Sum.inr 1) = (u : ℤ)} := by
  refine ⟨em r, ![1, -u], ?_⟩
  ext α
  simp only [Set.mem_ofPred_eq, cls_zero h h0]
  constructor
  · rintro ⟨⟨s, t, rfl⟩, h1⟩
    rw [val0, val1] at h1
    have h3 : s * t = u := by exact_mod_cast h1
    subst h3
    rcases unit_cases s with rfl | rfl
    · refine ⟨0, 1, by simp, ?_⟩
      show _ = e (Sum.inr 0) 1 - e (Sum.inr 1) (-(1 * t))
      rw [e_neg, one_mul]; abel
    · refine ⟨1, 0, by simp, ?_⟩
      show _ = e (Sum.inr 1) (-(-1 * t)) - e (Sum.inr 0) 1
      rw [e_neg, neg_one_mul, neg_neg]; abel
  · rintro ⟨a, b, hab, rfl⟩
    have key1 : e (Sum.inr 0 : Ix r) 1 - e (Sum.inr 1) (-u) = e (Sum.inr 0) 1 + e (Sum.inr 1) u := by
      rw [e_neg]; abel
    have key2 : e (Sum.inr 1 : Ix r) (-u) - e (Sum.inr 0) 1 =
        e (Sum.inr 0) (-1) + e (Sum.inr 1) (-u) := by
      rw [e_neg _ 1]; abel
    fin_cases a <;> fin_cases b
    · simp at hab
    · show (∃ s t, e (Sum.inr 0 : Ix r) 1 - e (Sum.inr 1) (-u) = _) ∧
        (e (Sum.inr 0) 1 - e (Sum.inr 1) (-u) : Ix r → ℤ) _ *
        (e (Sum.inr 0) 1 - e (Sum.inr 1) (-u) : Ix r → ℤ) _ = _
      rw [key1, val0, val1]
      exact ⟨⟨1, u, rfl⟩, by simp⟩
    · show (∃ s t, e (Sum.inr 1 : Ix r) (-u) - e (Sum.inr 0) 1 = _) ∧
        (e (Sum.inr 1) (-u) - e (Sum.inr 0) 1 : Ix r → ℤ) _ *
        (e (Sum.inr 1) (-u) - e (Sum.inr 0) 1 : Ix r → ℤ) _ = _
      rw [key2, val0, val1]
      exact ⟨⟨-1, -u, rfl⟩, by simp⟩
    · simp at hab

/-! Local forms. -/

lemma localA_ne (r : ℕ) (Q : Polynomial ℂ) (k : ℕ) (p : Fin 3 → ℂ) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (h2 : p 2 ≠ 0) (hQ : Q.eval (p 2) ≠ 0) :
    LocalA k (surface r ((Polynomial.X - Polynomial.C (p 2)) ^ (k + 1) * Q)) p := by
  refine ⟨X 0, X 2 - C (p 2), X 1, X 2, -C (4 * (-1) ^ r) * X 2 * Polynomial.aeval (X 2) Q,
    ⟨by simp [h0], by simp, by simp [h1], ?_⟩, by simpa using h2, ?_, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply]
  · simp [ev_aeval, h2, hQ]
  · simp only [surface, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    ring

lemma localD_zero (r : ℕ) (Q : Polynomial ℂ) (k : ℕ) (p : Fin 3 → ℂ) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (h2 : p 2 = 0) (hQ : Q.eval 0 ≠ 0) :
    LocalD (k + 2) (surface r ((Polynomial.X - Polynomial.C 0) ^ k * Q)) p := by
  refine ⟨X 0, X 2, X 1, 1, -C (4 * (-1) ^ r) * Polynomial.aeval (X 2) Q,
    ⟨by simp [h0], by simp [h2], by simp [h1], ?_⟩, by simp, ?_, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply]
  · simp [ev_aeval, h2, hQ]
  · simp only [surface, map_mul, map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.C_0, sub_zero, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
    ring

lemma localA_zero (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) (h0 : p 0 ≠ 0) (h1 : p 1 = 0)
    (h2 : p 2 = 0) (hP : p 0 ^ 2 = 4 * (-1) ^ r * P.eval 0) :
    LocalA 1 (surface r P) p := by
  obtain ⟨R, hR⟩ : Polynomial.X ∣ P - Polynomial.C (P.eval 0) := by
    rw [Polynomial.X_dvd_iff]; simp [Polynomial.coeff_zero_eq_eval_zero]
  have hP' : P = Polynomial.C (P.eval 0) + Polynomial.X * R := by rw [← hR]; ring
  set G : MvPolynomial (Fin 3) ℂ :=
    X 0 ^ 2 - C (p 0 ^ 2) - C (4 * (-1) ^ r) * (X 2 * Polynomial.aeval (X 2) R) with hG
  have hGs : surface r P = X 1 ^ 2 + X 2 * G := by
    have : Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P =
        C (P.eval 0) + X 2 * Polynomial.aeval (X 2) R := by
      conv_lhs => rw [hP']
      simp [MvPolynomial.algebraMap_eq]
    have h5 : (C (p 0 ^ 2) : MvPolynomial (Fin 3) ℂ) = C (4 * (-1) ^ r) * C (P.eval 0) := by
      rw [hP, C_mul]
    rw [surface, this, hG, h5]
    ring
  have g0 : eval p G = 0 := by simp [hG, h2]
  have d0 : eval p (pderiv 0 G) = 2 * p 0 := by
    simp [hG, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
  have d1 : eval p (pderiv 1 G) = 0 := by
    simp [hG, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
  have hhalf : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * C (1 / 2) * 4 = 1 := by
    rw [show (4 : MvPolynomial (Fin 3) ℂ) = C 4 from (map_ofNat C 4).symm, ← C_mul, ← C_mul]
    norm_num
  refine ⟨C (1 / 2) * (X 2 + G), C (1 / 2) * (X 2 - G), X 1, 1, -1,
    ⟨by simp [g0, h2], by simp [g0, h2], by simp [h1], ?_⟩, by simp, by simp, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply, d0, d1, Derivation.leibniz]
    intro h; apply h0; linear_combination -h
  · rw [hGs]
    linear_combination (-X 2 * G) * hhalf

theorem final {r : ℕ} (h : Fin r → ℂ) (P : Polynomial ℂ)
    (hP : P = ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2))) :
    ∃ piece : (Fin 3 → ℂ) → Set (Ix r → ℤ),
        (∀ p ∈ singular (surface r P),
          (∃ k, 1 ≤ k ∧ LocalA k (surface r P) p ∧ RootA k (piece p)) ∨
          (∃ m, 3 ≤ m ∧ LocalD m (surface r P) p ∧ RootD m (piece p))) ∧
        (⋃ p ∈ singular (surface r P), piece p) = vanishing h ∧
        ∀ p ∈ singular (surface r P), ∀ q ∈ singular (surface r P), p ≠ q →
          ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0 := by
  classical
  have hs := sg r
  have hs0 : ((-1 : ℂ) ^ r) ≠ 0 := by intro h; rw [h] at hs; simp at hs
  obtain ⟨x0, hx0⟩ := sqrt_ex ( (4 * (-1) ^ r * P.eval 0))
  have hP0 : P.eval 0 ≠ 0 → ∀ i, h i ≠ 0 := by
    intro h1 i h2
    apply h1
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h2])
  have hx00 : P.eval 0 ≠ 0 → x0 ≠ 0 := by
    rintro h1 rfl
    simp [h1] at hx0
  let sgn : (Fin 3 → ℂ) → ℤˣ := fun p => if p 0 = x0 then 1 else -1
  let piece : (Fin 3 → ℂ) → Set (Ix r → ℤ) := fun p =>
    {α ∈ cls h (p 2) | p 2 = 0 → P.eval 0 ≠ 0 → α (Sum.inr 0) * α (Sum.inr 1) = (sgn p : ℤ)}
  have piece_ne : ∀ p, ¬ (p 2 = 0 ∧ P.eval 0 ≠ 0) → piece p = cls h (p 2) := by
    intro p hp; ext α
    simp only [piece, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ h1 h2; exact absurd ⟨h1, h2⟩ hp
  have piece_eq : ∀ p, p 2 = 0 → P.eval 0 ≠ 0 →
      piece p = {α ∈ cls h 0 | α (Sum.inr 0) * α (Sum.inr 1) = (sgn p : ℤ)} := by
    intro p h1 h2; ext α; simp [piece, h1, h2]
  -- multiplicity at a nonzero point
  have mult : ∀ z : ℂ, z ≠ 0 →
      ((P.eval z = 0 ∧ P.derivative.eval z = 0) ↔
        2 ≤ (Finset.univ.filter fun i => h i ^ 2 = z).card) := by
    intro z hz
    obtain ⟨Q, hQ, hPQ⟩ := split_at h z
    rw [← hP] at hPQ
    generalize (Finset.univ.filter fun i => h i ^ 2 = z).card = k at hPQ ⊢
    rw [hPQ]
    rcases k with _ | _ | k
    · simp [hQ]
    · simp [hQ]
    · simp [pow_succ]
  refine ⟨piece, ?_, ?_, ?_⟩
  · intro p hp
    rw [sing_iff] at hp
    obtain ⟨a1, a2, a3, a4⟩ := hp
    by_cases hz : p 2 = 0
    · by_cases h0 : P.eval 0 = 0
      · right
        have hp0 : p 0 = 0 := by
          rw [hz, h0] at a4; simpa using a4
        obtain ⟨Q, hQ, hPQ⟩ := split_at h 0
        have hc := card_cls h 0
        rw [← hP] at hPQ
        generalize (Finset.univ.filter fun i => h i ^ 2 = 0).card = k at hPQ hc
        have hk : 1 ≤ k := by
          rcases k with _ | k
          · rw [hPQ] at h0; simp [hQ] at h0
          · omega
        rw [piece_ne p (by simp [h0]), hz]
        refine ⟨k + 2, by omega, ?_, cls_rootD h _ (by simpa using hc)⟩
        rw [hPQ]
        exact localD_zero r Q k p hp0 a1 hz hQ
      · left
        have h4 : p 0 ^ 2 = 4 * (-1) ^ r * P.eval 0 := by rw [a4, hz]; ring
        refine ⟨1, le_rfl, localA_zero r P p ?_ a1 hz h4, ?_⟩
        · intro h5; rw [h5] at h4; simp [h0] at h4
        · rw [piece_eq p hz h0]; exact last_rootA h (hP0 h0) _
    · left
      have hp0 : p 0 = 0 := by simpa [hz] using a2
      have e1 : P.eval (p 2) = 0 := by
        rw [hp0] at a3; simpa [hz, hs0] using a3
      have e2 : P.derivative.eval (p 2) = 0 := by
        rw [hp0, e1] at a4; simpa [hz, hs0] using a4.symm
      have hk := (mult _ hz).mp ⟨e1, e2⟩
      obtain ⟨Q, hQ, hPQ⟩ := split_at h (p 2)
      have hc := card_cls h (p 2)
      rw [← hP] at hPQ
      generalize (Finset.univ.filter fun i => h i ^ 2 = p 2).card = k at hPQ hc hk
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [piece_ne p (by simp [hz])]
      refine ⟨k, by omega, ?_, cls_rootA h _ hz k (by simpa [hz] using hc)⟩
      have := localA_ne r Q k p hp0 a1 hz hQ
      rwa [← hPQ] at this
  · apply Set.Subset.antisymm
    · intro α hα
      simp only [Set.mem_iUnion] at hα
      obtain ⟨p, _, hα⟩ := hα
      exact hα.1.1
    · intro α hα
      obtain ⟨⟨i, j, s, t, hij, rfl⟩, h0⟩ := hα
      rw [root_sum] at h0
      have hsq : (Sum.elim h 0 i : ℂ) ^ 2 = (Sum.elim h 0 j : ℂ) ^ 2 := by
        rcases unit_cases s with rfl | rfl <;> rcases unit_cases t with rfl | rfl <;>
          simp at h0 <;> [skip; skip; skip; skip]
        · rw [eq_neg_of_add_eq_zero_left h0]; ring
        · rw [show (Sum.elim h 0 i : ℂ) = Sum.elim h 0 j by linear_combination h0]
        · rw [show (Sum.elim h 0 i : ℂ) = Sum.elim h 0 j by linear_combination -h0]
        · rw [show (Sum.elim h 0 i : ℂ) = -Sum.elim h 0 j by linear_combination -h0]; ring
      generalize hz : (Sum.elim h 0 i : ℂ) ^ 2 = z at hsq
      have hmem : e i s + e j t ∈ cls h z :=
        (mem_cls h z _).mpr ⟨i, j, s, t, hij, rfl, hz, hsq.symm, h0⟩
      simp only [Set.mem_iUnion]
      by_cases hz0 : z = 0
      · subst hz0
        by_cases hp0 : P.eval 0 = 0
        · refine ⟨![0, 0, 0], ?_, ?_⟩
          · rw [sing_iff]; simp [hp0]
          · rw [piece_ne _ (by simp [hp0])]; simpa using hmem
        · obtain ⟨s', t', hst⟩ := (cls_zero h (hP0 hp0) _).mp hmem
          rcases unit_cases (s' * t') with hu | hu
          · refine ⟨![x0, 0, 0], ?_, ?_⟩
            · rw [sing_iff]; simp [hx0]
            · rw [piece_eq _ (by simp) hp0]
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = 1 := by rw [← Units.val_mul, hu]; rfl
              rw [hst, val0, val1, this]; simp [sgn]
          · refine ⟨![-x0, 0, 0], ?_, ?_⟩
            · rw [sing_iff]; simp [hx0]
            · rw [piece_eq _ (by simp) hp0]
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = -1 := by rw [← Units.val_mul, hu]; rfl
              have hne : -x0 ≠ x0 := by
                intro h5; exact hx00 hp0 (by linear_combination (-1 / 2 : ℂ) * h5)
              rw [hst, val0, val1, this]; simp [sgn, hne]
      · refine ⟨![0, 0, z], ?_, ?_⟩
        · have hk : 2 ≤ (Finset.univ.filter fun i => h i ^ 2 = z).card := by
            have hc := card_cls h z
            simp only [hz0, if_false, add_zero] at hc
            rw [← hc]
            have : Nontrivial {i : Ix r // (Sum.elim h 0 i : ℂ) ^ 2 = z} :=
              ⟨⟨i, hz⟩, ⟨j, hsq.symm⟩, fun h6 => hij (congrArg Subtype.val h6)⟩
            exact Fintype.one_lt_card
          obtain ⟨b1, b2⟩ := (mult z hz0).mpr hk
          rw [sing_iff]; simp [b1, b2]
        · rw [piece_ne _ (by simp [hz0])]; simpa using hmem
  · intro p hp q hq hpq α hα β hβ
    rw [sing_iff] at hp hq
    obtain ⟨a1, a2, a3, a4⟩ := hp
    obtain ⟨b1, b2, b3, b4⟩ := hq
    by_cases h2 : p 2 = q 2
    · have h00 : p 0 ≠ q 0 := by
        intro h0; apply hpq; funext i; fin_cases i
        · exact h0
        · exact a1.trans b1.symm
        · exact h2
      by_cases hz : p 2 = 0
      · have hz' : q 2 = 0 := h2 ▸ hz
        rw [hz] at a4; rw [hz'] at b4
        have a5 : p 0 ^ 2 = x0 ^ 2 := by rw [a4, ← hx0]; ring
        have b5 : q 0 ^ 2 = x0 ^ 2 := by rw [b4, ← hx0]; ring
        have hp0 : P.eval 0 ≠ 0 := by
          intro h7
          rw [h7] at hx0
          rw [← hx0] at a5 b5
          apply h00
          rw [show p 0 = 0 by simpa using a5, show q 0 = 0 by simpa using b5]
        rw [piece_eq p hz hp0] at hα
        rw [piece_eq q hz' hp0] at hβ
        obtain ⟨α1, α2⟩ := hα
        obtain ⟨β1, β2⟩ := hβ
        obtain ⟨s, t, rfl⟩ := (cls_zero h (hP0 hp0) _).mp α1
        obtain ⟨s', t', rfl⟩ := (cls_zero h (hP0 hp0) _).mp β1
        have hsum : ∑ i : Ix r, (e (Sum.inr 0) s + e (Sum.inr 1) t : Ix r → ℤ) i *
            (e (Sum.inr 0) s' + e (Sum.inr 1) t' : Ix r → ℤ) i = (s : ℤ) * s' + t * t' := by
          rw [Fintype.sum_sum_type, Fin.sum_univ_two, val0, val1, val0, val1]; simp [e_apply]
        rw [hsum]
        have hσ : sgn p = - sgn q := by
          simp only [sgn]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp a5 with c1 | c1 <;>
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp b5 with c2 | c2
          · exact absurd (c1.trans c2.symm) h00
          · rw [if_pos c1, if_neg]; · simp
            intro c3; exact h00 (c1.trans c3.symm)
          · rw [if_pos c2, if_neg]
            intro c3; exact h00 (c3.trans c2.symm)
          · exact absurd (c1.trans c2.symm) h00
        have α3 : (s : ℤ) * t = sgn p := by rw [← α2, val0, val1]
        have β3 : (s' : ℤ) * t' = sgn q := by rw [← β2, val0, val1]
        rw [hσ, Units.val_neg, ← β3] at α3
        rcases unit_cases s with rfl | rfl <;> rcases unit_cases t with rfl | rfl <;>
          rcases unit_cases s' with rfl | rfl <;> rcases unit_cases t' with rfl | rfl <;>
          simp at α3 ⊢
      · have hz' : q 2 ≠ 0 := h2 ▸ hz
        exact absurd ((show p 0 = 0 by simpa [hz] using a2).trans
          (show q 0 = 0 by simpa [hz'] using b2).symm) h00
    · apply Finset.sum_eq_zero
      intro i _
      by_contra h9
      have h10 := mul_ne_zero_iff.mp h9
      exact h2 ((hα.1.2 i h10.1).symm.trans (hβ.1.2 i h10.2))

end P180709640

open P180709640 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640_c2.main := by
  intro r P hr hM hd
  refine ⟨quotient_part r P, ?_, fun h hP => final h P hP⟩
  have hsp := IsAlgClosed.splits P
  have hc : P.roots.card = r := by rw [← hd]; exact (Polynomial.splits_iff_card_roots.mp hsp)
  obtain ⟨l, hl⟩ := Quot.exists_rep P.roots
  have hl' : (l : Multiset ℂ) = P.roots := hl
  have hlen : l.length = r := by rw [← hc, ← hl']; simp
  subst hlen
  choose g hg using fun i : Fin l.length => sqrt_ex ( (l.get i))
  refine ⟨g, ?_⟩
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM (by rw [hc, hd])
  conv_lhs => rw [← this, ← hl']
  simp_rw [← hg]
  rw [Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
  rfl
