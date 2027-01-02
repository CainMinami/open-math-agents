import OMAStatements.S_mo_92058_c2

namespace OMA.S_mo_92058_c2
open MvPolynomial
noncomputable section
open scoped Classical

variable {n : ℕ} {ι : Type} [Fintype ι]

lemma lm (d : ι →₀ ℕ) : L n ι (monomial d 1) = liftMon d := by
  change (basisMonomials ι ℂ).constr ℂ liftMon ((basisMonomials ι ℂ) d) = _
  rw [Module.Basis.constr_basis]

lemma lb (b : Box n ι) : L n ι (monomial (expOf b) 1) = X (.inr b) := by
  rw [lm, liftMon, Finset.sum_eq_single b]
  · have h (i : ι) : red i (b i) (expOf b i) = 1 := by
      change red i (b i) (b i).val = 1
      rw [red, dif_pos (b i).isLt, if_pos rfl]
    simp [h]
  · intro c _ hc
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    have hz : red i (c i) (expOf b i) = 0 := by
      change red i (c i) (b i).val = 0
      rw [red, dif_pos (b i).isLt, if_neg (fun e => hi (Fin.ext e.symm))]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
  · simp

lemma boxInd (n : ℕ) (Q : P ι → Prop)
    (base : ∀ b : Box n ι, Q (monomial (expOf b) 1))
    (step : ∀ (i : ι) (p : P ι), (∀ k : Fin (N n), Q (X i ^ k.val * p)) →
      Q (X i ^ N n * p))
    (add : ∀ p q, Q p → Q q → Q (p+q))
    (sm : ∀ (a : ℂ) p, Q p → Q (a • p)) (p : P ι) : Q p := by
  induction p using MvPolynomial.induction_on' with
  | add => exact add _ _ ‹_› ‹_›
  | monomial d a =>
    suffices h : Q (monomial d 1) by simpa [smul_monomial] using sm a _ h
    induction d using (measure (fun e : ι →₀ ℕ => e.degree)).wf.induction with
    | h d ih =>
      by_cases hd : ∀ i, d i < N n
      · have he : expOf (n := n) (fun i => ⟨d i, hd i⟩) = d := by ext; rfl
        exact he ▸ base (fun i => ⟨d i, hd i⟩)
      push Not at hd
      obtain ⟨i, hi⟩ := hd
      obtain ⟨e, he⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
      rw [he, monomial_single_add]
      apply step
      intro k
      rw [← monomial_single_add]
      apply ih
      change (Finsupp.single i k.val + e).degree < d.degree
      rw [he, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
      exact Nat.add_lt_add_right k.isLt _

lemma prodRed (d : ι →₀ ℕ) (b : Box n ι) (i : ι) (a : ℕ) :
    (∏ j, red j (b j) ((Finsupp.single i a + d) j)) =
    red i (b i) (a + d i) * ∏ j ∈ Finset.univ.erase i, red j (b j) (d j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]

lemma recL (i : ι) (p : P ι) :
    L n ι (X i ^ N n * p) =
      -∑ k : Fin (N n), X (.inl (i,k)) * L n ι (X i ^ k.val * p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq, Finset.sum_add_distrib, neg_add]
  | monomial d a =>
    suffices h : L n ι (X i ^ N n * monomial d 1) =
        -∑ k : Fin (N n), X (.inl (i,k)) * L n ι (X i ^ k.val * monomial d 1) by
      simpa only [smul_neg, Finset.smul_sum, ← mul_smul_comm, ← map_smul,
        smul_monomial, smul_eq_mul, mul_one] using congrArg (a • ·) h
    simp only [← monomial_single_add, lm, liftMon, prodRed, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N n)))), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [red, dif_neg (by omega), Nat.add_sub_cancel_left,
      neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm (d i)]
    simp only [mul_assoc]

variable (move : G n → ι → ι)
  (one : move 1 = id) (act : ∀ g h, move (g*h) = move g ∘ move h)

include act in
lemma fixed (j : Idx n ι) (h : G n) :
    rename (move h) (gen move j) = gen move j := by
  rcases j with ⟨i,k⟩ | b
  · simp only [gen]
    change (rename (move h)).toRingHom _ = _
    rw [← Polynomial.coeff_map]
    congr 1
    unfold orbitPoly
    have hx (j : ι) : (rename (move h) : P ι →ₐ[ℂ] P ι).toRingHom (X j) = X (move h j) := rename_X _ _
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, 
      hx]
    simpa only [Equiv.coe_mulLeft, act, Function.comp_def] using Equiv.prod_comp (Equiv.mulLeft h)
      (fun g => Polynomial.X - Polynomial.C (X (move g i) : P ι))
  · rw [gen, avg, map_smul, map_sum]
    congr 1
    simp only [rename_rename]
    simpa only [Equiv.coe_mulLeft, act, Function.comp_def] using
      Equiv.sum_comp (Equiv.mulLeft h) (fun g => rename (move g) (monomial (expOf b) (1 : ℂ)))

include one in
lemma recX (i : ι) : (X i : P ι) ^ N n =
    -∑ k : Fin (N n), gen move (.inl (i,k)) * X i ^ k.val := by
  have hd : (orbitPoly move i).natDegree = N n := by
    unfold orbitPoly
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)]
    simp [N]
  have hm : (orbitPoly move i).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)
  have hz : (orbitPoly move i).eval (X i) = 0 := by
    unfold orbitPoly
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : G n))
    simp [one]
  rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hm.coeff_natDegree,
    one_mul, hd, add_comm] at hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  exact eq_neg_of_add_eq_zero_left hz

include act in
lemma avgMul (j : Idx n ι) (p : P ι) :
    avg move (gen move j * p) = gen move j * avg move p := by
  simp only [avg, map_mul, fixed move act, ← Finset.mul_sum, mul_smul_comm]

omit [Fintype ι] in
lemma avgFixed {p : P ι} (h : ∀ g, rename (move g) p = p) : avg move p = p := by
  have hn : (N n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  simp only [avg, h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ hn p

include one act in
lemma evalL (p : P ι) : aeval (gen move) (L n ι p) = avg move p := by
  induction p using boxInd (ι := ι) n with
  | base b => rw [lb b, aeval_X]; rfl
  | step i p ih =>
    rw [recL, map_neg, map_sum]
    simp only [map_mul, aeval_X, ih, ← avgMul move act]
    rw [recX move one i, neg_mul, Finset.sum_mul]
    simp only [mul_assoc, avg, map_neg, map_sum, smul_neg, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_neg_distrib]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp [avg, Finset.sum_add_distrib, smul_add]
  | sm a p hp =>
    rw [map_smul, map_smul, hp]
    simp only [avg, map_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _

def J : Ideal (P (Idx n ι)) :=
  Ideal.span (insert (L n ι 1 - 1) (Set.range fun t : Box n ι × Idx n ι =>
    rel move t.1 t.2))

abbrev proj := Ideal.Quotient.mkₐ ℂ (J move)

lemma multL (j : Idx n ι) (p : P ι) :
    proj move (L n ι (p * gen move j)) = proj move (X j) * proj move (L n ι p) := by
  induction p using boxInd (ι := ι) n with
  | base b =>
    rw [lb b, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(b,j), rfl⟩)
  | step i p ih =>
    rw [mul_assoc, recL, recL, ← map_mul, mul_neg, Finset.mul_sum, map_neg, map_neg,
      map_sum, map_sum]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm (X j), map_mul, map_mul (proj move) (X (.inl (i,k))),
      map_mul (proj move) (X j), ← mul_assoc, ih]
  | add p q hp hq =>
    rw [add_mul, map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | sm a p hp =>
    rw [smul_mul_assoc, map_smul, map_smul, hp, map_smul, map_smul, mul_smul_comm]

lemma recover (q : P (Idx n ι)) :
    proj move (L n ι (aeval (gen move) q)) = proj move q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h : proj move (L n ι 1) = proj move 1 :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [aeval_C, show (algebraMap ℂ (P ι) a) = a • (1 : P ι) by simp [Algebra.smul_def],
      map_smul, map_smul, h, ← map_smul]
    simp [Algebra.smul_def]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, aeval_X, multL, hp, map_mul, mul_comm]

include one act in
lemma present : Presentation move := by
  constructor
  · intro p
    constructor
    · intro h
      exact ⟨L n ι p, (evalL move one act p).trans (avgFixed move h)⟩
    · rintro ⟨q, rfl⟩ g
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, fixed move act]
  · apply le_antisymm
    · intro q hq
      change aeval (gen move) q = 0 at hq
      apply (Ideal.Quotient.eq_zero_iff_mem (I := J move)).mp
      change proj move q = 0
      rw [← recover move q, hq, map_zero, map_zero]
    · apply Ideal.span_le.mpr
      rintro q (rfl | ⟨⟨b,j⟩, rfl⟩)
      · change aeval (gen move) (L n ι 1 - 1) = 0
        rw [map_sub, evalL move one act, avgFixed move (fun g => map_one _), map_one, sub_self]
      · change aeval (gen move) (rel move b j) = 0
        rw [rel, map_sub, evalL move one act, mul_comm _ (gen move j), avgMul move act,
          map_mul, aeval_X, aeval_X]
        exact sub_self _

end
end OMA.S_mo_92058_c2

open OMA.S_mo_92058_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_92058_c2.main := by
  intro n m _ _
  constructor
  · exact present _ rfl (fun _ _ => rfl)
  · apply present
    · funext s
      exact Sym.map_id' s
    · intro g h
      funext s
      exact (Sym.map_map g h s).symm
