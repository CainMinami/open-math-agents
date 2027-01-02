import OMAStatements.S_mo_369601_c2

namespace OMA.S_mo_369601_c2
open Equiv
open scoped Classical
variable {n : ℕ} {a b : Fin n → Fin n} {i j : Fin n}

private lemma bm (g h : Perm (Fin n)) : basis g * basis h = basis (g * h) := by
  simp [basis, MonoidAlgebra.single_mul_single]

private lemma member (h : a i = a j) : swap i j ∈ blocks a := by
  intro x
  rw [swap_apply_def]
  split_ifs <;> grind

private lemma row (h : a i = a j) : rows a * basis (swap i j) = rows a := by
  unfold rows
  rw [Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨swap i j, member h⟩ : blocks a)) _ _
    (fun g => bm _ _)

private lemma col (ne : i ≠ j) (h : b i = b j) :
    basis (swap i j) * cols b = -cols b := by
  unfold cols
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨swap i j, member h⟩ : blocks b)) _ _ ?_
  intro g
  change basis (swap i j) * _ =
    -((Perm.sign (swap i j * g.val) : ℚ) • basis (swap i j * g.val))
  simp [bm, map_mul, Perm.sign_swap ne]

private lemma collision (t : Perm (Fin n)) {x y : Fin n}
    (ne : x ≠ y) (hr : a (t x) = a (t y)) (hc : b x = b y) :
    rows a * basis t * cols b = 0 := by
  have comm : swap (t x) (t y) * t = t * swap x y := by
    ext z
    simp [Perm.mul_apply, swap_apply_def, apply_ite t]
  have eq : rows a * basis t * cols b = -(rows a * basis t * cols b) := by
    calc
      _ = (rows a * basis (swap (t x) (t y))) * basis t * cols b := by rw [row hr]
      _ = _ := by
        rw [mul_assoc (rows a) _ (basis t), bm, comm, ← bm, mul_assoc,
          mul_assoc (basis t), col ne hc, mul_neg, mul_neg, mul_assoc]
  have hz : (2 : ℚ) • (rows a * basis t * cols b) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact eq.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private lemma cross (ha : a i ≠ a j) (hb : b i ≠ b j)
    (h : ∃ k, a k = a i ∧ b k = b j) :
    rows a * basis (swap i j) * cols b = 0 := by
  obtain ⟨k, hk, hl⟩ := h
  have ki : k ≠ i := by grind
  have kj : k ≠ j := by grind
  apply collision _ kj _ hl
  simpa [swap_apply_of_ne_of_ne ki kj] using hk

private lemma moved (ht : transverse a b)
    (h : ¬ ∃ k, a k = a i ∧ b k = b j)
    (l : ¬ ∃ k, a k = a j ∧ b k = b i) :
    transverse (fun x => a (swap i j x)) b := by
  intro x y hr hc
  simp only [swap_apply_def] at hr
  split_ifs at hr <;> grind [transverse]

private lemma uniqueTerm (t : Perm (Fin n))
    (ht : transverse (fun x => a (t x)) b)
    (r : blocks a) (s : blocks b) (e : r.val * t * s.val = t) : s = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply ht
  · have he := congrArg (fun g : Perm (Fin n) => g x) e
    exact (r.property (t (s.val x))).symm.trans (congrArg a he)
  · exact s.property x

private lemma diagonal (t : Perm (Fin n))
    (ht : transverse (fun x => a (t x)) b) :
    (rows a * basis t * cols b).coeff t = 1 := by
  unfold rows cols
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul, mul_smul_comm, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    basis, MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.single_mul_single, one_mul]
  rw [Fintype.sum_eq_single (1 : blocks b)]
  · rw [Fintype.sum_eq_single (1 : blocks a)]
    · simp
    · intro r hr
      have hn : r.val ≠ 1 := fun e => hr (Subtype.ext e)
      simp [hn]
  · intro s hs
    have hn (r : blocks a) : r.val * t * s.val ≠ t :=
      fun e => hs (uniqueTerm t ht r s e)
    simp [hn]

private lemma absent (h : ¬ ∃ k, a k = a j ∧ b k = b i) :
    (young a b).coeff (swap i j) = 0 := by
  have hn (r : blocks a) (s : blocks b) : r.val * s.val ≠ swap i j := by
    intro e
    have he : r.val (s.val i) = j := by
      change (r.val * s.val) i = j
      rw [e, swap_apply_left]
    exact h ⟨s.val i, (r.property _).symm.trans (congrArg a he), s.property i⟩
  unfold young rows cols
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul, mul_smul_comm, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    basis, MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.single_mul_single, one_mul,
    if_neg (hn _ _), Finset.sum_const_zero, smul_zero]

end OMA.S_mo_369601_c2

open OMA.S_mo_369601_c2

theorem OMA.solution : type_of% @OMA.S_mo_369601_c2.main := by
  intro n _ a b ht
  refine ⟨?_, ?_⟩
  · intro hz
    have d := diagonal (a := a) (b := b) 1 ht
    have unit : basis (1 : Equiv.Perm (Fin n)) = 1 := rfl
    unfold young at hz
    rw [unit, mul_one, hz] at d
    exact zero_ne_one (α := ℚ) d
  constructor
  · intro hg i j
    by_cases ha : a i = a j
    · exact ⟨1, by rw [row ha, one_smul, young]⟩
    by_cases hb : b i = b j
    · have ne : i ≠ j := by grind
      exact ⟨-1, by rw [mul_assoc, col ne hb, mul_neg, neg_one_smul, young]⟩
    refine ⟨0, ?_⟩
    rw [zero_smul]
    rcases hg i j with h | h
    · exact cross ha hb h
    · rw [Equiv.swap_comm]
      exact cross (Ne.symm ha) (Ne.symm hb) h
  · intro hx i j
    by_contra! bad
    obtain ⟨c, e⟩ := hx i j
    have d := diagonal (Equiv.swap i j) (moved ht (by simpa using bad.1) (by simpa using bad.2))
    rw [e, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, absent (by simpa using bad.2),
      smul_zero] at d
    exact zero_ne_one d
