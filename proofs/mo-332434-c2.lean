import OMAStatements.S_mo_332434_c2

open OMA.S_mo_332434_c2

namespace Detect

@[simp] lemma left {a b : ℕ} (i : Fin a) :
    splitFin (Fin.castAdd b i) = Sum.inl i := by
  exact finSumFinEquiv.symm_apply_apply (Sum.inl i)

@[simp] lemma right {a b : ℕ} (i : Fin b) :
    splitFin (Fin.natAdd a i) = Sum.inr i := by
  exact finSumFinEquiv.symm_apply_apply (Sum.inr i)

def test {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℤ) : ℤ :=
  ∑ i, if b i then x i else 0

lemma testAdd {a b : ℕ} (f : Fin (a+b) → Bool) (x : Fin (a+b) → ℤ) :
    test f x = test (fun i => f (Fin.castAdd b i)) (fun i => x (Fin.castAdd b i)) +
      test (fun i => f (Fin.natAdd a i)) (fun i => x (Fin.natAdd a i)) := by
  exact Fin.sum_univ_add _

def Good (t : Tests) : Prop :=
  ∀ x : Fin t.cols → ℤ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) →
    (∀ r, test (t.bit r) x = 0) → ∀ i, x i = 0

lemma compTest {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℤ) :
    test (fun i => !(b i)) x = (∑ i, x i) - test b x := by
  unfold test
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> simp [h]

lemma goodGrow {t : Tests} (ht : Good t) : Good (grow t) := by
  intro x hx h
  let u := fun i : Fin t.cols => x (Fin.castAdd (t.cols + t.rows) i)
  let v := fun i : Fin t.cols => x (Fin.natAdd t.cols (Fin.castAdd t.rows i))
  let w := fun i : Fin t.rows => x (Fin.natAdd t.cols (Fin.natAdd t.cols i))
  have hv : ∑ i, v i = 0 := by
    have e := h (Fin.castAdd (t.rows + t.rows) (0 : Fin 1))
    erw [testAdd (a := t.cols) (b := t.cols + t.rows), testAdd (a := t.cols) (b := t.rows)] at e
    simp only [grow, splitThree, left, right, Sum.map_inl,
      Sum.map_inr, id_eq] at e
    simpa [test, v] using e
  have rows (r : Fin t.rows) :
      test (t.bit r) u = 0 ∧ test (t.bit r) v = 0 ∧ w r = 0 := by
    have e₁ : test (t.bit r) u + (test (t.bit r) v + w r) = 0 := by
      have e := h (Fin.natAdd 1 (Fin.castAdd t.rows r))
      erw [testAdd (a := t.cols) (b := t.cols + t.rows), testAdd (a := t.cols) (b := t.rows)] at e
      simp only [grow, splitThree, left, right, Sum.map_inl, Sum.map_inr, id_eq] at e
      simpa [test, u, v, w] using e
    have e₂ : test (t.bit r) u + test (fun i => !(t.bit r i)) v = 0 := by
      have e := h (Fin.natAdd 1 (Fin.natAdd t.rows r))
      erw [testAdd (a := t.cols) (b := t.cols + t.rows), testAdd (a := t.cols) (b := t.rows)] at e
      simp only [grow, splitThree, left, right, Sum.map_inl, Sum.map_inr, id_eq] at e
      simpa [test, u, v] using e
    rw [compTest, hv] at e₂
    have hw : -1 ≤ w r ∧ w r ≤ 1 := hx _
    omega
  have hu := ht u (fun _ => hx _) (fun r => (rows r).1)
  have hv' := ht v (fun _ => hx _) (fun r => (rows r).2.1)
  intro i
  refine Fin.addCases (m := t.cols) (n := t.cols + t.rows) ?_ ?_ i
  · exact hu
  · intro j
    refine Fin.addCases (m := t.cols) (n := t.rows) ?_ ?_ j
    · exact hv'
    · exact fun r => (rows r).2.2

lemma goodBlock (k : ℕ) : Good (block k) := by
  induction k with
  | zero =>
    unfold block Good seed
    intro x _ h i
    have e := h (0 : Fin 1)
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    simpa [test] using e
  | succ k ih => exact goodGrow ih

lemma goodJoin {s t : Tests} (hs : Good s) (ht : Good t) : Good (join s t) := by
  intro x hx h i
  refine Fin.addCases (m := s.cols) (n := t.cols) ?_ ?_ i
  · apply hs (fun j => x (Fin.castAdd t.cols j)) (fun _ => hx _)
    intro r
    have e := h (Fin.castAdd t.rows r)
    erw [testAdd (a := s.cols) (b := t.cols)] at e
    simp only [join, left, right] at e
    simpa [test] using e
  · apply ht (fun j => x (Fin.natAdd s.cols j)) (fun _ => hx _)
    intro r
    have e := h (Fin.natAdd s.rows r)
    erw [testAdd (a := s.cols) (b := t.cols)] at e
    simp only [join, left, right] at e
    simpa [test] using e

lemma restrictGood {t : Tests} (ht : Good t) {d : ℕ} (h : d ≤ t.cols)
    (x : Fin d → ℤ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1)
    (he : ∀ r, test (fun i => t.bit r (Fin.castLE h i)) x = 0) :
    ∀ i, x i = 0 := by
  let y : Fin t.cols → ℤ := fun i => if hi : i.val < d then x ⟨i, hi⟩ else 0
  have hy (i : Fin d) : y (Fin.castLE h i) = x i := by
    simp [y, i.isLt]
  have bound (i) : -1 ≤ y i ∧ y i ≤ 1 := by
    unfold y
    split
    · exact hx _
    · norm_num
  have eq (r) : test (t.bit r) y = 0 := by
    unfold test
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
    · rw [Finset.sum_image (Fin.castLE_injective h).injOn]
      simp only [hy]
      exact he r
    · intro i _ hi
      have hn : ¬ i.val < d := by
        intro hi'
        exact hi (Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, rfl⟩)
      simp [y, hn]
  intro i
  rw [← hy, ht y bound eq]

def diff {q : ℕ} (a b c : Option (Fin q)) : ℤ :=
  (if a = c then 0 else 1) - (if b = c then 0 else 1)

lemma sumDiff {d q : ℕ} (x y z : Word d q) (h : distance x z = distance y z) :
    ∑ i, diff (x i) (y i) (z i) = 0 := by
  unfold diff
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  unfold distance at h
  exact_mod_cast h

lemma resolves {t : Tests} (ht : Good t) {d : ℕ} (q : ℕ) (h : d ≤ t.cols) :
    Resolves t d q := by
  refine ⟨h, ?_⟩
  intro x y he
  have base := sumDiff x y (landmark t h none) (congrFun he none)
  have row (r : Fin t.rows) (c : Option (Fin q)) :
      test (fun i => t.bit r (Fin.castLE h i)) (fun i => diff (x i) (y i) c) = 0 := by
    let b := fun i => t.bit r (Fin.castLE h i)
    let f := fun a => test b (fun i => diff (x i) (y i) a)
    have same (a : Option (Fin q)) : f a = f none := by
      cases a with
      | none => rfl
      | some a =>
        have e := sumDiff x y (landmark t h (some (r,a))) (congrFun he (some (r,a)))
        apply sub_eq_zero.mp
        unfold f test
        rw [← Finset.sum_sub_distrib]
        calc
          _ = (∑ i, diff (x i) (y i) (landmark t h (some (r,a)) i)) -
              (∑ i, diff (x i) (y i) (landmark t h none i)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp only [landmark, b]
            split <;> simp
          _ = 0 := by rw [e, base, sub_self]
    have total : ∑ a, f a = 0 := by
      unfold f test
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hb : b i = true
      · simp only [hb, if_true, diff, Finset.sum_sub_distrib]
        have aux (a : Option (Fin q)) : (∑ j : Option (Fin q), if a = j then (0 : ℤ) else 1) =
            (∑ _j : Option (Fin q), (1 : ℤ)) - 1 := by
          have one : (∑ j : Option (Fin q), if a = j then (1 : ℤ) else 0) = 1 := by simp
          conv_rhs => rhs; rw [← one]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : a = j <;> simp [hj]
        rw [aux, aux, sub_self]
      · simp [hb]
    change f c = 0
    simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
    rw [same]
    exact (mul_eq_zero.mp total).resolve_left (by positivity)
  funext i
  have eq := restrictGood ht h (fun j => diff (x j) (y j) (x i))
    (by intro j; unfold diff; split <;> split <;> omega) (fun r => row r (x i)) i
  by_contra ne
  simp [diff, Ne.symm ne] at eq

lemma sizes (k : ℕ) :
    (block k).cols = k * 2^k + 1 ∧ (block k).rows + 1 = 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [block, grow, pow_succ] at *
    constructor
    · rw [ih.1]
      nlinarith [ih.2]
    · omega

end Detect

open Detect

theorem OMA.solution : type_of% @OMA.S_mo_332434_c2.main := by
  refine ⟨sizes, ?_, ?_, ?_, ?_⟩
  · intro k d q h
    exact resolves (goodBlock k) q (by rw [(sizes k).1]; exact h)
  · intro k l d q h
    apply resolves (goodJoin (goodBlock k) (goodBlock l)) q
    change d ≤ (block k).cols + (block l).cols
    rwa [(sizes k).1, (sizes l).1]
  · decide
  · intro q
    exact resolves (goodJoin (goodBlock 7) (goodBlock 5)) q (by decide)
