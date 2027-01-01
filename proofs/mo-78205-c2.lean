import OMAStatements.S_mo_78205_c2

open OMA.S_mo_78205_c2

namespace EllipsoidProof

variable {d : ℕ} {x a c t : Fin d → ℝ} {u : Fin d → Fin d → ℝ}

noncomputable def Q (x a c : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, a j * (axis x i j - c j) ^ 2

def Grad (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (a c t : Fin d → ℝ) : Prop :=
  ∀ i j, a j * (axis x i j - c j) = t i * u i j

lemma diag (g : Grad x u a c t) (i : Fin d) :
    t i * u i i = a i * (x i - c i) := by
  simpa [axis] using (g i i).symm

lemma off (g : Grad x u a c t) {i j : Fin d} (h : i ≠ j) :
    t i * u i j = a j * (-c j) := by
  simpa [axis, Ne.symm h] using (g i j).symm

lemma expandQ (i : Fin d) :
    Q x a c i = (∑ j, a j * c j ^ 2) + a i * x i * (x i - 2 * c i) := by
  have h : ∀ j, a j * (axis x i j - c j) ^ 2 =
      a j * c j ^ 2 + if j = i then a i * x i * (x i - 2 * c i) else 0 := by
    intro j
    by_cases e : j = i
    · subst j
      simp [axis]
      ring
    · simp [axis, e]
  simp only [Q, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma balance (g : Grad x u a c t) {i k : Fin d} (h : i ≠ k) :
    Q x a c i - Q x a c k = t i * chord x u i k - t k * chord x u k i := by
  rw [expandQ, expandQ, chord, chord]
  linear_combination x i * (diag g i).symm + x i * (off g h.symm).symm -
    x k * (diag g k).symm - x k * (off g h).symm

lemma outward (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 < t i) (g : Grad x u a c t) (hq : ∀ i, Q x a c i = 1)
    {i k : Fin d} (h : i ≠ k) : 0 < chord x u i k := by
  have p : 0 < a i * x i ^ 2 + a k * x k ^ 2 :=
    add_pos (mul_pos (ha i) (pow_pos (hx i) _)) (mul_pos (ha k) (pow_pos (hx k) _))
  have e : 2 * (t i * chord x u i k) = a i * x i ^ 2 + a k * x k ^ 2 := by
    have b := balance g h
    rw [hq, hq] at b
    unfold chord at b ⊢
    linear_combination -b + x i * diag g i - x k * off g h +
      x k * diag g k - x i * off g h.symm
  exact pos_of_mul_pos_right (show 0 < (2 * t i) * chord x u i k by
    rw [mul_assoc, e]; exact p) (by have := ht i; positivity)

variable [NeZero d]

lemma ratios (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, 0 < t i) (g : Grad x u a c t) (hq : ∀ i, Q x a c i = 1)
    (i : Fin d) : t i = t 0 * weight x u i := by
  by_cases h : i = 0
  · simp [h, weight]
  rw [weight, if_neg h, ← mul_div_assoc, eq_div_iff (outward hx ha ht g hq h).ne']
  have b := balance g h
  rw [hq, hq] at b
  linarith

lemma necessary (hx : ∀ i, 0 < x i) {E} (he : fits x u E) : compatible x u := by
  obtain ⟨ha,hq,hn⟩ := he
  choose t ht g using hn
  have r := ratios hx ha ht g hq
  refine ⟨fun _ _ h => outward hx ha ht g hq h, ?_, ?_⟩
  · intro j i k hi hk
    apply mul_left_cancel₀ (ht 0).ne'
    rw [← mul_assoc, ← mul_assoc, ← r, ← r, off g hi, off g hk]
  · intro j i hi
    apply lt_of_mul_lt_mul_left _ (ht 0).le
    rw [← mul_assoc, ← mul_assoc, ← r, ← r, off g hi, diag g]
    exact mul_lt_mul_of_pos_left (by linarith [hx j]) (ha j)

lemma sufficient [Nontrivial (Fin d)] (hx : ∀ i, 0 < x i)
    (hu : ∀ i, ∑ j, u i j ^ 2 = 1) (hc : compatible x u) : ∃ E, fits x u E := by
  choose k hk using (fun j : Fin d => exists_ne j)
  let w := weight x u
  let b := fun j => w (k j) * u (k j) j
  let A := fun j => (w j * u j j - b j) / x j
  let C := fun j => -(b j / A j)
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases h : i = 0
    · simp [w, weight, h]
    · simpa only [w, weight, if_neg h] using
        div_pos (hc.1 0 i (Ne.symm h)) (hc.1 i 0 h)
  have ha : ∀ j, 0 < A j := fun j =>
    div_pos (sub_pos.mpr (hc.2.2 j _ (hk j))) (hx j)
  have g : Grad x u A C w := by
    intro i j
    have e : A j * (-C j) = b j := by
      simp only [C, neg_neg, mul_div_cancel₀ _ (ha j).ne']
    by_cases h : i = j
    · subst i
      have f : A j * x j = w j * u j j - b j := div_mul_cancel₀ _ (hx j).ne'
      rw [axis, if_pos rfl]
      linear_combination e + f
    · rw [axis, if_neg (Ne.symm h), zero_sub, e]
      exact hc.2.1 j _ _ (hk j) h
  let R := Q x A C 0
  have level : ∀ i, Q x A C i = R := by
    intro i
    by_cases h : i = 0
    · subst i; rfl
    apply sub_eq_zero.mp
    change Q x A C i - Q x A C 0 = 0
    rw [balance g h]
    simp [w, weight, h, div_mul_cancel₀ _ (hc.1 i 0 h).ne']
  have hr : 0 < R := by
    have nz : ∃ j, u 0 j ≠ 0 := by
      by_contra! h
      have bad := hu 0
      simp [h] at bad
    obtain ⟨j,hj⟩ := nz
    have hn : axis x 0 j - C j ≠ 0 := by
      intro h
      have f := g 0 j
      rw [h, mul_zero] at f
      have z := (mul_eq_zero.mp f.symm).resolve_left (hw 0).ne'
      exact hj z
    exact Finset.sum_pos' (fun l _ => mul_nonneg (ha l).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (ha j) (sq_pos_of_ne_zero hn)⟩
  refine ⟨(fun j => A j / R, C), fun j => div_pos (ha j) hr, ?_, ?_⟩
  · intro i
    change ∑ j, A j / R * (axis x i j - C j) ^ 2 = 1
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_eq_iff hr.ne').mpr (by rw [one_mul]; exact level i)
  · intro i
    refine ⟨w i / R, div_pos (hw i) hr, fun j => ?_⟩
    change A j / R * (axis x i j - C j) = w i / R * u i j
    rw [div_mul_eq_mul_div, g i j, div_mul_eq_mul_div]

lemma uniqueFit [Nontrivial (Fin d)] (hx : ∀ i, 0 < x i)
    {E F} (he : fits x u E) (hf : fits x u F) : E = F := by
  obtain ⟨a,c⟩ := E
  obtain ⟨b,z⟩ := F
  obtain ⟨ha,hq,hn⟩ := he
  obtain ⟨hb,hp,hm⟩ := hf
  choose t ht g using hn
  choose s hs f using hm
  change Grad x u a c t at g
  change Grad x u b z s at f
  have r := ratios hx ha ht g hq
  have v := ratios hx hb hs f hp
  have eqn (i j : Fin d) : s 0 * (t i * u i j) = t 0 * (s i * u i j) := by
    rw [r i, v i]
    ring
  have coeff (j : Fin d) : s 0 * a j = t 0 * b j := by
    obtain ⟨i,hi⟩ := exists_ne j
    have e := eqn j j
    have l := eqn i j
    rw [diag g, diag f] at e
    rw [off g hi, off f hi] at l
    apply mul_right_cancel₀ (hx j).ne'
    linear_combination e - l
  have center : c = z := by
    funext j
    obtain ⟨i,hi⟩ := exists_ne j
    have l := eqn i j
    rw [off g hi, off f hi, ← mul_assoc, ← mul_assoc, coeff] at l
    exact neg_injective (mul_left_cancel₀ (mul_ne_zero (ht 0).ne' (hb j).ne') l)
  subst z
  have scale : s 0 = t 0 := by
    calc
      s 0 = s 0 * Q x a c 0 := by rw [show Q x a c 0 = 1 from hq 0, mul_one]
      _ = t 0 * Q x b c 0 := by
        rw [Q, Q, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc, ← mul_assoc, coeff]
      _ = t 0 := by rw [show Q x b c 0 = 1 from hp 0, mul_one]
  have ab : a = b := by
    funext j
    apply mul_left_cancel₀ (ht 0).ne'
    exact scale ▸ coeff j
  rw [ab]

end EllipsoidProof

open EllipsoidProof

theorem OMA.solution : type_of% @OMA.S_mo_78205_c2.main := by
  intro n x u hx hu
  exact ⟨⟨sufficient hx hu, fun ⟨_, h⟩ => necessary hx h⟩,
    fun _ _ he hf => uniqueFit hx he hf⟩
