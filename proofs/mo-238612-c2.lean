import OMAStatements.S_mo_238612_c2

open Finset
namespace OMA.S_mo_238612_c2

private lemma interval {I : Type} (a b : I → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, 0 ≤ b i + r * max (a i) 0)
    (cross : ∀ i j, 0 < a i → a j < 0 → 0 ≤ -a j * b i + a i * b j) :
    ∃ y : ℝ, (0 ≤ y ∧ y ≤ r) ∧ ∀ i, 0 ≤ b i + y * a i := by
  let L := insert (0 : ℝ) {z | ∃ i, 0 < a i ∧ z = -b i / a i}
  have ne : L.Nonempty := ⟨0, Or.inl rfl⟩
  have ub : ∀ z ∈ L, z ≤ r := by
    rintro z (rfl | ⟨i, hi, rfl⟩)
    · exact hr
    · apply (div_le_iff₀ hi).2
      have H := h i
      rw [max_eq_left hi.le] at H
      linarith
  refine ⟨sSup L, ⟨le_csSup ⟨r, ub⟩ (show (0:ℝ) ∈ L from Or.inl rfl),
    csSup_le ne ub⟩, fun i => ?_⟩
  by_cases hi : 0 < a i
  · have H := (div_le_iff₀ hi).1 (le_csSup ⟨r, ub⟩
      (show -b i / a i ∈ L from Or.inr ⟨i, hi, rfl⟩))
    linarith
  have H := h i
  rw [max_eq_right (le_of_not_gt hi), mul_zero, add_zero] at H
  rcases (le_of_not_gt hi).eq_or_lt with e | e
  · simpa [e]
  have he : 0 < -a i := neg_pos.mpr e
  have U : sSup L ≤ b i / -a i := by
    apply csSup_le ne
    rintro z (rfl | ⟨j, hj, rfl⟩)
    · exact div_nonneg H he.le
    · apply (div_le_div_iff₀ hj he).2
      linarith [cross j i hj e]
  linarith [(le_div_iff₀ he).1 U]

variable {n k : ℕ} (A : Fin k → Finset (Fin n)) (ε : Fin k → ℝ)
private abbrev Row (k : ℕ) := (Fin k → ℕ) × ℕ
private def small (B : ℕ) (u : Row k) := (∑ i, u.1 i) ≤ B ∧ u.2 ≤ B
private def c (u : Row k) (x : Fin n) : ℝ := u.2 - (misses A u.1 x : ℝ)
private def d (u : Row k) : ℝ := (∑ i, (u.1 i : ℝ) * ε i) - u.2
private def mix (p q : ℕ) (u v : Row k) : Row k :=
  (fun i => p * u.1 i + q * v.1 i, p * u.2 + q * v.2)

private lemma cmix (p q : ℕ) (u v : Row k) (x : Fin n) :
    c A (mix p q u v) x = p * c A u x + q * c A v x := by
  have h : misses A (mix p q u v).1 x = p * misses A u.1 x + q * misses A v.1 x := by
    unfold misses
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : x ∈ A i <;> simp [hi, mix]
  unfold c
  rw [h]
  simp only [mix, Nat.cast_add, Nat.cast_mul]
  ring

private lemma dmix (p q : ℕ) (u v : Row k) :
    d ε (mix p q u v) = p * d ε u + q * d ε v := by
  simp only [d, mix, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum]
  ring

private lemma monoB (m : ℕ) : bound m ≤ bound (m+1) := by
  rw [bound]
  nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le (bound m))]

private lemma elimPoints (r : ℝ) (hr : 0 ≤ r) (T : Finset (Fin n))
    (D : Row k → ℝ)
    (linear : ∀ p q u v, D (mix p q u v) = p * D u + q * D v)
    (test : ∀ u, small (bound T.card) u →
      0 ≤ D u + r * ∑ x ∈ T, max (c A u x) 0) :
    ∃ f : Fin n → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ r) ∧
      ∀ u, small 1 u → 0 ≤ D u + ∑ x ∈ T, f x * c A u x := by
  classical
  induction T using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hr⟩, fun u hu => ?_⟩
    simpa using test u (by simpa [bound] using hu)
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at test
    let B := bound T.card
    let I := {u : Row k // small B u}
    let a : I → ℝ := fun u => c A u.val x
    let b : I → ℝ := fun u => D u.val + r * ∑ z ∈ T, max (c A u.val z) 0
    have one (u : I) : 0 ≤ b u + r * max (a u) 0 := by
      have H := test u.val ⟨u.property.1.trans (monoB _), u.property.2.trans (monoB _)⟩
      rw [sum_insert hx] at H
      unfold b a
      linarith
    have miss (u : I) : misses A u.val.1 x ≤ B := by
      refine le_trans (sum_le_sum ?_) u.property.1
      intro i _
      split <;> simp
    have two (u v : I) (hu : 0 < a u) (hv : a v < 0) :
        0 ≤ -a v * b u + a u * b v := by
      let p := misses A v.val.1 x - v.val.2
      let q := u.val.2 - misses A u.val.1 x
      have hp : (p : ℝ) = -a v := by
        unfold a c at hv ⊢
        dsimp [p]
        rw [Nat.cast_sub (by exact_mod_cast (sub_neg.mp hv).le)]
        ring
      have hq : (q : ℝ) = a u := by
        unfold a c at hu ⊢
        exact Nat.cast_sub (by exact_mod_cast (sub_pos.mp hu).le)
      have pb : p ≤ B := (Nat.sub_le _ _).trans (miss v)
      have qb : q ≤ B := (Nat.sub_le _ _).trans u.property.2
      have lim (s t : ℕ) (hs : s ≤ B) (ht : t ≤ B) :
          p*s + q*t ≤ bound (T.card+1) := by
        rw [bound]
        change _ ≤ 2 * B ^ 2
        rw [two_mul, sq]
        exact Nat.add_le_add (Nat.mul_le_mul pb hs) (Nat.mul_le_mul qb ht)
      have H := test (mix p q u.val v.val) (by
        constructor
        · simp only [mix, sum_add_distrib, ← mul_sum]
          exact lim _ _ u.property.1 v.property.1
        · exact lim _ _ u.property.2 v.property.2)
      have zero : c A (mix p q u.val v.val) x = 0 := by
        rw [cmix, hp, hq]
        change -a v * a u + a u * a v = 0
        ring
      rw [linear, sum_insert hx, zero, max_self, zero_add] at H
      have le : (∑ z ∈ T, max (c A (mix p q u.val v.val) z) 0) ≤
          p * (∑ z ∈ T, max (c A u.val z) 0) + q * (∑ z ∈ T, max (c A v.val z) 0) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        rw [cmix]
        exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))) (by positivity)
      rw [← hp, ← hq]
      unfold b
      linarith only [H, mul_le_mul_of_nonneg_left le hr]
    obtain ⟨y, hy, h⟩ := interval a b r hr one two
    let E := fun u => D u + y * c A u x
    have el : ∀ p q u v, E (mix p q u v) = p * E u + q * E v := by
      intros
      unfold E
      rw [linear, cmix]
      ring
    obtain ⟨f, hf, good⟩ := ih E el (by
      intro u hu
      have H := h ⟨u, hu⟩
      dsimp [a, b] at H
      unfold E
      linarith)
    refine ⟨Function.update f x y, fun z => ?_, fun u hu => ?_⟩
    · by_cases e : z = x
      · simpa [e] using hy
      · simpa [e] using hf z
    · rw [sum_insert hx, Function.update_self]
      have eq : (∑ z ∈ T, Function.update f x y z * c A u z) =
          ∑ z ∈ T, f z * c A u z := by
        refine sum_congr rfl fun z hz => ?_
        rw [Function.update_of_ne (show z ≠ x from fun e => hx (e ▸ hz))]
      rw [eq, ← add_assoc]
      exact good u hu

private lemma mass (p : Fin n → ℝ) (w : Fin k → ℕ) :
    (∑ x, p x * (misses A w x : ℝ)) =
    ∑ i, (w i : ℝ) * ∑ x ∈ (A i)ᶜ, p x := by
  simp only [misses, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [show (A i)ᶜ = univ.filter (fun x => x ∉ A i) by ext; simp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A i <;> simp [h, mul_comm]

private lemma trunc (u : Row k) (x : Fin n) :
    max (c A u x) 0 = ((u.2 - misses A u.1 x : ℕ) : ℝ) := by
  unfold c
  rcases le_total (misses A u.1 x) u.2 with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

end OMA.S_mo_238612_c2
open OMA.S_mo_238612_c2

theorem OMA.solution : type_of% @OMA.S_mo_238612_c2.main := by
  intro n k A r ε hr he
  constructor
  · rintro ⟨p, hp, total, events⟩ w t _ _
    have m := mass A p w
    have h : (∑ x, p x * (misses A w x : ℝ)) ≤ ∑ i, (w i : ℝ) * ε i := by
      rw [m]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e := sum_add_sum_compl (A i) p
      linarith [events i]
    have g : (∑ x, p x * (t : ℝ)) ≤ (∑ x, p x * (misses A w x : ℝ)) +
        r * ∑ x, ((t - misses A w x : ℕ) : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have H := mul_le_mul_of_nonneg_right (hp x).2
        (show (0:ℝ) ≤ ((t - misses A w x : ℕ) : ℝ) by positivity)
      have J : (t : ℝ) ≤ (misses A w x : ℝ) + ((t - misses A w x : ℕ) : ℝ) := by
        exact_mod_cast (show t ≤ misses A w x + (t - misses A w x) by omega)
      linarith [mul_le_mul_of_nonneg_left J (hp x).1]
    rw [← sum_mul, total, one_mul] at g
    exact g.trans (add_le_add h le_rfl)
  · intro test
    obtain ⟨p, hp, H⟩ := elimPoints A r hr univ (d ε) (dmix ε) (by
      intro u hu
      simp only [card_univ, Fintype.card_fin] at hu
      have e := test u.1 u.2 hu.1 hu.2
      simp only [trunc, d]
      linarith)
    have total : 1 ≤ ∑ x, p x := by
      have e := H (0, 1) (by simp [small])
      simp [d, c, misses] at e
      linarith
    have pos : 0 < ∑ x, p x := by linarith
    refine ⟨fun x => p x / ∑ z, p z, fun x => ⟨div_nonneg (hp x).1 pos.le,
      (div_le_self (hp x).1 total).trans (hp x).2⟩, ?_, fun i => ?_⟩
    · rw [← sum_div, div_self pos.ne']
    · let w : Fin k → ℕ := fun j => if i = j then 1 else 0
      have e := H (w, 0) (by simp [small, w])
      have m := mass A p w
      simp [d, c, w, sum_neg_distrib] at e
      simp [w] at m
      have h : ∑ x ∈ (A i)ᶜ, p x ≤ ε i := by linarith
      rw [← sum_div, le_div_iff₀ pos]
      linarith [sum_add_sum_compl (A i) p, mul_le_mul_of_nonneg_left total (he i).1]
