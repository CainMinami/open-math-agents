import OMAStatements.S_mo_235052_c2

open Equiv Equiv.Perm Finset
namespace OMA.S_mo_235052_c2
variable {n : ℕ}

lemma len_one : len (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [len]
  grind

lemma len_top : len (Fin.revPerm : Equiv.Perm (Fin n)) = n * (n - 1) / 2 := by
  have e (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0 : ℕ) = j.val := by
    rw [← Finset.sum_filter]
    have : univ.filter (fun i => i < j) = Iio j := by ext; simp
    simp [this]
  simp only [len, Fin.revPerm_apply, Fin.rev_lt_rev, and_self, e]
  rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]

lemma step (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1)
    (hp : w⁻¹ a < w⁻¹ b) : len (swap a b * w) = len w + 1 := by
  have e (i j : Fin n) :
      (if i < j ∧ (swap a b * w) j < (swap a b * w) i then 1 else 0 : ℕ) =
      (if i < j ∧ w j < w i then 1 else 0) +
      (if j = w⁻¹ b then if i = w⁻¹ a then 1 else 0 else 0) := by
    have ea : i = w⁻¹ a ↔ w i = a := by rw [← w.injective.eq_iff]; simp
    have eb : j = w⁻¹ b ↔ w j = b := by rw [← w.injective.eq_iff]; simp
    have ec : w i = b → w j = a → j < i := by
      intro hi hj
      simpa [← hi, ← hj] using hp
    have ed : w i = a → w j = b → i < j := by
      intro hi hj
      simpa [← hi, ← hj] using hp
    simp only [mul_apply, swap_apply_def, ea, eb]
    split_ifs <;> omega
  unfold len
  simp_rw [e, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]

lemma down (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1)
    (hp : w⁻¹ b < w⁻¹ a) : len (swap a b * w) + 1 = len w := by
  have h := step (swap a b * w) a b hab (by simpa using hp)
  simpa using h.symm

lemma dich (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1) :
    len (swap a b * w) = len w + 1 ∨ len (swap a b * w) + 1 = len w := by
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne (show a ≠ b by omega)) with h|h
  · exact Or.inl (step w a b hab h)
  · exact Or.inr (down w a b hab h)

lemma increase (w : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i < j) (hw : w i < w j) :
    len w < len (w * swap i j) := by
  by_cases h : (w j).val = (w i).val + 1
  · rw [mul_swap_eq_swap_mul, step w _ _ h (by simpa using hij)]
    omega
  let c : Fin n := ⟨(w i).val + 1, by omega⟩
  let s := swap (w i) c
  have hc : c.val = (w i).val + 1 := rfl
  have hcj : c < w j := by omega
  have hi : (s * w) i = c := by simp [s]
  have hj : (s * w) j = w j := by
    simp [s, swap_apply_of_ne_of_ne hw.ne' hcj.ne']
  have ih := increase (s * w) i j hij (by rw [hi, hj]; exact hcj)
  rw [mul_assoc] at ih
  rcases lt_or_gt_of_ne (show i ≠ w⁻¹ c by
      intro h'
      have : w i = c := by rw [h']; simp
      omega) with hl|hl
  · have h1 := step w (w i) c hc (by simpa using hl)
    have h2 := dich (w * swap i j) (w i) c hc
    unfold s at ih
    omega
  · have h1 := down w (w i) c hc (by simpa using hl)
    have h2 := down (w * swap i j) (w i) c hc (by
      simp
      change swap i j (w⁻¹ c) < j
      rw [swap_apply_of_ne_of_ne hl.ne (hl.trans hij).ne]
      exact hl.trans hij)
    unfold s at ih
    omega
termination_by (w j).val - (w i).val
decreasing_by rw [hi, hj]; omega

lemma inv_of_drop (w : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i < j)
    (h : len (w * swap i j) < len w) : w j < w i := by
  exact (lt_or_gt_of_ne (w.injective.ne hij.ne)).resolve_left
    (fun e => (increase w i j hij e).not_ge h.le)

lemma ascent (w : Equiv.Perm (Fin n)) (hw : w ≠ Fin.revPerm) :
    ∃ a b : Fin n, b.val = a.val + 1 ∧ w⁻¹ a < w⁻¹ b := by
  by_contra! h
  have ha : StrictAnti (⇑(w⁻¹)) := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      exact lt_of_le_of_ne (h i.castSucc i.succ rfl)
        (w⁻¹.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne')
  have he := (Fin.rev_strictAnti.comp ha).eq_id
  apply hw
  apply Equiv.ext; intro i
  simpa using (congrFun he (w i)).symm

lemma descent (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) :
    ∃ i j : Fin n, i < j ∧ len (w * swap i j) + 1 = len w := by
  by_contra hn
  have hm : StrictMono (⇑(w⁻¹)) := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      rcases lt_or_gt_of_ne (w⁻¹.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne) with h|h
      · exact h
      have e := down w i.castSucc i.succ rfl h
      rw [swap_mul_eq_mul_swap, swap_comm] at e
      exact (hn ⟨_, _, h, e⟩).elim
  apply hw
  apply Equiv.ext; intro i
  simpa using (congrFun hm.eq_id (w i)).symm

lemma positive (rs : List (Fin n → ℤ)) (w : Equiv.Perm (Fin n)) (hl : len w = rs.length)
    (hr : ∀ r ∈ rs, StrictAnti r) : 0 < chains rs w := by
  induction rs generalizing w with
  | nil =>
    have he : w = 1 := by
      by_contra h
      obtain ⟨i, j, _, hi⟩ := descent w h
      simp at hl
      omega
    simp [chains, he]
  | cons r rs ih =>
    simp only [List.length_cons] at hl
    have ht : ∀ r ∈ rs, StrictAnti r := fun a ha => hr a (List.mem_cons_of_mem _ ha)
    have he (i j : Fin n) (h : i < j ∧ len (w * swap i j) + 1 = len w) :
        0 < (r i - r j) * chains rs (w * swap i j) :=
      mul_pos (sub_pos.mpr (hr r (by simp) h.1)) (ih _ (by omega) ht)
    rw [chains]
    apply Finset.sum_pos'
    · intro t _
      split
      · exact (he _ _ ‹_›).le
      · exact le_rfl
    · obtain ⟨i, j, hij, h⟩ := descent w (by rintro rfl; rw [len_one] at hl; omega)
      refine ⟨(i,j), mem_univ _, ?_⟩
      rw [if_pos (And.intro hij h)]
      exact he i j ⟨hij, h⟩

/- The only new downward edge on passing from w to s*w is the edge back
to w. Every other downward edge comes from one at w with an ascending end. -/
lemma lift_edge (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1)
    (hs : len (swap a b * w) = len w + 1)
    (i j : Fin n) (hij : i < j) (hne : (i,j) ≠ (w⁻¹ a, w⁻¹ b))
    (h : len (swap a b * (w * swap i j)) + 1 = len (swap a b * w)) :
    len (w * swap i j) + 1 = len w := by
  by_contra he
  have he' := dich (w * swap i j) a b hab
  have hw := inv_of_drop (w * swap i j) i j hij (by rw [mul_swap_mul_self]; omega)
  simp only [mul_apply, swap_apply_left, swap_apply_right] at hw
  have hu := inv_of_drop (swap a b * w) i j hij (by rw [mul_assoc]; omega)
  simp only [mul_apply, swap_apply_def] at hu
  apply hne
  have hm : w i = a ∧ w j = b := by split_ifs at hu <;> omega
  simp [← hm.1, ← hm.2]

def lin (r x : Fin n → ℤ) (w : Equiv.Perm (Fin n)) : ℤ := ∑ i, r i * x (w i)

lemma lin_sub (r x : Fin n → ℤ) (w : Equiv.Perm (Fin n)) (a b : Fin n) (hne : a ≠ b) :
    lin r x (swap a b * w) - lin r x w =
      (x b - x a) * (r (w⁻¹ a) - r (w⁻¹ b)) := by
  unfold lin
  rw [← sum_sub_distrib]
  have e (i : Fin n) :
      r i * x ((swap a b * w) i) - r i * x (w i) =
        (if i = w⁻¹ a then (x b - x a) * r i else 0) -
        (if i = w⁻¹ b then (x b - x a) * r i else 0) := by
    have ea : i = w⁻¹ a ↔ w i = a := by rw [← w.injective.eq_iff]; simp
    have eb : i = w⁻¹ b ↔ w i = b := by rw [← w.injective.eq_iff]; simp
    simp only [mul_apply, swap_apply_def, ea, eb]
    by_cases ha : w i = a
    · simp [ha, hne]; ring
    by_cases hb : w i = b
    · simp [hb, hne.symm]; ring
    simp [ha, hb]
  simp_rw [e]
  rw [sum_sub_distrib]
  simp [mul_sub]

def term (r : Fin n → ℤ) (f : Equiv.Perm (Fin n) → ℤ) (w : Equiv.Perm (Fin n)) (t : Fin n × Fin n) : ℤ :=
  if t.1 < t.2 ∧ len (w * swap t.1 t.2) + 1 = len w then
    (r t.1 - r t.2) * f (w * swap t.1 t.2)
  else 0

/- We allow a row to leave the permutation unchanged, with weight lin.
When the number of rows equals the length, no such step can contribute. -/
def evalC : List (Fin n → ℤ) → (Fin n → ℤ) → Equiv.Perm (Fin n) → ℤ
  | [], _, w => if w = 1 then 1 else 0
  | r :: rs, x, w => lin r x w * evalC rs x w + ∑ t, term r (evalC rs x) w t

lemma short (rs : List (Fin n → ℤ)) (x : Fin n → ℤ) (w : Equiv.Perm (Fin n)) (h : rs.length < len w) :
    evalC rs x w = 0 := by
  induction rs generalizing w with
  | nil =>
    rw [evalC, if_neg]
    rintro rfl
    rw [len_one] at h
    omega
  | cons r rs ih =>
    rw [List.length_cons] at h
    rw [evalC, ih w (by omega), mul_zero, zero_add]
    apply sum_eq_zero
    intro t _
    unfold term
    split
    · rw [ih _ (by omega), mul_zero]
    · rfl

lemma at_length (rs : List (Fin n → ℤ)) (x : Fin n → ℤ) (w : Equiv.Perm (Fin n)) (h : rs.length = len w) :
    evalC rs x w = chains rs w := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons] at h
    rw [evalC, chains, short rs x w (by omega), mul_zero, zero_add]
    apply sum_congr rfl
    intro t _
    unfold term
    split
    · rw [ih _ (by omega)]
    · rfl

def Law (rs : List (Fin n → ℤ)) (a b : Fin n) : Prop :=
  ∀ (x : Fin n → ℤ), Function.Injective x → ∀ w : Equiv.Perm (Fin n), len (swap a b * w) = len w + 1 →
    evalC rs (x ∘ swap a b) w - evalC rs x w =
      (x b - x a) * evalC rs x (swap a b * w)

lemma invariant {rs : List (Fin n → ℤ)} {a b : Fin n} (ih : Law rs a b)
    (hne : a ≠ b) (x : Fin n → ℤ) (hx : Function.Injective x) (w : Equiv.Perm (Fin n))
    (h : len (swap a b * w) + 1 = len w) :
    evalC rs (x ∘ swap a b) w = evalC rs x w := by
  have hd : len (swap a b * (swap a b * w)) = len (swap a b * w) + 1 := by simp [h]
  have h1 := ih x hx _ hd
  have h2 := ih (x ∘ swap a b) (hx.comp (swap a b).injective) _ hd
  have he : (x ∘ swap a b) ∘ swap a b = x := by ext i; simp
  rw [he] at h2
  simp only [swap_mul_self_mul, Function.comp_apply, swap_apply_left, swap_apply_right] at h1 h2
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne hne.symm))
  linear_combination h2 + h1

lemma term_sub {rs : List (Fin n → ℤ)} {a b : Fin n} (ih : Law rs a b)
    (hab : b.val = a.val + 1) (r x : Fin n → ℤ) (hx : Function.Injective x) (w : Equiv.Perm (Fin n))
    (hs : len (swap a b * w) = len w + 1) (t : Fin n × Fin n) :
    term r (evalC rs (x ∘ swap a b)) w t - term r (evalC rs x) w t =
      (x b - x a) * term r (evalC rs x) (swap a b * w) t -
      (if t = (w⁻¹ a, w⁻¹ b) then
        (x b - x a) * (r (w⁻¹ a) - r (w⁻¹ b)) * evalC rs x w else 0) := by
  have hn : a ≠ b := by omega
  by_cases ht : t = (w⁻¹ a, w⁻¹ b)
  · subst t
    have hp : w⁻¹ a < w⁻¹ b := by
      rcases lt_or_gt_of_ne (w⁻¹.injective.ne hn) with h|h
      · exact h
      have := down w a b hab h
      omega
    have hw : w * swap (w⁻¹ a) (w⁻¹ b) = swap a b * w :=
      (swap_mul_eq_mul_swap w a b).symm
    simp only [term, hp, true_and, mul_assoc, hw, swap_mul_self_mul, hs, if_true,
      if_neg (show len w + 1 + 1 ≠ len w by omega)]
    simp
  rcases t with ⟨i,j⟩
  simp only [if_neg ht, sub_zero, term, mul_assoc]
  by_cases hij : i < j
  · simp only [hij, true_and]
    by_cases he : len (w * swap i j) + 1 = len w
    · rw [if_pos he, if_pos he, ← mul_sub]
      rcases dich (w * swap i j) a b hab with h|h
      · rw [if_pos (by omega), ih x hx _ h]
        ring
      · rw [if_neg (by omega), invariant ih hn x hx _ h]
        ring
    · rw [if_neg he, if_neg he, if_neg (mt (lift_edge w a b hab hs i j hij ht) he)]
      ring
  · simp [hij]

lemma law_all (rs : List (Fin n → ℤ)) (a b : Fin n) (hab : b.val = a.val + 1) :
    Law rs a b := by
  induction rs with
  | nil =>
    intro x hx w hs
    have hn : swap a b * w ≠ 1 := by
      intro h; rw [h, len_one] at hs; omega
    simp [evalC, hn]
  | cons r rs ih =>
    intro x hx w hs
    have he := Finset.sum_congr (s₁ := univ) rfl
      (fun t _ => term_sub ih hab r x hx w hs t)
    rw [sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum] at he
    simp only [sum_ite_eq', mem_univ, if_true] at he
    have hl : lin r (x ∘ swap a b) w = lin r x (swap a b * w) := rfl
    rw [evalC, evalC, evalC, hl]
    have hd := ih x hx w hs
    have hm := lin_sub r x w a b (by omega)
    linear_combination he + lin r x (swap a b * w) * hd + evalC rs x w * hm

lemma initial (rs : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    evalC rs x 1 = (rs.map fun r => lin r x 1).prod := by
  induction rs with
  | nil => simp [evalC]
  | cons r rs ih =>
    have h : (∑ t, term r (evalC rs x) 1 t) = 0 := by
      apply sum_eq_zero
      intro t _
      simp [term, len_one]
    simp [evalC, h, ih]

/- A proportionality at one permutation for all distinct inputs propagates
up to the longest permutation by the preceding difference identity. -/
lemma propagate (rs ss : List (Fin n → ℤ)) (c : ℤ) (v : Equiv.Perm (Fin n))
    (h : ∀ x : Fin n → ℤ, Function.Injective x → evalC rs x v = c * evalC ss x v) :
    ∀ x : Fin n → ℤ, Function.Injective x →
      evalC rs x Fin.revPerm = c * evalC ss x Fin.revPerm := by
  classical
  let P (w : Equiv.Perm (Fin n)) := ∀ x : Fin n → ℤ, Function.Injective x → evalC rs x w = c * evalC ss x w
  obtain ⟨w, hw, hm⟩ := exists_max_image (univ.filter P) len
    ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hp : P w := (mem_filter.mp hw).2
  by_cases he : w = Fin.revPerm
  · subst w; exact hp
  obtain ⟨a,b,hab,ha⟩ := ascent w he
  have hs := step w a b hab ha
  have hnext : P (swap a b * w) := by
    intro x hx
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne (show b ≠ a by omega)))
    rw [← law_all rs a b hab x hx _ hs, hp x hx, hp _ (hx.comp (swap a b).injective),
      ← mul_sub, law_all ss a b hab x hx _ hs]
    ring
  have := hm _ (mem_filter.mpr ⟨mem_univ _, hnext⟩)
  omega


lemma transfer (A B : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (c : ℤ) (v : Equiv.Perm (Fin n))
    (h : ∀ x : Fin n → ℤ, Function.Injective x →
      evalC (List.ofFn fun k => A k) x v = c * evalC (List.ofFn fun k => B k) x v) :
    alpha A = c * alpha B := by
  have he := propagate _ _ c v h (fun i => (i.val : ℤ))
    (by intro i j hij; apply Fin.ext; change (i.val : ℤ) = (j.val : ℤ) at hij; exact_mod_cast hij)
  rw [at_length _ _ _ (by simp [len_top]), at_length _ _ _ (by simp [len_top])] at he
  exact he

lemma rows (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (k l : Fin (n * (n - 1) / 2)) :
    alpha (A.submatrix (swap k l) id) = alpha A := by
  suffices alpha (A.submatrix (swap k l) id) = 1 * alpha A by simpa
  apply transfer _ _ _ 1
  intro x _
  simp only [initial, List.map_ofFn, List.prod_ofFn, one_mul]
  exact Equiv.prod_comp (swap k l) (fun i => lin (A i) x 1)

lemma initial_swap (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (x : Fin n → ℤ) (a b : Fin n) :
    evalC (List.ofFn fun k => (A.submatrix id (swap a b)) k) x 1 =
      evalC (List.ofFn fun k => A k) (x ∘ swap a b) 1 := by
  simp only [initial, List.map_ofFn, List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  change (∑ j, A i (swap a b j) * x j) = ∑ j, A i j * x (swap a b j)
  simpa using Equiv.sum_comp (swap a b) (fun j => A i j * x (swap a b j))

lemma adjacent_cols (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (a b : Fin n) (hab : b.val = a.val + 1) :
    alpha (A.submatrix id (swap a b)) = -alpha A := by
  suffices alpha (A.submatrix id (swap a b)) = (-1) * alpha A by simpa
  apply transfer _ _ _ (swap a b)
  intro x hx
  have hs := step (1 : Equiv.Perm (Fin n)) a b hab (by simpa using (show a < b by omega))
  have h1 := law_all (List.ofFn fun k => (A.submatrix id (swap a b)) k) a b hab x hx _ hs
  have h2 := law_all (List.ofFn fun k => A k) a b hab x hx _ hs
  have he : (x ∘ swap a b) ∘ swap a b = x := by ext i; simp
  rw [initial_swap, initial_swap, he, mul_one] at h1
  rw [mul_one] at h2
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne (show b ≠ a by omega)))
  linear_combination -h1 - h2

lemma cols_lt (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) (i j : Fin n) (hij : i < j) :
    alpha (A.submatrix id (swap i j)) = -alpha A := by
  by_cases h : j.val = i.val + 1
  · exact adjacent_cols A i j h
  let k : Fin n := ⟨i.val + 1, by omega⟩
  have hk : k.val = i.val + 1 := rfl
  have hkj : k < j := by omega
  have he : swap i j = swap i k * swap k j * swap i k := by
    rw [swap_comm i k, swap_comm k j, swap_mul_swap_mul_swap hkj.ne' hij.ne']
  rw [he]
  change alpha (((A.submatrix id (swap i k)).submatrix id (swap k j)).submatrix id
    (swap i k)) = -alpha A
  rw [adjacent_cols _ i k hk, cols_lt _ k j hkj, adjacent_cols _ i k hk, neg_neg]
termination_by j.val - i.val
decreasing_by omega

end OMA.S_mo_235052_c2

open OMA.S_mo_235052_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235052_c2.main := by
  intro n A
  refine ⟨rows A, ?_, ?_⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact cols_lt A i j h'
    · rw [swap_comm]; exact cols_lt A j i h'
  · intro ha
    apply positive _ _ (by simp [len_top])
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ha i
