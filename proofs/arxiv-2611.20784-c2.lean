import OMAStatements.S_arxiv_2611_20784_c2

namespace OMA.P_arxiv_2611_20784_c2

open scoped BigOperators
open OMA.S_arxiv_2611_20784_c2

section ParityHelpers

private lemma parity_one {n : ℕ} : parity (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [parity]

private lemma parity_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    parity (p * q) = parity p + parity q := by
  unfold parity
  rw [Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign q) with hq | hq <;>
  simp [hp, hq]; decide

private lemma parity_inv {n : ℕ} (p : Equiv.Perm (Fin n)) :
    parity p⁻¹ = parity p := by
  unfold parity
  rw [Equiv.Perm.sign_inv]

private lemma parity_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    parity (Equiv.swap a b) = 1 := by
  unfold parity
  rw [Equiv.Perm.sign_swap hab]
  simp

private lemma parity_self_add {n : ℕ} (p : Equiv.Perm (Fin n)) :
    parity p + parity p = 0 := by
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this _

/-- `moveToZero i` maps `0 ↦ i` and `j.succ ↦ i.succAbove j`. -/
private noncomputable def moveToZero {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases i i.succAbove
  invFun x :=
    if h : x = i then 0
    else (Classical.choose (Fin.exists_succAbove_eq h)).succ
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro j
      have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
      simp only [Fin.cases_succ, hne, ↓reduceDIte]
      have hsp := Classical.choose_spec (Fin.exists_succAbove_eq hne)
      exact congrArg Fin.succ (Fin.succAbove_right_injective hsp)
  right_inv x := by
    by_cases h : x = i
    · subst h; simp
    · simp only [h, ↓reduceDIte, Fin.cases_succ]
      exact Classical.choose_spec (Fin.exists_succAbove_eq h)

private lemma moveToZero_zero {n : ℕ} : moveToZero (0 : Fin (n + 1)) = 1 := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [moveToZero]
  · intro j; simp [moveToZero, Fin.succAbove_zero]

private lemma moveToZero_succ_eq {n : ℕ} (i : Fin n) :
    moveToZero i.succ = Equiv.swap i.castSucc i.succ * moveToZero i.castSucc := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [moveToZero, Equiv.swap_apply_left]
  · intro j
    simp only [moveToZero, Equiv.coe_fn_mk, Fin.cases_succ, Equiv.Perm.mul_apply]
    by_cases hj : j.val < i.val
    · have h1 : i.succ.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by show j.val < i.val + 1; omega)
      have h2 : i.castSucc.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by show j.val < i.val; omega)
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this; omega
    · by_cases hjeq : j = i
      · rw [hjeq]
        have h1 : i.succ.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by show i.val < i.val + 1; omega)
        have h2 : i.castSucc.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ (by show i.val ≤ i.val; omega)
        rw [h1, h2, Equiv.swap_apply_right]
      · have hjgt : i.val < j.val := by
          have := Fin.val_ne_of_ne hjeq; omega
        have h1 : i.succ.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by show i.val + 1 ≤ j.val; omega)
        have h2 : i.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by show i.val ≤ j.val; omega)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega

private lemma parity_moveToZero {n : ℕ} (i : Fin (n + 1)) :
    parity (moveToZero i) = (i.val : ZMod 2) := by
  induction i using Fin.induction with
  | zero => simp [moveToZero_zero, parity_one]
  | succ i ih =>
    rw [moveToZero_succ_eq, parity_mul, parity_swap (by intro h; have := congrArg Fin.val h; simp at this), ih]
    simp [add_comm]

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` fixing `0`. -/
private def liftPerm {n : ℕ} (r : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j => (r j).succ)
  invFun := Fin.cases 0 (fun j => (r⁻¹ j).succ)
  left_inv x := by
    refine Fin.cases (by simp) (fun j => by simp) x
  right_inv x := by
    refine Fin.cases (by simp) (fun j => by simp) x

private lemma liftPerm_mul {n : ℕ} (r₁ r₂ : Equiv.Perm (Fin n)) :
    liftPerm (r₁ * r₂) = liftPerm r₁ * liftPerm r₂ := by
  ext x; refine Fin.cases (by simp [liftPerm]) (fun j => by simp [liftPerm]) x

private lemma liftPerm_swap {n : ℕ} (a b : Fin n) :
    liftPerm (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [liftPerm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · intro j
    simp only [liftPerm, Equiv.coe_fn_mk, Fin.cases_succ]
    by_cases ha : j = a
    · subst ha; simp [Equiv.swap_apply_left]
    · by_cases hb : j = b
      · subst hb; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne (fun h => ha (Fin.succ_injective _ h))
            (fun h => hb (Fin.succ_injective _ h))]

private lemma liftPerm_one {n : ℕ} : liftPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; refine Fin.cases (by simp [liftPerm]) (fun j => by simp [liftPerm]) x

private lemma parity_liftPerm {n : ℕ} (r : Equiv.Perm (Fin n)) :
    parity (liftPerm r) = parity r := by
  induction r using Equiv.Perm.swap_induction_on with
  | one => rw [liftPerm_one, parity_one, parity_one]
  | swap_mul f x y hxy ih =>
    rw [liftPerm_mul, liftPerm_swap, parity_mul, parity_mul,
      parity_swap (fun h => hxy (Fin.succ_injective _ h)), parity_swap hxy, ih]

private lemma exists_succAbove_of_ne {n : ℕ} {x y : Fin (n + 1)} (h : y ≠ x) :
    ∃ j : Fin n, x.succAbove j = y :=
  Fin.exists_succAbove_eq h

private noncomputable def pullEmb {α β γ : Type} (f : β ↪ γ) (t : α ↪ γ)
    (h : ∀ i, ∃ x, f x = t i) : α ↪ β :=
  ⟨fun i => Classical.choose (h i), fun i j hij => by
    dsimp only at hij
    exact t.injective ((Classical.choose_spec (h i)).symm.trans
      ((congrArg f hij).trans (Classical.choose_spec (h j))))⟩

private lemma pullEmb_trans {α β γ : Type} (f : β ↪ γ) (t : α ↪ γ)
    (h : ∀ i, ∃ x, f x = t i) : (pullEmb f t h).trans f = t := by
  apply Function.Embedding.ext; intro i
  exact Classical.choose_spec (h i)

private lemma succAbove_succ_succ_eq {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    j.succ.succAbove k.succ = (j.succAbove k).succ := by
  by_cases h : k.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by show k.val + 1 < j.val + 1; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by show k.val < j.val; omega)]
    exact Fin.ext rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by show j.val + 1 ≤ k.val + 1; omega),
        Fin.succAbove_of_le_castSucc _ _ (by show j.val ≤ k.val; omega)]

private lemma succAbove_succAbove_eq_of_le {n : ℕ} (i j : Fin (n + 1)) (a : Fin n)
    (h : i.val ≤ j.val) :
    i.castSucc.succAbove (j.succAbove a) = j.succ.succAbove (i.succAbove a) := by
  apply Fin.ext
  by_cases ha1 : a.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt j a (by show a.val < j.val; omega),
        Fin.succAbove_of_castSucc_lt i.castSucc a.castSucc (by show a.val < i.val; omega),
        Fin.succAbove_of_castSucc_lt i a (by show a.val < i.val; omega),
        Fin.succAbove_of_castSucc_lt j.succ a.castSucc (by show a.val < j.val + 1; omega)]
  · by_cases ha2 : a.val < j.val
    · rw [Fin.succAbove_of_castSucc_lt j a (by show a.val < j.val; omega),
          Fin.succAbove_of_le_castSucc i.castSucc a.castSucc (by show i.val ≤ a.val; omega),
          Fin.succAbove_of_le_castSucc i a (by show i.val ≤ a.val; omega),
          Fin.succAbove_of_castSucc_lt j.succ a.succ (by show a.val + 1 < j.val + 1; omega)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc j a (by show j.val ≤ a.val; omega),
          Fin.succAbove_of_le_castSucc i.castSucc a.succ (by show i.val ≤ a.val + 1; omega),
          Fin.succAbove_of_le_castSucc i a (by show i.val ≤ a.val; omega),
          Fin.succAbove_of_le_castSucc j.succ a.succ (by show j.val + 1 ≤ a.val + 1; omega)]

/-- Given `p : Equiv.Perm (Fin (n + 1))` and `i : Fin (n + 1)`, the induced permutation
`omitPerm p i : Equiv.Perm (Fin n)` satisfies `(p i).succAbove (omitPerm p i j) = p (i.succAbove j)`. -/
private noncomputable def omitPerm {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun j => Classical.choose (exists_succAbove_of_ne (x := p i) (y := p (i.succAbove j))
      (fun h => Fin.succAbove_ne i j (p.injective h))))
    (by
      have hinj : Function.Injective (fun j : Fin n =>
          Classical.choose (exists_succAbove_of_ne (x := p i) (y := p (i.succAbove j))
            (fun h => Fin.succAbove_ne i j (p.injective h)))) := by
        intro a b hab
        have ha := Classical.choose_spec (exists_succAbove_of_ne (x := p i) (y := p (i.succAbove a))
          (fun h => Fin.succAbove_ne i a (p.injective h)))
        have hb := Classical.choose_spec (exists_succAbove_of_ne (x := p i) (y := p (i.succAbove b))
          (fun h => Fin.succAbove_ne i b (p.injective h)))
        exact Fin.succAbove_right_injective (p.injective (ha.symm.trans ((congrArg (p i).succAbove hab).trans hb)))
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

private lemma omitPerm_spec {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin n) :
    (p i).succAbove (omitPerm p i j) = p (i.succAbove j) :=
  Classical.choose_spec (exists_succAbove_of_ne (x := p i) (y := p (i.succAbove j))
    (fun h => Fin.succAbove_ne i j (p.injective h)))

private lemma omitPerm_parity {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    parity (omitPerm p i) = parity p + (i.val : ZMod 2) + ((p i).val : ZMod 2) := by
  have heq : moveToZero (p i) * liftPerm (omitPerm p i) = p * moveToZero i := by
    apply Equiv.ext; intro x
    refine Fin.cases ?_ ?_ x
    · simp [moveToZero, liftPerm]
    · intro j
      simp only [Equiv.Perm.mul_apply, liftPerm, moveToZero, Equiv.coe_fn_mk, Fin.cases_succ]
      exact omitPerm_spec p i j
  have hp := congrArg parity heq
  rw [parity_mul, parity_mul, parity_moveToZero, parity_moveToZero, parity_liftPerm] at hp
  have hchar : ∀ a b c d : ZMod 2, b + a = c + d → a = c + d + b := by decide
  exact hchar _ _ _ _ hp

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this a

private lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  have : ∀ x y : ZMod 2, x = y ↔ x + y = 0 := by decide
  exact this a b

private lemma zmod2_ne_iff_add_eq_one (a b : ZMod 2) : a ≠ b ↔ a + b = 1 := by
  have : ∀ x y : ZMod 2, x ≠ y ↔ x + y = 1 := by decide
  exact this a b

private lemma perm_apply_inv_self {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    p (p⁻¹ x) = x := p.apply_symm_apply x

private lemma perm_inv_apply_self {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    p⁻¹ (p x) = x := p.symm_apply_apply x

private lemma lo_irrefl {V : Type} (o : LinearOrder V) (x : V) : ¬ o.lt x x :=
  let _ := o; lt_irrefl x

private lemma lo_trans {V : Type} (o : LinearOrder V) {x y z : V}
    (h1 : o.lt x y) (h2 : o.lt y z) : o.lt x z :=
  let _ := o; lt_trans h1 h2

private lemma lo_asymm {V : Type} (o : LinearOrder V) {x y : V}
    (h1 : o.lt x y) : ¬ o.lt y x :=
  let _ := o; lt_asymm h1

private lemma lo_trichotomy {V : Type} (o : LinearOrder V) (x y : V) :
    o.lt x y ∨ x = y ∨ o.lt y x :=
  let _ := o; lt_trichotomy x y

private lemma fin_strictMono_eq_id {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  cases k with
  | zero => intro i; exact i.elim0
  | succ m =>
    have h1 : ∀ a : Fin (m + 1), a.val ≤ (f a).val := fun a => by
      induction a using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ a ih =>
        have hlt : (f a.castSucc).val < (f a.succ).val := hf (by show a.val < a.val + 1; omega)
        have ih' : a.val ≤ (f a.castSucc).val := ih
        show a.val + 1 ≤ (f a.succ).val
        omega
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, rfl⟩
    let e := Equiv.ofBijective f hbij
    let fi := e.symm
    have hsm_i : StrictMono fi := fun a b hab => by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have h : e (fi b) < e (fi a) := hf hlt
        rw [e.apply_symm_apply a, e.apply_symm_apply b] at h
        exact lt_asymm hab h
      · have h : e (fi b) = e (fi a) := congrArg f heq
        rw [e.apply_symm_apply a, e.apply_symm_apply b] at h
        exact absurd h (ne_of_gt hab)
    have h2 : ∀ a : Fin (m + 1), a.val ≤ (fi a).val := fun a => by
      induction a using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ a ih =>
        have hlt : (fi a.castSucc).val < (fi a.succ).val := hsm_i (by show a.val < a.val + 1; omega)
        have ih' : a.val ≤ (fi a.castSucc).val := ih
        show a.val + 1 ≤ (fi a.succ).val
        omega
    intro i
    have hle := h2 (f i)
    rw [show fi (f i) = i from e.symm_apply_apply i] at hle
    exact Fin.ext (le_antisymm hle (h1 i))

/-- Every injective embedding into a linearly ordered type can be uniquely sorted. -/
private lemma exists_sort_perm {V : Type} {k : ℕ} (order : LinearOrder V) (t : Fin k ↪ V) :
    ∃ p : Equiv.Perm (Fin k), ∀ i j : Fin k, i < j → order.lt (t (p i)) (t (p j)) := by
  induction k with
  | zero => exact ⟨1, fun i => i.elim0⟩
  | succ k ih =>
    let _ := order
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (k + 1) => t i) Finset.univ_nonempty
    let t' : Fin k ↪ V := m.succAboveEmb.trans t
    obtain ⟨q, hq⟩ := ih t'
    let p : Equiv.Perm (Fin (k + 1)) := moveToZero m * liftPerm q
    refine ⟨p, fun i j hij => ?_⟩
    refine Fin.cases ?_ ?_ i hij
    · intro hij
      refine Fin.cases (fun h => absurd h (lt_irrefl 0)) (fun j' _ => ?_) j hij
      simp only [p, Equiv.Perm.mul_apply, liftPerm, moveToZero, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
      have hle : t m ≤ t (m.succAbove (q j')) := hm _ (Finset.mem_univ _)
      exact lt_of_le_of_ne hle (fun h => (Fin.succAbove_ne m (q j')).symm (t.injective h))
    · intro i' hij
      refine Fin.cases (fun h => absurd h (by show ¬ (i'.val + 1 < 0); omega)) (fun j' h => ?_) j hij
      have hlt : i' < j' := by change i'.val < j'.val; change i'.val + 1 < j'.val + 1 at h; omega
      simp only [p, Equiv.Perm.mul_apply, liftPerm, moveToZero, Equiv.coe_fn_mk, Fin.cases_succ]
      exact hq i' j' hlt

private lemma sort_perm_unique {V : Type} {k : ℕ} (order : LinearOrder V) (t : Fin k ↪ V)
    {p q : Equiv.Perm (Fin k)}
    (hp : ∀ i j : Fin k, i < j → order.lt (t (p i)) (t (p j)))
    (hq : ∀ i j : Fin k, i < j → order.lt (t (q i)) (t (q j))) : p = q := by
  let _ := order
  have hmono : StrictMono (fun i : Fin k => q⁻¹ (p i)) := by
    intro i j hij
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
    · have h1 := hq (q⁻¹ (p j)) (q⁻¹ (p i)) hlt
      rw [perm_apply_inv_self, perm_apply_inv_self] at h1
      exact lt_asymm (hp i j hij) h1
    · exact absurd (p.injective (q⁻¹.injective heq)) (ne_of_gt hij)
  have hid := fin_strictMono_eq_id _ hmono
  apply Equiv.ext; intro i
  have := congrArg q (hid i)
  simpa [perm_apply_inv_self] using this

private noncomputable def sortPerm {V : Type} {k : ℕ} (order : LinearOrder V) (t : Fin k ↪ V) :
    Equiv.Perm (Fin k) :=
  Classical.choose (exists_sort_perm order t)

private lemma sortPerm_spec {V : Type} {k : ℕ} (order : LinearOrder V) (t : Fin k ↪ V)
    {i j : Fin k} (hij : i < j) : order.lt (t (sortPerm order t i)) (t (sortPerm order t j)) :=
  Classical.choose_spec (exists_sort_perm order t) i j hij

private lemma sortPerm_comp {V : Type} {k : ℕ} (order : LinearOrder V)
    (t : Fin k ↪ V) (q : Equiv.Perm (Fin k)) :
    sortPerm order (q.toEmbedding.trans t) = q⁻¹ * sortPerm order t := by
  refine sort_perm_unique order (q.toEmbedding.trans t)
    (fun i j hij => sortPerm_spec order _ hij) ?_
  intro i j hij
  change order.lt (t (q ((q⁻¹ * sortPerm order t) i))) (t (q ((q⁻¹ * sortPerm order t) j)))
  simp only [Equiv.Perm.mul_apply, perm_apply_inv_self]
  exact sortPerm_spec order t hij

/-- Extend an `order.lt`-increasing function to an alternating function on all `k`-tuples. -/
private noncomputable def extAlt {V : Type} {k : ℕ} (order : LinearOrder V)
    (g : (t : Fin k ↪ V) → (∀ i j : Fin k, i < j → order.lt (t i) (t j)) → ZMod 2) :
    (Fin k ↪ V) → ZMod 2 :=
  fun t =>
    g ((sortPerm order t).toEmbedding.trans t) (fun _ _ hij => sortPerm_spec order t hij) +
      parity (sortPerm order t)

private lemma extAlt_congr_arg {V : Type} {k : ℕ} (order : LinearOrder V)
    (g : (t : Fin k ↪ V) → (∀ i j : Fin k, i < j → order.lt (t i) (t j)) → ZMod 2)
    {t₁ t₂ : Fin k ↪ V} (ht : t₁ = t₂)
    (h₁ : ∀ i j : Fin k, i < j → order.lt (t₁ i) (t₁ j))
    (h₂ : ∀ i j : Fin k, i < j → order.lt (t₂ i) (t₂ j)) :
    g t₁ h₁ = g t₂ h₂ := by
  subst ht; rfl

private lemma extAlt_isAlt {V : Type} {k : ℕ} (order : LinearOrder V)
    (g : (t : Fin k ↪ V) → (∀ i j : Fin k, i < j → order.lt (t i) (t j)) → ZMod 2) :
    IsAlternating (extAlt order g) := by
  intro t q
  unfold extAlt
  have hsp := sortPerm_comp order t q
  have hfun : (sortPerm order (q.toEmbedding.trans t)).toEmbedding.trans (q.toEmbedding.trans t) =
      (sortPerm order t).toEmbedding.trans t := by
    ext i
    simp [hsp]
  have hval := extAlt_congr_arg order g hfun
    (fun _ _ hij => sortPerm_spec order (q.toEmbedding.trans t) hij)
    (fun _ _ hij => sortPerm_spec order t hij)
  rw [hval, hsp, parity_mul, parity_inv]
  ring

private lemma extAlt_eq_of_mono {V : Type} {k : ℕ} (order : LinearOrder V)
    (g : (t : Fin k ↪ V) → (∀ i j : Fin k, i < j → order.lt (t i) (t j)) → ZMod 2)
    (t : Fin k ↪ V) (ht : ∀ i j : Fin k, i < j → order.lt (t i) (t j)) :
    extAlt order g t = g t ht := by
  unfold extAlt
  have h1 : sortPerm order t = 1 :=
    sort_perm_unique order t (fun _ _ hij => sortPerm_spec order t hij) ht
  have hfun : (sortPerm order t).toEmbedding.trans t = t := by
    ext i; simp [h1]
  have hval := extAlt_congr_arg order g hfun
    (fun _ _ hij => sortPerm_spec order t hij) ht
  rw [hval, h1, parity_one, add_zero]

/-- Reindex a hypertournament by a bijection on vertices. -/
private def reindexHT {n : ℕ} {V W : Type} (A : Hypertournament n V) (e : W ≃ V) :
    Hypertournament n W where
  orient t := A.orient (t.trans e.toEmbedding)
  alternate t p := by
    have : (p.toEmbedding.trans t).trans e.toEmbedding = p.toEmbedding.trans (t.trans e.toEmbedding) := by
      ext i; rfl
    rw [this, A.alternate]

private lemma preserves_of_eq_on_inc {n : ℕ} {V W : Type} (order : LinearOrder V)
    (A : Hypertournament n V) (B : Hypertournament n W) (f : V ↪ W)
    (h : ∀ t : Fin n ↪ V, (∀ i j, i < j → order.lt (t i) (t j)) → B.orient (t.trans f) = A.orient t) :
    Preserves A B f := by
  intro t
  let p := sortPerm order t
  have heq := h (p.toEmbedding.trans t) (fun i j hij => sortPerm_spec order t hij)
  have h1 : (p.toEmbedding.trans t).trans f = p.toEmbedding.trans (t.trans f) := by ext i; rfl
  rw [h1, B.alternate, A.alternate] at heq
  have : ∀ x y z : ZMod 2, x + z = y + z → x = y := by decide
  exact this _ _ _ heq

private lemma alt_eq_of_eq_on_inc {k : ℕ} {V : Type} (order : LinearOrder V)
    (f g : (Fin k ↪ V) → ZMod 2) (hf : IsAlternating f) (hg : IsAlternating g)
    (h : ∀ t : Fin k ↪ V, (∀ i j, i < j → order.lt (t i) (t j)) → f t = g t) :
    f = g := by
  funext t
  let p := sortPerm order t
  have heq := h (p.toEmbedding.trans t) (fun i j hij => sortPerm_spec order t hij)
  rw [hf, hg] at heq
  have : ∀ x y z : ZMod 2, x + z = y + z → x = y := by decide
  exact this _ _ _ heq

private lemma pairCancelling_of_iso {n : ℕ} {A B : FiniteHypertournament (n + 3)}
    (e : Fin A.1 ≃ Fin B.1) (hp : Preserves A.2 B.2 e.toEmbedding)
    (hA : PairCancelling A) : PairCancelling B := by
  have hcard : A.1 = B.1 := by simpa using Fintype.card_congr e
  refine ⟨hcard ▸ hA.1, fun u v huv orderB => ?_⟩
  let orderA : LinearOrder (Fin A.1) := LinearOrder.lift' e e.injective
  have hne : e.symm u ≠ e.symm v := fun h => huv (by simpa using congrArg e h)
  obtain ⟨s, t, hs0, hs1, ht0, ht1, hsinc, htinc, hdiff⟩ := hA.2 (e.symm u) (e.symm v) hne orderA
  refine ⟨s.trans e.toEmbedding, t.trans e.toEmbedding,
    by simp [hs0], by simp [hs1], by simp [ht0], by simp [ht1],
    fun i j hi hij => hsinc i j hi hij,
    fun i j hi hij => htinc i j hi hij, ?_⟩
  rw [hp s, hp t]
  exact hdiff

end ParityHelpers

section LocalTypes

private lemma localT_reindex {n : ℕ} (A : Hypertournament n (Fin (n + 1)))
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    localT (reindexHT A p) i = localT A (p i) + parity p := by
  unfold localT reindexHT
  dsimp only
  have hcomp : i.succAboveEmb.trans p.toEmbedding = (omitPerm p i).toEmbedding.trans (p i).succAboveEmb := by
    apply Function.Embedding.ext; intro j
    exact (omitPerm_spec p i j).symm
  rw [hcomp, A.alternate, omitPerm_parity]
  have hchar : ∀ x y z w : ZMod 2, x + (y + z + w) + z = x + w + y := by decide
  exact hchar _ _ _ _

private lemma localD_reindex {n : ℕ} (A : Hypertournament n (Fin (n + 1)))
    (p : Equiv.Perm (Fin (n + 1))) :
    localD (reindexHT A p) = localD A := by
  unfold localD
  have hcard : ∀ b : ZMod 2,
      (Finset.univ.filter fun i : Fin (n + 1) => localT (reindexHT A p) i = b).card =
      (Finset.univ.filter fun j : Fin (n + 1) => localT A j = b + parity p).card := by
    intro b
    refine Finset.card_bij (fun i _ => p i) ?_ (fun a _ c _ h => p.injective h) ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [localT_reindex] at hi
      have : ∀ x y z : ZMod 2, x + y = z → x = z + y := by decide
      exact this _ _ _ hi.2
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨p⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm_apply_inv_self p j⟩
      rw [localT_reindex, perm_apply_inv_self, hj.2]
      have : ∀ x y : ZMod 2, x + y + y = x := by decide
      exact this _ _
  rw [hcard 0, hcard 1]
  have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases this (parity p) with hp | hp
  · simp [hp]
  · simp only [hp, zero_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, min_comm]

private lemma localT_card_sum {n : ℕ} (A : Hypertournament n (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 0).card +
    (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 1).card = n + 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 0)
      (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 1) := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; exact absurd e1 (by decide)
  have hu : (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 0) ∪
      (Finset.univ.filter fun i : Fin (n + 1) => localT A i = 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact this _
  rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]

/-- Lemma 2.1 (`lem:local-type-isomorphism`). -/
private lemma lem_local_type_iso (n : ℕ) (hn : 2 ≤ n) (A B : Hypertournament n (Fin (n + 1))) :
    localD A = localD B ↔ ∃ e : Fin (n + 1) ≃ Fin (n + 1), Preserves A B e.toEmbedding := by
  constructor
  · intro hd
    let A0 := Finset.univ.filter fun i : Fin (n + 1) => localT A i = 0
    let A1 := Finset.univ.filter fun i : Fin (n + 1) => localT A i = 1
    let B0 := Finset.univ.filter fun i : Fin (n + 1) => localT B i = 0
    let B1 := Finset.univ.filter fun i : Fin (n + 1) => localT B i = 1
    have hAs := localT_card_sum A
    have hBs := localT_card_sum B
    have hpair : ∃ (p : Equiv.Perm (Fin (n + 1))) (b : ZMod 2),
        ∀ i : Fin (n + 1), localT A i = localT B (p i) + b := by
      have hcases : (A0.card = B0.card ∧ A1.card = B1.card) ∨
          (A0.card = B1.card ∧ A1.card = B0.card) := by
        have hAs' : A0.card + A1.card = n + 1 := hAs
        have hBs' : B0.card + B1.card = n + 1 := hBs
        unfold localD at hd
        change min A0.card A1.card = min B0.card B1.card at hd
        omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · let e0 : A0 ≃ B0 := Fintype.equivOfCardEq (by simp [h0])
        let e1 : A1 ≃ B1 := Fintype.equivOfCardEq (by simp [h1])
        let fn : Fin (n + 1) → Fin (n + 1) := fun i =>
          if hi : localT A i = 0 then (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).val
          else (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hi⟩⟩).val
        have hinj : Function.Injective fn := by
          intro x y hxy
          by_cases hx : localT A x = 0 <;> by_cases hy : localT A y = 0 <;> simp only [fn, hx, hy, ↓reduceDIte] at hxy
          · exact congrArg Subtype.val (e0.injective (Subtype.ext hxy))
          · have hB0 := (Finset.mem_filter.mp (e0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).property).2
            have hB1 := (Finset.mem_filter.mp (e1 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hy⟩⟩).property).2
            rw [hxy] at hB0; rw [hB0] at hB1; exact absurd hB1 (by decide)
          · have hB1 := (Finset.mem_filter.mp (e1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hx⟩⟩).property).2
            have hB0 := (Finset.mem_filter.mp (e0 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2
            rw [hxy] at hB1; rw [hB0] at hB1; exact absurd hB1 (by decide)
          · exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
        let p : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective fn
          ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)
        refine ⟨p, 0, fun i => ?_⟩
        simp only [p, Equiv.ofBijective_apply, fn, add_zero]
        by_cases hi : localT A i = 0
        · simp only [hi, ↓reduceDIte]
          exact (Finset.mem_filter.mp (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).property).2.symm
        · have hi1 : localT A i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
          simp only [hi, ↓reduceDIte]
          have hB1 := (Finset.mem_filter.mp (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩).property).2
          exact hi1.trans hB1.symm
      · let e0 : A0 ≃ B1 := Fintype.equivOfCardEq (by simp [h0])
        let e1 : A1 ≃ B0 := Fintype.equivOfCardEq (by simp [h1])
        let fn : Fin (n + 1) → Fin (n + 1) := fun i =>
          if hi : localT A i = 0 then (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).val
          else (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hi⟩⟩).val
        have hinj : Function.Injective fn := by
          intro x y hxy
          by_cases hx : localT A x = 0 <;> by_cases hy : localT A y = 0 <;> simp only [fn, hx, hy, ↓reduceDIte] at hxy
          · exact congrArg Subtype.val (e0.injective (Subtype.ext hxy))
          · have hB1 := (Finset.mem_filter.mp (e0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).property).2
            have hB0 := (Finset.mem_filter.mp (e1 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hy⟩⟩).property).2
            rw [hxy] at hB1; rw [hB0] at hB1; exact absurd hB1 (by decide)
          · have hB0 := (Finset.mem_filter.mp (e1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hx⟩⟩).property).2
            have hB1 := (Finset.mem_filter.mp (e0 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩).property).2
            rw [hxy] at hB0; rw [hB0] at hB1; exact absurd hB1 (by decide)
          · exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
        let p : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective fn
          ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)
        refine ⟨p, 1, fun i => ?_⟩
        simp only [p, Equiv.ofBijective_apply, fn]
        by_cases hi : localT A i = 0
        · simp only [hi, ↓reduceDIte]
          rw [(Finset.mem_filter.mp (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).property).2]
          decide
        · have hi1 : localT A i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
          simp only [hi, ↓reduceDIte]
          have hB0 := (Finset.mem_filter.mp (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩).property).2
          exact hi1.trans (by rw [hB0]; decide)
    obtain ⟨p, b, hp⟩ := hpair
    have hgood : ∃ q : Equiv.Perm (Fin (n + 1)),
        ∀ i : Fin (n + 1), localT A i = localT B (q i) + parity q := by
      by_cases hpb : parity p = b
      · exact ⟨p, fun i => hpb ▸ hp i⟩
      · have hex_eq : ∃ r s : Fin (n + 1), r ≠ s ∧ localT B r = localT B s := by
          by_contra hno
          push Not at hno
          have hinj : Function.Injective (localT B) := fun r s hrs => by
            by_contra hne; exact hno r s hne hrs
          have hcard := Fintype.card_le_of_injective (localT B) hinj
          simp at hcard
          omega
        obtain ⟨r, s, hrs, hBrs⟩ := hex_eq
        let q := Equiv.swap r s * p
        refine ⟨q, fun i => ?_⟩
        have hq_par : parity q = b := by
          rw [parity_mul, parity_swap hrs]
          have : ∀ x y : ZMod 2, x ≠ y → 1 + x = y := by decide
          exact this _ _ hpb
        rw [hq_par, hp i]
        congr 1
        simp only [q, Equiv.Perm.mul_apply]
        by_cases h1 : p i = r
        · rw [h1, Equiv.swap_apply_left, hBrs]
        · by_cases h2 : p i = s
          · rw [h2, Equiv.swap_apply_right, hBrs]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    obtain ⟨q, hq⟩ := hgood
    refine ⟨q, fun t => ?_⟩
    have hmiss : ∃ m : Fin (n + 1), m ∉ Set.range t := by
      by_contra h
      push Not at h
      have hcard := Fintype.card_le_of_surjective t h
      simp at hcard
    obtain ⟨m, hm⟩ := hmiss
    have hfac : ∃ r : Equiv.Perm (Fin n), t = r.toEmbedding.trans m.succAboveEmb := by
      let fn : Fin n → Fin n := fun j =>
        Classical.choose (exists_succAbove_of_ne (x := m) (y := t j) (fun h => hm ⟨j, h⟩))
      have hinj : Function.Injective fn := fun a b hab => by
        have ha := Classical.choose_spec (exists_succAbove_of_ne (x := m) (y := t a) (fun h => hm ⟨a, h⟩))
        have hb := Classical.choose_spec (exists_succAbove_of_ne (x := m) (y := t b) (fun h => hm ⟨b, h⟩))
        exact t.injective (ha.symm.trans ((congrArg m.succAbove hab).trans hb))
      let r : Equiv.Perm (Fin n) := Equiv.ofBijective fn
        ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)
      refine ⟨r, ?_⟩
      apply Function.Embedding.ext; intro j
      exact (Classical.choose_spec (exists_succAbove_of_ne (x := m) (y := t j) (fun h => hm ⟨j, h⟩))).symm
    obtain ⟨r, rfl⟩ := hfac
    have h1 : (r.toEmbedding.trans m.succAboveEmb).trans q.toEmbedding =
        r.toEmbedding.trans (m.succAboveEmb.trans q.toEmbedding) := by ext j; rfl
    rw [h1, B.alternate, A.alternate]
    have hbase : localT (reindexHT B q) m = localT A m := by
      rw [localT_reindex, hq m]
    unfold localT reindexHT at hbase
    dsimp only at hbase
    have : ∀ x y z : ZMod 2, x + z = y + z → x = y := by decide
    exact congrArg (· + parity r) (this _ _ _ hbase)
  · rintro ⟨e, hp⟩
    have hB : reindexHT B e = A := by
      cases A; cases B
      change Hypertournament.mk _ _ = Hypertournament.mk _ _
      congr 1; exact funext hp
    rw [← hB, localD_reindex]

end LocalTypes

section T52AndBug

private lemma t52Missing_not_mem (t : Fin 5 ↪ Fin 6) : t52Missing t ∉ Set.range t :=
  Classical.choose_spec (show ∃ x : Fin 6, x ∉ Set.range t by
    by_contra h
    push Not at h
    have hcard := Fintype.card_le_of_surjective t h
    simp at hcard)

private lemma t52Perm_spec (t : Fin 5 ↪ Fin 6) (i : Fin 5) :
    (t52Missing t).succAbove (t52Perm t i) = t i :=
  Classical.choose_spec (exists_succAbove_of_ne (x := t52Missing t) (y := t i)
    (fun h => t52Missing_not_mem t ⟨i, h⟩))

private lemma t52Missing_comp (t : Fin 5 ↪ Fin 6) (p : Equiv.Perm (Fin 5)) :
    t52Missing (p.toEmbedding.trans t) = t52Missing t := by
  have h1 := t52Missing_not_mem (p.toEmbedding.trans t)
  have h2 := t52Missing_not_mem t
  by_contra hne
  have hmem : ∀ x : Fin 6, x ≠ t52Missing t → x ∈ Set.range t := by
    intro x hx
    by_contra hnot
    have hsub : (Finset.univ.image t) ⊆ (Finset.univ.erase (t52Missing t)).erase x := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => hnot ⟨j, e⟩,
        Finset.mem_erase.mpr ⟨fun e => h2 ⟨j, e⟩, Finset.mem_univ _⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ t.injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨j, hj⟩ := hmem (t52Missing (p.toEmbedding.trans t)) hne
  exact h1 ⟨p⁻¹ j, by simp [hj]⟩

private noncomputable def mkT52 : Hypertournament 5 (Fin 6) where
  orient := t52Orient
  alternate t p := by
    unfold t52Orient
    have hm := t52Missing_comp t p
    rw [hm]
    have hperm : t52Perm (p.toEmbedding.trans t) = t52Perm t * p := by
      apply Equiv.ext; intro i
      refine Fin.succAbove_right_injective (p := t52Missing t) ?_
      have h1 := t52Perm_spec (p.toEmbedding.trans t) i
      rw [hm] at h1
      rw [h1]
      exact (t52Perm_spec t (p i)).symm
    rw [hperm, parity_mul]
    ring

private lemma mkT52_localT (i : Fin 6) : localT mkT52 i = t52Vec i := by
  unfold localT mkT52 t52Orient
  dsimp only
  have hm : t52Missing i.succAboveEmb = i := by
    have hnot := t52Missing_not_mem i.succAboveEmb
    by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    exact hnot ⟨j, hj⟩
  rw [hm]
  have hp : t52Perm i.succAboveEmb = 1 := by
    apply Equiv.ext; intro j
    refine Fin.succAbove_right_injective (p := i) ?_
    have h1 := t52Perm_spec i.succAboveEmb j
    rw [hm] at h1
    exact h1
  rw [hp, parity_one, add_zero]
  have : ∀ x y : ZMod 2, x + y + y = x := by decide
  exact this _ _

private lemma pairCancelling_imp_parent (n : ℕ) (A : FiniteHypertournament (n + 3))
    (h : PairCancelling A) : ParentPairCancelling A := by
  refine ⟨h.1, fun u v huv _ => ?_⟩
  let natOrd : LinearOrder (Fin A.1) := LinearOrder.lift' (fun x : Fin A.1 => x.val) Fin.val_injective
  obtain ⟨s, t, hs0, hs1, ht0, ht1, hsi, hti, hne⟩ := h.2 u v huv natOrd
  exact ⟨s, t, hs0, hs1, ht0, ht1, hsi, hti, hne⟩

private lemma cases_two_inj {m : ℕ} {V : Type} (u v : V) (huv : u ≠ v)
    (y : Fin m ↪ V) (hyu : ∀ _k, y _k ≠ u) (hyv : ∀ _k, y _k ≠ v) :
    Function.Injective (Fin.cases u (Fin.cases v y) : Fin (m + 2) → V) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b' =>
      cases b' using Fin.cases with
      | zero => exact absurd hab huv
      | succ k => exact absurd hab.symm (hyu k)
  | succ a' =>
    cases b using Fin.cases with
    | zero =>
      cases a' using Fin.cases with
      | zero => exact absurd hab.symm huv
      | succ k => exact absurd hab (hyu k)
    | succ b' =>
      congr 1
      cases a' using Fin.cases with
      | zero =>
        cases b' using Fin.cases with
        | zero => rfl
        | succ k => exact absurd hab.symm (hyv k)
      | succ k =>
        cases b' using Fin.cases with
        | zero => exact absurd hab (hyv k)
        | succ l => exact congrArg Fin.succ (y.injective hab)

/-- Given `y : Fin (n + 2) ↪ Fin (n + 4)` omitting `{u, v}`, compute
`A.orient (u, v, y 0, ..., ŷ_j, ..., y (n + 1))` in terms of `localT A (y j) + j`. -/
private lemma link_val_eq {n : ℕ} (A : Hypertournament (n + 3) (Fin (n + 4)))
    (u v : Fin (n + 4)) (huv : u ≠ v) (y : Fin (n + 2) ↪ Fin (n + 4))
    (hyu : ∀ k, y k ≠ u) (hyv : ∀ k, y k ≠ v) :
    ∃ c : ZMod 2, ∀ j : Fin (n + 2),
      let tup : Fin (n + 3) ↪ Fin (n + 4) :=
        ⟨Fin.cases u (Fin.cases v (fun k => y (j.succAbove k))),
          cases_two_inj u v huv (j.succAboveEmb.trans y) (fun k => hyu _) (fun k => hyv _)⟩
      A.orient tup = localT A (y j) + (j.val : ZMod 2) + c := by
  let fn : Fin (n + 4) → Fin (n + 4) := Fin.cases u (Fin.cases v y)
  have hinj : Function.Injective fn := cases_two_inj u v huv y hyu hyv
  let p : Equiv.Perm (Fin (n + 4)) := Equiv.ofBijective fn
    ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)
  refine ⟨parity p, fun j => ?_⟩
  have htup : (⟨Fin.cases u (Fin.cases v (fun k => y (j.succAbove k))),
      cases_two_inj u v huv (j.succAboveEmb.trans y) (fun k => hyu _) (fun k => hyv _)⟩ :
        Fin (n + 3) ↪ Fin (n + 4)) =
      j.succ.succ.succAboveEmb.trans p.toEmbedding := by
    apply Function.Embedding.ext; intro a
    refine Fin.cases ?_ ?_ a
    · have h0 : j.succ.succ.succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (by show 0 < j.val + 2; omega)
      change u = fn (j.succ.succ.succAbove 0)
      rw [h0]; rfl
    · intro a'
      refine Fin.cases ?_ ?_ a'
      · change v = fn (j.succ.succ.succAbove 1)
        have h1 : j.succ.succ.succAbove 1 = 1 :=
          Fin.succAbove_of_castSucc_lt _ _ (by show 1 < j.val + 2; omega)
        rw [h1]; rfl
      · intro k
        change y (j.succAbove k) = fn (j.succ.succ.succAbove k.succ.succ)
        have hk : j.succ.succ.succAbove k.succ.succ = (j.succAbove k).succ.succ := by
          rw [succAbove_succ_succ_eq, succAbove_succ_succ_eq]
        rw [hk]; rfl
  have hlt := localT_reindex A p j.succ.succ
  unfold localT reindexHT at hlt
  dsimp only at hlt
  have hpj : p j.succ.succ = y j := rfl
  rw [hpj] at hlt
  have hval : A.orient (j.succ.succ.succAboveEmb.trans p.toEmbedding) =
      localT A (y j) + parity p + ((j.succ.succ.val : ℕ) : ZMod 2) := by
    have : ∀ x y z : ZMod 2, x + z = y → x = y + z := by decide
    exact this _ _ _ hlt
  rw [htup]
  dsimp only
  rw [hval]
  have h2 : ((j.succ.succ.val : ℕ) : ZMod 2) = (j.val : ZMod 2) := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show (j.val : ZMod 2) + 1 + 1 = (j.val : ZMod 2) + (1 + 1) by ring, h11, add_zero]
  rw [h2]
  ring

private lemma link_const_iff_alt {n : ℕ} (A : Hypertournament (n + 3) (Fin (n + 4)))
    (u v : Fin (n + 4)) (huv : u ≠ v) (order : LinearOrder (Fin (n + 4))) :
    (¬ ∃ s t : Fin (n + 3) ↪ Fin (n + 4),
      s 0 = u ∧ s 1 = v ∧ t 0 = u ∧ t 1 = v ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → order.lt (s i) (s j)) ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → order.lt (t i) (t j)) ∧
      A.orient s ≠ A.orient t) ↔
    (∃ (y : Fin (n + 2) ↪ Fin (n + 4)),
      (∀ k, y k ≠ u) ∧ (∀ k, y k ≠ v) ∧
      (∀ i j, i < j → order.lt (y i) (y j)) ∧
      (∀ j₁ j₂ : Fin (n + 2),
        localT A (y j₁) + (j₁.val : ZMod 2) = localT A (y j₂) + (j₂.val : ZMod 2))) := by
  let S : Finset (Fin (n + 4)) := (Finset.univ.erase u).erase v
  have hScard : S.card = n + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let e0 : Fin (n + 2) ↪ Fin (n + 4) :=
    (Fintype.equivFinOfCardEq (show Fintype.card S = n + 2 by rw [Fintype.card_coe]; exact hScard)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let sp := sortPerm order e0
  let y : Fin (n + 2) ↪ Fin (n + 4) := sp.toEmbedding.trans e0
  have hy_mem : ∀ k, y k ∈ S := fun k => Subtype.property _
  have hyu : ∀ k, y k ≠ u := fun k => (Finset.mem_erase.mp (Finset.mem_erase.mp (hy_mem k)).2).1
  have hyv : ∀ k, y k ≠ v := fun k => (Finset.mem_erase.mp (hy_mem k)).1
  have hy_inc : ∀ i j : Fin (n + 2), i < j → order.lt (y i) (y j) := fun i j hij =>
    sortPerm_spec order e0 hij
  have hy_surj : ∀ w : Fin (n + 4), w ≠ u → w ≠ v → ∃ k : Fin (n + 2), y k = w := by
    intro w hwu hwv
    have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩
    let k0 := (Fintype.equivFinOfCardEq (show Fintype.card S = n + 2 by rw [Fintype.card_coe]; exact hScard)) ⟨w, hwS⟩
    refine ⟨sp⁻¹ k0, ?_⟩
    change (e0 (sp (sp⁻¹ k0))) = w
    rw [perm_apply_inv_self]
    change ((Fintype.equivFinOfCardEq (show Fintype.card S = n + 2 by rw [Fintype.card_coe]; exact hScard)).symm
      ((Fintype.equivFinOfCardEq (show Fintype.card S = n + 2 by rw [Fintype.card_coe]; exact hScard)) ⟨w, hwS⟩)).val = w
    rw [Equiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := link_val_eq A u v huv y hyu hyv
  have hmk_tup : ∀ j : Fin (n + 2),
      ∃ s : Fin (n + 3) ↪ Fin (n + 4),
        s 0 = u ∧ s 1 = v ∧
        (∀ i₁ i₂ : Fin (n + 3), 2 ≤ i₁.val → i₁ < i₂ → order.lt (s i₁) (s i₂)) ∧
        A.orient s = localT A (y j) + (j.val : ZMod 2) + c := by
    intro j
    refine ⟨⟨Fin.cases u (Fin.cases v (fun k => y (j.succAbove k))),
      cases_two_inj u v huv (j.succAboveEmb.trans y) (fun k => hyu _) (fun k => hyv _)⟩, rfl, rfl, ?_, hc j⟩
    intro i₁ i₂ h2 hlt
    obtain ⟨a₁, rfl⟩ : ∃ a₁ : Fin (n + 1), a₁.succ.succ = i₁ :=
      ⟨⟨i₁.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨a₂, rfl⟩ : ∃ a₂ : Fin (n + 1), a₂.succ.succ = i₂ :=
      ⟨⟨i₂.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
    have ha : a₁ < a₂ := by change a₁.val < a₂.val; change a₁.val + 2 < a₂.val + 2 at hlt; omega
    exact hy_inc (j.succAbove a₁) (j.succAbove a₂) (Fin.succAbove_lt_succAbove_iff.mpr ha)
  have hchar_tup : ∀ s : Fin (n + 3) ↪ Fin (n + 4),
      s 0 = u → s 1 = v →
      (∀ i₁ i₂ : Fin (n + 3), 2 ≤ i₁.val → i₁ < i₂ → order.lt (s i₁) (s i₂)) →
      ∃ j : Fin (n + 2), A.orient s = localT A (y j) + (j.val : ZMod 2) + c := by
    intro s hs0 hs1 hsinc
    have hne_u : ∀ k : Fin (n + 1), s k.succ.succ ≠ u := fun k h => by
      have hv := congrArg Fin.val (s.injective (h.trans hs0.symm))
      simp only [Fin.val_succ, Fin.val_zero] at hv; omega
    have hne_v : ∀ k : Fin (n + 1), s k.succ.succ ≠ v := fun k h => by
      have hv := congrArg Fin.val (s.injective (h.trans hs1.symm))
      simp only [Fin.val_succ, Fin.val_one] at hv; omega
    let idx : Fin (n + 1) → Fin (n + 2) := fun k =>
      Classical.choose (hy_surj (s k.succ.succ) (hne_u k) (hne_v k))
    have hidx : ∀ k, y (idx k) = s k.succ.succ := fun k =>
      Classical.choose_spec (hy_surj (s k.succ.succ) (hne_u k) (hne_v k))
    have hidx_inj : Function.Injective idx := fun a b hab => by
      have := congrArg y hab; rw [hidx, hidx] at this
      exact Fin.succ_injective _ (Fin.succ_injective _ (s.injective this))
    have hmiss : ∃ j : Fin (n + 2), j ∉ Set.range idx := by
      by_contra hall; push Not at hall
      have := Fintype.card_le_of_surjective idx hall; simp at this
    obtain ⟨j, hj⟩ := hmiss
    let f : Fin (n + 1) → Fin (n + 1) := fun k =>
      Classical.choose (exists_succAbove_of_ne (x := j) (y := idx k) (fun h => hj ⟨k, h⟩))
    have hf : ∀ k, j.succAbove (f k) = idx k := fun k =>
      Classical.choose_spec (exists_succAbove_of_ne (x := j) (y := idx k) (fun h => hj ⟨k, h⟩))
    have hf_sm : StrictMono f := by
      intro a b hab
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have h1 : order.lt (s b.succ.succ) (s a.succ.succ) := by
          rw [← hidx b, ← hidx a, ← hf b, ← hf a]
          exact hy_inc _ _ (Fin.succAbove_lt_succAbove_iff.mpr hlt)
        have h2 : order.lt (s a.succ.succ) (s b.succ.succ) :=
          hsinc a.succ.succ b.succ.succ (by simp) (by show a.val + 2 < b.val + 2; have : a.val < b.val := hab; omega)
        exact lo_asymm order h1 h2
      · have h := congrArg j.succAbove heq; rw [hf, hf] at h
        exact absurd (hidx_inj h) (ne_of_gt hab)
    have hfeq : ∀ k : Fin (n + 1), f k = k := fin_strictMono_eq_id f hf_sm
    have hseq : s = ⟨Fin.cases u (Fin.cases v (fun k => y (j.succAbove k))),
        cases_two_inj u v huv (j.succAboveEmb.trans y) (fun k => hyu _) (fun k => hyv _)⟩ := by
      apply Function.Embedding.ext; intro a
      cases a using Fin.cases with
      | zero => exact hs0
      | succ a' =>
        cases a' using Fin.cases with
        | zero => exact hs1
        | succ k =>
          change s k.succ.succ = y (j.succAbove k)
          rw [← hidx k, ← hf k, hfeq k]
    exact ⟨j, by rw [hseq]; exact hc j⟩
  constructor
  · intro hconst
    refine ⟨y, hyu, hyv, hy_inc, fun j₁ j₂ => ?_⟩
    obtain ⟨s₁, hs₁0, hs₁1, hs₁i, hs₁v⟩ := hmk_tup j₁
    obtain ⟨s₂, hs₂0, hs₂1, hs₂i, hs₂v⟩ := hmk_tup j₂
    have heq : A.orient s₁ = A.orient s₂ := by
      by_contra hne; exact hconst ⟨s₁, s₂, hs₁0, hs₁1, hs₂0, hs₂1, hs₁i, hs₂i, hne⟩
    rw [hs₁v, hs₂v] at heq
    have : ∀ x y z : ZMod 2, x + z = y + z → x = y := by decide
    exact this _ _ _ heq
  · rintro ⟨y', hy'u, hy'v, hy'inc, hconst⟩ ⟨s, t, hs0, hs1, ht0, ht1, hsinc, htinc, hdiff⟩
    -- Notice y' must equal y by uniqueness of sorted enumeration of S!
    have heq_y : y' = y := by
      have hsurj : ∀ k, ∃ j, y' j = y k := fun k => by
        have hmem_S : ∀ i : Fin (n + 2), y' i ∈ S := fun i =>
          Finset.mem_erase.mpr ⟨hy'v i, Finset.mem_erase.mpr ⟨hy'u i, Finset.mem_univ _⟩⟩
        let fn : Fin (n + 2) → S := fun i => ⟨y' i, hmem_S i⟩
        have hinj : Function.Injective fn := fun a b h => y'.injective (congrArg Subtype.val h)
        have hbij : Function.Bijective fn :=
          (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hScard]⟩
        obtain ⟨j, hj⟩ := hbij.2 ⟨y k, hy_mem k⟩
        exact ⟨j, congrArg Subtype.val hj⟩
      let perm : Fin (n + 2) → Fin (n + 2) := fun k => Classical.choose (hsurj k)
      have hperm : ∀ k, y' (perm k) = y k := fun k => Classical.choose_spec (hsurj k)
      have hsm : StrictMono perm := fun a b hab => by
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
        · exact lo_asymm order (hy_inc a b hab) (by rw [← hperm a, ← hperm b]; exact hy'inc _ _ hlt)
        · exact absurd (y.injective (by rw [← hperm a, ← hperm b, heq])) (ne_of_lt hab)
      have hpid : ∀ k : Fin (n + 2), perm k = k := fin_strictMono_eq_id perm hsm
      ext k; rw [← hperm k, hpid k]
    subst heq_y
    obtain ⟨j₁, hj₁⟩ := hchar_tup s hs0 hs1 hsinc
    obtain ⟨j₂, hj₂⟩ := hchar_tup t ht0 ht1 htinc
    exact hdiff (by rw [hj₁, hj₂, hconst j₁ j₂])

private lemma alt_card_diff_le_one (m : ℕ) (f : Fin m → ZMod 2)
    (hconst : ∀ i j : Fin m, f i + (i.val : ZMod 2) = f j + (j.val : ZMod 2)) :
    (Finset.univ.filter fun i : Fin m => f i = 0).card ≤ (m + 1) / 2 ∧
    (Finset.univ.filter fun i : Fin m => f i = 1).card ≤ (m + 1) / 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h0_lt : 0 < m := Nat.pos_of_ne_zero hm
    have hval : ∀ i : Fin m, f i = f ⟨0, h0_lt⟩ + (i.val : ZMod 2) := fun i => by
      have h := hconst i ⟨0, h0_lt⟩
      simp only [Nat.cast_zero, add_zero] at h
      have : ∀ a b c : ZMod 2, a + c = b → a = b + c := by decide
      exact this _ _ _ h
    have hparity_cards :
        (Finset.univ.filter fun i : Fin m => i.val % 2 = 0).card = (m + 1) / 2 ∧
        (Finset.univ.filter fun i : Fin m => i.val % 2 = 1).card = m / 2 := by
      have hbij0 : (Finset.univ.filter fun i : Fin m => i.val % 2 = 0).card = (m + 1) / 2 := by
        calc (Finset.univ.filter fun i : Fin m => i.val % 2 = 0).card
            = (Finset.univ : Finset (Fin ((m + 1) / 2))).card := by
                refine Finset.card_bij (fun i hi => ⟨i.val / 2, by
                  have := (Finset.mem_filter.mp hi).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a ha b hb h => by
                    have ea := (Finset.mem_filter.mp ha).2
                    have eb := (Finset.mem_filter.mp hb).2
                    have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega))
                  (fun j _ => ⟨⟨2 * j.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show (2 * j.val) % 2 = 0; omega⟩,
                    Fin.ext (by show (2 * j.val) / 2 = j.val; omega)⟩)
          _ = (m + 1) / 2 := by simp
      have hsum : (Finset.univ.filter fun i : Fin m => i.val % 2 = 0).card +
          (Finset.univ.filter fun i : Fin m => i.val % 2 = 1).card = m := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i.val % 2 = 0)
            (Finset.univ.filter fun i : Fin m => i.val % 2 = 1) := by
          rw [Finset.disjoint_left]; intro i h0 h1
          have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2; omega
        have hu : (Finset.univ.filter fun i : Fin m => i.val % 2 = 0) ∪
            (Finset.univ.filter fun i : Fin m => i.val % 2 = 1) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
      exact ⟨hbij0, by omega⟩
    have hz : ∀ x : ℕ, (x : ZMod 2) = 0 ↔ x % 2 = 0 := fun x => by
      rw [ZMod.natCast_eq_zero_iff]; omega
    have ho : ∀ x : ℕ, (x : ZMod 2) = 1 ↔ x % 2 = 1 := fun x => by
      have : (x : ZMod 2) = ((x % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod x 2).symm
      rw [this]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> decide
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (f ⟨0, h0_lt⟩) with h0 | h1
    · have e0 : (Finset.univ.filter fun i : Fin m => f i = 0) =
          (Finset.univ.filter fun i : Fin m => i.val % 2 = 0) := by
        ext i; simp [hval i, h0, hz]
      have e1 : (Finset.univ.filter fun i : Fin m => f i = 1) =
          (Finset.univ.filter fun i : Fin m => i.val % 2 = 1) := by
        ext i; simp [hval i, h0, ho]
      rw [e0, e1, hparity_cards.1, hparity_cards.2]; omega
    · have e0 : (Finset.univ.filter fun i : Fin m => f i = 0) =
          (Finset.univ.filter fun i : Fin m => i.val % 2 = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval i, h1]
        rw [← ho i.val]
        exact (show ∀ x : ZMod 2, 1 + x = 0 ↔ x = 1 by decide) _
      have e1 : (Finset.univ.filter fun i : Fin m => f i = 1) =
          (Finset.univ.filter fun i : Fin m => i.val % 2 = 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval i, h1]
        rw [← hz i.val]
        exact (show ∀ x : ZMod 2, 1 + x = 1 ↔ x = 0 by decide) _
      rw [e0, e1, hparity_cards.1, hparity_cards.2]; omega

/-- Lemma 3.2 (`lem:local-types`). -/
private lemma lem_local_types (n : ℕ) (A : Hypertournament (n + 3) (Fin (n + 4))) :
    PairCancelling ⟨n + 4, A⟩ ↔ localD A + 2 ≤ (n + 4) / 2 := by
  let C0 := Finset.univ.filter fun i : Fin (n + 4) => localT A i = 0
  let C1 := Finset.univ.filter fun i : Fin (n + 4) => localT A i = 1
  have hsum := localT_card_sum A
  change C0.card + C1.card = n + 4 at hsum
  have hD : localD A = min C0.card C1.card := rfl
  constructor
  · intro hpc
    by_contra hgt
    have hge : (n + 4) / 2 ≤ localD A + 1 := by omega
    have h0_ge : (n + 2) / 2 ≤ C0.card := by omega
    have h1_ge : (n + 2) / 2 ≤ C1.card := by omega
    -- Choose u, v so that remaining counts of 0 and 1 are floor((n+2)/2) and ceil((n+2)/2)!
    have hrem : ∃ (u v : Fin (n + 4)), u ≠ v ∧
        (C0.erase u |>.erase v).card ≤ (n + 3) / 2 ∧
        (C1.erase u |>.erase v).card ≤ (n + 3) / 2 := by
      by_cases hbig0 : (n + 3) / 2 + 1 ≤ C0.card
      · by_cases hbig00 : (n + 3) / 2 + 2 ≤ C0.card
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C0.card)
          obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 2 ≤ C0.card) u
          refine ⟨u, v, hvu.symm, ?_, ?_⟩
          · have h1 : (C0.erase u).card = C0.card - 1 := Finset.card_erase_of_mem hu
            have h2 : ((C0.erase u).erase v).card = (C0.erase u).card - 1 :=
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            omega
          · have := Finset.card_le_card (Finset.erase_subset v (C1.erase u))
            have := Finset.card_le_card (Finset.erase_subset u C1)
            omega
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C0.card)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
          have huv : u ≠ v := fun e => by
            have e0 := (Finset.mem_filter.mp hu).2; have e1 := (Finset.mem_filter.mp hv).2
            rw [e] at e0; rw [e0] at e1; exact absurd e1 (by decide)
          refine ⟨u, v, huv, ?_, ?_⟩
          · have := Finset.card_le_card (Finset.erase_subset v (C0.erase u))
            rw [Finset.card_erase_of_mem hu] at this; omega
          · rw [Finset.erase_right_comm]
            have := Finset.card_le_card (Finset.erase_subset u (C1.erase v))
            rw [Finset.card_erase_of_mem hv] at this; omega
      · by_cases hbig1 : (n + 3) / 2 + 2 ≤ C1.card
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
          obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (by omega : 2 ≤ C1.card) u
          refine ⟨u, v, hvu.symm, ?_, ?_⟩
          · have := Finset.card_le_card (Finset.erase_subset v (C0.erase u))
            have := Finset.card_le_card (Finset.erase_subset u C0)
            omega
          · have h1 : (C1.erase u).card = C1.card - 1 := Finset.card_erase_of_mem hu
            have h2 : ((C1.erase u).erase v).card = (C1.erase u).card - 1 :=
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, hv⟩)
            omega
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C0.card)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < C1.card)
          have huv : u ≠ v := fun e => by
            have e0 := (Finset.mem_filter.mp hu).2; have e1 := (Finset.mem_filter.mp hv).2
            rw [e] at e0; rw [e0] at e1; exact absurd e1 (by decide)
          refine ⟨u, v, huv, ?_, ?_⟩
          · have := Finset.card_le_card (Finset.erase_subset v (C0.erase u))
            rw [Finset.card_erase_of_mem hu] at this; omega
          · rw [Finset.erase_right_comm]
            have := Finset.card_le_card (Finset.erase_subset u (C1.erase v))
            rw [Finset.card_erase_of_mem hv] at this; omega
    obtain ⟨u, v, huv, hc0, hc1⟩ := hrem
    let R0 := (C0.erase u).erase v
    let R1 := (C1.erase u).erase v
    have hRdisj : Disjoint R0 R1 := by
      rw [Finset.disjoint_left]; intro w h0 h1
      have e0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h0))).2
      have e1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have hRsum : R0.card + R1.card = n + 2 := by
      have hsub : R0 ∪ R1 = (Finset.univ.erase u).erase v := by
        ext w; simp only [R0, R1, C0, C1, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; rcases this (localT A w) with hw | hw
          · exact Or.inl ⟨h1, h2, hw⟩
          · exact Or.inr ⟨h1, h2, hw⟩
      rw [← Finset.card_union_of_disjoint hRdisj, hsub,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    -- Construct y : Fin (n + 2) ↪ Fin (n + 4) placing R0 on even/odd indices so localT A (y j) + j is constant!
    have hpair_pos : ∃ (start : ZMod 2) (y : Fin (n + 2) ↪ Fin (n + 4)),
        (∀ k, y k ≠ u) ∧ (∀ k, y k ≠ v) ∧
        (∀ j : Fin (n + 2), localT A (y j) = start + (j.val : ZMod 2)) := by
      let evens := Finset.univ.filter fun j : Fin (n + 2) => j.val % 2 = 0
      let odds := Finset.univ.filter fun j : Fin (n + 2) => j.val % 2 = 1
      have hev_card : evens.card = (n + 3) / 2 := by
        calc evens.card = (Finset.univ : Finset (Fin ((n + 3) / 2))).card :=
              Finset.card_bij (fun (i : Fin (n + 2)) hi => (⟨i.val / 2, by
                have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin ((n + 3) / 2)))
                (fun _ _ => Finset.mem_univ _)
                (fun a ha b hb h => by
                  have ea := (Finset.mem_filter.mp ha).2
                  have eb := (Finset.mem_filter.mp hb).2
                  have hv : a.val / 2 = b.val / 2 := congrArg Fin.val h
                  exact Fin.ext (by omega))
                (fun j _ => ⟨⟨2 * j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show (2 * j.val) % 2 = 0; omega⟩,
                  Fin.ext (by show (2 * j.val) / 2 = j.val; omega)⟩)
          _ = (n + 3) / 2 := by simp
      have hodd_card : odds.card = (n + 2) / 2 := by
        have hdisj : Disjoint evens odds := by
          rw [Finset.disjoint_left]; intro i h0 h1
          have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2; omega
        have hu : evens ∪ odds = Finset.univ := by
          ext i; simp only [evens, odds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have := Finset.card_union_of_disjoint hdisj
        rw [hu, Finset.card_univ, Fintype.card_fin, hev_card] at this
        omega
      have build : ∀ (start : ZMod 2) (hR0c : R0.card = if start = 0 then evens.card else odds.card)
          (hR1c : R1.card = if start = 0 then odds.card else evens.card),
          ∃ y : Fin (n + 2) ↪ Fin (n + 4),
            (∀ k, y k ≠ u) ∧ (∀ k, y k ≠ v) ∧
            (∀ j : Fin (n + 2), localT A (y j) = start + (j.val : ZMod 2)) := by
        intro start hR0c hR1c
        have hz : ∀ x : ℕ, (x : ZMod 2) = 0 ↔ x % 2 = 0 := fun x => by
          rw [ZMod.natCast_eq_zero_iff]; omega
        have ho : ∀ x : ℕ, (x : ZMod 2) = 1 ↔ x % 2 = 1 := fun x => by
          have : (x : ZMod 2) = ((x % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod x 2).symm
          rw [this]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
        let f0 : Fin (n + 2) → Prop := fun j => start + (j.val : ZMod 2) = 0
        have hf0_card : (Finset.univ.filter f0).card = R0.card := by
          rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) start with rfl | rfl
          · have heq : Finset.univ.filter f0 = evens := by ext j; simp [f0, evens, hz]
            rw [heq, hR0c]; simp
          · have heq : Finset.univ.filter f0 = odds := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0, odds, ← ho j.val]
              exact (show ∀ x : ZMod 2, 1 + x = 0 ↔ x = 1 by decide) _
            rw [heq, hR0c]; simp
        have hf1_card : (Finset.univ.filter (fun j => ¬ f0 j)).card = R1.card := by
          rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) start with rfl | rfl
          · have heq : Finset.univ.filter (fun j => ¬ f0 j) = odds := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0, odds, zero_add, hz]; omega
            rw [heq, hR1c]; simp
          · have heq : Finset.univ.filter (fun j => ¬ f0 j) = evens := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0, evens, ← hz j.val]
              exact (show ∀ x : ZMod 2, ¬ (1 + x = 0) ↔ x = 0 by decide) _
            rw [heq, hR1c]; simp
        let g0 : (Finset.univ.filter f0) ≃ R0 := Fintype.equivOfCardEq (by
          rw [Fintype.card_coe, Fintype.card_coe, hf0_card])
        let g1 : (Finset.univ.filter (fun j => ¬ f0 j)) ≃ R1 := Fintype.equivOfCardEq (by
          rw [Fintype.card_coe, Fintype.card_coe, hf1_card])
        let fn : Fin (n + 2) → Fin (n + 4) := fun j =>
          if hj : f0 j then (g0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).val
          else (g1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).val
        have hinj : Function.Injective fn := fun a b hab => by
          by_cases ha : f0 a <;> by_cases hb : f0 b <;> simp only [fn, ha, hb, ↓reduceDIte] at hab
          · exact congrArg Subtype.val (g0.injective (Subtype.ext hab))
          · exact absurd (Finset.disjoint_left.mp hRdisj
              (g0 ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).property
              (hab ▸ (g1 ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩).property)) id
          · exact absurd (Finset.disjoint_left.mp hRdisj
              (g0 ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩).property
              (hab.symm ▸ (g1 ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).property)) id
          · exact congrArg Subtype.val (g1.injective (Subtype.ext hab))
        refine ⟨⟨fn, hinj⟩, ?_, ?_, ?_⟩
        · intro k
          by_cases hk : f0 k <;> simp only [Function.Embedding.coeFn_mk, fn, hk, ↓reduceDIte]
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (g0 _).property)).1
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (g1 _).property)).1
        · intro k
          by_cases hk : f0 k <;> simp only [Function.Embedding.coeFn_mk, fn, hk, ↓reduceDIte]
          · exact (Finset.mem_erase.mp (g0 _).property).1
          · exact (Finset.mem_erase.mp (g1 _).property).1
        · intro j
          by_cases hj : f0 j <;> simp only [Function.Embedding.coeFn_mk, fn, hj, ↓reduceDIte]
          · have hmem := (g0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).property
            have ht0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))).2
            rw [ht0, hj]
          · have hmem := (g1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).property
            have ht1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))).2
            rw [ht1]
            have : ∀ x : ZMod 2, x ≠ 0 → 1 = x := by decide
            exact this _ hj
      by_cases h0big : R0.card = (n + 3) / 2
      · exact ⟨0, build 0 (by simp [h0big, hev_card]) (by simp [hodd_card]; omega)⟩
      · have hR0le : R0.card ≤ (n + 3) / 2 := hc0
        have hR1le : R1.card ≤ (n + 3) / 2 := hc1
        exact ⟨1, build 1 (by simp only [one_ne_zero, ↓reduceIte, hodd_card]; omega)
          (by simp only [one_ne_zero, ↓reduceIte, hev_card]; omega)⟩
    obtain ⟨start, y, hyu, hyv, hyt⟩ := hpair_pos
    let fn : Fin (n + 4) → Fin (n + 4) := Fin.cases u (Fin.cases v y)
    have hinj : Function.Injective fn := cases_two_inj u v huv y hyu hyv
    let p : Equiv.Perm (Fin (n + 4)) := Equiv.ofBijective fn
      ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)
    let order : LinearOrder (Fin (n + 4)) := LinearOrder.lift' p.symm p.symm.injective
    have hy_inc : ∀ i j : Fin (n + 2), i < j → order.lt (y i) (y j) := by
      intro i j hij
      change p.symm (y i) < p.symm (y j)
      have ei : p.symm (y i) = i.succ.succ := p.symm_apply_eq.mpr rfl
      have ej : p.symm (y j) = j.succ.succ := p.symm_apply_eq.mpr rfl
      rw [ei, ej]
      show i.val + 2 < j.val + 2; have : i.val < j.val := hij; omega
    have hconst := (link_const_iff_alt A u v huv order).mpr ⟨y, hyu, hyv, hy_inc, fun j₁ j₂ => by
      rw [hyt j₁, hyt j₂]
      exact (show ∀ a b c : ZMod 2, a + b + b = a + c + c by decide) _ _ _⟩
    exact hconst (hpc.2 u v huv order)
  · intro hle
    refine ⟨le_rfl, fun u v huv order => ?_⟩
    by_contra hconst
    obtain ⟨y, hyu, hyv, _, hval⟩ := (link_const_iff_alt A u v huv order).mp hconst
    have ⟨h0le, h1le⟩ := alt_card_diff_le_one (n + 2) (fun j => localT A (y j)) hval
    have h0sub : (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 0).card ≤ C0.card := by
      have : ((Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 0).image y) ⊆ C0 := by
        intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hc := Finset.card_le_card this
      rw [Finset.card_image_of_injective _ y.injective] at hc
      exact hc
    have h0_tot : (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 0).card +
        (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 1).card = n + 2 := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 0)
          (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 1) := by
        rw [Finset.disjoint_left]; intro j ha hb
        have ea := (Finset.mem_filter.mp ha).2; have eb := (Finset.mem_filter.mp hb).2
        rw [ea] at eb; exact absurd eb (by decide)
      have hu : (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 0) ∪
          (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 1) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    have h1sub : (Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 1).card ≤ C1.card := by
      have : ((Finset.univ.filter fun j : Fin (n + 2) => localT A (y j) = 1).image y) ⊆ C1 := by
        intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hc := Finset.card_le_card this
      rw [Finset.card_image_of_injective _ y.injective] at hc
      exact hc
    omega

private lemma t52_witness :
    (∀ t : Fin 5 ↪ Fin 6, mkT52.orient t = t52Orient t) ∧
    ParentPairCancelling ⟨6, mkT52⟩ ∧
    ¬ PairCancelling ⟨6, mkT52⟩ ∧
    ¬ IsEven mkT52 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨by decide, fun u v huv _ => ?_⟩
    by_contra hconst
    let natOrd : LinearOrder (Fin (2 + 4)) :=
      LinearOrder.lift' (fun x : Fin (2 + 4) => x.val) Fin.val_injective
    have hconst' : ¬ ∃ s t : Fin (2 + 3) ↪ Fin (2 + 4),
        s 0 = u ∧ s 1 = v ∧ t 0 = u ∧ t 1 = v ∧
        (∀ i j : Fin (2 + 3), 2 ≤ i.val → i < j → natOrd.lt (s i) (s j)) ∧
        (∀ i j : Fin (2 + 3), 2 ≤ i.val → i < j → natOrd.lt (t i) (t j)) ∧
        mkT52.orient s ≠ mkT52.orient t := by
      rintro ⟨s, t, hs0, hs1, ht0, ht1, hsi, hti, hne⟩
      exact hconst ⟨s, t, hs0, hs1, ht0, ht1, hsi, hti, hne⟩
    obtain ⟨y, hyu, hyv, hyinc, hval⟩ := (link_const_iff_alt mkT52 u v huv natOrd).mp hconst'
    have hval' : ∀ j₁ j₂ : Fin 4, t52Vec (y j₁) + (j₁.val : ZMod 2) = t52Vec (y j₂) + (j₂.val : ZMod 2) := by
      intro j₁ j₂
      have h := hval j₁ j₂
      rwa [mkT52_localT, mkT52_localT] at h
    have hne_alt : ∃ j₁ j₂ : Fin 4, t52Vec (y j₁) + (j₁.val : ZMod 2) ≠ t52Vec (y j₂) + (j₂.val : ZMod 2) := by
      have h01 := hval' 0 1; have h12 := hval' 1 2; have h23 := hval' 2 3
      have hcheck : ∀ a b c d : Fin 6, a.val < b.val → b.val < c.val → c.val < d.val →
          ¬ (t52Vec a ≠ t52Vec b ∧ t52Vec b ≠ t52Vec c ∧ t52Vec c ≠ t52Vec d) := by decide
      have hf := hcheck (y 0) (y 1) (y 2) (y 3)
        (hyinc 0 1 (by decide)) (hyinc 1 2 (by decide)) (hyinc 2 3 (by decide))
      have h1 : t52Vec (y 0) ≠ t52Vec (y 1) := by
        intro e; rw [e] at h01
        exact (show ∀ x : ZMod 2, x + (0 : ℕ) ≠ x + (1 : ℕ) by decide) _ h01
      have h2 : t52Vec (y 1) ≠ t52Vec (y 2) := by
        intro e; rw [e] at h12
        exact (show ∀ x : ZMod 2, x + (1 : ℕ) ≠ x + (2 : ℕ) by decide) _ h12
      have h3 : t52Vec (y 2) ≠ t52Vec (y 3) := by
        intro e; rw [e] at h23
        exact (show ∀ x : ZMod 2, x + (2 : ℕ) ≠ x + (3 : ℕ) by decide) _ h23
      exact False.elim (hf ⟨h1, h2, h3⟩)
    obtain ⟨j₁, j₂, hne⟩ := hne_alt
    exact hne (hval' j₁ j₂)
  · rw [lem_local_types 2 mkT52]
    have h0 : (Finset.univ.filter fun i : Fin 6 => localT mkT52 i = 0).card = 4 := by
      have : (Finset.univ.filter fun i : Fin 6 => localT mkT52 i = 0) =
          (Finset.univ.filter fun i : Fin 6 => t52Vec i = 0) := by
        ext i; simp [mkT52_localT]
      rw [this]; decide
    have h1 : (Finset.univ.filter fun i : Fin 6 => localT mkT52 i = 1).card = 2 := by
      have : (Finset.univ.filter fun i : Fin 6 => localT mkT52 i = 1) =
          (Finset.univ.filter fun i : Fin 6 => t52Vec i = 1) := by
        ext i; simp [mkT52_localT]
      rw [this]; decide
    unfold localD; rw [h0, h1]; decide
  · intro heven
    have h := heven (Function.Embedding.refl (Fin 6))
    have hterm : ∀ i : Fin 6, mkT52.orient (i.succAboveEmb.trans (Function.Embedding.refl (Fin 6))) =
        t52Vec i + (i.val : ZMod 2) := by
      intro i
      have ht := mkT52_localT i
      unfold localT at ht
      have h1 : i.succAboveEmb.trans (Function.Embedding.refl (Fin 6)) = i.succAboveEmb := by ext j; rfl
      rw [h1]
      have : ∀ x y z : ZMod 2, x + y = z → x = z + y := by decide
      exact this _ _ _ ht
    simp_rw [hterm] at h
    exact absurd h (by decide)

private lemma even5_not_forbiddingAge (M : Hypertournament 5 ℕ) (heven : EvenAge M) :
    ¬ ForbiddingAge M := by
  rintro ⟨F, hFpc, hForb⟩
  have ⟨_, _, hnotPC, hnotEven⟩ := t52_witness
  have hnotEmb : ¬ Embeds ⟨6, mkT52⟩ M := fun h => hnotEven ((heven.2 ⟨6, mkT52⟩).mp h)
  have hbad : ¬ ∀ B ∈ F, ¬ Embeds B mkT52 := fun h => hnotEmb ((hForb ⟨6, mkT52⟩).mpr h)
  push Not at hbad
  obtain ⟨B, hBF, f, hpres⟩ := hbad
  have hge6 : 6 ≤ B.1 := (hFpc B hBF).1
  have hle6 : B.1 ≤ 6 := by simpa using Fintype.card_le_of_injective f f.injective
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [Fintype.card_fin, Fintype.card_fin]; omega⟩
  exact hnotPC (pairCancelling_of_iso (Equiv.ofBijective f hbij) hpres (hFpc B hBF))

end T52AndBug

section LinkCompletionAndSAP

/-- Strictly order-preserving rank of an element in a finite linearly ordered type. -/
private noncomputable def orderRank {V : Type} [Fintype V] (order : LinearOrder V) (x : V) : ℕ :=
  by classical exact (Finset.univ.filter fun y => order.lt y x).card

private lemma orderRank_lt_of_lt {V : Type} [Fintype V] (order : LinearOrder V) {x y : V}
    (hxy : order.lt x y) : orderRank order x < orderRank order y := by
  classical
  unfold orderRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lo_trans order (Finset.mem_filter.mp hz).2 hxy⟩, ?_⟩
  intro heq
  have hx : x ∈ Finset.univ.filter fun z => order.lt z y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  rw [← heq] at hx
  exact lo_irrefl order x (Finset.mem_filter.mp hx).2

private lemma orderRank_lt_iff {V : Type} [Fintype V] (order : LinearOrder V) (x y : V) :
    orderRank order x < orderRank order y ↔ order.lt x y := by
  constructor
  · intro h
    rcases lo_trichotomy order x y with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd h (lt_irrefl _)
    · exact absurd (lt_trans h (orderRank_lt_of_lt order hgt)) (lt_irrefl _)
  · exact orderRank_lt_of_lt order

private lemma orderRank_injective {V : Type} [Fintype V] (order : LinearOrder V) :
    Function.Injective (orderRank order) := by
  intro x y h
  rcases lo_trichotomy order x y with hlt | heq | hgt
  · exact absurd h (ne_of_lt (orderRank_lt_of_lt order hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (orderRank_lt_of_lt order hgt))

private lemma orderRank_le_of_eq_filter {V : Type} [Fintype V] (order : LinearOrder V) (x y : V)
    (h : order.lt x y) :
    (Finset.univ.filter fun z => order.lt z x).card <
    (Finset.univ.filter fun z => order.lt z y).card := by
  exact orderRank_lt_of_lt order h

/-- Linear order placing `u` first, `v` second, and all remaining elements in `order` order. -/
private noncomputable def orderWithPair {k : ℕ} (order : LinearOrder (Fin k)) (u v : Fin k) :
    LinearOrder (Fin k) :=
  LinearOrder.lift'
    (fun x : Fin k =>
      toLex (if x = u then (0 : ℕ) else if x = v then 1 else 2, orderRank order x))
    (fun a b hab => by
      have h := congrArg ofLex hab
      exact orderRank_injective order (congrArg Prod.snd h))

private lemma orderWithPair_lt_iff {k : ℕ} (order : LinearOrder (Fin k)) (u v a b : Fin k) :
    (orderWithPair order u v).lt a b ↔
      ((if a = u then (0 : ℕ) else if a = v then 1 else 2) <
        (if b = u then (0 : ℕ) else if b = v then 1 else 2)) ∨
      ((if a = u then (0 : ℕ) else if a = v then 1 else 2) =
        (if b = u then (0 : ℕ) else if b = v then 1 else 2) ∧
        order.lt a b) := by
  change toLex (if a = u then (0 : ℕ) else if a = v then 1 else 2, orderRank order a) <
      toLex (if b = u then (0 : ℕ) else if b = v then 1 else 2, orderRank order b) ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [ofLex_toLex, orderRank_lt_iff]

private lemma sortPerm_pair_zero {n k : ℕ} (order : LinearOrder (Fin k))
    (t : Fin (n + 3) ↪ Fin k) (u v : Fin k) (hu : u ∈ Finset.univ.image t) :
    t (sortPerm (orderWithPair order u v) t 0) = u := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hu
  let p := sortPerm (orderWithPair order u v) t
  by_contra hne
  have hpos : (0 : Fin (n + 3)) < p⁻¹ i₀ := by
    by_contra hle
    have h0 : p⁻¹ i₀ = 0 := Fin.ext (by
      have hv : ¬ (0 : ℕ) < (p⁻¹ i₀).val := hle
      exact Nat.eq_zero_of_not_pos hv)
    have : p (p⁻¹ i₀) = p 0 := congrArg p h0
    rw [perm_apply_inv_self] at this
    exact hne (this ▸ hi₀)
  have hlt := sortPerm_spec (orderWithPair order u v) t hpos
  change (orderWithPair order u v).lt (t (p 0)) (t (p (p⁻¹ i₀))) at hlt
  rw [perm_apply_inv_self, hi₀, orderWithPair_lt_iff, if_neg hne, if_pos rfl] at hlt
  by_cases hv : t (p 0) = v
  · rw [if_pos hv] at hlt; rcases hlt with h | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rw [if_neg hv] at hlt; rcases hlt with h | ⟨h, _⟩ <;> exact absurd h (by decide)

private lemma sortPerm_pair_one {n k : ℕ} (order : LinearOrder (Fin k))
    (t : Fin (n + 3) ↪ Fin k) (u v : Fin k) (huv : u ≠ v)
    (hu : u ∈ Finset.univ.image t) (hv : v ∈ Finset.univ.image t) :
    t (sortPerm (orderWithPair order u v) t 1) = v := by
  have h0 : t (sortPerm (orderWithPair order u v) t 0) = u :=
    sortPerm_pair_zero order t u v hu
  let p := sortPerm (orderWithPair order u v) t
  have h1ne_u : t (p 1) ≠ u := by
    intro h
    have hv' := congrArg Fin.val (p.injective (t.injective (h.trans h0.symm)))
    simp only [Fin.val_one, Fin.val_zero] at hv'
    omega
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hv
  by_contra hne
  have hne0 : p⁻¹ j₀ ≠ 0 := by
    intro h
    have := congrArg p h
    rw [perm_apply_inv_self] at this
    have := congrArg t this
    rw [hj₀, h0] at this
    exact huv this.symm
  have hne1 : p⁻¹ j₀ ≠ 1 := by
    intro h
    have := congrArg p h
    rw [perm_apply_inv_self] at this
    have := congrArg t this
    rw [hj₀] at this
    exact hne this.symm
  have hgt : (1 : Fin (n + 3)) < p⁻¹ j₀ := by
    have hv0 : (p⁻¹ j₀).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : (p⁻¹ j₀).val ≠ 1 := fun h => hne1 (Fin.ext h)
    change 1 < (p⁻¹ j₀).val
    omega
  have hlt := sortPerm_spec (orderWithPair order u v) t hgt
  change (orderWithPair order u v).lt (t (p 1)) (t (p (p⁻¹ j₀))) at hlt
  rw [perm_apply_inv_self, hj₀, orderWithPair_lt_iff, if_neg h1ne_u, if_neg hne,
    if_neg huv.symm, if_pos rfl] at hlt
  rcases hlt with h | ⟨h, _⟩ <;> exact absurd h (by decide)

private lemma sortPerm_pair_mono {n k : ℕ} (order : LinearOrder (Fin k))
    (t : Fin (n + 3) ↪ Fin k) (u v : Fin k) (huv : u ≠ v)
    (hu : u ∈ Finset.univ.image t) (hv : v ∈ Finset.univ.image t)
    {i j : Fin (n + 3)} (hi : 2 ≤ i.val) (hij : i < j) :
    order.lt (t (sortPerm (orderWithPair order u v) t i))
             (t (sortPerm (orderWithPair order u v) t j)) := by
  let p := sortPerm (orderWithPair order u v) t
  have h0 : t (p 0) = u := sortPerm_pair_zero order t u v hu
  have h1 : t (p 1) = v := sortPerm_pair_one order t u v huv hu hv
  have hiu : t (p i) ≠ u := fun h => by
    have := congrArg Fin.val (p.injective (t.injective (h.trans h0.symm)))
    change i.val = 0 at this; omega
  have hiv : t (p i) ≠ v := fun h => by
    have := congrArg Fin.val (p.injective (t.injective (h.trans h1.symm)))
    change i.val = 1 at this; omega
  have hju : t (p j) ≠ u := fun h => by
    have := congrArg Fin.val (p.injective (t.injective (h.trans h0.symm)))
    change j.val = 0 at this; have : i.val < j.val := hij; omega
  have hjv : t (p j) ≠ v := fun h => by
    have := congrArg Fin.val (p.injective (t.injective (h.trans h1.symm)))
    change j.val = 1 at this; have : i.val < j.val := hij; omega
  have hlt := sortPerm_spec (orderWithPair order u v) t hij
  rw [orderWithPair_lt_iff] at hlt
  have hiu' : ¬ t (p i) = u := hiu
  have hiv' : ¬ t (p i) = v := hiv
  have hju' : ¬ t (p j) = u := hju
  have hjv' : ¬ t (p j) = v := hjv
  rw [if_neg hiu', if_neg hiv', if_neg hju', if_neg hjv'] at hlt
  rcases hlt with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl 2)
  · exact h

private def pairKey {k : ℕ} (a b : Fin k) : ℕ :=
  min a.val b.val * k + max a.val b.val

private lemma pairKey_symm {k : ℕ} (a b : Fin k) : pairKey a b = pairKey b a := by
  unfold pairKey; rw [min_comm, max_comm]

private lemma pairKey_eq_imp {k : ℕ} {a b c d : Fin k}
    (h : pairKey a b = pairKey c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm : ∀ x y z w : ℕ, y < k → w < k → x * k + y = z * k + w → x = z ∧ y = w := by
    intro x y z w hy hw heq
    have hx : x = z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (x + 1) * k ≤ z * k := Nat.mul_le_mul_right k hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · have h1 : (z + 1) * k ≤ x * k := Nat.mul_le_mul_right k hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact ⟨hx, by subst hx; omega⟩
  have ⟨hmin, hmax⟩ := hm (min a.val b.val) (max a.val b.val) (min c.val d.val) (max c.val d.val)
    (max_lt a.isLt b.isLt) (max_lt c.isLt d.isLt) h
  by_cases hab : a.val ≤ b.val <;> by_cases hcd : c.val ≤ d.val
  · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at hmin hmax
    exact Or.inl ⟨Fin.ext hmin, Fin.ext hmax⟩
  · simp only [min_eq_left hab, max_eq_right hab, min_eq_right (le_of_not_ge hcd),
      max_eq_left (le_of_not_ge hcd)] at hmin hmax
    exact Or.inr ⟨Fin.ext hmin, Fin.ext hmax⟩
  · simp only [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab),
      min_eq_left hcd, max_eq_right hcd] at hmin hmax
    exact Or.inr ⟨Fin.ext hmax, Fin.ext hmin⟩
  · simp only [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab),
      min_eq_right (le_of_not_ge hcd), max_eq_left (le_of_not_ge hcd)] at hmin hmax
    exact Or.inl ⟨Fin.ext hmax, Fin.ext hmin⟩

private noncomputable def unordPairs {k : ℕ} (ord : Fin k → Fin k → Prop)
    (S : Finset (Fin k)) : Finset (Fin k × Fin k) := by
  classical exact (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ ord p.1 p.2

private lemma unordPairs_exists_min {k : ℕ} (ord : Fin k → Fin k → Prop)
    (hord_symm : ∀ a b, ord a b → ord b a)
    (order : LinearOrder (Fin k)) (S : Finset (Fin k))
    (hne : (unordPairs ord S).Nonempty) :
    ∃ p : Fin k × Fin k, p ∈ unordPairs ord S ∧ order.lt p.1 p.2 ∧
      ∀ q ∈ unordPairs ord S, pairKey p.1 p.2 ≤ pairKey q.1 q.2 := by
  classical
  let U := unordPairs ord S
  have hmem_min : (U.image fun p : Fin k × Fin k => pairKey p.1 p.2).min' (hne.image _) ∈
      U.image (fun p : Fin k × Fin k => pairKey p.1 p.2) :=
    Finset.min'_mem _ (hne.image _)
  obtain ⟨p, hpU, hpm⟩ := Finset.mem_image.mp hmem_min
  have hp_min : ∀ q ∈ U, pairKey p.1 p.2 ≤ pairKey q.1 q.2 := fun q hq => by
    rw [hpm]; exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hp' := (Finset.mem_filter.mp hpU)
  rcases lo_trichotomy order p.1 p.2 with hlt | heq | hgt
  · exact ⟨p, hpU, hlt, hp_min⟩
  · exact absurd heq hp'.2.1
  · refine ⟨(p.2, p.1), ?_, hgt, fun q hq => by rw [pairKey_symm]; exact hp_min q hq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hp'.1).2, (Finset.mem_product.mp hp'.1).1⟩,
      hp'.2.1.symm, fun h => hp'.2.2 (hord_symm _ _ h)⟩

private noncomputable def minUnordPair {k : ℕ} (ord : Fin k → Fin k → Prop)
    (hord_symm : ∀ a b, ord a b → ord b a)
    (order : LinearOrder (Fin k)) (S : Finset (Fin k))
    (hne : (unordPairs ord S).Nonempty) : Fin k × Fin k :=
  Classical.choose (unordPairs_exists_min ord hord_symm order S hne)

private lemma minUnordPair_spec {k : ℕ} (ord : Fin k → Fin k → Prop)
    (hord_symm : ∀ a b, ord a b → ord b a)
    (order : LinearOrder (Fin k)) (S : Finset (Fin k))
    (hne : (unordPairs ord S).Nonempty) :
    let p := minUnordPair ord hord_symm order S hne
    p ∈ unordPairs ord S ∧ order.lt p.1 p.2 ∧
      ∀ q ∈ unordPairs ord S, pairKey p.1 p.2 ≤ pairKey q.1 q.2 :=
  Classical.choose_spec (unordPairs_exists_min ord hord_symm order S hne)

private lemma minUnordPair_eq_of_le {k : ℕ} (ord : Fin k → Fin k → Prop)
    (hord_symm : ∀ a b, ord a b → ord b a)
    (order : LinearOrder (Fin k)) (S : Finset (Fin k))
    (hne : (unordPairs ord S).Nonempty) (u v : Fin k)
    (hmem : (u, v) ∈ unordPairs ord S) (hlt : order.lt u v)
    (hle : ∀ q ∈ unordPairs ord S, pairKey u v ≤ pairKey q.1 q.2) :
    minUnordPair ord hord_symm order S hne = (u, v) := by
  have hs := minUnordPair_spec ord hord_symm order S hne
  have heq : pairKey (minUnordPair ord hord_symm order S hne).1
      (minUnordPair ord hord_symm order S hne).2 = pairKey u v :=
    le_antisymm (hs.2.2 (u, v) hmem) (hle _ hs.1)
  rcases pairKey_eq_imp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Prod.ext e1 e2
  · have h1 := hs.2.1; rw [e1, e2] at h1
    exact absurd hlt (lo_asymm order h1)

/-- Proposition 3.3 (`prop:link-completion`). -/
private lemma prop_link_completion (n k : ℕ) (F : Set (FiniteHypertournament (n + 3)))
    (hFpc : ∀ B ∈ F, PairCancelling B)
    (lt : Fin k → Fin k → Prop) (ord : Fin k → Fin k → Prop)
    (order : LinearOrder (Fin k))
    (_hlt_ext : ∀ x y, lt x y → order.lt x y)
    (hord : ∀ x y, ord x y ↔ x ≠ y ∧ (lt x y ∨ lt y x))
    (ω : (t : Fin (n + 3) ↪ Fin k) → (∀ i j, i ≠ j → ord (t i) (t j)) → ZMod 2)
    (ω_alt : ∀ t ht (p : Equiv.Perm (Fin (n + 3))),
      ω (p.toEmbedding.trans t) (fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h))) =
        ω t ht + parity p)
    (havoid_ord : ∀ B ∈ F, ∀ (f : Fin B.1 ↪ Fin k) (hford : ∀ a b, a ≠ b → ord (f a) (f b)),
      ∃ t : Fin (n + 3) ↪ Fin B.1,
        ω (t.trans f) (fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h))) ≠
        B.2.orient t) :
    ∃ D : Hypertournament (n + 3) (Fin k),
      Avoids F D ∧
      ∀ (t : Fin (n + 3) ↪ Fin k) (ht : ∀ i j, i ≠ j → ord (t i) (t j)),
        D.orient t = ω t ht := by
  classical
  have hord_symm : ∀ a b, ord a b → ord b a := fun a b h =>
    (hord b a).mpr ⟨((hord a b).mp h).1.symm, ((hord a b).mp h).2.symm⟩
  have hne_of_not_all : ∀ (t : Fin (n + 3) ↪ Fin k),
      ¬ (∀ i j : Fin (n + 3), i ≠ j → ord (t i) (t j)) →
      (unordPairs ord (Finset.univ.image t)).Nonempty := fun t ht => by
    push Not at ht
    obtain ⟨i, j, hij, hno⟩ := ht
    exact ⟨(t i, t j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩,
      fun h => hij (t.injective h), hno⟩⟩
  let Dorient : (Fin (n + 3) ↪ Fin k) → ZMod 2 := fun t =>
    if ht : ∀ i j : Fin (n + 3), i ≠ j → ord (t i) (t j) then ω t ht
    else
      let uv := minUnordPair ord hord_symm order (Finset.univ.image t) (hne_of_not_all t ht)
      parity (sortPerm (orderWithPair order uv.1 uv.2) t)
  have hDalt : ∀ t (p : Equiv.Perm (Fin (n + 3))),
      Dorient (p.toEmbedding.trans t) = Dorient t + parity p := by
    intro t p
    have himg : Finset.univ.image (p.toEmbedding.trans t) = Finset.univ.image t := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨p i, hi⟩, fun ⟨i, hi⟩ => ⟨p⁻¹ i, by simp [hi]⟩⟩
    by_cases ht : ∀ i j : Fin (n + 3), i ≠ j → ord (t i) (t j)
    · have ht' : ∀ i j : Fin (n + 3), i ≠ j →
          ord ((p.toEmbedding.trans t) i) ((p.toEmbedding.trans t) j) :=
        fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h))
      dsimp only [Dorient]
      rw [dif_pos ht', dif_pos ht]
      exact ω_alt t ht p
    · have ht' : ¬ ∀ i j : Fin (n + 3), i ≠ j →
          ord ((p.toEmbedding.trans t) i) ((p.toEmbedding.trans t) j) := fun hall =>
        ht (fun i j hij => by
          have := hall (p⁻¹ i) (p⁻¹ j) (fun h => hij (p⁻¹.injective h))
          simpa using this)
      dsimp only [Dorient]
      simp only [ht, ht', ↓reduceDIte]
      have huv_eq :
          minUnordPair ord hord_symm order (Finset.univ.image (p.toEmbedding.trans t))
            (hne_of_not_all _ ht') =
          minUnordPair ord hord_symm order (Finset.univ.image t) (hne_of_not_all t ht) := by
        have h1 := minUnordPair_spec ord hord_symm order (Finset.univ.image t) (hne_of_not_all t ht)
        refine minUnordPair_eq_of_le ord hord_symm order _ _ _ _ ?_ h1.2.1 ?_
        · rw [himg]; exact h1.1
        · intro q hq; rw [himg] at hq; exact h1.2.2 q hq
      rw [huv_eq, sortPerm_comp, parity_mul, parity_inv, add_comm]
  let D : Hypertournament (n + 3) (Fin k) := ⟨Dorient, hDalt⟩
  refine ⟨D, ?_, fun t ht => dif_pos ht⟩
  intro B hBF ⟨f, hpres⟩
  by_cases hford : ∀ a b : Fin B.1, a ≠ b → ord (f a) (f b)
  · obtain ⟨t, hne⟩ := havoid_ord B hBF f hford
    have htf : ∀ i j : Fin (n + 3), i ≠ j → ord ((t.trans f) i) ((t.trans f) j) :=
      fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h))
    have heq := hpres t
    change Dorient (t.trans f) = B.2.orient t at heq
    rw [show Dorient (t.trans f) = ω (t.trans f) htf from dif_pos htf] at heq
    exact hne heq
  · have hUBne : (unordPairs ord (Finset.univ.image f)).Nonempty := by
      push Not at hford
      obtain ⟨a, b, hab, hno⟩ := hford
      exact ⟨(f a, f b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩,
        fun h => hab (f.injective h), hno⟩⟩
    obtain ⟨uv, huv_mem, huv_lt, huv_min⟩ := unordPairs_exists_min ord hord_symm order _ hUBne
    have huv_f := Finset.mem_filter.mp huv_mem
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (Finset.mem_product.mp huv_f.1).1
    obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp (Finset.mem_product.mp huv_f.1).2
    have hab_ne : a₀ ≠ b₀ := fun h => huv_f.2.1 (by rw [← ha₀, ← hb₀, h])
    let orderB : LinearOrder (Fin B.1) :=
      LinearOrder.lift' (fun x => orderRank order (f x))
        (fun x y h => f.injective (orderRank_injective order h))
    obtain ⟨s, t, hs0, hs1, ht0, ht1, hsinc, htinc, hdiff⟩ :=
      (hFpc B hBF).2 a₀ b₀ hab_ne orderB
    have hzero : ∀ r : Fin (n + 3) ↪ Fin B.1,
        r 0 = a₀ → r 1 = b₀ →
        (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → orderB.lt (r i) (r j)) →
        D.orient (r.trans f) = 0 := by
      intro r hr0 hr1 hrinc
      have hrf0 : (r.trans f) 0 = uv.1 := by simp [hr0, ha₀]
      have hrf1 : (r.trans f) 1 = uv.2 := by simp [hr1, hb₀]
      have hnot : ¬ ∀ i j : Fin (n + 3), i ≠ j → ord ((r.trans f) i) ((r.trans f) j) := fun h =>
        huv_f.2.2 (by
          have h01 : (0 : Fin (n + 3)) ≠ 1 := fun e => by
            have hv := congrArg Fin.val e; change 0 = 1 at hv; omega
          have := h 0 1 h01
          simpa [hrf0, hrf1] using this)
      have hsub : Finset.univ.image (r.trans f) ⊆ Finset.univ.image f := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨r i, Finset.mem_univ _, rfl⟩
      have hmem_r : uv ∈ unordPairs ord (Finset.univ.image (r.trans f)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hrf0⟩,
           Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hrf1⟩⟩, huv_f.2⟩
      have hmin_eq :
          minUnordPair ord hord_symm order (Finset.univ.image (r.trans f))
            (hne_of_not_all _ hnot) = uv := by
        refine minUnordPair_eq_of_le ord hord_symm order _ _ uv.1 uv.2 hmem_r huv_lt ?_
        intro q hq
        refine huv_min q ?_
        have hqf := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub (Finset.mem_product.mp hqf.1).1, hsub (Finset.mem_product.mp hqf.1).2⟩, hqf.2⟩
      change Dorient (r.trans f) = 0
      dsimp only [Dorient]
      simp only [hnot, ↓reduceDIte, hmin_eq]
      have hsp_id : sortPerm (orderWithPair order uv.1 uv.2) (r.trans f) = 1 := by
        refine sort_perm_unique (orderWithPair order uv.1 uv.2) (r.trans f)
          (fun i j hij => sortPerm_spec _ _ hij) ?_
        intro i j hij
        change (orderWithPair order uv.1 uv.2).lt ((r.trans f) i) ((r.trans f) j)
        rw [orderWithPair_lt_iff]
        by_cases hi0 : i = 0
        · subst hi0
          have hj0 : (r.trans f) j ≠ uv.1 := fun h =>
            absurd (r.injective (f.injective (h.trans hrf0.symm))) (ne_of_gt hij)
          rw [hrf0, if_pos rfl, if_neg hj0]
          by_cases hj1 : (r.trans f) j = uv.2
          · rw [if_pos hj1]; exact Or.inl (by decide)
          · rw [if_neg hj1]; exact Or.inl (by decide)
        · by_cases hi1 : i = 1
          · subst hi1
            have hj0 : (r.trans f) j ≠ uv.1 := fun h => by
              have := congrArg Fin.val (r.injective (f.injective (h.trans hrf0.symm)))
              simp only [Fin.val_zero] at this
              have hjv : 1 < j.val := hij
              omega
            have hj1 : (r.trans f) j ≠ uv.2 := fun h =>
              absurd (r.injective (f.injective (h.trans hrf1.symm))) (ne_of_gt hij)
            rw [hrf1, if_neg huv_f.2.1.symm, if_pos rfl, if_neg hj0, if_neg hj1]
            exact Or.inl (by decide)
          · have hi2 : 2 ≤ i.val := by
              have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              omega
            have hiu : (r.trans f) i ≠ uv.1 := fun h => by
              have := congrArg Fin.val (r.injective (f.injective (h.trans hrf0.symm)))
              change i.val = 0 at this; omega
            have hiv : (r.trans f) i ≠ uv.2 := fun h => by
              have := congrArg Fin.val (r.injective (f.injective (h.trans hrf1.symm)))
              change i.val = 1 at this; omega
            have hju : (r.trans f) j ≠ uv.1 := fun h => by
              have := congrArg Fin.val (r.injective (f.injective (h.trans hrf0.symm)))
              change j.val = 0 at this; have : i.val < j.val := hij; omega
            have hjv : (r.trans f) j ≠ uv.2 := fun h => by
              have := congrArg Fin.val (r.injective (f.injective (h.trans hrf1.symm)))
              change j.val = 1 at this; have : i.val < j.val := hij; omega
            simp only [hiu, hiv, hju, hjv, ↓reduceIte, lt_self_iff_false, true_and, false_or]
            have hltB : orderRank order (f (r i)) < orderRank order (f (r j)) := hrinc i j hi2 hij
            exact (orderRank_lt_iff order _ _).mp hltB
      rw [hsp_id, parity_one]
    exact hdiff ((hpres s).symm.trans ((hzero s hs0 hs1 hsinc).trans
      ((hzero t ht0 ht1 htinc).symm.trans (hpres t))))

/-- Extend a linear order on `Fin a` along an embedding `f : Fin a ↪ Fin b`. -/
private noncomputable def extendOrder {a b : ℕ} (oA : LinearOrder (Fin a)) (f : Fin a ↪ Fin b) :
    LinearOrder (Fin b) := by
  classical
  exact LinearOrder.lift'
    (fun x : Fin b =>
      toLex (if h : ∃ z : Fin a, f z = x then (0 : ℕ) else 1,
             if h : ∃ z : Fin a, f z = x then orderRank oA (Classical.choose h) else x.val))
    (fun x y hxy => by
      have h := congrArg ofLex hxy
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      by_cases hx : ∃ z : Fin a, f z = x <;> by_cases hy : ∃ z : Fin a, f z = y
      · simp only [hx, hy, ↓reduceDIte] at h2
        have hz := orderRank_injective oA h2
        rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hz]
      · simp [hx, hy] at h1
      · simp [hx, hy] at h1
      · simp only [hx, hy, ↓reduceDIte] at h2
        exact Fin.ext h2)

private lemma extendOrder_mono {a b : ℕ} (oA : LinearOrder (Fin a)) (f : Fin a ↪ Fin b)
    {x y : Fin a} (hxy : oA.lt x y) :
    (extendOrder oA f).lt (f x) (f y) := by
  classical
  have hx : ∃ z : Fin a, f z = f x := ⟨x, rfl⟩
  have hy : ∃ z : Fin a, f z = f y := ⟨y, rfl⟩
  have hcx : Classical.choose hx = x := f.injective (Classical.choose_spec hx)
  have hcy : Classical.choose hy = y := f.injective (Classical.choose_spec hy)
  change toLex (if h : ∃ z : Fin a, f z = f x then (0 : ℕ) else 1,
                if h : ∃ z : Fin a, f z = f x then orderRank oA (Classical.choose h) else (f x).val) <
         toLex (if h : ∃ z : Fin a, f z = f y then (0 : ℕ) else 1,
                if h : ∃ z : Fin a, f z = f y then orderRank oA (Classical.choose h) else (f y).val)
  rw [Prod.Lex.lt_iff]
  right
  simp only [ofLex_toLex, hx, hy, ↓reduceDIte, hcx, hcy, true_and]
  exact orderRank_lt_of_lt oA hxy

/-- Strong ordered amalgamation of two finite linear orders along a common suborder. -/
private lemma ordered_amalgam {a b₁ b₂ : ℕ}
    (f₁ : Fin a ↪ Fin b₁) (f₂ : Fin a ↪ Fin b₂)
    (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂))
    (ho₁ : ∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y))
    (ho₂ : ∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) :
    ∃ (c : ℕ) (oD : LinearOrder (Fin c)) (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
      (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
      (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
      (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
      (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y) := by
  classical
  let Glue := Fin b₁ ⊕ { y : Fin b₂ // y ∉ Set.range f₂ }
  let c := Fintype.card Glue
  let eG : Glue ≃ Fin c := Fintype.equivFin Glue
  let g₁ : Fin b₁ ↪ Fin c := Function.Embedding.inl.trans eG.toEmbedding
  let g₂Fn : Fin b₂ → Fin c := fun y =>
    if h : ∃ z : Fin a, f₂ z = y then g₁ (f₁ (Classical.choose h))
    else eG (Sum.inr ⟨y, h⟩)
  have hg₂_inj : Function.Injective g₂Fn := by
    intro x y hxy
    by_cases hx : ∃ z : Fin a, f₂ z = x <;> by_cases hy : ∃ z : Fin a, f₂ z = y
    · simp only [g₂Fn, hx, hy, ↓reduceDIte] at hxy
      have hz := f₁.injective (g₁.injective hxy)
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hz]
    · simp only [g₂Fn, hx, hy, ↓reduceDIte, g₁, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.toEmbedding_apply] at hxy
      exact absurd (eG.injective hxy) (by simp)
    · simp only [g₂Fn, hx, hy, ↓reduceDIte, g₁, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.toEmbedding_apply] at hxy
      exact absurd (eG.injective hxy) (by simp)
    · simp only [g₂Fn, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (Sum.inr.inj (eG.injective hxy))
  let g₂ : Fin b₂ ↪ Fin c := ⟨g₂Fn, hg₂_inj⟩
  have hcomm : ∀ z : Fin a, g₁ (f₁ z) = g₂ (f₂ z) := fun z => by
    have hz : ∃ z' : Fin a, f₂ z' = f₂ z := ⟨z, rfl⟩
    change g₁ (f₁ z) = g₂Fn (f₂ z)
    simp only [g₂Fn, hz, ↓reduceDIte]
    rw [f₂.injective (Classical.choose_spec hz)]
  have hstrong : ∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y := fun x y hxy => by
    change g₁ x = g₂Fn y at hxy
    by_cases hy : ∃ z : Fin a, f₂ z = y
    · simp only [g₂Fn, hy, ↓reduceDIte] at hxy
      exact ⟨Classical.choose hy, (g₁.injective hxy).symm, Classical.choose_spec hy⟩
    · simp only [g₂Fn, hy, ↓reduceDIte, g₁, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.toEmbedding_apply] at hxy
      exact absurd (eG.injective hxy) (by simp)
  -- Bucket order: bucket(w) = |{z : Fin a | f z ≤ w}|, side(A) = 0, side(B₁\A) = 1, side(B₂\A) = 2
  let key : Glue → (ℕ ×ₗ (ℕ ×ₗ ℕ)) := fun w =>
    match w with
    | Sum.inl x =>
      toLex ((Finset.univ.filter fun z : Fin a => o₁.lt (f₁ z) x ∨ f₁ z = x).card,
             toLex (if ∃ z : Fin a, f₁ z = x then (0 : ℕ) else 1, orderRank o₁ x))
    | Sum.inr y =>
      toLex ((Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) y.1 ∨ f₂ z = y.1).card,
             toLex ((2 : ℕ), orderRank o₂ y.1))
  have hkey_inj : Function.Injective key := by
    intro w₁ w₂ h
    cases w₁ with
    | inl x₁ =>
      cases w₂ with
      | inl x₂ =>
        have h' := congrArg ofLex (congrArg Prod.snd (congrArg ofLex h))
        exact congrArg Sum.inl (orderRank_injective o₁ (congrArg Prod.snd h'))
      | inr y₂ =>
        have h' := congrArg Prod.fst (congrArg ofLex (congrArg Prod.snd (congrArg ofLex h)))
        change (if ∃ z : Fin a, f₁ z = x₁ then (0 : ℕ) else 1) = 2 at h'
        by_cases hx : ∃ z, f₁ z = x₁
        · rw [if_pos hx] at h'; exact absurd h' (by decide)
        · rw [if_neg hx] at h'; exact absurd h' (by decide)
    | inr y₁ =>
      cases w₂ with
      | inl x₂ =>
        have h' := congrArg Prod.fst (congrArg ofLex (congrArg Prod.snd (congrArg ofLex h)))
        change 2 = (if ∃ z : Fin a, f₁ z = x₂ then (0 : ℕ) else 1) at h'
        by_cases hx : ∃ z, f₁ z = x₂
        · rw [if_pos hx] at h'; exact absurd h' (by decide)
        · rw [if_neg hx] at h'; exact absurd h' (by decide)
      | inr y₂ =>
        have h' := congrArg ofLex (congrArg Prod.snd (congrArg ofLex h))
        exact congrArg Sum.inr (Subtype.ext (orderRank_injective o₂ (congrArg Prod.snd h')))
  let oD : LinearOrder (Fin c) :=
    LinearOrder.lift' (fun v : Fin c => key (eG.symm v)) (hkey_inj.comp eG.symm.injective)
  have hbucket_eq : ∀ z₀ : Fin a,
      (Finset.univ.filter fun z : Fin a => o₁.lt (f₁ z) (f₁ z₀) ∨ f₁ z = f₁ z₀) =
      (Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) (f₂ z₀) ∨ f₂ z = f₂ z₀) := by
    intro z₀; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · left; refine ho₂ z z₀ ?_
        rcases lo_trichotomy oA z z₀ with hlt | heq | hgt
        · exact hlt
        · subst heq; exact absurd h (lo_irrefl o₁ _)
        · exact absurd h (lo_asymm o₁ (ho₁ z₀ z hgt))
      · right; exact congrArg f₂ (f₁.injective h)
    · rintro (h | h)
      · left; refine ho₁ z z₀ ?_
        rcases lo_trichotomy oA z z₀ with hlt | heq | hgt
        · exact hlt
        · subst heq; exact absurd h (lo_irrefl o₂ _)
        · exact absurd h (lo_asymm o₂ (ho₂ z₀ z hgt))
      · right; exact congrArg f₁ (f₂.injective h)
  refine ⟨c, oD, g₁, g₂, ?_, ?_, hcomm, hstrong⟩
  · intro x y hxy
    change key (eG.symm (eG (Sum.inl x))) < key (eG.symm (eG (Sum.inl y)))
    simp only [Equiv.symm_apply_apply, key]
    rw [Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    have hsub : (Finset.univ.filter fun z : Fin a => o₁.lt (f₁ z) x ∨ f₁ z = x) ⊆
        (Finset.univ.filter fun z : Fin a => o₁.lt (f₁ z) y ∨ f₁ z = y) := fun z hz => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hz).2 with h | h
      · exact Or.inl (lo_trans o₁ h hxy)
      · exact Or.inl (h ▸ hxy)
    rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩
      have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
      have hy_not : ¬ ∃ z : Fin a, f₁ z = y := by
        rintro ⟨z, rfl⟩
        have hm : z ∈ Finset.univ.filter fun z' : Fin a => o₁.lt (f₁ z') (f₁ z) ∨ f₁ z' = f₁ z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
        rw [← hset] at hm
        rcases (Finset.mem_filter.mp hm).2 with h | h
        · exact lo_asymm o₁ h hxy
        · rw [h] at hxy; exact lo_irrefl o₁ x hxy
      rw [Prod.Lex.lt_iff]
      simp only [ofLex_toLex, hy_not, ↓reduceIte]
      by_cases hx : ∃ z : Fin a, f₁ z = x
      · simp [hx]
      · simp [hx, orderRank_lt_of_lt o₁ hxy]
  · intro x y hxy
    have hkey_g₂ : ∀ w : Fin b₂,
        key (eG.symm (g₂ w)) =
          toLex ((Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) w ∨ f₂ z = w).card,
                 toLex (if ∃ z : Fin a, f₂ z = w then (0 : ℕ) else 2, orderRank o₂ w)) ∨
        ∃ z₀ : Fin a, f₂ z₀ = w ∧
          key (eG.symm (g₂ w)) =
            toLex ((Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) w ∨ f₂ z = w).card,
                   toLex ((0 : ℕ), orderRank o₁ (f₁ z₀))) := fun w => by
      by_cases hw : ∃ z : Fin a, f₂ z = w
      · right
        let z₀ := Classical.choose hw
        have hz₀ : f₂ z₀ = w := Classical.choose_spec hw
        refine ⟨z₀, hz₀, ?_⟩
        change key (eG.symm (g₂Fn w)) = _
        simp only [g₂Fn, hw, ↓reduceDIte, g₁, Function.Embedding.trans_apply,
          Function.Embedding.inl_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, key]
        have heq_f : ∃ z : Fin a, f₁ z = f₁ z₀ := ⟨z₀, rfl⟩
        rw [if_pos heq_f, hbucket_eq z₀, hz₀]
      · left
        change key (eG.symm (g₂Fn w)) = _
        simp only [g₂Fn, hw, ↓reduceDIte, Equiv.symm_apply_apply, key, ↓reduceIte]
    have hfst : ∀ w : Fin b₂,
        (ofLex (key (eG.symm (g₂ w)))).1 =
          (Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) w ∨ f₂ z = w).card := fun w => by
      rcases hkey_g₂ w with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
    have hside : ∀ w : Fin b₂,
        (ofLex (ofLex (key (eG.symm (g₂ w)))).2).1 =
          if ∃ z : Fin a, f₂ z = w then (0 : ℕ) else 2 := fun w => by
      rcases hkey_g₂ w with h | ⟨z₀, hz₀, h⟩
      · rw [h]; rfl
      · rw [h]; simp [show ∃ z, f₂ z = w from ⟨z₀, hz₀⟩]
    change key (eG.symm (g₂ x)) < key (eG.symm (g₂ y))
    rw [Prod.Lex.lt_iff, hfst x, hfst y]
    have hsub : (Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) x ∨ f₂ z = x) ⊆
        (Finset.univ.filter fun z : Fin a => o₂.lt (f₂ z) y ∨ f₂ z = y) := fun z hz => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hz).2 with h | h
      · exact Or.inl (lo_trans o₂ h hxy)
      · exact Or.inl (h ▸ hxy)
    rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩
      have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
      have hy_not : ¬ ∃ z : Fin a, f₂ z = y := by
        rintro ⟨z, rfl⟩
        have hm : z ∈ Finset.univ.filter fun z' : Fin a => o₂.lt (f₂ z') (f₂ z) ∨ f₂ z' = f₂ z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
        rw [← hset] at hm
        rcases (Finset.mem_filter.mp hm).2 with h | h
        · exact lo_asymm o₂ h hxy
        · rw [h] at hxy; exact lo_irrefl o₂ x hxy
      rw [Prod.Lex.lt_iff, hside x, hside y]
      simp only [hy_not, ↓reduceIte]
      by_cases hx : ∃ z : Fin a, f₂ z = x
      · simp [hx]
      · right; refine ⟨by simp [hx], ?_⟩
        rcases hkey_g₂ x with hkx | ⟨z₀, hz₀, _⟩
        · rcases hkey_g₂ y with hky | ⟨z₁, hz₁, _⟩
          · rw [hkx, hky]; simp [orderRank_lt_of_lt o₂ hxy]
          · exact absurd ⟨z₁, hz₁⟩ hy_not
        · exact absurd ⟨z₀, hz₀⟩ hx

/-- Proposition 3.4 (`prop:link-SAP`). -/
private lemma prop_link_SAP (n : ℕ) (F : Set (FiniteHypertournament (n + 3)))
    (hFpc : ∀ B ∈ F, PairCancelling B)
    (a b₁ b₂ : ℕ)
    (A : Hypertournament (n + 3) (Fin a))
    (B₁ : Hypertournament (n + 3) (Fin b₁))
    (B₂ : Hypertournament (n + 3) (Fin b₂))
    (f₁ : Fin a ↪ Fin b₁) (f₂ : Fin a ↪ Fin b₂)
    (hP₁ : Preserves A B₁ f₁) (hP₂ : Preserves A B₂ f₂)
    (hAv₁ : Avoids F B₁) (hAv₂ : Avoids F B₂) :
    (∀ (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
      (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
      (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
      ∃ (c : ℕ) (D : Hypertournament (n + 3) (Fin c)) (oD : LinearOrder (Fin c))
        (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
        Avoids F D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
        (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
        (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
        (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
        (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) ∧
    (∃ (c : ℕ) (D : Hypertournament (n + 3) (Fin c))
      (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
      Avoids F D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
      (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
      (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) := by
  have hord_part : ∀ (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
      (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
      (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
      ∃ (c : ℕ) (D : Hypertournament (n + 3) (Fin c)) (oD : LinearOrder (Fin c))
        (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
        Avoids F D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
        (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
        (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
        (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
        (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y) := by
    intro oA o₁ o₂ ho₁ ho₂
    classical
    obtain ⟨c, oD, g₁, g₂, hg₁m, hg₂m, hcomm, hstrong⟩ := ordered_amalgam f₁ f₂ oA o₁ o₂ ho₁ ho₂
    let lt : Fin c → Fin c → Prop := fun x y =>
      (∃ x₁ y₁, g₁ x₁ = x ∧ g₁ y₁ = y ∧ o₁.lt x₁ y₁) ∨
      (∃ x₂ y₂, g₂ x₂ = x ∧ g₂ y₂ = y ∧ o₂.lt x₂ y₂)
    let ord : Fin c → Fin c → Prop := fun x y => x ≠ y ∧ (lt x y ∨ lt y x)
    have hlt_ext : ∀ x y, lt x y → oD.lt x y := by
      rintro x y (⟨x₁, y₁, rfl, rfl, h⟩ | ⟨x₂, y₂, rfl, rfl, h⟩)
      · exact hg₁m x₁ y₁ h
      · exact hg₂m x₂ y₂ h
    have hord_pair : ∀ x y : Fin c, ord x y ↔
        x ≠ y ∧ ((∃ x₁, g₁ x₁ = x) ∧ (∃ y₁, g₁ y₁ = y) ∨
                 (∃ x₂, g₂ x₂ = x) ∧ (∃ y₂, g₂ y₂ = y)) := by
      intro x y; constructor
      · rintro ⟨hne, (⟨x₁, y₁, rfl, rfl, _⟩ | ⟨x₂, y₂, rfl, rfl, _⟩) |
                      (⟨y₁, x₁, rfl, rfl, _⟩ | ⟨y₂, x₂, rfl, rfl, _⟩)⟩
        · exact ⟨hne, Or.inl ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩⟩
        · exact ⟨hne, Or.inr ⟨⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩⟩
        · exact ⟨hne, Or.inl ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩⟩
        · exact ⟨hne, Or.inr ⟨⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩⟩
      · rintro ⟨hne, (⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩ | ⟨⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩)⟩
        · rcases lo_trichotomy o₁ x₁ y₁ with h | h | h
          · exact ⟨hne, Or.inl (Or.inl ⟨x₁, y₁, rfl, rfl, h⟩)⟩
          · exact absurd (congrArg g₁ h) hne
          · exact ⟨hne, Or.inr (Or.inl ⟨y₁, x₁, rfl, rfl, h⟩)⟩
        · rcases lo_trichotomy o₂ x₂ y₂ with h | h | h
          · exact ⟨hne, Or.inl (Or.inr ⟨x₂, y₂, rfl, rfl, h⟩)⟩
          · exact absurd (congrArg g₂ h) hne
          · exact ⟨hne, Or.inr (Or.inr ⟨y₂, x₂, rfl, rfl, h⟩)⟩
    have hclique : ∀ {m : ℕ} (hm : 2 ≤ m) (f : Fin m ↪ Fin c),
        (∀ i j, i ≠ j → ord (f i) (f j)) →
        (∀ i, ∃ x₁, g₁ x₁ = f i) ∨ (∀ i, ∃ x₂, g₂ x₂ = f i) := by
      intro m hm f hford
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hnot
      have h01 := (hord_pair (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)).mp
        (hford ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this))
      have hi_g2 : ∃ x₂, g₂ x₂ = f i := by
        by_cases hi0 : i = ⟨0, by omega⟩
        · have := (hord_pair (f i) (f ⟨1, by omega⟩)).mp
            (hford i ⟨1, by omega⟩ (by intro h; rw [hi0] at h; have := congrArg Fin.val h; simp at this))
          rcases this.2 with ⟨⟨x₁, hx₁⟩, _⟩ | ⟨h2, _⟩
          · exact absurd hx₁ (hi x₁)
          · exact h2
        · have := (hord_pair (f i) (f ⟨0, by omega⟩)).mp (hford i ⟨0, by omega⟩ hi0)
          rcases this.2 with ⟨⟨x₁, hx₁⟩, _⟩ | ⟨h2, _⟩
          · exact absurd hx₁ (hi x₁)
          · exact h2
      have hj_g1 : ∃ x₁, g₁ x₁ = f j := by
        by_cases hj0 : j = ⟨0, by omega⟩
        · have := (hord_pair (f j) (f ⟨1, by omega⟩)).mp
            (hford j ⟨1, by omega⟩ (by intro h; rw [hj0] at h; have := congrArg Fin.val h; simp at this))
          rcases this.2 with ⟨h1, _⟩ | ⟨⟨x₂, hx₂⟩, _⟩
          · exact h1
          · exact absurd hx₂ (hj x₂)
        · have := (hord_pair (f j) (f ⟨0, by omega⟩)).mp (hford j ⟨0, by omega⟩ hj0)
          rcases this.2 with ⟨h1, _⟩ | ⟨⟨x₂, hx₂⟩, _⟩
          · exact h1
          · exact absurd hx₂ (hj x₂)
      have hij : i ≠ j := fun h => by subst h; rcases hj_g1 with ⟨x₁, hx₁⟩; exact hi x₁ hx₁
      rcases ((hord_pair (f i) (f j)).mp (hford i j hij)).2 with ⟨⟨y₁, hy₁⟩, _⟩ | ⟨_, ⟨y₂, hy₂⟩⟩
      · exact hi y₁ hy₁
      · exact hj y₂ hy₂
    have hagree : ∀ (t₁ : Fin (n + 3) ↪ Fin b₁) (t₂ : Fin (n + 3) ↪ Fin b₂),
        t₁.trans g₁ = t₂.trans g₂ → B₁.orient t₁ = B₂.orient t₂ := by
      intro t₁ t₂ heq
      have hz : ∀ i : Fin (n + 3), ∃ z : Fin a, f₁ z = t₁ i ∧ f₂ z = t₂ i := fun i =>
        hstrong (t₁ i) (t₂ i) (congrArg (fun u => u i) heq)
      let tA_fn : Fin (n + 3) → Fin a := fun i => Classical.choose (hz i)
      have htA1 : ∀ i, f₁ (tA_fn i) = t₁ i := fun i => (Classical.choose_spec (hz i)).1
      have htA2 : ∀ i, f₂ (tA_fn i) = t₂ i := fun i => (Classical.choose_spec (hz i)).2
      let tA : Fin (n + 3) ↪ Fin a := ⟨tA_fn, fun i j h => by
        exact t₁.injective (by rw [← htA1 i, ← htA1 j, h])⟩
      have e1 : tA.trans f₁ = t₁ := Function.Embedding.ext htA1
      have e2 : tA.trans f₂ = t₂ := Function.Embedding.ext htA2
      rw [← e1, ← e2, hP₁ tA, hP₂ tA]
    let ω : (t : Fin (n + 3) ↪ Fin c) → (∀ i j, i ≠ j → ord (t i) (t j)) → ZMod 2 := fun t _ =>
      if h1 : ∀ i : Fin (n + 3), ∃ x₁, g₁ x₁ = t i then
        B₁.orient (pullEmb g₁ t h1)
      else if h2 : ∀ i : Fin (n + 3), ∃ x₂, g₂ x₂ = t i then
        B₂.orient (pullEmb g₂ t h2)
      else 0
    have hω_g1 : ∀ (t₁ : Fin (n + 3) ↪ Fin b₁) (ht : ∀ i j, i ≠ j → ord ((t₁.trans g₁) i) ((t₁.trans g₁) j)),
        ω (t₁.trans g₁) ht = B₁.orient t₁ := fun t₁ ht => by
      have h1 : ∀ i, ∃ x₁, g₁ x₁ = (t₁.trans g₁) i := fun i => ⟨t₁ i, rfl⟩
      dsimp only [ω]; rw [dif_pos h1]
      congr 1; apply Function.Embedding.ext; intro i
      exact g₁.injective (Classical.choose_spec (h1 i))
    have hω_g2 : ∀ (t₂ : Fin (n + 3) ↪ Fin b₂) (ht : ∀ i j, i ≠ j → ord ((t₂.trans g₂) i) ((t₂.trans g₂) j)),
        ω (t₂.trans g₂) ht = B₂.orient t₂ := fun t₂ ht => by
      by_cases h1 : ∀ i, ∃ x₁, g₁ x₁ = (t₂.trans g₂) i
      · dsimp only [ω]; rw [dif_pos h1]
        exact hagree (pullEmb g₁ (t₂.trans g₂) h1) t₂ (pullEmb_trans g₁ (t₂.trans g₂) h1)
      · have h2 : ∀ i, ∃ x₂, g₂ x₂ = (t₂.trans g₂) i := fun i => ⟨t₂ i, rfl⟩
        dsimp only [ω]; rw [dif_neg h1, dif_pos h2]
        congr 1; apply Function.Embedding.ext; intro i
        exact g₂.injective (Classical.choose_spec (h2 i))
    have hω_congr : ∀ {t₁ t₂ : Fin (n + 3) ↪ Fin c} (heq : t₁ = t₂)
        (h₁ : ∀ i j, i ≠ j → ord (t₁ i) (t₁ j)) (h₂ : ∀ i j, i ≠ j → ord (t₂ i) (t₂ j)),
        ω t₁ h₁ = ω t₂ h₂ := by
      intro t₁ t₂ heq h₁ h₂; subst heq; rfl
    have hω_alt : ∀ t ht (p : Equiv.Perm (Fin (n + 3))),
        ω (p.toEmbedding.trans t) (fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h))) =
          ω t ht + parity p := by
      intro t ht p
      rcases hclique (by omega : 2 ≤ n + 3) t ht with h1 | h2
      · let t₁ := pullEmb g₁ t h1
        have ht_eq : t₁.trans g₁ = t := pullEmb_trans g₁ t h1
        have hp_eq : (p.toEmbedding.trans t₁).trans g₁ = p.toEmbedding.trans t := by
          apply Function.Embedding.ext; intro i
          exact Classical.choose_spec (h1 (p i))
        have ht1_ord : ∀ i j, i ≠ j → ord ((t₁.trans g₁) i) ((t₁.trans g₁) j) := by
          intro i j hij; rw [ht_eq]; exact ht i j hij
        have htp_ord : ∀ i j, i ≠ j → ord (((p.toEmbedding.trans t₁).trans g₁) i) (((p.toEmbedding.trans t₁).trans g₁) j) := by
          intro i j hij; rw [hp_eq]; exact ht (p i) (p j) (fun h => hij (p.injective h))
        have h_t := (hω_congr ht_eq ht1_ord ht).symm.trans (hω_g1 t₁ ht1_ord)
        have h_p := (hω_congr hp_eq htp_ord (fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h)))).symm.trans
          (hω_g1 (p.toEmbedding.trans t₁) htp_ord)
        rw [h_p, h_t, B₁.alternate]
      · let t₂ := pullEmb g₂ t h2
        have ht_eq : t₂.trans g₂ = t := pullEmb_trans g₂ t h2
        have hp_eq : (p.toEmbedding.trans t₂).trans g₂ = p.toEmbedding.trans t := by
          apply Function.Embedding.ext; intro i
          exact Classical.choose_spec (h2 (p i))
        have ht2_ord : ∀ i j, i ≠ j → ord ((t₂.trans g₂) i) ((t₂.trans g₂) j) := by
          intro i j hij; rw [ht_eq]; exact ht i j hij
        have htp_ord : ∀ i j, i ≠ j → ord (((p.toEmbedding.trans t₂).trans g₂) i) (((p.toEmbedding.trans t₂).trans g₂) j) := by
          intro i j hij; rw [hp_eq]; exact ht (p i) (p j) (fun h => hij (p.injective h))
        have h_t := (hω_congr ht_eq ht2_ord ht).symm.trans (hω_g2 t₂ ht2_ord)
        have h_p := (hω_congr hp_eq htp_ord (fun i j hij => ht (p i) (p j) (fun h => hij (p.injective h)))).symm.trans
          (hω_g2 (p.toEmbedding.trans t₂) htp_ord)
        rw [h_p, h_t, B₂.alternate]
    have havoid : ∀ B ∈ F, ∀ (f : Fin B.1 ↪ Fin c) (hford : ∀ i j, i ≠ j → ord (f i) (f j)),
        ∃ t : Fin (n + 3) ↪ Fin B.1,
          ω (t.trans f) (fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h))) ≠
          B.2.orient t := by
      intro B hBF f hford
      have hB2 : 2 ≤ B.1 := by have := (hFpc B hBF).1; omega
      rcases hclique hB2 f hford with h1 | h2
      · let f' := pullEmb g₁ f h1
        have hf_eq : f'.trans g₁ = f := pullEmb_trans g₁ f h1
        have hnot : ¬ Preserves B.2 B₁ f' := fun hp => hAv₁ B hBF ⟨f', hp⟩
        unfold Preserves at hnot; push Not at hnot
        obtain ⟨t, ht⟩ := hnot
        refine ⟨t, ?_⟩
        have htf_eq : (t.trans f').trans g₁ = t.trans f := by
          apply Function.Embedding.ext; intro i; exact congrArg (fun u => u (t i)) hf_eq
        have ht1_ord : ∀ i j, i ≠ j → ord (((t.trans f').trans g₁) i) (((t.trans f').trans g₁) j) := by
          intro i j hij; rw [htf_eq]; exact hford (t i) (t j) (fun h => hij (t.injective h))
        have hval := (hω_congr htf_eq ht1_ord (fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h)))).symm.trans
          (hω_g1 (t.trans f') ht1_ord)
        rwa [hval]
      · let f' := pullEmb g₂ f h2
        have hf_eq : f'.trans g₂ = f := pullEmb_trans g₂ f h2
        have hnot : ¬ Preserves B.2 B₂ f' := fun hp => hAv₂ B hBF ⟨f', hp⟩
        unfold Preserves at hnot; push Not at hnot
        obtain ⟨t, ht⟩ := hnot
        refine ⟨t, ?_⟩
        have htf_eq : (t.trans f').trans g₂ = t.trans f := by
          apply Function.Embedding.ext; intro i; exact congrArg (fun u => u (t i)) hf_eq
        have ht2_ord : ∀ i j, i ≠ j → ord (((t.trans f').trans g₂) i) (((t.trans f').trans g₂) j) := by
          intro i j hij; rw [htf_eq]; exact hford (t i) (t j) (fun h => hij (t.injective h))
        have hval := (hω_congr htf_eq ht2_ord (fun i j hij => hford (t i) (t j) (fun h => hij (t.injective h)))).symm.trans
          (hω_g2 (t.trans f') ht2_ord)
        rwa [hval]
    obtain ⟨D, hDAv, hDext⟩ := prop_link_completion n c F hFpc lt ord oD hlt_ext (fun _ _ => Iff.rfl)
      ω hω_alt havoid
    refine ⟨c, D, oD, g₁, g₂, hDAv, ?_, ?_, hg₁m, hg₂m, hcomm, hstrong⟩
    · intro t
      have ht : ∀ i j, i ≠ j → ord ((t.trans g₁) i) ((t.trans g₁) j) := fun i j hij =>
        (hord_pair _ _).mpr ⟨fun h => hij ((t.trans g₁).injective h), Or.inl ⟨⟨t i, rfl⟩, ⟨t j, rfl⟩⟩⟩
      rw [hDext (t.trans g₁) ht, hω_g1 t ht]
    · intro t
      have ht : ∀ i j, i ≠ j → ord ((t.trans g₂) i) ((t.trans g₂) j) := fun i j hij =>
        (hord_pair _ _).mpr ⟨fun h => hij ((t.trans g₂).injective h), Or.inr ⟨⟨t i, rfl⟩, ⟨t j, rfl⟩⟩⟩
      rw [hDext (t.trans g₂) ht, hω_g2 t ht]
  refine ⟨hord_part, ?_⟩
  let oA : LinearOrder (Fin a) := inferInstance
  obtain ⟨c, D, _, g₁, g₂, hDAv, hP1, hP2, _, _, hcomm, hstrong⟩ :=
    hord_part oA (extendOrder oA f₁) (extendOrder oA f₂)
      (fun _ _ h => extendOrder_mono oA f₁ h) (fun _ _ h => extendOrder_mono oA f₂ h)
  exact ⟨c, D, g₁, g₂, hDAv, hP1, hP2, hcomm, hstrong⟩

end LinkCompletionAndSAP

section AlternatingSumsAndPotentialSAP

private def consEmb {k : ℕ} {V : Type} (v : V) (t : Fin k ↪ V) (hv : v ∉ Set.range t) :
    Fin (k + 1) ↪ V :=
  ⟨Fin.cases v t, fun a b hab => by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => exact absurd ⟨j, hab.symm⟩ hv
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd ⟨i, hab⟩ hv
      | succ j => exact congrArg Fin.succ (t.injective hab)⟩

private lemma consEmb_zero_succAbove {k : ℕ} {V : Type} (v : V) (t : Fin k ↪ V)
    (hv : v ∉ Set.range t) :
    (0 : Fin (k + 1)).succAboveEmb.trans (consEmb v t hv) = t := by
  apply Function.Embedding.ext; intro j
  change consEmb v t hv ((0 : Fin (k + 1)).succAbove j) = t j
  rw [Fin.succAbove_zero]
  rfl

private lemma consEmb_succ_succAbove {k : ℕ} {V : Type} (v : V) (t : Fin (k + 1) ↪ V)
    (hv : v ∉ Set.range t) (j : Fin (k + 1)) :
    j.succ.succAboveEmb.trans (consEmb v t hv) =
      consEmb v (j.succAboveEmb.trans t) (fun ⟨a, ha⟩ => hv ⟨j.succAbove a, ha⟩) := by
  apply Function.Embedding.ext; intro a
  refine Fin.cases ?_ ?_ a
  · simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by show 0 < j.val + 1; omega)]
    rfl
  · intro b
    simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
    rw [succAbove_succ_succ_eq]
    rfl

private lemma consEmb_liftPerm {k : ℕ} {V : Type} (v : V) (t : Fin k ↪ V)
    (hv : v ∉ Set.range t) (p : Equiv.Perm (Fin k)) :
    (liftPerm p).toEmbedding.trans (consEmb v t hv) =
      consEmb v (p.toEmbedding.trans t) (fun ⟨a, ha⟩ => hv ⟨p a, ha⟩) := by
  apply Function.Embedding.ext; intro a
  cases a using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma consEmb_moveToZero {k : ℕ} {V : Type} (t : Fin (k + 1) ↪ V) (j : Fin (k + 1)) :
    consEmb (t j) (j.succAboveEmb.trans t)
      (fun ⟨a, ha⟩ => Fin.succAbove_ne j a (t.injective ha)) =
    (moveToZero j).toEmbedding.trans t := by
  apply Function.Embedding.ext; intro a
  cases a using Fin.cases with
  | zero => rfl
  | succ i => rfl

private lemma coboundary_comp_emb {r : ℕ} {V W : Type} (f : (Fin r ↪ W) → ZMod 2)
    (g : V ↪ W) (t : Fin (r + 1) ↪ V) :
    coboundary f (t.trans g) = coboundary (fun u => f (u.trans g)) t := by
  unfold coboundary
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

private lemma coboundary_add {r : ℕ} {V : Type} (f g : (Fin r ↪ V) → ZMod 2) :
    coboundary (fun t => f t + g t) = fun t => coboundary f t + coboundary g t := by
  funext t; unfold coboundary; exact Finset.sum_add_distrib

private lemma succAbove_succAbove_swap {r : ℕ} (i : Fin (r + 2)) (j : Fin (r + 1)) (a : Fin r) :
    i.succAbove (j.succAbove a) =
      (if h : j.val < i.val then j.castSucc else j.succ).succAbove
      ((if h : j.val < i.val then i.pred (by intro e; rw [e] at h; exact absurd h (Nat.not_lt_zero _))
        else i.castPred (by intro e; have hv := congrArg Fin.val e; change i.val = r + 1 at hv; have := j.isLt; omega)).succAbove a) := by
  by_cases h : j.val < i.val
  · simp only [h, ↓reduceDIte]
    have hi0 : i ≠ 0 := by intro e; rw [e] at h; exact absurd h (Nat.not_lt_zero _)
    have h1 := succAbove_succAbove_eq_of_le j (i.pred hi0) a (by show j.val ≤ i.val - 1; omega)
    rw [Fin.succ_pred i hi0] at h1
    exact h1.symm
  · simp only [h, ↓reduceDIte]
    have hil : i ≠ Fin.last (r + 1) := by
      intro e; have hv := congrArg Fin.val e; change i.val = r + 1 at hv; have := j.isLt; omega
    have h1 := succAbove_succAbove_eq_of_le (i.castPred hil) j a (by show i.val ≤ j.val; omega)
    rw [Fin.castSucc_castPred i hil] at h1
    exact h1

private lemma coboundary_coboundary_eq_zero {r k : ℕ} (f : (Fin r ↪ Fin k) → ZMod 2) :
    coboundary (coboundary f) = 0 := by
  funext t
  unfold coboundary
  change ∑ i : Fin (r + 2), ∑ j : Fin (r + 1), f (j.succAboveEmb.trans (i.succAboveEmb.trans t)) = 0
  rw [← Fintype.sum_prod_type']
  let invFn : Fin (r + 2) × Fin (r + 1) → Fin (r + 2) × Fin (r + 1) := fun p =>
    if h : p.2.val < p.1.val then
      (p.2.castSucc, p.1.pred (by intro e; rw [e] at h; exact absurd h (Nat.not_lt_zero _)))
    else
      (p.2.succ, p.1.castPred (by intro e; have hv := congrArg Fin.val e; change p.1.val = r + 1 at hv; have := p.2.isLt; omega))
  refine Finset.sum_involution (fun p _ => invFn p) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ _
    have ht : (invFn (i, j)).2.succAboveEmb.trans ((invFn (i, j)).1.succAboveEmb.trans t) =
        j.succAboveEmb.trans (i.succAboveEmb.trans t) := by
      apply Function.Embedding.ext; intro a
      dsimp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply, invFn]
      by_cases h : j.val < i.val <;> simp only [h, ↓reduceDIte]
      · exact congrArg t (by simpa [h] using (succAbove_succAbove_swap i j a).symm)
      · exact congrArg t (by simpa [h] using (succAbove_succAbove_swap i j a).symm)
    rw [ht]
    exact zmod2_add_self _
  · intro ⟨i, j⟩ _ _ hfix
    have h1 := congrArg Prod.fst hfix
    dsimp only [invFn] at h1
    by_cases h : j.val < i.val <;> simp only [h, ↓reduceDIte] at h1
    · have := congrArg Fin.val h1; simp at this; omega
    · have := congrArg Fin.val h1; simp at this; omega
  · intro _ _; exact Finset.mem_univ _
  · intro ⟨i, j⟩ _
    dsimp only [invFn]
    by_cases h : j.val < i.val
    · have hi0 : i ≠ 0 := by intro e; rw [e] at h; exact absurd h (Nat.not_lt_zero _)
      have h' : ¬ (i.pred hi0).val < j.castSucc.val := by rw [Fin.val_pred, Fin.val_castSucc]; omega
      rw [dif_pos h, dif_neg h']
      exact Prod.ext (Fin.succ_pred i hi0) (Fin.castPred_castSucc)
    · have hil : i ≠ Fin.last (r + 1) := by
        intro e; have hv := congrArg Fin.val e; change i.val = r + 1 at hv; have := j.isLt; omega
      have h' : (i.castPred hil).val < j.succ.val := by rw [Fin.coe_castPred, Fin.val_succ]; omega
      rw [dif_neg h, dif_pos h']
      exact Prod.ext (Fin.castSucc_castPred i hil) (Fin.pred_succ j (h := Fin.succ_ne_zero j))

private lemma coboundary_isAlt {m k : ℕ} (φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2)
    (hφ : IsAlternating φ) : IsAlternating (coboundary φ) := by
  intro t p
  unfold coboundary
  have hterm : ∀ i : Fin (2 * m + 3),
      φ (i.succAboveEmb.trans (p.toEmbedding.trans t)) =
      φ ((p i).succAboveEmb.trans t) + parity p + (i.val : ZMod 2) + ((p i).val : ZMod 2) := by
    intro i
    have hcomp : i.succAboveEmb.trans (p.toEmbedding.trans t) =
        (omitPerm p i).toEmbedding.trans ((p i).succAboveEmb.trans t) := by
      apply Function.Embedding.ext; intro j; exact congrArg t (omitPerm_spec p i j).symm
    rw [hcomp, hφ, omitPerm_parity]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin (2 * m + 3), φ ((p i).succAboveEmb.trans t) =
      ∑ j : Fin (2 * m + 3), φ (j.succAboveEmb.trans t) :=
    Equiv.sum_comp p (fun j => φ (j.succAboveEmb.trans t))
  have hs2 : ∑ i : Fin (2 * m + 3), ((p i).val : ZMod 2) =
      ∑ j : Fin (2 * m + 3), (j.val : ZMod 2) :=
    Equiv.sum_comp p (fun j => (j.val : ZMod 2))
  have hconst : ∑ _i : Fin (2 * m + 3), parity p = parity p := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hodd : ((2 * m + 3 : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]
      exact ⟨m + 1, by omega⟩
    rw [hodd, one_mul]
  rw [hs1, hs2, hconst]
  have hadd : ∀ a b c : ZMod 2, a + b + c + c = a + b := by decide
  exact hadd _ _ _

private lemma coboundary_isSym {r k : ℕ} (s : (Fin r ↪ Fin k) → ZMod 2)
    (hs : IsSymmetric s) : IsSymmetric (coboundary s) := by
  intro t p
  unfold coboundary
  have hterm : ∀ i : Fin (r + 1),
      s (i.succAboveEmb.trans (p.toEmbedding.trans t)) = s ((p i).succAboveEmb.trans t) := by
    intro i
    have hcomp : i.succAboveEmb.trans (p.toEmbedding.trans t) =
        (omitPerm p i).toEmbedding.trans ((p i).succAboveEmb.trans t) := by
      apply Function.Embedding.ext; intro j; exact congrArg t (omitPerm_spec p i j).symm
    rw [hcomp, hs]
  simp_rw [hterm]
  exact Equiv.sum_comp p (fun j => s (j.succAboveEmb.trans t))

private lemma even_has_potential {m k : ℕ} (A : Hypertournament (2 * m + 3) (Fin k))
    (hA : IsEven A) :
    ∃ φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2, IsAlternating φ ∧ coboundary φ = A.orient := by
  cases k with
  | zero =>
    refine ⟨fun _ => 0, fun t => (t 0).elim0, funext fun t => (t 0).elim0⟩
  | succ k' =>
    classical
    let v : Fin (k' + 1) := 0
    let φ : (Fin (2 * m + 2) ↪ Fin (k' + 1)) → ZMod 2 :=
      extAlt inferInstance fun t _ =>
        if h : v ∈ Set.range t then 0 else A.orient (consEmb v t h)
    refine ⟨φ, extAlt_isAlt _ _, ?_⟩
    refine alt_eq_of_eq_on_inc inferInstance (coboundary φ) A.orient
      (coboundary_isAlt φ (extAlt_isAlt _ _)) A.alternate ?_
    intro t ht
    unfold coboundary
    by_cases hvt : v ∈ Set.range t
    · obtain ⟨j₀, hj₀⟩ := hvt
      have hj0 : j₀ = 0 := by
        by_contra hne
        have hpos : (0 : Fin (2 * m + 3)) < j₀ := by
          have : j₀.val ≠ 0 := fun h => hne (Fin.ext h); change 0 < j₀.val; omega
        have hlt := ht 0 j₀ hpos
        rw [hj₀] at hlt
        exact absurd hlt (by exact not_lt_of_ge (Fin.zero_le _))
      subst hj0
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin (2 * m + 2), φ (i.succ.succAboveEmb.trans t) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hinc : ∀ a b : Fin (2 * m + 2), a < b →
            (i.succ.succAboveEmb.trans t) a < (i.succ.succAboveEmb.trans t) b :=
          fun a b hab => ht _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
        have hmem : v ∈ Set.range (i.succ.succAboveEmb.trans t) :=
          ⟨0, by
            simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
            rw [Fin.succAbove_of_castSucc_lt _ _ (by show 0 < _; simp)]
            exact hj₀⟩
        simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc, hmem, ↓reduceDIte]
      rw [htail, add_zero]
      have hinc0 : ∀ a b : Fin (2 * m + 2), a < b →
          ((0 : Fin (2 * m + 3)).succAboveEmb.trans t) a < ((0 : Fin (2 * m + 3)).succAboveEmb.trans t) b :=
        fun a b hab => ht _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
      have hnot0 : v ∉ Set.range ((0 : Fin (2 * m + 3)).succAboveEmb.trans t) := fun ⟨a, ha⟩ =>
        Fin.succAbove_ne 0 a (t.injective (ha.trans hj₀.symm))
      simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc0, hnot0, ↓reduceDIte]
      congr 1; apply Function.Embedding.ext; intro a
      cases a using Fin.cases with
      | zero => exact hj₀.symm
      | succ b =>
        change t ((0 : Fin (2 * m + 3)).succAbove b) = t b.succ
        rw [Fin.succAbove_zero]
    · let u := consEmb v t hvt
      have hev := hA u
      rw [Fin.sum_univ_succ] at hev
      have h0 : u |> fun w => A.orient ((0 : Fin (2 * m + 4)).succAboveEmb.trans w) = A.orient t := by
        dsimp only; rw [consEmb_zero_succAbove]
      change A.orient ((0 : Fin (2 * m + 4)).succAboveEmb.trans u) +
        ∑ i : Fin (2 * m + 3), A.orient (i.succ.succAboveEmb.trans u) = 0 at hev
      rw [consEmb_zero_succAbove] at hev
      have hterms : ∀ i : Fin (2 * m + 3),
          A.orient (i.succ.succAboveEmb.trans u) = φ (i.succAboveEmb.trans t) := by
        intro i
        have hinc : ∀ a b : Fin (2 * m + 2), a < b →
            (i.succAboveEmb.trans t) a < (i.succAboveEmb.trans t) b :=
          fun a b hab => ht _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
        have hnoti : v ∉ Set.range (i.succAboveEmb.trans t) := fun ⟨a, ha⟩ =>
          hvt ⟨i.succAbove a, ha⟩
        simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc, hnoti, ↓reduceDIte]
        rw [consEmb_succ_succAbove]
      simp_rw [hterms] at hev
      have : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      exact this _ _ hev

private lemma potential_diff_coboundary {m k : ℕ}
    (φ ψ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2)
    (hφ : IsAlternating φ) (hψ : IsAlternating ψ) (hcob : coboundary φ = coboundary ψ) :
    ∃ s : (Fin (2 * m + 1) ↪ Fin k) → ZMod 2,
      IsSymmetric s ∧ ∀ t, ψ t = φ t + coboundary s t := by
  cases k with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => rfl, fun t => (t 0).elim0⟩
  | succ k' =>
    classical
    let η : (Fin (2 * m + 2) ↪ Fin (k' + 1)) → ZMod 2 := fun t => ψ t + φ t
    have hη_sym : IsSymmetric η := fun t p => by
      dsimp only [η]; rw [hψ, hφ]
      have : ∀ a b c : ZMod 2, a + c + (b + c) = a + b := by decide
      exact this _ _ _
    have hη_cob : coboundary η = 0 := by
      dsimp only [η]; rw [coboundary_add, hcob]
      funext t; exact zmod2_add_self _
    let v : Fin (k' + 1) := 0
    let s : (Fin (2 * m + 1) ↪ Fin (k' + 1)) → ZMod 2 := fun t =>
      if h : v ∈ Set.range t then 0 else η (consEmb v t h)
    have hs_sym : IsSymmetric s := fun t p => by
      have hmem : v ∈ Set.range (p.toEmbedding.trans t) ↔ v ∈ Set.range t :=
        ⟨fun ⟨a, ha⟩ => ⟨p a, ha⟩, fun ⟨a, ha⟩ => ⟨p⁻¹ a, by simp [ha]⟩⟩
      by_cases h : v ∈ Set.range t
      · simp only [s, h, hmem.mpr h, ↓reduceDIte]
      · have h' : v ∉ Set.range (p.toEmbedding.trans t) := fun hm => h (hmem.mp hm)
        simp only [s, h, h', ↓reduceDIte]
        rw [← consEmb_liftPerm v t h p, hη_sym]
    refine ⟨s, hs_sym, fun t => ?_⟩
    have hc : coboundary s t = η t := by
      unfold coboundary
      by_cases hvt : v ∈ Set.range t
      · obtain ⟨j₀, hj₀⟩ := hvt
        have hzero : ∀ i : Fin (2 * m + 2), i ≠ j₀ → s (i.succAboveEmb.trans t) = 0 := by
          intro i hi
          obtain ⟨a, ha⟩ := exists_succAbove_of_ne (x := i) (y := j₀) hi.symm
          have hmem : v ∈ Set.range (i.succAboveEmb.trans t) := ⟨a, by
            simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply, ha, hj₀]⟩
          exact dif_pos hmem
        rw [Finset.sum_eq_single j₀ (fun i _ hi => hzero i hi) (fun h => absurd (Finset.mem_univ _) h)]
        have hnot : v ∉ Set.range (j₀.succAboveEmb.trans t) := fun ⟨a, ha⟩ =>
          Fin.succAbove_ne j₀ a (t.injective (ha.trans hj₀.symm))
        simp only [s, hnot, ↓reduceDIte]
        have hmove := consEmb_moveToZero t j₀
        have heq_v : consEmb v (j₀.succAboveEmb.trans t) hnot =
            (moveToZero j₀).toEmbedding.trans t := by
          apply Function.Embedding.ext; intro a
          cases a using Fin.cases with
          | zero => exact hj₀.symm
          | succ i => rfl
        rw [heq_v, hη_sym]
      · have heq0 := congrFun hη_cob (consEmb v t hvt)
        unfold coboundary at heq0
        change ∑ i : Fin (2 * m + 3), η (i.succAboveEmb.trans (consEmb v t hvt)) = 0 at heq0
        rw [Fin.sum_univ_succ, consEmb_zero_succAbove] at heq0
        have hterms : ∀ i : Fin (2 * m + 2),
            η (i.succ.succAboveEmb.trans (consEmb v t hvt)) = s (i.succAboveEmb.trans t) := by
          intro i
          have hnot : v ∉ Set.range (i.succAboveEmb.trans t) := fun ⟨a, ha⟩ =>
            hvt ⟨i.succAbove a, ha⟩
          simp only [s, hnot, ↓reduceDIte, consEmb_succ_succAbove]
        simp_rw [hterms] at heq0
        have : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact this _ _ heq0
    rw [hc]; dsimp only [η]
    have : ∀ a b : ZMod 2, b + (a + b) = a := by decide
    exact (this _ _).symm

/-- Lemma 4.1 (`lem:alternating-sums`) and coboundary properties. -/
private lemma lem_alternating_sums (m k : ℕ) :
    (∀ (r : ℕ) (f : (Fin r ↪ Fin k) → ZMod 2), coboundary (coboundary f) = 0) ∧
    (∀ φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
      IsAlternating φ →
      IsAlternating (coboundary φ) ∧ coboundary (coboundary φ) = 0) ∧
    (∀ A : Hypertournament (2 * m + 3) (Fin k), IsEven A →
      ∃ φ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
        IsAlternating φ ∧ coboundary φ = A.orient) ∧
    (∀ φ ψ : (Fin (2 * m + 2) ↪ Fin k) → ZMod 2,
      IsAlternating φ → IsAlternating ψ → coboundary φ = coboundary ψ →
      ∃ s : (Fin (2 * m + 1) ↪ Fin k) → ZMod 2,
        IsSymmetric s ∧ ∀ t, ψ t = φ t + coboundary s t) :=
  ⟨fun _ f => coboundary_coboundary_eq_zero f,
   fun φ hφ => ⟨coboundary_isAlt φ hφ, coboundary_coboundary_eq_zero φ⟩,
   fun A hA => even_has_potential A hA,
   fun φ ψ hφ hψ hc => potential_diff_coboundary φ ψ hφ hψ hc⟩

/-- Proposition 4.2 (`prop:potential-SAP`). -/
private lemma prop_potential_SAP (m a b₁ b₂ : ℕ)
    (A : Hypertournament (2 * m + 3) (Fin a))
    (B₁ : Hypertournament (2 * m + 3) (Fin b₁))
    (B₂ : Hypertournament (2 * m + 3) (Fin b₂))
    (f₁ : Fin a ↪ Fin b₁) (f₂ : Fin a ↪ Fin b₂)
    (hEA : IsEven A) (hEB₁ : IsEven B₁) (hEB₂ : IsEven B₂)
    (hP₁ : Preserves A B₁ f₁) (hP₂ : Preserves A B₂ f₂) :
    (∀ (φ₁ : (Fin (2 * m + 2) ↪ Fin b₁) → ZMod 2)
       (φ₂ : (Fin (2 * m + 2) ↪ Fin b₂) → ZMod 2)
       (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
      IsAlternating φ₁ → IsAlternating φ₂ →
      coboundary φ₁ = B₁.orient → coboundary φ₂ = B₂.orient →
      (∀ t : Fin (2 * m + 2) ↪ Fin a, φ₁ (t.trans f₁) = φ₂ (t.trans f₂)) →
      (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
      (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
      ∃ (c : ℕ) (φ : (Fin (2 * m + 2) ↪ Fin c) → ZMod 2)
        (oD : LinearOrder (Fin c))
        (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
        IsAlternating φ ∧
        (∀ t : Fin (2 * m + 2) ↪ Fin b₁, φ (t.trans g₁) = φ₁ t) ∧
        (∀ t : Fin (2 * m + 2) ↪ Fin b₂, φ (t.trans g₂) = φ₂ t) ∧
        (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
        (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
        (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
        (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) ∧
    (∃ (c : ℕ) (D : Hypertournament (2 * m + 3) (Fin c))
      (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
      IsEven D ∧ Preserves B₁ D g₁ ∧ Preserves B₂ D g₂ ∧
      (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
      (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y)) := by
  have _ := hEA
  have hord_part :
      ∀ (φ₁ : (Fin (2 * m + 2) ↪ Fin b₁) → ZMod 2)
        (φ₂ : (Fin (2 * m + 2) ↪ Fin b₂) → ZMod 2)
        (oA : LinearOrder (Fin a)) (o₁ : LinearOrder (Fin b₁)) (o₂ : LinearOrder (Fin b₂)),
        IsAlternating φ₁ → IsAlternating φ₂ →
        coboundary φ₁ = B₁.orient → coboundary φ₂ = B₂.orient →
        (∀ t : Fin (2 * m + 2) ↪ Fin a, φ₁ (t.trans f₁) = φ₂ (t.trans f₂)) →
        (∀ x y, oA.lt x y → o₁.lt (f₁ x) (f₁ y)) →
        (∀ x y, oA.lt x y → o₂.lt (f₂ x) (f₂ y)) →
        ∃ (c : ℕ) (φ : (Fin (2 * m + 2) ↪ Fin c) → ZMod 2)
          (oD : LinearOrder (Fin c))
          (g₁ : Fin b₁ ↪ Fin c) (g₂ : Fin b₂ ↪ Fin c),
          IsAlternating φ ∧
          (∀ t : Fin (2 * m + 2) ↪ Fin b₁, φ (t.trans g₁) = φ₁ t) ∧
          (∀ t : Fin (2 * m + 2) ↪ Fin b₂, φ (t.trans g₂) = φ₂ t) ∧
          (∀ x y, o₁.lt x y → oD.lt (g₁ x) (g₁ y)) ∧
          (∀ x y, o₂.lt x y → oD.lt (g₂ x) (g₂ y)) ∧
          (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧
          (∀ x y, g₁ x = g₂ y → ∃ z, f₁ z = x ∧ f₂ z = y) := by
    intro φ₁ φ₂ oA o₁ o₂ hφ₁ hφ₂ _ _ hagree ho₁ ho₂
    classical
    obtain ⟨c, oD, g₁, g₂, hg₁m, hg₂m, hcomm, hstrong⟩ := ordered_amalgam f₁ f₂ oA o₁ o₂ ho₁ ho₂
    let φ : (Fin (2 * m + 2) ↪ Fin c) → ZMod 2 :=
      extAlt oD fun t _ =>
        if h1 : ∀ i : Fin (2 * m + 2), ∃ x₁, g₁ x₁ = t i then
          φ₁ (pullEmb g₁ t h1)
        else if h2 : ∀ i : Fin (2 * m + 2), ∃ x₂, g₂ x₂ = t i then
          φ₂ (pullEmb g₂ t h2)
        else 0
    have hφ_alt : IsAlternating φ := extAlt_isAlt _ _
    refine ⟨c, φ, oD, g₁, g₂, hφ_alt, ?_, ?_, hg₁m, hg₂m, hcomm, hstrong⟩
    · have hfn : (fun t : Fin (2 * m + 2) ↪ Fin b₁ => φ (t.trans g₁)) = φ₁ := by
        refine alt_eq_of_eq_on_inc o₁ _ φ₁ (fun t p => hφ_alt (t.trans g₁) p) hφ₁ ?_
        intro t ht
        have hinc : ∀ i j, i < j → oD.lt ((t.trans g₁) i) ((t.trans g₁) j) :=
          fun i j hij => hg₁m _ _ (ht i j hij)
        have h1 : ∀ i, ∃ x₁, g₁ x₁ = (t.trans g₁) i := fun i => ⟨t i, rfl⟩
        simp only [φ, extAlt_eq_of_mono oD _ _ hinc]
        rw [dif_pos h1]
        congr 1; apply Function.Embedding.ext; intro i
        exact g₁.injective (Classical.choose_spec (h1 i))
      exact congrFun hfn
    · have hfn : (fun t : Fin (2 * m + 2) ↪ Fin b₂ => φ (t.trans g₂)) = φ₂ := by
        refine alt_eq_of_eq_on_inc o₂ _ φ₂ (fun t p => hφ_alt (t.trans g₂) p) hφ₂ ?_
        intro t ht
        have hinc : ∀ i j, i < j → oD.lt ((t.trans g₂) i) ((t.trans g₂) j) :=
          fun i j hij => hg₂m _ _ (ht i j hij)
        simp only [φ, extAlt_eq_of_mono oD _ _ hinc]
        by_cases h1 : ∀ i, ∃ x₁, g₁ x₁ = (t.trans g₂) i
        · rw [dif_pos h1]
          have hz : ∀ i, ∃ z : Fin a, f₁ z = Classical.choose (h1 i) ∧ f₂ z = t i := fun i =>
            hstrong _ _ (Classical.choose_spec (h1 i))
          let tA : Fin (2 * m + 2) ↪ Fin a := ⟨fun i => Classical.choose (hz i), fun i j h =>
            t.injective (by
              dsimp only at h
              rw [← (Classical.choose_spec (hz i)).2, ← (Classical.choose_spec (hz j)).2, h])⟩
          have e1 : tA.trans f₁ = pullEmb g₁ (t.trans g₂) h1 :=
            Function.Embedding.ext fun i => (Classical.choose_spec (hz i)).1
          have e2 : tA.trans f₂ = t :=
            Function.Embedding.ext fun i => (Classical.choose_spec (hz i)).2
          rw [← e1, ← e2, hagree tA]
        · have h2 : ∀ i, ∃ x₂, g₂ x₂ = (t.trans g₂) i := fun i => ⟨t i, rfl⟩
          rw [dif_neg h1, dif_pos h2]
          congr 1; apply Function.Embedding.ext; intro i
          exact g₂.injective (Classical.choose_spec (h2 i))
      exact congrFun hfn
  refine ⟨hord_part, ?_⟩
  classical
  obtain ⟨φ₁, hφ₁, hcb₁⟩ := even_has_potential B₁ hEB₁
  obtain ⟨φ₂', hφ₂', hcb₂'⟩ := even_has_potential B₂ hEB₂
  let ψ₁ : (Fin (2 * m + 2) ↪ Fin a) → ZMod 2 := fun t => φ₁ (t.trans f₁)
  let ψ₂ : (Fin (2 * m + 2) ↪ Fin a) → ZMod 2 := fun t => φ₂' (t.trans f₂)
  have hψ₁ : IsAlternating ψ₁ := fun t p => hφ₁ (t.trans f₁) p
  have hψ₂ : IsAlternating ψ₂ := fun t p => hφ₂' (t.trans f₂) p
  have hcob_eq : coboundary ψ₂ = coboundary ψ₁ := by
    funext t
    rw [← coboundary_comp_emb φ₂' f₂ t, ← coboundary_comp_emb φ₁ f₁ t, hcb₂', hcb₁, hP₂ t, hP₁ t]
  obtain ⟨sA, hsA, hsA_eq⟩ := potential_diff_coboundary ψ₂ ψ₁ hψ₂ hψ₁ hcob_eq
  let s₂ : (Fin (2 * m + 1) ↪ Fin b₂) → ZMod 2 := fun t =>
    if h : ∀ i : Fin (2 * m + 1), ∃ z : Fin a, f₂ z = t i then
      sA (pullEmb f₂ t h)
    else 0
  have hs₂_sym : IsSymmetric s₂ := fun t p => by
    have hiff : (∀ i, ∃ z, f₂ z = (p.toEmbedding.trans t) i) ↔ (∀ i, ∃ z, f₂ z = t i) :=
      ⟨fun h i => by simpa using h (p⁻¹ i), fun h i => h (p i)⟩
    by_cases h : ∀ i, ∃ z, f₂ z = t i
    · have h' := hiff.mpr h
      dsimp only [s₂]; rw [dif_pos h', dif_pos h]
      have heq : pullEmb f₂ (p.toEmbedding.trans t) h' =
          p.toEmbedding.trans (pullEmb f₂ t h) :=
        Function.Embedding.ext fun i => f₂.injective
          ((Classical.choose_spec (h' i)).trans (Classical.choose_spec (h (p i))).symm)
      rw [heq, hsA]
    · have h' : ¬ ∀ i, ∃ z, f₂ z = (p.toEmbedding.trans t) i := fun hm => h (hiff.mp hm)
      dsimp only [s₂]; rw [dif_neg h', dif_neg h]
  let φ₂ : (Fin (2 * m + 2) ↪ Fin b₂) → ZMod 2 := fun t => φ₂' t + coboundary s₂ t
  have hφ₂ : IsAlternating φ₂ := fun t p => by
    dsimp only [φ₂]; rw [hφ₂', coboundary_isSym s₂ hs₂_sym]; ring
  have hcb₂ : coboundary φ₂ = B₂.orient := by
    dsimp only [φ₂]; rw [coboundary_add, hcb₂', coboundary_coboundary_eq_zero]
    funext t; simp
  have hagree : ∀ t : Fin (2 * m + 2) ↪ Fin a, φ₁ (t.trans f₁) = φ₂ (t.trans f₂) := by
    intro t
    dsimp only [φ₂]
    rw [coboundary_comp_emb s₂ f₂ t]
    have hs_eq : (fun u : Fin (2 * m + 1) ↪ Fin a => s₂ (u.trans f₂)) = sA := by
      funext u
      have hu : ∀ i, ∃ z, f₂ z = (u.trans f₂) i := fun i => ⟨u i, rfl⟩
      dsimp only [s₂]; rw [dif_pos hu]
      congr 1; apply Function.Embedding.ext; intro i
      exact f₂.injective (Classical.choose_spec (hu i))
    rw [hs_eq]
    exact hsA_eq t
  let oA : LinearOrder (Fin a) := inferInstance
  obtain ⟨c, φ, _, g₁, g₂, hφ, hφ_g1, hφ_g2, _, _, hcomm, hstrong⟩ :=
    hord_part φ₁ φ₂ oA (extendOrder oA f₁) (extendOrder oA f₂) hφ₁ hφ₂ hcb₁ hcb₂ hagree
      (fun _ _ h => extendOrder_mono oA f₁ h) (fun _ _ h => extendOrder_mono oA f₂ h)
  let D : Hypertournament (2 * m + 3) (Fin c) := ⟨coboundary φ, coboundary_isAlt φ hφ⟩
  refine ⟨c, D, g₁, g₂, ?_, ?_, ?_, hcomm, hstrong⟩
  · intro t
    exact congrFun (coboundary_coboundary_eq_zero φ) t
  · intro t
    change coboundary φ (t.trans g₁) = B₁.orient t
    rw [coboundary_comp_emb φ g₁ t, show (fun u => φ (u.trans g₁)) = φ₁ from funext hφ_g1, hcb₁]
  · intro t
    change coboundary φ (t.trans g₂) = B₂.orient t
    rw [coboundary_comp_emb φ g₂ t, show (fun u => φ (u.trans g₂)) = φ₂ from funext hφ_g2, hcb₂]

end AlternatingSumsAndPotentialSAP

section EPPATransferAndCyclic

private def unsuccEmb {r k : ℕ} (t : Fin r ↪ Fin (k + 1)) (h0 : ∀ i, t i ≠ 0) :
    Fin r ↪ Fin k :=
  ⟨fun i => (t i).pred (h0 i), fun i j h => by
    have := congrArg Fin.succ h
    rw [Fin.succ_pred, Fin.succ_pred] at this
    exact t.injective this⟩

private def succEmb {r k : ℕ} (t : Fin r ↪ Fin k) : Fin r ↪ Fin (k + 1) :=
  t.trans (Fin.succEmb k)

private lemma unsucc_succEmb {r k : ℕ} (t : Fin r ↪ Fin k) :
    unsuccEmb (succEmb t) (fun i => Fin.succ_ne_zero (t i)) = t := by
  apply Function.Embedding.ext; intro i; simp [unsuccEmb, succEmb]

/-- Cone over an even-arity hypertournament `A` on `Fin k` yielding an even `(2m+3)`-hypertournament
on `Fin (k + 1)` with apex `0`. -/
private noncomputable def coneHT {m k : ℕ} (A : Hypertournament (2 * m + 2) (Fin k)) :
    Hypertournament (2 * m + 3) (Fin (k + 1)) := by
  classical
  let φ : (Fin (2 * m + 2) ↪ Fin (k + 1)) → ZMod 2 :=
    extAlt inferInstance fun t _ =>
      if h : (0 : Fin (k + 1)) ∈ Set.range t then 0
      else A.orient (unsuccEmb t (fun i hi => h ⟨i, hi⟩))
  exact ⟨coboundary φ, coboundary_isAlt φ (extAlt_isAlt _ _)⟩

private lemma coneHT_orient_eq {m k : ℕ} (A : Hypertournament (2 * m + 2) (Fin k))
    (t : Fin (2 * m + 3) ↪ Fin (k + 1)) :
    (coneHT A).orient t =
      if h : ∃ j : Fin (2 * m + 3), t j = 0 then
        let j := Classical.choose h
        A.orient (unsuccEmb (j.succAboveEmb.trans t)
          (fun i hi => Fin.succAbove_ne j i (t.injective (hi.trans (Classical.choose_spec h).symm)))) +
          (j.val : ZMod 2)
      else
        coboundary A.orient (unsuccEmb t (fun i hi => h ⟨i, hi⟩)) := by
  classical
  let rhs : (Fin (2 * m + 3) ↪ Fin (k + 1)) → ZMod 2 := fun t =>
    if h : ∃ j : Fin (2 * m + 3), t j = 0 then
      let j := Classical.choose h
      A.orient (unsuccEmb (j.succAboveEmb.trans t)
        (fun i hi => Fin.succAbove_ne j i (t.injective (hi.trans (Classical.choose_spec h).symm)))) +
        (j.val : ZMod 2)
    else
      coboundary A.orient (unsuccEmb t (fun i hi => h ⟨i, hi⟩))
  have hrhs_alt : IsAlternating rhs := by
    intro t p
    by_cases h : ∃ j : Fin (2 * m + 3), t j = 0
    · have h' : ∃ j : Fin (2 * m + 3), (p.toEmbedding.trans t) j = 0 :=
        ⟨p⁻¹ (Classical.choose h), by simp [Classical.choose_spec h]⟩
      dsimp only [rhs]
      simp only [h, h', ↓reduceDIte]
      have hj : Classical.choose h' = p⁻¹ (Classical.choose h) := by
        have e1 := Classical.choose_spec h'
        have e2 := Classical.choose_spec h
        have := t.injective (e1.trans e2.symm)
        exact (p.symm_apply_eq.mpr this.symm).symm
      have heq_emb : unsuccEmb ((Classical.choose h').succAboveEmb.trans (p.toEmbedding.trans t))
          (fun i hi => Fin.succAbove_ne _ i ((p.toEmbedding.trans t).injective
            (hi.trans (Classical.choose_spec h').symm))) =
          (omitPerm p (Classical.choose h')).toEmbedding.trans
            (unsuccEmb ((Classical.choose h).succAboveEmb.trans t)
              (fun i hi => Fin.succAbove_ne _ i (t.injective
                (hi.trans (Classical.choose_spec h).symm)))) := by
        apply Function.Embedding.ext; intro a
        apply Fin.succ_injective
        simp only [unsuccEmb, Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Fin.succAboveEmb_apply, Fin.succ_pred]
        have hs := omitPerm_spec p (Classical.choose h') a
        have hpj : p (Classical.choose h') = Classical.choose h := by rw [hj]; exact perm_apply_inv_self p _
        rw [hpj] at hs
        exact congrArg t hs.symm
      rw [heq_emb, A.alternate, omitPerm_parity]
      have hpj : p (Classical.choose h') = Classical.choose h := by rw [hj]; exact perm_apply_inv_self p _
      rw [hpj]
      have : ∀ x y z w : ZMod 2, x + (y + z + w) + z = x + w + y := by decide
      exact this _ _ _ _
    · have h' : ¬ ∃ j : Fin (2 * m + 3), (p.toEmbedding.trans t) j = 0 := fun ⟨j, hj⟩ => h ⟨p j, hj⟩
      dsimp only [rhs]
      simp only [h, h', ↓reduceDIte]
      have heq : unsuccEmb (p.toEmbedding.trans t) (fun i hi => h' ⟨i, hi⟩) =
          p.toEmbedding.trans (unsuccEmb t (fun i hi => h ⟨i, hi⟩)) := by
        ext i; rfl
      rw [heq]
      exact coboundary_isAlt A.orient A.alternate _ p
  have heq := alt_eq_of_eq_on_inc (inferInstance : LinearOrder (Fin (k + 1)))
    (coneHT A).orient rhs (coneHT A).alternate hrhs_alt (by
      intro s hs
      classical
      let φ : (Fin (2 * m + 2) ↪ Fin (k + 1)) → ZMod 2 :=
        extAlt inferInstance fun u _ =>
          if hu : (0 : Fin (k + 1)) ∈ Set.range u then 0
          else A.orient (unsuccEmb u (fun i hi => hu ⟨i, hi⟩))
      change coboundary φ s = rhs s
      unfold coboundary
      by_cases h0 : ∃ j : Fin (2 * m + 3), s j = 0
      · have ⟨j₀, hj₀⟩ := h0
        have hj0_eq : j₀ = 0 := by
          by_contra hne
          have hpos : (0 : Fin (2 * m + 3)) < j₀ := by
            have : j₀.val ≠ 0 := fun h => hne (Fin.ext h); change 0 < j₀.val; omega
          have hlt := hs 0 j₀ hpos; rw [hj₀] at hlt
          exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
        subst hj0_eq
        have hch : Classical.choose h0 = 0 :=
          s.injective ((Classical.choose_spec h0).trans hj₀.symm)
        dsimp only [rhs]; rw [dif_pos h0]
        simp only [hch, Fin.val_zero, Nat.cast_zero, add_zero]
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin (2 * m + 2), φ (i.succ.succAboveEmb.trans s) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hinc : ∀ a b : Fin (2 * m + 2), a < b →
              (i.succ.succAboveEmb.trans s) a < (i.succ.succAboveEmb.trans s) b :=
            fun a b hab => hs _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
          have hmem : (0 : Fin (k + 1)) ∈ Set.range (i.succ.succAboveEmb.trans s) :=
            ⟨0, by
              simp only [Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
              rw [Fin.succAbove_of_castSucc_lt _ _ (by show 0 < _; simp)]
              exact hj₀⟩
          simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc, hmem, ↓reduceDIte]
        rw [htail, add_zero]
        have hinc0 : ∀ a b : Fin (2 * m + 2), a < b →
            ((0 : Fin (2 * m + 3)).succAboveEmb.trans s) a <
            ((0 : Fin (2 * m + 3)).succAboveEmb.trans s) b :=
          fun a b hab => hs _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
        have hnot0 : (0 : Fin (k + 1)) ∉ Set.range ((0 : Fin (2 * m + 3)).succAboveEmb.trans s) :=
          fun ⟨a, ha⟩ => Fin.succAbove_ne 0 a (s.injective (ha.trans hj₀.symm))
        simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc0, hnot0, ↓reduceDIte]
      · dsimp only [rhs]
        rw [dif_neg h0]
        unfold coboundary
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinc : ∀ a b : Fin (2 * m + 2), a < b →
            (i.succAboveEmb.trans s) a < (i.succAboveEmb.trans s) b :=
          fun a b hab => hs _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
        have hnoti : (0 : Fin (k + 1)) ∉ Set.range (i.succAboveEmb.trans s) :=
          fun ⟨a, ha⟩ => h0 ⟨i.succAbove a, ha⟩
        simp only [φ, extAlt_eq_of_mono inferInstance _ _ hinc, hnoti, ↓reduceDIte]
        congr 1)
  exact congrFun heq t

private lemma coneHT_isEven {m k : ℕ} (A : Hypertournament (2 * m + 2) (Fin k)) :
    IsEven (coneHT A) := by
  intro t
  exact congrFun (coboundary_coboundary_eq_zero _) t

private lemma coneHT_cons {m k : ℕ} (A : Hypertournament (2 * m + 2) (Fin k))
    (t : Fin (2 * m + 2) ↪ Fin k) :
    (coneHT A).orient (consEmb 0 (succEmb t) (fun ⟨i, hi⟩ => Fin.succ_ne_zero (t i) hi)) =
    A.orient t := by
  rw [coneHT_orient_eq]
  have h0 : ∃ j : Fin (2 * m + 3),
      consEmb 0 (succEmb t) (fun ⟨i, hi⟩ => Fin.succ_ne_zero (t i) hi) j = 0 := ⟨0, rfl⟩
  rw [dif_pos h0]
  have hj : Classical.choose h0 = 0 := by
    have := Classical.choose_spec h0
    exact (consEmb 0 (succEmb t) _).injective (this.trans rfl)
  simp only [hj, Fin.val_zero, Nat.cast_zero, add_zero]
  congr 1

/-- Proposition 5.4 (`prop:even-eppa-transfer`). -/
private lemma prop_even_eppa_transfer (m : ℕ)
    (h : ClassHasEPPA {A : FiniteHypertournament (2 * m + 3) | IsEven A.2} ∨
         ClassHasEPPA (Set.univ : Set (FiniteHypertournament (2 * m + 3)))) :
    ClassHasEPPA (Set.univ : Set (FiniteHypertournament (2 * m + 2))) := by
  classical
  rintro ⟨k, A⟩ _
  let Ahat := coneHT A
  have hAhat_even : IsEven Ahat := coneHT_isEven A
  have hwit : HasEPPAWitness Ahat
      (if h1 : ClassHasEPPA {B : FiniteHypertournament (2 * m + 3) | IsEven B.2}
       then {B : FiniteHypertournament (2 * m + 3) | IsEven B.2}
       else Set.univ) := by
    by_cases h1 : ClassHasEPPA {B : FiniteHypertournament (2 * m + 3) | IsEven B.2}
    · simp only [h1, ↓reduceDIte]; exact h1 ⟨k + 1, Ahat⟩ hAhat_even
    · simp only [h1, ↓reduceDIte]
      rcases h with h' | h'
      · exact absurd h' h1
      · exact h' ⟨k + 1, Ahat⟩ (Set.mem_univ _)
  obtain ⟨⟨b, Bhat⟩, _, embHat, hpresHat, hextHat⟩ := hwit
  let w₀ : Fin b := embHat 0
  let U := Finset.univ.erase w₀
  have hUcard : U.card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let eU : Fin (b - 1) ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let eUEmb : Fin (b - 1) ↪ Fin b := eU.toEmbedding.trans (Function.Embedding.subtype _)
  have hne_w0 : ∀ x : Fin (b - 1), eUEmb x ≠ w₀ := fun x => (Finset.mem_erase.mp (eU x).property).1
  let B : Hypertournament (2 * m + 2) (Fin (b - 1)) :=
    { orient := fun t => Bhat.orient (consEmb w₀ (t.trans eUEmb) (fun ⟨i, hi⟩ => hne_w0 _ hi))
      alternate := fun t p => by
        rw [show consEmb w₀ ((p.toEmbedding.trans t).trans eUEmb) _ =
              (liftPerm p).toEmbedding.trans (consEmb w₀ (t.trans eUEmb) _) from by
            apply Function.Embedding.ext; intro a
            cases a using Fin.cases with
            | zero => rfl
            | succ j => rfl]
        rw [Bhat.alternate, parity_liftPerm] }
  let emb : Fin k ↪ Fin (b - 1) :=
    ⟨fun x => eU.symm ⟨embHat x.succ,
      Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero x (embHat.injective h), Finset.mem_univ _⟩⟩,
     fun x y h => Fin.succ_injective _ (embHat.injective (congrArg Subtype.val (eU.symm.injective h)))⟩
  have hemb_spec : ∀ x : Fin k, eUEmb (emb x) = embHat x.succ := fun x => by
    change (eU (eU.symm ⟨embHat x.succ, _⟩)).val = embHat x.succ
    simp
  refine ⟨⟨b - 1, B⟩, Set.mem_univ _, emb, ?_, ?_⟩
  · intro t
    change Bhat.orient (consEmb w₀ ((t.trans emb).trans eUEmb) _) = A.orient t
    have heq : consEmb w₀ ((t.trans emb).trans eUEmb) (fun ⟨i, hi⟩ => hne_w0 _ hi) =
        (consEmb 0 (succEmb t) (fun ⟨i, hi⟩ => Fin.succ_ne_zero (t i) hi)).trans embHat := by
      apply Function.Embedding.ext; intro a
      cases a using Fin.cases with
      | zero => rfl
      | succ j => exact hemb_spec (t j)
    rw [heq, hpresHat, coneHT_cons]
  · intro S₁ S₂ p hp
    let S₁' : Finset (Fin (k + 1)) := insert 0 (S₁.image Fin.succ)
    let S₂' : Finset (Fin (k + 1)) := insert 0 (S₂.image Fin.succ)
    let pFn : S₁' → S₂' := fun x =>
      if hx : x.1 = 0 then ⟨0, Finset.mem_insert_self _ _⟩
      else
        have hmem : x.1.pred hx ∈ S₁ := by
          rcases Finset.mem_insert.mp x.property with h | h
          · exact absurd h hx
          · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
            have : x.1.pred hx = y := by
              have := congrArg Fin.succ (Fin.succ_pred x.1 hx)
              exact Fin.succ_injective _ ((Fin.succ_pred x.1 hx).trans he.symm)
            rwa [this]
        ⟨(p ⟨x.1.pred hx, hmem⟩).1.succ,
         Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, (p _).property, rfl⟩)⟩
    let pInv : S₂' → S₁' := fun y =>
      if hy : y.1 = 0 then ⟨0, Finset.mem_insert_self _ _⟩
      else
        have hmem : y.1.pred hy ∈ S₂ := by
          rcases Finset.mem_insert.mp y.property with h | h
          · exact absurd h hy
          · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
            have : y.1.pred hy = x := Fin.succ_injective _ ((Fin.succ_pred y.1 hy).trans he.symm)
            rwa [this]
        ⟨(p.symm ⟨y.1.pred hy, hmem⟩).1.succ,
         Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, (p.symm _).property, rfl⟩)⟩
    let pHat : S₁' ≃ S₂' :=
      { toFun := pFn
        invFun := pInv
        left_inv := fun x => by
          by_cases hx : x.1 = 0
          · apply Subtype.ext; simp [pFn, pInv, hx]
          · apply Subtype.ext
            have hne : (p ⟨x.1.pred hx, by
              rcases Finset.mem_insert.mp x.property with h | h
              · exact absurd h hx
              · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
                have : x.1.pred hx = y := Fin.succ_injective _ ((Fin.succ_pred x.1 hx).trans he.symm)
                rwa [this]⟩).1.succ ≠ 0 := Fin.succ_ne_zero _
            simp only [pFn, hx, ↓reduceDIte, pInv, hne, Fin.pred_succ, Subtype.coe_eta,
              Equiv.symm_apply_apply, Fin.succ_pred]
        right_inv := fun y => by
          by_cases hy : y.1 = 0
          · apply Subtype.ext; simp [pFn, pInv, hy]
          · apply Subtype.ext
            have hne : (p.symm ⟨y.1.pred hy, by
              rcases Finset.mem_insert.mp y.property with h | h
              · exact absurd h hy
              · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
                have : y.1.pred hy = x := Fin.succ_injective _ ((Fin.succ_pred y.1 hy).trans he.symm)
                rwa [this]⟩).1.succ ≠ 0 := Fin.succ_ne_zero _
            simp only [pInv, hy, ↓reduceDIte, pFn, hne, Fin.pred_succ, Subtype.coe_eta,
              Equiv.apply_symm_apply, Fin.succ_pred] }
    have hpHat_pres : ∀ t : Fin (2 * m + 3) ↪ S₁',
        Ahat.orient (t.trans (pHat.toEmbedding.trans (Function.Embedding.subtype _))) =
        Ahat.orient (t.trans (Function.Embedding.subtype _)) := by
      intro t
      rw [coneHT_orient_eq, coneHT_orient_eq]
      let tL := t.trans (pHat.toEmbedding.trans (Function.Embedding.subtype _))
      let tR := t.trans (Function.Embedding.subtype _)
      have hiff0 : (∃ j, tL j = 0) ↔ (∃ j, tR j = 0) := by
        constructor <;> rintro ⟨j, hj⟩
        · refine ⟨j, ?_⟩
          by_cases h0 : (t j).1 = 0
          · exact h0
          · change (pFn (t j)).1 = 0 at hj
            simp [pFn, h0] at hj
        · refine ⟨j, ?_⟩
          change (pFn (t j)).1 = 0
          simp [pFn, show (t j).1 = 0 from hj]
      by_cases hR : ∃ j, tR j = 0
      · have hL := hiff0.mpr hR
        have hj : Classical.choose hL = Classical.choose hR := by
          have eR := Classical.choose_spec hR
          have : tL (Classical.choose hR) = 0 := by
            change (pFn (t (Classical.choose hR))).1 = 0
            simp [pFn, show (t (Classical.choose hR)).1 = 0 from eR]
          exact tL.injective ((Classical.choose_spec hL).trans this.symm)
        have hcongr_j : ∀ (j₁ j₂ : Fin (2 * m + 3)) (hj' : j₁ = j₂)
            (h₁ : ∀ a, (j₁.succAboveEmb.trans tL) a ≠ 0)
            (h₂ : ∀ a, (j₂.succAboveEmb.trans tL) a ≠ 0),
            A.orient (unsuccEmb (j₁.succAboveEmb.trans tL) h₁) + (j₁.val : ZMod 2) =
            A.orient (unsuccEmb (j₂.succAboveEmb.trans tL) h₂) + (j₂.val : ZMod 2) := by
          intro j₁ j₂ hj' h₁ h₂; subst hj'; rfl
        rw [dif_pos hL, dif_pos hR]
        refine (hcongr_j (Classical.choose hL) (Classical.choose hR) hj _
          (fun a ha => Fin.succAbove_ne _ a (tL.injective
            (ha.trans (by rw [← hj]; exact (Classical.choose_spec hL).symm))))).trans ?_
        congr 1
        have hmem_S1 : ∀ i : Fin (2 * m + 2),
            (unsuccEmb ((Classical.choose hR).succAboveEmb.trans tR)
              (fun a ha => Fin.succAbove_ne _ a (tR.injective (ha.trans (Classical.choose_spec hR).symm)))) i ∈ S₁ := by
          intro i
          have hne0 : (t ((Classical.choose hR).succAbove i)).1 ≠ 0 :=
            fun ha => Fin.succAbove_ne _ i (tR.injective (ha.trans (Classical.choose_spec hR).symm))
          rcases Finset.mem_insert.mp (t ((Classical.choose hR).succAbove i)).property with h | h
          · exact absurd h hne0
          · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
            have : (tR ((Classical.choose hR).succAbove i)).pred hne0 = y :=
              Fin.succ_injective _ ((Fin.succ_pred _ hne0).trans he.symm)
            change (tR ((Classical.choose hR).succAbove i)).pred hne0 ∈ S₁
            rwa [this]
        let tS : Fin (2 * m + 2) ↪ S₁ :=
          ⟨fun i => ⟨_, hmem_S1 i⟩, fun i j he => by
            have hneI : tR ((Classical.choose hR).succAbove i) ≠ 0 :=
              fun ha => Fin.succAbove_ne _ i (tR.injective (ha.trans (Classical.choose_spec hR).symm))
            have hneJ : tR ((Classical.choose hR).succAbove j) ≠ 0 :=
              fun hb => Fin.succAbove_ne _ j (tR.injective (hb.trans (Classical.choose_spec hR).symm))
            have hv : (tR ((Classical.choose hR).succAbove i)).pred hneI =
                (tR ((Classical.choose hR).succAbove j)).pred hneJ :=
              congrArg Subtype.val he
            have h1 := congrArg Fin.succ hv
            rw [Fin.succ_pred, Fin.succ_pred] at h1
            exact Fin.succAbove_right_injective (tR.injective h1)⟩
        have h := hp tS
        have e1 : tS.trans (p.toEmbedding.trans (Function.Embedding.subtype _)) =
            unsuccEmb ((Classical.choose hR).succAboveEmb.trans tL)
              (fun a ha => Fin.succAbove_ne _ a (tL.injective
                (ha.trans (by rw [← hj]; exact (Classical.choose_spec hL).symm)))) := by
          apply Function.Embedding.ext; intro i
          apply Fin.succ_injective
          have hne0 : (t ((Classical.choose hR).succAbove i)).1 ≠ 0 :=
            fun ha => Fin.succAbove_ne _ i (tR.injective (ha.trans (Classical.choose_spec hR).symm))
          have hneL : tL ((Classical.choose hR).succAbove i) ≠ 0 :=
            fun ha => Fin.succAbove_ne _ i (tL.injective
              (ha.trans (by rw [← hj]; exact (Classical.choose_spec hL).symm)))
          change (p ⟨(t ((Classical.choose hR).succAbove i)).1.pred hne0, _⟩).1.succ =
            ((tL ((Classical.choose hR).succAbove i)).pred hneL).succ
          rw [Fin.succ_pred]
          change (p ⟨(t ((Classical.choose hR).succAbove i)).1.pred hne0, _⟩).1.succ =
            (pFn (t ((Classical.choose hR).succAbove i))).1
          simp [pFn, hne0]
        have e2 : tS.trans (Function.Embedding.subtype _) =
            unsuccEmb ((Classical.choose hR).succAboveEmb.trans tR)
              (fun a ha => Fin.succAbove_ne _ a (tR.injective (ha.trans (Classical.choose_spec hR).symm))) := by
          apply Function.Embedding.ext; intro i; rfl
        exact (congrArg A.orient e1.symm).trans (h.trans (congrArg A.orient e2))
      · have hL : ¬ ∃ j, tL j = 0 := fun hm => hR (hiff0.mp hm)
        rw [dif_neg hL, dif_neg hR]
        unfold coboundary
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmem_S1 : ∀ a : Fin (2 * m + 2),
            (i.succAboveEmb.trans (unsuccEmb tR (fun j hj => hR ⟨j, hj⟩))) a ∈ S₁ := by
          intro a
          have hne0 : (t (i.succAbove a)).1 ≠ 0 := fun ha => hR ⟨i.succAbove a, ha⟩
          rcases Finset.mem_insert.mp (t (i.succAbove a)).property with h | h
          · exact absurd h hne0
          · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
            have : (tR (i.succAbove a)).pred hne0 = y :=
              Fin.succ_injective _ ((Fin.succ_pred _ hne0).trans he.symm)
            change (tR (i.succAbove a)).pred hne0 ∈ S₁
            rwa [this]
        let tS : Fin (2 * m + 2) ↪ S₁ :=
          ⟨fun a => ⟨_, hmem_S1 a⟩, fun a b he => by
            have hneA : tR (i.succAbove a) ≠ 0 := fun ha => hR ⟨i.succAbove a, ha⟩
            have hneB : tR (i.succAbove b) ≠ 0 := fun hb => hR ⟨i.succAbove b, hb⟩
            have hv : (tR (i.succAbove a)).pred hneA = (tR (i.succAbove b)).pred hneB :=
              congrArg Subtype.val he
            have h1 : ((tR (i.succAbove a)).pred hneA).succ = ((tR (i.succAbove b)).pred hneB).succ :=
              congrArg Fin.succ hv
            rw [Fin.succ_pred, Fin.succ_pred] at h1
            exact Fin.succAbove_right_injective (tR.injective h1)⟩
        have h := hp tS
        have e1 : tS.trans (p.toEmbedding.trans (Function.Embedding.subtype _)) =
            i.succAboveEmb.trans (unsuccEmb tL (fun j hj => hL ⟨j, hj⟩)) := by
          apply Function.Embedding.ext; intro a
          exact Fin.succ_injective k (by
            have hne0 : (t (i.succAbove a)).1 ≠ 0 := fun ha => hR ⟨i.succAbove a, ha⟩
            change (p ⟨(t (i.succAbove a)).1.pred hne0, _⟩).1.succ =
              ((tL (i.succAbove a)).pred (fun ha => hL ⟨i.succAbove a, ha⟩)).succ
            rw [Fin.succ_pred]
            change (p ⟨(t (i.succAbove a)).1.pred hne0, _⟩).1.succ = (pFn (t (i.succAbove a))).1
            simp [pFn, hne0])
        have e2 : tS.trans (Function.Embedding.subtype _) =
            i.succAboveEmb.trans (unsuccEmb tR (fun j hj => hR ⟨j, hj⟩)) := by
          apply Function.Embedding.ext; intro a; rfl
        rw [← e1, ← e2, h]
    obtain ⟨gHat, hgHat_pres, hgHat_ext⟩ := hextHat S₁' S₂' pHat hpHat_pres
    have hgHat_w0 : gHat w₀ = w₀ := by
      have h := hgHat_ext ⟨0, Finset.mem_insert_self _ _⟩
      simpa [pHat, pFn, w₀] using h
    have hgHat_mem : ∀ x : Fin (b - 1), gHat (eUEmb x) ∈ U := fun x =>
      Finset.mem_erase.mpr ⟨fun h => hne_w0 x (gHat.injective (h.trans hgHat_w0.symm)), Finset.mem_univ _⟩
    have hgHat_inv_mem : ∀ x : Fin (b - 1), gHat⁻¹ (eUEmb x) ∈ U := fun x =>
      Finset.mem_erase.mpr ⟨fun h => hne_w0 x (by
        have := congrArg gHat h; simp [hgHat_w0] at this; exact this), Finset.mem_univ _⟩
    let g : Equiv.Perm (Fin (b - 1)) :=
      { toFun := fun x => eU.symm ⟨gHat (eUEmb x), hgHat_mem x⟩
        invFun := fun x => eU.symm ⟨gHat⁻¹ (eUEmb x), hgHat_inv_mem x⟩
        left_inv := fun x => by
          apply eU.injective; apply Subtype.ext
          change (eU (eU.symm ⟨gHat⁻¹ (eUEmb (eU.symm ⟨gHat (eUEmb x), hgHat_mem x⟩)), _⟩)).val = (eU x).val
          rw [Equiv.apply_symm_apply]
          change gHat⁻¹ (eU (eU.symm ⟨gHat (eUEmb x), hgHat_mem x⟩)).val = (eU x).val
          rw [Equiv.apply_symm_apply]
          exact perm_inv_apply_self gHat (eU x).val
        right_inv := fun x => by
          apply eU.injective; apply Subtype.ext
          change (eU (eU.symm ⟨gHat (eUEmb (eU.symm ⟨gHat⁻¹ (eUEmb x), hgHat_inv_mem x⟩)), _⟩)).val = (eU x).val
          rw [Equiv.apply_symm_apply]
          change gHat (eU (eU.symm ⟨gHat⁻¹ (eUEmb x), hgHat_inv_mem x⟩)).val = (eU x).val
          rw [Equiv.apply_symm_apply]
          exact perm_apply_inv_self gHat (eU x).val }
    have hg_spec : ∀ x : Fin (b - 1), eUEmb (g x) = gHat (eUEmb x) := fun x => by
      change (eU (eU.symm ⟨gHat (eUEmb x), _⟩)).val = gHat (eUEmb x)
      simp
    refine ⟨g, ?_, ?_⟩
    · intro t
      change Bhat.orient (consEmb w₀ ((t.trans g.toEmbedding).trans eUEmb) _) =
        Bhat.orient (consEmb w₀ (t.trans eUEmb) _)
      have heq : consEmb w₀ ((t.trans g.toEmbedding).trans eUEmb) (fun ⟨i, hi⟩ => hne_w0 _ hi) =
          (consEmb w₀ (t.trans eUEmb) (fun ⟨i, hi⟩ => hne_w0 _ hi)).trans gHat.toEmbedding := by
        apply Function.Embedding.ext; intro a
        cases a using Fin.cases with
        | zero => exact hgHat_w0.symm
        | succ j => exact hg_spec (t j)
      rw [heq, hgHat_pres]
    · intro x
      apply eUEmb.injective
      rw [hg_spec, hemb_spec, hemb_spec]
      have hx' : x.1.succ ∈ S₁' := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x.1, x.property, rfl⟩)
      have h := hgHat_ext ⟨x.1.succ, hx'⟩
      simpa [pHat, pFn, Fin.succ_ne_zero] using h

/-- Section 5 (unnumbered paragraph after Corollary 5.5): the 3-vertex cyclic order
has no EPPA-witness in the class of finite cyclic orders. -/
private lemma cyclic3_no_eppa :
    ∃ C3 : Hypertournament 3 (Fin 3),
      IsFiniteCyclicOrder C3 ∧
      ¬ HasEPPAWitness C3 {B : FiniteHypertournament 3 | IsFiniteCyclicOrder B.2} := by
  classical
  have hcyc_iff : ∀ x y z : Fin 3,
      Cyclic (x.val : ℚ) (y.val : ℚ) (z.val : ℚ) ↔
      (x.val < y.val ∧ y.val < z.val) ∨ (y.val < z.val ∧ z.val < x.val) ∨
      (z.val < x.val ∧ x.val < y.val) := fun x y z => by simp [Cyclic]
  have hcyc_swap : ∀ (x y z : Fin 3) (i j : Fin 3),
      x ≠ y → y ≠ z → x ≠ z → i ≠ j →
      let fn : Fin 3 → Fin 3 := fun | 0 => x | 1 => y | 2 => z
      (if (fn 0).val < (fn 1).val ∧ (fn 1).val < (fn 2).val ∨
          (fn 1).val < (fn 2).val ∧ (fn 2).val < (fn 0).val ∨
          (fn 2).val < (fn 0).val ∧ (fn 0).val < (fn 1).val then (0 : ZMod 2) else 1) + 1 =
      (if (fn (Equiv.swap i j 0)).val < (fn (Equiv.swap i j 1)).val ∧
            (fn (Equiv.swap i j 1)).val < (fn (Equiv.swap i j 2)).val ∨
          (fn (Equiv.swap i j 1)).val < (fn (Equiv.swap i j 2)).val ∧
            (fn (Equiv.swap i j 2)).val < (fn (Equiv.swap i j 0)).val ∨
          (fn (Equiv.swap i j 2)).val < (fn (Equiv.swap i j 0)).val ∧
            (fn (Equiv.swap i j 0)).val < (fn (Equiv.swap i j 1)).val then (0 : ZMod 2) else 1) := by
    decide
  let C3 : Hypertournament 3 (Fin 3) :=
    { orient := fun t => if Cyclic (t 0).val (t 1).val (t 2).val then 0 else 1
      alternate := fun t p => by
        have hstep : ∀ (u : Fin 3 ↪ Fin 3) (q : Equiv.Perm (Fin 3)),
            (if Cyclic (u (q 0)).val (u (q 1)).val (u (q 2)).val then (0 : ZMod 2) else 1) =
            (if Cyclic (u 0).val (u 1).val (u 2).val then (0 : ZMod 2) else 1) + parity q := by
          intro u q
          induction q using Equiv.Perm.swap_induction_on generalizing u with
          | one => rw [parity_one, add_zero]; rfl
          | swap_mul f x y hxy ih =>
            have h1 := ih u
            have hsw := hcyc_swap (u (f 0)) (u (f 1)) (u (f 2)) (f⁻¹ x) (f⁻¹ y)
              (fun h => absurd (f.injective (u.injective h)) (by decide))
              (fun h => absurd (f.injective (u.injective h)) (by decide))
              (fun h => absurd (f.injective (u.injective h)) (by decide))
              (fun h => hxy (f⁻¹.injective h))
            have hf_eq : ∀ k : Fin 3,
                (match f⁻¹ (Equiv.swap x y (f k)) with
                 | 0 => u (f 0) | 1 => u (f 1) | 2 => u (f 2)) =
                u (Equiv.swap x y (f k)) := fun k => by
              have : (match f⁻¹ (Equiv.swap x y (f k)) with
                 | 0 => u (f 0) | 1 => u (f 1) | 2 => u (f 2)) =
                u (f (f⁻¹ (Equiv.swap x y (f k)))) := by
                cases f⁻¹ (Equiv.swap x y (f k)) using Fin.cases with
                | zero => rfl
                | succ j => cases j using Fin.cases with
                  | zero => rfl
                  | succ r => cases r using Fin.cases with
                    | zero => rfl
                    | succ z => exact z.elim0
              rw [this, perm_apply_inv_self]
            have hsw_apply : ∀ k : Fin 3, Equiv.swap (f⁻¹ x) (f⁻¹ y) k = f⁻¹ (Equiv.swap x y (f k)) := by
              intro k
              by_cases hx : f k = x
              · rw [show k = f⁻¹ x from (f.symm_apply_eq.mpr hx.symm).symm,
                    Equiv.swap_apply_left, perm_apply_inv_self, Equiv.swap_apply_left]
              · by_cases hy : f k = y
                · rw [show k = f⁻¹ y from (f.symm_apply_eq.mpr hy.symm).symm,
                      Equiv.swap_apply_right, perm_apply_inv_self, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne
                    (fun h => hx (by rw [h, perm_apply_inv_self]))
                    (fun h => hy (by rw [h, perm_apply_inv_self])),
                    Equiv.swap_apply_of_ne_of_ne hx hy, perm_inv_apply_self]
            rw [parity_mul, parity_swap hxy]
            simp only [Equiv.Perm.mul_apply, hcyc_iff] at h1 ⊢
            dsimp only at hsw
            have hsw' := hsw
            rw [hsw_apply 0, hsw_apply 1, hsw_apply 2] at hsw'
            have h0v : (match f⁻¹ (Equiv.swap x y (f 0)) with | 0 => u (f 0) | 1 => u (f 1) | 2 => u (f 2)).val = (u (Equiv.swap x y (f 0))).val := congrArg Fin.val (hf_eq 0)
            have h1v : (match f⁻¹ (Equiv.swap x y (f 1)) with | 0 => u (f 0) | 1 => u (f 1) | 2 => u (f 2)).val = (u (Equiv.swap x y (f 1))).val := congrArg Fin.val (hf_eq 1)
            have h2v : (match f⁻¹ (Equiv.swap x y (f 2)) with | 0 => u (f 0) | 1 => u (f 1) | 2 => u (f 2)).val = (u (Equiv.swap x y (f 2))).val := congrArg Fin.val (hf_eq 2)
            rw [h0v, h1v, h2v] at hsw'
            rw [← hsw', h1]
            ring
        exact hstep t p }
  refine ⟨C3, ⟨⟨fun x => (x.val : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩, fun t => by
    change (if Cyclic (t 0).val (t 1).val (t 2).val then (0 : ZMod 2) else 1) = 0 ↔ _
    by_cases h : Cyclic (t 0).val (t 1).val (t 2).val
    · rw [if_pos h]; exact iff_of_true rfl h
    · rw [if_neg h]; exact iff_of_false (by decide) h⟩, ?_⟩
  rintro ⟨⟨k, B⟩, ⟨e, he⟩, emb, _, hext⟩
  let S₁ : Finset (Fin 3) := {0, 1}
  let S₂ : Finset (Fin 3) := {0, 2}
  let p : S₁ ≃ S₂ :=
    { toFun := fun x => if x.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      invFun := fun y => if y.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; fin_cases x <;> simp [S₁] at hx ⊢
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; fin_cases y <;> simp [S₂] at hy ⊢ }
  have hp_pres : ∀ t : Fin 3 ↪ S₁,
      C3.orient (t.trans (p.toEmbedding.trans (Function.Embedding.subtype _))) =
      C3.orient (t.trans (Function.Embedding.subtype _)) := by
    intro t
    have hc := Fintype.card_le_of_injective t t.injective
    have hS1c : Fintype.card S₁ = 2 := by decide
    simp [hS1c] at hc
  obtain ⟨g, hg_pres, hg_ext⟩ := hext S₁ S₂ p hp_pres
  have hg0 : g (emb 0) = emb 0 := by simpa [p] using hg_ext ⟨0, by decide⟩
  have hg1 : g (emb 1) = emb 2 := by simpa [p] using hg_ext ⟨1, by decide⟩
  let a₀ : Fin k := emb 0
  let U : Finset (Fin k) := Finset.univ.erase a₀
  let ltU : Fin k → Fin k → Prop := fun x y => Cyclic (e a₀) (e x) (e y)
  have hcyc_asymm : ∀ a b c : ℚ, Cyclic a b c → ¬ Cyclic a c b := by
    intro a b c h1 h2; unfold Cyclic at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
  have hcyc_trans : ∀ a b c d : ℚ, Cyclic a b c → Cyclic a c d → Cyclic a b d := by
    intro a b c d h1 h2; unfold Cyclic at h1 h2 ⊢
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
    first
      | (left; constructor <;> linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)
  have hcyc_tri : ∀ a b c : ℚ, a ≠ b → a ≠ c → b ≠ c → Cyclic a b c ∨ Cyclic a c b := by
    intro a b c hab hac hbc
    unfold Cyclic
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact Or.inl (Or.inl ⟨h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exfalso; linarith
    · exact Or.inl (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · exfalso; linarith
    · exact Or.inl (Or.inr (Or.inl ⟨h3, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h1⟩))
  have hg_lt : ∀ x y : Fin k, x ∈ U → y ∈ U → x ≠ y → (ltU (g x) (g y) ↔ ltU x y) := by
    intro x y hx hy hxy
    have hxa : x ≠ a₀ := (Finset.mem_erase.mp hx).1
    have hya : y ≠ a₀ := (Finset.mem_erase.mp hy).1
    let t : Fin 3 ↪ Fin k :=
      ⟨fun | 0 => a₀ | 1 => x | 2 => y, fun i j h => by
        fin_cases i <;> fin_cases j <;> simp at h ⊢
        · exact absurd h.symm hxa
        · exact absurd h.symm hya
        · exact absurd h hxa
        · exact absurd h hxy
        · exact absurd h hya
        · exact absurd h.symm hxy⟩
    have hp := hg_pres t
    have h1 := he (t.trans g.toEmbedding)
    have h2 := he t
    rw [hp] at h1
    change B.orient t = 0 ↔ Cyclic (e (g a₀)) (e (g x)) (e (g y)) at h1
    rw [hg0] at h1
    exact h1.symm.trans h2
  have hg_mem_U : ∀ x ∈ U, g x ∈ U := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (g.injective (h.trans hg0.symm)),
      Finset.mem_univ _⟩
  let rankU : Fin k → ℕ := fun x => (U.filter fun z => ltU z x).card
  have hrank_lt : ∀ x y : Fin k, x ∈ U → y ∈ U → ltU x y → rankU x < rankU y := by
    intro x y hx hy hlt
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      hcyc_trans _ _ _ _ (Finset.mem_filter.mp hz).2 hlt⟩, ?_⟩
    intro heq
    have hx_in : x ∈ U.filter fun z => ltU z y := Finset.mem_filter.mpr ⟨hx, hlt⟩
    rw [← heq] at hx_in
    exact hcyc_asymm _ _ _ (Finset.mem_filter.mp hx_in).2 (Finset.mem_filter.mp hx_in).2
  have hrank_g : ∀ x ∈ U, rankU (g x) = rankU x := by
    intro x hx
    refine Finset.card_bij (fun z _ => g⁻¹ z) ?_ (fun a _ b _ h => g⁻¹.injective h) ?_
    · intro z hz
      have hzU := (Finset.mem_filter.mp hz).1
      have hzlt := (Finset.mem_filter.mp hz).2
      have hizU : g⁻¹ z ∈ U := Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hzU).1 (by
          have := congrArg g h; rw [perm_apply_inv_self, hg0] at this; exact this),
         Finset.mem_univ _⟩
      have hne : g⁻¹ z ≠ x := fun h => by
        have := congrArg g h; rw [perm_apply_inv_self] at this; subst this
        exact hcyc_asymm _ _ _ hzlt hzlt
      refine Finset.mem_filter.mpr ⟨hizU, ?_⟩
      have hiff := hg_lt (g⁻¹ z) x hizU hx hne
      rw [perm_apply_inv_self] at hiff
      exact hiff.mp hzlt
    · intro z hz
      have hzU := (Finset.mem_filter.mp hz).1
      have hzlt := (Finset.mem_filter.mp hz).2
      have hne : z ≠ x := fun h => by subst h; exact hcyc_asymm _ _ _ hzlt hzlt
      exact ⟨g z, Finset.mem_filter.mpr ⟨hg_mem_U z hzU, (hg_lt z x hzU hx hne).mpr hzlt⟩, by simp⟩
  have h1U : emb 1 ∈ U := Finset.mem_erase.mpr
    ⟨fun h => absurd (emb.injective h) (by decide), Finset.mem_univ _⟩
  have h2U : emb 2 ∈ U := Finset.mem_erase.mpr
    ⟨fun h => absurd (emb.injective h) (by decide), Finset.mem_univ _⟩
  have hr_eq : rankU (emb 2) = rankU (emb 1) := by rw [← hg1]; exact hrank_g (emb 1) h1U
  have h12_ne : emb 1 ≠ emb 2 := fun h => absurd (emb.injective h) (by decide)
  rcases hcyc_tri (e a₀) (e (emb 1)) (e (emb 2))
      (fun h => absurd (emb.injective (e.injective h)) (by decide))
      (fun h => absurd (emb.injective (e.injective h)) (by decide))
      (fun h => h12_ne (e.injective h)) with hlt | hlt
  · exact absurd hr_eq (ne_of_gt (hrank_lt _ _ h1U h2U hlt))
  · exact absurd hr_eq (ne_of_lt (hrank_lt _ _ h2U h1U hlt))

end EPPATransferAndCyclic

end OMA.P_arxiv_2611_20784_c2

open OMA.S_arxiv_2611_20784_c2 OMA.P_arxiv_2611_20784_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20784_c2.main :=
  ⟨OMA.P_arxiv_2611_20784_c2.pairCancelling_imp_parent,
   ⟨OMA.P_arxiv_2611_20784_c2.mkT52, OMA.P_arxiv_2611_20784_c2.t52_witness⟩,
   OMA.P_arxiv_2611_20784_c2.even5_not_forbiddingAge,
   OMA.P_arxiv_2611_20784_c2.lem_local_type_iso,
   OMA.P_arxiv_2611_20784_c2.lem_local_types,
   OMA.P_arxiv_2611_20784_c2.prop_link_completion,
   OMA.P_arxiv_2611_20784_c2.prop_link_SAP,
   OMA.P_arxiv_2611_20784_c2.lem_alternating_sums,
   OMA.P_arxiv_2611_20784_c2.prop_potential_SAP,
   OMA.P_arxiv_2611_20784_c2.prop_even_eppa_transfer,
   OMA.P_arxiv_2611_20784_c2.cyclic3_no_eppa⟩
