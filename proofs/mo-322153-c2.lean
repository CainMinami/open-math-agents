import OMAStatements.S_mo_322153_c2

open scoped BigOperators TensorProduct
open OMA.S_mo_322153_c2

namespace OMA_mo_322153_c2_aux

/-! ### 1. Basic `SignedPerm` and `unitC` helpers -/

lemma unitC_eq_int (u : ℤˣ) : unitC u = ((u : ℤ) : ℂ) := rfl

lemma unitC_one : unitC 1 = 1 := by simp [unitC]
lemma unitC_mul (u v : ℤˣ) : unitC (u * v) = unitC u * unitC v := by simp [unitC]

lemma sp_one_sign (n : ℕ) (i : Fin n) : (1 : SignedPerm n).sign i = 1 := rfl
lemma sp_one_perm (n : ℕ) : (1 : SignedPerm n).perm = 1 := rfl
lemma sp_mul_sign {n : ℕ} (g h : SignedPerm n) (i : Fin n) :
    (g * h).sign i = g.sign (h.perm i) * h.sign i := rfl
lemma sp_mul_perm {n : ℕ} (g h : SignedPerm n) :
    (g * h).perm = g.perm * h.perm := rfl
lemma sp_mul_perm_inv {n : ℕ} (g h : SignedPerm n) (i : Fin n) :
    (g * h).perm⁻¹ i = h.perm⁻¹ (g.perm⁻¹ i) := rfl

lemma sp_sign_mul_inv {n : ℕ} (g h : SignedPerm n) (i : Fin n) :
    unitC ((g * h).sign ((g * h).perm⁻¹ i)) =
      unitC (g.sign (g.perm⁻¹ i)) * unitC (h.sign (h.perm⁻¹ (g.perm⁻¹ i))) := by
  rw [sp_mul_sign, sp_mul_perm_inv, show h.perm (h.perm⁻¹ (g.perm⁻¹ i)) = g.perm⁻¹ i from Equiv.apply_symm_apply h.perm _, unitC_mul]


lemma unitC_sq (u : ℤˣ) : unitC u * unitC u = 1 := by
  rw [← unitC_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitC]

lemma unitC_inv (u : ℤˣ) : unitC u⁻¹ = unitC u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitC]

lemma sp_inv_sign {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    g⁻¹.sign i = (g.sign (g.perm⁻¹ i))⁻¹ := rfl

lemma sp_inv_perm {n : ℕ} (g : SignedPerm n) : g⁻¹.perm = g.perm⁻¹ := rfl

lemma sp_card (n : ℕ) : Fintype.card (SignedPerm n) = 2 ^ n * n.factorial := by
  have e : SignedPerm n ≃ (Fin n → ℤˣ) × Equiv.Perm (Fin n) :=
    { toFun := fun g => (g.sign, g.perm)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
      Fintype.card_fin]
  have hu : Fintype.card ℤˣ = 2 := by decide
  rw [hu]

lemma sum_signedPerm {n : ℕ} {M : Type*} [AddCommMonoid M] (f : SignedPerm n → M) :
    ∑ g : SignedPerm n, f g = ∑ p : Equiv.Perm (Fin n), ∑ b : Fin n → ℤˣ, f ⟨b, p⟩ := by
  let e : (Equiv.Perm (Fin n) × (Fin n → ℤˣ)) ≃ SignedPerm n :=
    { toFun := fun x => ⟨x.2, x.1⟩
      invFun := fun g => (g.perm, g.sign)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

/-! ### 2. Sign orthogonality over `Fin n → ℤˣ` -/

lemma sum_unitC_zero {n : ℕ} (i : Fin n) :
    ∑ b : Fin n → ℤˣ, unitC (b i) = 0 := by
  let flip : Equiv.Perm (Fin n → ℤˣ) :=
    { toFun := fun b j => if j = i then -b j else b j
      invFun := fun b j => if j = i then -b j else b j
      left_inv := fun b => funext fun j => by by_cases h : j = i <;> simp [h]
      right_inv := fun b => funext fun j => by by_cases h : j = i <;> simp [h] }
  have hneg : ∑ b : Fin n → ℤˣ, unitC (b i) = -(∑ b : Fin n → ℤˣ, unitC (b i)) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [flip, unitC]
  linear_combination hneg / 2

lemma sum_unitC_pair {n : ℕ} (i j : Fin n) :
    ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) = if i = j then (2 : ℂ) ^ n else 0 := by
  by_cases h : i = j
  · subst h
    simp only [unitC_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hu : Fintype.card ℤˣ = 2 := by decide
    rw [hu]; norm_cast
  · rw [if_neg h]
    let flip : Equiv.Perm (Fin n → ℤˣ) :=
      { toFun := fun b k => if k = i then -b k else b k
        invFun := fun b k => if k = i then -b k else b k
        left_inv := fun b => funext fun k => by by_cases hk : k = i <;> simp [hk]
        right_inv := fun b => funext fun k => by by_cases hk : k = i <;> simp [hk] }
    have hneg : ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) =
        -(∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j)) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [flip, Ne.symm h, unitC]
    linear_combination hneg / 2

lemma sum_unitC_quad {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b l)) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℂ) ^ n else 0 := by
  by_cases hik : i = k
  · subst hik
    have heq : ∀ b : Fin n → ℤˣ,
        unitC (b i) * unitC (b j) * (unitC (b i) * unitC (b l)) = unitC (b j) * unitC (b l) :=
      fun b => by
        calc unitC (b i) * unitC (b j) * (unitC (b i) * unitC (b l))
            = (unitC (b i) * unitC (b i)) * (unitC (b j) * unitC (b l)) := by ring
          _ = unitC (b j) * unitC (b l) := by rw [unitC_sq, one_mul]
    simp_rw [heq, sum_unitC_pair]
    by_cases hjl : j = l
    · simp [hjl]
    · simp [hjl, hij.symm]
  · by_cases hil : i = l
    · subst hil
      have heq : ∀ b : Fin n → ℤˣ,
          unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b i)) = unitC (b j) * unitC (b k) :=
        fun b => by
          calc unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b i))
              = (unitC (b i) * unitC (b i)) * (unitC (b j) * unitC (b k)) := by ring
            _ = unitC (b j) * unitC (b k) := by rw [unitC_sq, one_mul]
      simp_rw [heq, sum_unitC_pair]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, hij.symm]
    · simp only [hik, hil, false_and, or_self, if_false]
      let flip : Equiv.Perm (Fin n → ℤˣ) :=
        { toFun := fun b t => if t = i then -b t else b t
          invFun := fun b t => if t = i then -b t else b t
          left_inv := fun b => funext fun t => by by_cases ht : t = i <;> simp [ht]
          right_inv := fun b => funext fun t => by by_cases ht : t = i <;> simp [ht] }
      have hneg : ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b l)) =
          -(∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b l))) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [flip, Ne.symm hij, Ne.symm hik, Ne.symm hil, unitC]
      linear_combination hneg / 2

/-! ### 3. Permutation counting & exact `S_n` moments for `n ≥ 4` -/

lemma card_perm_fixing {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ i ∈ s, p i = i).card =
      (n - s.card).factorial := by
  let S := {p : Equiv.Perm (Fin n) // ∀ i ∈ s, p i = i}
  let T := Equiv.Perm {x : Fin n // x ∉ s}
  have e : S ≃ T :=
    { toFun := fun p =>
        { toFun := fun x => ⟨p.1 x.1, fun hm => by
            have h1 : p.1 (p.1 x.1) = p.1 x.1 := p.2 _ hm
            exact x.2 (by rwa [p.1.injective h1] at hm)⟩
          invFun := fun x => ⟨p.1⁻¹ x.1, fun hm => by
            have h1 : p.1 (p.1⁻¹ x.1) = p.1⁻¹ x.1 := p.2 _ hm
            have h2 : p.1 (p.1⁻¹ x.1) = x.1 := p.1.apply_symm_apply x.1
            have h3 : p.1⁻¹ x.1 = x.1 := h1.symm.trans h2
            exact x.2 (by rwa [h3] at hm)⟩
          left_inv := fun x => Subtype.ext (p.1.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (p.1.apply_symm_apply x.1) }
      invFun := fun q =>
        ⟨{ toFun := fun x => if h : x ∈ s then x else (q ⟨x, h⟩).1
           invFun := fun x => if h : x ∈ s then x else (q.symm ⟨x, h⟩).1
           left_inv := fun x => by
             by_cases h : x ∈ s
             · simp [h]
             · have hq : (q ⟨x, h⟩).1 ∉ s := (q ⟨x, h⟩).2
               simp only [dif_neg h, dif_neg hq]
               exact congr_arg Subtype.val (q.symm_apply_apply ⟨x, h⟩)
           right_inv := fun x => by
             by_cases h : x ∈ s
             · simp [h]
             · have hq : (q.symm ⟨x, h⟩).1 ∉ s := (q.symm ⟨x, h⟩).2
               simp only [dif_neg h, dif_neg hq]
               exact congr_arg Subtype.val (q.apply_symm_apply ⟨x, h⟩) },
         fun i hi => by simp [hi]⟩
      left_inv := fun p => Subtype.ext (Equiv.ext fun x => by
        by_cases h : x ∈ s
        · simp [h, p.2 x h]
        · change (if h' : x ∈ s then x else p.1 x) = p.1 x
          rw [dif_neg h])
      right_inv := fun q => Equiv.ext fun x => Subtype.ext (by simp [x.2]) }
  calc (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ i ∈ s, p i = i).card
      = Fintype.card S := (Fintype.card_subtype _).symm
    _ = Fintype.card T := Fintype.card_congr e
    _ = (Fintype.card {x : Fin n // x ∉ s}).factorial := Fintype.card_perm
    _ = (n - s.card).factorial := by
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

lemma card_perm_fixing_swap {n : ℕ} (s : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
      (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a).card = (n - (s.card + 2)).factorial := by
  let t : Finset (Fin n) := insert a (insert b s)
  have ht_card : t.card = s.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, ha]),
        Finset.card_insert_of_notMem hb]
  rw [← ht_card, ← card_perm_fixing t]
  refine Finset.card_bij (fun p _ => Equiv.swap a b * p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    simp only [t, Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · simp [Equiv.Perm.mul_apply, hp.2.1]
    · simp [Equiv.Perm.mul_apply, hp.2.2]
    · have hia : i ≠ a := fun h => ha (h ▸ hi)
      have hib : i ≠ b := fun h => hb (h ▸ hi)
      simp [Equiv.Perm.mul_apply, hp.1 i hi, Equiv.swap_apply_of_ne_of_ne hia hib]
  · intro p1 _ p2 _ h
    exact mul_left_cancel h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨Equiv.swap a b * q, ?_, by simp [← mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have hia : i ≠ a := fun h => ha (h ▸ hi)
      have hib : i ≠ b := fun h => hb (h ▸ hi)
      have hqi := hq i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
      simp [Equiv.Perm.mul_apply, hqi, Equiv.swap_apply_of_ne_of_ne hia hib]
    · have hqa := hq a (Finset.mem_insert_self a _)
      simp [Equiv.Perm.mul_apply, hqa]
    · have hqb := hq b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
      simp [Equiv.Perm.mul_apply, hqb]

/-- Number of fixed points of `p : Perm (Fin n)` as a complex number. -/
def fixC {n : ℕ} (p : Equiv.Perm (Fin n)) : ℂ :=
  ∑ i : Fin n, if p i = i then (1 : ℂ) else 0

/-- Twice the number of 2-cycles of `p : Perm (Fin n)` as a complex number. -/
def twoCyc2 {n : ℕ} (p : Equiv.Perm (Fin n)) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ p i = j ∧ p j = i then (1 : ℂ) else 0

lemma fixC_eq_card {n : ℕ} (p : Equiv.Perm (Fin n)) :
    fixC p = ((Finset.univ.filter fun i : Fin n => p i = i).card : ℂ) := by
  simp [fixC]

lemma fixC_inv {n : ℕ} (p : Equiv.Perm (Fin n)) : fixC p⁻¹ = fixC p := by
  unfold fixC
  refine Finset.sum_congr rfl fun i _ => ?_
  have : p.symm i = i ↔ p i = i := by
    constructor
    · intro h; calc p i = p (p.symm i) := by rw [h]
        _ = i := p.apply_symm_apply i
    · intro h; exact p.symm_apply_eq.mpr h.symm
  change (if p.symm i = i then (1 : ℂ) else 0) = if p i = i then 1 else 0
  simp [this]

lemma twoCyc2_inv {n : ℕ} (p : Equiv.Perm (Fin n)) : twoCyc2 p⁻¹ = twoCyc2 p := by
  unfold twoCyc2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (p.symm i = j ∧ p.symm j = i) ↔ (p i = j ∧ p j = i) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(p.symm_apply_eq.mp h2).symm, (p.symm_apply_eq.mp h1).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨p.symm_apply_eq.mpr h2.symm, p.symm_apply_eq.mpr h1.symm⟩
  change (if i ≠ j ∧ p.symm i = j ∧ p.symm j = i then (1 : ℂ) else 0) =
    if i ≠ j ∧ p i = j ∧ p j = i then 1 else 0
  simp [this]

/-- Helper: sum of indicator `∀ i ∈ s, p i = i` over `p : Perm (Fin n)`. -/
lemma sum_ind_fix {n : ℕ} (s : Finset (Fin n)) :
    ∑ p : Equiv.Perm (Fin n), (if ∀ i ∈ s, p i = i then (1 : ℂ) else 0) =
      ((n - s.card).factorial : ℂ) := by
  simp [card_perm_fixing s]

/-- Helper: count of `k`-element sets not overlapping `s`. -/
lemma card_compl_fin {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter fun x : Fin n => x ∉ s).card = n - s.card := by
  have heq : Finset.univ \ s = Finset.univ.filter (fun x : Fin n => x ∉ s) := by
    ext x; simp
  rw [← heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Helper: sum of `fixC_rest s p` over `p` fixing `s`. -/
lemma sum_fix_rest_1 {n : ℕ} (s : Finset (Fin n)) (hs : s.card + 1 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (if ∀ i ∈ s, p i = i then ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 else 0) =
      ((n - s.card).factorial : ℂ) := by
  have hswap : ∀ p : Equiv.Perm (Fin n),
      (if ∀ i ∈ s, p i = i then ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 else 0) =
      ∑ k : Fin n, if k ∉ s ∧ (∀ i ∈ insert k s, p i = i) then (1 : ℂ) else 0 := fun p => by
    by_cases hp : ∀ i ∈ s, p i = i
    · rw [if_pos hp]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∉ s
      · by_cases hpk : p k = k
        · rw [if_pos ⟨hk, hpk⟩, if_pos ⟨hk, fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hpk
            · exact hp i hi⟩]
        · rw [if_neg (fun h => hpk h.2), if_neg (fun h => hpk (h.2 k (Finset.mem_insert_self k s)))]
      · simp [hk]
    · rw [if_neg hp]
      symm; refine Finset.sum_eq_zero fun k _ => if_neg fun ⟨_, h⟩ =>
        hp (fun i hi => h i (Finset.mem_insert_of_mem hi))
  simp_rw [hswap]; rw [Finset.sum_comm]
  have hterm : ∀ k : Fin n,
      ∑ p : Equiv.Perm (Fin n), (if k ∉ s ∧ (∀ i ∈ insert k s, p i = i) then (1 : ℂ) else 0) =
        if k ∉ s then ((n - (s.card + 1)).factorial : ℂ) else 0 := fun k => by
    by_cases hk : k ∉ s
    · rw [if_pos hk]
      simp_rw [show ∀ p : Equiv.Perm (Fin n),
        (k ∉ s ∧ ∀ i ∈ insert k s, p i = i) ↔ ∀ i ∈ insert k s, p i = i from fun _ => and_iff_right hk]
      rw [sum_ind_fix, Finset.card_insert_of_notMem hk]
    · simp [hk]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_compl_fin]
  have hf : (n - s.card).factorial = (n - s.card) * (n - (s.card + 1)).factorial := by
    have hsub : n - s.card = (n - (s.card + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  rw [hf]; push_cast; ring

/-- Helper: sum of `(fix_rest s p)^2` over `p` fixing `s` (valid when `s.card + 2 ≤ n`). -/
lemma sum_fix_rest_2 {n : ℕ} (s : Finset (Fin n)) (hs : s.card + 2 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (if ∀ i ∈ s, p i = i then
        (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) =
      2 * ((n - s.card).factorial : ℂ) := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (if ∀ i ∈ s, p i = i then
        (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) =
      (if ∀ i ∈ s, p i = i then
        ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 else 0) +
      ∑ k : Fin n, ∑ l : Fin n,
        if k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ (∀ i ∈ insert k (insert l s), p i = i) then (1 : ℂ) else 0 := by
    intro p
    by_cases hp : ∀ i ∈ s, p i = i
    · rw [if_pos hp, if_pos hp, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      have hsplit : ∀ k : Fin n,
          (∑ l : Fin n, (if k ∉ s ∧ p k = k then (1 : ℂ) else 0) *
                        (if l ∉ s ∧ p l = l then (1 : ℂ) else 0)) =
          (if k ∉ s ∧ p k = k then (1 : ℂ) else 0) +
          ∑ l : Fin n, if k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ (∀ i ∈ insert k (insert l s), p i = i) then (1 : ℂ) else 0 := by
        intro k
        have hdiag : (if k ∉ s ∧ p k = k then (1 : ℂ) else 0) =
            ∑ l : Fin n, if l = k ∧ k ∉ s ∧ p k = k then (1 : ℂ) else 0 := by
          have := Finset.sum_ite_eq' (Finset.univ : Finset (Fin n)) k (fun _ => if k ∉ s ∧ p k = k then (1 : ℂ) else 0)
          simp only [Finset.mem_univ, if_true] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => by by_cases hlk : l = k <;> simp [hlk]
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : l = k
        · subst hkl
          by_cases hk : l ∉ s <;> by_cases hpl : p l = l <;> simp [hk, hpl]
        · have hne : k ≠ l := Ne.symm hkl
          have hmem : ∀ (hpk : p k = k) (hpl : p l = l),
              ∀ i ∈ insert k (insert l s), p i = i := fun hpk hpl i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hpk
            · rcases Finset.mem_insert.mp hi with rfl | hi
              · exact hpl
              · exact hp i hi
          by_cases hk : k ∉ s <;> by_cases hl : l ∉ s <;> by_cases hpk : p k = k <;> by_cases hpl : p l = l
          · simp only [hkl, hne, hk, hl, hpk, hpl, not_false_eq_true,
              true_and, and_true, and_self, if_true, if_false, mul_one, zero_add,
              Finset.sum_ite_eq', Finset.mem_univ]
            rw [if_pos ⟨hne, hmem hpk hpl⟩]
          all_goals simp [hkl, hne, hk, hl, hpk, hpl]
      simp_rw [hsplit]
    · rw [if_neg hp, if_neg hp, zero_add]
      symm; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
        if_neg fun ⟨_, _, _, h⟩ => hp fun i hi => h i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [sum_fix_rest_1 s (by omega)]
  have h2 : ∑ p : Equiv.Perm (Fin n), ∑ k : Fin n, ∑ l : Fin n,
      (if k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ (∀ i ∈ insert k (insert l s), p i = i) then (1 : ℂ) else 0) =
      ((n - s.card).factorial : ℂ) := by
    rw [Finset.sum_comm]
    have hstep : ∀ k : Fin n,
        ∑ p : Equiv.Perm (Fin n), ∑ l : Fin n,
          (if k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ (∀ i ∈ insert k (insert l s), p i = i) then (1 : ℂ) else 0) =
        if k ∉ s then ((n - s.card - 1) * (n - (s.card + 2)).factorial : ℂ) else 0 := by
      intro k
      rw [Finset.sum_comm]
      by_cases hk : k ∉ s
      · rw [if_pos hk]
        have hlterm : ∀ l : Fin n,
            ∑ p : Equiv.Perm (Fin n),
              (if k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ (∀ i ∈ insert k (insert l s), p i = i) then (1 : ℂ) else 0) =
            if l ∉ insert k s then ((n - (s.card + 2)).factorial : ℂ) else 0 := by
          intro l
          by_cases hl : l ∉ insert k s
          · have hls : l ∉ s := fun h => hl (Finset.mem_insert_of_mem h)
            have hkl : k ≠ l := fun h => hl (h ▸ Finset.mem_insert_self k s)
            rw [if_pos hl]
            simp_rw [show ∀ p : Equiv.Perm (Fin n),
              (k ∉ s ∧ l ∉ s ∧ k ≠ l ∧ ∀ i ∈ insert k (insert l s), p i = i) ↔
              ∀ i ∈ insert k (insert l s), p i = i from fun _ =>
                ⟨fun h => h.2.2.2, fun h => ⟨hk, hls, hkl, h⟩⟩]
            rw [sum_ind_fix, Finset.card_insert_of_notMem (by simp [hkl, hk]),
                Finset.card_insert_of_notMem hls]
          · rw [if_neg hl]
            refine Finset.sum_eq_zero fun p _ => if_neg fun ⟨_, hls, hkl, _⟩ =>
              hl (by simp only [Finset.mem_insert, not_or] at *; tauto)
        simp_rw [hlterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [card_compl_fin, Finset.card_insert_of_notMem hk]
        have hsub : n - (s.card + 1) = n - s.card - 1 := by omega
        rw [hsub, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · rw [if_neg hk]
        exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun p _ => by simp [hk]
    simp_rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_compl_fin]
    have hf : (n - s.card).factorial = (n - s.card) * (n - s.card - 1) * (n - (s.card + 2)).factorial := by
      have h1 : n - s.card = (n - s.card - 1) + 1 := by omega
      have h2 : n - s.card - 1 = (n - (s.card + 2)) + 1 := by omega
      calc (n - s.card).factorial = ((n - s.card - 1) + 1).factorial := by rw [← h1]
        _ = ((n - s.card - 1) + 1) * (n - s.card - 1).factorial := Nat.factorial_succ _
        _ = (n - s.card) * ((n - (s.card + 2)) + 1).factorial := by rw [← h1, ← h2]
        _ = (n - s.card) * (((n - (s.card + 2)) + 1) * (n - (s.card + 2)).factorial) := by rw [Nat.factorial_succ]
        _ = (n - s.card) * (n - s.card - 1) * (n - (s.card + 2)).factorial := by rw [← h2]; ring
    have hc1 : ((n - s.card - 1 : ℕ) : ℂ) = (n : ℂ) - (s.card : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hc2 : ((n - s.card : ℕ) : ℂ) = (n : ℂ) - (s.card : ℂ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hf, Nat.cast_mul, Nat.cast_mul, hc1, hc2]; ring
  rw [h2]; ring

/-- Helper: sum of `fix_rest s p` over `p` swapping `(a, b)` and fixing `s`. -/
lemma sum_swap_fix_rest_1 {n : ℕ} (s : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) (hs : s.card + 3 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        ∑ k : Fin n, if k ∉ insert a (insert b s) ∧ p k = k then (1 : ℂ) else 0 else 0) =
      ((n - (s.card + 2)).factorial : ℂ) := by
  let t := insert a (insert b s)
  have ht_card : t.card = s.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]
  have hbij : ∀ f : Equiv.Perm (Fin n) → ℂ,
      ∑ p : Equiv.Perm (Fin n),
        (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then f (Equiv.swap a b * p) else 0) =
      ∑ q : Equiv.Perm (Fin n), (if ∀ i ∈ t, q i = i then f q else 0) := fun f => by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff : ((∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a) ↔ (∀ i ∈ t, (Equiv.swap a b * p) i = i) := by
      constructor
      · rintro ⟨hps, hpa, hpb⟩ i hi
        simp only [t, Finset.mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · simp [Equiv.Perm.mul_apply, hpa]
        · simp [Equiv.Perm.mul_apply, hpb]
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          simp [Equiv.Perm.mul_apply, hps i hi, Equiv.swap_apply_of_ne_of_ne hia hib]
      · intro hq
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          have hi' := hq i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
          simp only [Equiv.Perm.mul_apply] at hi'
          have := congr_arg (Equiv.swap a b) hi'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hia hib] at this
          exact this
        · have ha' := hq a (Finset.mem_insert_self a _)
          simp only [Equiv.Perm.mul_apply] at ha'
          have := congr_arg (Equiv.swap a b) ha'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
          exact this
        · have hb' := hq b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          simp only [Equiv.Perm.mul_apply] at hb'
          have := congr_arg (Equiv.swap a b) hb'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact this
    change (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then f (Equiv.swap a b * p) else 0) =
      if ∀ i ∈ t, (Equiv.swap a b * p) i = i then f (Equiv.swap a b * p) else 0
    exact if_congr hiff rfl rfl
  have heq_f : ∀ p : Equiv.Perm (Fin n),
      ∑ k : Fin n, (if k ∉ t ∧ p k = k then (1 : ℂ) else 0) =
      ∑ k : Fin n, (if k ∉ t ∧ (Equiv.swap a b * p) k = k then (1 : ℂ) else 0) := fun p => by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∉ t
    · have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a _)
      have hkb : k ≠ b := fun h => hk (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
      simp only [hk, true_and, Equiv.Perm.mul_apply]
      have hiff : p k = k ↔ Equiv.swap a b (p k) = k := by
        constructor
        · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne hka hkb]
        · intro h
          have := congr_arg (Equiv.swap a b) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hka hkb] at this
          exact this
      simp_rw [hiff]
    · simp [hk]
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        ∑ k : Fin n, if k ∉ insert a (insert b s) ∧ p k = k then (1 : ℂ) else 0 else 0) =
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        ∑ k : Fin n, if k ∉ t ∧ (Equiv.swap a b * p) k = k then (1 : ℂ) else 0 else 0) :=
    fun p => by congr 1; exact heq_f p
  simp_rw [hrewrite]
  rw [hbij (fun q => ∑ k : Fin n, if k ∉ t ∧ q k = k then (1 : ℂ) else 0),
      sum_fix_rest_1 t (by omega), ht_card]

/-- Helper: sum of `(fix_rest t p)^2` over `p` swapping `(a, b)` and fixing `s`. -/
lemma sum_swap_fix_rest_2 {n : ℕ} (s : Finset (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) (hs : s.card + 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        (∑ k : Fin n, if k ∉ insert a (insert b s) ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) =
      2 * ((n - (s.card + 2)).factorial : ℂ) := by
  let t := insert a (insert b s)
  have ht_card : t.card = s.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]
  have hbij : ∀ f : Equiv.Perm (Fin n) → ℂ,
      ∑ p : Equiv.Perm (Fin n),
        (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then f (Equiv.swap a b * p) else 0) =
      ∑ q : Equiv.Perm (Fin n), (if ∀ i ∈ t, q i = i then f q else 0) := fun f => by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff : ((∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a) ↔ (∀ i ∈ t, (Equiv.swap a b * p) i = i) := by
      constructor
      · rintro ⟨hps, hpa, hpb⟩ i hi
        simp only [t, Finset.mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · simp [Equiv.Perm.mul_apply, hpa]
        · simp [Equiv.Perm.mul_apply, hpb]
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          simp [Equiv.Perm.mul_apply, hps i hi, Equiv.swap_apply_of_ne_of_ne hia hib]
      · intro hq
        refine ⟨fun i hi => ?_, ?_, ?_⟩
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          have hi' := hq i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
          simp only [Equiv.Perm.mul_apply] at hi'
          have := congr_arg (Equiv.swap a b) hi'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hia hib] at this
          exact this
        · have ha' := hq a (Finset.mem_insert_self a _)
          simp only [Equiv.Perm.mul_apply] at ha'
          have := congr_arg (Equiv.swap a b) ha'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
          exact this
        · have hb' := hq b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          simp only [Equiv.Perm.mul_apply] at hb'
          have := congr_arg (Equiv.swap a b) hb'
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact this
    change (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then f (Equiv.swap a b * p) else 0) =
      if ∀ i ∈ t, (Equiv.swap a b * p) i = i then f (Equiv.swap a b * p) else 0
    exact if_congr hiff rfl rfl
  have heq_f : ∀ p : Equiv.Perm (Fin n),
      (∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0) ^ 2 =
      (∑ k : Fin n, if k ∉ t ∧ (Equiv.swap a b * p) k = k then (1 : ℂ) else 0) ^ 2 := fun p => by
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∉ t
    · have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a _)
      have hkb : k ≠ b := fun h => hk (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
      simp only [hk, true_and, Equiv.Perm.mul_apply]
      have hiff : p k = k ↔ Equiv.swap a b (p k) = k := by
        constructor
        · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne hka hkb]
        · intro h
          have := congr_arg (Equiv.swap a b) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hka hkb] at this
          exact this
      simp_rw [hiff]
    · simp [hk]
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        (∑ k : Fin n, if k ∉ insert a (insert b s) ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) =
      (if (∀ i ∈ s, p i = i) ∧ p a = b ∧ p b = a then
        (∑ k : Fin n, if k ∉ t ∧ (Equiv.swap a b * p) k = k then (1 : ℂ) else 0) ^ 2 else 0) :=
    fun p => by congr 1; exact heq_f p
  simp_rw [hrewrite]
  rw [hbij (fun q => (∑ k : Fin n, if k ∉ t ∧ q k = k then (1 : ℂ) else 0) ^ 2),
      sum_fix_rest_2 t (by omega), ht_card]

lemma sum_fix_1 {n : ℕ} (hn : 1 ≤ n) :
    ∑ p : Equiv.Perm (Fin n), fixC p = (n.factorial : ℂ) := by
  have h := sum_fix_rest_1 (n := n) ∅ (by simpa using hn)
  simpa [fixC] using h

lemma sum_fix_2 {n : ℕ} (hn : 2 ≤ n) :
    ∑ p : Equiv.Perm (Fin n), fixC p ^ 2 = 2 * (n.factorial : ℂ) := by
  have h := sum_fix_rest_2 (n := n) ∅ (by simpa using hn)
  simpa [fixC] using h

lemma sum_fix_3 {n : ℕ} (hn : 3 ≤ n) :
    ∑ p : Equiv.Perm (Fin n), fixC p ^ 3 = 5 * (n.factorial : ℂ) := by
  have hstep : ∀ p : Equiv.Perm (Fin n),
      fixC p ^ 3 = ∑ i : Fin n, (if p i = i then (1 : ℂ) else 0) * fixC p ^ 2 := fun p => by
    rw [pow_succ', ← Finset.sum_mul]; rfl
  simp_rw [hstep]; rw [Finset.sum_comm]
  have hterm : ∀ i : Fin n,
      ∑ p : Equiv.Perm (Fin n), (if p i = i then (1 : ℂ) else 0) * fixC p ^ 2 =
        5 * ((n - 1).factorial : ℂ) := fun i => by
    have hsplit : ∀ p : Equiv.Perm (Fin n),
        (if p i = i then (1 : ℂ) else 0) * fixC p ^ 2 =
        if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
          (1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 2
        else 0 := fun p => by
      by_cases hp : p i = i
      · simp only [hp, if_true, one_mul, Finset.mem_singleton, forall_eq]
        have hf : fixC p = 1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0 := by
          unfold fixC
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i)]
          simp only [Finset.mem_singleton, not_true_eq_false, false_and, if_false, zero_add, hp, if_true]
          congr 1; refine Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hf]; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by simp [Finset.mem_singleton]
      · simp [hp]
    simp_rw [hsplit]
    have hexp : ∀ p : Equiv.Perm (Fin n),
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
          (1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) =
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then (1 : ℂ) else 0) +
        2 * (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
              ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0 else 0) +
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
              (∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) := by
      intro p
      by_cases hp : ∀ j ∈ ({i} : Finset (Fin n)), p j = j
      · rw [if_pos hp, if_pos hp, if_pos hp, if_pos hp]; ring
      · rw [if_neg hp, if_neg hp, if_neg hp, if_neg hp]; ring
    simp_rw [hexp]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ind_fix, sum_fix_rest_1 {i} (by simp; omega), sum_fix_rest_2 {i} (by simp; omega)]
    simp; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : n.factorial = n * (n - 1).factorial := by
    calc n.factorial = ((n - 1) + 1).factorial := by rw [Nat.sub_add_cancel (by omega)]
      _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
      _ = n * (n - 1).factorial := by rw [Nat.sub_add_cancel (by omega)]
  rw [hf]; push_cast; ring

lemma sum_fix_4 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n), fixC p ^ 4 = 15 * (n.factorial : ℂ) := by
  -- Use f^4 = sum_i [p i = i] * (1 + r_i)^3, and expand r_i^3 using sum_fix_rest_3!
  have hrest3 : ∀ (s : Finset (Fin n)), s.card + 3 ≤ n →
      ∑ p : Equiv.Perm (Fin n),
        (if ∀ i ∈ s, p i = i then
          (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 3 else 0) =
        5 * ((n - s.card).factorial : ℂ) := fun s hs => by
    have hsplit : ∀ p : Equiv.Perm (Fin n),
        (if ∀ i ∈ s, p i = i then
          (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 3 else 0) =
        ∑ k : Fin n,
          if k ∉ s ∧ (∀ i ∈ insert k s, p i = i) then
            (1 + ∑ l : Fin n, if l ∉ insert k s ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0 := fun p => by
      by_cases hp : ∀ i ∈ s, p i = i
      · rw [if_pos hp, show (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 3 =
            (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) *
            (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 2 by ring, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∉ s
        · by_cases hpk : p k = k
          · have hins : ∀ i ∈ insert k s, p i = i := fun i hi => by
              rcases Finset.mem_insert.mp hi with rfl | hi
              · exact hpk
              · exact hp i hi
            rw [if_pos ⟨hk, hpk⟩, if_pos ⟨hk, hins⟩, one_mul]
            congr 1
            have hf : ∑ l : Fin n, (if l ∉ s ∧ p l = l then (1 : ℂ) else 0) =
                (if k ∉ s ∧ p k = k then (1 : ℂ) else 0) +
                ∑ l : Fin n, if l ∉ insert k s ∧ p l = l then (1 : ℂ) else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
                  ← Finset.add_sum_erase (s := Finset.univ) (f := fun l => if l ∉ insert k s ∧ p l = l then (1 : ℂ) else 0) (a := k) (Finset.mem_univ k)]
              simp only [Finset.mem_insert_self, not_true_eq_false, false_and, if_false, zero_add]
              congr 1; refine Finset.sum_congr rfl fun l hl => by
                simp [Finset.ne_of_mem_erase hl, Finset.mem_insert]
            rw [if_pos ⟨hk, hpk⟩] at hf; exact hf
          · simp [hk, hpk]
        · simp [hk]
      · rw [if_neg hp]
        symm; exact Finset.sum_eq_zero fun k _ => if_neg fun ⟨_, h⟩ =>
          hp fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp_rw [hsplit]; rw [Finset.sum_comm]
    have hterm : ∀ k : Fin n,
        ∑ p : Equiv.Perm (Fin n),
          (if k ∉ s ∧ (∀ i ∈ insert k s, p i = i) then
            (1 + ∑ l : Fin n, if l ∉ insert k s ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0) =
        if k ∉ s then 5 * ((n - (s.card + 1)).factorial : ℂ) else 0 := fun k => by
      by_cases hk : k ∉ s
      · rw [if_pos hk]
        simp only [hk, not_false_eq_true, true_and]
        let t := insert k s
        have ht : t.card = s.card + 1 := Finset.card_insert_of_notMem hk
        have hexp : ∀ p : Equiv.Perm (Fin n),
            (if ∀ i ∈ t, p i = i then
              (1 + ∑ l : Fin n, if l ∉ t ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0) =
            (if ∀ i ∈ t, p i = i then (1 : ℂ) else 0) +
            2 * (if ∀ i ∈ t, p i = i then
                  ∑ l : Fin n, if l ∉ t ∧ p l = l then (1 : ℂ) else 0 else 0) +
            (if ∀ i ∈ t, p i = i then
                  (∑ l : Fin n, if l ∉ t ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0) := by
          intro p
          by_cases hp : ∀ i ∈ t, p i = i
          · rw [if_pos hp, if_pos hp, if_pos hp, if_pos hp]; ring
          · rw [if_neg hp, if_neg hp, if_neg hp, if_neg hp]; ring
        have hstep : ∑ p : Equiv.Perm (Fin n),
            (if ∀ i ∈ insert k s, p i = i then
              (1 + ∑ l : Fin n, if l ∉ insert k s ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0) =
            ∑ p : Equiv.Perm (Fin n),
              ((if ∀ i ∈ t, p i = i then (1 : ℂ) else 0) +
               2 * (if ∀ i ∈ t, p i = i then ∑ l : Fin n, if l ∉ t ∧ p l = l then (1 : ℂ) else 0 else 0) +
               (if ∀ i ∈ t, p i = i then (∑ l : Fin n, if l ∉ t ∧ p l = l then (1 : ℂ) else 0) ^ 2 else 0)) :=
          Finset.sum_congr rfl fun p _ => hexp p
        rw [hstep]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_ind_fix, sum_fix_rest_1 t (by omega), sum_fix_rest_2 t (by omega), ht]; ring
      · rw [if_neg hk]; exact Finset.sum_eq_zero fun p _ => by simp [hk]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_compl_fin]
    have hf : (n - s.card).factorial = (n - s.card) * (n - (s.card + 1)).factorial := by
      have : n - s.card = (n - (s.card + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [hf]; push_cast; ring
  have hstep : ∀ p : Equiv.Perm (Fin n),
      fixC p ^ 4 = ∑ i : Fin n, (if p i = i then (1 : ℂ) else 0) * fixC p ^ 3 := fun p => by
    rw [pow_succ', ← Finset.sum_mul]; rfl
  simp_rw [hstep]; rw [Finset.sum_comm]
  have hterm : ∀ i : Fin n,
      ∑ p : Equiv.Perm (Fin n), (if p i = i then (1 : ℂ) else 0) * fixC p ^ 3 =
        15 * ((n - 1).factorial : ℂ) := fun i => by
    have hsplit : ∀ p : Equiv.Perm (Fin n),
        (if p i = i then (1 : ℂ) else 0) * fixC p ^ 3 =
        if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
          (1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 3
        else 0 := fun p => by
      by_cases hp : p i = i
      · simp only [hp, if_true, one_mul, Finset.mem_singleton, forall_eq]
        have hf : fixC p = 1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0 := by
          unfold fixC
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i)]
          simp only [Finset.mem_singleton, not_true_eq_false, false_and, if_false, zero_add, hp, if_true]
          congr 1; refine Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hf]; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by simp [Finset.mem_singleton]
      · simp [hp]
    simp_rw [hsplit]
    have hexp : ∀ p : Equiv.Perm (Fin n),
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
          (1 + ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 3 else 0) =
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then (1 : ℂ) else 0) +
        3 * (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
              ∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0 else 0) +
        3 * (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
              (∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) +
        (if ∀ j ∈ ({i} : Finset (Fin n)), p j = j then
              (∑ k : Fin n, if k ∉ ({i} : Finset (Fin n)) ∧ p k = k then (1 : ℂ) else 0) ^ 3 else 0) := by
      intro p
      by_cases hp : ∀ j ∈ ({i} : Finset (Fin n)), p j = j
      · rw [if_pos hp, if_pos hp, if_pos hp, if_pos hp, if_pos hp]; ring
      · rw [if_neg hp, if_neg hp, if_neg hp, if_neg hp, if_neg hp]; ring
    simp_rw [hexp]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ind_fix, sum_fix_rest_1 {i} (by simp; omega), sum_fix_rest_2 {i} (by simp; omega),
        hrest3 {i} (by simp; omega)]
    simp; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : n.factorial = n * (n - 1).factorial := by
    calc n.factorial = ((n - 1) + 1).factorial := by rw [Nat.sub_add_cancel (by omega)]
      _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
      _ = n * (n - 1).factorial := by rw [Nat.sub_add_cancel (by omega)]
  rw [hf]; push_cast; ring

lemma sum_twoCyc2_mul_pow {n : ℕ} (hn : 4 ≤ n) (d : ℕ) (hd : d ≤ 2) :
    ∑ p : Equiv.Perm (Fin n), twoCyc2 p * fixC p ^ d =
      (if d = 2 then 2 else 1) * (n.factorial : ℂ) := by
  have hstep : ∀ p : Equiv.Perm (Fin n),
      twoCyc2 p * fixC p ^ d =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ p i = j ∧ p j = i then
            (∑ k : Fin n, if k ∉ insert i (insert j (∅ : Finset (Fin n))) ∧ p k = k then (1 : ℂ) else 0) ^ d
          else 0 := fun p => by
    unfold twoCyc2; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≠ j ∧ p i = j ∧ p j = i
    · rw [if_pos h, if_pos h, one_mul]; congr 1
      have hpi : p i ≠ i := by rw [h.2.1]; exact Ne.symm h.1
      have hpj : p j ≠ j := by rw [h.2.2]; exact h.1
      unfold fixC
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i ∨ k = j
      · rcases hk with rfl | rfl <;> simp [hpi, hpj]
      · simp [hk]
    · simp [h]
  simp_rw [hstep]; rw [Finset.sum_comm]
  have hterm : ∀ i : Fin n,
      ∑ p : Equiv.Perm (Fin n), ∑ j : Fin n,
        (if i ≠ j ∧ p i = j ∧ p j = i then
          (∑ k : Fin n, if k ∉ insert i (insert j (∅ : Finset (Fin n))) ∧ p k = k then (1 : ℂ) else 0) ^ d
        else 0) =
      ((n - 1 : ℕ) * (if d = 2 then 2 else 1) * (n - 2).factorial : ℂ) := fun i => by
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin n,
        ∑ p : Equiv.Perm (Fin n),
          (if i ≠ j ∧ p i = j ∧ p j = i then
            (∑ k : Fin n, if k ∉ insert i (insert j (∅ : Finset (Fin n))) ∧ p k = k then (1 : ℂ) else 0) ^ d
          else 0) =
        if j ≠ i then (if d = 2 then 2 else 1) * ((n - 2).factorial : ℂ) else 0 := fun j => by
      by_cases hji : j ≠ i
      · have hij : i ≠ j := Ne.symm hji
        rw [if_pos hji]
        have hcond : ∀ p : Equiv.Perm (Fin n),
            (i ≠ j ∧ p i = j ∧ p j = i) ↔ ((∀ x ∈ (∅ : Finset (Fin n)), p x = x) ∧ p i = j ∧ p j = i) :=
          fun p => by simp [hij]
        simp_rw [hcond]
        interval_cases d
        · simp only [pow_zero, show (0 : ℕ) ≠ 2 by decide, if_false, one_mul]
          have := card_perm_fixing_swap (∅ : Finset (Fin n)) i j hij (Finset.notMem_empty _) (Finset.notMem_empty _)
          simpa using congr_arg (Nat.cast (R := ℂ)) this
        · simp only [pow_one, show (1 : ℕ) ≠ 2 by decide, if_false, one_mul]
          simpa using sum_swap_fix_rest_1 ∅ i j hij (Finset.notMem_empty _) (Finset.notMem_empty _) (by simp; omega)
        · simp only [if_true]
          simpa using sum_swap_fix_rest_2 ∅ i j hij (Finset.notMem_empty _) (Finset.notMem_empty _) (by simp; omega)
      · push_neg at hji; subst hji
        rw [if_neg (by simp)]; exact Finset.sum_eq_zero fun p _ => by simp
    simp_rw [hj, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin n => j ≠ i).card = n - 1 := by
      have := card_compl_fin ({i} : Finset (Fin n)); simpa using this
    rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    calc n.factorial = ((n - 1) + 1).factorial := by rw [← h1]
      _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
      _ = n * ((n - 2) + 1).factorial := by rw [← h1, ← h2]
      _ = n * (((n - 2) + 1) * (n - 2).factorial) := by rw [Nat.factorial_succ]
      _ = n * (n - 1) * (n - 2).factorial := by rw [← h2]; ring
  rw [hf]; push_cast; ring

lemma sum_twoCyc2_sq {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n), twoCyc2 p ^ 2 = 3 * (n.factorial : ℂ) := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      twoCyc2 p ^ 2 =
        2 * twoCyc2 p +
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
             k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j
          then (1 : ℂ) else 0 := fun p => by
    unfold twoCyc2; rw [sq, Finset.sum_mul]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, if i ≠ j ∧ p i = j ∧ p j = i then (1 : ℂ) else 0) *
          (∑ k : Fin n, ∑ l : Fin n, if k ≠ l ∧ p k = l ∧ p l = k then (1 : ℂ) else 0) =
        2 * (∑ j : Fin n, if i ≠ j ∧ p i = j ∧ p j = i then (1 : ℂ) else 0) +
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
             k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j
          then (1 : ℂ) else 0 := fun i => by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j ∧ p i = j ∧ p j = i
      · rw [if_pos hij, one_mul, mul_one]
        have hpair : ∑ k : Fin n, ∑ l : Fin n, (if k ≠ l ∧ p k = l ∧ p l = k then (1 : ℂ) else 0) =
            (∑ k : Fin n, ∑ l : Fin n,
              if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then (1 : ℂ) else 0) +
            ∑ k : Fin n, ∑ l : Fin n,
              if k ≠ l ∧ p k = l ∧ p l = k ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0 := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          by_cases h1 : k = i ∧ l = j
          · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
          · by_cases h2 : k = j ∧ l = i
            · rcases h2 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij.1]
            · by_cases hkl : k ≠ l ∧ p k = l ∧ p l = k
              · have hki : k ≠ i := fun h => h1 ⟨h, by rw [← hkl.2.1, h, hij.2.1]⟩
                have hkj : k ≠ j := fun h => h2 ⟨h, by rw [← hkl.2.1, h, hij.2.2]⟩
                have hli : l ≠ i := fun h => h2 ⟨by rw [← hkl.2.2, h, hij.2.1], h⟩
                have hlj : l ≠ j := fun h => h1 ⟨by rw [← hkl.2.2, h, hij.2.2], h⟩
                simp [h1, h2, hkl, hki, hkj, hli, hlj]
              · rw [if_neg hkl, if_neg (fun h => h.elim h1 h2), zero_add, if_neg (fun h => hkl ⟨h.1, h.2.1, h.2.2.1⟩)]
        rw [hpair]
        have h2 : ∑ k : Fin n, ∑ l : Fin n,
            (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then (1 : ℂ) else 0) = 2 := by
          have : ∀ k : Fin n, ∑ l : Fin n,
              (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then (1 : ℂ) else 0) =
              if k = i then 1 else if k = j then 1 else 0 := fun k => by
            by_cases hki : k = i
            · subst hki; simp [hij.1]
            · by_cases hkj : k = j
              · subst hkj; simp [Ne.symm hij.1]
              · simp [hki, hkj]
          simp_rw [this]
          have : ∑ k : Fin n, (if k = i then (1 : ℂ) else if k = j then 1 else 0) =
              (∑ k : Fin n, if k = i then (1 : ℂ) else 0) +
              (∑ k : Fin n, if k = j then (1 : ℂ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hki : k = i
            · subst hki; simp [hij.1]
            · by_cases hkj : k = j
              · rw [hkj]; simp [hij.1.symm]
              · simp [hki, hkj]
          rw [this]; simp; norm_num
        rw [h2]
        congr 1; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          simp only [hij.1, hij.2.1, hij.2.2, true_and, ne_eq, not_false_eq_true]
      · rw [if_neg hij, zero_mul, mul_zero, zero_add]
        exact (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
          if_neg fun h => hij ⟨h.1, h.2.1, h.2.2.1⟩).symm
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ p : Equiv.Perm (Fin n), twoCyc2 p = (n.factorial : ℂ) := by
    simpa using sum_twoCyc2_mul_pow hn 0 (by omega)
  rw [h1]
  have hdisj : ∑ p : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
          k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) = (n.factorial : ℂ) := by
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
            k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) =
        ((n - 1) * (n - 2) * (n - 3) * (n - 4).factorial : ℂ) := fun i => by
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ k : Fin n, ∑ l : Fin n,
          (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
              k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) =
          if j ≠ i then ((n - 2) * (n - 3) * (n - 4).factorial : ℂ) else 0 := fun j => by
        by_cases hji : j ≠ i
        · rw [if_pos hji, Finset.sum_comm]
          have hij : i ≠ j := Ne.symm hji
          have hk : ∀ k : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ l : Fin n,
              (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
                  k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) =
              if k ∉ ({i, j} : Finset (Fin n)) then ((n - 3) * (n - 4).factorial : ℂ) else 0 := fun k => by
            by_cases hks : k ∉ ({i, j} : Finset (Fin n))
            · rw [if_pos hks, Finset.sum_comm]
              have hki : k ≠ i := fun h => hks (by simp [h])
              have hkj : k ≠ j := fun h => hks (by simp [h])
              have hl : ∀ l : Fin n, ∑ p : Equiv.Perm (Fin n),
                  (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
                      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) =
                  if l ∉ ({i, j, k} : Finset (Fin n)) then ((n - 4).factorial : ℂ) else 0 := fun l => by
                by_cases hls : l ∉ ({i, j, k} : Finset (Fin n))
                · rw [if_pos hls]
                  have hli : l ≠ i := fun h => hls (by simp [h])
                  have hlj : l ≠ j := fun h => hls (by simp [h])
                  have hlk : l ≠ k := fun h => hls (by simp [h])
                  have hkl : k ≠ l := Ne.symm hlk
                  let s : Finset (Fin n) := {i, j, k, l}
                  have hs_card : s.card = 4 := by
                    simp [s, Finset.card_insert_of_notMem, hij, hki.symm, hkj.symm,
                      hli.symm, hlj.symm, hlk.symm]
                  have hcard : (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
                      p i = j ∧ p j = i ∧ p k = l ∧ p l = k).card = (n - 4).factorial := by
                    rw [← hs_card, ← card_perm_fixing s]
                    refine Finset.card_bij (fun p _ => Equiv.swap i j * (Equiv.swap k l * p)) ?_ ?_ ?_
                    · intro p hp
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                      intro x hx
                      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl | rfl
                      · simp [Equiv.Perm.mul_apply, hp.1, Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm]
                      · simp [Equiv.Perm.mul_apply, hp.2.1, Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm]
                      · simp [Equiv.Perm.mul_apply, hp.2.2.1, Equiv.swap_apply_of_ne_of_ne hki hkj]
                      · simp [Equiv.Perm.mul_apply, hp.2.2.2, Equiv.swap_apply_of_ne_of_ne hli hlj]
                    · intro p1 _ p2 _ h; exact mul_left_cancel (mul_left_cancel h)
                    · intro q hq
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                      refine ⟨Equiv.swap k l * (Equiv.swap i j * q), ?_, by
                        simp [← mul_assoc]⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      have hiq := hq i (by simp [s])
                      have hjq := hq j (by simp [s])
                      have hkq := hq k (by simp [s])
                      have hlq := hq l (by simp [s])
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · simp [Equiv.Perm.mul_apply, hiq, Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm]
                      · simp [Equiv.Perm.mul_apply, hjq, Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm]
                      · simp [Equiv.Perm.mul_apply, hkq, Equiv.swap_apply_of_ne_of_ne hki hkj]
                      · simp [Equiv.Perm.mul_apply, hlq, Equiv.swap_apply_of_ne_of_ne hli hlj]
                  have heq : ∀ p : Equiv.Perm (Fin n),
                      (if i ≠ j ∧ p i = j ∧ p j = i ∧ k ≠ l ∧ p k = l ∧ p l = k ∧
                          k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j then (1 : ℂ) else 0) =
                      if p i = j ∧ p j = i ∧ p k = l ∧ p l = k then (1 : ℂ) else 0 := fun p => by
                    simp [hij, hkl, hki, hkj, hli, hlj]
                  simp_rw [heq]; simp [hcard]
                · rw [if_neg hls]
                  refine Finset.sum_eq_zero fun p _ => if_neg fun ⟨_, _, _, hkl, _, _, _, _, hli, hlj⟩ =>
                    hls (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
              simp_rw [hl, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              have hc : (Finset.univ.filter fun l : Fin n => l ∉ ({i, j, k} : Finset (Fin n))).card = n - 3 := by
                rw [card_compl_fin]
                simp [Finset.card_insert_of_notMem, hij, hki.symm, hkj.symm]
              rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
            · rw [if_neg hks]
              refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun p _ =>
                if_neg fun ⟨_, _, _, _, _, _, hki, hkj, _, _⟩ =>
                  hks (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
          simp_rw [hk, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.univ.filter fun k : Fin n => k ∉ ({i, j} : Finset (Fin n))).card = n - 2 := by
            rw [card_compl_fin]; simp [hij]
          rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
        · push_neg at hji; subst hji
          rw [if_neg (by simp)]
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun p _ => by simp
      simp_rw [hj, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun j : Fin n => j ≠ i).card = n - 1 := by
        simpa using card_compl_fin ({i} : Finset (Fin n))
      rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hf : n.factorial = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      have h3 : n - 2 = (n - 3) + 1 := by omega
      have h4 : n - 3 = (n - 4) + 1 := by omega
      calc n.factorial = ((n - 1) + 1).factorial := by rw [← h1]
        _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
        _ = n * ((n - 2) + 1).factorial := by rw [← h1, ← h2]
        _ = n * (((n - 2) + 1) * (n - 2).factorial) := by rw [Nat.factorial_succ]
        _ = n * (n - 1) * ((n - 3) + 1).factorial := by rw [← h2, ← h3]; ring
        _ = n * (n - 1) * (((n - 3) + 1) * (n - 3).factorial) := by rw [Nat.factorial_succ]
        _ = n * (n - 1) * (n - 2) * ((n - 4) + 1).factorial := by rw [← h3, ← h4]; ring
        _ = n * (n - 1) * (n - 2) * (((n - 4) + 1) * (n - 4).factorial) := by rw [Nat.factorial_succ]
        _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by rw [← h4]; ring
    rw [hf]; repeat rw [Nat.cast_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hdisj]; ring

/-! ### 4. Explicit class-function formulas for all nine representations -/

def chiXFn {n : ℕ} (g : SignedPerm n) : ℂ :=
  ∑ i : Fin n, if g.perm i = i then unitC (g.sign i) else 0

def chiYFn {n : ℕ} (g : SignedPerm n) : ℂ :=
  ∑ i : Fin n, if g.perm i = i then unitC (g.sign i) * (fixC g.perm - 2) else 0

def chiW1Fn {n : ℕ} (g : SignedPerm n) : ℂ := fixC g.perm - 1

noncomputable def chiW2Fn {n : ℕ} (g : SignedPerm n) : ℂ :=
  fixC g.perm * (fixC g.perm - 1) / 2 + twoCyc2 g.perm / 2 - fixC g.perm

noncomputable def chiW3Fn {n : ℕ} (g : SignedPerm n) : ℂ :=
  (fixC g.perm - 1) * (fixC g.perm - 2) / 2 - twoCyc2 g.perm / 2

noncomputable def pairChar {n : ℕ} (g : SignedPerm n) (u : Bool) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then
      (if g.perm i = i ∧ g.perm j = j then
        (1 / 2 : ℂ) * unitC (g.sign i) * unitC (g.sign j)
       else if g.perm i = j ∧ g.perm j = i then
        (if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * unitC (g.sign i) * unitC (g.sign j)
       else 0)
    else 0

noncomputable def pairStdChar {n : ℕ} (g : SignedPerm n) (u : Bool) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then
      (if g.perm i = i ∧ g.perm j = j then
        (1 / 2 : ℂ) * unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 3)
       else if g.perm i = j ∧ g.perm j = i then
        (if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 1)
       else 0)
    else 0

lemma chi_inv_W1 {n : ℕ} (g : SignedPerm n) : chiW1Fn g⁻¹ = chiW1Fn g := by
  simp [chiW1Fn, sp_inv_perm, fixC_inv]

lemma chi_inv_W2 {n : ℕ} (g : SignedPerm n) : chiW2Fn g⁻¹ = chiW2Fn g := by
  simp [chiW2Fn, sp_inv_perm, fixC_inv, twoCyc2_inv]

lemma chi_inv_W3 {n : ℕ} (g : SignedPerm n) : chiW3Fn g⁻¹ = chiW3Fn g := by
  simp [chiW3Fn, sp_inv_perm, fixC_inv, twoCyc2_inv]

lemma pairChar_inv {n : ℕ} (g : SignedPerm n) (u : Bool) : pairChar g⁻¹ u = pairChar g u := by
  unfold pairChar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [if_pos hij, if_pos hij]
    simp only [sp_inv_perm, sp_inv_sign, unitC_inv, Equiv.Perm.inv_def]
    by_cases hf : g.perm i = i ∧ g.perm j = j
    · have h1s : g.perm.symm i = i := g.perm.symm_apply_eq.mpr hf.1.symm
      have h2s : g.perm.symm j = j := g.perm.symm_apply_eq.mpr hf.2.symm
      rw [if_pos ⟨h1s, h2s⟩, if_pos hf, h1s, h2s]
    · have hnf : ¬(g.perm.symm i = i ∧ g.perm.symm j = j) := fun ⟨h1, h2⟩ =>
        hf ⟨(g.perm.symm_apply_eq.mp h1).symm, (g.perm.symm_apply_eq.mp h2).symm⟩
      rw [if_neg hnf, if_neg hf]
      by_cases hs : g.perm i = j ∧ g.perm j = i
      · have h1s : g.perm.symm i = j := g.perm.symm_apply_eq.mpr hs.2.symm
        have h2s : g.perm.symm j = i := g.perm.symm_apply_eq.mpr hs.1.symm
        rw [if_pos ⟨h1s, h2s⟩, if_pos hs, h1s, h2s]; ring
      · have hns : ¬(g.perm.symm i = j ∧ g.perm.symm j = i) := fun ⟨h1, h2⟩ =>
          hs ⟨(g.perm.symm_apply_eq.mp h2).symm, (g.perm.symm_apply_eq.mp h1).symm⟩
        rw [if_neg hns, if_neg hs]
  · simp [hij]

lemma pairStdChar_inv {n : ℕ} (g : SignedPerm n) (u : Bool) : pairStdChar g⁻¹ u = pairStdChar g u := by
  unfold pairStdChar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [if_pos hij, if_pos hij]
    simp only [sp_inv_perm, sp_inv_sign, fixC_inv, unitC_inv, Equiv.Perm.inv_def]
    by_cases hf : g.perm i = i ∧ g.perm j = j
    · have h1s : g.perm.symm i = i := g.perm.symm_apply_eq.mpr hf.1.symm
      have h2s : g.perm.symm j = j := g.perm.symm_apply_eq.mpr hf.2.symm
      rw [if_pos ⟨h1s, h2s⟩, if_pos hf, h1s, h2s, ← Equiv.Perm.inv_def, fixC_inv]
    · have hnf : ¬(g.perm.symm i = i ∧ g.perm.symm j = j) := fun ⟨h1, h2⟩ =>
        hf ⟨(g.perm.symm_apply_eq.mp h1).symm, (g.perm.symm_apply_eq.mp h2).symm⟩
      rw [if_neg hnf, if_neg hf]
      by_cases hs : g.perm i = j ∧ g.perm j = i
      · have h1s : g.perm.symm i = j := g.perm.symm_apply_eq.mpr hs.2.symm
        have h2s : g.perm.symm j = i := g.perm.symm_apply_eq.mpr hs.1.symm
        rw [if_pos ⟨h1s, h2s⟩, if_pos hs, h1s, h2s, ← Equiv.Perm.inv_def, fixC_inv]; ring
      · have hns : ¬(g.perm.symm i = j ∧ g.perm.symm j = i) := fun ⟨h1, h2⟩ =>
          hs ⟨(g.perm.symm_apply_eq.mp h2).symm, (g.perm.symm_apply_eq.mp h1).symm⟩
        rw [if_neg hns, if_neg hs]
  · simp [hij]

/-! ### 5. Exact pointwise character identity `χ_X * χ_Y = ∑_{j=1}^7 χ_{W_j}` -/

lemma pointwise_char_id {n : ℕ} (g : SignedPerm n) :
    chiXFn g * chiYFn g =
      chiW1Fn g + chiW2Fn g + chiW3Fn g +
      pairChar g false + pairChar g true +
      pairStdChar g false + pairStdChar g true := by
  have hlhs : chiXFn g * chiYFn g =
      fixC g.perm * (fixC g.perm - 2) +
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ g.perm i = i ∧ g.perm j = j then
          unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 2)
        else 0 := by
    unfold chiXFn chiYFn
    rw [Finset.sum_mul]
    have hdiag : fixC g.perm * (fixC g.perm - 2) =
        ∑ i : Fin n, if g.perm i = i then (fixC g.perm - 2) else 0 := by
      unfold fixC; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by by_cases h : g.perm i = i <;> simp [h]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    by_cases hi : g.perm i = i
    · rw [if_pos hi, if_pos hi]
      have hs : ∑ j : Fin n, (if g.perm j = j then unitC (g.sign i) * (unitC (g.sign j) * (fixC g.perm - 2)) else 0) =
          (if g.perm i = i then unitC (g.sign i) * (unitC (g.sign i) * (fixC g.perm - 2)) else 0) +
          ∑ j : Fin n, if i ≠ j ∧ g.perm i = i ∧ g.perm j = j then
            unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 2) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.add_sum_erase (s := Finset.univ)
          (f := fun j => if i ≠ j ∧ g.perm i = i ∧ g.perm j = j then unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 2) else 0)
          (a := i) (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add]
        refine Finset.sum_congr rfl fun j hj => by
          simp [Ne.symm (Finset.ne_of_mem_erase hj), hi, mul_assoc]
      simpa [hi, ← mul_assoc, unitC_sq] using hs
    · simp [hi]
  have h123 : chiW1Fn g + chiW2Fn g + chiW3Fn g = fixC g.perm * (fixC g.perm - 2) := by
    unfold chiW1Fn chiW2Fn chiW3Fn; ring
  have h4567 : pairChar g false + pairChar g true + pairStdChar g false + pairStdChar g true =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ g.perm i = i ∧ g.perm j = j then
          unitC (g.sign i) * unitC (g.sign j) * (fixC g.perm - 2)
        else 0 := by
    unfold pairChar pairStdChar
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · by_cases hf : g.perm i = i ∧ g.perm j = j
      · simp [hij, hf]; ring
      · by_cases hs : g.perm i = j ∧ g.perm j = i
        · simp [hij, hf, hs]; ring
        · simp [hij, hf, hs]
    · simp [hij]
  rw [hlhs, ← h123, ← h4567]; ring

/-! ### 6. Trace computation helpers -/

lemma trace_fin_fun {α : Type*} [Fintype α] [DecidableEq α] (T : (α → ℂ) →ₗ[ℂ] (α → ℂ)) :
    LinearMap.trace ℂ (α → ℂ) T = ∑ a : α, T (Pi.single a 1) a := by
  let b := Pi.basisFun ℂ α
  rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, b]

lemma trace_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : V →ₗ[ℂ] V) (S : W →ₗ[ℂ] W) (e : V ≃ₗ[ℂ] W)
    (h : ∀ v, S (e v) = e (T v)) :
    LinearMap.trace ℂ V T = LinearMap.trace ℂ W S := by
  let bV := Module.finBasis ℂ V
  let bW := bV.map e
  rw [LinearMap.trace_eq_matrix_trace ℂ bV T, LinearMap.trace_eq_matrix_trace ℂ bW S,
      Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, bW, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [h (bV i), e.symm_apply_apply]

lemma trace_eq_of_equiv_sub {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : V →ₗ[ℂ] V) (S : W →ₗ[ℂ] W)
    (e : V ≃ W) (hadd : ∀ x y, e (x + y) = e x + e y)
    (hsmul : ∀ (c : ℂ) x, e (c • x) = c • e x)
    (h : ∀ v, S (e v) = e (T v)) :
    LinearMap.trace ℂ V T = LinearMap.trace ℂ W S :=
  let eL : V ≃ₗ[ℂ] W :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := hadd, map_smul' := hsmul }
  trace_eq_of_equiv T S eL h

lemma trace_of_compl {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W C : Submodule ℂ V) (hWC : IsCompl W C) (T : V →ₗ[ℂ] V)
    (hW : ∀ x ∈ W, T x ∈ W) (hC : ∀ x ∈ C, T x ∈ C) :
    LinearMap.trace ℂ V T =
      LinearMap.trace ℂ W (T.restrict hW) + LinearMap.trace ℂ C (T.restrict hC) := by
  let e : (↥W × ↥C) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W C hWC
  have hconj : e.symm.toLinearMap.comp (T.comp e.toLinearMap) =
      LinearMap.prodMap (T.restrict hW) (T.restrict hC) := by
    apply LinearMap.ext; rintro ⟨w, c⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
    change e (e.symm (T (w.1 + c.1))) = T w.1 + T c.1
    rw [e.apply_symm_apply, map_add]
  have htr : LinearMap.trace ℂ V T =
      LinearMap.trace ℂ (↥W × ↥C) (LinearMap.prodMap (T.restrict hW) (T.restrict hC)) := by
    rw [← hconj]
    exact (LinearMap.trace_conj' T e.symm).symm
  rw [htr]
  exact LinearMap.trace_prodMap' (T.restrict hW) (T.restrict hC)

lemma trace_of_proj {V U : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : V →ₗ[ℂ] V) (TU : U →ₗ[ℂ] U)
    (ι : U →ₗ[ℂ] V) (π : V →ₗ[ℂ] U)
    (hπi : ∀ u, π (ι u) = u)
    (hι_int : ∀ u, T (ι u) = ι (TU u))
    (hπ_int : ∀ v, π (T v) = TU (π v)) :
    LinearMap.trace ℂ V T =
      LinearMap.trace ℂ U TU +
      LinearMap.trace ℂ (LinearMap.ker π)
        (T.restrict fun v hv => by
          change π (T v) = 0; rw [hπ_int, show π v = 0 from hv, map_zero]) := by
  let W : Submodule ℂ V := LinearMap.range ι
  let C : Submodule ℂ V := LinearMap.ker π
  have hWC : IsCompl W C := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro v ⟨u, rfl⟩ hv
      have hu : u = 0 := by rw [← hπi u]; exact hv
      simp [hu]
    · rw [codisjoint_iff]; ext v; constructor
      · intro _; trivial
      · intro _
        refine Submodule.mem_sup.mpr ⟨ι (π v), ⟨π v, rfl⟩, v - ι (π v), ?_, by abel⟩
        change π (v - ι (π v)) = 0; rw [map_sub, hπi, sub_self]
  have hW : ∀ x ∈ W, T x ∈ W := by rintro _ ⟨u, rfl⟩; exact ⟨TU u, (hι_int u).symm⟩
  have hC : ∀ x ∈ C, T x ∈ C := fun v hv => by
    change π (T v) = 0; rw [hπ_int, show π v = 0 from hv, map_zero]
  rw [trace_of_compl W C hWC T hW hC]
  congr 1
  have hι_inj : Function.Injective ι := Function.LeftInverse.injective hπi
  let e : U ≃ₗ[ℂ] W := LinearEquiv.ofInjective ι hι_inj
  have hconj : e.symm.toLinearMap.comp ((T.restrict hW).comp e.toLinearMap) = TU := by
    apply LinearMap.ext; intro u; apply e.injective
    apply Subtype.ext
    change (e (e.symm ((T.restrict hW) (e u)))).1 = (e (TU u)).1
    rw [e.apply_symm_apply]
    exact hι_int u
  rw [← hconj]
  exact (LinearMap.trace_conj' (T.restrict hW) e.symm).symm

lemma char_repX {n : ℕ} (g : SignedPerm n) :
    (repX n).character g = chiXFn g := by
  change LinearMap.trace ℂ (Fin n → ℂ) (repX n g) = chiXFn g
  rw [trace_fin_fun]
  unfold chiXFn
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : g.perm.symm i = i ↔ g.perm i = i :=
    ⟨fun h => (g.perm.symm_apply_eq.mp h).symm,
     fun h => g.perm.symm_apply_eq.mpr h.symm⟩
  change unitC (g.sign (g.perm.symm i)) * (Pi.single (M := fun _ => ℂ) i (1 : ℂ) (g.perm.symm i)) = _
  rw [Pi.single_apply]
  by_cases hi : g.perm i = i
  · rw [if_pos (hiff.mpr hi), mul_one, hiff.mpr hi, if_pos hi]
  · rw [if_neg (mt hiff.mp hi), mul_zero, if_neg hi]

lemma char_repX_eq_fn {n : ℕ} (g : SignedPerm n) :
    (repX n).character g = ∑ i : Fin n, if g.perm i = i then unitC (g.sign i) else 0 :=
  char_repX g

lemma char_repY {n : ℕ} (hn : 2 ≤ n) (g : SignedPerm n) :
    (repY n).character g = chiYFn g := by
  let T : (Fin n × Fin n → ℂ) →ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun f p => unitC (g.sign (g.perm⁻¹ p.1)) * f (g.perm⁻¹ p.1, g.perm⁻¹ p.2)
      map_add' := fun _ _ => funext fun _ => by simp [mul_add]
      map_smul' := fun _ _ => funext fun _ => by simp [mul_left_comm] }
  have htrT : LinearMap.trace ℂ (Fin n × Fin n → ℂ) T =
      ∑ i : Fin n, if g.perm i = i then unitC (g.sign i) * fixC g.perm else 0 := by
    rw [trace_fin_fun, Fintype.sum_prod_type]
    have hsum : ∀ i : Fin n,
        ∑ j : Fin n, T (Pi.single (i, j) 1) (i, j) =
          if g.perm⁻¹ i = i then unitC (g.sign (g.perm⁻¹ i)) * fixC g.perm else 0 := fun i => by
      have : ∀ j : Fin n, T (Pi.single (i, j) 1) (i, j) =
          if g.perm.symm i = i ∧ g.perm.symm j = j then unitC (g.sign (g.perm.symm i)) else 0 := fun j => by
        change unitC (g.sign (g.perm.symm i)) *
          (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ) (g.perm.symm i, g.perm.symm j)) = _
        simp only [Pi.single_apply, Prod.mk.injEq]
        by_cases h : g.perm.symm i = i ∧ g.perm.symm j = j <;> simp [h]
      simp_rw [this]
      by_cases hi : g.perm.symm i = i
      · simp only [Equiv.Perm.inv_def, hi, true_and, if_true]
        rw [← fixC_inv g.perm, fixC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : g.perm.symm j = j
        · simp [hj, Equiv.Perm.inv_def]
        · simp [hj, Equiv.Perm.inv_def]
      · simp [hi, Equiv.Perm.inv_def]
    simp_rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.Perm.inv_def]
    have hiff : g.perm.symm i = i ↔ g.perm i = i :=
      ⟨fun h => (g.perm.symm_apply_eq.mp h).symm,
       fun h => g.perm.symm_apply_eq.mpr h.symm⟩
    by_cases hi : g.perm i = i
    · rw [if_pos (hiff.mpr hi), if_pos hi, hiff.mpr hi]
    · rw [if_neg (mt hiff.mp hi), if_neg hi]
  -- Split off diagonal: Fin n × Fin n → ℂ = diag ⊕ mat0
  let π1 : (Fin n × Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f i => f (i, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι1 : (Fin n → ℂ) →ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun v p => if p.1 = p.2 then v p.1 else 0
      map_add' := fun _ _ => funext fun p => by by_cases h : p.1 = p.2 <;> simp [h]
      map_smul' := fun _ _ => funext fun p => by by_cases h : p.1 = p.2 <;> simp [h] }
  have h1 := trace_of_proj T (repX n g) ι1 π1
    (fun v => funext fun i => by simp [π1, ι1])
    (fun v => funext fun p => by
      change unitC (g.sign (g.perm⁻¹ p.1)) * (if g.perm⁻¹ p.1 = g.perm⁻¹ p.2 then v (g.perm⁻¹ p.1) else 0) =
        if p.1 = p.2 then unitC (g.sign (g.perm⁻¹ p.1)) * v (g.perm⁻¹ p.1) else 0
      by_cases h : p.1 = p.2
      · simp [h]
      · simp [h, g.perm⁻¹.injective.ne h])
    (fun f => funext fun i => rfl)
  -- Split row-constant from ker π1 (mat0)
  let hker1 : ∀ x ∈ LinearMap.ker π1, T x ∈ LinearMap.ker π1 := fun f hf => by
    funext i
    change unitC (g.sign (g.perm⁻¹ i)) * f (g.perm⁻¹ i, g.perm⁻¹ i) = 0
    have : ∀ j, f (j, j) = 0 := fun j => congr_fun hf j
    rw [this, mul_zero]
  let hn1 : ((n : ℂ) - 1) ≠ 0 := by
    have : (1 : ℕ) < n := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  let ι2 : (Fin n → ℂ) →ₗ[ℂ] LinearMap.ker π1 :=
    { toFun := fun v => ⟨fun p => if p.1 = p.2 then 0 else v p.1,
        by funext i; change (if i = i then (0 : ℂ) else v i) = 0; simp⟩
      map_add' := fun _ _ => Subtype.ext (funext fun p => by by_cases h : p.1 = p.2 <;> simp [h])
      map_smul' := fun _ _ => Subtype.ext (funext fun p => by by_cases h : p.1 = p.2 <;> simp [h]) }
  let π2 : LinearMap.ker π1 →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f i => ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, f.1 (i, j)
      map_add' := fun _ _ => funext fun i => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ => funext fun i => by simp [← Finset.mul_sum, mul_left_comm] }
  have hπ2ι2 : ∀ v : Fin n → ℂ, π2 (ι2 v) = v := fun v => funext fun i => by
    change ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, (if i = j then 0 else v i) = v i
    have hs : ∑ j : Fin n, (if i = j then (0 : ℂ) else v i) = ((n : ℂ) - 1) * v i := by
      have hsub : ∑ j : Fin n, (if i = j then (0 : ℂ) else v i) + v i = ∑ _j : Fin n, v i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (s := Finset.univ) (f := fun _ => v i) (a := i) (Finset.mem_univ i)]
        simp only [if_true, zero_add]
        have : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℂ) else v i) =
            ∑ _j ∈ Finset.univ.erase i, v i :=
          Finset.sum_congr rfl fun j hj => if_neg (Ne.symm (Finset.ne_of_mem_erase hj))
        rw [this]; ring
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
      linear_combination hsub
    rw [hs, inv_mul_cancel_left₀ hn1]
  have h2 := trace_of_proj (T.restrict hker1) (repX n g) ι2 π2 hπ2ι2
    (fun v => Subtype.ext (funext fun p => by
      change unitC (g.sign (g.perm⁻¹ p.1)) * (if g.perm⁻¹ p.1 = g.perm⁻¹ p.2 then 0 else v (g.perm⁻¹ p.1)) =
        if p.1 = p.2 then 0 else unitC (g.sign (g.perm⁻¹ p.1)) * v (g.perm⁻¹ p.1)
      by_cases h : p.1 = p.2
      · simp [h]
      · simp [h, g.perm⁻¹.injective.ne h]))
    (fun f => funext fun i => by
      change ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, unitC (g.sign (g.perm⁻¹ i)) * f.1 (g.perm⁻¹ i, g.perm⁻¹ j) =
        unitC (g.sign (g.perm⁻¹ i)) * (((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, f.1 (g.perm⁻¹ i, j))
      rw [← Finset.mul_sum,
          show (∑ j : Fin n, f.1 (g.perm⁻¹ i, g.perm⁻¹ j)) = ∑ j : Fin n, f.1 (g.perm⁻¹ i, j) from
            Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j))]
      ring)
  let heY : LinearMap.ker π2 ≃ₗ[ℂ] subY n :=
    { toFun := fun f => ⟨f.1.1, ⟨fun i => congr_fun f.1.2 i, fun i => by
        have h0 : ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, f.1.1 (i, j) = 0 := congr_fun f.2 i
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hn1)⟩⟩
      invFun := fun f => ⟨⟨f.1, funext f.2.1⟩, funext fun i => by
        change ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, f.1 (i, j) = 0; rw [f.2.2, mul_zero]⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htrY : LinearMap.trace ℂ (LinearMap.ker π2)
      ((T.restrict hker1).restrict fun v hv => by
        change π2 (T.restrict hker1 v) = 0
        funext i
        change ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, unitC (g.sign (g.perm⁻¹ i)) * v.1 (g.perm⁻¹ i, g.perm⁻¹ j) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp g.perm⁻¹ (fun j => v.1 (g.perm⁻¹ i, j))]
        have hv0 : ((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, v.1 (g.perm⁻¹ i, j) = 0 := congr_fun hv (g.perm⁻¹ i)
        rw [show ((n : ℂ) - 1)⁻¹ * (unitC (g.sign (g.perm⁻¹ i)) * ∑ j : Fin n, v.1 (g.perm⁻¹ i, j)) =
              unitC (g.sign (g.perm⁻¹ i)) * (((n : ℂ) - 1)⁻¹ * ∑ j : Fin n, v.1 (g.perm⁻¹ i, j)) by ring,
            hv0, mul_zero]) = (repY n).character g :=
    trace_eq_of_equiv_sub ((T.restrict hker1).restrict _) (repY n g)
      heY.toEquiv (fun x y => heY.map_add x y) (fun c x => heY.map_smul c x)
      (fun v => Subtype.ext (funext fun p => by
        dsimp only [heY, T, repY, LinearEquiv.coe_toEquiv, LinearEquiv.coe_mk,
          LinearMap.restrict_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]))
  rw [htrT, h2, htrY] at h1
  have hsum : chiYFn g = (∑ i : Fin n, if g.perm i = i then unitC (g.sign i) * fixC g.perm else 0) -
      2 * chiXFn g := by
    unfold chiYFn chiXFn; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by by_cases h : g.perm i = i <;> simp [h]; ring
  have hcx : LinearMap.trace ℂ (Fin n → ℂ) (repX n g) = chiXFn g := char_repX g
  rw [hcx] at h1
  rw [hsum]; linear_combination -h1

lemma char_repW1 {n : ℕ} (hn : 1 ≤ n) (g : SignedPerm n) :
    (repW1 n).character g = chiW1Fn g := by
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i => v (g.perm⁻¹ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htrT : LinearMap.trace ℂ (Fin n → ℂ) T = fixC g.perm := by
    rw [trace_fin_fun]
    have hfix : ∀ i : Fin n, T (Pi.single i 1) i = if g.perm⁻¹ i = i then 1 else 0 := fun i => by
      change Pi.single (M := fun _ => ℂ) i (1 : ℂ) (g.perm⁻¹ i) = _; rw [Pi.single_apply]
    simp_rw [hfix]; exact fixC_inv g.perm
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ι : ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c _ => c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => (n : ℂ)⁻¹ * ∑ i : Fin n, v i
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ => by simp [← Finset.mul_sum, mul_left_comm] }
  have h1 := trace_of_proj T LinearMap.id ι π
    (fun c => by
      change (n : ℂ)⁻¹ * ∑ _i : Fin n, c = c
      simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn0])
    (fun _ => rfl)
    (fun v => by
      change (n : ℂ)⁻¹ * ∑ i : Fin n, v (g.perm⁻¹ i) = (n : ℂ)⁻¹ * ∑ i : Fin n, v i
      rw [Equiv.sum_comp g.perm⁻¹ v])
  let he : LinearMap.ker π ≃ₗ[ℂ] subW1 n :=
    { toFun := fun v => ⟨v.1, (mul_eq_zero.mp v.2).resolve_left (inv_ne_zero hn0)⟩
      invFun := fun v => ⟨v.1, by change (n : ℂ)⁻¹ * ∑ i, v.1 i = 0; rw [v.2, mul_zero]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htr1 : LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1 := by simp
  have htrK : ∀ (hinv : ∀ x ∈ LinearMap.ker π, T x ∈ LinearMap.ker π),
      LinearMap.trace ℂ (LinearMap.ker π) (T.restrict hinv) = (repW1 n).character g := fun hinv =>
    trace_eq_of_equiv_sub (T.restrict hinv) (repW1 n g)
      he.toEquiv (fun x y => he.map_add x y) (fun c x => he.map_smul c x)
      (fun v => Subtype.ext (funext fun i => by
        dsimp only [he, T, repW1, LinearEquiv.coe_toEquiv, LinearEquiv.coe_mk,
          LinearMap.restrict_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]))
  rw [htrT, htr1, htrK] at h1
  unfold chiW1Fn; linear_combination -h1

/-- Helper: trace of signed pair action on symmetric (`u = false`) or skew (`u = true`)
hollow matrices. -/
lemma char_repW45 {n : ℕ} (g : SignedPerm n) (u : Bool) :
    (let V := if u then {f : Fin n × Fin n → ℂ // ∀ i j, f (j, i) = -f (i, j)}
              else {f : Fin n × Fin n → ℂ // (∀ i j, f (j, i) = f (i, j)) ∧ ∀ i, f (i, i) = 0}
     True) ∧
    (∀ (h : u = false), (repW4 n).character g = pairChar g false) ∧
    (∀ (h : u = true), (repW5 n).character g = pairChar g true) := by
  refine ⟨trivial, fun _ => ?_, fun _ => ?_⟩
  · let α := {p : Fin n × Fin n // p.1 < p.2}
    let e : (α → ℂ) ≃ₗ[ℂ] subW4 n :=
      { toFun := fun v => ⟨fun p =>
          if h : p.1 < p.2 then v ⟨p, h⟩
          else if h2 : p.2 < p.1 then v ⟨(p.2, p.1), h2⟩ else 0,
          ⟨fun i j => by
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, not_lt.mpr h.le]
            · simp
            · simp [h, not_lt.mpr h.le],
           fun i => by simp⟩⟩
        invFun := fun f p => f.1 p.1
        left_inv := fun v => funext fun p => by simp [p.2]
        right_inv := fun f => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h]
          · simp [f.2.2 i]
          · simp [not_lt.mpr h.le, h, f.2.1 i j])
        map_add' := fun x y => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, not_lt.mpr h.le]
          · simp
          · simp [h, not_lt.mpr h.le])
        map_smul' := fun c x => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, not_lt.mpr h.le]
          · simp
          · simp [h, not_lt.mpr h.le]) }
    let Tα : (α → ℂ) →ₗ[ℂ] (α → ℂ) := e.symm.toLinearMap.comp ((repW4 n g).comp e.toLinearMap)
    have htr : (repW4 n).character g = LinearMap.trace ℂ (α → ℂ) Tα :=
      (LinearMap.trace_conj' (repW4 n g) e.symm).symm
    rw [htr, trace_fin_fun]
    have hterm : ∀ a : α, Tα (Pi.single a 1) a =
        if (g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2) ∨
           (g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1)
        then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) else 0 := fun ⟨⟨i, j⟩, hij⟩ => by
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
        (if h : g.perm⁻¹ i < g.perm⁻¹ j then
           Pi.single (M := fun _ : α => ℂ) (⟨(i, j), hij⟩ : α) (1 : ℂ) (⟨(g.perm⁻¹ i, g.perm⁻¹ j), h⟩ : α)
         else if h2 : g.perm⁻¹ j < g.perm⁻¹ i then
           Pi.single (M := fun _ : α => ℂ) (⟨(i, j), hij⟩ : α) (1 : ℂ) (⟨(g.perm⁻¹ j, g.perm⁻¹ i), h2⟩ : α)
         else 0) = _
      by_cases h1 : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
      · rw [if_pos (Or.inl h1), dif_pos (by rw [h1.1, h1.2]; exact hij), Pi.single_apply]
        simp [h1]
      · by_cases h2 : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
        · rw [if_pos (Or.inr h2), dif_neg (by rw [h2.1, h2.2]; exact not_lt.mpr hij.le),
              dif_pos (by rw [h2.1, h2.2]; exact hij), Pi.single_apply]
          simp [h2]
        · rw [if_neg (by tauto)]
          by_cases hlt : g.perm⁻¹ i < g.perm⁻¹ j
          · rw [dif_pos hlt, Pi.single_apply, if_neg (fun he => h1 (by
              have := congr_arg Subtype.val he; simpa using this)), mul_zero]
          · rw [dif_neg hlt]
            by_cases hgt : g.perm⁻¹ j < g.perm⁻¹ i
            · rw [dif_pos hgt, Pi.single_apply, if_neg (fun he => h2 (by
                have := congr_arg Subtype.val he
                simp only [Prod.mk.injEq] at this
                exact ⟨this.2, this.1⟩)), mul_zero]
            · rw [dif_neg hgt, mul_zero]
    simp_rw [hterm]
    -- double sum over i ≠ j equals 2 * sum over i < j
    have h2 : 2 * ∑ a : α, (if (g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2) ∨
        (g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1)
        then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) else 0) =
        2 * pairChar g false := by
      have hL : 2 * ∑ a : α, (if (g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2) ∨
          (g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1)
          then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) else 0) =
          pairChar g⁻¹ false * 2 := by
        unfold pairChar
        rw [Finset.sum_mul]
        have hsym : ∀ i j : Fin n,
            (if i ≠ j then
              (if g⁻¹.perm i = i ∧ g⁻¹.perm j = j then (1 / 2 : ℂ) * unitC (g⁻¹.sign i) * unitC (g⁻¹.sign j)
               else if g⁻¹.perm i = j ∧ g⁻¹.perm j = i then (1 / 2 : ℂ) * unitC (g⁻¹.sign i) * unitC (g⁻¹.sign j)
               else 0) else 0) * 2 =
            if i ≠ j ∧ ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) ∨ (g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i))
            then unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) else 0 := fun i j => by
          simp only [sp_inv_perm, sp_inv_sign, unitC_inv]
          by_cases hij : i ≠ j
          · by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
            · simp [hij, hf]; ring
            · by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
              · simp [hij, hf, hs]; ring
              · rw [if_pos hij, if_neg hf, if_neg hs, zero_mul]
                exact (if_neg fun h => h.2.elim hf hs).symm
          · simp [hij]
        simp_rw [Finset.sum_mul]
        refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hsym i j).symm)
        let F : Fin n × Fin n → ℂ := fun p =>
          if p.1 ≠ p.2 ∧ ((g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2) ∨ (g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1))
          then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) else 0
        have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, F (i, j) = ∑ p : Fin n × Fin n, F p :=
          (Fintype.sum_prod_type F).symm
        change 2 * ∑ a : α, _ = ∑ i : Fin n, ∑ j : Fin n, F (i, j)
        rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
        have hgt_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p := by
          have : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p := by
            symm; refine Finset.sum_subset (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact not_lt.mpr hp.le)
              fun p hp1 hp2 => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp1 hp2
                have heq : p.1 = p.2 := le_antisymm hp2 hp1
                simp [F, heq]
          rw [this]
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
            (fun p1 _ p2 _ h => Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
            (fun p _ => by
              dsimp only [F]
              have hne : p.1 ≠ p.2 ↔ p.2 ≠ p.1 := ne_comm
              have h1 : (g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2) ↔ (g.perm⁻¹ p.2 = p.2 ∧ g.perm⁻¹ p.1 = p.1) := and_comm
              have h2 : (g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1) ↔ (g.perm⁻¹ p.2 = p.1 ∧ g.perm⁻¹ p.1 = p.2) := and_comm
              simp only [hne, h1, h2]
              by_cases hc : p.2 ≠ p.1 ∧ ((g.perm⁻¹ p.2 = p.2 ∧ g.perm⁻¹ p.1 = p.1) ∨ (g.perm⁻¹ p.2 = p.1 ∧ g.perm⁻¹ p.1 = p.2))
              · rw [if_pos hc, if_pos hc, mul_comm]
              · rw [if_neg hc, if_neg hc])
        rw [hgt_eq, ← two_mul]
        congr 1
        exact (Finset.sum_congr rfl fun a _ => by simp [F, a.2.ne]).trans
          (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
            (p := fun p : Fin n × Fin n => p.1 < p.2) (fun p => by simp) F).symm
      rw [hL, pairChar_inv]; ring
    linear_combination h2 / 2
  · let α := {p : Fin n × Fin n // p.1 < p.2}
    let e : (α → ℂ) ≃ₗ[ℂ] subW5 n :=
      { toFun := fun v => ⟨fun p =>
          if h : p.1 < p.2 then v ⟨p, h⟩
          else if h2 : p.2 < p.1 then -v ⟨(p.2, p.1), h2⟩ else 0,
          fun i j => by
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, not_lt.mpr h.le]
            · simp
            · simp [h, not_lt.mpr h.le]⟩
        invFun := fun f p => f.1 p.1
        left_inv := fun v => funext fun p => by simp [p.2]
        right_inv := fun f => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h]
          · have h0 : f.1 (i, i) = -f.1 (i, i) := f.2 i i
            change (if h : i < i then _ else if h2 : i < i then _ else (0 : ℂ)) = f.1 (i, i)
            rw [dif_neg (lt_irrefl i), dif_neg (lt_irrefl i)]
            linear_combination -h0 / 2
          · simp [not_lt.mpr h.le, h, f.2 i j])
        map_add' := fun x y => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h]
          · simp
          · simp [h, not_lt.mpr h.le]; ring)
        map_smul' := fun c x => Subtype.ext (funext fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h]
          · simp
          · simp [h, not_lt.mpr h.le]) }
    let Tα : (α → ℂ) →ₗ[ℂ] (α → ℂ) := e.symm.toLinearMap.comp ((repW5 n g).comp e.toLinearMap)
    have htr : (repW5 n).character g = LinearMap.trace ℂ (α → ℂ) Tα :=
      (LinearMap.trace_conj' (repW5 n g) e.symm).symm
    rw [htr, trace_fin_fun]
    have hterm : ∀ a : α, Tα (Pi.single a 1) a =
        if g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2
        then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2))
        else if g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1
        then -(unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)))
        else 0 := fun ⟨⟨i, j⟩, hij⟩ => by
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
        (if h : g.perm⁻¹ i < g.perm⁻¹ j then
           Pi.single (M := fun _ : α => ℂ) (⟨(i, j), hij⟩ : α) (1 : ℂ) (⟨(g.perm⁻¹ i, g.perm⁻¹ j), h⟩ : α)
         else if h2 : g.perm⁻¹ j < g.perm⁻¹ i then
           -Pi.single (M := fun _ : α => ℂ) (⟨(i, j), hij⟩ : α) (1 : ℂ) (⟨(g.perm⁻¹ j, g.perm⁻¹ i), h2⟩ : α)
         else 0) = _
      by_cases h1 : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
      · rw [if_pos h1, dif_pos (by rw [h1.1, h1.2]; exact hij), Pi.single_apply]; simp [h1]
      · rw [if_neg h1]
        by_cases h2 : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
        · rw [if_pos h2, dif_neg (by rw [h2.1, h2.2]; exact not_lt.mpr hij.le),
              dif_pos (by rw [h2.1, h2.2]; exact hij), Pi.single_apply]; simp [h2]
        · rw [if_neg h2]
          by_cases hlt : g.perm⁻¹ i < g.perm⁻¹ j
          · rw [dif_pos hlt, Pi.single_apply, if_neg (fun he => h1 (by
              have := congr_arg Subtype.val he; simpa using this)), mul_zero]
          · rw [dif_neg hlt]
            by_cases hgt : g.perm⁻¹ j < g.perm⁻¹ i
            · rw [dif_pos hgt, Pi.single_apply, if_neg (fun he => h2 (by
                have := congr_arg Subtype.val he; simp only [Prod.mk.injEq] at this
                exact ⟨this.2, this.1⟩)), neg_zero, mul_zero]
            · rw [dif_neg hgt, mul_zero]
    simp_rw [hterm]
    have h2 : 2 * ∑ a : α, (if g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2
        then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2))
        else if g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1
        then -(unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)))
        else 0) = 2 * pairChar g true := by
      have hL : 2 * ∑ a : α, (if g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2
          then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2))
          else if g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1
          then -(unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)))
          else 0) = pairChar g⁻¹ true * 2 := by
        unfold pairChar; rw [Finset.sum_mul]
        let F : Fin n × Fin n → ℂ := fun p =>
          if p.1 ≠ p.2 then
            (if g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2 then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2))
             else if g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1 then -(unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)))
             else 0)
          else 0
        have hsym : ∀ i j : Fin n,
            (if i ≠ j then
              (if g⁻¹.perm i = i ∧ g⁻¹.perm j = j then (1 / 2 : ℂ) * unitC (g⁻¹.sign i) * unitC (g⁻¹.sign j)
               else if g⁻¹.perm i = j ∧ g⁻¹.perm j = i then (-1 / 2 : ℂ) * unitC (g⁻¹.sign i) * unitC (g⁻¹.sign j)
               else 0) else 0) * 2 = F (i, j) := fun i j => by
          simp only [F, sp_inv_perm, sp_inv_sign, unitC_inv]
          by_cases hij : i ≠ j
          · by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
            · simp [hij, hf]; ring
            · by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
              · simp [hij, hf, hs]; ring
              · rw [if_pos hij, if_neg hf, if_neg hs, zero_mul]
                symm; rw [if_pos hij, if_neg hf, if_neg hs]
          · simp [hij]
        simp_rw [Finset.sum_mul]
        refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hsym i j).symm)
        change 2 * ∑ a : α, _ = ∑ i : Fin n, ∑ j : Fin n, F (i, j)
        rw [← Fintype.sum_prod_type F, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
        have hgt_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p := by
          have : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
              ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p := by
            symm; refine Finset.sum_subset (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact not_lt.mpr hp.le)
              fun p hp1 hp2 => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp1 hp2
                simp [F, le_antisymm hp1 hp2]
          rw [this]
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
            (fun p1 _ p2 _ h => Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
            (fun p _ => by
              dsimp only [F]
              by_cases hne : p.2 ≠ p.1
              · rw [if_pos hne, if_pos hne.symm]
                by_cases hf : g.perm⁻¹ p.2 = p.2 ∧ g.perm⁻¹ p.1 = p.1
                · rw [if_pos hf, if_pos ⟨hf.2, hf.1⟩]; ring
                · rw [if_neg hf, if_neg (fun h => hf ⟨h.2, h.1⟩)]
                  by_cases hs : g.perm⁻¹ p.2 = p.1 ∧ g.perm⁻¹ p.1 = p.2
                  · rw [if_pos hs, if_pos ⟨hs.2, hs.1⟩]; ring
                  · rw [if_neg hs, if_neg (fun h => hs ⟨h.2, h.1⟩)]
              · rw [if_neg hne, if_neg (mt Ne.symm hne)])
        rw [hgt_eq, ← two_mul]
        congr 1
        exact (Finset.sum_congr rfl fun a _ => by simp [F, a.2.ne]).trans
          (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
            (p := fun p : Fin n × Fin n => p.1 < p.2) (fun p => by simp) F).symm
      rw [hL, pairChar_inv]; ring
    linear_combination h2 / 2

lemma char_repW4 {n : ℕ} (g : SignedPerm n) : (repW4 n).character g = pairChar g false :=
  (char_repW45 g false).2.1 rfl

lemma char_repW5 {n : ℕ} (g : SignedPerm n) : (repW5 n).character g = pairChar g true :=
  (char_repW45 g true).2.2 rfl

lemma pairChar_one_false {n : ℕ} (p : Equiv.Perm (Fin n)) :
    pairChar ⟨fun _ => 1, p⟩ false = fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 := by
  unfold pairChar twoCyc2
  have heq : ∀ i j : Fin n,
      (if i ≠ j then
        (if p i = i ∧ p j = j then (1 / 2 : ℂ) * unitC 1 * unitC 1
         else if p i = j ∧ p j = i then (1 / 2 : ℂ) * unitC 1 * unitC 1
         else 0) else 0) =
      (1 / 2 : ℂ) * (if i ≠ j ∧ p i = i ∧ p j = j then 1 else 0) +
      (1 / 2 : ℂ) * (if i ≠ j ∧ p i = j ∧ p j = i then 1 else 0) := fun i j => by
    by_cases hij : i ≠ j
    · by_cases hf : p i = i ∧ p j = j
      · have hns : ¬(p i = j ∧ p j = i) := fun h => hij (hf.1.symm.trans h.1)
        simp [hij, hf, hns, unitC_one]
      · by_cases hs : p i = j ∧ p j = i
        · simp [hij, hf, hs, unitC_one]
        · simp [hij, hf, hs]
    · simp [hij]
  have hrew : pairChar ⟨fun _ => 1, p⟩ false =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / 2 : ℂ) * (if i ≠ j ∧ p i = i ∧ p j = j then 1 else 0) +
         (1 / 2 : ℂ) * (if i ≠ j ∧ p i = j ∧ p j = i then 1 else 0)) := by
    unfold pairChar
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => heq i j
  unfold pairChar at hrew
  rw [hrew]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  have hf2 : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) =
      fixC p * (fixC p - 1) := by
    have : fixC p ^ 2 = fixC p + ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) := by
      unfold fixC; rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add]
      have hd : (if p i = i then (1 : ℂ) else 0) * (if p i = i then 1 else 0) = if p i = i then 1 else 0 := by
        by_cases h : p i = i <;> simp [h]
      rw [hd]; congr 1
      refine Finset.sum_congr rfl fun j hj => by
        simp [Ne.symm (Finset.ne_of_mem_erase hj)]
        by_cases hi : p i = i <;> by_cases hjj : p j = j <;> simp [hi, hjj]
    linear_combination -this
  rw [hf2]; ring

lemma pairChar_one_true {n : ℕ} (p : Equiv.Perm (Fin n)) :
    pairChar ⟨fun _ => 1, p⟩ true = fixC p * (fixC p - 1) / 2 - twoCyc2 p / 2 := by
  unfold pairChar twoCyc2
  have heq : ∀ i j : Fin n,
      (if i ≠ j then
        (if p i = i ∧ p j = j then (1 / 2 : ℂ) * unitC 1 * unitC 1
         else if p i = j ∧ p j = i then (-1 / 2 : ℂ) * unitC 1 * unitC 1
         else 0) else 0) =
      (1 / 2 : ℂ) * (if i ≠ j ∧ p i = i ∧ p j = j then 1 else 0) -
      (1 / 2 : ℂ) * (if i ≠ j ∧ p i = j ∧ p j = i then 1 else 0) := fun i j => by
    by_cases hij : i ≠ j
    · by_cases hf : p i = i ∧ p j = j
      · have hns : ¬(p i = j ∧ p j = i) := fun h => hij (hf.1.symm.trans h.1)
        simp [hij, hf, hns, unitC_one]
      · by_cases hs : p i = j ∧ p j = i
        · simp [hij, hf, hs, unitC_one]; ring
        · simp [hij, hf, hs]
    · simp [hij]
  have hrew : pairChar ⟨fun _ => 1, p⟩ true =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / 2 : ℂ) * (if i ≠ j ∧ p i = i ∧ p j = j then 1 else 0) -
         (1 / 2 : ℂ) * (if i ≠ j ∧ p i = j ∧ p j = i then 1 else 0)) := by
    unfold pairChar
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => heq i j
  unfold pairChar at hrew
  rw [hrew]
  simp_rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  have hf2 : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) =
      fixC p * (fixC p - 1) := by
    have : fixC p ^ 2 = fixC p + ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) := by
      unfold fixC; rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => if i ≠ j ∧ p i = i ∧ p j = j then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add]
      have hd : (if p i = i then (1 : ℂ) else 0) * (if p i = i then 1 else 0) = if p i = i then 1 else 0 := by
        by_cases h : p i = i <;> simp [h]
      rw [hd]; congr 1
      refine Finset.sum_congr rfl fun j hj => by
        simp [Ne.symm (Finset.ne_of_mem_erase hj)]
        by_cases hi : p i = i <;> by_cases hjj : p j = j <;> simp [hi, hjj]
    linear_combination -this
  rw [hf2]; ring

lemma char_repW2 {n : ℕ} (hn : 3 ≤ n) (g : SignedPerm n) :
    (repW2 n).character g = chiW2Fn g := by
  let g0 : SignedPerm n := ⟨fun _ => 1, g.perm⟩
  let T : subW4 n →ₗ[ℂ] subW4 n := repW4 n g0
  let TP : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i => v (g.perm⁻¹ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htrTP : LinearMap.trace ℂ (Fin n → ℂ) TP = fixC g.perm := by
    rw [trace_fin_fun]
    have : ∀ i : Fin n, TP (Pi.single i 1) i = if g.perm⁻¹ i = i then 1 else 0 := fun i => by
      change Pi.single (M := fun _ => ℂ) i (1 : ℂ) (g.perm⁻¹ i) = _; rw [Pi.single_apply]
    simp_rw [this]; exact fixC_inv g.perm
  have hn2 : ((n : ℂ) - 2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 < n by omega).ne')
  have hn1 : (2 * ((n : ℂ) - 1)) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show 1 < n by omega).ne'))
  let ι : (Fin n → ℂ) →ₗ[ℂ] subW4 n :=
    { toFun := fun v => ⟨fun p => if p.1 = p.2 then 0 else v p.1 + v p.2,
        ⟨fun i j => by by_cases h : i = j <;> simp [h, Ne.symm, add_comm],
         fun i => by simp⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun ⟨i, j⟩ => by by_cases h : i = j <;> simp [h]; ring)
      map_smul' := fun _ _ => Subtype.ext (funext fun ⟨i, j⟩ => by by_cases h : i = j <;> simp [h, mul_add]) }
  let π : subW4 n →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f i => ((n : ℂ) - 2)⁻¹ *
        ((∑ j : Fin n, f.1 (i, j)) - (2 * ((n : ℂ) - 1))⁻¹ * ∑ a : Fin n, ∑ b : Fin n, f.1 (a, b))
      map_add' := fun x y => funext fun i => by
        simp only [Pi.add_apply]
        change ((n : ℂ) - 2)⁻¹ * ((∑ j, (x.1 (i, j) + y.1 (i, j))) -
            (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, (x.1 (a, b) + y.1 (a, b))) = _
        simp_rw [Finset.sum_add_distrib]; ring
      map_smul' := fun c x => funext fun i => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        change ((n : ℂ) - 2)⁻¹ * ((∑ j, c * x.1 (i, j)) -
            (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, c * x.1 (a, b)) =
          c * (((n : ℂ) - 2)⁻¹ * ((∑ j, x.1 (i, j)) -
            (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, x.1 (a, b)))
        simp_rw [← Finset.mul_sum]; ring }
  have hrow_ι : ∀ (v : Fin n → ℂ) (i : Fin n),
      ∑ j : Fin n, (ι v).1 (i, j) = ((n : ℂ) - 2) * v i + ∑ j : Fin n, v j := fun v i => by
    have : ∑ j : Fin n, (if i = j then (0 : ℂ) else v i + v j) + (v i + v i) =
        ∑ j : Fin n, (v i + v j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => v i + v j) (a := i) (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      have he : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℂ) else v i + v j) =
          ∑ j ∈ Finset.univ.erase i, (v i + v j) :=
        Finset.sum_congr rfl fun j hj => if_neg (Ne.symm (Finset.ne_of_mem_erase hj))
      rw [he]; ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    change ∑ j : Fin n, (if i = j then (0 : ℂ) else v i + v j) = _
    linear_combination this
  have hπi : ∀ v : Fin n → ℂ, π (ι v) = v := fun v => funext fun i => by
    change ((n : ℂ) - 2)⁻¹ * ((∑ j, (ι v).1 (i, j)) -
      (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, (ι v).1 (a, b)) = v i
    simp_rw [hrow_ι, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1n : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < n by omega).ne')
    field_simp [hn2, h1n]; ring
  have h1 := trace_of_proj T TP ι π hπi
    (fun v => Subtype.ext (funext fun ⟨i, j⟩ => by
      change unitC 1 * unitC 1 * (if g.perm⁻¹ i = g.perm⁻¹ j then 0 else v (g.perm⁻¹ i) + v (g.perm⁻¹ j)) =
        if i = j then 0 else v (g.perm⁻¹ i) + v (g.perm⁻¹ j)
      rw [unitC_one, one_mul, one_mul]
      by_cases h : i = j
      · simp [h]
      · simp [h, g.perm⁻¹.injective.ne h]))
    (fun f => funext fun i => by
      change ((n : ℂ) - 2)⁻¹ * ((∑ j, unitC 1 * unitC 1 * f.1 (g.perm⁻¹ i, g.perm⁻¹ j)) -
          (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, unitC 1 * unitC 1 * f.1 (g.perm⁻¹ a, g.perm⁻¹ b)) =
        ((n : ℂ) - 2)⁻¹ * ((∑ j, f.1 (g.perm⁻¹ i, j)) -
          (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, f.1 (a, b))
      simp only [unitC_one, one_mul]
      congr 2
      · exact Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j))
      · congr 1
        refine (Equiv.sum_comp g.perm⁻¹ (fun a => ∑ b, f.1 (a, g.perm⁻¹ b))).trans ?_
        exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp g.perm⁻¹ (fun b => f.1 (a, b)))
  have hker_iff : ∀ f : subW4 n, f ∈ LinearMap.ker π ↔ ∀ i : Fin n, ∑ j : Fin n, f.1 (i, j) = 0 := fun f => by
    constructor
    · intro hf i
      have hi_all : ∀ a : Fin n, (∑ j : Fin n, f.1 (a, j)) =
          (2 * ((n : ℂ) - 1))⁻¹ * ∑ a' : Fin n, ∑ b : Fin n, f.1 (a', b) := fun a => by
        have h0 := congr_fun hf a
        have := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hn2)
        linear_combination this
      have htot : ∑ a : Fin n, ∑ b : Fin n, f.1 (a, b) = 0 := by
        have hs : ∑ a : Fin n, ∑ b : Fin n, f.1 (a, b) =
            (n : ℂ) * ((2 * ((n : ℂ) - 1))⁻¹ * ∑ a' : Fin n, ∑ b : Fin n, f.1 (a', b)) := by
          conv_lhs => rw [show ∑ a : Fin n, ∑ b : Fin n, f.1 (a, b) =
            ∑ _a : Fin n, ((2 * ((n : ℂ) - 1))⁻¹ * ∑ a' : Fin n, ∑ b : Fin n, f.1 (a', b)) from
            Finset.sum_congr rfl fun a _ => hi_all a]
          simp [Finset.sum_const, nsmul_eq_mul]
        have hfact : (1 - (n : ℂ) * (2 * ((n : ℂ) - 1))⁻¹) ≠ 0 := by
          intro he
          have hmul : (2 * ((n : ℂ) - 1)) * (1 - (n : ℂ) * (2 * ((n : ℂ) - 1))⁻¹) = 0 := by rw [he, mul_zero]
          have hsimp : (2 * ((n : ℂ) - 1)) * (1 - (n : ℂ) * (2 * ((n : ℂ) - 1))⁻¹) = (n : ℂ) - 2 := by
            have h1n : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < n by omega).ne')
            field_simp [h1n]; ring
          exact hn2 (hsimp ▸ hmul)
        exact (mul_eq_zero.mp (show (1 - (n : ℂ) * (2 * ((n : ℂ) - 1))⁻¹) *
          ∑ a : Fin n, ∑ b : Fin n, f.1 (a, b) = 0 by linear_combination hs)).resolve_left hfact
      rw [hi_all i, htot, mul_zero]
    · intro hf; funext i
      change ((n : ℂ) - 2)⁻¹ * ((∑ j, f.1 (i, j)) - (2 * ((n : ℂ) - 1))⁻¹ * ∑ a, ∑ b, f.1 (a, b)) = 0
      simp [hf]
  let he : LinearMap.ker π ≃ₗ[ℂ] subW2 n :=
    { toFun := fun f => ⟨f.1.1, ⟨f.1.2.1, f.1.2.2, (hker_iff f.1).mp f.2⟩⟩
      invFun := fun f => ⟨⟨f.1, ⟨f.2.1, f.2.2.1⟩⟩, (hker_iff _).mpr f.2.2.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htrK : ∀ (hinv : ∀ x ∈ LinearMap.ker π, T x ∈ LinearMap.ker π),
      LinearMap.trace ℂ (LinearMap.ker π) (T.restrict hinv) = (repW2 n).character g := fun hinv =>
    trace_eq_of_equiv_sub (T.restrict hinv) (repW2 n g)
      he.toEquiv (fun x y => he.map_add x y) (fun c x => he.map_smul c x)
      (fun f => Subtype.ext (funext fun p => by
        change f.1.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2) =
          unitC 1 * unitC 1 * f.1.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2)
        simp [unitC_one]))
  have htrT : LinearMap.trace ℂ (subW4 n) T = fixC g.perm * (fixC g.perm - 1) / 2 + twoCyc2 g.perm / 2 :=
    (char_repW4 g0).trans (pairChar_one_false g.perm)
  rw [htrT, htrTP, htrK] at h1
  unfold chiW2Fn; linear_combination -h1

lemma char_repW3 {n : ℕ} (hn : 2 ≤ n) (g : SignedPerm n) :
    (repW3 n).character g = chiW3Fn g := by
  let g0 : SignedPerm n := ⟨fun _ => 1, g.perm⟩
  let T : subW5 n →ₗ[ℂ] subW5 n := repW5 n g0
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ι : subW1 n →ₗ[ℂ] subW5 n :=
    { toFun := fun v => ⟨fun p => v.1 p.1 - v.1 p.2, fun i j => by ring⟩
      map_add' := fun x y => Subtype.ext (funext fun ⟨i, j⟩ => by
        change (x.1 i + y.1 i) - (x.1 j + y.1 j) = (x.1 i - x.1 j) + (y.1 i - y.1 j); ring)
      map_smul' := fun c x => Subtype.ext (funext fun ⟨i, j⟩ => by
        change c * x.1 i - c * x.1 j = c * (x.1 i - x.1 j); ring) }
  let π : subW5 n →ₗ[ℂ] subW1 n :=
    { toFun := fun f => ⟨fun i => (n : ℂ)⁻¹ * ∑ j : Fin n, f.1 (i, j), by
        change ∑ i, (n : ℂ)⁻¹ * ∑ j, f.1 (i, j) = 0
        rw [← Finset.mul_sum]
        have hzero : ∑ i : Fin n, ∑ j : Fin n, f.1 (i, j) =
            -(∑ i : Fin n, ∑ j : Fin n, f.1 (i, j)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => f.2 j i
        rw [show ∑ i : Fin n, ∑ j : Fin n, f.1 (i, j) = 0 by linear_combination hzero / 2, mul_zero]⟩
      map_add' := fun x y => Subtype.ext (funext fun i => by
        change (n : ℂ)⁻¹ * ∑ j, (x.1 (i, j) + y.1 (i, j)) =
          (n : ℂ)⁻¹ * ∑ j, x.1 (i, j) + (n : ℂ)⁻¹ * ∑ j, y.1 (i, j)
        rw [Finset.sum_add_distrib, mul_add])
      map_smul' := fun c x => Subtype.ext (funext fun i => by
        change (n : ℂ)⁻¹ * ∑ j, c * x.1 (i, j) = c * ((n : ℂ)⁻¹ * ∑ j, x.1 (i, j))
        rw [← Finset.mul_sum]; ring) }
  have h1 := trace_of_proj T (repW1 n g) ι π
    (fun v => Subtype.ext (funext fun i => by
      change (n : ℂ)⁻¹ * ∑ j : Fin n, (v.1 i - v.1 j) = v.1 i
      rw [Finset.sum_sub_distrib, v.2, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]))
    (fun v => Subtype.ext (funext fun ⟨i, j⟩ => by
      change unitC 1 * unitC 1 * (v.1 (g.perm⁻¹ i) - v.1 (g.perm⁻¹ j)) =
        v.1 (g.perm⁻¹ i) - v.1 (g.perm⁻¹ j)
      simp [unitC_one]))
    (fun f => Subtype.ext (funext fun i => by
      change (n : ℂ)⁻¹ * ∑ j : Fin n, unitC 1 * unitC 1 * f.1 (g.perm⁻¹ i, g.perm⁻¹ j) =
        (n : ℂ)⁻¹ * ∑ j : Fin n, f.1 (g.perm⁻¹ i, j)
      simp only [unitC_one, one_mul]
      exact congr_arg _ (Equiv.sum_comp g.perm⁻¹ (fun j => f.1 (g.perm⁻¹ i, j)))))
  let he : LinearMap.ker π ≃ₗ[ℂ] subW3 n :=
    { toFun := fun f => ⟨f.1.1, ⟨f.1.2, fun i => by
        have hi : (n : ℂ)⁻¹ * ∑ j : Fin n, f.1.1 (i, j) = 0 := congr_fun (congr_arg Subtype.val f.2) i
        exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hn0)⟩⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, Subtype.ext (funext fun i => by
        change (n : ℂ)⁻¹ * ∑ j : Fin n, f.1 (i, j) = 0; rw [f.2.2, mul_zero])⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htrK : ∀ (hinv : ∀ x ∈ LinearMap.ker π, T x ∈ LinearMap.ker π),
      LinearMap.trace ℂ (LinearMap.ker π) (T.restrict hinv) = (repW3 n).character g := fun hinv =>
    trace_eq_of_equiv_sub (T.restrict hinv) (repW3 n g)
      he.toEquiv (fun x y => he.map_add x y) (fun c x => he.map_smul c x)
      (fun f => Subtype.ext (funext fun p => by
        change f.1.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2) =
          unitC 1 * unitC 1 * f.1.1 (g.perm⁻¹ p.1, g.perm⁻¹ p.2)
        simp [unitC_one]))
  have htrT : LinearMap.trace ℂ (subW5 n) T = fixC g.perm * (fixC g.perm - 1) / 2 - twoCyc2 g.perm / 2 :=
    (char_repW5 g0).trans (pairChar_one_true g.perm)
  have hw1 : LinearMap.trace ℂ (subW1 n) (repW1 n g) = chiW1Fn g := char_repW1 (by omega) g
  rw [htrT, hw1, htrK] at h1
  unfold chiW3Fn; unfold chiW1Fn at h1; linear_combination -h1

set_option maxHeartbeats 800000 in
lemma char_repW6 {n : ℕ} (hn : 3 ≤ n) (g : SignedPerm n) :
    (repW6 n).character g = pairStdChar g false := by
  let subT : Submodule ℂ ((Fin n × Fin n) × Fin n → ℂ) :=
    { carrier := {f | (∀ i j k, f ((j, i), k) = f ((i, j), k)) ∧
        (∀ i j k, (i = j ∨ k = i ∨ k = j) → f ((i, j), k) = 0)}
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun {a b} hx hy =>
        ⟨fun i j k => by show a ((j, i), k) + b ((j, i), k) = a ((i, j), k) + b ((i, j), k); rw [hx.1, hy.1],
         fun i j k h => by show a ((i, j), k) + b ((i, j), k) = 0; rw [hx.2 i j k h, hy.2 i j k h, add_zero]⟩
      smul_mem' := fun c x hx =>
        ⟨fun i j k => by show c * x ((j, i), k) = c * x ((i, j), k); rw [hx.1],
         fun i j k h => by show c * x ((i, j), k) = 0; rw [hx.2 i j k h, mul_zero]⟩ }
  let TT : subT →ₗ[ℂ] subT :=
    { toFun := fun f => ⟨fun q => unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        f.1 ((g.perm⁻¹ q.1.1, g.perm⁻¹ q.1.2), g.perm⁻¹ q.2),
        ⟨fun i j k => by dsimp only; rw [f.2.1]; ring,
         fun i j k h => by
           dsimp only
           have h' : g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j := by
             rcases h with h | h | h
             · exact Or.inl (congr_arg (⇑g.perm⁻¹) h)
             · exact Or.inr (Or.inl (congr_arg (⇑g.perm⁻¹) h))
             · exact Or.inr (Or.inr (congr_arg (⇑g.perm⁻¹) h))
           rw [f.2.2 _ _ _ h', mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  -- Trace of TT via basis {(i, j, k) | i < j ∧ k ≠ i ∧ k ≠ j}
  let β := {q : (Fin n × Fin n) × Fin n // q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2}
  let eT : (β → ℂ) ≃ₗ[ℂ] subT :=
    { toFun := fun v => ⟨fun q =>
        if h : q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2 then v ⟨q, h⟩
        else if h2 : q.1.2 < q.1.1 ∧ q.2 ≠ q.1.2 ∧ q.2 ≠ q.1.1 then v ⟨((q.1.2, q.1.1), q.2), h2⟩
        else 0,
        ⟨fun i j k => by
          rcases lt_trichotomy i j with h | rfl | h
          · by_cases hk1 : k = i <;> by_cases hk2 : k = j <;> simp [h, not_lt.mpr h.le, hk1, hk2]
          · simp
          · by_cases hk1 : k = i <;> by_cases hk2 : k = j <;> simp [h, not_lt.mpr h.le, hk1, hk2],
         fun i j k h => by
          rcases h with rfl | rfl | rfl <;> simp⟩⟩
      invFun := fun f q => f.1 q.1
      left_inv := fun v => funext fun q => by simp [q.2]
      right_inv := fun f => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k = i
          · rw [hk1]; simp [f.2.2 i j i (Or.inr (Or.inl rfl))]
          · by_cases hk2 : k = j
            · rw [hk2]; simp [f.2.2 i j j (Or.inr (Or.inr rfl))]
            · simp [h, hk1, hk2]
        · simp [f.2.2 i i k (Or.inl rfl)]
        · by_cases hk1 : k = i
          · rw [hk1]; simp [f.2.2 i j i (Or.inr (Or.inl rfl))]
          · by_cases hk2 : k = j
            · rw [hk2]; simp [f.2.2 i j j (Or.inr (Or.inr rfl))]
            · simp [not_lt.mpr h.le, h, hk1, hk2, f.2.1 i j k])
      map_add' := fun x y => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, hk1, hk2]
        · simp
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, not_lt.mpr h.le, hk1, hk2])
      map_smul' := fun c x => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, hk1, hk2]
        · simp
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, not_lt.mpr h.le, hk1, hk2]) }
  have htrTT : LinearMap.trace ℂ subT TT = pairStdChar g false + pairChar g false := by
    let Tβ : (β → ℂ) →ₗ[ℂ] (β → ℂ) := eT.symm.toLinearMap.comp (TT.comp eT.toLinearMap)
    rw [← LinearMap.trace_conj' TT eT.symm]
    change LinearMap.trace ℂ (β → ℂ) Tβ = _
    rw [trace_fin_fun]
    have hterm : ∀ q : β, Tβ (Pi.single q 1) q =
        if g.perm⁻¹ q.1.2 = q.1.2 ∧
           ((g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2) ∨
            (g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1))
        then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)) else 0 := by
      rintro ⟨⟨⟨i, j⟩, k⟩, hij, hki, hkj⟩
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
        (if h : g.perm⁻¹ i < g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j then
           Pi.single (M := fun _ : β => ℂ) (⟨((i, j), k), hij, hki, hkj⟩ : β) (1 : ℂ) (⟨((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k), h⟩ : β)
         else if h2 : g.perm⁻¹ j < g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i then
           Pi.single (M := fun _ : β => ℂ) (⟨((i, j), k), hij, hki, hkj⟩ : β) (1 : ℂ) (⟨((g.perm⁻¹ j, g.perm⁻¹ i), g.perm⁻¹ k), h2⟩ : β)
         else 0) = _
      by_cases hc : g.perm⁻¹ k = k ∧ ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) ∨ (g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i))
      · rw [if_pos hc]
        rcases hc.2 with h1 | h2
        · rw [dif_pos ⟨by rw [h1.1, h1.2]; exact hij, by rw [hc.1, h1.1]; exact hki, by rw [hc.1, h1.2]; exact hkj⟩,
              Pi.single_apply]
          simp [hc.1, h1]
        · rw [dif_neg (fun h => (not_lt.mpr hij.le) (by rw [h2.1, h2.2] at h; exact h.1)),
              dif_pos ⟨by rw [h2.1, h2.2]; exact hij, by rw [hc.1, h2.2]; exact hki, by rw [hc.1, h2.1]; exact hkj⟩,
              Pi.single_apply]
          simp [hc.1, h2]
      · rw [if_neg hc]
        by_cases h1 : g.perm⁻¹ i < g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j
        · rw [dif_pos h1, Pi.single_apply, if_neg (fun he => hc (by
            have := congr_arg Subtype.val he; simp only [Prod.mk.injEq] at this
            exact ⟨this.2, Or.inl this.1⟩)), mul_zero]
        · rw [dif_neg h1]
          by_cases h2 : g.perm⁻¹ j < g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i
          · rw [dif_pos h2, Pi.single_apply, if_neg (fun he => hc (by
              have := congr_arg Subtype.val he; simp only [Prod.mk.injEq] at this
              exact ⟨this.2, Or.inr ⟨this.1.2, this.1.1⟩⟩)), mul_zero]
          · rw [dif_neg h2, mul_zero]
    simp_rw [hterm]
    -- Compare 2 * sum over β with 2 * (pairStdChar g⁻¹ false + pairChar g⁻¹ false)
    have hsum_k : ∀ (i j : Fin n), i ≠ j →
        ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) →
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) = fixC g.perm - 2) ∧
        ((g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i) →
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) = fixC g.perm) := by
      intro i j hij
      constructor
      · intro hf
        rw [← fixC_inv g.perm, fixC]
        have : ∑ k : Fin n, (if g.perm⁻¹ k = k then (1 : ℂ) else 0) =
            (if g.perm⁻¹ i = i then 1 else 0) + (if g.perm⁻¹ j = j then 1 else 0) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
              ← add_assoc]
          congr 1
          rw [Finset.sum_filter,
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i),
              ← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun k => if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k then (1 : ℂ) else 0) (a := j) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [if_pos hf.1, if_pos hf.2] at this; linear_combination -this
      · intro hs
        rw [← fixC_inv g.perm, fixC]
        have hpi : g.perm⁻¹ i ≠ i := by rw [hs.1]; exact hij.symm
        have hpj : g.perm⁻¹ j ≠ j := by rw [hs.2]; exact hij
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl
          · rw [if_neg (fun h => h.1 rfl), if_neg hpi]
          · rw [if_neg (fun h => h.2.1 rfl), if_neg hpj]
        · push_neg at hk; simp [hk.1, hk.2]
    have h2 : 2 * ∑ q : β,
        (if g.perm⁻¹ q.1.2 = q.1.2 ∧
            ((g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2) ∨
             (g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1))
         then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)) else 0) =
        2 * (pairStdChar g⁻¹ false + pairChar g⁻¹ false) := by
      -- Sum over k first on both sides
      let α := {p : Fin n × Fin n // p.1 < p.2}
      let f_k : α → ℂ := fun a =>
        ∑ k : Fin n, if k ≠ a.1.1 ∧ k ≠ a.1.2 ∧ g.perm⁻¹ k = k ∧
          ((g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2) ∨
           (g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1))
        then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) else 0
      have hLHS : ∑ q : β,
          (if g.perm⁻¹ q.1.2 = q.1.2 ∧
              ((g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2) ∨
               (g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1))
           then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)) else 0) =
          ∑ a : α, f_k a := by
        let qf : (Fin n × Fin n) × Fin n → ℂ := fun q =>
          if q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2 then
            (if g.perm⁻¹ q.2 = q.2 ∧
                ((g.perm⁻¹ q.1.1 = q.1.1 ∧ g.perm⁻¹ q.1.2 = q.1.2) ∨
                 (g.perm⁻¹ q.1.1 = q.1.2 ∧ g.perm⁻¹ q.1.2 = q.1.1))
             then unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) else 0)
          else 0
        have h1 : ∑ q : β, (if g.perm⁻¹ q.1.2 = q.1.2 ∧
              ((g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2) ∨
               (g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1))
           then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)) else 0) =
           ∑ q : (Fin n × Fin n) × Fin n, qf q := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun q : (Fin n × Fin n) × Fin n => q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)]
          have hz0 : ∑ q ∈ Finset.univ.filter
              (fun q : (Fin n × Fin n) × Fin n => ¬(q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)), qf q = 0 :=
            Finset.sum_eq_zero fun q hq => if_neg (Finset.mem_filter.mp hq).2
          rw [hz0, add_zero]
          exact (Finset.sum_congr rfl fun q _ => by simp [qf, q.2]).trans
            (Finset.sum_subtype (Finset.univ.filter fun q : (Fin n × Fin n) × Fin n =>
              q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)
              (p := fun q : (Fin n × Fin n) × Fin n => q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)
              (fun _ => by simp) qf).symm
        rw [h1, Fintype.sum_prod_type]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin n × Fin n => p.1 < p.2)]
        have hz1 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2),
            ∑ k : Fin n, qf (p, k) = 0 :=
          Finset.sum_eq_zero fun p hp =>
            Finset.sum_eq_zero fun k _ => if_neg (fun h => (Finset.mem_filter.mp hp).2 h.1)
        rw [hz1, add_zero]
        have hstep : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ k : Fin n, qf (p, k) =
            ∑ k : Fin n, if k ≠ p.1 ∧ k ≠ p.2 ∧ g.perm⁻¹ k = k ∧
              ((g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2) ∨
               (g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1))
            then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) else 0 :=
          fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine Finset.sum_congr rfl fun k _ => by
              dsimp only [qf]
              by_cases h1 : k ≠ p.1 <;> by_cases h2 : k ≠ p.2 <;> by_cases h3 : g.perm⁻¹ k = k <;>
                simp [hp, h1, h2, h3]
        exact (Finset.sum_congr rfl hstep).trans
          (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
            (p := fun p : Fin n × Fin n => p.1 < p.2) (fun _ => by simp)
            (fun p => ∑ k : Fin n, if k ≠ p.1 ∧ k ≠ p.2 ∧ g.perm⁻¹ k = k ∧
              ((g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2) ∨
               (g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1))
            then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) else 0))
      rw [hLHS]
      -- Simplify f_k a using hsum_k
      have hfk_eq : ∀ a : α, f_k a =
          (if g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2 then
            unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) * (fixC g.perm - 2)
           else if g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1 then
            unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) * fixC g.perm
           else 0) := fun ⟨⟨i, j⟩, hij⟩ => by
        dsimp only [f_k]
        by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
        · rw [if_pos hf]
          have : ∑ k : Fin n, (if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k ∧
              ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) ∨ (g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i))
              then unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) else 0) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ)) *
              (unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j))) := by
            rw [Finset.sum_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by simp [hf]
          rw [this, (hsum_k i j hij.ne).1 hf]; ring
        · rw [if_neg hf]
          by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
          · rw [if_pos hs]
            have : ∑ k : Fin n, (if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k ∧
                ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) ∨ (g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i))
                then unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) else 0) =
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ)) *
                (unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j))) := by
              rw [Finset.sum_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by simp [hs]
            rw [this, (hsum_k i j hij.ne).2 hs]; ring
          · rw [if_neg hs]; exact Finset.sum_eq_zero fun k _ =>
              if_neg fun h => h.2.2.2.elim hf hs
      simp_rw [hfk_eq]
      let F : Fin n × Fin n → ℂ := fun p =>
        if p.1 ≠ p.2 then
          (if g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2 then
            unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) * (fixC g.perm - 2)
           else if g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1 then
            unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) * fixC g.perm
           else 0)
        else 0
      have hRHS : 2 * (pairStdChar g⁻¹ false + pairChar g⁻¹ false) = ∑ p : Fin n × Fin n, F p := by
        rw [Fintype.sum_prod_type]
        unfold pairStdChar pairChar
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [F, sp_inv_perm, sp_inv_sign, unitC_inv, fixC_inv]
        by_cases hij : i ≠ j
        · by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
          · simp [hij, hf]; ring
          · by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
            · simp [hij, hf, hs]; ring
            · simp only [hij, hf, hs, ne_eq, not_false_eq_true, not_true_eq_false, if_false, if_true, mul_zero, add_zero, zero_add]
        · simp [hij]
      rw [hRHS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
      have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p := by
        have : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p := by
          symm; refine Finset.sum_subset (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact not_lt.mpr hp.le)
            fun p hp1 hp2 => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp1 hp2
              simp [F, le_antisymm hp1 hp2]
        rw [this]
        refine Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
          (fun p1 _ p2 _ h => Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
          (fun p _ => by
            dsimp only [F]
            by_cases hne : p.2 ≠ p.1
            · rw [if_pos hne, if_pos hne.symm]
              by_cases hf : g.perm⁻¹ p.2 = p.2 ∧ g.perm⁻¹ p.1 = p.1
              · rw [if_pos hf, if_pos ⟨hf.2, hf.1⟩]; ring
              · rw [if_neg hf, if_neg (fun h => hf ⟨h.2, h.1⟩)]
                by_cases hs : g.perm⁻¹ p.2 = p.1 ∧ g.perm⁻¹ p.1 = p.2
                · rw [if_pos hs, if_pos ⟨hs.2, hs.1⟩]; ring
                · rw [if_neg hs, if_neg (fun h => hs ⟨h.2, h.1⟩)]
            · rw [if_neg hne, if_neg (mt Ne.symm hne)])
      rw [hgt, ← two_mul]; congr 1
      exact (Finset.sum_congr rfl fun a _ => by simp [F, a.2.ne]).trans
        (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
          (p := fun p : Fin n × Fin n => p.1 < p.2) (fun p => by simp) F).symm
    rw [pairStdChar_inv, pairChar_inv] at h2
    linear_combination h2 / 2
  have hn2 : ((n : ℂ) - 2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 < n by omega).ne')
  let ι : subW4 n →ₗ[ℂ] subT :=
    { toFun := fun h => ⟨fun q => if q.1.1 = q.1.2 ∨ q.2 = q.1.1 ∨ q.2 = q.1.2 then 0 else h.1 q.1,
        ⟨fun i j k => by
          dsimp only
          have : (j = i ∨ k = j ∨ k = i) ↔ (i = j ∨ k = i ∨ k = j) := by
            constructor <;> rintro (rfl | rfl | rfl) <;> tauto
          by_cases hc : i = j ∨ k = i ∨ k = j
          · rw [if_pos (this.mpr hc), if_pos hc]
          · rw [if_neg (mt this.mp hc), if_neg hc, h.2.1],
         fun i j k h0 => if_pos h0⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        by_cases hc : i = j ∨ k = i ∨ k = j <;> simp [hc])
      map_smul' := fun _ _ => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        by_cases hc : i = j ∨ k = i ∨ k = j <;> simp [hc]) }
  let π : subT →ₗ[ℂ] subW4 n :=
    { toFun := fun f => ⟨fun p => ((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, f.1 (p, k),
        ⟨fun i j => by dsimp only; congr 1; exact Finset.sum_congr rfl fun k _ => f.2.1 i j k,
         fun i => by dsimp only; simp [f.2.2 i i _ (Or.inl rfl)]⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun p => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, (x.1 (p, k) + y.1 (p, k)) =
          ((n : ℂ) - 2)⁻¹ * ∑ k, x.1 (p, k) + ((n : ℂ) - 2)⁻¹ * ∑ k, y.1 (p, k)
        rw [Finset.sum_add_distrib, mul_add])
      map_smul' := fun c x => Subtype.ext (funext fun p => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, c * x.1 (p, k) =
          c * (((n : ℂ) - 2)⁻¹ * ∑ k, x.1 (p, k))
        rw [← Finset.mul_sum]; ring) }
  have hπi : ∀ h : subW4 n, π (ι h) = h := fun h => Subtype.ext (funext fun ⟨i, j⟩ => by
    change ((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then 0 else h.1 (i, j)) = h.1 (i, j)
    by_cases hij : i = j
    · subst hij; simp [h.2.2 i]
    · have hs : ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) =
          ((n : ℂ) - 2) * h.1 (i, j) := by
        have htot : ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) +
            2 * h.1 (i, j) = (n : ℂ) * h.1 (i, j) := by
          have : ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) +
              (h.1 (i, j) + h.1 (i, j)) = ∑ _k : Fin n, h.1 (i, j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
                ← Finset.add_sum_erase (s := Finset.univ) (f := fun _ => h.1 (i, j)) (a := i) (Finset.mem_univ i),
                ← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun _ => h.1 (i, j)) (a := j)
                  (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
            simp only [true_or, or_true, if_true, zero_add]
            have he : ∑ k ∈ (Finset.univ.erase i).erase j,
                (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) =
                ∑ _k ∈ (Finset.univ.erase i).erase j, h.1 (i, j) :=
              Finset.sum_congr rfl fun k hk => by
                have hkj := (Finset.mem_erase.mp hk).1
                have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [hij, hki, hkj]
            rw [he]; ring
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          linear_combination this
        linear_combination htot
      rw [hs, inv_mul_cancel_left₀ hn2])
  have h1 := trace_of_proj TT (repW4 n g) ι π hπi
    (fun h => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          (if g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j then 0
           else h.1 (g.perm⁻¹ i, g.perm⁻¹ j)) =
        if i = j ∨ k = i ∨ k = j then 0
        else unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) * h.1 (g.perm⁻¹ i, g.perm⁻¹ j)
      have hiff : (g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j) ↔
          (i = j ∨ k = i ∨ k = j) := by
        simp [g.perm⁻¹.injective.eq_iff]
      by_cases hc : i = j ∨ k = i ∨ k = j
      · rw [if_pos (hiff.mpr hc), if_pos hc, mul_zero]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]))
    (fun f => by
      apply Subtype.ext; funext ⟨i, j⟩
      dsimp only [π, TT, LinearMap.coe_mk, AddHom.coe_mk]
      have hsc : ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k) =
          ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k) :=
        Equiv.sum_comp g.perm⁻¹ (fun k => f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k))
      rw [← Finset.mul_sum, hsc]
      change ((n : ℂ) - 2)⁻¹ * (unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k)) =
        unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          (((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k))
      ring)
  let he : LinearMap.ker π ≃ₗ[ℂ] subW6 n :=
    { toFun := fun f => ⟨f.1.1, ⟨f.1.2.1, f.1.2.2, fun i j =>
        (mul_eq_zero.mp (congr_fun (congr_arg Subtype.val f.2) (i, j))).resolve_left (inv_ne_zero hn2)⟩⟩
      invFun := fun f => ⟨⟨f.1, ⟨f.2.1, f.2.2.1⟩⟩, Subtype.ext (funext fun ⟨i, j⟩ => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, f.1 ((i, j), k) = 0; rw [f.2.2.2, mul_zero])⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htrK : ∀ (hinv : ∀ x ∈ LinearMap.ker π, TT x ∈ LinearMap.ker π),
      LinearMap.trace ℂ (LinearMap.ker π) (TT.restrict hinv) = (repW6 n).character g := fun hinv =>
    trace_eq_of_equiv_sub (TT.restrict hinv) (repW6 n g)
      he.toEquiv (fun x y => he.map_add x y) (fun c x => he.map_smul c x)
      (fun _ => Subtype.ext (funext fun _ => rfl))
  have hw4 : LinearMap.trace ℂ (subW4 n) (repW4 n g) = pairChar g false := char_repW4 g
  rw [htrTT, hw4, htrK] at h1
  linear_combination -h1

set_option maxHeartbeats 800000 in
lemma char_repW7 {n : ℕ} (hn : 3 ≤ n) (g : SignedPerm n) :
    (repW7 n).character g = pairStdChar g true := by
  let subT : Submodule ℂ ((Fin n × Fin n) × Fin n → ℂ) :=
    { carrier := {f | (∀ i j k, f ((j, i), k) = -f ((i, j), k)) ∧
        (∀ i j k, (i = j ∨ k = i ∨ k = j) → f ((i, j), k) = 0)}
      zero_mem' := ⟨fun _ _ _ => neg_zero.symm, fun _ _ _ _ => rfl⟩
      add_mem' := fun {a b} hx hy =>
        ⟨fun i j k => by show a ((j, i), k) + b ((j, i), k) = -(a ((i, j), k) + b ((i, j), k)); rw [hx.1, hy.1]; ring,
         fun i j k h => by show a ((i, j), k) + b ((i, j), k) = 0; rw [hx.2 i j k h, hy.2 i j k h, add_zero]⟩
      smul_mem' := fun c x hx =>
        ⟨fun i j k => by show c * x ((j, i), k) = -(c * x ((i, j), k)); rw [hx.1, mul_neg],
         fun i j k h => by show c * x ((i, j), k) = 0; rw [hx.2 i j k h, mul_zero]⟩ }
  let TT : subT →ₗ[ℂ] subT :=
    { toFun := fun f => ⟨fun q => unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)) *
        f.1 ((g.perm⁻¹ q.1.1, g.perm⁻¹ q.1.2), g.perm⁻¹ q.2),
        ⟨fun i j k => by dsimp only; rw [f.2.1]; ring,
         fun i j k h => by
           dsimp only
           have h' : g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j := by
             rcases h with h | h | h
             · exact Or.inl (congr_arg (⇑g.perm⁻¹) h)
             · exact Or.inr (Or.inl (congr_arg (⇑g.perm⁻¹) h))
             · exact Or.inr (Or.inr (congr_arg (⇑g.perm⁻¹) h))
           rw [f.2.2 _ _ _ h', mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by dsimp only; simp [mul_left_comm]) }
  let β := {q : (Fin n × Fin n) × Fin n // q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2}
  let eT : (β → ℂ) ≃ₗ[ℂ] subT :=
    { toFun := fun v => ⟨fun q =>
        if h : q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2 then v ⟨q, h⟩
        else if h2 : q.1.2 < q.1.1 ∧ q.2 ≠ q.1.2 ∧ q.2 ≠ q.1.1 then -v ⟨((q.1.2, q.1.1), q.2), h2⟩
        else 0,
        ⟨fun i j k => by
          rcases lt_trichotomy i j with h | rfl | h
          · by_cases hk1 : k = i <;> by_cases hk2 : k = j <;> simp [h, not_lt.mpr h.le, hk1, hk2]
          · simp
          · by_cases hk1 : k = i <;> by_cases hk2 : k = j <;> simp [h, not_lt.mpr h.le, hk1, hk2],
         fun i j k h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
      invFun := fun f q => f.1 q.1
      left_inv := fun v => funext fun q => by simp [q.2]
      right_inv := fun f => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k = i
          · rw [hk1]; simp [f.2.2 i j i (Or.inr (Or.inl rfl))]
          · by_cases hk2 : k = j
            · rw [hk2]; simp [f.2.2 i j j (Or.inr (Or.inr rfl))]
            · simp [h, hk1, hk2]
        · simp [f.2.2 i i k (Or.inl rfl)]
        · by_cases hk1 : k = i
          · rw [hk1]; simp [f.2.2 i j i (Or.inr (Or.inl rfl))]
          · by_cases hk2 : k = j
            · rw [hk2]; simp [f.2.2 i j j (Or.inr (Or.inr rfl))]
            · simp [not_lt.mpr h.le, h, hk1, hk2, f.2.1 i j k])
      map_add' := fun x y => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, hk1, hk2]
        · simp
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, not_lt.mpr h.le, hk1, hk2]; ring)
      map_smul' := fun c x => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        rcases lt_trichotomy i j with h | rfl | h
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, hk1, hk2]
        · simp
        · by_cases hk1 : k ≠ i <;> by_cases hk2 : k ≠ j <;> simp [h, not_lt.mpr h.le, hk1, hk2]) }
  have htrTT : LinearMap.trace ℂ subT TT = pairStdChar g true + pairChar g true := by
    let Tβ : (β → ℂ) →ₗ[ℂ] (β → ℂ) := eT.symm.toLinearMap.comp (TT.comp eT.toLinearMap)
    rw [← LinearMap.trace_conj' TT eT.symm]
    change LinearMap.trace ℂ (β → ℂ) Tβ = _
    rw [trace_fin_fun]
    have hterm : ∀ q : β, Tβ (Pi.single q 1) q =
        if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2
        then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2))
        else if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1
        then -(unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)))
        else 0 := by
      rintro ⟨⟨⟨i, j⟩, k⟩, hij, hki, hkj⟩
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
        (if h : g.perm⁻¹ i < g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j then
           Pi.single (M := fun _ : β => ℂ) (⟨((i, j), k), hij, hki, hkj⟩ : β) (1 : ℂ) (⟨((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k), h⟩ : β)
         else if h2 : g.perm⁻¹ j < g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i then
           -Pi.single (M := fun _ : β => ℂ) (⟨((i, j), k), hij, hki, hkj⟩ : β) (1 : ℂ) (⟨((g.perm⁻¹ j, g.perm⁻¹ i), g.perm⁻¹ k), h2⟩ : β)
         else 0) = _
      by_cases h1 : g.perm⁻¹ k = k ∧ g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
      · rw [if_pos h1, dif_pos ⟨by rw [h1.2.1, h1.2.2]; exact hij, by rw [h1.1, h1.2.1]; exact hki, by rw [h1.1, h1.2.2]; exact hkj⟩,
            Pi.single_apply]; simp [h1]
      · rw [if_neg h1]
        by_cases h2 : g.perm⁻¹ k = k ∧ g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
        · rw [if_pos h2, dif_neg (fun h => (not_lt.mpr hij.le) (by rw [h2.2.1, h2.2.2] at h; exact h.1)),
              dif_pos ⟨by rw [h2.2.1, h2.2.2]; exact hij, by rw [h2.1, h2.2.2]; exact hki, by rw [h2.1, h2.2.1]; exact hkj⟩,
              Pi.single_apply]; simp [h2]
        · rw [if_neg h2]
          by_cases ht1 : g.perm⁻¹ i < g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j
          · rw [dif_pos ht1, Pi.single_apply, if_neg (fun he => h1 (by
              have := congr_arg Subtype.val he; simp only [Prod.mk.injEq] at this
              exact ⟨this.2, this.1.1, this.1.2⟩)), mul_zero]
          · rw [dif_neg ht1]
            by_cases ht2 : g.perm⁻¹ j < g.perm⁻¹ i ∧ g.perm⁻¹ k ≠ g.perm⁻¹ j ∧ g.perm⁻¹ k ≠ g.perm⁻¹ i
            · rw [dif_pos ht2, Pi.single_apply, if_neg (fun he => h2 (by
                have := congr_arg Subtype.val he; simp only [Prod.mk.injEq] at this
                exact ⟨this.2, this.1.2, this.1.1⟩)), neg_zero, mul_zero]
            · rw [dif_neg ht2, mul_zero]
    simp_rw [hterm]
    have hsum_k : ∀ (i j : Fin n), i ≠ j →
        ((g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j) →
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) = fixC g.perm - 2) ∧
        ((g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i) →
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) = fixC g.perm) := by
      intro i j hij; constructor
      · intro hf
        rw [← fixC_inv g.perm, fixC]
        have : ∑ k : Fin n, (if g.perm⁻¹ k = k then (1 : ℂ) else 0) =
            (if g.perm⁻¹ i = i then 1 else 0) + (if g.perm⁻¹ j = j then 1 else 0) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
              ← add_assoc]
          congr 1; rw [Finset.sum_filter,
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun k => if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k then (1 : ℂ) else 0) (a := i) (Finset.mem_univ i),
              ← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun k => if k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k then (1 : ℂ) else 0) (a := j) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false, zero_add]
          refine Finset.sum_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
        rw [if_pos hf.1, if_pos hf.2] at this; linear_combination -this
      · intro hs
        rw [← fixC_inv g.perm, fixC]
        have hpi : g.perm⁻¹ i ≠ i := by rw [hs.1]; exact hij.symm
        have hpj : g.perm⁻¹ j ≠ j := by rw [hs.2]; exact hij
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl
          · rw [if_neg (fun h => h.1 rfl), if_neg hpi]
          · rw [if_neg (fun h => h.2.1 rfl), if_neg hpj]
        · push_neg at hk; simp [hk.1, hk.2]
    have h2 : 2 * ∑ q : β,
        (if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2
         then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2))
         else if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1
         then -(unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)))
         else 0) = 2 * (pairStdChar g⁻¹ true + pairChar g⁻¹ true) := by
      let α := {p : Fin n × Fin n // p.1 < p.2}
      let f_k : α → ℂ := fun a =>
        ∑ k : Fin n, if k ≠ a.1.1 ∧ k ≠ a.1.2 then
          (if g.perm⁻¹ k = k ∧ g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2
           then unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2))
           else if g.perm⁻¹ k = k ∧ g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1
           then -(unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)))
           else 0) else 0
      have hLHS : ∑ q : β,
          (if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2
           then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2))
           else if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1
           then -(unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)))
           else 0) = ∑ a : α, f_k a := by
        let qf : (Fin n × Fin n) × Fin n → ℂ := fun q =>
          if q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2 then
            (if g.perm⁻¹ q.2 = q.2 ∧ g.perm⁻¹ q.1.1 = q.1.1 ∧ g.perm⁻¹ q.1.2 = q.1.2
             then unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2))
             else if g.perm⁻¹ q.2 = q.2 ∧ g.perm⁻¹ q.1.1 = q.1.2 ∧ g.perm⁻¹ q.1.2 = q.1.1
             then -(unitC (g.sign (g.perm⁻¹ q.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.2)))
             else 0)
          else 0
        have h1 : ∑ q : β,
            (if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.1 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.2
             then unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2))
             else if g.perm⁻¹ q.1.2 = q.1.2 ∧ g.perm⁻¹ q.1.1.1 = q.1.1.2 ∧ g.perm⁻¹ q.1.1.2 = q.1.1.1
             then -(unitC (g.sign (g.perm⁻¹ q.1.1.1)) * unitC (g.sign (g.perm⁻¹ q.1.1.2)))
             else 0) = ∑ q : (Fin n × Fin n) × Fin n, qf q := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun q : (Fin n × Fin n) × Fin n => q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)]
          rw [Finset.sum_eq_zero (fun q hq => if_neg (Finset.mem_filter.mp hq).2), add_zero]
          exact (Finset.sum_congr rfl fun q _ => by simp [qf, q.2]).trans
            (Finset.sum_subtype (Finset.univ.filter fun q : (Fin n × Fin n) × Fin n =>
              q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)
              (p := fun q : (Fin n × Fin n) × Fin n => q.1.1 < q.1.2 ∧ q.2 ≠ q.1.1 ∧ q.2 ≠ q.1.2)
              (fun _ => by simp) qf).symm
        rw [h1, Fintype.sum_prod_type]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
        have hz1 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2),
            ∑ k : Fin n, qf (p, k) = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun k _ =>
            if_neg fun h => (Finset.mem_filter.mp hp).2 h.1
        rw [hz1, add_zero]
        have hstep : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            ∑ k : Fin n, qf (p, k) =
            ∑ k : Fin n, if k ≠ p.1 ∧ k ≠ p.2 then
              (if g.perm⁻¹ k = k ∧ g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2
               then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2))
               else if g.perm⁻¹ k = k ∧ g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1
               then -(unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)))
               else 0) else 0 :=
          fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine Finset.sum_congr rfl fun k _ => by
              dsimp only [qf]
              by_cases h1 : k ≠ p.1 <;> by_cases h2 : k ≠ p.2 <;> simp [hp, h1, h2]
        exact (Finset.sum_congr rfl hstep).trans
          (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
            (p := fun p : Fin n × Fin n => p.1 < p.2) (fun _ => by simp)
            (fun p => ∑ k : Fin n, if k ≠ p.1 ∧ k ≠ p.2 then
              (if g.perm⁻¹ k = k ∧ g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2
               then unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2))
               else if g.perm⁻¹ k = k ∧ g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1
               then -(unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)))
               else 0) else 0))
      rw [hLHS]
      have hfk_eq : ∀ a : α, f_k a =
          (if g.perm⁻¹ a.1.1 = a.1.1 ∧ g.perm⁻¹ a.1.2 = a.1.2 then
            unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) * (fixC g.perm - 2)
           else if g.perm⁻¹ a.1.1 = a.1.2 ∧ g.perm⁻¹ a.1.2 = a.1.1 then
            -(unitC (g.sign (g.perm⁻¹ a.1.1)) * unitC (g.sign (g.perm⁻¹ a.1.2)) * fixC g.perm)
           else 0) := fun ⟨⟨i, j⟩, hij⟩ => by
        dsimp only [f_k]
        by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
        · rw [if_pos hf]
          have : ∑ k : Fin n, (if k ≠ i ∧ k ≠ j then
              (if g.perm⁻¹ k = k ∧ g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j then unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j))
               else if g.perm⁻¹ k = k ∧ g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i then -(unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)))
               else 0) else 0) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ)) *
              (unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j))) := by
            rw [Finset.sum_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by
              by_cases h1 : k ≠ i
              · by_cases h2 : k ≠ j
                · by_cases h3 : g.perm⁻¹ k = k
                  · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h3, hf.1, hf.2⟩, if_pos ⟨h1, h2, h3⟩, one_mul]
                  · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => h3 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h3 h.2.2), zero_mul]
                · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2.1), zero_mul]
              · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), zero_mul]
          rw [this, (hsum_k i j hij.ne).1 hf]; ring
        · rw [if_neg hf]
          by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
          · rw [if_pos hs]
            have : ∑ k : Fin n, (if k ≠ i ∧ k ≠ j then
                (if g.perm⁻¹ k = k ∧ g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j then unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j))
                 else if g.perm⁻¹ k = k ∧ g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i then -(unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)))
                 else 0) else 0) =
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ g.perm⁻¹ k = k), (1 : ℂ)) *
                (-(unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)))) := by
              rw [Finset.sum_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by
                by_cases h1 : k ≠ i
                · by_cases h2 : k ≠ j
                  · by_cases h3 : g.perm⁻¹ k = k
                    · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => hf ⟨h.2.1, h.2.2⟩), if_pos ⟨h3, hs.1, hs.2⟩, if_pos ⟨h1, h2, h3⟩, one_mul]
                    · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => h3 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h3 h.2.2), zero_mul]
                  · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2.1), zero_mul]
                · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), zero_mul]
            rw [this, (hsum_k i j hij.ne).2 hs]; ring
          · rw [if_neg hs]; exact Finset.sum_eq_zero fun k _ => by
              by_cases h1 : k ≠ i
              · by_cases h2 : k ≠ j
                · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => hf ⟨h.2.1, h.2.2⟩), if_neg (fun h => hs ⟨h.2.1, h.2.2⟩)]
                · rw [if_neg (fun h => h2 h.2)]
              · rw [if_neg (fun h => h1 h.1)]
      simp_rw [hfk_eq]
      let F : Fin n × Fin n → ℂ := fun p =>
        if p.1 ≠ p.2 then
          (if g.perm⁻¹ p.1 = p.1 ∧ g.perm⁻¹ p.2 = p.2 then
            unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) * (fixC g.perm - 2)
           else if g.perm⁻¹ p.1 = p.2 ∧ g.perm⁻¹ p.2 = p.1 then
            -(unitC (g.sign (g.perm⁻¹ p.1)) * unitC (g.sign (g.perm⁻¹ p.2)) * fixC g.perm)
           else 0)
        else 0
      have hRHS : 2 * (pairStdChar g⁻¹ true + pairChar g⁻¹ true) = ∑ p : Fin n × Fin n, F p := by
        rw [Fintype.sum_prod_type]; unfold pairStdChar pairChar
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [F, sp_inv_perm, sp_inv_sign, unitC_inv, fixC_inv]
        by_cases hij : i ≠ j
        · by_cases hf : g.perm⁻¹ i = i ∧ g.perm⁻¹ j = j
          · simp [hij, hf]; ring
          · by_cases hs : g.perm⁻¹ i = j ∧ g.perm⁻¹ j = i
            · simp [hij, hf, hs]; ring
            · simp only [hij, hf, hs, ne_eq, not_false_eq_true, not_true_eq_false, if_false, if_true, mul_zero, add_zero, zero_add]
        · simp [hij]
      rw [hRHS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
      have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), F p := by
        have : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2), F p =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), F p := by
          symm; refine Finset.sum_subset (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact not_lt.mpr hp.le)
            fun p hp1 hp2 => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp1 hp2
              simp [F, le_antisymm hp1 hp2]
        rw [this]
        refine Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
          (fun p1 _ p2 _ h => Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
          (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
          (fun p _ => by
            dsimp only [F]
            by_cases hne : p.2 ≠ p.1
            · rw [if_pos hne, if_pos hne.symm]
              by_cases hf : g.perm⁻¹ p.2 = p.2 ∧ g.perm⁻¹ p.1 = p.1
              · rw [if_pos hf, if_pos ⟨hf.2, hf.1⟩]; ring
              · rw [if_neg hf, if_neg (fun h => hf ⟨h.2, h.1⟩)]
                by_cases hs : g.perm⁻¹ p.2 = p.1 ∧ g.perm⁻¹ p.1 = p.2
                · rw [if_pos hs, if_pos ⟨hs.2, hs.1⟩]; ring
                · rw [if_neg hs, if_neg (fun h => hs ⟨h.2, h.1⟩)]
            · rw [if_neg hne, if_neg (mt Ne.symm hne)])
      rw [hgt, ← two_mul]; congr 1
      exact (Finset.sum_congr rfl fun a _ => by simp [F, a.2.ne]).trans
        (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
          (p := fun p : Fin n × Fin n => p.1 < p.2) (fun p => by simp) F).symm
    rw [pairStdChar_inv, pairChar_inv] at h2
    linear_combination h2 / 2
  have hn2 : ((n : ℂ) - 2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 < n by omega).ne')
  let ι : subW5 n →ₗ[ℂ] subT :=
    { toFun := fun h => ⟨fun q => if q.1.1 = q.1.2 ∨ q.2 = q.1.1 ∨ q.2 = q.1.2 then 0 else h.1 q.1,
        ⟨fun i j k => by
          dsimp only
          have : (j = i ∨ k = j ∨ k = i) ↔ (i = j ∨ k = i ∨ k = j) := by
            constructor <;> rintro (rfl | rfl | rfl) <;> tauto
          by_cases hc : i = j ∨ k = i ∨ k = j
          · rw [if_pos (this.mpr hc), if_pos hc, neg_zero]
          · rw [if_neg (mt this.mp hc), if_neg hc, h.2],
         fun i j k h0 => if_pos h0⟩⟩
      map_add' := fun _ _ => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        by_cases hc : i = j ∨ k = i ∨ k = j <;> simp [hc])
      map_smul' := fun _ _ => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
        by_cases hc : i = j ∨ k = i ∨ k = j <;> simp [hc]) }
  let π : subT →ₗ[ℂ] subW5 n :=
    { toFun := fun f => ⟨fun p => ((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, f.1 (p, k),
        fun i j => by
          dsimp only; rw [← mul_neg]; congr 1
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => f.2.1 i j k⟩
      map_add' := fun x y => Subtype.ext (funext fun p => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, (x.1 (p, k) + y.1 (p, k)) =
          ((n : ℂ) - 2)⁻¹ * ∑ k, x.1 (p, k) + ((n : ℂ) - 2)⁻¹ * ∑ k, y.1 (p, k)
        rw [Finset.sum_add_distrib, mul_add])
      map_smul' := fun c x => Subtype.ext (funext fun p => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, c * x.1 (p, k) =
          c * (((n : ℂ) - 2)⁻¹ * ∑ k, x.1 (p, k))
        rw [← Finset.mul_sum]; ring) }
  have hπi : ∀ h : subW5 n, π (ι h) = h := fun h => Subtype.ext (funext fun ⟨i, j⟩ => by
    change ((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then 0 else h.1 (i, j)) = h.1 (i, j)
    by_cases hij : i = j
    · subst hij
      have h0 : h.1 (i, i) = 0 := by have := h.2 i i; linear_combination this / 2
      simp only [h0, true_or, if_true, Finset.sum_const_zero, mul_zero]
    · have hs : ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) =
          ((n : ℂ) - 2) * h.1 (i, j) := by
        have htot : ∑ k : Fin n, (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) +
            (h.1 (i, j) + h.1 (i, j)) = ∑ _k : Fin n, h.1 (i, j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
              ← Finset.add_sum_erase (s := Finset.univ) (f := fun _ => h.1 (i, j)) (a := i) (Finset.mem_univ i),
              ← Finset.add_sum_erase (s := Finset.univ.erase i) (f := fun _ => h.1 (i, j)) (a := j)
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          simp only [true_or, or_true, if_true, zero_add]
          have he : ∑ k ∈ (Finset.univ.erase i).erase j,
              (if i = j ∨ k = i ∨ k = j then (0 : ℂ) else h.1 (i, j)) =
              ∑ _k ∈ (Finset.univ.erase i).erase j, h.1 (i, j) :=
            Finset.sum_congr rfl fun k hk => by
              have hkj := (Finset.mem_erase.mp hk).1
              have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hij, hki, hkj]
          rw [he]; ring
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
        linear_combination htot
      rw [hs, inv_mul_cancel_left₀ hn2])
  have h1 := trace_of_proj TT (repW5 n g) ι π hπi
    (fun h => Subtype.ext (funext fun ⟨⟨i, j⟩, k⟩ => by
      change unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          (if g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j then 0
           else h.1 (g.perm⁻¹ i, g.perm⁻¹ j)) =
        if i = j ∨ k = i ∨ k = j then 0
        else unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) * h.1 (g.perm⁻¹ i, g.perm⁻¹ j)
      have hiff : (g.perm⁻¹ i = g.perm⁻¹ j ∨ g.perm⁻¹ k = g.perm⁻¹ i ∨ g.perm⁻¹ k = g.perm⁻¹ j) ↔
          (i = j ∨ k = i ∨ k = j) := by simp [g.perm⁻¹.injective.eq_iff]
      by_cases hc : i = j ∨ k = i ∨ k = j
      · rw [if_pos (hiff.mpr hc), if_pos hc, mul_zero]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]))
    (fun f => by
      apply Subtype.ext; funext ⟨i, j⟩
      dsimp only [π, TT, LinearMap.coe_mk, AddHom.coe_mk]
      have hsc : ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), g.perm⁻¹ k) =
          ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k) :=
        Equiv.sum_comp g.perm⁻¹ (fun k => f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k))
      rw [← Finset.mul_sum, hsc]
      change ((n : ℂ) - 2)⁻¹ * (unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k)) =
        unitC (g.sign (g.perm⁻¹ i)) * unitC (g.sign (g.perm⁻¹ j)) *
          (((n : ℂ) - 2)⁻¹ * ∑ k : Fin n, f.1 ((g.perm⁻¹ i, g.perm⁻¹ j), k))
      ring)
  let he : LinearMap.ker π ≃ₗ[ℂ] subW7 n :=
    { toFun := fun f => ⟨f.1.1, ⟨f.1.2.1, f.1.2.2, fun i j =>
        (mul_eq_zero.mp (congr_fun (congr_arg Subtype.val f.2) (i, j))).resolve_left (inv_ne_zero hn2)⟩⟩
      invFun := fun f => ⟨⟨f.1, ⟨f.2.1, f.2.2.1⟩⟩, Subtype.ext (funext fun ⟨i, j⟩ => by
        change ((n : ℂ) - 2)⁻¹ * ∑ k, f.1 ((i, j), k) = 0; rw [f.2.2.2, mul_zero])⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htrK : ∀ (hinv : ∀ x ∈ LinearMap.ker π, TT x ∈ LinearMap.ker π),
      LinearMap.trace ℂ (LinearMap.ker π) (TT.restrict hinv) = (repW7 n).character g := fun hinv =>
    trace_eq_of_equiv_sub (TT.restrict hinv) (repW7 n g)
      he.toEquiv (fun x y => he.map_add x y) (fun c x => he.map_smul c x)
      (fun _ => Subtype.ext (funext fun _ => rfl))
  have hw5 : LinearMap.trace ℂ (subW5 n) (repW5 n g) = pairChar g true := char_repW5 g
  rw [htrTT, hw5, htrK] at h1
  linear_combination -h1

end OMA_mo_322153_c2_aux

namespace OMA_mo_322153_c2_aux

/-! ### 7. Character inner products for all `n ≥ 4` -/

lemma sum_fix_0 {n : ℕ} : ∑ _p : Equiv.Perm (Fin n), (1 : ℂ) = (n.factorial : ℂ) := by
  simp [Fintype.card_perm]

lemma inner_unweighted {n : ℕ} (f h : Equiv.Perm (Fin n) → ℂ) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ *
      ∑ g : SignedPerm n, f g.perm * h g.perm⁻¹ =
      (n.factorial : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin n), f p * h p⁻¹ := by
  rw [sum_signedPerm, sp_card]
  have hu : Fintype.card ℤˣ = 2 := by decide
  have hinner : ∀ p : Equiv.Perm (Fin n),
      ∑ _b : Fin n → ℤˣ, f p * h p⁻¹ = (2 : ℂ) ^ n * (f p * h p⁻¹) := fun p => by
    simp [Finset.sum_const, Fintype.card_fin, hu, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  push_cast; field_simp [h2]

lemma inner_W1_W1 {n : ℕ} (hn : 4 ≤ n) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, chiW1Fn g * chiW1Fn g⁻¹ = 1 := by
  simp_rw [chi_inv_W1]
  have h := inner_unweighted (n := n) (fun p => fixC p - 1) (fun p => fixC p - 1)
  simp_rw [fixC_inv] at h
  change (Fintype.card (SignedPerm n) : ℂ)⁻¹ *
    ∑ g : SignedPerm n, (fixC g.perm - 1) * (fixC g.perm - 1) = 1
  rw [sum_signedPerm, sp_card]
  have hu : Fintype.card ℤˣ = 2 := by decide
  have hinner : ∀ p : Equiv.Perm (Fin n),
      ∑ _b : Fin n → ℤˣ, (fixC p - 1) * (fixC p - 1) = (2 : ℂ) ^ n * ((fixC p - 1) * (fixC p - 1)) :=
    fun p => by simp [Finset.sum_const, Fintype.card_fin, hu, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (fixC p - 1) * (fixC p - 1) = fixC p ^ 2 - 2 * fixC p + 1 := fun _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_2 (by omega), sum_fix_1 (by omega), sum_fix_0]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [h2, hf]; ring

lemma inner_unw_eq {n : ℕ} (f h : Equiv.Perm (Fin n) → ℂ)
    (hf : ∀ g : SignedPerm n, f g.perm = f g.perm)
    (hh : ∀ p : Equiv.Perm (Fin n), h p⁻¹ = h p) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, f g.perm * h g.perm⁻¹ =
      (n.factorial : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin n), f p * h p := by
  have _ := hf
  rw [inner_unweighted]
  congr 1; exact Finset.sum_congr rfl fun p _ => by rw [hh p]

lemma inner_unw_simp {n : ℕ} (f h : Equiv.Perm (Fin n) → ℂ) (v : ℂ)
    (hsum : ∑ p : Equiv.Perm (Fin n), f p * h p = v * (n.factorial : ℂ)) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, f g.perm * h g.perm = v := by
  rw [sum_signedPerm, sp_card]
  have hu : Fintype.card ℤˣ = 2 := by decide
  have hinner : ∀ p : Equiv.Perm (Fin n),
      ∑ _b : Fin n → ℤˣ, f p * h p = (2 : ℂ) ^ n * (f p * h p) := fun p => by
    simp [Finset.sum_const, Fintype.card_fin, hu, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, hsum]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [h2, hf]

lemma sum_W2_W2 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) *
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) = (n.factorial : ℂ) := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) *
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) =
      (1 / 4 : ℂ) * fixC p ^ 4 - (3 / 2 : ℂ) * fixC p ^ 3 + (9 / 4 : ℂ) * fixC p ^ 2 +
      (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 2) - (3 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 1) +
      (1 / 4 : ℂ) * twoCyc2 p ^ 2 := fun _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_4 hn, sum_fix_3 (by omega), sum_fix_2 (by omega),
      sum_twoCyc2_mul_pow hn 2 (by omega), sum_twoCyc2_mul_pow hn 1 (by omega),
      sum_twoCyc2_sq hn]
  norm_num; ring

lemma sum_W3_W3 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) *
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) = (n.factorial : ℂ) := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) *
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) =
      (1 / 4 : ℂ) * fixC p ^ 4 - (3 / 2 : ℂ) * fixC p ^ 3 + (13 / 4 : ℂ) * fixC p ^ 2 -
      3 * fixC p + 1 - (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 2) +
      (3 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 1) - (twoCyc2 p * fixC p ^ 0) +
      (1 / 4 : ℂ) * twoCyc2 p ^ 2 := fun _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_4 hn, sum_fix_3 (by omega), sum_fix_2 (by omega), sum_fix_1 (by omega), sum_fix_0,
      sum_twoCyc2_mul_pow hn 2 (by omega), sum_twoCyc2_mul_pow hn 1 (by omega),
      sum_twoCyc2_mul_pow hn 0 (by omega), sum_twoCyc2_sq hn]
  norm_num; ring

lemma sum_W1_W2 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (fixC p - 1) * (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) = 0 := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (fixC p - 1) * (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) =
      (1 / 2 : ℂ) * fixC p ^ 3 - 2 * fixC p ^ 2 + (3 / 2 : ℂ) * fixC p +
      (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 1) - (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 0) := fun _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_3 (by omega), sum_fix_2 (by omega), sum_fix_1 (by omega),
      sum_twoCyc2_mul_pow hn 1 (by omega), sum_twoCyc2_mul_pow hn 0 (by omega)]
  norm_num; ring

lemma sum_W1_W3 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (fixC p - 1) * ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) = 0 := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (fixC p - 1) * ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) =
      (1 / 2 : ℂ) * fixC p ^ 3 - 2 * fixC p ^ 2 + (5 / 2 : ℂ) * fixC p - 1 -
      (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 1) + (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 0) := fun _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_3 (by omega), sum_fix_2 (by omega), sum_fix_1 (by omega), sum_fix_0,
      sum_twoCyc2_mul_pow hn 1 (by omega), sum_twoCyc2_mul_pow hn 0 (by omega)]
  norm_num; ring

lemma sum_W2_W3 {n : ℕ} (hn : 4 ≤ n) :
    ∑ p : Equiv.Perm (Fin n),
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) *
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) = 0 := by
  have hexp : ∀ p : Equiv.Perm (Fin n),
      (fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) *
      ((fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) =
      (1 / 4 : ℂ) * fixC p ^ 4 - (3 / 2 : ℂ) * fixC p ^ 3 + (11 / 4 : ℂ) * fixC p ^ 2 -
      (3 / 2 : ℂ) * fixC p + (1 / 2 : ℂ) * (twoCyc2 p * fixC p ^ 0) -
      (1 / 4 : ℂ) * twoCyc2 p ^ 2 := fun _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_4 hn, sum_fix_3 (by omega), sum_fix_2 (by omega), sum_fix_1 (by omega),
      sum_twoCyc2_mul_pow hn 0 (by omega), sum_twoCyc2_sq hn]
  norm_num; ring

/-- Generic pair-weighted class function unifying `pairChar` and `pairStdChar`. -/
noncomputable def pairW {n : ℕ} (u : Bool) (wf ws : Equiv.Perm (Fin n) → ℂ) (g : SignedPerm n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then
      (if g.perm i = i ∧ g.perm j = j then
        (1 / 2 : ℂ) * unitC (g.sign i) * unitC (g.sign j) * wf g.perm
       else if g.perm i = j ∧ g.perm j = i then
        (if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * unitC (g.sign i) * unitC (g.sign j) * ws g.perm
       else 0)
    else 0

lemma pairChar_eq_pairW {n : ℕ} (u : Bool) (g : SignedPerm n) :
    pairChar g u = pairW u (fun _ => 1) (fun _ => 1) g := by
  unfold pairChar pairW; simp

lemma pairStdChar_eq_pairW {n : ℕ} (u : Bool) (g : SignedPerm n) :
    pairStdChar g u = pairW u (fun p => fixC p - 3) (fun p => fixC p - 1) g := rfl

lemma inner_unw_pairW {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ)
    (u : Bool) (wf ws : Equiv.Perm (Fin n) → ℂ) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ *
      ∑ g : SignedPerm n, f g.perm * pairW u wf ws g = 0 := by
  rw [sum_signedPerm]
  have hzero : ∀ p : Equiv.Perm (Fin n),
      ∑ b : Fin n → ℤˣ, f p * pairW u wf ws ⟨b, p⟩ = 0 := fun p => by
    rw [← Finset.mul_sum]
    have hp : ∑ b : Fin n → ℤˣ, pairW u wf ws ⟨b, p⟩ = 0 := by
      unfold pairW
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i ≠ j
      · simp_rw [if_pos hij]
        by_cases hf : p i = i ∧ p j = j
        · simp_rw [if_pos hf]
          have : ∑ b : Fin n → ℤˣ, (1 / 2 : ℂ) * unitC (b i) * unitC (b j) * wf p =
              ((1 / 2 : ℂ) * wf p) * ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          rw [this, sum_unitC_pair, if_neg hij, mul_zero]
        · simp_rw [if_neg hf]
          by_cases hs : p i = j ∧ p j = i
          · simp_rw [if_pos hs]
            have : ∑ b : Fin n → ℤˣ,
                (if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * unitC (b i) * unitC (b j) * ws p =
                ((if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * ws p) *
                  ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            rw [this, sum_unitC_pair, if_neg hij, mul_zero]
          · simp [hs]
      · simp [hij]
    rw [hp, mul_zero]
  simp_rw [hzero, Finset.sum_const_zero, mul_zero]

lemma inner_pairW_pairW {n : ℕ} (hn : 4 ≤ n) (u v : Bool)
    (wf1 ws1 wf2 ws2 : Equiv.Perm (Fin n) → ℂ)
    (hf_sum : ∀ i j : Fin n, i ≠ j →
      ∑ p : Equiv.Perm (Fin n),
        (if p i = i ∧ p j = j then wf1 p * wf2 p else 0) = cf * ((n - 2).factorial : ℂ))
    (hs_sum : ∀ i j : Fin n, i ≠ j →
      ∑ p : Equiv.Perm (Fin n),
        (if p i = j ∧ p j = i then ws1 p * ws2 p else 0) = cs * ((n - 2).factorial : ℂ)) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ *
      ∑ g : SignedPerm n, pairW u wf1 ws1 g * pairW v wf2 ws2 g =
      (1 / 2 : ℂ) * cf + (if u = v then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) * cs := by
  let coeff (u : Bool) (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℂ :=
    if p i = i ∧ p j = j then (1 / 2 : ℂ) * wf1 p
    else if p i = j ∧ p j = i then (if u then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * ws1 p
    else 0
  let coeff2 (v : Bool) (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℂ :=
    if p i = i ∧ p j = j then (1 / 2 : ℂ) * wf2 p
    else if p i = j ∧ p j = i then (if v then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * ws2 p
    else 0
  have hsign_sum : ∀ p : Equiv.Perm (Fin n),
      ∑ b : Fin n → ℤˣ, pairW u wf1 ws1 ⟨b, p⟩ * pairW v wf2 ws2 ⟨b, p⟩ =
      (2 : ℂ) ^ n * ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then 2 * coeff u p i j * coeff2 v p i j else 0 := fun p => by
    have hpw1 : ∀ b : Fin n → ℤˣ, pairW u wf1 ws1 ⟨b, p⟩ =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then coeff u p i j * (unitC (b i) * unitC (b j)) else 0 := fun b => by
      unfold pairW; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · simp only [hij, if_true, coeff]
        by_cases hf : p i = i ∧ p j = j
        · simp [hf]; ring
        · by_cases hs : p i = j ∧ p j = i
          · simp [hf, hs]; ring
          · simp [hf, hs]
      · simp [hij]
    have hpw2 : ∀ b : Fin n → ℤˣ, pairW v wf2 ws2 ⟨b, p⟩ =
        ∑ k : Fin n, ∑ l : Fin n,
          if k ≠ l then coeff2 v p k l * (unitC (b k) * unitC (b l)) else 0 := fun b => by
      unfold pairW; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hkl : k ≠ l
      · simp only [hkl, if_true, coeff2]
        by_cases hf : p k = k ∧ p l = l
        · simp [hf]; ring
        · by_cases hs : p k = l ∧ p l = k
          · simp [hf, hs]; ring
          · simp [hf, hs]
      · simp [hkl]
    simp_rw [hpw1, hpw2, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp_rw [if_pos hij]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hkl_sum : ∑ k : Fin n, ∑ b : Fin n → ℤˣ, ∑ l : Fin n,
          coeff u p i j * (unitC (b i) * unitC (b j)) *
            (if k ≠ l then coeff2 v p k l * (unitC (b k) * unitC (b l)) else 0) =
          ∑ k : Fin n, ∑ l : Fin n,
            if k ≠ l then
              (coeff u p i j * coeff2 v p k l) *
                (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℂ) ^ n else 0)
            else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : k ≠ l
        · simp_rw [if_pos hkl]
          have : ∑ b : Fin n → ℤˣ, coeff u p i j * (unitC (b i) * unitC (b j)) *
              (coeff2 v p k l * (unitC (b k) * unitC (b l))) =
              (coeff u p i j * coeff2 v p k l) *
                ∑ b : Fin n → ℤˣ, unitC (b i) * unitC (b j) * (unitC (b k) * unitC (b l)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          rw [this, sum_unitC_quad i j k l hij hkl]
        · simp [hkl]
      rw [hkl_sum]
      have hcoeff_sym : coeff2 v p j i = coeff2 v p i j := by
        dsimp only [coeff2]
        have h1 : (p j = j ∧ p i = i) ↔ (p i = i ∧ p j = j) := and_comm
        have h2 : (p j = i ∧ p i = j) ↔ (p i = j ∧ p j = i) := and_comm
        simp [h1, h2]
      have hred : ∑ k : Fin n, ∑ l : Fin n,
          (if k ≠ l then (coeff u p i j * coeff2 v p k l) *
              (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℂ) ^ n else 0) else 0) =
          (if i ≠ j then (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n else 0) +
          (if j ≠ i then (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n else 0) := by
        have hterm : ∀ k l : Fin n,
            (if k ≠ l then (coeff u p i j * coeff2 v p k l) *
                (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℂ) ^ n else 0) else 0) =
            (if k = i ∧ l = j then (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n else 0) +
            (if k = j ∧ l = i then (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n else 0) := by
          intro k l
          by_cases h1 : k = i ∧ l = j
          · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
          · by_cases h2 : k = j ∧ l = i
            · rcases h2 with ⟨rfl, rfl⟩; simp [hij, hij.symm]
            · have hn1 : ¬(i = k ∧ j = l) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
              have hn2 : ¬(i = l ∧ j = k) := fun ⟨a, b⟩ => h2 ⟨b.symm, a.symm⟩
              simp [h1, h2, hn1, hn2]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : ∑ k : Fin n, ∑ l : Fin n,
            (if k = i ∧ l = j then (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n else 0) =
            (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n := by
          have : ∀ k : Fin n, ∑ l : Fin n,
              (if k = i ∧ l = j then (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n else 0) =
              if k = i then (coeff u p i j * coeff2 v p i j) * (2 : ℂ) ^ n else 0 := fun k => by
            by_cases hk : k = i <;> simp [hk]
          simp_rw [this]; simp
        have hs2 : ∑ k : Fin n, ∑ l : Fin n,
            (if k = j ∧ l = i then (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n else 0) =
            (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n := by
          have : ∀ k : Fin n, ∑ l : Fin n,
              (if k = j ∧ l = i then (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n else 0) =
              if k = j then (coeff u p i j * coeff2 v p j i) * (2 : ℂ) ^ n else 0 := fun k => by
            by_cases hk : k = j <;> simp [hk]
          simp_rw [this]; simp
        rw [hs1, hs2, if_pos hij, if_pos hij.symm]
      rw [hred, if_pos hij, if_pos hij.symm, hcoeff_sym]; ring
    · simp [hij]
  rw [sum_signedPerm, sp_card]
  simp_rw [hsign_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hp_sum : ∑ i : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ j : Fin n,
      (if i ≠ j then 2 * coeff u p i j * coeff2 v p i j else 0) =
      ((1 / 2 : ℂ) * cf + (if u = v then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) * cs) * (n.factorial : ℂ) := by
    have hi : ∀ i : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ j : Fin n,
        (if i ≠ j then 2 * coeff u p i j * coeff2 v p i j else 0) =
        ((1 / 2 : ℂ) * cf + (if u = v then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) * cs) *
          ((n - 1 : ℕ) * (n - 2).factorial : ℂ) := fun i => by
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin n, ∑ p : Equiv.Perm (Fin n),
          (if i ≠ j then 2 * coeff u p i j * coeff2 v p i j else 0) =
          if j ≠ i then
            ((1 / 2 : ℂ) * cf + (if u = v then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) * cs) *
              ((n - 2).factorial : ℂ) else 0 := fun j => by
        by_cases hji : j ≠ i
        · have hij : i ≠ j := hji.symm
          rw [if_pos hji]
          have hterm : ∀ p : Equiv.Perm (Fin n),
              (if i ≠ j then 2 * coeff u p i j * coeff2 v p i j else 0) =
              (1 / 2 : ℂ) * (if p i = i ∧ p j = j then wf1 p * wf2 p else 0) +
              (if u = v then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
                (if p i = j ∧ p j = i then ws1 p * ws2 p else 0) := fun p => by
            rw [if_pos hij]; dsimp only [coeff, coeff2]
            by_cases hf : p i = i ∧ p j = j
            · have hns : ¬(p i = j ∧ p j = i) := fun h => hij (hf.1.symm.trans h.1)
              rw [if_pos hf, if_pos hf, if_pos hf, if_neg hns]; ring
            · by_cases hs : p i = j ∧ p j = i
              · simp only [if_neg hf, if_pos hs]
                cases u <;> cases v <;> simp <;> ring
              · simp [hf, hs]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hf_sum i j hij, hs_sum i j hij]; ring
        · push_neg at hji; subst hji; simp
      simp_rw [hj, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun j : Fin n => j ≠ i).card = n - 1 := by
        simpa using card_compl_fin ({i} : Finset (Fin n))
      rw [hc]; push_cast; ring
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hf : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      calc n.factorial = ((n - 1) + 1).factorial := by rw [← h1]
        _ = ((n - 1) + 1) * (n - 1).factorial := Nat.factorial_succ _
        _ = n * ((n - 2) + 1).factorial := by rw [← h1, ← h2]
        _ = n * (((n - 2) + 1) * (n - 2).factorial) := by rw [Nat.factorial_succ]
        _ = n * (n - 1) * (n - 2).factorial := by rw [← h2]; ring
    rw [hf]; push_cast; ring
  rw [hp_sum]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [h2, hf]

lemma sum_pair_fix_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n), (if p i = i ∧ p j = j then (1 : ℂ) * 1 else 0) =
      ((n - 2).factorial : ℂ) := by
  have hc : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
  have := sum_ind_fix ({i, j} : Finset (Fin n))
  rw [hc] at this
  convert this using 2 with p; simp

lemma sum_pair_fix_1 {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n), (if p i = i ∧ p j = j then (1 : ℂ) * (fixC p - 3) else 0) = 0 := by
  let s : Finset (Fin n) := {i, j}
  have hs_card : s.card = 2 := Finset.card_pair hij
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if p i = i ∧ p j = j then (1 : ℂ) * (fixC p - 3) else 0) =
      (if ∀ x ∈ s, p x = x then
        ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 else 0) -
      (if ∀ x ∈ s, p x = x then (1 : ℂ) else 0) := fun p => by
    have hiff : (p i = i ∧ p j = j) ↔ ∀ x ∈ s, p x = x := by simp [s]
    by_cases hp : p i = i ∧ p j = j
    · rw [if_pos hp, if_pos (hiff.mp hp), if_pos (hiff.mp hp), one_mul]
      have hsplit : fixC p = 2 + ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 := by
        unfold fixC
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        simp only [hp.1, hp.2, if_true]
        have htail : ∑ k ∈ (Finset.univ.erase i).erase j, (if p k = k then (1 : ℂ) else 0) =
            ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 := by
          symm
          rw [← Finset.sum_subset (s₁ := (Finset.univ.erase i).erase j) (s₂ := Finset.univ)
            (Finset.subset_univ _) (fun k _ hk => by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hk
              rcases hk with rfl | rfl <;> simp [s])]
          refine Finset.sum_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [s, hki, hkj]
        rw [htail]; ring
      rw [hsplit]; ring
    · rw [if_neg hp, if_neg (mt hiff.mpr hp), if_neg (mt hiff.mpr hp), sub_zero]
  simp_rw [hrewrite, Finset.sum_sub_distrib]
  rw [sum_fix_rest_1 s (by omega), sum_ind_fix s, sub_self]

lemma sum_pair_fix_2 {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n),
      (if p i = i ∧ p j = j then (fixC p - 3) * (fixC p - 3) else 0) =
      ((n - 2).factorial : ℂ) := by
  let s : Finset (Fin n) := {i, j}
  have hs_card : s.card = 2 := Finset.card_pair hij
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if p i = i ∧ p j = j then (fixC p - 3) * (fixC p - 3) else 0) =
      (if ∀ x ∈ s, p x = x then
        (∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) -
      2 * (if ∀ x ∈ s, p x = x then
        ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 else 0) +
      (if ∀ x ∈ s, p x = x then (1 : ℂ) else 0) := fun p => by
    have hiff : (p i = i ∧ p j = j) ↔ ∀ x ∈ s, p x = x := by simp [s]
    by_cases hp : p i = i ∧ p j = j
    · rw [if_pos hp, if_pos (hiff.mp hp), if_pos (hiff.mp hp), if_pos (hiff.mp hp)]
      have hsplit : fixC p = 2 + ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 := by
        unfold fixC
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        simp only [hp.1, hp.2, if_true]
        have htail : ∑ k ∈ (Finset.univ.erase i).erase j, (if p k = k then (1 : ℂ) else 0) =
            ∑ k : Fin n, if k ∉ s ∧ p k = k then (1 : ℂ) else 0 := by
          symm
          rw [← Finset.sum_subset (s₁ := (Finset.univ.erase i).erase j) (s₂ := Finset.univ)
            (Finset.subset_univ _) (fun k _ hk => by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hk
              rcases hk with rfl | rfl <;> simp [s])]
          refine Finset.sum_congr rfl fun k hk => by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [s, hki, hkj]
        rw [htail]; ring
      rw [hsplit]; ring
    · rw [if_neg hp, if_neg (mt hiff.mpr hp), if_neg (mt hiff.mpr hp), if_neg (mt hiff.mpr hp)]; ring
  simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_fix_rest_2 s (by omega), sum_fix_rest_1 s (by omega), sum_ind_fix s, hs_card]; ring

lemma sum_pair_swap_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n), (if p i = j ∧ p j = i then (1 : ℂ) * 1 else 0) =
      ((n - 2).factorial : ℂ) := by
  have := card_perm_fixing_swap (∅ : Finset (Fin n)) i j hij (Finset.notMem_empty _) (Finset.notMem_empty _)
  simpa using congr_arg (Nat.cast (R := ℂ)) this

lemma sum_pair_swap_1 {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n), (if p i = j ∧ p j = i then (1 : ℂ) * (fixC p - 1) else 0) = 0 := by
  let t : Finset (Fin n) := insert i (insert j (∅ : Finset (Fin n)))
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if p i = j ∧ p j = i then (1 : ℂ) * (fixC p - 1) else 0) =
      (if (∀ x ∈ (∅ : Finset (Fin n)), p x = x) ∧ p i = j ∧ p j = i then
        ∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0 else 0) -
      (if p i = j ∧ p j = i then (1 : ℂ) else 0) := fun p => by
    by_cases hp : p i = j ∧ p j = i
    · have hpi : p i ≠ i := by rw [hp.1]; exact hij.symm
      have hpj : p j ≠ j := by rw [hp.2]; exact hij
      have hfix : fixC p = ∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0 := by
        unfold fixC; refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl <;> simp [t, hpi, hpj]
        · push_neg at hk; simp [t, hk.1, hk.2]
      simp [hp, hfix]
    · simp [hp]
  simp_rw [hrewrite, Finset.sum_sub_distrib]
  rw [show ∑ p : Equiv.Perm (Fin n),
        (if (∀ x ∈ (∅ : Finset (Fin n)), p x = x) ∧ p i = j ∧ p j = i then
          ∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0 else 0) = ((n - 2).factorial : ℂ) from by
        simpa [t] using sum_swap_fix_rest_1 ∅ i j hij (Finset.notMem_empty _) (Finset.notMem_empty _) (by simp; omega)]
  have h0 : ∑ p : Equiv.Perm (Fin n), (if p i = j ∧ p j = i then (1 : ℂ) else 0) =
      ((n - 2).factorial : ℂ) := by simpa using sum_pair_swap_0 i j hij
  rw [h0, sub_self]

lemma sum_pair_swap_2 {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∑ p : Equiv.Perm (Fin n),
      (if p i = j ∧ p j = i then (fixC p - 1) * (fixC p - 1) else 0) =
      ((n - 2).factorial : ℂ) := by
  let t : Finset (Fin n) := insert i (insert j (∅ : Finset (Fin n)))
  have hrewrite : ∀ p : Equiv.Perm (Fin n),
      (if p i = j ∧ p j = i then (fixC p - 1) * (fixC p - 1) else 0) =
      (if (∀ x ∈ (∅ : Finset (Fin n)), p x = x) ∧ p i = j ∧ p j = i then
        (∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0) ^ 2 else 0) -
      2 * (if (∀ x ∈ (∅ : Finset (Fin n)), p x = x) ∧ p i = j ∧ p j = i then
        ∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0 else 0) +
      (if p i = j ∧ p j = i then (1 : ℂ) else 0) := fun p => by
    by_cases hp : p i = j ∧ p j = i
    · have hpi : p i ≠ i := by rw [hp.1]; exact hij.symm
      have hpj : p j ≠ j := by rw [hp.2]; exact hij
      have hfix : fixC p = ∑ k : Fin n, if k ∉ t ∧ p k = k then (1 : ℂ) else 0 := by
        unfold fixC; refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl <;> simp [t, hpi, hpj]
        · push_neg at hk; simp [t, hk.1, hk.2]
      simp [hp, hfix]; ring
    · simp [hp]
  simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 := sum_swap_fix_rest_2 ∅ i j hij (Finset.notMem_empty _) (Finset.notMem_empty _) (by simp; omega)
  have h1 := sum_swap_fix_rest_1 ∅ i j hij (Finset.notMem_empty _) (Finset.notMem_empty _) (by simp; omega)
  have h0 : ∑ p : Equiv.Perm (Fin n), (if p i = j ∧ p j = i then (1 : ℂ) else 0) =
      ((n - 2).factorial : ℂ) := by simpa using sum_pair_swap_0 i j hij
  simp only [Finset.card_empty, zero_add] at h2 h1
  rw [h2, h1, h0]; ring

lemma char_inner_pair_eq {n : ℕ} (hn : 4 ≤ n) (u v : Bool) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, pairChar g u * pairChar g⁻¹ v =
      if u = v then 1 else 0 := by
  simp_rw [pairChar_inv, pairChar_eq_pairW]
  have h := inner_pairW_pairW (cf := 1) (cs := 1) hn u v (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun i j hij => by simpa using sum_pair_fix_0 i j hij)
    (fun i j hij => by simpa using sum_pair_swap_0 i j hij)
  rw [h]; by_cases huv : u = v <;> simp [huv] <;> norm_num

lemma char_inner_pair_pairStd {n : ℕ} (hn : 4 ≤ n) (u v : Bool) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, pairChar g u * pairStdChar g⁻¹ v = 0 := by
  simp_rw [pairStdChar_inv, pairChar_eq_pairW, pairStdChar_eq_pairW]
  have h := inner_pairW_pairW (cf := 0) (cs := 0) hn u v (fun _ => 1) (fun _ => 1)
    (fun p => fixC p - 3) (fun p => fixC p - 1)
    (fun i j hij => by simpa using sum_pair_fix_1 hn i j hij)
    (fun i j hij => by simpa using sum_pair_swap_1 hn i j hij)
  rw [h]; by_cases huv : u = v <;> simp [huv]

lemma char_inner_pairStd_pair {n : ℕ} (hn : 4 ≤ n) (u v : Bool) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, pairStdChar g u * pairChar g⁻¹ v = 0 := by
  simp_rw [pairChar_inv, mul_comm (pairStdChar _ u)]
  exact (show (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, pairChar g v * pairStdChar g u = 0 by
    simpa [pairStdChar_inv] using char_inner_pair_pairStd hn v u)

lemma char_inner_pairStd_eq {n : ℕ} (hn : 4 ≤ n) (u v : Bool) :
    (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, pairStdChar g u * pairStdChar g⁻¹ v =
      if u = v then 1 else 0 := by
  simp_rw [pairStdChar_inv, pairStdChar_eq_pairW]
  have h := inner_pairW_pairW (cf := 1) (cs := 1) hn u v
    (fun p => fixC p - 3) (fun p => fixC p - 1)
    (fun p => fixC p - 3) (fun p => fixC p - 1)
    (fun i j hij => by simpa using sum_pair_fix_2 hn i j hij)
    (fun i j hij => by simpa using sum_pair_swap_2 hn i j hij)
  rw [h]; by_cases huv : u = v <;> simp [huv] <;> norm_num

/-! ### 8. Finite-group character theory bridge over `ℂ` -/

lemma isIrreducible_of_char_inner_eq_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (h : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1) :
    ρ.IsIrreducible := by
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hss : ρ.IsSemisimpleRepresentation := inferInstance
  haveI : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hss
  have hfr : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
    have hcard : (Nat.card G : ℂ) = (Fintype.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
    have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    rw [hcard, h] at h1
    exact_mod_cast h1.symm
  have hnt_V : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hchar0 : ∀ g : G, ρ.character g = 0 := fun g => by
      change LinearMap.trace ℂ V (ρ g) = 0
      rw [Subsingleton.elim (ρ g) 0, map_zero]
    simp_rw [hchar0, mul_zero, Finset.sum_const_zero, mul_zero] at h
    exact zero_ne_one h
  change IsSimpleOrder (Subrepresentation ρ)
  rw [OrderIso.isSimpleOrder_iff Subrepresentation.subrepresentationSubmoduleOrderIso]
  have hbt : (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) ≠ ⊤ := fun heq => by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hm : ρ.asModuleEquiv.symm x ∈ (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
      rw [heq]; trivial
    exact hx (by
      have h0 := congr_arg ρ.asModuleEquiv ((Submodule.mem_bot _).mp hm)
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h0)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun U => ?_ }
  by_contra hneither
  push_neg at hneither
  obtain ⟨hU_ne_bot, hU_ne_top⟩ := hneither
  obtain ⟨W, hUW⟩ := exists_isCompl U
  have hW_ne_bot : W ≠ ⊥ := fun hW0 => by
    apply hU_ne_top
    have := hUW.sup_eq_top; rwa [hW0, sup_bot_eq] at this
  have hU_exists : ∃ u ∈ U, u ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hU_ne_bot (eq_bot_iff.mpr fun u hu => (Submodule.mem_bot _).mpr (hall u hu))
  have hW_exists : ∃ w ∈ W, w ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hW_ne_bot (eq_bot_iff.mpr fun w hw => (Submodule.mem_bot _).mpr (hall w hw))
  obtain ⟨u, huU, hu0⟩ := hU_exists
  obtain ⟨w, hwW, hw0⟩ := hW_exists
  let mkInt (f : ρ.asModule →ₗ[MonoidAlgebra ℂ G] ρ.asModule) : ρ.IntertwiningMap ρ :=
    { toLinearMap := ρ.asModuleEquiv.toLinearMap.comp
        ((f.restrictScalars ℂ).comp ρ.asModuleEquiv.symm.toLinearMap)
      isIntertwining' := fun g => LinearMap.ext fun v => by
        have hf := f.map_smul (MonoidAlgebra.single g (1 : ℂ)) (ρ.asModuleEquiv.symm v)
        have hv : MonoidAlgebra.single g (1 : ℂ) • ρ.asModuleEquiv.symm v =
            ρ.asModuleEquiv.symm (ρ g v) :=
          ρ.asModuleEquiv.injective (by
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
              LinearMap.smul_apply, one_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
        rw [hv] at hf
        have hs := congr_arg ρ.asModuleEquiv hf
        rwa [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, one_smul] at hs }
  let pU : ρ.asModule →ₗ[MonoidAlgebra ℂ G] ρ.asModule := U.subtype.comp (U.projectionOnto W hUW)
  let pW : ρ.asModule →ₗ[MonoidAlgebra ℂ G] ρ.asModule := W.subtype.comp (W.projectionOnto U hUW.symm)
  let f1 : ρ.IntertwiningMap ρ := mkInt pU
  let f2 : ρ.IntertwiningMap ρ := mkInt pW
  have hli : LinearIndependent ℂ ![f1, f2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsu := congr_arg (fun l : ρ.IntertwiningMap ρ => l (ρ.asModuleEquiv u)) hc
    have hsw := congr_arg (fun l : ρ.IntertwiningMap ρ => l (ρ.asModuleEquiv w)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hsu hsw
    have hf1u : f1 (ρ.asModuleEquiv u) = ρ.asModuleEquiv u := by
      change ρ.asModuleEquiv (pU (ρ.asModuleEquiv.symm (ρ.asModuleEquiv u))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact congr_arg ρ.asModuleEquiv (congr_arg Subtype.val (Submodule.projectionOnto_apply_left hUW ⟨u, huU⟩))
    have hf2u : f2 (ρ.asModuleEquiv u) = 0 := by
      change ρ.asModuleEquiv (pW (ρ.asModuleEquiv.symm (ρ.asModuleEquiv u))) = 0
      rw [LinearEquiv.symm_apply_apply]
      rw [show pW u = 0 from congr_arg Subtype.val (Submodule.projectionOnto_apply_right hUW.symm ⟨u, huU⟩), map_zero]
    have hf1w : f1 (ρ.asModuleEquiv w) = 0 := by
      change ρ.asModuleEquiv (pU (ρ.asModuleEquiv.symm (ρ.asModuleEquiv w))) = 0
      rw [LinearEquiv.symm_apply_apply]
      rw [show pU w = 0 from congr_arg Subtype.val (Submodule.projectionOnto_apply_right hUW ⟨w, hwW⟩), map_zero]
    have hf2w : f2 (ρ.asModuleEquiv w) = ρ.asModuleEquiv w := by
      change ρ.asModuleEquiv (pW (ρ.asModuleEquiv.symm (ρ.asModuleEquiv w))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact congr_arg ρ.asModuleEquiv (congr_arg Subtype.val (Submodule.projectionOnto_apply_left hUW.symm ⟨w, hwW⟩))
    change c 0 • f1 (ρ.asModuleEquiv u) + c 1 • f2 (ρ.asModuleEquiv u) = 0 at hsu
    change c 0 • f1 (ρ.asModuleEquiv w) + c 1 • f2 (ρ.asModuleEquiv w) = 0 at hsw
    rw [hf1u, hf2u, smul_zero, add_zero] at hsu
    rw [hf1w, hf2w, smul_zero, zero_add] at hsw
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsu).resolve_right (fun h => hu0 (ρ.asModuleEquiv.injective (by rwa [map_zero])))
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hsw).resolve_right (fun h => hw0 (ρ.asModuleEquiv.injective (by rwa [map_zero])))
    intro i; fin_cases i <;> assumption
  have hle : 2 ≤ Module.finrank ℂ (ρ.IntertwiningMap ρ) := by
    have := hli.fintype_card_le_finrank
    simpa using this
  omega

lemma isEmpty_equiv_of_char_inner_eq_zero {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hnt : Nontrivial V)
    (h : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ = 0) :
    IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun φ => ?_⟩
  have hcard : (Nat.card G : ℂ) = (Fintype.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have hswap : ∑ g : G, σ.character g * ρ.character g⁻¹ = ∑ g : G, ρ.character g * σ.character g⁻¹ := by
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun g _ => by simp [mul_comm]
  rw [hcard, hswap, h] at h1
  have hfr0 : Module.finrank ℂ (ρ.IntertwiningMap σ) = 0 := by exact_mod_cast h1.symm
  have hne : φ.toIntertwiningMap ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : φ v = 0 := congr_arg (fun f : ρ.IntertwiningMap σ => f v) h0
    exact hv (φ.injective (by rwa [map_zero]))
  have hpos : 0 < Module.finrank ℂ (ρ.IntertwiningMap σ) :=
    (Module.finrank_pos_iff (R := ℂ) (M := ρ.IntertwiningMap σ)).mpr ⟨⟨φ.toIntertwiningMap, 0, hne⟩⟩
  omega

lemma char_prod_eq {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  ext g
  change LinearMap.trace ℂ (V × W) ((ρ g).prodMap (σ g)) =
    LinearMap.trace ℂ V (ρ g) + LinearMap.trace ℂ W (σ g)
  exact LinearMap.trace_prodMap' (ρ g) (σ g)

lemma rep_iso_of_char_eq {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hchar : ρ.character = σ.character) :
    Nonempty (ρ.Equiv σ) := by
  classical
  let R := MonoidAlgebra ℂ G
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hρ : ρ.IsSemisimpleRepresentation := inferInstance
  have hσ : σ.IsSemisimpleRepresentation := inferInstance
  haveI : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  haveI : IsSemisimpleModule R σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hσ
  have htrace_alg : ∀ a : R,
      LinearMap.trace ℂ V (ρ.asAlgebraHom a) = LinearMap.trace ℂ W (σ.asAlgebraHom a) := by
    intro a; induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single g c =>
      have hg := congr_fun hchar g
      change LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (σ g) at hg
      simp [Representation.asAlgebraHom_single, hg]
  let M := ρ.asModule × σ.asModule
  haveI : IsSemisimpleModule R M := by
    let p : Submodule R M := LinearMap.range (LinearMap.inl R ρ.asModule σ.asModule)
    let q : Submodule R M := LinearMap.range (LinearMap.inr R ρ.asModule σ.asModule)
    have hp : IsSemisimpleModule R p :=
      IsSemisimpleModule.congr (LinearEquiv.ofInjective (LinearMap.inl R ρ.asModule σ.asModule)
        fun _ _ h => congr_arg Prod.fst h).symm
    have hq : IsSemisimpleModule R q :=
      IsSemisimpleModule.congr (LinearEquiv.ofInjective (LinearMap.inr R ρ.asModule σ.asModule)
        fun _ _ h => congr_arg Prod.snd h).symm
    have hsup : IsSemisimpleModule R ↥(p ⊔ q) := IsSemisimpleModule.sup hp hq
    have htop : p ⊔ q = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ =>
      Submodule.mem_sup.mpr ⟨(a, 0), ⟨a, rfl⟩, (0, b), ⟨b, rfl⟩, Prod.ext (add_zero a) (zero_add b)⟩
    exact IsSemisimpleModule.congr ((LinearEquiv.ofEq (p ⊔ q) ⊤ htop).trans Submodule.topEquiv).symm
  haveI : Module.Finite ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  haveI : Module.Finite ℂ σ.asModule := Module.Finite.equiv σ.asModuleEquiv.symm
  haveI : Module.Finite ℂ M := inferInstance
  haveI : Module.Finite (Module.End R M) M := by
    let alg : ℂ →+* Module.End R M :=
      { toFun := fun c =>
          { toFun := fun m => (ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv m.1),
                               σ.asModuleEquiv.symm (c • σ.asModuleEquiv m.2))
            map_add' := fun x y => by
              apply Prod.ext
              · change ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv (x.1 + y.1)) =
                  ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1) + ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv y.1)
                rw [map_add, smul_add, map_add]
              · change σ.asModuleEquiv.symm (c • σ.asModuleEquiv (x.2 + y.2)) =
                  σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2) + σ.asModuleEquiv.symm (c • σ.asModuleEquiv y.2)
                rw [map_add, smul_add, map_add]
            map_smul' := fun r x => by
              induction r using MonoidAlgebra.induction_linear with
              | zero => apply Prod.ext <;> simp
              | add a b ha hb =>
                simp only [RingHom.id_apply] at ha hb ⊢
                rw [add_smul, add_smul]
                apply Prod.ext
                · change ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv ((a • x).1 + (b • x).1)) = _
                  rw [map_add, smul_add, map_add]
                  exact congr_arg₂ (· + ·) (congr_arg Prod.fst ha) (congr_arg Prod.fst hb)
                · change σ.asModuleEquiv.symm (c • σ.asModuleEquiv ((a • x).2 + (b • x).2)) = _
                  rw [map_add, smul_add, map_add]
                  exact congr_arg₂ (· + ·) (congr_arg Prod.snd ha) (congr_arg Prod.snd hb)
              | single g d =>
                apply Prod.ext
                · apply ρ.asModuleEquiv.injective
                  have hs : ∀ z : ρ.asModule, ρ.asModuleEquiv (MonoidAlgebra.single g d • z) = d • ρ g (ρ.asModuleEquiv z) :=
                    fun z => by rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply]
                  change c • ρ.asModuleEquiv (MonoidAlgebra.single g d • x.1) =
                    ρ.asModuleEquiv (MonoidAlgebra.single g d • ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1))
                  rw [hs, hs, LinearEquiv.apply_symm_apply, map_smul, smul_comm]
                · apply σ.asModuleEquiv.injective
                  have hs : ∀ z : σ.asModule, σ.asModuleEquiv (MonoidAlgebra.single g d • z) = d • σ g (σ.asModuleEquiv z) :=
                    fun z => by rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply]
                  change c • σ.asModuleEquiv (MonoidAlgebra.single g d • x.2) =
                    σ.asModuleEquiv (MonoidAlgebra.single g d • σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2))
                  rw [hs, hs, LinearEquiv.apply_symm_apply, map_smul, smul_comm] }
        map_one' := by apply LinearMap.ext; intro x; apply Prod.ext <;> simp
        map_mul' := fun c d => by apply LinearMap.ext; intro x; apply Prod.ext <;> simp [mul_smul]
        map_zero' := by apply LinearMap.ext; intro x; apply Prod.ext <;> simp
        map_add' := fun c d => by
          apply LinearMap.ext; intro x; apply Prod.ext
          · change ρ.asModuleEquiv.symm ((c + d) • ρ.asModuleEquiv x.1) =
              ρ.asModuleEquiv.symm (c • ρ.asModuleEquiv x.1) + ρ.asModuleEquiv.symm (d • ρ.asModuleEquiv x.1)
            rw [add_smul, map_add]
          · change σ.asModuleEquiv.symm ((c + d) • σ.asModuleEquiv x.2) =
              σ.asModuleEquiv.symm (c • σ.asModuleEquiv x.2) + σ.asModuleEquiv.symm (d • σ.asModuleEquiv x.2)
            rw [add_smul, map_add] }
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := M)
    have hspan : ∀ m : M, m ∈ Submodule.span ℂ (s : Set M) → m ∈ Submodule.span (Module.End R M) (s : Set M) := by
      intro m hm; induction hm using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have hsc : c • x = (alg c) • x := by apply Prod.ext <;> rfl
        rw [hsc]; exact Submodule.smul_mem _ (alg c) hx
    exact Module.Finite.of_fg_top ⟨s, top_unique fun m _ => hspan m (by rw [hs]; trivial)⟩
  let iV : ρ.asModule →ₗ[R] M := LinearMap.inl R ρ.asModule σ.asModule
  let iW : σ.asModule →ₗ[R] M := LinearMap.inr R ρ.asModule σ.asModule
  let eV : Module.End R M := iV.comp (LinearMap.fst R ρ.asModule σ.asModule)
  let eW : Module.End R M := iW.comp (LinearMap.snd R ρ.asModule σ.asModule)
  let I := isotypicComponents R M
  let sComp (c : I) : Submodule R M := sSup {m ∈ I | m ≠ c.1}
  have hcompl : ∀ c : I, IsCompl c.1 (sComp c) := fun c => by
    constructor
    · have hdisj := sSupIndep_isotypicComponents R M c.2
      change Disjoint c.1 (sSup {m ∈ I | m ≠ c.1})
      rw [show {m ∈ I | m ≠ c.1} = I \ {c.1} by ext m; simp [and_comm]]
      exact hdisj
    · rw [codisjoint_iff, ← top_le_iff, ← sSup_isotypicComponents R M]
      refine sSup_le fun m hm => ?_
      by_cases hmc : m = c.1
      · subst hmc; exact le_sup_left
      · exact le_sup_of_le_right (le_sSup ⟨hm, hmc⟩)
  have hinv_c : ∀ c : I, c.1.IsFullyInvariant := fun c =>
    Submodule.IsFullyInvariant.of_mem_isotypicComponents c.2
  have hinv_s : ∀ c : I, (sComp c).IsFullyInvariant := fun c =>
    (fullyInvariantSubmodule R M).sSupClosed fun m hm =>
      Submodule.IsFullyInvariant.of_mem_isotypicComponents hm.1
  let Vc (c : I) : Submodule R ρ.asModule := c.1.comap iV
  let Wc (c : I) : Submodule R σ.asModule := c.1.comap iW
  let sVc (c : I) : Submodule R ρ.asModule := (sComp c).comap iV
  let sWc (c : I) : Submodule R σ.asModule := (sComp c).comap iW
  have hcomplV : ∀ c : I, IsCompl (Vc c) (sVc c) := fun c => by
    constructor
    · rw [Submodule.disjoint_def]; intro v hv1 hv2
      exact congr_arg Prod.fst (Submodule.disjoint_def.mp (hcompl c).disjoint (iV v) hv1 hv2)
    · rw [codisjoint_iff, eq_top_iff]; intro v _
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (show iV v ∈ c.1 ⊔ sComp c by rw [(hcompl c).sup_eq_top]; trivial)
      exact Submodule.mem_sup.mpr ⟨x.1, hinv_c c eV hx, y.1, hinv_s c eV hy, congr_arg Prod.fst hxy⟩
  have hcomplW : ∀ c : I, IsCompl (Wc c) (sWc c) := fun c => by
    constructor
    · rw [Submodule.disjoint_def]; intro w hw1 hw2
      exact congr_arg Prod.snd (Submodule.disjoint_def.mp (hcompl c).disjoint (iW w) hw1 hw2)
    · rw [codisjoint_iff, eq_top_iff]; intro w _
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (show iW w ∈ c.1 ⊔ sComp c by rw [(hcompl c).sup_eq_top]; trivial)
      exact Submodule.mem_sup.mpr ⟨x.2, hinv_c c eW hx, y.2, hinv_s c eW hy, congr_arg Prod.snd hxy⟩
  have hcomp_equiv : ∀ c : I, Nonempty (Vc c ≃ₗ[R] Wc c) := fun c => by
    let p_c : Module.End R M := c.1.subtype.comp (c.1.projectionOnto (sComp c) (hcompl c))
    have hp_comm : ∀ (φ : Module.End R M) (m : M), p_c (φ m) = φ (p_c m) := by
      intro φ m
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (show m ∈ c.1 ⊔ sComp c by rw [(hcompl c).sup_eq_top]; trivial)
      simp [p_c, map_add, Submodule.projectionOnto_apply_left (hcompl c) ⟨x, hx⟩,
        Submodule.projectionOnto_apply_right (hcompl c) ⟨y, hy⟩,
        Submodule.projectionOnto_apply_left (hcompl c) ⟨φ x, hinv_c c φ hx⟩,
        Submodule.projectionOnto_apply_right (hcompl c) ⟨φ y, hinv_s c φ hy⟩]
    let f_c : Module.End (Module.End R M) M := ⟨p_c, hp_comm⟩
    obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) f_c
    have ha_eq : ∀ m : M, a • m = p_c m := fun m => congr_arg (fun g : Module.End (Module.End R M) M => g m) ha
    have hV_proj : ∀ v : ρ.asModule, a • v = ((Vc c).projectionOnto (sVc c) (hcomplV c) v).1 := by
      intro v
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (show v ∈ Vc c ⊔ sVc c by rw [(hcomplV c).sup_eq_top]; trivial)
      have hp_fst : (p_c (iV (x + y))).1 = x := by
        rw [map_add iV x y, map_add]
        have h1 : p_c (iV x) = iV x := congr_arg Subtype.val (Submodule.projectionOnto_apply_left (hcompl c) ⟨iV x, hx⟩)
        have h2 : p_c (iV y) = 0 := congr_arg Subtype.val (Submodule.projectionOnto_apply_right (hcompl c) ⟨iV y, hy⟩)
        rw [h1, h2, add_zero]; rfl
      have hax : (a • iV (x + y)).1 = a • (x + y) := rfl
      rw [ha_eq] at hax
      rw [← hax, hp_fst, map_add, Submodule.projectionOnto_apply_left (hcomplV c) ⟨x, hx⟩,
          Submodule.projectionOnto_apply_right (hcomplV c) ⟨y, hy⟩, add_zero]
    have hW_proj : ∀ w : σ.asModule, a • w = ((Wc c).projectionOnto (sWc c) (hcomplW c) w).1 := by
      intro w
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (show w ∈ Wc c ⊔ sWc c by rw [(hcomplW c).sup_eq_top]; trivial)
      have hp_snd : (p_c (iW (x + y))).2 = x := by
        rw [map_add iW x y, map_add]
        have h1 : p_c (iW x) = iW x := congr_arg Subtype.val (Submodule.projectionOnto_apply_left (hcompl c) ⟨iW x, hx⟩)
        have h2 : p_c (iW y) = 0 := congr_arg Subtype.val (Submodule.projectionOnto_apply_right (hcompl c) ⟨iW y, hy⟩)
        rw [h1, h2, add_zero]; rfl
      have hax : (a • iW (x + y)).2 = a • (x + y) := rfl
      rw [ha_eq] at hax
      rw [← hax, hp_snd, map_add, Submodule.projectionOnto_apply_left (hcomplW c) ⟨x, hx⟩,
          Submodule.projectionOnto_apply_right (hcomplW c) ⟨y, hy⟩, add_zero]
    let pV_K : Submodule ℂ V := (Vc c).restrictScalars ℂ |>.map ρ.asModuleEquiv.toLinearMap
    let pW_K : Submodule ℂ W := (Wc c).restrictScalars ℂ |>.map σ.asModuleEquiv.toLinearMap
    have hprojV : LinearMap.IsProj pV_K (ρ.asAlgebraHom a) :=
      ⟨fun v => ⟨((Vc c).projectionOnto (sVc c) (hcomplV c) (ρ.asModuleEquiv.symm v)).1,
          ((Vc c).projectionOnto (sVc c) (hcomplV c) (ρ.asModuleEquiv.symm v)).2,
          by change ρ.asModuleEquiv _ = ρ.asModuleEquiv (a • ρ.asModuleEquiv.symm v); rw [hV_proj]⟩,
       by rintro _ ⟨x, hx, rfl⟩; change ρ.asModuleEquiv (a • x) = ρ.asModuleEquiv x
          rw [hV_proj, Submodule.projectionOnto_apply_left (hcomplV c) ⟨x, hx⟩]⟩
    have hprojW : LinearMap.IsProj pW_K (σ.asAlgebraHom a) :=
      ⟨fun w => ⟨((Wc c).projectionOnto (sWc c) (hcomplW c) (σ.asModuleEquiv.symm w)).1,
          ((Wc c).projectionOnto (sWc c) (hcomplW c) (σ.asModuleEquiv.symm w)).2,
          by change σ.asModuleEquiv _ = σ.asModuleEquiv (a • σ.asModuleEquiv.symm w); rw [hW_proj]⟩,
       by rintro _ ⟨x, hx, rfl⟩; change σ.asModuleEquiv (a • x) = σ.asModuleEquiv x
          rw [hW_proj, Submodule.projectionOnto_apply_left (hcomplW c) ⟨x, hx⟩]⟩
    have hfr_eq : Module.finrank ℂ pV_K = Module.finrank ℂ pW_K :=
      Nat.cast_injective (by rw [← hprojV.trace, ← hprojW.trace]; exact htrace_alg a)
    rw [(Submodule.equivMapOfInjective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
          ((Vc c).restrictScalars ℂ)).symm.finrank_eq,
        (Submodule.equivMapOfInjective σ.asModuleEquiv.toLinearMap σ.asModuleEquiv.injective
          ((Wc c).restrictScalars ℂ)).symm.finrank_eq] at hfr_eq
    obtain ⟨S, hS_simple, hceq⟩ := c.2
    haveI : IsSimpleModule R S := hS_simple
    have hiso_c : IsIsotypicOfType R c.1 S := by rw [hceq]; exact IsIsotypicOfType.isotypicComponent R M S
    have hVc_iso : IsIsotypicOfType R (Vc c) S := by
      let f : Vc c →ₗ[R] c.1 :=
        ⟨⟨fun v => ⟨iV v.1, v.2⟩, fun _ _ => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV]))⟩,
         fun _ _ => Subtype.ext (Prod.ext (by simp [iV]) (by simp [iV]))⟩
      exact hiso_c.of_injective f fun _ _ h => Subtype.ext (congr_arg (fun z => z.1.1) h)
    have hWc_iso : IsIsotypicOfType R (Wc c) S := by
      let f : Wc c →ₗ[R] c.1 :=
        ⟨⟨fun w => ⟨iW w.1, w.2⟩, fun _ _ => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW]))⟩,
         fun _ _ => Subtype.ext (Prod.ext (by simp [iW]) (by simp [iW]))⟩
      exact hiso_c.of_injective f fun _ _ h => Subtype.ext (congr_arg (fun z => z.1.2) h)
    haveI : Module.Finite ℂ (Vc c) := Module.Finite.of_injective ((Vc c).subtype.restrictScalars ℂ) (Vc c).subtype_injective
    haveI : Module.Finite ℂ (Wc c) := Module.Finite.of_injective ((Wc c).subtype.restrictScalars ℂ) (Wc c).subtype_injective
    haveI : Module.Finite R (Vc c) := Module.Finite.of_restrictScalars_finite ℂ R (Vc c)
    haveI : Module.Finite R (Wc c) := Module.Finite.of_restrictScalars_finite ℂ R (Wc c)
    haveI : IsSemisimpleModule R (Vc c) := IsSemisimpleModule.of_injective (Vc c).subtype (Vc c).subtype_injective
    haveI : IsSemisimpleModule R (Wc c) := IsSemisimpleModule.of_injective (Wc c).subtype (Wc c).subtype_injective
    obtain ⟨m, ⟨eV_c⟩⟩ := hVc_iso.linearEquiv_fun
    obtain ⟨k, ⟨eW_c⟩⟩ := hWc_iso.linearEquiv_fun
    haveI : Module.Finite ℂ S := Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.subtype_injective
    have hfrS_pos : 0 < Module.finrank ℂ S :=
      (Module.finrank_pos_iff (R := ℂ) (M := S)).mpr (IsSimpleModule.nontrivial R S)
    have hmn : m = k := Nat.eq_of_mul_eq_mul_right hfrS_pos (by
      have h1 : Module.finrank ℂ (Vc c) = m * Module.finrank ℂ S := by
        rw [(eV_c.restrictScalars ℂ).finrank_eq, Module.finrank_pi_fintype,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : Module.finrank ℂ (Wc c) = k * Module.finrank ℂ S := by
        rw [(eW_c.restrictScalars ℂ).finrank_eq, Module.finrank_pi_fintype,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← h1, ← h2]
      exact hfr_eq)
    subst hmn; exact ⟨eV_c.trans eW_c.symm⟩
  let ec (c : I) : Vc c ≃ₗ[R] Wc c := (hcomp_equiv c).some
  have hindV : iSupIndep Vc := fun c => by
    rw [Submodule.disjoint_def]; intro v hv1 hv2
    have hle : (⨆ (d : I) (_ : d ≠ c), Vc d).map iV ≤ sSup {m ∈ I | m ≠ c.1} :=
      (Submodule.map_le_iff_le_comap.mpr <| iSup₂_le fun d hd =>
        Submodule.comap_mono (le_iSup₂_of_le d hd le_rfl)).trans
        (iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩)
    exact congr_arg Prod.fst (Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iV v) hv1 (hle ⟨v, hv2, rfl⟩))
  have hindW : iSupIndep Wc := fun c => by
    rw [Submodule.disjoint_def]; intro w hw1 hw2
    have hle : (⨆ (d : I) (_ : d ≠ c), Wc d).map iW ≤ sSup {m ∈ I | m ≠ c.1} :=
      (Submodule.map_le_iff_le_comap.mpr <| iSup₂_le fun d hd =>
        Submodule.comap_mono (le_iSup₂_of_le d hd le_rfl)).trans
        (iSup₂_le fun d hd => le_sSup ⟨d.2, fun heq => hd (Subtype.ext heq)⟩)
    exact congr_arg Prod.snd (Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R M c.2) (iW w) hw1 (hle ⟨w, hw2, rfl⟩))
  have htopV : ⨆ c : I, Vc c = ⊤ := eq_top_iff.mpr fun v _ => by
    have hmem : iV v ∈ ⨆ c : I, c.1 := by rw [← sSup_eq_iSup', sSup_isotypicComponents R M]; trivial
    have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.1 ∈ ⨆ c : I, Vc c := fun x hx => by
      induction hx using Submodule.iSup_induction' with
      | mem c y hy => exact Submodule.mem_iSup_of_mem c (hinv_c c eV hy)
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    exact hmap (iV v) hmem
  have htopW : ⨆ c : I, Wc c = ⊤ := eq_top_iff.mpr fun w _ => by
    have hmem : iW w ∈ ⨆ c : I, c.1 := by rw [← sSup_eq_iSup', sSup_isotypicComponents R M]; trivial
    have hmap : ∀ x : M, x ∈ ⨆ c : I, c.1 → x.2 ∈ ⨆ c : I, Wc c := fun x hx => by
      induction hx using Submodule.iSup_induction' with
      | mem c y hy => exact Submodule.mem_iSup_of_mem c (hinv_c c eW hy)
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    exact hmap (iW w) hmem
  let eV_ds : ρ.asModule ≃ₗ[R] DirectSum I (fun c => Vc c) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vc)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Vc).mpr ⟨hindV, htopV⟩)).symm
  let eW_ds : σ.asModule ≃ₗ[R] DirectSum I (fun c => Wc c) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Wc)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Wc).mpr ⟨hindW, htopW⟩)).symm
  let eMod : ρ.asModule ≃ₗ[R] σ.asModule :=
    (eV_ds.trans (DFinsupp.mapRange.linearEquiv ec)).trans eW_ds.symm
  refine ⟨{
    toLinearEquiv := (ρ.asModuleEquiv.symm.trans (eMod.restrictScalars ℂ)).trans σ.asModuleEquiv
    isIntertwining' := fun g => LinearMap.ext fun v => by
      have hsm := eMod.map_smul (MonoidAlgebra.single g (1 : ℂ)) (ρ.asModuleEquiv.symm v)
      have hv : MonoidAlgebra.single g (1 : ℂ) • ρ.asModuleEquiv.symm v =
          ρ.asModuleEquiv.symm (ρ g v) :=
        ρ.asModuleEquiv.injective (by
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply, one_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
      rw [hv] at hsm
      have hs := congr_arg σ.asModuleEquiv hsm
      rwa [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
        LinearMap.smul_apply, one_smul] at hs }⟩

/-! ### 9. Parent `mo-322153` integer character identity for `n = 4` -/

lemma fixN_eq_fixC (p : P) : ((fixN p : ℤ) : ℂ) = fixC p := by
  unfold fixN fixC; simp

lemma bitSign_eq_unitC (b : Bool) : ((bitSign b : ℤ) : ℂ) = unitC (if b then -1 else 1) := by
  cases b <;> simp [bitSign, unitC]

lemma parent_char_id (p : P) (b : I → Bool) :
    first p b * second p b =
      chi31 p + chi22 p + chi211 p +
      twoTwo p b false false + twoTwo p b true false +
      twoTwo p b false true + twoTwo p b true true := by
  let g : SignedPerm 4 := ⟨fun i => if b i then -1 else 1, p⟩
  have hL : ((first p b * second p b : ℤ) : ℂ) = chiXFn g * chiYFn g := by
    unfold first second chiXFn chiYFn
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by by_cases h : p i = i <;> simp [h, g, bitSign_eq_unitC]
    · refine Finset.sum_congr rfl fun i _ => by
        by_cases h : p i = i <;> simp [h, g, bitSign_eq_unitC, fixN_eq_fixC]
  have h123 : ((chi31 p + chi22 p + chi211 p : ℤ) : ℂ) = chiW1Fn g + chiW2Fn g + chiW3Fn g := by
    push_cast
    have hpt : chiW1Fn g + chiW2Fn g + chiW3Fn g = fixC p * (fixC p - 2) := by
      unfold chiW1Fn chiW2Fn chiW3Fn; ring
    rw [hpt, ← fixN_eq_fixC]
    -- Show chi31 + chi22 + chi211 = fixN * (fixN - 2) directly on Perm (Fin 4) by decide!
    have hnat : ∀ q : P, chi31 q + chi22 q + chi211 q = fixN q * (fixN q - 2) := by decide
    exact_mod_cast hnat p
  have h4567 : ((twoTwo p b false false + twoTwo p b true false +
      twoTwo p b false true + twoTwo p b true true : ℤ) : ℂ) =
      pairChar g false + pairChar g true + pairStdChar g false + pairStdChar g true := by
    have hR : pairChar g false + pairChar g true + pairStdChar g false + pairStdChar g true =
        ∑ i : Fin 4, ∑ j : Fin 4,
          if i ≠ j ∧ p i = i ∧ p j = j then
            unitC (g.sign i) * unitC (g.sign j) * (fixC p - 2)
          else 0 := by
      unfold pairChar pairStdChar
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · by_cases hf : p i = i ∧ p j = j
        · simp [hij, hf, g]; ring
        · by_cases hs : p i = j ∧ p j = i
          · simp [hij, hf, hs, g]; ring
          · simp [hij, hf, hs, g]
      · simp [hij]
    have hsum4 : ∀ (q : P) (s : Finset I), s ∈ pairs →
        (if stable q s then
          bitSign (false && !pointwise q s) * bitSign (false && !pointwise q (Finset.univ \ s)) +
          bitSign (true && !pointwise q s) * bitSign (false && !pointwise q (Finset.univ \ s)) +
          bitSign (false && !pointwise q s) * bitSign (true && !pointwise q (Finset.univ \ s)) +
          bitSign (true && !pointwise q s) * bitSign (true && !pointwise q (Finset.univ \ s))
        else 0) =
        if ∀ i ∈ s, q i = i then 2 * (fixN q - 2) else 0 := by decide
    have hZ : twoTwo p b false false + twoTwo p b true false +
        twoTwo p b false true + twoTwo p b true true =
        ∑ s ∈ pairs, if ∀ i ∈ s, p i = i then (∏ i ∈ s, bitSign (b i)) * (2 * (fixN p - 2)) else 0 := by
      unfold twoTwo
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hfac := hsum4 p s hs
      by_cases hst : stable p s
      · simp only [if_pos hst] at hfac ⊢
        calc (∏ i ∈ s, bitSign (b i)) * bitSign (false && !pointwise p s) * bitSign (false && !pointwise p (Finset.univ \ s)) +
             (∏ i ∈ s, bitSign (b i)) * bitSign (true && !pointwise p s) * bitSign (false && !pointwise p (Finset.univ \ s)) +
             (∏ i ∈ s, bitSign (b i)) * bitSign (false && !pointwise p s) * bitSign (true && !pointwise p (Finset.univ \ s)) +
             (∏ i ∈ s, bitSign (b i)) * bitSign (true && !pointwise p s) * bitSign (true && !pointwise p (Finset.univ \ s))
            = (∏ i ∈ s, bitSign (b i)) *
              (bitSign (false && !pointwise p s) * bitSign (false && !pointwise p (Finset.univ \ s)) +
               bitSign (true && !pointwise p s) * bitSign (false && !pointwise p (Finset.univ \ s)) +
               bitSign (false && !pointwise p s) * bitSign (true && !pointwise p (Finset.univ \ s)) +
               bitSign (true && !pointwise p s) * bitSign (true && !pointwise p (Finset.univ \ s))) := by ring
          _ = (∏ i ∈ s, bitSign (b i)) * (if ∀ i ∈ s, p i = i then 2 * (fixN p - 2) else 0) := by rw [hfac]
          _ = if ∀ i ∈ s, p i = i then (∏ i ∈ s, bitSign (b i)) * (2 * (fixN p - 2)) else 0 := by
              by_cases hf : ∀ i ∈ s, p i = i <;> simp [hf]
      · simp only [if_neg hst] at hfac ⊢
        have hnf : ¬(∀ i ∈ s, p i = i) := fun hall => by
          have hst' : stable p s = true := by
            unfold stable; rw [decide_eq_true_iff]; intro i hi; rw [hall i hi]; exact hi
          exact hst hst'
        simp [hnf]
    have h2 : 2 * (∑ s ∈ pairs, if ∀ i ∈ s, p i = i then (∏ i ∈ s, bitSign (b i)) * (fixN p - 2) else 0) =
        ∑ i : I, ∑ j : I, if i ≠ j ∧ p i = i ∧ p j = j then bitSign (b i) * bitSign (b j) * (fixN p - 2) else 0 := by
      have hpairs : pairs = ({ {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} } : Finset (Finset I)) := by decide
      rw [hpairs]
      simp only [Finset.sum_insert, Finset.sum_singleton, Fin.sum_univ_four,
        show ({0, 1} : Finset I) ∉ ({ {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} } : Finset (Finset I)) by decide,
        show ({0, 2} : Finset I) ∉ ({ {0, 3}, {1, 2}, {1, 3}, {2, 3} } : Finset (Finset I)) by decide,
        show ({0, 3} : Finset I) ∉ ({ {1, 2}, {1, 3}, {2, 3} } : Finset (Finset I)) by decide,
        show ({1, 2} : Finset I) ∉ ({ {1, 3}, {2, 3} } : Finset (Finset I)) by decide,
        show ({1, 3} : Finset I) ∉ ({ {2, 3} } : Finset (Finset I)) by decide,
        not_false_eq_true, Finset.prod_pair, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        ne_eq, Fin.isValue, decide_eq_true_eq, ite_false, ite_true, zero_add, add_zero]
      by_cases h0 : p 0 = 0 <;> by_cases h1 : p 1 = 1 <;> by_cases h2' : p 2 = 2 <;> by_cases h3 : p 3 = 3 <;>
        simp [h0, h1, h2', h3, Fin.isValue] <;> ring
    have hZ_eq : twoTwo p b false false + twoTwo p b true false +
        twoTwo p b false true + twoTwo p b true true =
        ∑ i : I, ∑ j : I, if i ≠ j ∧ p i = i ∧ p j = j then bitSign (b i) * bitSign (b j) * (fixN p - 2) else 0 := by
      rw [hZ, ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by by_cases h : ∀ i ∈ s, p i = i <;> simp [h]; ring
    rw [hZ_eq, hR]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≠ j ∧ p i = i ∧ p j = j <;>
      simp [h, g, bitSign_eq_unitC, fixN_eq_fixC]
  exact_mod_cast (show ((first p b * second p b : ℤ) : ℂ) =
      ((chi31 p + chi22 p + chi211 p + twoTwo p b false false + twoTwo p b true false +
        twoTwo p b false true + twoTwo p b true true : ℤ) : ℂ) by
    have hpt := pointwise_char_id g
    push_cast at hL h123 h4567 ⊢
    linear_combination hL + hpt - h123 - h4567)

end OMA_mo_322153_c2_aux

/-! ### 10. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_322153_c2.main := by
  open OMA_mo_322153_c2_aux in
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hX : ∀ g : SignedPerm n, (repX n).character g = chiXFn g := char_repX
    have hY : ∀ g : SignedPerm n, (repY n).character g = chiYFn g := char_repY (by omega)
    have h1 : ∀ g : SignedPerm n, (repW1 n).character g = chiW1Fn g := char_repW1 (by omega)
    have h2 : ∀ g : SignedPerm n, (repW2 n).character g = chiW2Fn g := char_repW2 (by omega)
    have h3 : ∀ g : SignedPerm n, (repW3 n).character g = chiW3Fn g := char_repW3 (by omega)
    have h4 : ∀ g : SignedPerm n, (repW4 n).character g = pairChar g false := char_repW4
    have h5 : ∀ g : SignedPerm n, (repW5 n).character g = pairChar g true := char_repW5
    have h6 : ∀ g : SignedPerm n, (repW6 n).character g = pairStdChar g false := char_repW6 (by omega)
    have h7 : ∀ g : SignedPerm n, (repW7 n).character g = pairStdChar g true := char_repW7 (by omega)
    have hi11 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW1 n).character g⁻¹ = 1 := by
      simp_rw [h1]; exact inner_W1_W1 hn
    have hi22 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW2 n).character g⁻¹ = 1 := by
      simp_rw [h2, chi_inv_W2]
      exact inner_unw_simp (fun p => fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p)
        (fun p => fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) 1 (by simpa using sum_W2_W2 hn)
    have hi33 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW3 n).character g * (repW3 n).character g⁻¹ = 1 := by
      simp_rw [h3, chi_inv_W3]
      exact inner_unw_simp (fun p => (fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2)
        (fun p => (fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) 1 (by simpa using sum_W3_W3 hn)
    have hi44 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW4 n).character g * (repW4 n).character g⁻¹ = 1 := by
      simp_rw [h4]; simpa using char_inner_pair_eq hn false false
    have hi55 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW5 n).character g * (repW5 n).character g⁻¹ = 1 := by
      simp_rw [h5]; simpa using char_inner_pair_eq hn true true
    have hi66 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW6 n).character g * (repW6 n).character g⁻¹ = 1 := by
      simp_rw [h6]; simpa using char_inner_pairStd_eq hn false false
    have hi77 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW7 n).character g * (repW7 n).character g⁻¹ = 1 := by
      simp_rw [h7]; simpa using char_inner_pairStd_eq hn true true
    have hirr1 := isIrreducible_of_char_inner_eq_one (repW1 n) hi11
    have hirr2 := isIrreducible_of_char_inner_eq_one (repW2 n) hi22
    have hirr3 := isIrreducible_of_char_inner_eq_one (repW3 n) hi33
    have hirr4 := isIrreducible_of_char_inner_eq_one (repW4 n) hi44
    have hirr5 := isIrreducible_of_char_inner_eq_one (repW5 n) hi55
    have hirr6 := isIrreducible_of_char_inner_eq_one (repW6 n) hi66
    have hirr7 := isIrreducible_of_char_inner_eq_one (repW7 n) hi77
    have hnt_of_irr : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (SignedPerm n) V),
        ρ.IsIrreducible → Nontrivial V := fun ρ hirr => by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      have hss : Subsingleton (Subrepresentation ρ) :=
        ⟨fun A B => Subrepresentation.ext (Submodule.ext fun x => by
          rw [Subsingleton.elim x 0]; exact ⟨fun _ => B.toSubmodule.zero_mem, fun _ => A.toSubmodule.zero_mem⟩)⟩
      exact not_subsingleton (Subrepresentation ρ) hss
    have hi12 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW2 n).character g⁻¹ = 0 := by
      simp_rw [h1, h2, chi_inv_W2]
      exact inner_unw_simp (fun p => fixC p - 1)
        (fun p => fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p) 0 (by simpa using sum_W1_W2 hn)
    have hi13 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW3 n).character g⁻¹ = 0 := by
      simp_rw [h1, h3, chi_inv_W3]
      exact inner_unw_simp (fun p => fixC p - 1)
        (fun p => (fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) 0 (by simpa using sum_W1_W3 hn)
    have hi23 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW3 n).character g⁻¹ = 0 := by
      simp_rw [h2, h3, chi_inv_W3]
      exact inner_unw_simp (fun p => fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p)
        (fun p => (fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2) 0 (by simpa using sum_W2_W3 hn)
    let f1 (p : Equiv.Perm (Fin n)) : ℂ := fixC p - 1
    let f2 (p : Equiv.Perm (Fin n)) : ℂ := fixC p * (fixC p - 1) / 2 + twoCyc2 p / 2 - fixC p
    let f3 (p : Equiv.Perm (Fin n)) : ℂ := (fixC p - 1) * (fixC p - 2) / 2 - twoCyc2 p / 2
    have h14 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW4 n).character g⁻¹ = 0 := by
      simp_rw [h1, h4, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f1 false _ _
    have h15 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW5 n).character g⁻¹ = 0 := by
      simp_rw [h1, h5, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f1 true _ _
    have h16 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW6 n).character g⁻¹ = 0 := by
      simp_rw [h1, h6, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f1 false _ _
    have h17 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW1 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h1, h7, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f1 true _ _
    have h24 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW4 n).character g⁻¹ = 0 := by
      simp_rw [h2, h4, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f2 false _ _
    have h25 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW5 n).character g⁻¹ = 0 := by
      simp_rw [h2, h5, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f2 true _ _
    have h26 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW6 n).character g⁻¹ = 0 := by
      simp_rw [h2, h6, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f2 false _ _
    have h27 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW2 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h2, h7, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f2 true _ _
    have h34 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW3 n).character g * (repW4 n).character g⁻¹ = 0 := by
      simp_rw [h3, h4, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f3 false _ _
    have h35 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW3 n).character g * (repW5 n).character g⁻¹ = 0 := by
      simp_rw [h3, h5, pairChar_inv, pairChar_eq_pairW]; exact inner_unw_pairW f3 true _ _
    have h36 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW3 n).character g * (repW6 n).character g⁻¹ = 0 := by
      simp_rw [h3, h6, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f3 false _ _
    have h37 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW3 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h3, h7, pairStdChar_inv, pairStdChar_eq_pairW]; exact inner_unw_pairW f3 true _ _
    have h45 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW4 n).character g * (repW5 n).character g⁻¹ = 0 := by
      simp_rw [h4, h5]; simpa using char_inner_pair_eq hn false true
    have h46 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW4 n).character g * (repW6 n).character g⁻¹ = 0 := by
      simp_rw [h4, h6]; exact char_inner_pair_pairStd hn false false
    have h47 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW4 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h4, h7]; exact char_inner_pair_pairStd hn false true
    have h56 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW5 n).character g * (repW6 n).character g⁻¹ = 0 := by
      simp_rw [h5, h6]; exact char_inner_pair_pairStd hn true false
    have h57 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW5 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h5, h7]; exact char_inner_pair_pairStd hn true true
    have h67 : (Fintype.card (SignedPerm n) : ℂ)⁻¹ * ∑ g : SignedPerm n, (repW6 n).character g * (repW7 n).character g⁻¹ = 0 := by
      simp_rw [h6, h7]; simpa using char_inner_pairStd_eq hn false true
    have hpw : PairwiseNonIso (repW1 n) (repW2 n) (repW3 n) (repW4 n) (repW5 n) (repW6 n) (repW7 n) :=
      ⟨isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) hi12,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) hi13,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) h14,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) h15,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) h16,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr1) h17,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr2) hi23,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr2) h24,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr2) h25,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr2) h26,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr2) h27,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr3) h34,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr3) h35,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr3) h36,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr3) h37,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr4) h45,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr4) h46,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr4) h47,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr5) h56,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr5) h57,
       isEmpty_equiv_of_char_inner_eq_zero _ _ (hnt_of_irr _ hirr6) h67⟩
    have hiso : Nonempty (((repX n).tprod (repY n)).Equiv (repSum n)) := by
      refine rep_iso_of_char_eq ((repX n).tprod (repY n)) (repSum n) ?_
      funext g
      rw [Representation.char_tensor]
      unfold repSum
      simp only [char_prod_eq, Pi.add_apply, Pi.mul_apply, hX, hY, h1, h2, h3, h4, h5, h6, h7]
      linear_combination pointwise_char_id g
    refine ⟨hirr1, hirr2, hirr3, hirr4, hirr5, hirr6, hirr7, hpw, hiso, ?_, ?_⟩
    · intro g; exact hX g
    · intro g; rw [hY g]; unfold chiYFn; simp_rw [fixC_eq_card]
  · have hfix1 : fixC (1 : Equiv.Perm (Fin 4)) = 4 := by simp [fixC]
    have htwo1 : twoCyc2 (1 : Equiv.Perm (Fin 4)) = 0 := by
      unfold twoCyc2
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        if_neg fun h => h.1 h.2.1
    have hcard4 : Fintype.card (SignedPerm 4) = 384 := by rw [sp_card 4]; norm_num
    have hdim : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (SignedPerm 4) V) (d : ℕ),
        ρ.character 1 = (d : ℂ) → Module.finrank ℂ V = d := fun ρ d hd => by
      have := Representation.char_one ρ
      exact Nat.cast_injective (this.symm.trans hd)
    refine ⟨hcard4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · exact hdim (repY 4) 8 (by rw [char_repY (by omega)]; simp [chiYFn, sp_one_perm, sp_one_sign, unitC_one, hfix1]; norm_num)
    · rw [Module.finrank_tensorProduct, Module.finrank_fin_fun,
          hdim (repY 4) 8 (by rw [char_repY (by omega)]; simp [chiYFn, sp_one_perm, sp_one_sign, unitC_one, hfix1]; norm_num)]
    · exact hdim (repW1 4) 3 (by rw [char_repW1 (by omega)]; simp [chiW1Fn, sp_one_perm, hfix1]; norm_num)
    · exact hdim (repW2 4) 2 (by rw [char_repW2 (by omega)]; simp [chiW2Fn, sp_one_perm, hfix1, htwo1]; norm_num)
    · exact hdim (repW3 4) 3 (by rw [char_repW3 (by omega)]; simp [chiW3Fn, sp_one_perm, hfix1, htwo1]; norm_num)
    · exact hdim (repW4 4) 6 (by rw [char_repW4, show (1 : SignedPerm 4) = ⟨fun _ => 1, 1⟩ from rfl, pairChar_one_false, hfix1, htwo1]; norm_num)
    · exact hdim (repW5 4) 6 (by rw [char_repW5, show (1 : SignedPerm 4) = ⟨fun _ => 1, 1⟩ from rfl, pairChar_one_true, hfix1, htwo1]; norm_num)
    · exact hdim (repW6 4) 6 (by rw [char_repW6 (by omega)]; simp [pairStdChar, sp_one_perm, sp_one_sign, unitC_one, hfix1, Fin.sum_univ_four]; norm_num)
    · exact hdim (repW7 4) 6 (by rw [char_repW7 (by omega)]; simp [pairStdChar, sp_one_perm, sp_one_sign, unitC_one, hfix1, Fin.sum_univ_four]; norm_num)
  · exact parent_char_id
