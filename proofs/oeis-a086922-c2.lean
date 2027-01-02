import OMAStatements.S_oeis_a086922_c2

/-!
# A086922: the table for k <= 5

Call an index used if its row or its column is not zero. In an idempotent (0,1) matrix every entry 1
at (i,j) factors through a unique l with entries 1 at (i,l), (l,j), and then (l,l) is 1. This gives an
injection from the used indices to the ones, so at most k indices are used, and
m(n,k) = Sum_{s<=k} C(n,s) c(k,s), where c(k,s) counts the s X s matrices with all indices used. The
numbers c(k,s) follow from m(n,k) for n <= k, which the kernel computes by listing the matrices.
-/

namespace OMA.P_oeis_a086922_c2

open Finset OMA.S_oeis_a086922_c2

/-! ### Idempotency over the natural numbers -/

def Idem {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, ∑ l, (A i l).toNat * (A l j).toNat = (A i j).toNat

instance {n : ℕ} (A : Fin n → Fin n → Bool) : Decidable (Idem A) :=
  inferInstanceAs (Decidable (∀ i j, _ = _))

lemma idem_iff {n : ℕ} (A : Fin n → Fin n → Bool) :
    toMatrix A * toMatrix A = toMatrix A ↔ Idem A := by
  have hb : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) = (b.toNat : ℝ) := by
    intro b; cases b <;> simp
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_apply]
  simp only [toMatrix, Matrix.of_apply, hb]
  exact_mod_cast Iff.rfl

lemma m_eq (n k : ℕ) :
    m n k = (univ.filter fun A : Fin n → Fin n → Bool => ones A = k ∧ Idem A).card := by
  unfold m
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext A
  simp [idem_iff]

/-! ### The number of used indices -/

def supp {n : ℕ} (A : Fin n → Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, A i j = true ∨ A j i = true

lemma trans' {n : ℕ} {A : Fin n → Fin n → Bool} (h : Idem A) {i l j : Fin n}
    (h1 : A i l = true) (h2 : A l j = true) : A i j = true := by
  by_contra hc
  have h3 := h i j
  have h4 := single_le_sum (f := fun l => (A i l).toNat * (A l j).toNat)
    (fun _ _ => Nat.zero_le _) (mem_univ l)
  rw [h3] at h4
  rw [Bool.not_eq_true] at hc
  simp [h1, h2, hc] at h4

lemma middle {n : ℕ} {A : Fin n → Fin n → Bool} (h : Idem A) {i j : Fin n}
    (hij : A i j = true) : ∃ l, A i l = true ∧ A l j = true ∧ A l l = true := by
  have ex : ∀ {i j : Fin n}, A i j = true → ∃ l, A i l = true ∧ A l j = true := by
    intro i j hij
    by_contra hc
    push Not at hc
    have h3 := h i j
    rw [sum_eq_zero] at h3
    · simp [hij] at h3
    · intro l _
      by_cases hl : A i l = true
      · simp [hc l hl]
      · simp [hl]
  obtain ⟨l, h1, h2⟩ := ex hij
  obtain ⟨l', h3, h4⟩ := ex h2
  have h5 := trans' h h1 h3
  have : l = l' := by
    by_contra hne
    have h6 := h i j
    have h7 := add_le_sum (f := fun l => (A i l).toNat * (A l j).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ l) (mem_univ l') hne
    rw [h6] at h7
    simp [h1, h2, h4, h5, hij] at h7
  subst this
  exact ⟨l, h1, h2, h3⟩

lemma supp_card {n : ℕ} {A : Fin n → Fin n → Bool} (h : Idem A) : (supp A).card ≤ ones A := by
  have key : ∀ i ∈ supp A, ∃ p : Fin n × Fin n, A p.1 p.2 = true ∧
      ((A i i = true ∧ p = (i, i)) ∨
        (A i i ≠ true ∧ ∃ l, A l l = true ∧ (p = (i, l) ∨ p = (l, i)))) := by
    intro i hi
    by_cases hd : A i i = true
    · exact ⟨(i, i), hd, Or.inl ⟨hd, rfl⟩⟩
    · obtain ⟨j, hj | hj⟩ := (mem_filter.1 hi).2
      · obtain ⟨l, h1, _, h3⟩ := middle h hj
        exact ⟨(i, l), h1, Or.inr ⟨hd, l, h3, Or.inl rfl⟩⟩
      · obtain ⟨l, _, h2, h3⟩ := middle h hj
        exact ⟨(l, i), h2, Or.inr ⟨hd, l, h3, Or.inr rfl⟩⟩
  choose! g hg1 hg2 using key
  unfold ones
  refine card_le_card_of_injOn g (fun i hi => mem_filter.2 ⟨mem_univ _, hg1 i hi⟩) ?_
  intro i hi i' hi' e
  have a := hg2 i hi
  have b := hg2 i' hi'
  rw [e] at a
  rcases a with ⟨a1, a2⟩ | ⟨a1, l, a2, a3 | a3⟩ <;>
  rcases b with ⟨b1, b2⟩ | ⟨b1, l', b2, b3 | b3⟩ <;>
  simp_all
  exact a3.2.symm.trans a3.1

/-! ### Sorting by the set of used indices -/

def c (k s : ℕ) : ℕ :=
  (univ.filter fun B : Fin s → Fin s → Bool => (ones B = k ∧ Idem B) ∧ supp B = univ).card

lemma fiber (n k : ℕ) (S : Finset (Fin n)) :
    (univ.filter fun A : Fin n → Fin n → Bool => (ones A = k ∧ Idem A) ∧ supp A = S).card
      = c k S.card := by
  classical
  let φ : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  have hφ : ∀ i, φ i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hφ' : ∀ x ∈ S, ∃ i, φ i = x := by
    intro x hx
    have := S.range_orderEmbOfFin rfl
    have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [this]; exact hx
    exact hx'
  -- a matrix that vanishes outside S
  have out : ∀ A : Fin n → Fin n → Bool, supp A = S → ∀ i j, A i j = true → i ∈ S ∧ j ∈ S := by
    intro A hA i j hij
    rw [← hA]
    exact ⟨mem_filter.2 ⟨mem_univ _, j, Or.inl hij⟩, mem_filter.2 ⟨mem_univ _, i, Or.inr hij⟩⟩
  let res : (Fin n → Fin n → Bool) → (Fin S.card → Fin S.card → Bool) := fun A i j => A (φ i) (φ j)
  have ones_res : ∀ A : Fin n → Fin n → Bool, (∀ i j, A i j = true → i ∈ S ∧ j ∈ S) → ones (res A) = ones A := by
    intro A hA
    unfold ones
    rw [← card_map (φ.prodMap φ)]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, h1, h2⟩
      change (φ i, φ j) = (x, y) at h2
      rw [Prod.mk.injEq] at h2
      rw [← h2.1, ← h2.2]; exact h1
    · intro h1
      obtain ⟨hx, hy⟩ := hA x y h1
      obtain ⟨i, rfl⟩ := hφ' x hx
      obtain ⟨j, rfl⟩ := hφ' y hy
      exact ⟨(i, j), h1, rfl⟩
  have sum_res : ∀ A : Fin n → Fin n → Bool, (∀ i j, A i j = true → i ∈ S ∧ j ∈ S) → ∀ x y,
      ∑ l, (A x (φ l)).toNat * (A (φ l) y).toNat = ∑ l, (A x l).toNat * (A l y).toNat := by
    intro A hA x y
    rw [← sum_map univ φ (fun l => (A x l).toNat * (A l y).toNat)]
    refine sum_subset (subset_univ _) fun l _ hl => ?_
    have hl' : l ∉ S := fun h => by
      obtain ⟨i, hi⟩ := hφ' l h
      exact hl (mem_map.2 ⟨i, mem_univ _, hi⟩)
    have : ¬ A x l = true := fun h => hl' (hA x l h).2
    simp [this]
  have idem_res : ∀ A : Fin n → Fin n → Bool, (∀ i j, A i j = true → i ∈ S ∧ j ∈ S) → (Idem (res A) ↔ Idem A) := by
    intro A hA
    constructor
    · intro h x y
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · obtain ⟨i, rfl⟩ := hφ' x hx
          obtain ⟨j, rfl⟩ := hφ' y hy
          rw [← sum_res A hA]
          exact h i j
        · have h0 : ∀ l, ¬ A l y = true := fun l h => hy (hA l y h).2
          simp [h0]
      · have h0 : ∀ l, ¬ A x l = true := fun l h => hx (hA x l h).1
        simp [h0]
    · intro h i j
      exact (sum_res A hA (φ i) (φ j)).trans (h (φ i) (φ j))
  unfold c
  refine card_bij (fun A _ => res A) ?_ ?_ ?_
  · intro A hA
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 hA).2
    have ho := out A h3
    refine mem_filter.2 ⟨mem_univ _, ⟨(ones_res A ho).trans h1, (idem_res A ho).2 h2⟩, ?_⟩
    ext i
    simp only [mem_univ, iff_true]
    have hi : φ i ∈ supp A := h3.symm ▸ hφ i
    obtain ⟨j, hj | hj⟩ := (mem_filter.1 hi).2
    · obtain ⟨j', rfl⟩ := hφ' j (ho _ _ hj).2
      exact mem_filter.2 ⟨mem_univ _, j', Or.inl hj⟩
    · obtain ⟨j', rfl⟩ := hφ' j (ho _ _ hj).1
      exact mem_filter.2 ⟨mem_univ _, j', Or.inr hj⟩
  · intro A hA A' hA' e
    have ho := out A (mem_filter.1 hA).2.2
    have ho' := out A' (mem_filter.1 hA').2.2
    funext x y
    by_cases hxy : x ∈ S ∧ y ∈ S
    · obtain ⟨i, rfl⟩ := hφ' x hxy.1
      obtain ⟨j, rfl⟩ := hφ' y hxy.2
      exact congrFun (congrFun e i) j
    · have h1 : ¬ A x y = true := fun h => hxy (ho x y h)
      have h2 : ¬ A' x y = true := fun h => hxy (ho' x y h)
      simp only [Bool.not_eq_true] at h1 h2
      rw [h1, h2]
  · intro B hB
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 hB).2
    let A : Fin n → Fin n → Bool := fun x y => decide (∃ i j, φ i = x ∧ φ j = y ∧ B i j = true)
    have hr : res A = B := by
      funext i j
      rw [Bool.eq_iff_iff]
      simp only [res, A, decide_eq_true_eq]
      constructor
      · rintro ⟨i', j', e1, e2, h⟩
        rw [← φ.injective e1, ← φ.injective e2]; exact h
      · intro h; exact ⟨i, j, rfl, rfl, h⟩
    have ho : ∀ x y, A x y = true → x ∈ S ∧ y ∈ S := by
      intro x y h
      simp only [A, decide_eq_true_eq] at h
      obtain ⟨i, j, rfl, rfl, _⟩ := h
      exact ⟨hφ i, hφ j⟩
    refine ⟨A, mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, ?_⟩, hr⟩
    · rw [← ones_res A ho, hr]; exact h1
    · rw [← idem_res A ho, hr]; exact h2
    · ext x
      constructor
      · intro hx
        obtain ⟨y, hy | hy⟩ := (mem_filter.1 hx).2
        · exact (ho _ _ hy).1
        · exact (ho _ _ hy).2
      · intro hx
        obtain ⟨i, rfl⟩ := hφ' x hx
        have hi : i ∈ supp B := by rw [h3]; exact mem_univ i
        obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
        rw [← hr] at hj
        exact mem_filter.2 ⟨mem_univ _, φ j, hj⟩

lemma m_sum (n k : ℕ) : m n k = ∑ s ∈ range (k + 1), n.choose s * c k s := by
  rw [m_eq]
  have h1 : (univ.filter fun A : Fin n → Fin n → Bool => ones A = k ∧ Idem A).card =
      ∑ S : Finset (Fin n), c k S.card := by
    rw [card_eq_sum_card_fiberwise (f := supp) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun S _ => ?_
    rw [filter_filter, fiber]
  have h2 : ∑ S : Finset (Fin n), c k S.card = ∑ s ∈ range (n + 1), n.choose s * c k s := by
    have := sum_powerset_apply_card (x := (univ : Finset (Fin n))) (fun s => c k s)
    rw [powerset_univ] at this
    rw [this]; simp
  have hz : ∀ s, k < s → c k s = 0 := by
    intro s hs
    unfold c
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro B _ ⟨⟨h3, h4⟩, h5⟩
    have := supp_card h4
    rw [h5, card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]
  have e1 : ∑ s ∈ range (n + 1), n.choose s * c k s =
      ∑ s ∈ range (n + k + 1), n.choose s * c k s :=
    sum_subset (range_subset_range.2 (by omega)) fun s _ hs => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hs), zero_mul]
  have e2 : ∑ s ∈ range (k + 1), n.choose s * c k s =
      ∑ s ∈ range (n + k + 1), n.choose s * c k s :=
    sum_subset (range_subset_range.2 (by omega)) fun s _ hs => by
      rw [hz s (by simpa using hs), mul_zero]
  rw [e1, e2]

/-! ### Listing the matrices with few ones -/

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allTo f n

def bit (B t : ℕ) : ℕ := Nat.land 1 (Nat.shiftRight B t)

def chk (N B : ℕ) : Bool :=
  allTo (fun i => allTo (fun j => Nat.beq (bit B (j + N * i)) 0) N || allTo (fun j =>
    Nat.beq (sumTo (fun l => bit B (l + N * i) * bit B (j + N * l)) N) (bit B (j + N * i))) N) N

def enum (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, k, acc => bif Nat.beq k 0 && P acc then 1 else 0
  | len + 1, k, acc => enum P len k (2 * acc) +
      match k with
      | 0 => 0
      | k + 1 => enum P len k (2 * acc + 1)

lemma sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp [sumTo, ih]

lemma allTo_iff (f : ℕ → Bool) (n : ℕ) : allTo f n = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih => rw [Fin.forall_fin_succ']; simp [allTo, ih, and_comm]

def code : (len : ℕ) → (Fin len → Bool) → ℕ := fun _ v => ∑ t, (v t).toNat * 2 ^ (t : ℕ)

lemma bit_eq (B t : ℕ) : bit B t = B / 2 ^ t % 2 := by
  show 1 &&& (B >>> t) = _
  rw [Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]

lemma bit_code (len : ℕ) : ∀ (v : Fin len → Bool) (t : Fin len), bit (code len v) t = (v t).toNat := by
  induction len with
  | zero => intro v t; exact t.elim0
  | succ len ih =>
    intro v t
    have e : code (len + 1) v = (v 0).toNat + 2 * code len (fun i => v i.succ) := by
      unfold code
      rw [Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · refine sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ]; ring
    have hb : (v 0).toNat < 2 := by cases v 0 <;> simp
    rw [bit_eq, e]
    refine Fin.cases ?_ (fun i => ?_) t
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    · have := ih (fun i => v i.succ) i
      rw [bit_eq] at this
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        show ((v 0).toNat + 2 * code len fun i => v i.succ) / 2 = code len fun i => v i.succ by omega]
      exact this

def cntv {len : ℕ} (v : Fin len → Bool) : ℕ := ∑ t, (v t).toNat

lemma enum_eq (P : ℕ → Bool) (len : ℕ) : ∀ k acc, enum P len k acc =
    ∑ v : Fin len → Bool, if cntv v = k ∧ P (acc * 2 ^ len + code len v) = true then 1 else 0 := by
  induction len with
  | zero =>
    intro k acc
    rw [Fintype.sum_unique]
    cases k <;> cases h : P acc <;> simp [enum, cntv, code, h, Nat.beq]
  | succ len ih =>
    intro k acc
    rw [← (Fin.snocEquiv fun _ : Fin (len + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hc : ∀ (b : Bool) (v : Fin len → Bool),
        cntv (Fin.snocEquiv (fun _ : Fin (len + 1) => Bool) (b, v)) = cntv v + b.toNat := by
      intro b v
      unfold cntv
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snocEquiv]
    have hd : ∀ (b : Bool) (v : Fin len → Bool),
        code (len + 1) (Fin.snocEquiv (fun _ : Fin (len + 1) => Bool) (b, v)) =
          code len v + b.toNat * 2 ^ len := by
      intro b v
      unfold code
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snocEquiv]
    simp only [hc, hd, Bool.toNat_true, Bool.toNat_false]
    refine Eq.trans ?_ (add_comm _ _)
    have e0 : enum P len k (2 * acc) = ∑ v : Fin len → Bool,
        if cntv v + 0 = k ∧ P (acc * 2 ^ (len + 1) + (code len v + 0 * 2 ^ len)) = true
          then 1 else 0 := by
      rw [ih]
      refine sum_congr rfl fun v _ => ?_
      rw [show 2 * acc * 2 ^ len + code len v =
        acc * 2 ^ (len + 1) + (code len v + 0 * 2 ^ len) by ring, add_zero]
    cases k with
    | zero =>
      rw [← e0]
      simp [enum]
    | succ k =>
      rw [← e0]
      show _ + enum P len k (2 * acc + 1) = _
      congr 1
      rw [ih]
      refine sum_congr rfl fun v _ => ?_
      rw [show (2 * acc + 1) * 2 ^ len + code len v =
        acc * 2 ^ (len + 1) + (code len v + 1 * 2 ^ len) by ring]
      simp only [Nat.add_right_cancel_iff]

def flat (N : ℕ) : (Fin N → Fin N → Bool) ≃ (Fin (N * N) → Bool) :=
  (Equiv.curry (Fin N) (Fin N) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

lemma flat_apply (N : ℕ) (A : Fin N → Fin N → Bool) (i j : Fin N) :
    flat N A (finProdFinEquiv (i, j)) = A i j := by
  simp [flat, Equiv.arrowCongr]

lemma bit_flat (N : ℕ) (A : Fin N → Fin N → Bool) (i j : Fin N) :
    bit (code (N * N) (flat N A)) (j + N * i) = (A i j).toNat := by
  rw [← flat_apply N A i j, ← bit_code]
  rfl

lemma chk_iff (N : ℕ) (A : Fin N → Fin N → Bool) :
    chk N (code (N * N) (flat N A)) = true ↔ Idem A := by
  unfold chk Idem
  rw [allTo_iff]
  refine forall_congr' fun i => ?_
  rw [Bool.or_eq_true, allTo_iff, allTo_iff]
  simp only [Nat.beq_eq, sumTo_eq, bit_flat]
  constructor
  · rintro (h | h)
    · intro j; simp [h]
    · exact h
  · exact Or.inr

lemma cntv_flat (N : ℕ) (A : Fin N → Fin N → Bool) : cntv (flat N A) = ones A := by
  unfold cntv ones
  rw [← finProdFinEquiv.sum_comp, card_filter]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨i, j⟩ := p
  rw [flat_apply]
  cases A i j <;> simp

lemma m_eq_enum (N k : ℕ) : m N k = enum (chk N) (N * N) k 0 := by
  rw [enum_eq, m_eq, card_filter, ← (flat N).sum_comp]
  refine sum_congr rfl fun A _ => ?_
  simp only [cntv_flat, zero_mul, zero_add, chk_iff]

lemma v00 : m 0 0 = 1 := by
  rw [m_eq_enum]; decide +kernel

lemma v10 : m 0 1 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v11 : m 1 1 = 1 := by
  rw [m_eq_enum]; decide +kernel

lemma v20 : m 0 2 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v21 : m 1 2 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v22 : m 2 2 = 5 := by
  rw [m_eq_enum]; decide +kernel

lemma v30 : m 0 3 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v31 : m 1 3 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v32 : m 2 3 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v33 : m 3 3 = 19 := by
  rw [m_eq_enum]; decide +kernel

lemma v40 : m 0 4 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v41 : m 1 4 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v42 : m 2 4 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v43 : m 3 4 = 12 := by
  rw [m_eq_enum]; decide +kernel

lemma v44 : m 4 4 = 153 := by
  rw [m_eq_enum]; decide +kernel

lemma v50 : m 0 5 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v51 : m 1 5 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v52 : m 2 5 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v53 : m 3 5 = 0 := by
  rw [m_eq_enum]; decide +kernel

lemma v54 : m 4 5 = 96 := by
  rw [m_eq_enum]; decide +kernel

lemma v55 : m 5 5 = 1111 := by
  rw [m_eq_enum]; decide +kernel

/-! ### The table -/

lemma ch (n k : ℕ) : (n.choose (k + 1) : ℚ) = n.choose k * ((n : ℚ) - k) / (k + 1) := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hk]
  have h := Nat.choose_succ_right_eq n k
  rcases Nat.lt_or_ge n k with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [← Nat.cast_sub h1]; exact_mod_cast h

lemma ch1 (n : ℕ) : (n.choose 1 : ℚ) = n := by simp
lemma ch2 (n : ℕ) : (n.choose 2 : ℚ) = n * (n - 1) / 2 := by rw [ch n 1, ch1]; norm_num
lemma ch3 (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  rw [ch n 2, ch2]; push_cast; ring
lemma ch4 (n : ℕ) : (n.choose 4 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  rw [ch n 3, ch3]; push_cast; ring
lemma ch5 (n : ℕ) : (n.choose 5 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 := by
  rw [ch n 4, ch4]; push_cast; ring

lemma tab0 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (0 + 1), n.choose s * C s)
    (v0 : M 0 = 1) (n : ℕ) :
    (M n : ℚ) = 1 := by
  have c0 : C 0 = 1 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0]
  push_cast
  simp

lemma tab1 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (1 + 1), n.choose s * C s)
    (v0 : M 0 = 0) (v1 : M 1 = 1) (n : ℕ) :
    (M n : ℚ) = n := by
  have c0 : C 0 = 0 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl, show Nat.choose 0 1 = 0 from rfl] at this
    omega
  have c1 : C 1 = 1 := by
    have := h 1
    rw [v1] at this
    simp only [sum_range_succ, sum_range_zero, c0, show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0, c1]
  push_cast
  rw [ch1]
  ring

lemma tab2 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (2 + 1), n.choose s * C s)
    (v0 : M 0 = 0) (v1 : M 1 = 0) (v2 : M 2 = 5) (n : ℕ) :
    (M n : ℚ) = 5 * ((n : ℚ) - 1) * n / 2 := by
  have c0 : C 0 = 0 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl, show Nat.choose 0 1 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl] at this
    omega
  have c1 : C 1 = 0 := by
    have := h 1
    rw [v1] at this
    simp only [sum_range_succ, sum_range_zero, c0, show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl, show Nat.choose 1 2 = 0 from rfl] at this
    omega
  have c2 : C 2 = 5 := by
    have := h 2
    rw [v2] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0, c1, c2]
  push_cast
  rw [ch2]
  ring

lemma tab3 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (3 + 1), n.choose s * C s)
    (v0 : M 0 = 0) (v1 : M 1 = 0) (v2 : M 2 = 0) (v3 : M 3 = 19) (n : ℕ) :
    (M n : ℚ) = 19 * (((n : ℚ) - 2) * ((n : ℚ) - 1) * n / 6) := by
  have c0 : C 0 = 0 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl, show Nat.choose 0 1 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl, show Nat.choose 0 3 = 0 from rfl] at this
    omega
  have c1 : C 1 = 0 := by
    have := h 1
    rw [v1] at this
    simp only [sum_range_succ, sum_range_zero, c0, show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl, show Nat.choose 1 2 = 0 from rfl, show Nat.choose 1 3 = 0 from rfl] at this
    omega
  have c2 : C 2 = 0 := by
    have := h 2
    rw [v2] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl, show Nat.choose 2 3 = 0 from rfl] at this
    omega
  have c3 : C 3 = 19 := by
    have := h 3
    rw [v3] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, show Nat.choose 3 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 3 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3]
  push_cast
  rw [ch3]
  ring

lemma tab4 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (4 + 1), n.choose s * C s)
    (v0 : M 0 = 0) (v1 : M 1 = 0) (v2 : M 2 = 0) (v3 : M 3 = 12) (v4 : M 4 = 153) (n : ℕ) :
    (M n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (35 * n - 89) / 8 := by
  have c0 : C 0 = 0 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl, show Nat.choose 0 1 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl, show Nat.choose 0 3 = 0 from rfl, show Nat.choose 0 4 = 0 from rfl] at this
    omega
  have c1 : C 1 = 0 := by
    have := h 1
    rw [v1] at this
    simp only [sum_range_succ, sum_range_zero, c0, show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl, show Nat.choose 1 2 = 0 from rfl, show Nat.choose 1 3 = 0 from rfl, show Nat.choose 1 4 = 0 from rfl] at this
    omega
  have c2 : C 2 = 0 := by
    have := h 2
    rw [v2] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl, show Nat.choose 2 3 = 0 from rfl, show Nat.choose 2 4 = 0 from rfl] at this
    omega
  have c3 : C 3 = 12 := by
    have := h 3
    rw [v3] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, show Nat.choose 3 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 3 = 1 from rfl, show Nat.choose 3 4 = 0 from rfl] at this
    omega
  have c4 : C 4 = 105 := by
    have := h 4
    rw [v4] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 1 = 4 from rfl, show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl, show Nat.choose 4 4 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, c4]
  push_cast
  rw [ch4, ch3]
  ring

lemma tab5 (M C : ℕ → ℕ) (h : ∀ n, M n = ∑ s ∈ range (5 + 1), n.choose s * C s)
    (v0 : M 0 = 0) (v1 : M 1 = 0) (v2 : M 2 = 0) (v3 : M 3 = 0) (v4 : M 4 = 96) (v5 : M 5 = 1111) (n : ℕ) :
    (M n : ℚ) = ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (631 * n - 2044) / 120 := by
  have c0 : C 0 = 0 := by
    have := h 0
    rw [v0] at this
    simp only [sum_range_succ, sum_range_zero, show Nat.choose 0 0 = 1 from rfl, show Nat.choose 0 1 = 0 from rfl, show Nat.choose 0 2 = 0 from rfl, show Nat.choose 0 3 = 0 from rfl, show Nat.choose 0 4 = 0 from rfl, show Nat.choose 0 5 = 0 from rfl] at this
    omega
  have c1 : C 1 = 0 := by
    have := h 1
    rw [v1] at this
    simp only [sum_range_succ, sum_range_zero, c0, show Nat.choose 1 0 = 1 from rfl, show Nat.choose 1 1 = 1 from rfl, show Nat.choose 1 2 = 0 from rfl, show Nat.choose 1 3 = 0 from rfl, show Nat.choose 1 4 = 0 from rfl, show Nat.choose 1 5 = 0 from rfl] at this
    omega
  have c2 : C 2 = 0 := by
    have := h 2
    rw [v2] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl, show Nat.choose 2 3 = 0 from rfl, show Nat.choose 2 4 = 0 from rfl, show Nat.choose 2 5 = 0 from rfl] at this
    omega
  have c3 : C 3 = 0 := by
    have := h 3
    rw [v3] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, show Nat.choose 3 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 3 = 1 from rfl, show Nat.choose 3 4 = 0 from rfl, show Nat.choose 3 5 = 0 from rfl] at this
    omega
  have c4 : C 4 = 96 := by
    have := h 4
    rw [v4] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 1 = 4 from rfl, show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl, show Nat.choose 4 4 = 1 from rfl, show Nat.choose 4 5 = 0 from rfl] at this
    omega
  have c5 : C 5 = 631 := by
    have := h 5
    rw [v5] at this
    simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, c4, show Nat.choose 5 0 = 1 from rfl, show Nat.choose 5 1 = 5 from rfl, show Nat.choose 5 2 = 10 from rfl, show Nat.choose 5 3 = 10 from rfl, show Nat.choose 5 4 = 5 from rfl, show Nat.choose 5 5 = 1 from rfl] at this
    omega
  rw [h]
  simp only [sum_range_succ, sum_range_zero, c0, c1, c2, c3, c4, c5]
  push_cast
  rw [ch5, ch4]
  ring

end OMA.P_oeis_a086922_c2

open OMA.S_oeis_a086922_c2 OMA.P_oeis_a086922_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a086922_c2.main := by
  intro n _
  exact ⟨tab0 (fun n => m n 0) (c 0) (fun n => m_sum n 0) v00 n,
    tab1 (fun n => m n 1) (c 1) (fun n => m_sum n 1) v10 v11 n,
    tab2 (fun n => m n 2) (c 2) (fun n => m_sum n 2) v20 v21 v22 n,
    tab3 (fun n => m n 3) (c 3) (fun n => m_sum n 3) v30 v31 v32 v33 n,
    tab4 (fun n => m n 4) (c 4) (fun n => m_sum n 4) v40 v41 v42 v43 v44 n,
    tab5 (fun n => m n 5) (c 5) (fun n => m_sum n 5) v50 v51 v52 v53 v54 v55 n⟩
