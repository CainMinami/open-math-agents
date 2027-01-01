import OMAStatements.S_oeis_a222777_c2
import Mathlib

namespace A222777P
open Finset OMA.S_oeis_a222777_c2

/-! The former edition's definitions (statements/oeis-a222777.lean upstream), copied word
for word, with its `coeff` renamed `pcoeff`. -/

def choices (k : ℕ) (blocked : List ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  (∑ c ∈ Finset.range k \ blocked.toFinset, f c k) +
    if k < 7 then f k (k+1) else 0

def remember (c : ℕ) (prev : List ℕ) := c :: prev.take 1

def rows : ℕ → ℕ → List ℕ → List ℕ → ℤ
  | 0, _, _, _ => 1
  | n+1, k, left, right =>
      choices k left (fun c j => choices j right (fun e l =>
        rows n l (remember e right) (remember c left)))

def pcoeff : ℕ → ℤ
  | 0 => 0
  | n+1 => rows (n+1) 0 [] []

/-! The former edition's merged proof (proofs/oeis-a222777.lean upstream), copied, with
`coeff` renamed `pcoeff` and its `Good` renamed `GoodL`. -/

def T (k d : ℕ) (g : ℕ → ℤ) :=
  ((k-d:ℕ):ℤ)*g k + if k < 7 then g (k+1) else 0
def nextD (d : ℕ) := if d=0 then 1 else 2
def F : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 1
  | n+1,k,d => T k d fun j => T j d fun l => F n l (nextD d)

def GoodL (k d : ℕ) (s : List ℕ) := s.toFinset ⊆ range k ∧ s.toFinset.card=d

lemma GoodL.mono {k d l s} (p : GoodL k d s) (h : k≤l) : GoodL l d s :=
  ⟨p.1.trans (range_mono h),p.2⟩

lemma reduce {k d s} {f : ℕ → ℕ → ℤ} {g : ℕ → ℤ} (p : GoodL k d s)
    (h : ∀ c j, k≤j → GoodL j (nextD d) (remember c s) → f c j=g j) :
    choices k s f = T k d g := by
  have keep (c j) (hj : k≤j) (hc : c<j) (fresh : c∉s.toFinset) : f c j=g j := by
    apply h c j hj
    constructor
    · intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl|hx
      · exact mem_range.mpr hc
      exact (p.mono hj).1 (List.mem_toFinset.mpr (List.mem_of_mem_take hx))
    rw [← p.2]
    cases s with
    | nil => rfl
    | cons x t =>
      have e : c ≠ x := fun r => fresh (by simp [r])
      simp [remember,nextD,e]
  have e : ∀ c ∈ range k \ s.toFinset, f c k=g k := fun c hc =>
    keep c k le_rfl (mem_range.mp (mem_sdiff.mp hc).1) (mem_sdiff.mp hc).2
  rw [choices,T,sum_congr rfl e,sum_const,card_sdiff_of_subset p.1,card_range,p.2,nsmul_eq_mul,
    keep k (k+1) (Nat.le_succ k) (by omega) (fun h => lt_irrefl _ (mem_range.mp (p.1 h)))]

lemma count (n) {l r k d} (hl : GoodL k d l) (hr : GoodL k d r) : rows n k l r = F n k d := by
  induction n generalizing l r k d with
  | zero => rfl
  | succ n ih =>
    rw [rows,F]
    refine reduce hl fun c j u h => reduce (hr.mono u) fun e i v p => ih p (h.mono v)

lemma F_all (n : ℕ) :
    F n 7 2 = 25 ^ n ∧ F n 6 2 = 25 ^ n ∧ 2 * F n 5 2 = 9 ^ n + 25 ^ n ∧
    6 * F n 4 2 = 2 * 4 ^ n + 3 * 9 ^ n + 25 ^ n ∧
    24 * F n 3 2 = 9 + 8 * 4 ^ n + 6 * 9 ^ n + 25 ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    obtain ⟨h7, h6, h5, h4, h3⟩ := ih
    simp only [F, T, nextD, pow_succ]
    norm_num
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma four_mul_coeff (t : ℕ) :
    4 * pcoeff (t + 3) = 9 + 32 * 4 ^ t + 60 * 9 ^ t + 35 * 25 ^ t := by
  have hc : pcoeff (t + 3) = F (t + 3) 0 0 := by
    exact count _ (by simp [GoodL]) (by simp [GoodL])
  have hstart : F (t + 3) 0 0 = 6 * F t 3 2 + 18 * F t 4 2 + 9 * F t 5 2 + F t 6 2 := by
    simp [F, T, nextD]; ring
  obtain ⟨_, h6, h5, h4, h3⟩ := F_all t
  linarith

theorem parentClaim :
    (∀ m, pcoeff m - 39*shift pcoeff 1 m + 399*shift pcoeff 2 m
      - 1261*shift pcoeff 3 m + 900*shift pcoeff 4 m = numerator m) ∧
    (∀ t, 4*pcoeff (t+3) = 9 + 4*2^(2*t+3) + 20*3^(2*t+1) + 7*5^(2*t+1)) := by
  refine ⟨fun m => ?_,fun t => ?_⟩
  · have h := four_mul_coeff
    have a : pcoeff 1 = 2 := by decide +kernel
    have b : pcoeff 2 = 7 := by decide +kernel
    obtain _|_|_|_|_|_|_|t := m
    rotate_left 7
    · simp [shift,numerator]
      have e := h t
      have f := h (t+1)
      have g := h (t+2)
      have i := h (t+3)
      have j := h (t+4)
      simp only [pow_succ] at f g i j
      linarith
    all_goals
      have c := h 0
      have d := h 1
      have e := h 2
      have f := h 3
      norm_num [shift,numerator,show pcoeff 0=0 by rfl,a,b] at c d e f ⊢ <;> omega
  · rw [four_mul_coeff]
    simp only [pow_add,pow_mul]
    norm_num
    ring

/-! New here: the recursion counts the arrays of the entry's name. -/

abbrev Row := Fin 7 × Fin 7

/-- A colour may be placed in a cell when it is an introduced colour (below `k`) that is not
blocked, or the next new colour `k`. -/
def okN (k : ℕ) (B : List ℕ) (c : ℕ) : Prop := (c < k ∧ c ∉ B) ∨ c = k

instance (k : ℕ) (B : List ℕ) (c : ℕ) : Decidable (okN k B c) := by unfold okN; infer_instance

/-- The number of introduced colours after placing colour `c`. -/
def bump (k c : ℕ) : ℕ := if c < k then k else k + 1

/-- The rows `G 0, G 1, ...` (the first `m`) are chosen as the former edition's recursion chooses them. -/
def chainN : ℕ → ℕ → List ℕ → List ℕ → (ℕ → Row) → Prop
  | 0, _, _, _, _ => True
  | m+1, k, L, R, G =>
      okN k L (G 0).1 ∧ okN (bump k (G 0).1) R (G 0).2 ∧
      chainN m (bump (bump k (G 0).1) (G 0).2) (remember (G 0).2 R) (remember (G 0).1 L)
        (fun i => G (i+1))

/-- A row function on `Fin m`, extended by zeros. -/
def ext {m : ℕ} (g : Fin m → Row) (i : ℕ) : Row := if h : i < m then g ⟨i, h⟩ else (0, 0)

lemma ext_cons_zero {m : ℕ} (s : Row) (g : Fin m → Row) :
    ext (Fin.cons s g : Fin (m+1) → Row) 0 = s := by
  simp [ext]

lemma ext_cons_succ {m : ℕ} (s : Row) (g : Fin m → Row) :
    (fun i => ext (Fin.cons s g : Fin (m+1) → Row) (i+1)) = ext g := by
  funext i
  unfold ext
  by_cases h : i < m
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => Row) s g ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

lemma bump_le (k : ℕ) (c : Fin 7) (hk : k ≤ 7) : bump k c ≤ 7 := by
  have := c.isLt; unfold bump; split_ifs <;> omega

lemma sumFin (k : ℕ) (hk : k ≤ 7) (B : List ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ c : Fin 7, (if okN k B c then f c (bump k c) else 0) = choices k B f := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun c => if okN k B c then f c (bump k c) else 0) 7]
  have split : ∀ c ∈ range 7, (if okN k B c then f c (bump k c) else 0) =
      (if c < k ∧ c ∉ B then f c k else 0) + (if c = k then f k (k+1) else 0) := by
    intro c _
    unfold okN bump
    by_cases h : c < k
    · have h' : c ≠ k := by omega
      by_cases hb : c ∈ B <;> simp [h, h', hb]
    · by_cases h' : c = k
      · subst h'; simp
      · simp [h, h']
  rw [sum_congr rfl split, sum_add_distrib, ← sum_filter, sum_ite_eq' (range 7) k, choices]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [mem_filter, mem_range, mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
  · simp [mem_range]

lemma card_chain (m : ℕ) : ∀ (k : ℕ) (L R : List ℕ), k ≤ 7 →
    (Nat.card {g : Fin m → Row // chainN m k L R (ext g)} : ℤ) = rows m k L R := by
  induction m with
  | zero =>
    intro k L R _
    simp [chainN, rows]
  | succ m ih =>
    intro k L R hk
    have e : {g : Fin (m+1) → Row // chainN (m+1) k L R (ext g)} ≃
        {p : Row × (Fin m → Row) // okN k L p.1.1 ∧ okN (bump k p.1.1) R p.1.2 ∧
          chainN m (bump (bump k p.1.1) p.1.2) (remember p.1.2 R) (remember p.1.1 L) (ext p.2)} :=
      (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => Row)) (fun p => by
        change _ ↔ chainN (m+1) k L R (ext (Fin.cons p.1 p.2 : Fin (m+1) → Row))
        rw [chainN, ext_cons_zero, ext_cons_succ])).symm
    rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype (fun (s : Row) (g : Fin m → Row) =>
      okN k L s.1 ∧ okN (bump k s.1) R s.2 ∧
        chainN m (bump (bump k s.1) s.2) (remember s.2 R) (remember s.1 L) (ext g)))),
      Nat.card_sigma, Nat.cast_sum, Fintype.sum_prod_type, rows]
    rw [← sumFin k hk]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : okN k L c
    · rw [if_pos hc, ← sumFin _ (bump_le k c hk)]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : okN (bump k c) R d
      · rw [if_pos hd]
        simp only [hc, hd, true_and]
        exact ih _ _ _ (bump_le _ d (bump_le k c hk))
      · rw [if_neg hd]
        simp [hd]
    · rw [if_neg hc]
      simp [hc]

/-- The value in place `p` of the row-major order. -/
def cv (G : ℕ → Row) (p : ℕ) : Fin 7 := if p % 2 = 0 then (G (p/2)).1 else (G (p/2)).2

/-- The entry's conditions on the rows `G 0, ..., G (m-1)`, placed after rows that introduced `k`
colours and that block the lists `L` (left cell) and `R` (right cell) of the first two rows. -/
def GSN (m k : ℕ) (L R : List ℕ) (G : ℕ → Row) : Prop :=
  (∀ i, i + 2 < m → (G i).1 ≠ (G (i+2)).1 ∧ (G i).2 ≠ (G (i+2)).2) ∧
  (∀ i, i + 1 < m → (G i).1 ≠ (G (i+1)).2 ∧ (G i).2 ≠ (G (i+1)).1) ∧
  (0 < m → ((G 0).1 : ℕ) ∉ L ∧ ((G 0).2 : ℕ) ∉ R) ∧
  (1 < m → ((G 1).1 : ℕ) ∉ R.take 1 ∧ ((G 1).2 : ℕ) ∉ L.take 1) ∧
  (∀ p, p < 2 * m → ∀ c : ℕ, c < (cv G p : ℕ) → c < k ∨ ∃ q, q < p ∧ (cv G q : ℕ) = c)

lemma cv_shift (G : ℕ → Row) (p : ℕ) : cv G (p + 2) = cv (fun i => G (i+1)) p := by
  unfold cv
  have h1 : (p + 2) % 2 = p % 2 := by omega
  have h2 : (p + 2) / 2 = p / 2 + 1 := by omega
  rw [h1, h2]

lemma cv_zero (G : ℕ → Row) : cv G 0 = (G 0).1 := by simp [cv]
lemma cv_one (G : ℕ → Row) : cv G 1 = (G 0).2 := by simp [cv]

lemma bump_lt {k c : ℕ} (h : c ≤ k) (d : ℕ) : d < bump k c ↔ d < k ∨ d = c := by
  unfold bump; split_ifs <;> omega

lemma le_bump (k c : ℕ) : k ≤ bump k c := by unfold bump; split_ifs <;> omega

lemma peel (m k : ℕ) (L R : List ℕ) (G : ℕ → Row) (hL : ∀ c ∈ L, c < k) (hR : ∀ c ∈ R, c < k) :
    GSN (m+1) k L R G ↔ okN k L (G 0).1 ∧ okN (bump k (G 0).1) R (G 0).2 ∧
      GSN m (bump (bump k (G 0).1) (G 0).2) (remember (G 0).2 R) (remember (G 0).1 L)
        (fun i => G (i+1)) := by
  unfold GSN okN
  simp only [remember, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false, not_or, zero_add, Nat.reduceAdd]
  constructor
  · rintro ⟨hV, hD, hP0, hP1, hG⟩
    obtain ⟨haL, hbR⟩ := hP0 (by omega)
    have hak : ((G 0).1 : ℕ) ≤ k := by
      by_contra hc
      rcases hG 0 (by omega) k (by rw [cv_zero]; omega) with h | ⟨q, hq, _⟩ <;> omega
    have hb1 : ((G 0).2 : ℕ) ≤ bump k (G 0).1 := by
      by_contra hc
      rcases hG 1 (by omega) (bump k (G 0).1) (by rw [cv_one]; omega) with h | ⟨q, hq, hqv⟩
      · have := le_bump k (G 0).1; omega
      · have : q = 0 := by omega
        subst this; rw [cv_zero] at hqv
        have := (bump_lt hak ((G 0).1 : ℕ)).2 (Or.inr rfl)
        omega
    have F1 := bump_lt hak
    have F2 := bump_lt hb1
    refine ⟨?_, ?_, fun i hi => hV (i+1) (by omega), fun i hi => hD (i+1) (by omega), ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge ((G 0).1 : ℕ) k with h | h
      · exact Or.inl ⟨h, haL⟩
      · exact Or.inr (by omega)
    · rcases Nat.lt_or_ge ((G 0).2 : ℕ) (bump k (G 0).1) with h | h
      · exact Or.inl ⟨h, hbR⟩
      · exact Or.inr (by omega)
    · intro hm
      have h1 := hD 0 (by omega)
      have h2 := hP1 (by omega)
      simp only [zero_add] at h1
      exact ⟨⟨fun h => h1.2 (Fin.ext h.symm), h2.1⟩, fun h => h1.1 (Fin.ext h.symm), h2.2⟩
    · intro hm
      have h1 := hV 0 (by omega)
      simp only [zero_add] at h1
      exact ⟨fun h => h1.1 (Fin.ext h.symm), fun h => h1.2 (Fin.ext h.symm)⟩
    · intro p hp c hc
      rw [← cv_shift] at hc
      rcases hG (p+2) (by omega) c hc with h | ⟨q, hq, hqv⟩
      · left; exact (F2 c).2 (Or.inl ((F1 c).2 (Or.inl h)))
      · rcases Nat.lt_or_ge q 2 with h2 | h2
        · left
          interval_cases q
          · rw [cv_zero] at hqv; exact (F2 c).2 (Or.inl ((F1 c).2 (Or.inr hqv.symm)))
          · rw [cv_one] at hqv; exact (F2 c).2 (Or.inr hqv.symm)
        · right
          obtain ⟨q, rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
          refine ⟨q, by omega, ?_⟩
          rw [← cv_shift]; exact hqv
  · rintro ⟨hA, hB, hV, hD, hP0, hP1, hG⟩
    have hak : ((G 0).1 : ℕ) ≤ k := by rcases hA with h | h <;> omega
    have hb1 : ((G 0).2 : ℕ) ≤ bump k (G 0).1 := by rcases hB with h | h <;> omega
    have F1 := bump_lt hak
    have F2 := bump_lt hb1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · have := hP1 (by omega)
        simp only [zero_add]
        exact ⟨fun h => this.1 (by rw [h]), fun h => this.2 (by rw [h])⟩
      · exact hV i (by omega)
    · intro i hi
      rcases i with _ | i
      · have := hP0 (by omega)
        simp only [zero_add]
        exact ⟨fun h => this.2.1 (by rw [h]), fun h => this.1.1 (by rw [h])⟩
      · exact hD i (by omega)
    · intro _
      constructor
      · rcases hA with h | h
        · exact h.2
        · intro hm; have := hL _ hm; omega
      · rcases hB with h | h
        · exact h.2
        · intro hm; have := hR _ hm; have := le_bump k (G 0).1; omega
    · intro hm
      have := hP0 (by omega)
      exact ⟨this.1.2, this.2.2⟩
    · intro p hp c hc
      rcases Nat.lt_or_ge p 2 with h2 | h2
      · interval_cases p
        · rw [cv_zero] at hc; left; omega
        · rw [cv_one] at hc
          rcases (F1 c).1 (by omega) with h | h
          · left; exact h
          · right; exact ⟨0, by omega, by rw [cv_zero]; exact h.symm⟩
      · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
        rw [cv_shift] at hc
        rcases hG p (by omega) c hc with h | ⟨q, hq, hqv⟩
        · rcases (F2 c).1 h with h' | h'
          · rcases (F1 c).1 h' with h'' | h''
            · left; exact h''
            · right; exact ⟨0, by omega, by rw [cv_zero]; exact h''.symm⟩
          · right; exact ⟨1, by omega, by rw [cv_one]; exact h'.symm⟩
        · right
          refine ⟨q + 2, by omega, ?_⟩
          rw [cv_shift]; exact hqv

lemma inv_next (k : ℕ) (L R : List ℕ) (a b : ℕ) (hL : ∀ c ∈ L, c < k) (hR : ∀ c ∈ R, c < k)
    (hA : okN k L a) (hB : okN (bump k a) R b) :
    (∀ c ∈ remember b R, c < bump (bump k a) b) ∧ (∀ c ∈ remember a L, c < bump (bump k a) b) := by
  have hak : a ≤ k := by unfold okN at hA; omega
  have hb1 : b ≤ bump k a := by unfold okN at hB; omega
  have F1 := bump_lt hak
  have F2 := bump_lt hb1
  have l1 := le_bump k a
  have l2 := le_bump (bump k a) b
  constructor
  · intro c hc
    simp only [remember, List.mem_cons] at hc
    rcases hc with hc | hc
    · subst hc; exact (F2 c).2 (Or.inr rfl)
    · have := hR c (List.mem_of_mem_take hc); omega
  · intro c hc
    simp only [remember, List.mem_cons] at hc
    rcases hc with hc | hc
    · subst hc; exact (F2 c).2 (Or.inl ((F1 c).2 (Or.inr rfl)))
    · have := hL c (List.mem_of_mem_take hc); omega

lemma chain_iff (m : ℕ) : ∀ (k : ℕ) (L R : List ℕ) (G : ℕ → Row),
    (∀ c ∈ L, c < k) → (∀ c ∈ R, c < k) → (GSN m k L R G ↔ chainN m k L R G) := by
  induction m with
  | zero =>
    intro k L R G _ _
    simp only [chainN, iff_true]
    refine ⟨fun i hi => by omega, fun i hi => by omega, fun h => by omega, fun h => by omega,
      fun p hp => by omega⟩
  | succ m ih =>
    intro k L R G hL hR
    rw [peel m k L R G hL hR, chainN]
    constructor
    · rintro ⟨hA, hB, h⟩
      obtain ⟨i1, i2⟩ := inv_next k L R _ _ hL hR hA hB
      exact ⟨hA, hB, (ih _ _ _ _ i1 i2).1 h⟩
    · rintro ⟨hA, hB, h⟩
      obtain ⟨i1, i2⟩ := inv_next k L R _ _ hL hR hA hB
      exact ⟨hA, hB, (ih _ _ _ _ i1 i2).2 h⟩

lemma fin2 (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | _, h⟩
  · left; rfl
  · right; rfl
  · omega

lemma goodIff {n : ℕ} (x : Fin n → Fin 2 → Fin 7) :
    Good x ↔ GSN n 0 [] [] (ext (fun i => (x i 0, x i 1))) := by
  set G := ext (fun i => (x i 0, x i 1)) with hG
  have hGi : ∀ i : Fin n, G i = (x i 0, x i 1) := fun i => by simp [hG, ext, i.isLt]
  have hcv : ∀ (i : Fin n) (j : Fin 2), cv G (2 * i + j) = x i j := by
    intro i j
    rcases fin2 j with rfl | rfl
    · have h1 : (2 * (i : ℕ) + ((0 : Fin 2) : ℕ)) % 2 = 0 := by simp
      have h2 : (2 * (i : ℕ) + ((0 : Fin 2) : ℕ)) / 2 = i := by simp
      unfold cv; rw [if_pos h1, h2, hGi]
    · have h1 : ¬ (2 * (i : ℕ) + ((1 : Fin 2) : ℕ)) % 2 = 0 := by simp <;> omega
      have h2 : (2 * (i : ℕ) + ((1 : Fin 2) : ℕ)) / 2 = i := by simp <;> omega
      unfold cv; rw [if_neg h1, h2, hGi]
  have hcvp : ∀ p, p < 2 * n → ∃ (i : Fin n) (j : Fin 2), p = 2 * i + j := by
    intro p hp
    exact ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by show p = 2 * (p / 2) + p % 2; omega⟩
  unfold Good GSN
  simp only [List.not_mem_nil, not_false_eq_true, and_self, implies_true, List.take_nil, true_and,
    Nat.not_lt_zero, false_or]
  constructor
  · rintro ⟨hd, hg⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun p hp c hc => ?_⟩
    · have e1 := hGi ⟨i, by omega⟩; have e2 := hGi ⟨i+2, hi⟩
      simp only at e1 e2
      rw [e1, e2]
      exact ⟨hd ⟨i, by omega⟩ ⟨i+2, hi⟩ 0 0 (by simp [Nat.dist]),
        hd ⟨i, by omega⟩ ⟨i+2, hi⟩ 1 1 (by simp [Nat.dist])⟩
    · have e1 := hGi ⟨i, by omega⟩; have e2 := hGi ⟨i+1, hi⟩
      simp only at e1 e2
      rw [e1, e2]
      exact ⟨hd ⟨i, by omega⟩ ⟨i+1, hi⟩ 0 1 (by simp [Nat.dist] <;> omega),
        hd ⟨i, by omega⟩ ⟨i+1, hi⟩ 1 0 (by simp [Nat.dist] <;> omega)⟩
    · obtain ⟨i, j, rfl⟩ := hcvp p hp
      rw [hcv] at hc
      obtain ⟨i', j', hlt, hv⟩ := hg i j ⟨c, by omega⟩ (by rw [Fin.lt_def]; exact hc)
      refine ⟨2 * i' + j', hlt, ?_⟩
      rw [hcv, hv]
  · rintro ⟨hV, hD, hg⟩
    refine ⟨fun i i' j j' h => ?_, fun i j c hc => ?_⟩
    · have hi := i.isLt; have hi' := i'.isLt
      have hj := j.isLt; have hj' := j'.isLt
      unfold Nat.dist at h
      rcases fin2 j with rfl | rfl <;> rcases fin2 j' with rfl | rfl <;>
        simp only [Fin.val_zero, Fin.val_one] at h
      · rcases Nat.lt_or_ge (i : ℕ) i' with hlt | hlt
        · have := (hV i (by omega)).1
          rw [hGi i, show (i : ℕ) + 2 = i' by omega, hGi i'] at this; exact this
        · have := (hV i' (by omega)).1
          rw [hGi i', show (i' : ℕ) + 2 = i by omega, hGi i] at this; exact fun h => this h.symm
      · rcases Nat.lt_or_ge (i : ℕ) i' with hlt | hlt
        · have := (hD i (by omega)).1
          rw [hGi i, show (i : ℕ) + 1 = i' by omega, hGi i'] at this; exact this
        · have := (hD i' (by omega)).2
          rw [hGi i', show (i' : ℕ) + 1 = i by omega, hGi i] at this; exact fun h => this h.symm
      · rcases Nat.lt_or_ge (i : ℕ) i' with hlt | hlt
        · have := (hD i (by omega)).2
          rw [hGi i, show (i : ℕ) + 1 = i' by omega, hGi i'] at this; exact this
        · have := (hD i' (by omega)).1
          rw [hGi i', show (i' : ℕ) + 1 = i by omega, hGi i] at this; exact fun h => this h.symm
      · rcases Nat.lt_or_ge (i : ℕ) i' with hlt | hlt
        · have := (hV i (by omega)).2
          rw [hGi i, show (i : ℕ) + 2 = i' by omega, hGi i'] at this; exact this
        · have := (hV i' (by omega)).2
          rw [hGi i', show (i' : ℕ) + 2 = i by omega, hGi i] at this; exact fun h => this h.symm
    · have hp : 2 * (i : ℕ) + j < 2 * n := by have := i.isLt; have := j.isLt; omega
      have hc' : (c : ℕ) < (cv G (2 * i + j) : ℕ) := by rw [hcv]; exact hc
      obtain ⟨q, hq, hqv⟩ := hg _ hp c hc'
      obtain ⟨i', j', rfl⟩ := hcvp q (by omega)
      refine ⟨i', j', hq, ?_⟩
      rw [hcv] at hqv; exact Fin.ext hqv

lemma coeff_eq (n : ℕ) : coeff n = pcoeff n := by
  cases n with
  | zero => simp [coeff, pcoeff]
  | succ n =>
    have e1 : {x : Fin (n+1) → Fin 2 → Fin 7 // Good x} ≃
        {g : Fin (n+1) → Row // chainN (n+1) 0 [] [] (ext g)} :=
      Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv (Fin 7)))
        (fun x => by
          have he : (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv (Fin 7))) x =
              fun i => (x i 0, x i 1) := rfl
          rw [goodIff, he, chain_iff _ _ _ _ _ (by simp) (by simp)])
    rw [coeff, if_neg (Nat.succ_ne_zero n), Nat.card_congr e1, card_chain _ _ _ _ (by norm_num)]
    rfl

end A222777P

theorem OMA.solution : type_of% @OMA.S_oeis_a222777_c2.main := by
  have e : OMA.S_oeis_a222777_c2.coeff = A222777P.pcoeff := funext A222777P.coeff_eq
  rw [e]
  exact A222777P.parentClaim
