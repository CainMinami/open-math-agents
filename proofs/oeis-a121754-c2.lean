import OMAStatements.S_oeis_a121754_c2
import Mathlib

/-!
Proof for A121754 on deco polyominoes.

Plan. Every deco polyomino of height n + 2 is obtained exactly once either by putting a first
column of l cells (1 <= l <= n + 1) in front of a deco polyomino of height n + 1 (when the second
column starts in row 0), or by adding one cell at the bottom of the first column of a deco
polyomino of height n + 1 and moving its other columns up by one row (when the second column, if
any, starts higher). The Finset `E n` lists those of height n + 1 along this decomposition
(`mem_E`, `sum_E`), so there are (n + 1)! of them (`card_E`). In the first case the columns keep
their rows; in the second the first column and all the others end one level higher, so every end
level changes parity. With `Nc n` the total number of columns (`Nc_rec`) this gives a recurrence
for `Ee n` (`Ee_rec`), and eliminating `Nc` gives the entry's recurrence (`Ee_rec2`). Mathar's
recurrence then follows from the first-order relation `step` of the former edition (by @caa1982,
shortened by @VashaTS, @momiji555 and @A9banian). The completing edition for the polyominoes
themselves is by @pankajarm.
-/

namespace OMA.P_oeis_a121754_c2

open OMA.S_oeis_a121754_c2

/-- Shift all columns up by one row. -/
def tr (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map (fun c => (c.1 + 1, c.2))

/-- Add a cell at the bottom of the first column and shift the other columns up by one row. -/
def lift : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: t => (c.1, c.2 + 1) :: tr t

/-- The deco polyominoes of height `n + 1`, listed by the first-column decomposition. -/
def E : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[(0, 1)]}
  | n + 1 => ((Finset.Icc 1 (n + 1)) ×ˢ E n).image (fun p => (0, p.1) :: p.2) ∪ (E n).image lift

lemma diagTops_succ (P : List (ℕ × ℕ)) : ∀ i, diagTops (i + 1) P = (diagTops i P).map (· + 1) := by
  induction P <;> simp [diagTops, *, add_right_comm]

lemma diagTops_tr (P : List (ℕ × ℕ)) : ∀ i, diagTops i (tr P) = diagTops (i + 1) P := by
  induction P <;> simp_all [diagTops, tr] <;> omega

lemma linked_tr : ∀ P : List (ℕ × ℕ), Linked (tr P) ↔ Linked P
  | c :: d :: t => by
    have h := linked_tr (d :: t)
    simp only [tr, List.map_cons, Linked] at h ⊢
    rw [h]
    exact and_congr_left' (by omega)
  | [] | [_] => by simp [tr, Linked]

lemma linked_mono : ∀ (d : ℕ × ℕ) (t : List (ℕ × ℕ)), Linked (d :: t) → ∀ e ∈ t, d.1 ≤ e.1
  | _, [], _ => by simp
  | d, e :: t, h => by
    simp only [Linked] at h
    exact List.forall_mem_cons.2 ⟨h.1.1, fun x hx => h.1.1.trans (linked_mono e t h.2 x hx)⟩

lemma tops_map_succ (m : ℕ) (l : List ℕ) :
    ((l.map (· + 1)).getLast? = some (m + 1) ∧ ∀ h ∈ (l.map (· + 1)).dropLast, h < m + 1) ↔
      (l.getLast? = some m ∧ ∀ h ∈ l.dropLast, h < m) := by
  simp [← List.map_dropLast]

/-- Prepending a first column of `ℓ` cells to a deco polyomino with source column bottom 0. -/
lemma deco_cons (m ℓ : ℕ) (d : ℕ × ℕ) (t : List (ℕ × ℕ)) (hd : d.1 = 0) (hℓ : 1 ≤ ℓ) :
    IsDeco (m + 1) ((0, ℓ) :: d :: t) ↔ ℓ ≤ m ∧ IsDeco m (d :: t) := by
  obtain ⟨y, r, hy⟩ : ∃ y r, diagTops 0 (d :: t) = y :: r := ⟨_, _, rfl⟩
  have h : diagTops 0 ((0, ℓ) :: d :: t) = ℓ :: (y :: r).map (· + 1) := by
    rw [diagTops, diagTops_succ, hy, zero_add, zero_add]
  unfold IsDeco IsDCC
  rw [h, hy, ← tops_map_succ m (y :: r)]
  simp [Linked, hd, hℓ, and_assoc, and_left_comm]
  intros; omega

/-- Adding a cell at the bottom of the first column. -/
lemma deco_lift (m ℓ : ℕ) (t : List (ℕ × ℕ)) (hℓ : 1 ≤ ℓ) :
    IsDeco (m + 1) (lift ((0, ℓ) :: t)) ↔ IsDeco m ((0, ℓ) :: t) := by
  have h : diagTops 0 (lift ((0, ℓ) :: t)) = (diagTops 0 ((0, ℓ) :: t)).map (· + 1) := by
    simp [lift, diagTops, diagTops_tr, diagTops_succ]
  unfold IsDeco IsDCC
  rw [h, tops_map_succ]
  refine and_congr_left' ?_
  cases t with
  | nil => simp [lift, tr, Linked, hℓ]
  | cons d t =>
    have := linked_tr (d :: t)
    simp only [tr, List.map_cons] at this
    simp [lift, tr, Linked, this, hℓ, -List.mem_map, List.forall_mem_map]

lemma deco_head (n : ℕ) (P : List (ℕ × ℕ)) (h : IsDeco n P) : ∃ ℓ t, P = (0, ℓ) :: t ∧ 1 ≤ ℓ := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h
  obtain _ | ⟨⟨a, b⟩, t⟩ := P
  · simp at h1
  obtain rfl : a = 0 := by simpa using h1
  exact ⟨b, t, rfl, h2 (0, b) (by simp)⟩

lemma mem_E : ∀ (n : ℕ) (P : List (ℕ × ℕ)), P ∈ E n ↔ IsDeco (n + 1) P
  | 0, P => by
    rw [E, Finset.mem_singleton]
    refine ⟨by rintro rfl; simp [IsDeco, IsDCC, Linked, diagTops], fun h => ?_⟩
    obtain ⟨ℓ, t, rfl, hℓ⟩ := deco_head _ _ h
    cases t <;> simp [IsDeco, diagTops] at h ⊢ <;> omega
  | n + 1, P => by
    simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, mem_E n,
      Prod.exists]
    constructor
    · rintro (⟨ℓ, Q, ⟨⟨h1, h2⟩, hQ⟩, rfl⟩ | ⟨R, hR, rfl⟩)
      · obtain ⟨k, t, rfl, -⟩ := deco_head _ _ hQ
        exact (deco_cons (n + 1) ℓ _ t rfl h1).2 ⟨h2, hQ⟩
      · obtain ⟨k, t, rfl, hk⟩ := deco_head _ _ hR
        exact (deco_lift (n + 1) k t hk).2 hR
    · intro hP
      obtain ⟨c, t, rfl, hc⟩ := deco_head _ _ hP
      have key : 2 ≤ c → (∀ e ∈ t, 1 ≤ e.1) → ∃ R, IsDeco (n + 1) R ∧ lift R = (0, c) :: t := by
        intro h2 h0
        have hl : lift ((0, c - 1) :: t.map (fun e => (e.1 - 1, e.2))) = (0, c) :: t := by
          simp only [lift, tr, List.map_map, Nat.sub_add_cancel hc]
          conv_rhs => rw [← t.map_id]
          exact congrArg _ (List.map_congr_left fun e he => Prod.ext (Nat.sub_add_cancel (h0 e he)) rfl)
        exact ⟨_, (deco_lift (n + 1) (c - 1) _ (by omega)).1 (by rwa [hl]), hl⟩
      cases t with
      | nil =>
        obtain rfl : c = n + 2 := by simpa [diagTops] using hP.2.1
        exact Or.inr (key (by omega) (by simp))
      | cons d t =>
        rcases Nat.eq_zero_or_pos d.1 with hd | hd
        · obtain ⟨h1, h2⟩ := (deco_cons (n + 1) c d t hd hc).1 hP
          exact Or.inl ⟨c, _, ⟨⟨hc, h1⟩, h2⟩, rfl⟩
        · have h : d.1 < 0 + c := hP.1.2.2.1.2
          exact Or.inr (key (by omega) (List.forall_mem_cons.2
            ⟨hd, fun e he => hd.trans_le (linked_mono d t hP.1.2.2.2 e he)⟩))

lemma lift_inj : Function.Injective lift := fun P Q h => by
  rcases P with _ | ⟨⟨a, b⟩, t⟩ <;> rcases Q with _ | ⟨⟨c, d⟩, s⟩ <;> simp [lift, tr] at h ⊢
  refine ⟨h.1, (List.map_injective_iff.2 fun x y h => ?_) h.2⟩
  simpa [Prod.ext_iff] using h

lemma sum_E (f : List (ℕ × ℕ) → ℚ) (n : ℕ) :
    ∑ P ∈ E (n + 1), f P = (∑ ℓ ∈ Finset.Icc 1 (n + 1), ∑ Q ∈ E n, f ((0, ℓ) :: Q)) +
      ∑ R ∈ E n, f (lift R) := by
  rw [E, Finset.sum_union, Finset.sum_image, Finset.sum_product, Finset.sum_image lift_inj.injOn]
  · exact fun x _ y _ h => by simpa [Prod.ext_iff] using h
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [Finset.mem_image, Finset.mem_product] at hx hx'
    obtain ⟨⟨ℓ, Q⟩, ⟨-, hQ⟩, rfl⟩ := hx
    obtain ⟨R, -, hR⟩ := hx'
    obtain ⟨k, t, rfl, -⟩ := deco_head _ _ ((mem_E _ _).1 hQ)
    rcases R with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [lift, tr] at hR

lemma card_E : ∀ n : ℕ, ((E n).card : ℚ) = (n + 1).factorial
  | 0 => by simp [E]
  | n + 1 => by
    have h := sum_E (fun _ => (1 : ℚ)) n
    simp [card_E n] at h
    rw [h]; simp [Nat.factorial_succ]; ring

/-- The number of columns ending at an even level: the column `(b, l)` ends at level `b + l`. -/
def evEnd (P : List (ℕ × ℕ)) : ℕ := P.countP (fun c => Even (c.1 + c.2))

lemma evEnd_lift : ∀ R : List (ℕ × ℕ), evEnd (lift R) + evEnd R = R.length
  | [] => rfl
  | c :: t => by
    rw [add_comm, List.length_eq_countP_add_countP (fun c => Even (c.1 + c.2)) (l := c :: t)]
    simp [evEnd, lift, tr, List.countP_cons, List.countP_map, Function.comp_def, add_right_comm _ 1,
      ← add_assoc, Nat.even_add_one]

/-- The columns ending at an even level, and all columns, over the deco polyominoes of height
`n + 1`. -/
noncomputable def Ee (n : ℕ) : ℚ := ∑ P ∈ E n, (evEnd P : ℚ)

noncomputable def Nc (n : ℕ) : ℚ := ∑ P ∈ E n, (P.length : ℚ)

lemma Nc_rec (n : ℕ) : Nc (n + 1) = (n + 1) * (n + 1).factorial + (n + 2) * Nc n := by
  have h : ∀ R, (lift R).length = R.length := fun R => by cases R <;> simp [lift, tr]
  simp [Nc, sum_E, h, Finset.sum_add_distrib, card_E]
  ring

lemma sum_even (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (if Even ℓ then (1 : ℚ) else 0) = (2 * n - 1 + (-1) ^ n) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    by_cases h : Even n <;> simp [h, Nat.even_add_one] <;> ring

lemma Ee_rec (n : ℕ) :
    Ee (n + 1) = (2 * n + 1 + (-1) ^ (n + 1)) / 4 * (n + 1).factorial + n * Ee n + Nc n := by
  have h : ∀ R, (evEnd (lift R) : ℚ) = R.length - evEnd R := fun R =>
    eq_sub_of_add_eq (mod_cast evEnd_lift R)
  have h' : ∀ ℓ Q, (evEnd ((0, ℓ) :: Q) : ℚ) = (if Even ℓ then 1 else 0) + evEnd Q := fun ℓ Q => by
    simp [evEnd, List.countP_cons, add_comm]
  simp only [Ee, Nc, sum_E, h, h', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, card_E, ← Finset.mul_sum, sum_even, Nat.card_Icc, Nat.add_sub_cancel]
  push_cast; ring

/-- The second-order recurrence of the entry, for the even-ending columns. -/
lemma Ee_rec2 (n : ℕ) : Ee (n + 2) = (2 * n + 3) * Ee (n + 1) - (n + 2) * n * Ee n +
    (n + 1).factorial * (n + 1 + 1 / 2 * (1 + (-1) ^ (n + 2)) * (n + 2)) := by
  have h := Ee_rec (n + 1)
  rw [Nat.factorial_succ (n + 1)] at h
  push_cast at h ⊢
  linear_combination h + Nc_rec n - (n + 2 : ℚ) * Ee_rec n

/-- The former edition's first-order relation (proof by @caa1982, shortened by @VashaTS,
@momiji555 and @A9banian). -/
lemma step (k : ℕ) : Ee (k+2) = (k+3) * Ee (k+1) + (k.factorial : ℚ) / 8 *
    (4*(k:ℚ)^3 + 20*k^2 + 32*k + 17 + (2*k^2 + 8*k + 7)*(-1)^k) := by
  induction k with
  | zero => norm_num [Ee_rec2]
  | succ k ih =>
    rw [Ee_rec2 (k+1), show k+1+1 = k+2 from rfl, ih]
    simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
    ring

lemma a_eq (n : ℕ) : (a (n + 1) : ℚ) = Ee n := by
  have : {P | IsDeco (n + 1) P} = ↑(E n) := by ext; simp [mem_E]
  rw [a, this, finsum_mem_coe_finset, Nat.cast_sum]; rfl

end OMA.P_oeis_a121754_c2

open OMA.P_oeis_a121754_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121754_c2.main := by
  refine ⟨?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · simp [a_eq 0, Ee, E, evEnd]
  · rw [a_eq 1, Ee_rec 0]; norm_num [Nc, E]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff, a_eq, Ee_rec2]
    push_cast; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff, a_eq]
    cases k <;> simp only [step, Nat.factorial_succ, pow_succ] <;> push_cast <;> ring
