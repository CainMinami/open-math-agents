import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3

/-!
Proof written by Claude Code (Claude Opus) agents.
Credit: @scootermi for the reduction Gilbreath.gilbreath_conjecture.R3, and the
formal-conjectures authors for the statement of Gilbreath's conjecture.

Rows `1` to `500` of the Gilbreath triangle begin with `1`, by a kernel computation.

* The first 501 primes are the list `P` of numbers below 3582 passing a trial division
  test by `2, …, 59` (enough below `60² = 3600`). A general lemma about filtering
  `List.range` shows that the `j`-th entry `x` of the filtered list has exactly `j`
  smaller entries, so `Nat.count Nat.Prime x = j` and `Nat.nth Nat.Prime j = x`.
* Row `k` of the triangle restricted to columns `≤ 500 - k` is the `k`-th iterate of the
  neighbour-difference map `dr` on `P`; `decide +kernel` checks that each of these rows
  begins with `1`, in two parts (rows `1–146` ending at the explicit row `146`, then
  rows `147–500`) to keep the kernel's memory use down.
-/

namespace OMA.GilbreathRowsTo500

/- ### Primes below 3600 by trial division -/

/-- Trial division by `2, …, 59`; decides primality below `3600`. -/
def ip (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 60).all (fun m => decide (m < 2) || decide (q < m * m) || q % m != 0)

theorem ip_iff {q : ℕ} (hq : q < 3600) : ip q = true ↔ q.Prime := by
  unfold ip
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hsq : m * m ≤ q := Nat.le_sqrt.mp hms
    have h60 : m < 60 := by nlinarith
    rcases h m h60 with (h1 | h1) | h1
    · omega
    · exact absurd hsq (Nat.not_le.mpr h1)
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun m _ => ?_⟩
    by_cases a : m < 2
    · exact Or.inl (Or.inl a)
    by_cases b : q < m * m
    · exact Or.inl (Or.inr b)
    refine Or.inr (fun hmod => ?_)
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · subst h
      nlinarith [hp.two_le]

/- ### Filtering `List.range` -/

theorem fr_length (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = Nat.count (fun m => p m = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
    by_cases h : p n = true <;> simp [h]

theorem fr_spec (p : ℕ → Bool) (n : ℕ) : ∀ j x, ((List.range n).filter p)[j]? = some x →
    p x = true ∧ x < n ∧ Nat.count (fun m => p m = true) x = j := by
  induction n with
  | zero => intro j x h; simp at h
  | succ n ih =>
    intro j x h
    rw [List.range_succ, List.filter_append] at h
    by_cases hpn : p n = true
    · have hs : List.filter p [n] = [n] := by simp [hpn]
      rw [hs] at h
      by_cases hj : j < ((List.range n).filter p).length
      · rw [List.getElem?_append_left hj] at h
        obtain ⟨a, b, c⟩ := ih j x h
        exact ⟨a, by omega, c⟩
      · rw [List.getElem?_append_right (by omega)] at h
        rcases Nat.lt_or_ge (j - ((List.range n).filter p).length) 1 with h1 | h1
        · have hj' : j = ((List.range n).filter p).length := by omega
          rw [hj', Nat.sub_self] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨hpn, by omega, by rw [hj', fr_length]⟩
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at h
          simp at h
    · have hs : List.filter p [n] = [] := by simp [hpn]
      rw [hs, List.append_nil] at h
      obtain ⟨a, b, c⟩ := ih j x h
      exact ⟨a, by omega, c⟩

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ n, (∀ m < n, (p m ↔ q m)) → Nat.count p n = Nat.count q n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Nat.count_succ, Nat.count_succ, ih (fun m hm => h m (by omega))]
    by_cases hp : p n
    · have hq : q n := (h n (by omega)).1 hp
      simp [hp, hq]
    · have hq : ¬ q n := fun hq => hp ((h n (by omega)).2 hq)
      simp [hp, hq]

/-- The first 501 primes. -/
def P : List ℕ := (List.range 3582).filter ip

theorem P_length : P.length = 501 := by decide +kernel

theorem P_get (j x : ℕ) (h : P[j]? = some x) : Nat.nth Nat.Prime j = x := by
  obtain ⟨hx, hlt, hc⟩ := fr_spec ip 3582 j x h
  have hpx : x.Prime := (ip_iff (by omega)).1 hx
  have hcount : Nat.count Nat.Prime x = j := by
    rw [← hc]
    exact count_congr_lt x (fun m hm => (ip_iff (by omega)).symm)
  rw [← hcount]
  exact Nat.nth_count hpx

/- ### Rows of the triangle -/

/-- `|a - b|` in `ℕ`. -/
def ad (a b : ℕ) : ℕ := a - b + (b - a)

theorem ad_eq (a b : ℕ) : ad a b = Int.natAbs ((b : ℤ) - a) := by
  unfold ad
  omega

/-- Neighbour differences; the `match` makes the kernel evaluate each entry once. -/
def dr : List ℕ → List ℕ
  | a :: b :: t =>
    match ad a b with
    | 0 => 0 :: dr (b :: t)
    | x + 1 => (x + 1) :: dr (b :: t)
  | _ => []
termination_by structural l => l

theorem dr_cons (a b : ℕ) (t : List ℕ) : dr (a :: b :: t) = ad a b :: dr (b :: t) := by
  rw [dr]
  split <;> next h => rw [h]

theorem dr_get : ∀ (l : List ℕ) (j a b : ℕ), l[j]? = some a → l[j + 1]? = some b →
    (dr l)[j]? = some (ad a b) := by
  intro l
  induction l with
  | nil => intro j a b h; simp at h
  | cons c t ih =>
    intro j a b ha hb
    cases t with
    | nil => simp at hb
    | cons e t =>
      rw [dr_cons]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hb
        subst ha hb
        simp
      | succ j =>
        simp only [List.getElem?_cons_succ] at ha hb ⊢
        exact ih j a b ha hb

theorem d_rows : ∀ k j : ℕ, j + k ≤ 500 → (dr^[k] P)[j]? = some (Gilbreath.d k j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hlt : j < P.length := by rw [P_length]; omega
    have h := List.getElem?_eq_getElem hlt
    rw [Function.iterate_zero_apply, h]
    exact congrArg some (P_get j _ h).symm
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply',
      dr_get _ j _ _ (ih j (by omega)) (ih (j + 1) (by omega))]
    exact congrArg some (ad_eq _ _)

/-- `dr` with an accumulator, so that the kernel computes each row completely, once. -/
def drAux : List ℕ → List ℕ → List ℕ
  | acc, a :: b :: t =>
    match ad a b with
    | 0 => drAux (0 :: acc) (b :: t)
    | x + 1 => drAux ((x + 1) :: acc) (b :: t)
  | acc, _ => acc.reverse
termination_by structural _ l => l

theorem drAux_eq : ∀ (l acc : List ℕ), drAux acc l = acc.reverse ++ dr l := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show dr [] = [] from rfl, List.append_nil]
    rfl
  | cons a t ih =>
    intro acc
    cases t with
    | nil =>
      rw [show dr [a] = [] from rfl, List.append_nil]
      rfl
    | cons b t =>
      have h : drAux acc (a :: b :: t) = drAux (ad a b :: acc) (b :: t) := by
        rw [drAux]
        split <;> next h => rw [h]
      rw [h, ih, dr_cons]
      simp

/-- Rows `1, …, n` after `l` all begin with `1`. -/
def allOne : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, l =>
    match drAux [] l with
    | x :: t => (x == 1) && allOne n (x :: t)
    | [] => false

theorem allOne_spec : ∀ (n : ℕ) (l : List ℕ), allOne n l = true →
    ∀ k, 1 ≤ k → k ≤ n → (dr^[k] l)[0]? = some 1 := by
  intro n
  induction n with
  | zero => intro l _ k hk1 hk; omega
  | succ n ih =>
    intro l h k hk1 hk
    rw [allOne] at h
    split at h
    next x t heq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hx, hr⟩ := h
      have hd : dr l = x :: t := by
        rw [← heq, drAux_eq]
        simp
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        rw [Function.iterate_one, hd, hx]
        rfl
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply, hd]
        exact ih _ hr k' (by omega) (by omega)
    next => simp at h

/-- Like `allOne`, also returning the last row. -/
def allOneR : ℕ → List ℕ → Option (List ℕ)
  | 0, l => some l
  | n + 1, l =>
    match drAux [] l with
    | x :: t => if x = 1 then allOneR n (x :: t) else none
    | [] => none

theorem allOneR_spec : ∀ (n : ℕ) (l r : List ℕ), allOneR n l = some r →
    dr^[n] l = r ∧ ∀ k, 1 ≤ k → k ≤ n → (dr^[k] l)[0]? = some 1 := by
  intro n
  induction n with
  | zero =>
    intro l r h
    simp only [allOneR, Option.some.injEq] at h
    exact ⟨h, fun k hk1 hk => by omega⟩
  | succ n ih =>
    intro l r h
    rw [allOneR] at h
    split at h
    next x t heq =>
      split at h
      next hx =>
        have hd : dr l = x :: t := by
          rw [← heq, drAux_eq]
          simp
        obtain ⟨h1, h2⟩ := ih _ _ h
        refine ⟨by rw [Function.iterate_succ_apply, hd]; exact h1, fun k hk1 hk => ?_⟩
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · obtain rfl : k = 1 := by omega
          rw [Function.iterate_one, hd, hx]
          rfl
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Function.iterate_succ_apply, hd]
          exact h2 k' (by omega) (by omega)
      next => simp at h
    next => simp at h

/-- Row `146` of the triangle, columns `0, …, 354`. -/
def R146 : List ℕ := [
  1, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2,
  2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0,
  2, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2,
  2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2,
  0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2,
  2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0,
  2, 2, 0, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0,
  0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2,
  2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0,
  2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0,
  0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2,
  2, 0, 0]

theorem half1 : allOneR 146 P = some R146 := by decide +kernel

theorem half2 : allOne 354 R146 = true := by decide +kernel

end OMA.GilbreathRowsTo500

open OMA.GilbreathRowsTo500 in
theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R3.H1 := by
  intro k hk
  have h1 := d_rows k 0 (by omega)
  have key : (dr^[(k : ℕ)] P)[0]? = some 1 := by
    obtain ⟨hR, hlow⟩ := allOneR_spec 146 P R146 half1
    rcases Nat.lt_or_ge (k : ℕ) 147 with hk1 | hk1
    · exact hlow k (by have := k.pos; omega) (by omega)
    · obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 146 := ⟨k - 146, by omega⟩
      rw [hm, Function.iterate_add_apply, hR]
      exact allOne_spec 354 R146 half2 m (by omega) (by omega)
  rw [key] at h1
  exact (Option.some.inj h1).symm
