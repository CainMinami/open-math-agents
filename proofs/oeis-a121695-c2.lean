import OMAStatements.S_oeis_a121695_c2
import Mathlib

/-!
Structure of deco polyominoes: for n >= 1 the deco polyominoes of height n + 1 are exactly the
images g j Q of the deco polyominoes Q of height n, for 0 <= j <= n, without repetition, where
g 0 Q adds one cell at the bottom of the first column (all other columns move up by one row) and
g j Q (j >= 1) glues a new first column of j cells in front of Q. The number o(n) of deco polyominoes with an odd first column then satisfies o(n+1) + o(n) = n! (1 + floor((n+1)/2)), and the conjuncts follow by algebra.
-/

section

open OMA.S_oeis_a121695_c2 Finset

def W (i n : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ((∀ c ∈ P, 1 ≤ c.2) ∧ Linked P) ∧ (diagTops i P).getLast? = some n ∧
    ∀ h ∈ (diagTops i P).dropLast, h < n

lemma hD (n b l t) : IsDeco n ((b, l) :: t) ↔ b = 0 ∧ W 0 n ((b, l) :: t) := by
  simp [IsDeco, IsDCC, W, and_assoc]

lemma hD0 (n) : ¬ IsDeco n [] := by simp [IsDeco, IsDCC]

lemma K1 (i n b l) : W i n [(b, l)] ↔ 1 ≤ l ∧ i + b + l = n := by
  simp [W, diagTops, Linked]

lemma K2 (i n b l b' l' t) : W i n ((b, l) :: (b', l') :: t) ↔
    1 ≤ l ∧ b ≤ b' ∧ b' < b + l ∧ i + b + l < n ∧ W (i + 1) n ((b', l') :: t) := by
  simp [W, diagTops, Linked]; tauto

abbrev up (T : List (ℕ × ℕ)) := T.map fun d => (d.1 + 1, d.2)

abbrev dn (T : List (ℕ × ℕ)) := T.map fun d => (d.1 - 1, d.2)

def g : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, [] => []
  | 0, (b, l) :: t => (b, l + 1) :: up t
  | j + 1, Q => (0, j + 1) :: Q

lemma hs : ∀ (P : List (ℕ × ℕ)) i, diagTops (i + 1) P = (diagTops i P).map (· + 1)
  | [], _ => rfl
  | c :: t, i => congrArg₂ List.cons (by simp; omega) (hs t _)

lemma hu : ∀ (P : List (ℕ × ℕ)) i, diagTops i (up P) = diagTops (i + 1) P
  | [], _ => rfl
  | c :: t, i => congrArg₂ List.cons (by simp; omega) (hu t _)

lemma hl : ∀ P, Linked (up P) ↔ Linked P
  | [] | [_] => .rfl
  | c :: d :: t => and_congr (by simp; omega) (hl (d :: t))

lemma hsh (P i n) : W (i + 1) (n + 1) P ↔ W i n P := by
  simp [W, hs, ← List.map_dropLast]

lemma hupW (P i n) : W i (n + 1) (up P) ↔ W i n P := by
  rw [← hsh P]; simp only [W, hu, hl]; simp only [up, List.forall_mem_map]

lemma hC : ∀ t b l, Linked ((b, l) :: t) → 1 ≤ b → up (dn ((b, l) :: t)) = (b, l) :: t
  | [], b, l, _, hb => by simp; omega
  | (b', l') :: t, b, l, h, hb =>
    congrArg₂ List.cons (by simp; omega) (hC t b' l' h.2 (hb.trans h.1.1))

lemma hM (n) (hn : 1 ≤ n) (P) : IsDeco (n + 1) P ↔ ∃ j Q, j ≤ n ∧ IsDeco n Q ∧ g j Q = P := by
  constructor
  · intro hP
    rcases P with _ | ⟨⟨b, l⟩, _ | ⟨⟨b', l'⟩, t⟩⟩
    · exact (hD0 _ hP).elim
    · simp only [hD, K1] at hP
      obtain ⟨rfl, -, h⟩ := hP
      exact ⟨0, [(0, n)], by omega, by simp [hD, K1, hn], by simp [g]; omega⟩
    · rw [hD, K2] at hP
      obtain ⟨rfl, h1, -, h3, h4, h5⟩ := hP
      by_cases hb : b' = 0
      · subst hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
        exact ⟨k + 1, _, by omega, (hD _ _ _ _).2 ⟨rfl, (hsh _ _ _).1 h5⟩, rfl⟩
      · have e := hC t b' l' h5.1.2 (by omega)
        rw [← e, hupW] at h5
        refine ⟨0, (0, l - 1) :: dn ((b', l') :: t), by omega, (hD _ _ _ _).2
          ⟨rfl, (K2 _ _ _ _ _ _ _).2 ⟨by omega, by omega, by omega, by omega, h5⟩⟩, ?_⟩
        rw [g, e, Nat.sub_add_cancel h1]
  · rintro ⟨j, Q, hj, hQ, rfl⟩
    rcases Q with _ | ⟨⟨b, l⟩, t⟩
    · exact (hD0 _ hQ).elim
    obtain ⟨rfl, h⟩ := (hD _ _ _ _).1 hQ
    cases j with
    | zero =>
      refine (hD _ _ _ _).2 ⟨rfl, ?_⟩
      rcases t with _ | ⟨⟨b', l'⟩, t⟩
      · simp [K1] at h ⊢; omega
      · rw [K2] at h
        exact (K2 _ _ _ _ _ _ _).2
          ⟨by omega, by omega, by omega, by omega, (hupW _ _ _).2 h.2.2.2.2⟩
    | succ k =>
      exact (hD _ _ _ _).2 ⟨rfl, (K2 _ _ _ _ _ _ _).2
        ⟨by omega, by omega, by omega, by omega, (hsh _ _ _).2 h⟩⟩

def E : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[(0, 1)]}
  | m + 1 => (range (m + 2) ×ˢ E m).image fun p => g p.1 p.2

lemma hE : ∀ m P, P ∈ E m ↔ IsDeco (m + 1) P
  | 0, P => by
    rcases P with _ | ⟨⟨b, l⟩, _ | ⟨⟨b', l'⟩, t⟩⟩ <;> simp [E, hD0, hD, K1, K2] <;> omega
  | m + 1, P => by
    simp [E, hM (m + 1) (by omega), hE m, and_assoc, Nat.lt_succ_iff]

def f : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | (_, l) :: (0, l') :: t => (l, (0, l') :: t)
  | (_, l) :: t => (0, (0, l - 1) :: dn t)
  | [] => (0, [])

lemma hf (n j Q) (h : IsDeco n Q) : f (g j Q) = (j, Q) := by
  rcases Q with _ | ⟨⟨b, l⟩, t⟩
  · exact (hD0 _ h).elim
  obtain ⟨rfl, -⟩ := (hD _ _ _ _).1 h
  cases j <;> rcases t with _ | ⟨c, t⟩ <;> simp [f, g, up, dn, Function.comp_def]

lemma hi (m) : Set.InjOn (fun p : ℕ × List (ℕ × ℕ) => g p.1 p.2) ↑(range (m + 2) ×ˢ E m) :=
  Set.LeftInvOn.injOn (f₁' := f) fun _ hp => hf _ _ _ ((hE m _).1 (mem_product.1 hp).2)

lemma hc : ∀ m, (E m).card = (m + 1).factorial
  | 0 => rfl
  | m + 1 => by
    rw [E, card_image_of_injOn (hi m), card_product, card_range, hc m,
      Nat.factorial_succ (m + 1)]

def w (P : List (ℕ × ℕ)) : ℕ := if Odd ((P.head?.map Prod.snd).getD 0) then 1 else 0

lemma ha (m) : a (m + 1) = ∑ P ∈ E m, w P := by
  simp only [a, w, ← card_filter, ← Set.ncard_coe_finset, coe_filter, hE]

lemma hv : ∀ k, ∑ j ∈ range k, (if Odd (j + 1) then 1 else 0 : ℕ) = (k + 1) / 2
  | 0 => rfl
  | k + 1 => by
    rw [sum_range_succ, hv k]; simp only [Nat.odd_iff]; split <;> omega

lemma key (m) : a (m + 2) + a (m + 1) = (m + 1).factorial * (1 + (m + 2) / 2) := by
  have h0 : ∀ Q ∈ E m, w (g 0 Q) + w Q = 1 := fun Q hQ => by
    rcases Q with _ | ⟨⟨b, l⟩, t⟩
    · exact (hD0 _ ((hE m _).1 hQ)).elim
    by_cases h : Odd l <;> simp [w, g, h, Nat.odd_add_one]
  have h1 : ∀ j Q, w (g (j + 1) Q) = if Odd (j + 1) then 1 else 0 := fun _ _ => rfl
  rw [ha, ha, E, sum_image (hi m), sum_product, sum_range_succ', add_assoc,
    ← sum_add_distrib, sum_congr rfl h0]
  simp only [h1, sum_const, smul_eq_mul, mul_one, ← mul_sum, hv, hc]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a121695_c2.main := by
  have h := fun m => congrArg (Nat.cast : ℕ → ℤ) (key m)
  have h1 : a 1 = 1 := ha 0
  refine ⟨h1, by simpa [h1] using key 0, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff]
    have e : (((m + 2) / 2 : ℕ) : ℤ) + ((m + 3) / 2 : ℕ) = m + 2 := by omega
    linear_combination (norm := (push_cast [Nat.factorial_succ]; ring_nf))
      h (m + 1) - h m - (m + 1).factorial * e
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.reduceSubDiff]
    have e : (((m + 2) / 2 : ℕ) : ℤ) + ((m + 3) / 2 : ℕ) = m + 2 := by omega
    have e' : (((m + 3 + 2) / 2 : ℕ) : ℤ) = ((m + 3) / 2 : ℕ) + 1 := by omega
    linear_combination (norm := (push_cast [Nat.factorial_succ]; ring_nf))
      h (m + 3) - (m + 5) * (m + 3) * h (m + 1) - (m + 3) * (m + 2) * h m +
        (m + 4).factorial * e' - (m + 3).factorial * e

end
