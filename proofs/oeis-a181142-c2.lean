import OMAStatements.S_oeis_a181142_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a181142.

Conjunct 1 is the parent's theorem, proved by the parent's proof (Credit: @yongukpark), copied below
unchanged apart from the namespace, the last theorem's name, and one dropped recursion-depth option
(not needed here). New part: for a list u of distinct
values and a list M of disjoint pairs inside u, let S u M be the rearrangements of u in which no two
adjacent values form a pair of M. Gluing one pair p q into a block gives
#S u M = #S u ((p,q) :: M) + 2 #S (u.erase q) M, so by induction
#S u M = Sum_k C(|M|,k) (-2)^k (|u| - k)!, and for u = [1, ..., 2n] with the n - 1 pairs
{i, 2n-1-i} this is the entry's formula; for values in 1..2n, x + y = 2n - 1 holds exactly when
{x, y} is one of these pairs.
-/

namespace OMA.P_oeis_a181142_c2

open OMA.S_oeis_a181142_c2


/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/
lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :   -- C(N,k)*(N+1) = C(N+1,k)*(N+1-k)
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  have h := Nat.choose_mul_succ_eq N k
  have h' : ((Nat.choose N k * (N + 1) : ℕ) : ℚ) = ((Nat.choose (N + 1) k * (N + 1 - k) : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
  push_cast at h'
  exact h'

lemma ch_right (N k : ℕ) (hk : k ≤ N) :      -- C(N,k+1)*(k+1) = (N-k)*C(N,k)
    (Nat.choose N (k + 1) : ℚ) * ((k : ℚ) + 1) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) := by
  have h := Nat.choose_succ_right_eq N k
  have h' : ((Nat.choose N (k + 1) * (k + 1) : ℕ) : ℚ) = ((Nat.choose N k * (N - k) : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
  push_cast at h'
  linarith

/-- C(N,k) = C(N+1,k)*(N+1-k)/(N+1), for all k (both sides vanish for k > N+1). -/
lemma ch_down (N k : ℕ) :
    (Nat.choose N k : ℚ) = (Nat.choose (N + 1) k : ℚ) * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := ch_succ N k h
    linarith

/-- C(N,k+1) = (N-k)*C(N,k)/(k+1), for all k. -/
lemma ch_next (N k : ℕ) :
    (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge N k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · exact ch_right N k h

/-- support extension: sum over range N of a term that vanishes for k > n equals the sum over range (n+1). -/
lemma sum_ext {f : ℕ → ℚ} (n N : ℕ) (hN : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k _ hk
  exact hf k (by simpa using hk)

noncomputable def Fq (m k : ℕ) : ℚ := (Nat.choose m k : ℚ) * (-2) ^ k * ((2 * (m + 1) - k).factorial : ℚ)
def Pp (m k : ℚ) : ℚ := k ^ 2 * (m + 1) ^ 2 + 2 * k ^ 2 * (m + 1) + k ^ 2 - 2 * k * (m + 1) ^ 3 - 5 * k * (m + 1) ^ 2
  - 6 * k * (m + 1) - 5 * k - 4 * (m + 1) ^ 3 - 12 * (m + 1) ^ 2 - 10 * (m + 1) - 2
noncomputable def GG (m k : ℕ) : ℚ :=
  -((k : ℚ) * Pp m k * (Nat.choose (m + 2) k : ℚ) * (-2) ^ k * ((2 * m + 6 - k).factorial : ℚ))
    / (((m : ℚ) + 2) * (2 * (m : ℚ) + 6 - k) * (2 * (m : ℚ) + 5 - k) * (2 * (m : ℚ) + 4 - k))

lemma fsucc (N : ℕ) : ((N + 1).factorial : ℚ) = ((N : ℚ) + 1) * (N.factorial : ℚ) := by
  rw [Nat.factorial_succ]; push_cast; ring

lemma term (m k : ℕ) (hk : k ≤ m + 2) :
    (4 * ((m : ℚ) + 1) * ((m : ℚ) + 3) ^ 2) * Fq m k
    + (2 * (2 * (m : ℚ) + 5) * ((m : ℚ) ^ 2 + 5 * m + 5)) * Fq (m + 1) k
    + (-((m : ℚ) + 2)) * Fq (m + 2) k = GG m (k + 1) - GG m k := by
  obtain ⟨s, hs⟩ : ∃ s, 2 * m + 2 = s + k := ⟨2 * m + 2 - k, by omega⟩
  have hs' : (s : ℚ) = 2 * (m : ℚ) + 2 - k := by
    have : ((2 * m + 2 : ℕ) : ℚ) = ((s + k : ℕ) : ℚ) := by rw [hs]
    push_cast at this; linarith
  have hkq : (k : ℚ) ≤ (m : ℚ) + 2 := by exact_mod_cast hk
  have f0 : 2 * (m + 1) - k = s := by omega
  have f1 : 2 * (m + 1 + 1) - k = s + 2 := by omega
  have f2 : 2 * (m + 2 + 1) - k = s + 4 := by omega
  have g0 : 2 * m + 6 - k = s + 4 := by omega
  have g1 : 2 * m + 6 - (k + 1) = s + 3 := by omega
  have e1 := ch_down (m + 1) k
  have e0 := ch_down m k
  have e2 := ch_next (m + 2) k
  rw [show m + 1 + 1 = m + 2 by ring] at e1
  push_cast at e1
  unfold Fq GG Pp
  rw [f0, f1, f2, g0, g1, show m + 1 + 1 = m + 2 by ring]
  have w2 := fsucc (s + 1)
  have w3 := fsucc (s + 2)
  have w4 := fsucc (s + 3)
  have w1 := fsucc s
  rw [show s + 1 + 1 = s + 2 by ring] at w2
  rw [show s + 2 + 1 = s + 3 by ring] at w3
  rw [show s + 3 + 1 = s + 4 by ring] at w4
  push_cast at w1 w2 w3 w4
  have d1 : (2 * (m : ℚ) + 6 - k) = (s : ℚ) + 4 := by rw [hs']; ring
  have d2 : (2 * (m : ℚ) + 5 - k) = (s : ℚ) + 3 := by rw [hs']; ring
  have d3 : (2 * (m : ℚ) + 4 - k) = (s : ℚ) + 2 := by rw [hs']; ring
  have d4 : (2 * (m : ℚ) + 6 - ((k : ℚ) + 1)) = (s : ℚ) + 3 := by rw [hs']; ring
  have d5 : (2 * (m : ℚ) + 5 - ((k : ℚ) + 1)) = (s : ℚ) + 2 := by rw [hs']; ring
  have d6 : (2 * (m : ℚ) + 4 - ((k : ℚ) + 1)) = (s : ℚ) + 1 := by rw [hs']; ring
  have hs1 : (s : ℚ) + 1 ≠ 0 := by positivity
  have hs2 : (s : ℚ) + 2 ≠ 0 := by positivity
  have hs3 : (s : ℚ) + 3 ≠ 0 := by positivity
  have hs4 : (s : ℚ) + 4 ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [e0, e1, e2, w4, w3, w2, w1, pow_succ (-2 : ℚ) k]
  push_cast
  simp only [d1, d2, d3, d4, d5, d6]
  generalize (Nat.choose (m + 2) k : ℚ) = x
  generalize ((-2 : ℚ) ^ k) = t
  generalize (s.factorial : ℚ) = w
  field_simp
  simp only [hs']
  ring

noncomputable def Aq (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), Fq m k

lemma ext3 (m i : ℕ) (hi : i ≤ 2) :
    Aq (m + i) = ∑ k ∈ Finset.range (m + 3), Fq (m + i) k := by
  unfold Aq; symm
  apply sum_ext (f := fun k => Fq (m + i) k) (m + i) (m + 3) (by omega)
  intro k hk; simp [Fq, Nat.choose_eq_zero_of_lt hk]

lemma rec_A (m : ℕ) :
    (4 * ((m : ℚ) + 1) * ((m : ℚ) + 3) ^ 2) * Aq m
    + (2 * (2 * (m : ℚ) + 5) * ((m : ℚ) ^ 2 + 5 * m + 5)) * Aq (m + 1)
    + (-((m : ℚ) + 2)) * Aq (m + 2) = 0 := by
  have s0 := ext3 m 0 (by omega)
  simp only [Nat.add_zero] at s0
  rw [s0, ext3 m 1 (by omega), ext3 m 2 (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k hk => term m k (by have := Finset.mem_range.mp hk; omega))]
  rw [Finset.sum_range_sub (fun k => GG m k)]
  have h0 : GG m 0 = 0 := by simp [GG]
  have h1 : GG m (m + 3) = 0 := by
    simp [GG]
  rw [h0, h1]; ring

lemma a_cast (m : ℕ) : (a (m + 1) : ℚ) = Aq m := by
  unfold a Aq Fq
  push_cast
  simp


/-- The parent's theorem, by the parent's proof (@yongukpark). -/
theorem parentRec : ∀ n : ℕ, 3 ≤ n →
    (-(n : ℤ) + 1) * a n + 2 * (2 * (n : ℤ) - 1) * ((n : ℤ) ^ 2 - (n : ℤ) - 1) * a (n - 1) +
      4 * (n : ℤ) ^ 2 * ((n : ℤ) - 2) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := rec_A m
  rw [show m + 3 - 1 = m + 1 + 1 from rfl, show m + 3 - 2 = m + 1 from rfl]
  have c2 := a_cast (m + 1)
  have c1 := a_cast m
  have c0 : (a (m + 3) : ℚ) = Aq (m + 2) := a_cast (m + 2)
  have : (((-((m + 3 : ℕ) : ℤ) + 1) * a (m + 3)
      + 2 * (2 * ((m + 3 : ℕ) : ℤ) - 1) * (((m + 3 : ℕ) : ℤ) ^ 2 - ((m + 3 : ℕ) : ℤ) - 1) * a (m + 1 + 1)
      + 4 * ((m + 3 : ℕ) : ℤ) ^ 2 * (((m + 3 : ℕ) : ℤ) - 2) * a (m + 1) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [c0, c2, c1]
    linear_combination h
  exact_mod_cast this

end OMA.P_oeis_a181142_c2

namespace OMA.P_oeis_a181142_c2

open OMA.S_oeis_a181142_c2

/-! New part: the permutations of the entry's name. -/

/-- `bad M x y`: the two values form one of the pairs of `M`, in either order. -/
def bad (M : List (ℕ × ℕ)) (x y : ℕ) : Prop := ∃ e ∈ M, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1)

theorem bad_nil (x y : ℕ) : ¬ bad [] x y := by
  rintro ⟨e, he, -⟩; simp at he

theorem bad_cons (p q : ℕ) (M : List (ℕ × ℕ)) (x y : ℕ) :
    bad ((p, q) :: M) x y ↔ ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ∨ bad M x y := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl h
    · exact Or.inr ⟨e, he, h⟩
  · rintro (h | ⟨e, he, h⟩)
    · exact ⟨(p, q), by simp, h⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, h⟩

open Classical in
/-- The rearrangements of `u` with no two adjacent values forming a pair of `M`. -/
noncomputable def S (u : List ℕ) (M : List (ℕ × ℕ)) : Finset (List ℕ) :=
  u.permutations.toFinset.filter (fun l => l.IsChain (fun x y => ¬ bad M x y))

theorem mem_S {u : List ℕ} {M : List (ℕ × ℕ)} {l : List ℕ} :
    l ∈ S u M ↔ l.Perm u ∧ l.IsChain (fun x y => ¬ bad M x y) := by
  classical
  unfold S
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]

theorem free_cons {R : ℕ → ℕ → Prop} {c : ℕ} (hc : ∀ y, R c y) (B : List ℕ) :
    List.IsChain R (c :: B) ↔ List.IsChain R B := by
  rw [List.isChain_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun y _ => hc y, h⟩⟩

theorem free_snoc {R : ℕ → ℕ → Prop} {c : ℕ} (hc : ∀ y, R y c) (A : List ℕ) :
    List.IsChain R (A ++ [c]) ↔ List.IsChain R A := by
  rw [List.isChain_append]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, List.isChain_singleton c, fun x _ y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy; exact hc x

theorem free_mid {R : ℕ → ℕ → Prop} {c : ℕ} (h1 : ∀ y, R c y) (h2 : ∀ y, R y c) (A B : List ℕ) :
    List.IsChain R (A ++ c :: B) ↔ List.IsChain R A ∧ List.IsChain R B := by
  rw [List.isChain_split, free_snoc h2, free_cons h1]

theorem not_chain {R : ℕ → ℕ → Prop} {l : List ℕ} (h : ¬ List.IsChain R l) :
    ∃ A B x y, l = A ++ x :: y :: B ∧ ¬ R x y := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h
  push_neg at h
  obtain ⟨x, y, A, B, h1, h2⟩ := h
  exact ⟨A, B, x, y, h1, h2⟩

/-- Glue `q` right after `p`. -/
def ins1 (p q : ℕ) (l : List ℕ) : List ℕ := l.flatMap (fun x => if x = p then [p, q] else [x])

/-- Glue `q` right before `p`. -/
def ins2 (p q : ℕ) (l : List ℕ) : List ℕ := l.flatMap (fun x => if x = p then [q, p] else [x])

theorem flat_id (p : ℕ) (w : List ℕ) (A : List ℕ) (hA : p ∉ A) :
    A.flatMap (fun x => if x = p then w else [x]) = A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.flatMap_cons, if_neg (fun h => hA (by rw [← h]; exact List.mem_cons_self)),
      ih (fun h => hA (List.mem_cons_of_mem _ h))]
    rfl

theorem flat_mid (p : ℕ) (w A B : List ℕ) (hA : p ∉ A) (hB : p ∉ B) :
    (A ++ p :: B).flatMap (fun x => if x = p then w else [x]) = A ++ (w ++ B) := by
  rw [List.flatMap_append, List.flatMap_cons, if_pos rfl, flat_id p w A hA, flat_id p w B hB]

/-- The gluing recursion: the rearrangements avoiding the pairs of `M` split into those that also
avoid `p q` and those with `p q` or `q p` adjacent, which are the rearrangements of `u` without
`q` (with `p` standing for the glued block) in two ways. -/
theorem glue (u : List ℕ) (hu : u.Nodup) (p q : ℕ) (hp : p ∈ u) (hq : q ∈ u) (hpq : p ≠ q)
    (M : List (ℕ × ℕ)) (hM : ∀ x y, bad M x y → x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q) :
    (S u M).card = (S u ((p, q) :: M)).card + 2 * (S (u.erase q) M).card := by
  classical
  set R : ℕ → ℕ → Prop := fun x y => ¬ bad M x y with hR
  have fp1 : ∀ y, R p y := fun y h => (hM p y h).1 rfl
  have fp2 : ∀ y, R y p := fun y h => (hM y p h).2.2.1 rfl
  have fq1 : ∀ y, R q y := fun y h => (hM q y h).2.1 rfl
  have fq2 : ∀ y, R y q := fun y h => (hM y q h).2.2.2 rfl
  -- the rearrangements of `u.erase q`
  have dec : ∀ l' ∈ S (u.erase q) M, ∃ A B, l' = A ++ p :: B ∧ p ∉ A ∧ p ∉ B ∧ q ∉ A ∧ q ∉ B ∧
      List.IsChain R A ∧ List.IsChain R B := by
    intro l' hl'
    rw [mem_S] at hl'
    have hnd : l'.Nodup := hl'.1.nodup_iff.mpr (hu.erase q)
    have hpl : p ∈ l' := hl'.1.mem_iff.mpr ((List.mem_erase_of_ne hpq).mpr hp)
    have hql : q ∉ l' := fun h => (hu.mem_erase_iff.mp (hl'.1.mem_iff.mp h)).1 rfl
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hpl
    have hnd' := List.nodup_middle.mp hnd
    rw [List.nodup_cons, List.mem_append, not_or] at hnd'
    have hc := (free_mid fp1 fp2 A B).mp hl'.2
    refine ⟨A, B, rfl, hnd'.1.1, hnd'.1.2, fun h => hql (by simp [h]), fun h => hql (by simp [h]),
      hc.1, hc.2⟩
  have e1 : ∀ A B, p ∉ A → p ∉ B → ins1 p q (A ++ p :: B) = A ++ p :: q :: B := by
    intro A B hA hB; unfold ins1; rw [flat_mid p [p, q] A B hA hB]; rfl
  have e2 : ∀ A B, p ∉ A → p ∉ B → ins2 p q (A ++ p :: B) = A ++ q :: p :: B := by
    intro A B hA hB; unfold ins2; rw [flat_mid p [q, p] A B hA hB]; rfl
  have er1 : ∀ A B, q ∉ A → (A ++ p :: q :: B).erase q = A ++ p :: B := by
    intro A B hA
    rw [List.erase_append_right _ hA, List.erase_cons_tail (by simpa using hpq), List.erase_cons_head]
  have er2 : ∀ A B, q ∉ A → (A ++ q :: p :: B).erase q = A ++ p :: B := by
    intro A B hA
    rw [List.erase_append_right _ hA, List.erase_cons_head]
  have inv1 : ∀ l' ∈ S (u.erase q) M, (ins1 p q l').erase q = l' := by
    intro l' hl'
    obtain ⟨A, B, rfl, hpA, hpB, hqA, -, -, -⟩ := dec l' hl'
    rw [e1 A B hpA hpB, er1 A B hqA]
  have inv2 : ∀ l' ∈ S (u.erase q) M, (ins2 p q l').erase q = l' := by
    intro l' hl'
    obtain ⟨A, B, rfl, hpA, hpB, hqA, -, -, -⟩ := dec l' hl'
    rw [e2 A B hpA hpB, er2 A B hqA]
  -- split by the new pair
  have hsplit := Finset.card_filter_add_card_filter_not (s := S u M)
    (fun l => l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y))
  have hA : (S u M).filter (fun l => l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y)) =
      S u ((p, q) :: M) := by
    ext l
    rw [Finset.mem_filter, mem_S, mem_S]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.imp fun x y h hb => h ((bad_cons p q M x y).mpr (Or.inr hb))⟩, h2⟩
  have hD : (S u M).filter (fun l => ¬ l.IsChain (fun x y => ¬ bad ((p, q) :: M) x y)) =
      (S (u.erase q) M).image (ins1 p q) ∪ (S (u.erase q) M).image (ins2 p q) := by
    ext l
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hl, hn⟩
      rw [mem_S] at hl
      obtain ⟨A, B, x, y, rfl, hxy⟩ := not_chain hn
      rw [not_not, bad_cons] at hxy
      have hxy' : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
        rcases hxy with h | h
        · exact h
        · exfalso
          have hc := hl.2
          rw [List.isChain_append_cons_cons] at hc
          exact hc.2.1 h
      have hnd : (A ++ x :: y :: B).Nodup := hl.1.nodup_iff.mpr hu
      have hperm : (A ++ p :: B).Perm (u.erase q) := by
        have h1 : (q :: (A ++ p :: B)).Perm u := by
          rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine List.Perm.trans ?_ hl.1
            have := (List.perm_middle (a := y) (l₁ := A ++ [x]) (l₂ := B)).symm
            simpa using this
          · refine List.Perm.trans ?_ hl.1
            exact (List.perm_middle (a := x) (l₁ := A) (l₂ := y :: B)).symm
        exact List.Perm.cons_inv (h1.trans (List.perm_cons_erase hq))
      have hchain : List.IsChain R (A ++ p :: B) := by
        have hc := hl.2
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [free_mid fp1 fp2, ← free_cons fq1 B]
          exact (free_mid fp1 fp2 A (y :: B)).mp hc
        · have := (free_mid fq1 fq2 A (y :: B)).mp hc
          rw [free_mid fp1 fp2]
          exact ⟨this.1, (free_cons fp1 B).mp this.2⟩
      have hmem : A ++ p :: B ∈ S (u.erase q) M := mem_S.mpr ⟨hperm, hchain⟩
      have hmid := List.nodup_middle.mp hnd
      rw [List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or] at hmid
      have hmid' := List.nodup_middle.mp hmid.2
      rw [List.nodup_cons, List.mem_append, not_or] at hmid'
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨A ++ x :: B, hmem, e1 A B hmid.1.1 hmid.1.2.2⟩
      · exact Or.inr ⟨A ++ y :: B, hmem, e2 A B hmid'.1.1 hmid'.1.2⟩
    · rintro (⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩) <;>
        obtain ⟨A, B, rfl, hpA, hpB, hqA, hqB, hcA, hcB⟩ := dec l' hl'
      · rw [e1 A B hpA hpB]
        refine ⟨mem_S.mpr ⟨?_, ?_⟩, ?_⟩
        · have h1 : (A ++ p :: B).Perm (u.erase q) := (mem_S.mp hl').1
          have h2 : (A ++ p :: q :: B).Perm (q :: (A ++ p :: B)) := by
            have := List.perm_middle (a := q) (l₁ := A ++ [p]) (l₂ := B)
            simpa using this
          exact h2.trans ((h1.cons q).trans (List.perm_cons_erase hq).symm)
        · rw [free_mid fp1 fp2, free_cons fq1]; exact ⟨hcA, hcB⟩
        · intro hc
          rw [List.isChain_append_cons_cons] at hc
          exact hc.2.1 ((bad_cons p q M p q).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      · rw [e2 A B hpA hpB]
        refine ⟨mem_S.mpr ⟨?_, ?_⟩, ?_⟩
        · have h1 : (A ++ p :: B).Perm (u.erase q) := (mem_S.mp hl').1
          have h2 : (A ++ q :: p :: B).Perm (q :: (A ++ p :: B)) := List.perm_middle
          exact h2.trans ((h1.cons q).trans (List.perm_cons_erase hq).symm)
        · rw [free_mid fq1 fq2, free_cons fp1]; exact ⟨hcA, hcB⟩
        · intro hc
          rw [List.isChain_append_cons_cons] at hc
          exact hc.2.1 ((bad_cons p q M q p).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
  have hdisj : Disjoint ((S (u.erase q) M).image (ins1 p q)) ((S (u.erase q) M).image (ins2 p q)) := by
    rw [Finset.disjoint_left]
    rintro l h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨l1, hl1, rfl⟩ := h1
    obtain ⟨l2, hl2, he⟩ := h2
    have : l2 = l1 := by rw [← inv2 l2 hl2, he, inv1 l1 hl1]
    subst this
    obtain ⟨A, B, rfl, hpA, hpB, -, -, -, -⟩ := dec l2 hl2
    rw [e1 A B hpA hpB, e2 A B hpA hpB] at he
    have := List.append_cancel_left he
    simp only [List.cons.injEq] at this
    exact hpq this.1.symm
  have c1 : ((S (u.erase q) M).image (ins1 p q)).card = (S (u.erase q) M).card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => by
      rw [← inv1 x hx, ← inv1 y hy]; exact congrArg (fun l => l.erase q) hxy)
  have c2 : ((S (u.erase q) M).image (ins2 p q)).card = (S (u.erase q) M).card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => by
      rw [← inv2 x hx, ← inv2 y hy]; exact congrArg (fun l => l.erase q) hxy)
  rw [← hsplit, hA, hD, Finset.card_union_of_disjoint hdisj, c1, c2]
  ring

/-- The inclusion-exclusion sum. -/
def F (N m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (-2) ^ k * ((N - k).factorial : ℤ)

theorem F_succ (N m : ℕ) : F N (m + 1) = F N m - 2 * F (N - 1) m := by
  unfold F
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => (m.choose k : ℤ) * _ * _)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right]
  rw [Finset.sum_range_succ (fun k => (m.choose (k + 1) : ℤ) * _ * _), Nat.choose_succ_self,
    Finset.mul_sum]
  have : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (-2) ^ (k + 1) * ((N - (k + 1)).factorial : ℤ)
      = -(2 * ((m.choose k : ℤ) * (-2) ^ k * ((N - 1 - k).factorial : ℤ))) := by
    intro k _
    rw [show N - (k + 1) = N - 1 - k by omega]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  push_cast
  ring

/-- Valid pairs: inside `u`, two distinct values each, and pairwise disjoint. -/
def Valid (M : List (ℕ × ℕ)) (u : List ℕ) : Prop :=
  (∀ e ∈ M, e.1 ∈ u ∧ e.2 ∈ u ∧ e.1 ≠ e.2) ∧
    M.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

theorem S_nil (u : List ℕ) (hu : u.Nodup) : ((S u []).card : ℤ) = (u.length.factorial : ℤ) := by
  classical
  have : S u [] = u.permutations.toFinset := by
    ext l
    rw [mem_S, List.mem_toFinset, List.mem_permutations]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro x y _ _ _
    exact bad_nil x y
  rw [this, List.toFinset_card_of_nodup (List.nodup_permutations u hu), List.length_permutations]

theorem S_formula : ∀ (M : List (ℕ × ℕ)) (u : List ℕ), u.Nodup → Valid M u →
    ((S u M).card : ℤ) = F u.length M.length := by
  intro M
  induction M with
  | nil =>
    intro u hu _
    rw [S_nil u hu]
    simp [F]
  | cons e M ih =>
    intro u hu hv
    obtain ⟨p, q⟩ := e
    obtain ⟨hv1, hv2⟩ := hv
    rw [List.pairwise_cons] at hv2
    obtain ⟨hp, hq, hpq⟩ := hv1 (p, q) (by simp)
    have hM : ∀ x y, bad M x y → x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
      rintro x y ⟨f, hf, h⟩
      have := hv2.1 f hf
      simp only at this
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hvM : Valid M u := ⟨fun f hf => hv1 f (List.mem_cons_of_mem _ hf), hv2.2⟩
    have hvM' : Valid M (u.erase q) := by
      refine ⟨fun f hf => ?_, hv2.2⟩
      obtain ⟨h1, h2, h3⟩ := hv1 f (List.mem_cons_of_mem _ hf)
      have := hv2.1 f hf
      simp only at this
      exact ⟨(List.mem_erase_of_ne (by omega)).mpr h1, (List.mem_erase_of_ne (by omega)).mpr h2, h3⟩
    have g := glue u hu p q hp hq hpq M hM
    have i1 := ih u hu hvM
    have i2 := ih (u.erase q) (hu.erase q) hvM'
    rw [List.length_erase_of_mem hq] at i2
    rw [List.length_cons, F_succ, ← i1, ← i2]
    have : ((S u M).card : ℤ) = (S u ((p, q) :: M)).card + 2 * (S (u.erase q) M).card := by
      exact_mod_cast g
    linarith

/-- The pairs {i, 2n-1-i}, 1 ≤ i ≤ n-1. -/
def Mn (n : ℕ) : List (ℕ × ℕ) := (List.range' 1 (n - 1)).map (fun i => (i, 2 * n - 1 - i))

theorem Mn_valid (n : ℕ) : Valid (Mn n) (List.range' 1 (2 * n)) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [Mn, List.mem_map, List.mem_range'_1] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [List.mem_range'_1]
    omega
  · unfold Mn
    rw [List.pairwise_map]
    refine (List.nodup_range' (s := 1) (n := n - 1)).imp_of_mem ?_
    intro i j hi hj hij
    simp only [List.mem_range'_1] at hi hj
    simp only
    omega

theorem bad_Mn (n x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) : bad (Mn n) x y ↔ x + y = 2 * n - 1 := by
  constructor
  · rintro ⟨e, he, h⟩
    simp only [Mn, List.mem_map, List.mem_range'_1] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only at h
    omega
  · intro h
    by_cases hxn : x ≤ n - 1
    · exact ⟨(x, 2 * n - 1 - x), by simp only [Mn, List.mem_map, List.mem_range'_1]; exact ⟨x, by omega, rfl⟩,
        Or.inl ⟨rfl, by simp only; omega⟩⟩
    · exact ⟨(y, 2 * n - 1 - y), by simp only [Mn, List.mem_map, List.mem_range'_1]; exact ⟨y, by omega, rfl⟩,
        Or.inr ⟨by simp only; omega, rfl⟩⟩

theorem A_S (n : ℕ) : A n = (S (List.range' 1 (2 * n)) (Mn n)).card := by
  classical
  unfold A Perms
  congr 1
  ext l
  rw [Finset.mem_filter, mem_S, List.mem_toFinset, List.mem_permutations]
  refine and_congr_right fun hl => List.IsChain.iff_of_mem_imp fun x y hx hy => ?_
  have hx' := hl.mem_iff.mp hx
  have hy' := hl.mem_iff.mp hy
  simp only [List.mem_range'_1] at hx' hy'
  rw [bad_Mn n x y (by omega) (by omega)]

theorem A_eq (n : ℕ) (hn : 1 ≤ n) : (A n : ℤ) = a n := by
  rw [A_S, S_formula (Mn n) _ (List.nodup_range') (Mn_valid n), List.length_range', Mn,
    List.length_map, List.length_range', F, a, show n - 1 + 1 = n by omega]

theorem edition_thm :
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℤ) + 1) * a n + 2 * (2 * (n : ℤ) - 1) * ((n : ℤ) ^ 2 - (n : ℤ) - 1) * a (n - 1) +
        4 * (n : ℤ) ^ 2 * ((n : ℤ) - 2) * a (n - 2) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → (A n : ℤ) = a n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (-(n : ℤ) + 1) * (A n : ℤ) + 2 * (2 * (n : ℤ) - 1) * ((n : ℤ) ^ 2 - (n : ℤ) - 1) * (A (n - 1) : ℤ) +
        4 * (n : ℤ) ^ 2 * ((n : ℤ) - 2) * (A (n - 2) : ℤ) = 0) := by
  refine ⟨parentRec, A_eq, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    rw [A_eq 2 (by norm_num), show (2 : ℕ) - 1 = 1 by rfl, A_eq 1 (by norm_num)]
    simp [a, Finset.sum_range_succ, Nat.factorial]
  · rw [A_eq n (by omega), A_eq (n - 1) (by omega), A_eq (n - 2) (by omega)]
    exact parentRec n h

end OMA.P_oeis_a181142_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a181142_c2.main :=
  OMA.P_oeis_a181142_c2.edition_thm
