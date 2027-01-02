import OMAStatements.S_oeis_a243514_c2
import Mathlib

/-!
Proof for A243514 on length n+2 0..5 arrays with no aba or abb triple and new values in order.

Credit: completing edition by @pankajarm (former edition by @eliayousf).

Plan. `Ext s w` says that every letter of w is in the former edition's `allowed` list at the
state reached so far. The former edition's `suffixes s k` lists, without repetition
(`nodup_suffixes`), exactly the lists w of length k with `Ext s w` (`mem_suffixes`). For a state
(m, p, q) (largest letter m, last two letters p and q), the growth condition with m + 1 values seen
and the absence of a bad triple in p :: q :: w together are `Ext (m, p, q) w` (`key`, by
induction on w). An array counted here starts with 0, and the virtual triple 0, 0, z is never bad
(`nobad_dup`), so the arrays are the lists 0 :: w with w in `suffixes (0, 0, 0) (n + 1)` (`char`),
and their number is its length (`count`). The former edition's proof (on upstream main,
proofs/oeis-a243514.lean; kept below word for word inside the namespace `P243514`, its final theorem
renamed `pmain`) gives Barker's formulas for it.
-/

namespace P243514
/-- The largest letter used, the penultimate letter, and the last letter. -/
abbrev WordState := Fin 6 × Fin 6 × Fin 6

def allowed (s : WordState) : List (Fin 6) :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter fun z =>
    decide (z.val ≤ s.1.val + 1 ∧ (s.2.1 = s.2.2 ∨ (z ≠ s.2.1 ∧ z ≠ s.2.2)))

def advance (s : WordState) (z : Fin 6) : WordState :=
  (max s.1 z, s.2.2, z)

/-- Suffixes in the literal enumeration of admissible arrays. -/
def suffixes (s : WordState) : ℕ → List (List (Fin 6))
  | 0 => [[]]
  | k + 1 => (allowed s).flatMap fun z => (suffixes (advance s z) k).map (z :: ·)

/-- For positive n, add n+1 letters to the initial zero to count length n+2 arrays. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (suffixes (0, 0, 0) (n + 1)).length

open PowerSeries
-- Source: proofs/oeis-a243515.lean at Left to Solve, parallel counting argument
-- Credit: @eliayousf (original solver of A243515)
open PowerSeries

def r (i : Fin 6) := (allowed (i, 0, i)).map (max i)

abbrev D (s : WordState) := (allowed s).map (max s.1) = r s.1 ∧ s.2.2 ≤ s.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem T : ∀ s, D s → ∀ z ∈ allowed s, D (advance s z) := by
  decide

def c : ℕ → Fin 6 → ℕ
  | 0, _ => 1
  | k + 1, i => ((r i).map (c k)).sum

theorem l : ∀ k s, D s → (suffixes s k).length = c k s.1
  | 0, _, _ => rfl
  | k + 1, s, h => by
    simp [suffixes, c, ← h.1, List.map_congr_left fun z hz => l k _ (T s h z hz)]; rfl

theorem K k : 18 * c (k + 1) 0 = 26 + 9 * 2 ^ k + 4 ^ k + 6 * k ∧
    c k 5 = 4 ^ k ∧ c k 4 = 4 ^ k ∧ 2 * c k 3 = 4 ^ k + 2 ^ k ∧
    6 * c k 2 = 4 ^ k + 3 * 2 ^ k + 2 := by
  induction k <;> simp [c, r, allowed, pow_succ] at *
  omega

theorem pmain :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 4 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 19 * X + 33 * X ^ 2 - 16 * X ^ 3)) ∧
    (∀ n : ℕ, 1 ≤ n → 18 * a n = 26 + 9 * 2 ^ n + 4 ^ n + 6 * n) := by
  have L := (l · (0, 0, 0) (by decide))
  refine ⟨?_, fun n _ => by simp [a, L, (K n).1]; omega⟩
  ring_nf
  ext (_|_|_|_|_|k) <;> simp [-eq_intCast, ← map_ofNat C, coeff_mul_C, a, L, c, r, allowed, coeff_X_pow_mul', coeff_X]
  have := K k
  omega

end P243514


namespace Q243514
open OMA.S_oeis_a243514_c2

/-- Admissible continuations from a state, as in the former edition's `allowed`. -/
def Ext : P243514.WordState → List (Fin 6) → Prop
  | _, [] => True
  | s, z :: t => z ∈ P243514.allowed s ∧ Ext (P243514.advance s z) t

lemma mem_all (z : Fin 6) : z ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
  revert z; decide

lemma nodup_all : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup := by decide

lemma mem_allowed (s : P243514.WordState) (z : Fin 6) : z ∈ P243514.allowed s ↔
    (z.val ≤ s.1.val + 1 ∧ (s.2.1 = s.2.2 ∨ (z ≠ s.2.1 ∧ z ≠ s.2.2))) := by
  simp only [P243514.allowed, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_all z, h⟩⟩

lemma nodup_allowed (s : P243514.WordState) : (P243514.allowed s).Nodup :=
  List.Nodup.filter _ nodup_all

lemma mem_suffixes : ∀ (k : ℕ) (s : P243514.WordState) (w : List (Fin 6)),
    w ∈ P243514.suffixes s k ↔ w.length = k ∧ Ext s w
  | 0, s, w => by
    simp only [P243514.suffixes, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, trivial⟩
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | k + 1, s, w => by
    simp only [P243514.suffixes, List.mem_flatMap, List.mem_map, mem_suffixes k]
    constructor
    · rintro ⟨z, hz, t, ⟨ht, he⟩, rfl⟩
      exact ⟨by simp [ht], hz, he⟩
    · rintro ⟨hl, he⟩
      match w, hl, he with
      | z :: t, hl, he =>
        obtain ⟨hz, ht⟩ := he
        exact ⟨z, hz, t, ⟨by simpa using hl, ht⟩, rfl⟩

lemma nodup_suffixes : ∀ (k : ℕ) (s : P243514.WordState), (P243514.suffixes s k).Nodup
  | 0, s => by simp [P243514.suffixes]
  | k + 1, s => by
    rw [P243514.suffixes, List.nodup_flatMap]
    refine ⟨fun z _ => (nodup_suffixes k _).map List.cons_injective, ?_⟩
    refine (nodup_allowed s).pairwise_of_forall_ne ?_
    intro z _ y _ hzy
    rw [Function.onFun, List.disjoint_left]
    intro w h1 h2
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp h1
    obtain ⟨u, -, hu⟩ := List.mem_map.mp h2
    exact hzy (List.cons.inj hu).1.symm

lemma key : ∀ (w : List (Fin 6)) (m p q : Fin 6),
    (Grows (m.val + 1) w ∧ NoBad (p :: q :: w)) ↔ Ext (m, p, q) w
  | [], m, p, q => by simp [Grows, NoBad, Ext]
  | z :: t, m, p, q => by
    have ih := key t (max m z) q z
    have hmax : max (m.val + 1) (z.val + 1) = (max m z).val + 1 := by
      rw [Fin.coe_max]; omega
    simp only [Grows, NoBad, Ext, mem_allowed, P243514.advance, hmax, Bad] at ih ⊢
    rw [← ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, ?_⟩, h2, h4⟩
      by_cases hpq : p = q
      · exact Or.inl hpq
      · right; constructor <;> intro h <;> exact h3 ⟨hpq, by tauto⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      refine ⟨⟨h1, h2⟩, ?_, h4⟩
      rintro ⟨hpq, hz⟩
      rcases h3 with h3 | ⟨h5, h6⟩
      · exact hpq h3
      · rcases hz with hz | hz
        · exact h5 hz
        · exact h6 hz

lemma nobad_dup (x : Fin 6) (w : List (Fin 6)) : NoBad (x :: x :: w) ↔ NoBad (x :: w) := by
  match w with
  | [] => simp [NoBad]
  | z :: t => simp [NoBad, Bad]

lemma char (l : List (Fin 6)) (n : ℕ) : (l.length = n + 2 ∧ NewInOrder l ∧ NoBad l) ↔
    ∃ w, w ∈ P243514.suffixes (0, 0, 0) (n + 1) ∧ l = 0 :: w := by
  constructor
  · rintro ⟨hl, hg, hb⟩
    match l, hl, hg, hb with
    | x :: w, hl, hg, hb =>
      simp only [NewInOrder, Grows] at hg
      obtain ⟨hx, hg⟩ := hg
      have hx0 : x = 0 := Fin.ext (by simp; omega)
      subst hx0
      refine ⟨w, ?_, rfl⟩
      rw [mem_suffixes]
      refine ⟨by simpa using hl, ?_⟩
      rw [← key]
      refine ⟨by simpa using hg, ?_⟩
      rwa [nobad_dup]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_suffixes] at hw
    obtain ⟨hl, he⟩ := hw
    rw [← key] at he
    obtain ⟨hg, hb⟩ := he
    refine ⟨by simp [hl], ?_, ?_⟩
    · simp only [NewInOrder, Grows]
      exact ⟨le_refl _, by simpa using hg⟩
    · rwa [nobad_dup] at hb

lemma count (n : ℕ) : a n = (P243514.suffixes (0, 0, 0) (n + 1)).length := by
  have e : {l : List (Fin 6) | l.length = n + 2 ∧ NewInOrder l ∧ NoBad l} =
      (List.cons 0) '' ↑(P243514.suffixes (0, 0, 0) (n + 1)).toFinset := by
    ext l
    rw [Set.mem_setOf_eq, char, Set.mem_image]
    simp only [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  rw [a, e, Set.ncard_image_of_injective _ List.cons_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nodup_suffixes _ _)]

lemma a_pos (n : ℕ) (h : 0 < n) : a n = P243514.a n := by
  rw [P243514.a, if_neg (by omega), count]

lemma gf_fun : (fun n => if n = 0 then 0 else (a n : ℤ)) = fun n => (P243514.a n : ℤ) := by
  funext n
  by_cases h : n = 0
  · subst h; simp [P243514.a]
  · rw [if_neg h, a_pos n (by omega)]

end Q243514

theorem OMA.solution : type_of% @OMA.S_oeis_a243514_c2.main := by
  obtain ⟨h1, h2⟩ := P243514.pmain
  refine ⟨?_, fun n h0 => ?_⟩
  · rw [Q243514.gf_fun]; exact h1
  · rw [Q243514.a_pos n (by omega)]; exact h2 n h0
