import OMAStatements.S_oeis_a243516_c2
import Mathlib

/-!
Proof for A243516 on length n+2 0..7 arrays with no aba or abb triple and new values in order.

Credit: completing edition by @pankajarm (former edition by @eliayousf and @1-13rm0d).

Plan. `Ext s w` says that every letter of w is in the former edition's `allowed` list at the
state reached so far. The former edition's `suffixes s k` lists, without repetition
(`nodup_suffixes`), exactly the lists w of length k with `Ext s w` (`mem_suffixes`). For a state
(m, p, q) (largest letter m, last two letters p and q), the growth condition with m + 1 values seen
and the absence of a bad triple in p :: q :: w together are `Ext (m, p, q) w` (`key`, by
induction on w). An array counted here starts with 0, and the virtual triple 0, 0, z is never bad
(`nobad_dup`), so the arrays are the lists 0 :: w with w in `suffixes (0, 0, 0) (n + 1)` (`char`),
and their number is its length (`count`). The former edition's proof (on upstream main,
proofs/oeis-a243516.lean; kept below word for word inside the namespace `P243516`, its final theorem
renamed `pmain`, and one projection chain on `cf` written as an obtain) gives Barker's formulas for it.
-/

namespace P243516
/-- The largest letter used, the penultimate letter, and the last letter. -/
abbrev WordState := Fin 8 × Fin 8 × Fin 8

def allowed (s : WordState) : List (Fin 8) :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun z =>
    decide (z.val ≤ s.1.val + 1 ∧ (s.2.1 = s.2.2 ∨ (z ≠ s.2.1 ∧ z ≠ s.2.2)))

def advance (s : WordState) (z : Fin 8) : WordState :=
  (max s.1 z, s.2.2, z)

/-- Suffixes in the literal enumeration of admissible arrays. -/
def suffixes (s : WordState) : ℕ → List (List (Fin 8))
  | 0 => [[]]
  | k + 1 => (allowed s).flatMap fun z => (suffixes (advance s z) k).map (z :: ·)

/-- For positive n, add n+1 letters to the initial zero to count length n+2 arrays. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (suffixes (0, 0, 0) (n + 1)).length

open PowerSeries
namespace A243516

open PowerSeries

abbrev adm (s : WordState) := s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)

def tr : ℕ → List ℕ
  | 0 => [0, 1] | 1 => [2] | 2 => [2, 3] | 3 => [3, 3, 4] | 4 => [4, 4, 4, 5]
  | 5 => [5, 5, 5, 5, 6] | _ => [6, 6, 6, 6, 6, 6]

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, c => ((tr c).map (cnt k)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tf : ∀ s : WordState, adm s → (allowed s).map (fun z => min (advance s z).1.val 6)
    = tr (min s.1.val 6) ∧ ∀ z ∈ allowed s, adm (advance s z) := by
  decide

theorem len (k : ℕ) (s : WordState) (h : adm s) :
    (suffixes s k).length = cnt k (min s.1.val 6) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, cnt, ← (tf s h).1, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => ih _ ((tf s h).2 z hz))

theorem cf (k : ℕ) : cnt k 6 = 6 ^ k ∧ 2 * cnt k 5 = 6 ^ k + 4 ^ k ∧
    6 * cnt k 4 = 6 ^ k + 3 * 4 ^ k + 2 * 3 ^ k ∧
    24 * cnt k 3 = 6 ^ k + 6 * 4 ^ k + 8 * 3 ^ k + 9 * 2 ^ k ∧
    120 * cnt k 2 = 6 ^ k + 10 * 4 ^ k + 20 * 3 ^ k + 45 * 2 ^ k + 44 ∧
    1800 * cnt (k + 1) 0 = 2722 + 675 * 2 ^ k + 50 * 4 ^ k + 150 * 3 ^ k + 3 * 6 ^ k + 660 * k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [cnt, tr, List.map, List.sum_cons, List.sum_nil, pow_succ] at ih ⊢
    omega

theorem cl (n : ℕ) : 1800 * a (n + 1) =
    2722 + 675 * 2 ^ (n + 1) + 50 * 4 ^ (n + 1) + 150 * 3 ^ (n + 1) + 3 * 6 ^ (n + 1) + 660 * (n + 1) := by
  rw [a, if_neg (by omega), len _ _ (by decide)]
  obtain ⟨-, -, -, -, -, hc⟩ := cf (n + 1)
  exact_mod_cast hc

-- Source: the coefficient argument from proofs/oeis-a243515.lean (original solver @eliayousf).
set_option maxHeartbeats 500000 in
theorem solve : ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n) := by
  refine ⟨?_,?_⟩
  · have h := fun n => congrArg (Nat.cast (R := ℤ)) (cl n)
    push_cast at h
    have z : a 0 = 0 := rfl
    generalize a = f at z h ⊢
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    ring_nf
    ext (_|_|_|_|_|_|_|k) <;>
      simp [-eq_intCast,← map_ofNat C,coeff_mul_C,z,coeff_X_pow_mul',coeff_X]
    iterate 6 norm_num at *; omega
    have := h k; have := h (k+1); have := h (k+2); have := h (k+3)
    have := h (k+4); have := h (k+5); have := h (k+6)
    simp only [pow_succ, Nat.add_assoc, Nat.reduceAdd] at *
    omega
  · rintro (_|n) hn <;> try omega
    rw [cl]
    ring_nf
    simp only [pow_mul',← mul_pow]
    ring

end A243516

theorem pmain :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n) := A243516.solve

end P243516


namespace Q243516
open OMA.S_oeis_a243516_c2

/-- Admissible continuations from a state, as in the former edition's `allowed`. -/
def Ext : P243516.WordState → List (Fin 8) → Prop
  | _, [] => True
  | s, z :: t => z ∈ P243516.allowed s ∧ Ext (P243516.advance s z) t

lemma mem_all (z : Fin 8) : z ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by
  revert z; decide

lemma nodup_all : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide

lemma mem_allowed (s : P243516.WordState) (z : Fin 8) : z ∈ P243516.allowed s ↔
    (z.val ≤ s.1.val + 1 ∧ (s.2.1 = s.2.2 ∨ (z ≠ s.2.1 ∧ z ≠ s.2.2))) := by
  simp only [P243516.allowed, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_all z, h⟩⟩

lemma nodup_allowed (s : P243516.WordState) : (P243516.allowed s).Nodup :=
  List.Nodup.filter _ nodup_all

lemma mem_suffixes : ∀ (k : ℕ) (s : P243516.WordState) (w : List (Fin 8)),
    w ∈ P243516.suffixes s k ↔ w.length = k ∧ Ext s w
  | 0, s, w => by
    simp only [P243516.suffixes, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, trivial⟩
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | k + 1, s, w => by
    simp only [P243516.suffixes, List.mem_flatMap, List.mem_map, mem_suffixes k]
    constructor
    · rintro ⟨z, hz, t, ⟨ht, he⟩, rfl⟩
      exact ⟨by simp [ht], hz, he⟩
    · rintro ⟨hl, he⟩
      match w, hl, he with
      | z :: t, hl, he =>
        obtain ⟨hz, ht⟩ := he
        exact ⟨z, hz, t, ⟨by simpa using hl, ht⟩, rfl⟩

lemma nodup_suffixes : ∀ (k : ℕ) (s : P243516.WordState), (P243516.suffixes s k).Nodup
  | 0, s => by simp [P243516.suffixes]
  | k + 1, s => by
    rw [P243516.suffixes, List.nodup_flatMap]
    refine ⟨fun z _ => (nodup_suffixes k _).map List.cons_injective, ?_⟩
    refine (nodup_allowed s).pairwise_of_forall_ne ?_
    intro z _ y _ hzy
    rw [Function.onFun, List.disjoint_left]
    intro w h1 h2
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp h1
    obtain ⟨u, -, hu⟩ := List.mem_map.mp h2
    exact hzy (List.cons.inj hu).1.symm

lemma key : ∀ (w : List (Fin 8)) (m p q : Fin 8),
    (Grows (m.val + 1) w ∧ NoBad (p :: q :: w)) ↔ Ext (m, p, q) w
  | [], m, p, q => by simp [Grows, NoBad, Ext]
  | z :: t, m, p, q => by
    have ih := key t (max m z) q z
    have hmax : max (m.val + 1) (z.val + 1) = (max m z).val + 1 := by
      rw [Fin.coe_max]; omega
    simp only [Grows, NoBad, Ext, mem_allowed, P243516.advance, hmax, Bad] at ih ⊢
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

lemma nobad_dup (x : Fin 8) (w : List (Fin 8)) : NoBad (x :: x :: w) ↔ NoBad (x :: w) := by
  match w with
  | [] => simp [NoBad]
  | z :: t => simp [NoBad, Bad]

lemma char (l : List (Fin 8)) (n : ℕ) : (l.length = n + 2 ∧ NewInOrder l ∧ NoBad l) ↔
    ∃ w, w ∈ P243516.suffixes (0, 0, 0) (n + 1) ∧ l = 0 :: w := by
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

lemma count (n : ℕ) : a n = (P243516.suffixes (0, 0, 0) (n + 1)).length := by
  have e : {l : List (Fin 8) | l.length = n + 2 ∧ NewInOrder l ∧ NoBad l} =
      (List.cons 0) '' ↑(P243516.suffixes (0, 0, 0) (n + 1)).toFinset := by
    ext l
    rw [Set.mem_setOf_eq, char, Set.mem_image]
    simp only [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  rw [a, e, Set.ncard_image_of_injective _ List.cons_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nodup_suffixes _ _)]

lemma a_pos (n : ℕ) (h : 0 < n) : a n = P243516.a n := by
  rw [P243516.a, if_neg (by omega), count]

lemma gf_fun : (fun n => if n = 0 then 0 else (a n : ℤ)) = fun n => (P243516.a n : ℤ) := by
  funext n
  by_cases h : n = 0
  · subst h; simp [P243516.a]
  · rw [if_neg h, a_pos n (by omega)]

end Q243516

theorem OMA.solution : type_of% @OMA.S_oeis_a243516_c2.main := by
  obtain ⟨h1, h2⟩ := P243516.pmain
  refine ⟨?_, fun n h0 => ?_⟩
  · rw [Q243516.gf_fun]; exact h1
  · rw [Q243516.a_pos n (by omega)]; exact h2 n h0
