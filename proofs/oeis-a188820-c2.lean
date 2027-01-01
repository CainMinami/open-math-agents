import OMAStatements.S_oeis_a188820_c2
import Mathlib

-- The former edition's proof of its theorem (from the site), copied with credit; only the
-- namespace opening and the name of its final theorem are adapted.

namespace OMA.P_oeis_a188820

open OMA.S_oeis_a188820_c2 Finset

-- The order-4 recurrence holds for every state u: the kernel checks the first instance,
-- and summing over the allowed next rows carries it from one height to the next.
theorem rec_all : ∀ k, ∀ u ∈ range 32, continuations (k + 6) u =
    2 * continuations (k + 5) u - 2 * continuations (k + 3) u + continuations (k + 2) u
  | 0 => by decide +kernel
  | k + 1 => fun u _ => (sum_congr rfl fun v hv => rec_all k v (mem_filter.1 hv).1).trans
    (by simp [sum_add_distrib, ← mul_sum]; rfl)

-- Closed form from height 2 on (the square is written as (n+1+1)^2 so that it matches the
-- statement's square after the case split n = m+1+1 in the final proof).
theorem cf : ∀ n, continuations (n + 2) 31 = 64 * (n + 1 + 1) ^ 2 - 48 * n - 87 - n % 2 * 9
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
    simp [rec_all, cf (k + 3), cf (k + 1), cf k]
    ring_nf
    omega

end OMA.P_oeis_a188820

open OMA.S_oeis_a188820_c2 OMA.P_oeis_a188820 in
theorem OMA.P_oeis_a188820.parent_thm :
    (∀ n : ℕ, 0<n → Even n → arrays n = 9 + (-48*(n:ℤ)+64*(n:ℤ)^2)) ∧
    (∀ n : ℕ, 1<n → Odd n → arrays n = -48*(n:ℤ)+64*(n:ℤ)^2) ∧
    (∀ n : ℕ, arrays n-2*delayed 1 n+2*delayed 3 n-delayed 4 n = numerator n) := by
  refine ⟨?_, ?_, fun
    | 0 | 1 | 2 | 3 | 4 | 5 => by decide
    | k + 6 => by simp [arrays, delayed, numerator, rec_all]; ring⟩ <;>
  rintro (_ | _ | m) h ⟨r, e⟩ <;> simp [arrays, cf] <;> omega

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's program.
A row `r : Fin 5 → Fin 2` is the mask `enc r`; a row `s` may follow `r` exactly when `enc s` is
in `allowed (enc r)`, and removing the first row of an array gives the recursion of
`continuations`, started from the all-ones row, which permits every first row. -/

namespace OMA.P188820

open OMA.S_oeis_a188820_c2 Finset

abbrev V := Fin 5 → Fin 2

def enc (r : V) : ℕ := (r 0 : ℕ) + 2 * (r 1 : ℕ) + 4 * (r 2 : ℕ) + 8 * (r 3 : ℕ) + 16 * (r 4 : ℕ)

/-- The row `s` may stand below the row `r`. -/
def Compat (r s : V) : Prop :=
  ∀ j j' : Fin 5, ((j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1) → ¬ (r j = 0 ∧ s j' = 1)

theorem enc_inj : Function.Injective enc := by
  intro r s h
  revert r s
  decide +kernel

theorem enc_image : (univ : Finset V).image enc = range 32 := by decide +kernel

theorem compat_iff' : ∀ r s : V,
    (enc r &&& required (enc s) = required (enc s)) ↔
      ∀ j j' : Fin 5, ((j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1) → ¬ (r j = 0 ∧ s j' = 1) := by
  decide +kernel

theorem compat_iff (r s : V) : (enc r &&& required (enc s) = required (enc s)) ↔ Compat r s :=
  compat_iff' r s

open scoped Classical

theorem allowed_image (r : V) : allowed (enc r) = (univ.filter (Compat r)).image enc := by
  ext u
  simp only [allowed, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hu, h⟩
    rw [← enc_image] at hu
    obtain ⟨s, -, rfl⟩ := mem_image.mp hu
    exact ⟨s, (compat_iff r s).mp h, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, (compat_iff r s).mpr hs⟩
    rw [← enc_image]
    exact mem_image_of_mem _ (mem_univ s)

theorem nodiag_cons {n : ℕ} (r : V) (A : Fin n → V) :
    NoDiagonal01 (Fin.cons r A : Fin (n + 1) → V) ↔
      (∀ h : 0 < n, Compat r (A ⟨0, h⟩)) ∧ NoDiagonal01 A := by
  constructor
  · intro H
    refine ⟨fun h j j' hj => ?_, fun i i' j j' hi hj => ?_⟩
    · have := H 0 ⟨1, by omega⟩ j j' rfl hj
      have e : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, h⟩ : Fin n).succ := rfl
      rw [e, Fin.cons_succ, Fin.cons_zero] at this
      exact this
    · have := H i.succ i'.succ j j' (by simp [hi]) hj
      simpa using this
  · rintro ⟨h0, hA⟩ i i' j j' hi hj
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k =>
        have hk : (k : ℕ) = 0 := by simpa using hi
        have hpos : 0 < n := by have := k.isLt; omega
        have e : k = ⟨0, hpos⟩ := Fin.ext hk
        have e2 : (Fin.cons r A : Fin (n + 1) → V) k.succ = A ⟨0, hpos⟩ := by
          rw [Fin.cons_succ, e]
        rw [Fin.cons_zero, e2]
        exact h0 hpos j j' hj
    | succ k =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k' =>
        simpa using hA k k' j j' (by simpa using hi) hj

/-- Arrays of n rows that may stand below the row `r`. -/
noncomputable def N (n : ℕ) (r : V) : ℕ :=
  (univ.filter fun A : Fin n → V => NoDiagonal01 (Fin.cons r A : Fin (n + 1) → V)).card

theorem N_zero (r : V) : N 0 r = 1 := by
  unfold N
  rw [Finset.card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext A
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext i; exact i.elim0
  · rintro rfl
    rw [nodiag_cons]
    exact ⟨fun h => absurd h (lt_irrefl 0), fun i => i.elim0⟩

theorem N_succ (n : ℕ) (r : V) : N (n + 1) r = ∑ s ∈ univ.filter (Compat r), N n s := by
  have h1 : (univ.filter fun A : Fin (n + 1) → V => NoDiagonal01 (Fin.cons r A : Fin (n + 2) → V)) =
      (univ.filter fun p : V × (Fin n → V) =>
        Compat r p.1 ∧ NoDiagonal01 (Fin.cons p.1 p.2 : Fin (n + 1) → V)).map
        ⟨fun p => Fin.cons p.1 p.2, fun p q h => by
          have h0 := congrFun h 0
          have h1 := congrArg Fin.tail h
          simp only [Fin.cons_zero, Fin.tail_cons] at h0 h1
          exact Prod.ext h0 h1⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    rw [nodiag_cons]
    constructor
    · rintro ⟨h0, hB⟩
      refine ⟨(B 0, Fin.tail B), ⟨h0 (Nat.succ_pos n), ?_⟩, Fin.cons_self_tail B⟩
      rw [Fin.cons_self_tail]; exact hB
    · rintro ⟨⟨s, A⟩, ⟨hs, hA⟩, rfl⟩
      refine ⟨fun _ => ?_, hA⟩
      change Compat r ((Fin.cons s A : Fin (n + 1) → V) 0)
      rw [Fin.cons_zero]
      exact hs
  unfold N
  rw [h1, card_map, Finset.card_eq_sum_card_fiberwise (t := univ.filter (Compat r))
    (f := fun p : V × (Fin n → V) => p.1) (by
      intro p hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp.1)]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨⟨-, h⟩, rfl⟩ := hp
    exact h
  · intro p hp q hq h
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact ⟨(s, A), ⟨⟨hs, hA⟩, rfl⟩, rfl⟩

theorem cont_eq (n : ℕ) : ∀ r : V, continuations n (enc r) = N n r := by
  induction n with
  | zero => intro r; rw [N_zero]; rfl
  | succ n ih =>
    intro r
    rw [continuations, N_succ, allowed_image, sum_image (fun x _ y _ h => enc_inj h)]
    push_cast
    exact sum_congr rfl fun s _ => ih s

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : (count n : ℤ) = arrays n := by
  have hone : enc (fun _ => 1) = 31 := rfl
  have h1 : count n = N n (fun _ => 1) := by
    unfold count N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and]
    rw [nodiag_cons]
    constructor
    · intro h
      refine ⟨fun _ j j' _ h' => ?_, h⟩
      simp at h'
    · exact fun h => h.2
  rw [h1, arrays, if_neg (by omega), ← hone, cont_eq]

end OMA.P188820

theorem OMA.solution : type_of% @OMA.S_oeis_a188820_c2.main :=
  ⟨OMA.P188820.count_eq, OMA.P_oeis_a188820.parent_thm⟩
