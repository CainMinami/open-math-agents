import OMAStatements.S_oeis_a005654_c2
import Mathlib

/-!
Proof for A005654 on reversible strings with n red and n - 1 blue beads.

Credit: completing edition by @pankajarm (former edition by @eliayousf and @roshanasingh4).

Plan. `Lw L` lists the boolean lists of length L; those with r entries true number
binomial(L, r) (`card_words`, Pascal's rule). `Pw L` lists the palindromes of length L from the
outside in (`mem_Pw`); those of length 2k + 1 with r entries true number binomial(k, r / 2)
(`card_pal`). Among the strings S of length 2n - 1 with n red beads, reversal swaps those smaller
than their reversal with those larger, so 2 a(n) = #S + #palindromes in S, which is Somos's
formula (`count_formula`, Burnside's lemma for reversal). The count is then the former edition's
sequence `pa` for n >= 1 (`pa_eq`), and the former edition's proof of Mathar's recurrence for `pa`,
kept below word for word up to the renaming, gives it for the count.
-/

namespace P654
open OMA.S_oeis_a005654_c2

/-- All lists of booleans of length `L`. -/
def Lw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (Lw L).image (List.cons false) ∪ (Lw L).image (List.cons true)

lemma mem_Lw : ∀ (L : ℕ) (l : List Bool), l ∈ Lw L ↔ l.length = L
  | 0, l => by simp [Lw, List.length_eq_zero_iff]
  | L + 1, l => by
    simp only [Lw, Finset.mem_union, Finset.mem_image, mem_Lw L]
    constructor
    · rintro (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) <;> simp [h]
    · intro h
      match l, h with
      | x :: t, h =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        cases x
        · exact Or.inl ⟨t, h, rfl⟩
        · exact Or.inr ⟨t, h, rfl⟩

lemma cf (l : List Bool) : (false :: l).count true = l.count true := by simp [List.count_cons]

lemma ct (l : List Bool) : (true :: l).count true = l.count true + 1 := by simp [List.count_cons]

lemma card_words : ∀ (L r : ℕ), ((Lw L).filter (fun l => l.count true = r)).card = L.choose r
  | 0, 0 => by decide
  | 0, r + 1 => by simp [Lw, Finset.filter_singleton]
  | L + 1, r => by
    rw [Lw, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective]
    · simp only [cf, ct]
      cases r with
      | zero => simp [card_words L 0]
      | succ r =>
        simp only [Nat.add_right_cancel_iff]
        rw [card_words L (r + 1), card_words L r, Nat.choose_succ_succ' L r]
        ring
    · rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨s, -, hs⟩, -⟩ := h2
      simp at hs

/-- The palindromes of length `L`, built from the outside in. -/
def Pw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | L + 2 => (Pw L).image (fun p => false :: (p ++ [false])) ∪
      (Pw L).image (fun p => true :: (p ++ [true]))

lemma mem_Pw : ∀ (L : ℕ) (l : List Bool), l ∈ Pw L ↔ l.length = L ∧ l.reverse = l
  | 0, l => by
    simp only [Pw, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact h
  | 1, l => by
    simp only [Pw, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro ⟨h, -⟩
      match l, h with
      | [x], _ => cases x <;> simp
  | L + 2, l => by
    simp only [Pw, Finset.mem_union, Finset.mem_image, mem_Pw L]
    constructor
    · rintro (⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩) <;> simp [h1, h2]
    · rintro ⟨h1, h2⟩
      match l, h1, h2 with
      | x :: t, h1, h2 =>
        have hne : t ≠ [] := by rintro rfl; simp at h1
        obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] :=
          ⟨t.dropLast, t.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        · have e : (x :: (t' ++ [y])).reverse = y :: (t'.reverse ++ [x]) := by simp
          rw [e] at h2
          obtain ⟨hyx, h3⟩ := List.cons.inj h2
          subst hyx
          have h4 : t'.reverse = t' := List.append_cancel_right h3
          have h5 : t'.length = L := by simp at h1; omega
          cases y
          · exact Or.inl ⟨t', ⟨h5, h4⟩, rfl⟩
          · exact Or.inr ⟨t', ⟨h5, h4⟩, rfl⟩

lemma wrap_inj (x : Bool) : Function.Injective (fun p : List Bool => x :: (p ++ [x])) := by
  intro p q h
  simp only [List.cons.injEq, true_and] at h
  exact List.append_cancel_right h

lemma wf (p : List Bool) : (false :: (p ++ [false])).count true = p.count true := by
  simp [List.count_cons, List.count_append]

lemma wt (p : List Bool) : (true :: (p ++ [true])).count true = p.count true + 2 := by
  simp [List.count_cons, List.count_append]

lemma card_pal : ∀ (k r : ℕ), ((Pw (2 * k + 1)).filter (fun l => l.count true = r)).card =
    k.choose (r / 2)
  | 0, 0 => by decide
  | 0, 1 => by decide
  | 0, r + 2 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < (r + 2) / 2)]
    simp [Pw, Finset.filter_insert, Finset.filter_singleton, List.count_cons]
  | k + 1, r => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Pw, Finset.filter_union,
      Finset.card_union_of_disjoint, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (wrap_inj false),
      Finset.card_image_of_injective _ (wrap_inj true)]
    · simp only [wf, wt]
      rcases r with _ | _ | r
      · simp [card_pal k 0]
      · simp [card_pal k 1]
      · simp only [Nat.add_right_cancel_iff]
        rw [card_pal k (r + 2), card_pal k r,
          show (r + 2) / 2 = r / 2 + 1 by omega, Nat.choose_succ_succ' k (r / 2)]
        ring
    · rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨s, -, hs⟩, -⟩ := h2
      simp at hs

lemma count_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * a n = (2 * n - 1).choose n + (n - 1).choose (n / 2) := by
  classical
  set m := 2 * n - 1 with hm
  set S := (Lw m).filter (fun l => l.count true = n) with hS
  have hSc : S.card = m.choose n := card_words m n
  have memS : ∀ l, l ∈ S ↔ l.length = m ∧ l.count true = n := by
    intro l; rw [hS, Finset.mem_filter, mem_Lw]
  have hP : (S.filter (fun l => l.reverse = l)).card = (n - 1).choose (n / 2) := by
    have e : S.filter (fun l => l.reverse = l) =
        (Pw (2 * (n - 1) + 1)).filter (fun l => l.count true = n) := by
      ext l
      simp only [Finset.mem_filter, memS, mem_Pw, show 2 * (n - 1) + 1 = m by omega]
      tauto
    rw [e, card_pal]
  have hrev : ∀ l, l ∈ S → l.reverse ∈ S := by
    intro l hl
    rw [memS] at hl ⊢
    exact ⟨by rw [List.length_reverse]; exact hl.1, by rw [List.count_reverse]; exact hl.2⟩
  have pair : (S.filter (fun l => l < l.reverse)).card =
      (S.filter (fun l => l.reverse < l)).card := by
    apply Finset.card_nbij' List.reverse List.reverse
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hl ⊢
      exact ⟨hrev l hl.1, by rw [List.reverse_reverse]; exact hl.2⟩
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hl ⊢
      exact ⟨hrev l hl.1, by rw [List.reverse_reverse]; exact hl.2⟩
    · intro l _; exact List.reverse_reverse l
    · intro l _; exact List.reverse_reverse l
  have split1 := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun l : List Bool => l ≤ l.reverse)
  have hle : S.filter (fun l => l ≤ l.reverse) =
      S.filter (fun l => l < l.reverse) ∪ S.filter (fun l => l.reverse = l) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_of_lt h2⟩
      · exact ⟨h1, le_of_eq h2.symm⟩
  have hgt : S.filter (fun l => ¬ l ≤ l.reverse) = S.filter (fun l => l.reverse < l) := by
    ext l
    simp only [Finset.mem_filter, not_le]
  have hdisj : Disjoint (S.filter (fun l => l < l.reverse)) (S.filter (fun l => l.reverse = l)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h2.2] at h1
    exact lt_irrefl _ h1.2
  have hcount : a n = (S.filter (fun l => l ≤ l.reverse)).card := by
    have : {l : List Bool | l.length = 2 * n - 1 ∧ l.count true = n ∧ l ≤ l.reverse} =
        ↑(S.filter (fun l => l ≤ l.reverse)) := by
      ext l
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, memS, and_assoc]
      exact Iff.rfl
    rw [a, this, Set.ncard_coe_finset]
  rw [hgt, hle, Finset.card_union_of_disjoint hdisj] at split1
  rw [hcount, hle, Finset.card_union_of_disjoint hdisj, ← hSc, ← hP, ← split1, pair]
  ring

/-- The former edition's definition: Somos's formula. -/
def pa (n : ℕ) : ℚ :=
  ((Nat.choose (2 * n - 1) n : ℚ) + (Nat.choose (n - 1) (n / 2) : ℚ)) / 2

lemma pa_eq (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = pa n := by
  have h := count_formula n hn
  have h' : (2 * a n : ℚ) = (2 * n - 1).choose n + (n - 1).choose (n / 2) := by exact_mod_cast h
  rw [pa]
  linarith

/-! ### The former edition's proof of Mathar's recurrence, for `pa`

The rest of this namespace is the former edition's proof (by @roshanasingh4, site PR 25572, with
the shortenings of PRs 48862, 166061, 259985 and 385491, as merged on main), with its `a` renamed
`pa`. -/

def C (n : ℕ) : ℚ := n.centralBinom

theorem b (n : ℕ) : C (n+1) = 2*(2*(n : ℚ)+1)*C n/(n+1) := by
  rw [eq_div_iff (by positivity), mul_comm, C, C]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem c (n : ℕ) (e : 0 < n := by omega) : (((2*n-1).choose n : ℕ) : ℚ) = C n/2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [C, show 2*(k+1)-1 = 2*k+1 by omega, Nat.centralBinom, show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ' (2*k+1) k, ← Nat.choose_symm_half]
  push_cast
  ring

-- Both parity classes reduce to central binomial coefficients.
theorem d (k : ℕ) :
    pa (2*k+1) = C (2*k+1)/4 + C k/2 ∧
    pa (2*k+2) = C (2*k+2)/4 + C (k+1)/4 := by
  unfold pa
  rw [c (2*k+1), c (2*k+2), show 2*k+2-1 = 2*(k+1)-1 by omega,
    show (2*k+2)/2 = k+1 by omega, c (k+1),
    show (2*k+1)/2=k by omega, Nat.add_sub_cancel]
  unfold C Nat.centralBinom
  constructor <;> ring

theorem pmain : ∀ n : ℕ, 5 ≤ n → residual pa n = 0 := by
  intro n e
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m+5 ∨ n = 2*m+6 := ⟨(n-5)/2, by omega⟩ <;>
  simp only [OMA.S_oeis_a005654_c2.residual, Nat.reduceSubDiff] <;>
  simp only [show 2*m+3 = 2*(m+1)+1 by omega,
    show 2*m+4 = 2*(m+1)+2 by omega, show 2*m+5 = 2*(m+2)+1 by omega,
    show 2*m+6 = 2*(m+2)+2 by omega, d] <;>
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd, b] <;>
  push_cast <;> field_simp <;> ring

end P654

open P654 OMA.S_oeis_a005654_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005654_c2.main := by
  refine ⟨fun n hn => by rw [pa_eq n hn, pa], fun n hn => ?_⟩
  have e : residual (fun k => (a k : ℚ)) n = residual pa n := by
    simp only [OMA.S_oeis_a005654_c2.residual]
    rw [pa_eq n (by omega), pa_eq (n - 1) (by omega), pa_eq (n - 2) (by omega),
      pa_eq (n - 3) (by omega), pa_eq (n - 4) (by omega)]
  rw [e]
  exact pmain n hn
