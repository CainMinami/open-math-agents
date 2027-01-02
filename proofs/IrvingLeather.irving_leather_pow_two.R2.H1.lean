import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2
import Mathlib.Tactic

-- Step IrvingLeather.irving_leather_pow_two.R2.H1. Its statement is word for word step H1 of reduction R1
-- of the same problem; the Lean development below is a shortened form of the merged
-- proofs/IrvingLeather.irving_leather_pow_two.R1.H1.lean (XOR-profile lower bound a_k <= M(2^k)).

-- Step IrvingLeather.irving_leather_pow_two.R1.H1: hypothesis H1 of reduction IrvingLeather.irving_leather_pow_two.R1
-- Lower bound a_k <= M(2^k) via the XOR profile (man m ranks w at m xor w, woman w ranks m at
-- 2^k - 1 - (m xor w)). Three families of stable matchings, each a product of two copies of the
-- half-size XOR profile (split by the top bit, by the flipped top bit, and by top-xor-second bit),
-- give 3 s_{k+1}^2 <= s_{k+2} + 2 s_k^4 by inclusion-exclusion; a ratio induction then gives
-- a_k <= s_k.
-- The statement is the same as step H2 of the reduction R1 of the growth-rate problem, and the
-- Lean development below (namespace ILGH2) is the one written for that step by a parallel
-- lefttosolve session of the same owner (session 8). The third family and the ratio induction
-- come from this session (session 12).

namespace ILGH2

open StableMarriage IrvingLeather

lemma q3 {j h h' l l' : ℕ} (hl : l < 2 ^ j) (hl' : l' < 2 ^ j) :
    (2 ^ j * h + l) ^^^ (2 ^ j * h' + l') = 2 ^ j * (h ^^^ h') + (l ^^^ l') := by
  refine Nat.eq_of_testBit_eq fun n => ?_
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hl, Nat.testBit_two_pow_mul_add _ hl',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hl hl')]
  split <;> rfl

/-! ## The XOR profile -/

/-- Translation by `m` in the group `(Fin (2^k), xor)`. -/
def q5 {k : ℕ} (m : Fin (2 ^ k)) : Equiv.Perm (Fin (2 ^ k)) :=
  Function.Involutive.toPerm (m ^^^ ·) fun w => by ext; simp

lemma q9 {k : ℕ} (m w : Fin (2 ^ k)) : q5 m w = m ^^^ w := rfl

/-- Man `m` ranks woman `w` at `m xor w`, woman `w` ranks man `m` at `2^k - 1 - (m xor w)`. -/
def q6 (k : ℕ) : Profile (2 ^ k) := ⟨q5, fun w => (q5 w).trans Fin.revPerm⟩

lemma q7 {k : ℕ} (μ : Matching (2 ^ k)) :
    IsStable (q6 k) μ ↔ ∀ m w : Fin (2 ^ k), μ m ≠ w →
      m.val ^^^ w.val < m.val ^^^ (μ m).val →
        (μ.symm w).val ^^^ w.val < m.val ^^^ w.val → False := by
  refine forall₂_congr fun m w => ?_
  simp only [IsBlockingPair, q6, q9, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev, not_and]
  simp only [Fin.lt_def, Fin.xor_val_of_two_pow]
  rw [Nat.xor_comm w.val, Nat.xor_comm w.val]

section Split

variable {k : ℕ}

/-- Inside block `i` the xor shifts by `c`, across blocks it leaves the window `[c, c + 2^k)`. -/
def q8 (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))) (c : ℕ) : Prop :=
  (∀ i a b, (A (i, a)).val ^^^ (B (i, b)).val = (a.val ^^^ b.val) + c) ∧
  (∀ i a b, (A (i, a)).val ^^^ (B (!i, b)).val < c ∨
      c + 2 ^ k ≤ (A (i, a)).val ^^^ (B (!i, b)).val)

/-- The matching that uses `ν i` inside block `i`. -/
def q10 (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  A.symm.trans ((Equiv.prodCongrRight ν).trans B)

lemma q11 (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) (i : Bool) (a : Fin (2 ^ k)) :
    q10 A B ν (A (i, a)) = B (i, ν i a) := by
  simp [q10]

lemma q12 (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) (i : Bool) (b : Fin (2 ^ k)) :
    (q10 A B ν).symm (B (i, b)) = A (i, (ν i).symm b) := by
  simp [q10]

lemma q13 (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))) : Function.Injective (q10 A B) :=
  fun ν ν' he => funext fun i => Equiv.ext fun a => by
    simpa [q11] using Equiv.congr_fun he (A (i, a))

lemma q14 {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : q8 A B c) {ν : Bool → Equiv.Perm (Fin (2 ^ k))}
    (hν : ∀ i, IsStable (q6 k) (ν i)) : IsStable (q6 (k + 1)) (q10 A B ν) := by
  refine (q7 _).2 fun m w hne h1 h2 => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
  obtain ⟨⟨j, b⟩, rfl⟩ := B.surjective w
  rw [q11] at hne h1
  rw [q12] at h2
  by_cases hij : i = j
  · subst hij
    simp only [h.1] at h1 h2
    exact (q7 _).1 (hν i) a b (fun e => hne (by rw [e])) (by omega) (by omega)
  · obtain rfl := Bool.eq_not_of_ne (Ne.symm hij)
    simp only [h.1] at h1 h2
    have := h.2 i a b
    have := Nat.xor_lt_two_pow a.isLt (ν i a).isLt
    omega

lemma q15 {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : q8 A B c) {ν : Bool → Equiv.Perm (Fin (2 ^ k))}
    (hst : IsStable (q6 (k + 1)) (q10 A B ν)) (i : Bool) : IsStable (q6 k) (ν i) :=
  (q7 _).2 fun a b hne h1 h2 => (q7 _).1 hst (A (i, a)) (B (i, b)) (by simpa [q11])
    (by simp only [q11, h.1]; omega) (by simp only [q12, h.1]; omega)

lemma q16 {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : q8 A B c) (μ : Equiv.Perm (Fin (2 ^ (k + 1))))
    (hμ : ∀ m, c ≤ m.val ^^^ (μ m).val ∧ m.val ^^^ (μ m).val < c + 2 ^ k) :
    ∃ ν, μ = q10 A B ν := by
  have key : ∀ i a, ∃ b, μ (A (i, a)) = B (i, b) := fun i a => by
    obtain ⟨⟨j, b⟩, hjb⟩ := B.surjective (μ (A (i, a)))
    by_cases hij : i = j
    · subst hij
      exact ⟨b, hjb.symm⟩
    · obtain rfl := Bool.eq_not_of_ne (Ne.symm hij)
      have := hμ (A (i, a))
      rw [← hjb] at this
      have := h.2 i a b
      omega
  choose g hg using key
  have ginj : ∀ i, Function.Injective (g i) := fun i a a' he => by
    have : μ (A (i, a)) = μ (A (i, a')) := by rw [hg, hg, he]
    simpa using this
  refine ⟨fun i => Equiv.ofBijective (g i) (Finite.injective_iff_bijective.mp (ginj i)),
    Equiv.ext fun m => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
  simp [q11, hg]

end Split

/-! ## Counting -/

/-- Stable matchings of `q6 k` all of whose differences `m xor μ m` lie in `[c, c + n)`. -/
noncomputable def q17 (k c n : ℕ) : Finset (Equiv.Perm (Fin (2 ^ k))) := by
  classical
  exact Finset.univ.filter fun μ => IsStable (q6 k) μ ∧
    ∀ m : Fin (2 ^ k), c ≤ m.val ^^^ (μ m).val ∧ m.val ^^^ (μ m).val < c + n

lemma q18 {k c n : ℕ} {μ : Equiv.Perm (Fin (2 ^ k))} :
    μ ∈ q17 k c n ↔ IsStable (q6 k) μ ∧
      ∀ m : Fin (2 ^ k), c ≤ m.val ^^^ (μ m).val ∧ m.val ^^^ (μ m).val < c + n := by
  simp [q17]

lemma q19 {k c : ℕ} {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} (h : q8 A B c) (d n : ℕ)
    (hn : d + n ≤ 2 ^ k) : (q17 (k + 1) (d + c) n).card = (q17 k d n).card ^ 2 := by
  classical
  have himg : q17 (k + 1) (d + c) n =
      (Fintype.piFinset fun _ : Bool => q17 k d n).image (q10 A B) := by
    ext μ
    simp only [Finset.mem_image, Fintype.mem_piFinset, q18]
    constructor
    · rintro ⟨hst, hP⟩
      obtain ⟨ν, rfl⟩ := q16 h μ fun m => by have := hP m; omega
      refine ⟨ν, fun i => ⟨q15 h hst i, fun a => ?_⟩, rfl⟩
      have := hP (A (i, a))
      rw [q11, h.1] at this
      omega
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨q14 h fun i => (hν i).1, fun m => ?_⟩
      obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
      rw [q11, h.1]
      have := (hν i).2 a
      omega
  rw [himg, Finset.card_image_of_injective _ (q13 A B), Fintype.card_piFinset,
    Fintype.prod_bool, sq]

/-! ## The three concrete splits -/

def q20 (j : ℕ) : Bool × Fin (2 ^ j) ≃ Fin (2 ^ (j + 1)) :=
  (Equiv.boolProdEquivSum _).trans (finSumFinEquiv.trans (finCongr (Nat.two_pow_succ j).symm))

lemma q21 (j : ℕ) (i i' : Bool) (a b : Fin (2 ^ j)) :
    (q20 j (i, a)).val ^^^ (q20 j (i', b)).val = 2 ^ j * (i ^^ i').toNat + (a.val ^^^ b.val) := by
  have e : ∀ i a, (q20 j (i, a)).val = 2 ^ j * i.toNat + a.val := fun i a => by
    cases i <;> simp [q20, add_comm]
  rw [e, e, q3 a.isLt b.isLt]
  cases i <;> cases i' <;> rfl

def q23 {α β : Type} (e : Bool × α ≃ β) : Bool × α ≃ β :=
  (Equiv.boolNot.prodCongr (Equiv.refl _)).trans e

lemma q28 {α β : Type} (e : Bool × α ≃ β) (i : Bool) (a : α) : q23 e (i, a) = e (!i, a) := rfl

def q25 (k : ℕ) : Bool × Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (k + 1 + 1)) :=
  ((Equiv.refl _).prodCongr (q20 k).symm).trans <|
    (⟨fun p : Bool × Bool × Fin (2 ^ k) => (p.2.1, p.1 ^^ p.2.1, p.2.2),
      fun p => (p.2.1 ^^ p.1, p.1, p.2.2), fun p => by simp, fun p => by simp⟩ :
        Equiv.Perm _).trans <| ((Equiv.refl _).prodCongr (q20 k)).trans (q20 (k + 1))

lemma q26 (k : ℕ) (i t : Bool) (r : Fin (2 ^ k)) :
    q25 k (i, q20 k (t, r)) = q20 (k + 1) (t, q20 k (i ^^ t, r)) := by
  simp [q25]

lemma q22 (j : ℕ) : q8 (q20 j) (q20 j) 0 :=
  ⟨fun i a b => by simp [q21], fun i a b => by simp [q21]⟩

lemma q24 (j : ℕ) : q8 (q20 j) (q23 (q20 j)) (2 ^ j) := by
  refine ⟨fun i a b => ?_, fun i a b => ?_⟩ <;>
    have := Nat.xor_lt_two_pow a.isLt b.isLt <;>
    cases i <;> simp [q28, q21] <;> omega

lemma q30 (k : ℕ) : q8 (q25 k) (q23 (q25 k)) (2 ^ k) := by
  refine ⟨fun i a b => ?_, fun i a b => ?_⟩ <;>
    obtain ⟨⟨t, r⟩, rfl⟩ := (q20 k).surjective a <;>
    obtain ⟨⟨u, s⟩, rfl⟩ := (q20 k).surjective b <;>
    have := Nat.xor_lt_two_pow r.isLt s.isLt <;>
    cases i <;> cases t <;> cases u <;>
    simp [q28, q26, q21, pow_succ] <;> omega

/-! ## The recursion -/

/-- The number of stable matchings of the XOR profile of size `2^k`. -/
noncomputable def q38 (k : ℕ) : ℕ := (q17 k 0 (2 ^ k)).card

lemma q39 {k c n : ℕ} : q17 k c n ⊆ q17 k 0 (2 ^ k) := fun μ hμ =>
  q18.2 ⟨(q18.1 hμ).1, fun m => by simpa using Nat.xor_lt_two_pow m.isLt (μ m).isLt⟩

lemma q43 {k c n d m e l : ℕ}
    (h : ∀ x, c ≤ x ∧ x < c + n → d ≤ x ∧ x < d + m → e ≤ x ∧ x < e + l) :
    q17 k c n ∩ q17 k d m ⊆ q17 k e l := fun μ hμ => by
  rw [Finset.mem_inter, q18, q18] at hμ
  exact q18.2 ⟨hμ.1.1, fun i => h _ (hμ.1.2 i) (hμ.2.2 i)⟩

lemma q42 (k : ℕ) : 3 * q38 (k + 1) ^ 2 ≤ q38 (k + 2) + 2 * q38 k ^ 4 := by
  classical
  have := Nat.two_pow_pos k
  set F1 := q17 (k + 2) 0 (2 ^ (k + 1))
  set F2 := q17 (k + 2) (0 + 2 ^ (k + 1)) (2 ^ (k + 1))
  set F3 := q17 (k + 2) (0 + 2 ^ k) (2 ^ (k + 1))
  have c1 : F1.card = q38 (k + 1) ^ 2 := q19 (q22 (k + 1)) 0 _ (by omega)
  have c2 : F2.card = q38 (k + 1) ^ 2 := q19 (q24 (k + 1)) 0 _ (by omega)
  have c3 : F3.card = q38 (k + 1) ^ 2 := q19 (q30 k) 0 _ (by omega)
  have c13 : (F1 ∩ F3).card ≤ (q38 k ^ 2) ^ 2 :=
    (Finset.card_le_card (q43 fun x _ _ => by omega)).trans_eq <|
      (q19 (q22 (k + 1)) _ _ (by omega)).trans <|
        congrArg (· ^ 2) (q19 (q24 k) 0 (2 ^ k) (by omega))
  have c23 : (F2 ∩ F3).card ≤ (q38 k ^ 2) ^ 2 :=
    (Finset.card_le_card (q43 fun x _ _ => by omega)).trans_eq <|
      (q19 (q24 (k + 1)) _ _ (by omega)).trans <|
        congrArg (· ^ 2) (q19 (q22 k) 0 (2 ^ k) (by omega))
  have hd : Disjoint F1 F2 := by
    refine Finset.disjoint_left.2 fun μ h1 h2 => ?_
    have := (q18.1 h1).2 0
    have := (q18.1 h2).2 0
    omega
  have hU : (F1 ∪ F2 ∪ F3).card ≤ q38 (k + 2) :=
    Finset.card_le_card (Finset.union_subset (Finset.union_subset q39 q39) q39)
  have hIE := Finset.card_union_add_card_inter (F1 ∪ F2) F3
  rw [Finset.card_union_of_disjoint hd, Finset.union_inter_distrib_right] at hIE
  have := Finset.card_union_le (F1 ∩ F3) (F2 ∩ F3)
  linarith

/-! ## Comparison with the Irving–Leather recurrence -/

lemma q45 : ∀ k : ℕ, irvingLeatherCount k ≤ q38 k ∧
    irvingLeatherCount (k + 1) ≤ q38 (k + 1) ∧
    irvingLeatherCount (k + 1) * q38 k ^ 2 ≤ q38 (k + 1) * irvingLeatherCount k ^ 2
  | 0 => by
    have h0 : q38 0 = 1 := le_antisymm ((Finset.card_le_univ _).trans (by decide))
      (Finset.card_pos.2 ⟨1, q18.2 (by rw [q7]; decide)⟩)
    have h1 : 2 ≤ q38 1 := Finset.one_lt_card.2 ⟨1, q18.2 (by rw [q7]; decide),
      Equiv.swap 0 1, q18.2 (by rw [q7]; decide), by decide⟩
    rw [h0]
    exact ⟨le_rfl, h1, by simpa [irvingLeatherCount]⟩
  | k + 1 => by
    obtain ⟨-, h2, h3⟩ := q45 k
    have key : irvingLeatherCount (k + 2) * q38 (k + 1) ^ 2 ≤
        q38 (k + 2) * irvingLeatherCount (k + 1) ^ 2 := by
      change (3 * irvingLeatherCount (k + 1) ^ 2 - 2 * irvingLeatherCount k ^ 4) * _ ≤ _
      rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
      linarith [Nat.mul_le_mul_right (irvingLeatherCount (k + 1) ^ 2) (q42 k),
        Nat.pow_le_pow_left h3 2]
    refine ⟨h2, ?_, key⟩
    rcases Nat.eq_zero_or_pos (irvingLeatherCount (k + 1)) with h | h
    · simp [irvingLeatherCount, h]
    · exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)).trans key) (pow_pos h 2)

/-! ## The lower bound -/

lemma q46 (k : ℕ) : q38 k ≤ maxStableMatchings (2 ^ k) := by
  classical
  refine le_trans ?_ (Finset.le_sup (f := numStableMatchings) (Finset.mem_univ (q6 k)))
  rw [numStableMatchings, Fintype.card_subtype]
  exact Finset.card_le_card fun μ hμ => by simpa using (q18.1 hμ).1

end ILGH2

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_pow_two_R2.H1 :=
  fun k => (ILGH2.q45 k).1.trans (ILGH2.q46 k)
