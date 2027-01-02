import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1
import Mathlib.Tactic

-- Step IrvingLeather.irving_leather_pow_two.R1.H1: hypothesis H1 of reduction IrvingLeather.irving_leather_pow_two.R1
-- Credit: @tatashbar
-- Lower bound a_k <= M(2^k) via the XOR profile (man m ranks w at m xor w, woman w ranks m at
-- 2^k - 1 - (m xor w)). Three families of stable matchings, each a product of two copies of the
-- half-size XOR profile (split by the top bit, by the flipped top bit, and by top-xor-second bit),
-- give 3 s_{k+1}^2 <= s_{k+2} + 2 s_k^4 by inclusion-exclusion; a ratio induction then gives
-- a_k <= s_k.
-- The statement is the same as step H2 of the reduction R1 of the growth-rate problem, and the
-- Lean development below (namespace ILGH2) is the one written for that step by a parallel
-- lefttosolve session of the same owner (session 8). The third family and the ratio induction
-- come from this session (session 12).

open StableMarriage IrvingLeather

namespace ILGH2

/-- The XOR profile: man `m` ranks woman `w` at `m xor w`, woman `w` ranks man `m` at
`2^k - 1 - (m xor w)`. -/
def X (k : ℕ) : Profile (2 ^ k) where
  manRank := Equiv.xor
  womanRank w := (Equiv.xor w).trans Fin.revPerm

lemma isStable_X_iff {k : ℕ} (μ : Matching (2 ^ k)) :
    IsStable (X k) μ ↔ ∀ m w : Fin (2 ^ k), μ m ≠ w →
      m.val ^^^ w.val < m.val ^^^ (μ m).val →
        (μ.symm w).val ^^^ w.val < m.val ^^^ w.val → False := by
  simp only [IsStable, IsBlockingPair, X, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  simp [Fin.lt_def, Fin.xor_val_of_two_pow, Nat.xor_comm]

/-! ## Splitting by the top bit -/

def T (j : ℕ) : Bool × Fin (2 ^ j) ≃ Fin (2 ^ (j + 1)) :=
  (Equiv.boolProdEquivSum _).trans (finSumFinEquiv.trans (finCongr (Nat.two_pow_succ j).symm))

lemma T_xor {j : ℕ} (i i' : Bool) (a b : Fin (2 ^ j)) :
    (T j (i, a)).val ^^^ (T j (i', b)).val = 2 ^ j * (i ^^ i').toNat + (a.val ^^^ b.val) := by
  have h : ∀ i (a : Fin (2 ^ j)), (T j (i, a)).val = 2 ^ j * i.toNat + a := fun i a => by
    cases i <;> simp [T, add_comm]
  refine Nat.eq_of_testBit_eq fun t => ?_
  simp only [h, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ a.isLt,
    Nat.testBit_two_pow_mul_add _ b.isLt,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow a.isLt b.isLt)]
  split <;> cases i <;> cases i' <;> simp

/-! ## Splitting a market of size `2^(k+1)` into two copies of size `2^k` -/

section Split

variable {k : ℕ}

/-- Men are `fA (i, a)`, women are `fB (i, b)`; inside block `i` the xor shifts by `c`,
across blocks it leaves the window `[c, c + 2^k)`. -/
def SplitOK (fA fB : Bool × Fin (2 ^ k) → Fin (2 ^ (k + 1))) (c : ℕ) : Prop :=
  (∀ i a b, (fA (i, a)).val ^^^ (fB (i, b)).val = (a.val ^^^ b.val) + c) ∧
  (∀ i a b, (fA (i, a)).val ^^^ (fB (!i, b)).val < c ∨
      c + 2 ^ k ≤ (fA (i, a)).val ^^^ (fB (!i, b)).val)

lemma SplitOK.symm {fA fB : Bool × Fin (2 ^ k) → Fin (2 ^ (k + 1))} {c : ℕ}
    (h : SplitOK fA fB c) : SplitOK fB fA c :=
  ⟨fun i a b => by rw [Nat.xor_comm, h.1, Nat.xor_comm],
    fun i a b => by simpa [Nat.xor_comm] using h.2 (!i) b a⟩

lemma SplitOK.bij {fA fB : Bool × Fin (2 ^ k) → Fin (2 ^ (k + 1))} {c : ℕ}
    (h : SplitOK fA fB c) : Function.Bijective fA := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [pow_succ']⟩
  rintro ⟨i, a⟩ ⟨i', a'⟩ he
  have h1 := h.1 i' a' a'
  rw [← he, Nat.xor_self, zero_add] at h1
  rcases Bool.eq_or_eq_not i' i with rfl | rfl
  · rw [h.1, Nat.add_eq_right, xor_eq_zero_iff, Fin.val_inj] at h1
    rw [h1]
  · have := h.2 i a a'
    have := Nat.two_pow_pos k
    omega

/-- The matching that uses `ν i` inside block `i`. -/
def prodM (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  (A.symm.trans (Equiv.prodCongrRight ν)).trans B

lemma prodM_apply (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) (i : Bool) (a : Fin (2 ^ k)) :
    prodM A B ν (A (i, a)) = B (i, ν i a) := by
  simp [prodM]

lemma prodM_symm_apply (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)))
    (ν : Bool → Equiv.Perm (Fin (2 ^ k))) (i : Bool) (b : Fin (2 ^ k)) :
    (prodM A B ν).symm (B (i, b)) = A (i, (ν i).symm b) := by
  rw [Equiv.symm_apply_eq, prodM_apply, Equiv.apply_symm_apply]

lemma stable_prodM {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : SplitOK A B c) {ν : Bool → Equiv.Perm (Fin (2 ^ k))}
    (hν : ∀ i, IsStable (X k) (ν i)) : IsStable (X (k + 1)) (prodM A B ν) := by
  rw [isStable_X_iff]
  intro m w hne h1 h2
  obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
  obtain ⟨⟨j, b⟩, rfl⟩ := B.surjective w
  rw [prodM_apply] at hne h1
  rw [h.1] at h1
  rw [prodM_symm_apply, h.1] at h2
  have := Nat.xor_lt_two_pow a.isLt (ν i a).isLt
  rcases Bool.eq_or_eq_not j i with rfl | rfl
  · rw [h.1] at h1 h2
    exact (isStable_X_iff _).1 (hν _) a b (fun hh => hne (by rw [hh])) (by omega) (by omega)
  · have := h.2 i a b
    omega

lemma stable_of_prodM {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : SplitOK A B c) {ν : Bool → Equiv.Perm (Fin (2 ^ k))}
    (hst : IsStable (X (k + 1)) (prodM A B ν)) (i : Bool) : IsStable (X k) (ν i) := by
  rw [isStable_X_iff]
  intro a b hne h1 h2
  refine (isStable_X_iff _).1 hst (A (i, a)) (B (i, b)) ?_ ?_ ?_ <;>
    simp [prodM_apply, prodM_symm_apply, h.1, hne, h1, h2]

lemma exists_prodM {A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))} {c : ℕ}
    (h : SplitOK A B c) (μ : Equiv.Perm (Fin (2 ^ (k + 1))))
    (hμ : ∀ m, c ≤ m.val ^^^ (μ m).val ∧ m.val ^^^ (μ m).val < c + 2 ^ k) :
    ∃ ν, μ = prodM A B ν := by
  have key : ∀ i a, ∃ b, μ (A (i, a)) = B (i, b) := by
    intro i a
    obtain ⟨⟨j, b⟩, hb⟩ := B.surjective (μ (A (i, a)))
    rcases Bool.eq_or_eq_not j i with rfl | rfl
    · exact ⟨b, hb.symm⟩
    · have := hμ (A (i, a))
      rw [← hb] at this
      have := h.2 i a b
      omega
  choose g hg using key
  have ginj : ∀ i, Function.Injective (g i) := fun i a a' he =>
    (Prod.mk.inj (A.injective (μ.injective (by rw [hg, hg, he])))).2
  refine ⟨fun i => .ofBijective _ (Finite.injective_iff_bijective.1 (ginj i)),
    Equiv.ext fun m => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
  simp [prodM_apply, hg]

end Split

/-! ## Counting -/

open Classical in
/-- Stable matchings of `X k` all of whose differences `m xor μ m` satisfy `P`. -/
noncomputable def St (k : ℕ) (P : ℕ → Prop) : Finset (Equiv.Perm (Fin (2 ^ k))) :=
  Finset.univ.filter fun μ => IsStable (X k) μ ∧ ∀ m : Fin (2 ^ k), P (m.val ^^^ (μ m).val)

lemma mem_St {k : ℕ} {P : ℕ → Prop} {μ : Equiv.Perm (Fin (2 ^ k))} :
    μ ∈ St k P ↔ IsStable (X k) μ ∧ ∀ m : Fin (2 ^ k), P (m.val ^^^ (μ m).val) := by
  simp [St]

lemma card_St_split {k c : ℕ} {fA fB : Bool × Fin (2 ^ k) → Fin (2 ^ (k + 1))}
    (h : SplitOK fA fB c) (J : ℕ → Prop) (hJ : ∀ x, J x → x < 2 ^ k) :
    (St (k + 1) fun x => c ≤ x ∧ J (x - c)).card = (St k J).card ^ 2 := by
  classical
  obtain ⟨A, rfl⟩ : ∃ A : Bool × Fin (2 ^ k) ≃ _, ⇑A = fA := ⟨.ofBijective _ h.bij, rfl⟩
  obtain ⟨B, rfl⟩ : ∃ B : Bool × Fin (2 ^ k) ≃ _, ⇑B = fB := ⟨.ofBijective _ h.symm.bij, rfl⟩
  have himg : (St (k + 1) fun x => c ≤ x ∧ J (x - c)) =
      (Fintype.piFinset fun _ => St k J).image (prodM A B) := by
    ext μ
    simp only [Finset.mem_image, Fintype.mem_piFinset, mem_St]
    constructor
    · rintro ⟨hst, hP⟩
      obtain ⟨ν, rfl⟩ := exists_prodM h μ fun m => by
        have := hJ _ (hP m).2
        have := (hP m).1
        omega
      refine ⟨ν, fun i => ⟨stable_of_prodM h hst i, fun a => ?_⟩, rfl⟩
      simpa [prodM_apply, h.1] using (hP (A (i, a))).2
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨stable_prodM h fun i => (hν i).1, fun m => ?_⟩
      obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
      simpa [prodM_apply, h.1] using (hν i).2 a
  rw [himg, Finset.card_image_of_injective, Fintype.card_piFinset, Fintype.prod_bool, sq]
  exact fun ν ν' he => funext fun i => Equiv.ext fun a => by
    simpa [prodM_apply] using congr($he (A (i, a)))

/-! ## The three concrete splits -/

lemma split1 (j : ℕ) : SplitOK (T j) (T j) 0 :=
  ⟨fun i a b => by simp [T_xor], fun i a b => .inr (by simp [T_xor])⟩

lemma split2 (j : ℕ) : SplitOK (T j) (fun p => T j (!p.1, p.2)) (2 ^ j) :=
  ⟨fun i a b => by simp [T_xor, add_comm],
    fun i a b => .inl (by simp [T_xor, Nat.xor_lt_two_pow a.isLt b.isLt])⟩

def f3 (k : ℕ) (p : Bool × Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1 + 1)) :=
  let q := (T k).symm p.2
  T (k + 1) (q.1, T k (q.1 ^^ p.1, q.2))

lemma split3 (k : ℕ) : SplitOK (f3 k) (fun p => f3 k (!p.1, p.2)) (2 ^ k) := by
  refine ⟨fun i a b => ?_, fun i a b => ?_⟩
  all_goals
    obtain ⟨⟨t, x⟩, rfl⟩ := (T k).surjective a
    obtain ⟨⟨u, y⟩, rfl⟩ := (T k).surjective b
    have := Nat.xor_lt_two_pow x.isLt y.isLt
    simp only [f3, Equiv.symm_apply_apply, T_xor]
    cases t <;> cases u <;> cases i <;> simp [pow_succ] <;> omega

/-! ## The recursion -/

/-- The number of stable matchings of the XOR profile of size `2^k`. -/
noncomputable def s (k : ℕ) : ℕ := (St k (fun x => x < 2 ^ k)).card

lemma St_sub_all {k : ℕ} (P : ℕ → Prop) : St k P ⊆ St k (fun x => x < 2 ^ k) := fun μ hμ =>
  mem_St.2 ⟨(mem_St.1 hμ).1, fun m => Nat.xor_lt_two_pow m.isLt (μ m).isLt⟩

lemma inter_sub {k : ℕ} {P Q R : ℕ → Prop} (h : ∀ x, P x → Q x → R x) :
    St k P ∩ St k Q ⊆ St k R := fun μ hμ => by
  simp only [Finset.mem_inter, mem_St] at hμ ⊢
  exact ⟨hμ.1.1, fun m => h _ (hμ.1.2 m) (hμ.2.2 m)⟩

lemma card_two (k : ℕ) : (St (k + 1) (fun x => 0 ≤ x ∧ x - 0 < 2 ^ k) ∪
    St (k + 1) (fun x => 2 ^ k ≤ x ∧ x - 2 ^ k < 2 ^ k)).card = 2 * s k ^ 2 := by
  rw [Finset.card_union_of_disjoint, two_mul]
  · exact congrArg₂ (· + ·) (card_St_split (split1 k) _ fun _ => id)
      (card_St_split (split2 k) _ fun _ => id)
  · refine Finset.disjoint_left.2 fun μ h1 h2 => ?_
    have := (mem_St.1 h1).2 0
    have := (mem_St.1 h2).2 0
    omega

lemma s_rec (k : ℕ) : 3 * s (k + 1) ^ 2 ≤ s (k + 2) + 2 * s k ^ 4 := by
  classical
  have hp := pow_succ' 2 k
  set F1 := St (k + 2) (fun x => 0 ≤ x ∧ x - 0 < 2 ^ (k + 1))
  set F2 := St (k + 2) (fun x => 2 ^ (k + 1) ≤ x ∧ x - 2 ^ (k + 1) < 2 ^ (k + 1))
  set F3 := St (k + 2) (fun x => 2 ^ k ≤ x ∧ x - 2 ^ k < 2 ^ (k + 1))
  have h12 : (F1 ∪ F2).card = 2 * s (k + 1) ^ 2 := card_two (k + 1)
  have c3 : F3.card = s (k + 1) ^ 2 := card_St_split (split3 k) _ fun _ => id
  have c13 := (card_St_split (split1 (k + 1)) (fun x => 2 ^ k ≤ x ∧ x - 2 ^ k < 2 ^ k)
    fun x h => by omega).trans (congrArg (· ^ 2) (card_St_split (split2 k) _ fun _ => id))
  have c23 := (card_St_split (split2 (k + 1)) (fun x => 0 ≤ x ∧ x - 0 < 2 ^ k)
    fun x h => by omega).trans (congrArg (· ^ 2) (card_St_split (split1 k) _ fun _ => id))
  have h13 : (F1 ∩ F3).card ≤ (s k ^ 2) ^ 2 :=
    (Finset.card_le_card (inter_sub fun x _ _ => by omega)).trans_eq c13
  have h23 : (F2 ∩ F3).card ≤ (s k ^ 2) ^ 2 :=
    (Finset.card_le_card (inter_sub fun x _ _ => by omega)).trans_eq c23
  have hU : (F1 ∪ F2 ∪ F3).card ≤ s (k + 2) := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (St_sub_all _) (St_sub_all _)) (St_sub_all _))
  have hIE := Finset.card_union_add_card_inter (F1 ∪ F2) F3
  rw [Finset.union_inter_distrib_right] at hIE
  have := Finset.card_union_le (F1 ∩ F3) (F2 ∩ F3)
  unfold s at *
  linarith

/-! ## Comparison with the Irving–Leather recurrence -/

lemma il_bounds (k : ℕ) :
    1 ≤ irvingLeatherCount k ∧ 2 * irvingLeatherCount k ^ 2 ≤ irvingLeatherCount (k + 1) := by
  induction k with
  | zero => simp [irvingLeatherCount]
  | succ k ih =>
    have := Nat.mul_le_mul ih.2 ih.2
    refine ⟨by nlinarith [ih.1], ?_⟩
    rw [irvingLeatherCount]
    exact Nat.le_sub_of_add_le (by nlinarith)

lemma main_ineq : ∀ k : ℕ, irvingLeatherCount k ≤ s k ∧
    irvingLeatherCount (k + 1) ≤ s (k + 1) ∧
    irvingLeatherCount (k + 1) * s k ^ 2 ≤ s (k + 1) * irvingLeatherCount k ^ 2
  | 0 => by
    have h0 : 1 ≤ s 0 := Finset.card_pos.2 ⟨1, mem_St.2 ⟨(isStable_X_iff _).2 fun m w h =>
      absurd (Subsingleton.elim (α := Fin 1) _ _) h,
      fun m => Nat.xor_lt_two_pow m.isLt (Fin.isLt _)⟩⟩
    have h1 : 2 * s 0 ^ 2 ≤ s 1 := card_two 0 ▸ Finset.card_le_card
      (Finset.union_subset (St_sub_all _) (St_sub_all _))
    have := Nat.one_le_pow 2 _ h0
    exact ⟨h0, show 2 ≤ s 1 by omega, show 2 * s 0 ^ 2 ≤ s 1 * 1 by omega⟩
  | k + 1 => by
    obtain ⟨-, h2, h3⟩ := main_ineq k
    have hb := il_bounds k
    have hC : irvingLeatherCount (k + 2) + 2 * irvingLeatherCount k ^ 4 =
        3 * irvingLeatherCount (k + 1) ^ 2 :=
      Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul hb.2 hb.2])
    have key : irvingLeatherCount (k + 2) * s (k + 1) ^ 2 ≤
        s (k + 2) * irvingLeatherCount (k + 1) ^ 2 := by
      linarith [congrArg (· * s (k + 1) ^ 2) hC,
        Nat.mul_le_mul_right (irvingLeatherCount (k + 1) ^ 2) (s_rec k), Nat.pow_le_pow_left h3 2]
    exact ⟨h2, Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)).trans
      key) (Nat.pow_pos (il_bounds (k + 1)).1), key⟩

/-! ## The lower bound -/

lemma s_le_max (k : ℕ) : s k ≤ maxStableMatchings (2 ^ k) := by
  classical
  refine le_trans ?_ (OMA.R_IrvingLeather_irving_leather_pow_two_R1.le_max (X k))
  unfold s numStableMatchings
  rw [Fintype.card_subtype]
  exact Finset.card_le_card fun μ hμ => by simpa using (mem_St.1 hμ).1

end ILGH2

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_pow_two_R1.H1 :=
  fun k => (ILGH2.main_ineq k).1.trans (ILGH2.s_le_max k)
