import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1
import Mathlib.Tactic

-- Step IrvingLeather.irving_leather_growth_rate.R1.H2: hypothesis H2 of reduction IrvingLeather.irving_leather_growth_rate.R1
-- Credit: @tatashbar
-- Lower bound a_k <= M(2^k) via the XOR profile (man m ranks w at m xor w, woman w ranks m at
-- 2^k - 1 - (m xor w)). Three families of stable matchings, each a product of two copies of the
-- half-size XOR profile (split by the top bit, by the flipped top bit, and by top-xor-second bit),
-- give 3 s_{k+1}^2 <= s_{k+2} + 2 s_k^4 by inclusion-exclusion; a ratio induction then gives
-- a_k <= s_k. The third family was identified by a parallel session (lefttosolve session 12).

namespace ILGH2

open StableMarriage IrvingLeather OMA.R_IrvingLeather_irving_leather_growth_rate_R1

/-- Translation by `m` in the group `(Fin (2^k), xor)`. -/
def xperm {k : ℕ} (m : Fin (2 ^ k)) : Equiv.Perm (Fin (2 ^ k)) :=
  Function.Involutive.toPerm (m ^^^ ·) fun w => by ext; simp

/-- The XOR profile. -/
def X (k : ℕ) : Profile (2 ^ k) := ⟨xperm, fun w => (xperm w).trans Fin.revPerm⟩

lemma isStable_X_iff {k : ℕ} (μ : Matching (2 ^ k)) :
    IsStable (X k) μ ↔ ∀ m w : Fin (2 ^ k), μ m ≠ w →
      m.val ^^^ w.val < m.val ^^^ (μ m).val →
        (μ.symm w).val ^^^ w.val < m.val ^^^ w.val → False := by
  simp only [IsStable, IsBlockingPair, X, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  simp [xperm, Function.Involutive.toPerm, Fin.lt_def, -Fin.val_fin_lt, Nat.xor_comm]

/-- Stable matchings of `X k` all of whose differences `m xor μ m` satisfy `P`. -/
def St (k : ℕ) (P : ℕ → Prop) : Set (Equiv.Perm (Fin (2 ^ k))) :=
  {μ | IsStable (X k) μ ∧ ∀ m, P (m.val ^^^ (μ m).val)}

/-- Men are `A (i, a)`, women are `B (i, b)`; inside block `i` the xor shifts by `c`. -/
lemma card_split {k : ℕ} (A B : Bool × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))) (c : ℕ)
    (h : ∀ i a b, (A (i, a)).val ^^^ (B (i, b)).val = (a.val ^^^ b.val) + c) (J : ℕ → Prop) :
    (St (k + 1) fun x => c ≤ x ∧ x < c + 2 ^ k ∧ J (x - c)).ncard = (St k J).ncard ^ 2 := by
  let P (ν : Bool → Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
    A.symm.trans ((Equiv.prodCongrRight ν).trans B)
  have e1 : ∀ ν i a, P ν (A (i, a)) = B (i, ν i a) := by simp [P]
  have e2 : ∀ ν i b, (P ν).symm (B (i, b)) = A (i, (ν i).symm b) := fun ν i b => by
    rw [Equiv.symm_apply_eq, e1, Equiv.apply_symm_apply]
  have hb : ∀ a b : Fin (2 ^ k), a.val ^^^ b.val < 2 ^ k :=
    fun a b => Nat.xor_lt_two_pow a.isLt b.isLt
  have key : ∀ i a w, c ≤ (A (i, a)).val ^^^ w.val → (A (i, a)).val ^^^ w.val < c + 2 ^ k →
      ∃ b, w = B (i, b) := fun i a w h1 h2 => by
    refine ⟨⟨a.val ^^^ (((A (i, a)).val ^^^ w.val) - c), Nat.xor_lt_two_pow a.isLt (by omega)⟩,
      Fin.ext (Nat.xor_right_injective (x := (A (i, a)).val) ?_)⟩
    simp only [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    omega
  have st : ∀ ν, IsStable (X (k + 1)) (P ν) ↔ ∀ i, IsStable (X k) (ν i) := fun ν => by
    simp only [isStable_X_iff]
    refine ⟨fun hs i a b hne h1 h2 => hs (A (i, a)) (B (i, b)) (by simpa [e1]) (by simpa [e1, h])
      (by simpa [e2, h]), fun hs m w hne h1 h2 => ?_⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
    obtain ⟨⟨j, b⟩, rfl⟩ := B.surjective w
    rw [e1] at h1 hne
    rw [h i] at h1
    rw [e2, h j] at h2
    have := hb a (ν i a)
    obtain ⟨b', hb'⟩ := key i a (B (j, b)) (by omega) (by omega)
    cases B.injective hb'
    rw [h] at h1 h2
    exact hs _ a _ (fun e => hne (by rw [e])) (by omega) (by omega)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_eq_of_bijective (α := Bool → St k J) (fun ν => ⟨P fun i => ν i,
    (st _).2 fun i => (ν i).2.1, fun m => ?_⟩) ⟨fun ν ν' he => ?_, fun ⟨μ, hs, hμ⟩ => ?_⟩).symm.trans
    (by simp [Nat.card_fun])
  swap
  · obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
    have := hb a ((ν i).1 a)
    rw [e1, h, Nat.add_sub_cancel]
    exact ⟨by omega, by omega, (ν i).2.2 a⟩
  · exact funext fun i => Subtype.ext <| Equiv.ext fun a => by
      simpa [e1] using Equiv.congr_fun (congrArg Subtype.val he) (A (i, a))
  · choose g hg using fun i a => key i a (μ (A (i, a))) (hμ _).1 (hμ _).2.1
    let ν i : Equiv.Perm (Fin (2 ^ k)) := Equiv.ofBijective (g i) <|
      Finite.injective_iff_bijective.1 fun a a' he =>
        congrArg Prod.snd <| A.injective <| μ.injective <| (hg i a).trans (he ▸ (hg i a').symm)
    have : P ν = μ := Equiv.ext fun m => by
      obtain ⟨⟨i, a⟩, rfl⟩ := A.surjective m
      rw [e1, hg]; rfl
    exact ⟨fun i => ⟨ν i, (st _).1 (this ▸ hs) i,
      fun a => by simpa [ν, hg, h] using (hμ (A (i, a))).2.2⟩, Subtype.ext this⟩

-- The three splits

def E (j : ℕ) : Bool × Fin (2 ^ j) ≃ Fin (2 ^ (j + 1)) :=
  (Equiv.boolProdEquivSum _).trans (finSumFinEquiv.trans (finCongr (Nat.two_pow_succ j).symm))

lemma E_val (j i) (a : Fin (2 ^ j)) : (E j (i, a)).val = 2 ^ j * i.toNat + a.val := by
  cases i <;> simp [E, add_comm]

lemma E_xor (j i i') (a b : Fin (2 ^ j)) : (E j (i, a)).val ^^^ (E j (i', b)).val =
    2 ^ j * (i.toNat ^^^ i'.toNat) + (a.val ^^^ b.val) := by
  refine Nat.eq_of_testBit_eq fun n => ?_
  simp only [E_val, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ a.isLt,
    Nat.testBit_two_pow_mul_add _ b.isLt,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow a.isLt b.isLt)]
  split <;> simp

def M (j : ℕ) := (Equiv.boolNot.prodCongr (.refl _)).trans (E j)

def A3 (k : ℕ) := (Equiv.prodCongrLeft fun a : Fin (2 ^ (k + 1)) =>
  bif ((E k).symm a).1 then Equiv.boolNot else .refl _).trans (E (k + 1))

def C1 (k : ℕ) := card_split (E k) (E k) 0 fun i a b => by simp [E_xor]

def C2 (k : ℕ) := card_split (E k) (M k) (2 ^ k) fun i a b => by
  cases i <;> simp [M, E_xor, Equiv.boolNot, add_comm]

def C3 (k : ℕ) := card_split (A3 k) ((Equiv.boolNot.prodCongr ((E k).symm.trans (M k))).trans (A3 k))
    (2 ^ k) fun i a b => by
  obtain ⟨⟨t, r⟩, rfl⟩ := (E k).surjective a
  obtain ⟨⟨u, v⟩, rfl⟩ := (E k).surjective b
  have h : ∀ i t r, A3 k (i, E k (t, r)) = E (k + 1) (i ^^ t, E k (t, r)) := fun i t r => by
    cases t <;> simp [A3, Equiv.boolNot]
  simp [M, Equiv.boolNot]
  rw [h, h, E_xor, E_xor, E_xor]
  cases i <;> cases t <;> cases u <;> simp [pow_succ] <;> ring

-- Counting

/-- The number of stable matchings of the XOR profile of size `2^k`. -/
noncomputable def s (k : ℕ) : ℕ := (St k fun _ => True).ncard

def F (k c : ℕ) := St (k + 1) fun x => c ≤ x ∧ x < c + 2 ^ k ∧ True

lemma incl (k c : ℕ) : F k c ⊆ St (k + 1) fun _ => True := fun _ h => ⟨h.1, fun _ => trivial⟩

lemma two_F (k : ℕ) : (F k 0 ∪ F k (2 ^ k)).ncard = s k ^ 2 + s k ^ 2 := by
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun μ h h' => by
    have := (h.2 0).2.1; have := (h'.2 0).1; omega)]
  exact congrArg₂ (· + ·) (C1 k fun _ => True) (C2 k fun _ => True)

lemma s_rec (k : ℕ) : 3 * s (k + 1) ^ 2 ≤ s (k + 2) + 2 * s k ^ 4 := by
  let f := F (k + 1)
  have c3 : (f (2 ^ k)).ncard = s (k + 1) ^ 2 := C3 k fun _ => True
  have h13 : (f 0 ∩ f (2 ^ k)).ncard ≤ (s k ^ 2) ^ 2 := by
    rw [s, ← C2 k fun _ => True, ← C1 (k + 1)]
    refine Set.ncard_le_ncard fun μ h => ⟨h.1.1, fun m => ?_⟩
    have := h.1.2 m; have := h.2.2 m; simp at *; omega
  have h23 : (f (2 ^ (k + 1)) ∩ f (2 ^ k)).ncard ≤ (s k ^ 2) ^ 2 := by
    rw [s, ← C1 k fun _ => True, ← C2 (k + 1)]
    refine Set.ncard_le_ncard fun μ h => ⟨h.1.1, fun m => ?_⟩
    have := h.1.2 m; have := h.2.2 m; simp at *; omega
  have hU : (f 0 ∪ f (2 ^ (k + 1)) ∪ f (2 ^ k)).ncard ≤ s (k + 2) :=
    Set.ncard_le_ncard (Set.union_subset (Set.union_subset (incl _ _) (incl _ _)) (incl _ _))
  have hI := Set.ncard_union_add_ncard_inter (f 0 ∪ f (2 ^ (k + 1))) (f (2 ^ k))
  rw [two_F, Set.union_inter_distrib_right] at hI
  have := Set.ncard_union_le (f 0 ∩ f (2 ^ k)) (f (2 ^ (k + 1)) ∩ f (2 ^ k))
  linarith

lemma main_ineq (k : ℕ) : irvingLeatherCount k ≤ s k ∧
    irvingLeatherCount (k + 1) * s k ^ 2 ≤ s (k + 1) * irvingLeatherCount k ^ 2 := by
  induction k with
  | zero =>
    refine ⟨(Set.ncard_pos (Set.toFinite _)).2
      ⟨1, fun _ _ h => h.1 (Subsingleton.elim (α := Fin 1) _ _), fun _ => trivial⟩, ?_⟩
    have : 2 * s 0 ^ 2 ≤ s 1 := by
      rw [two_mul, ← two_F]
      exact Set.ncard_le_ncard (Set.union_subset (incl _ _) (incl _ _))
    simpa [irvingLeatherCount] using this
  | succ k ih =>
    obtain ⟨h1, h3⟩ := ih
    have h2 : irvingLeatherCount (k + 1) ≤ s (k + 1) :=
      Nat.le_of_mul_le_mul_right (h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)))
        (pow_pos ((il_bounds k).1.trans h1) 2)
    refine ⟨h2, ?_⟩
    rw [il_succ_succ, Nat.sub_mul, Nat.sub_le_iff_le_add]
    nlinarith [Nat.mul_le_mul h3 h3, Nat.mul_le_mul_right (irvingLeatherCount (k + 1) ^ 2) (s_rec k)]

theorem il_lower (k : ℕ) : irvingLeatherCount k ≤ maxStableMatchings (2 ^ k) := by
  classical
  refine (main_ineq k).1.trans
    (le_trans ?_ (Finset.le_sup (f := numStableMatchings) (Finset.mem_univ (X k))))
  rw [numStableMatchings, ← Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard (t := {μ | IsStable (X k) μ}) fun _ h => h.1).trans_eq
    (Nat.card_coe_set_eq _).symm

end ILGH2

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R1.H2 :=
  ILGH2.il_lower
