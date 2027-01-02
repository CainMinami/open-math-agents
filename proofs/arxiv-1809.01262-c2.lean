import OMAStatements.S_arxiv_1809_01262_c2
import Mathlib

/-!
Proof of arxiv-1809.01262-c2. Source of the mathematical statement: C. Lecouvey, C. Lenart, Atomic decomposition of
characters and crystals, Remark 2.5 (3) and Example 2.6, https://arxiv.org/abs/1809.01262

The argument is a direct verification from the definitions. The Weyl group is enumerated as a product of lists of
coset representatives along a chain of parabolic subgroups (192 elements in type D_4, 1920 in type D_5), the Kostant
partition function at t = 1 is a recursive count of vector partitions, the set of dominant weights below the highest
weight is listed, and the resulting finite sums are evaluated in the kernel. The coefficient at the second fundamental
weight of D_4 is obtained from the five relevant multiplicities 31, 24, 18, 18, 13 as 31 - 24 - 18 - 18 + 2 * 13 = -3.
-/

open OMA.S_arxiv_1809_01262_c2 Matrix Polynomial

namespace P1809

/-! ### Counting vector partitions -/

def toN {n : ℕ} (l : List ℕ) (i : Fin n) : ℕ := l.getD i 0

def Sol {n : ℕ} (R : List (List ℕ)) (b : Fin n → ℕ) : Set (Fin R.length → ℕ) :=
  {c | ∑ j, c j • (toN (R.get j) : Fin n → ℕ) = b}

def forceN {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceN_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceN x k = k x := by cases x <;> rfl

def subL : List ℕ → List ℕ → Option (List ℕ)
  | [], _ => some []
  | x :: xs, [] => some (x :: xs)
  | x :: xs, y :: ys =>
    match Nat.ble y x with
    | true => match subL xs ys with
      | none => none
      | some l => forceN (x - y) fun z => some (z :: l)
    | false => none

theorem subL_some : ∀ (b r b' : List ℕ), r.length = b.length → subL b r = some b' →
    b'.length = b.length ∧ ∀ i : ℕ, b.getD i 0 = b'.getD i 0 + r.getD i 0
  | [], r, b', h, h' => by
      have : r = [] := List.length_eq_zero_iff.1 (by simpa using h)
      subst this
      simp [subL] at h'
      subst h'
      simp
  | x :: xs, [], b', h, h' => by simp at h
  | x :: xs, y :: ys, b', h, h' => by
      rw [subL] at h'
      split at h'
      · rename_i hyx
        rw [Nat.ble_eq] at hyx
        split at h'
        · simp at h'
        · rename_i l hl
          rw [forceN_eq] at h'
          have := subL_some xs ys l (by simpa using h) hl
          simp only [Option.some.injEq] at h'
          subst h'
          refine ⟨by simp [this.1], ?_⟩
          intro i
          cases i with
          | zero => simp; omega
          | succ i => simpa using this.2 i
      · simp at h'

theorem subL_none : ∀ (b r : List ℕ), r.length = b.length → subL b r = none →
    ∃ i : ℕ, i < b.length ∧ b.getD i 0 < r.getD i 0
  | [], r, h, h' => by simp [subL] at h'
  | x :: xs, [], h, h' => by simp at h
  | x :: xs, y :: ys, h, h' => by
      rw [subL] at h'
      split at h'
      · split at h'
        · rename_i hl
          obtain ⟨i, hi, hi'⟩ := subL_none xs ys (by simpa using h) hl
          exact ⟨i + 1, by simpa using hi, by simpa using hi'⟩
        · rw [forceN_eq] at h'
          simp at h'
      · rename_i hyx
        refine ⟨0, by simp, ?_⟩
        have : ¬ y ≤ x := by
          intro hh
          rw [← Nat.ble_eq] at hh
          rw [hh] at hyx
          exact absurd hyx (by simp)
        simp
        omega

def loop (f : List ℕ → ℕ) (r : List ℕ) : ℕ → List ℕ → ℕ
  | 0, b => f b
  | k + 1, b => f b + (match subL b r with
    | none => 0
    | some b' => loop f r k b')

def cnt : List (List ℕ) → List ℕ → ℕ
  | [], _ => 1
  | r :: rs, b => loop (cnt rs) r 6 b

theorem sol_cons {n : ℕ} (r : List ℕ) (R : List (List ℕ)) (b : Fin n → ℕ) (c : Fin (r :: R).length → ℕ) :
    c ∈ Sol (r :: R) b ↔
      (c 0) • (toN r : Fin n → ℕ) + ∑ j : Fin R.length, c j.succ • (toN (R.get j) : Fin n → ℕ) = b := by
  unfold Sol
  simp only [Set.mem_ofPred_eq]
  rw [show (∑ j, c j • (toN ((r :: R).get j) : Fin n → ℕ)) =
    (c 0) • (toN r : Fin n → ℕ) + ∑ j : Fin R.length, c j.succ • (toN (R.get j) : Fin n → ℕ) from
    Fin.sum_univ_succ (n := R.length) (fun j => c j • (toN ((r :: R).get j) : Fin n → ℕ))]

theorem sol_zero_part {n : ℕ} (r : List ℕ) (R : List (List ℕ)) (b : Fin n → ℕ) :
    {c | c ∈ Sol (r :: R) b ∧ c 0 = 0} =
      (fun c : Fin R.length → ℕ => (Fin.cons 0 c : Fin (R.length + 1) → ℕ)) '' Sol R b := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  rw [sol_cons]
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun j => c j.succ, ?_, ?_⟩
    · rw [h0, zero_smul, zero_add] at h
      exact h
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using h0.symm
      · simp
  · rintro ⟨c', h, rfl⟩
    refine ⟨?_, by simp⟩
    have h' : ∑ j : Fin R.length, c' j • (toN (R.get j) : Fin n → ℕ) = b := h
    have : ((Fin.cons 0 c' : Fin (R.length + 1) → ℕ) 0) = 0 := by simp
    rw [this, zero_smul, zero_add]
    simpa using h'

theorem sol_succ_part {n : ℕ} (r : List ℕ) (R : List (List ℕ)) (b b' : Fin n → ℕ)
    (hb : b = b' + toN r) :
    {c | c ∈ Sol (r :: R) b ∧ c 0 ≠ 0} =
      (fun c : Fin (R.length + 1) → ℕ => c + Pi.single 0 1) '' Sol (r :: R) b' := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun j => c j - (Pi.single 0 1 : Fin (R.length + 1) → ℕ) j, ?_, ?_⟩
    · rw [sol_cons] at h ⊢
      have e1 : ∀ j : Fin R.length, c j.succ - (Pi.single 0 1 : Fin (R.length + 1) → ℕ) j.succ = c j.succ := by
        intro j
        simp [Pi.single_apply]
      have e2 : c 0 - (Pi.single 0 1 : Fin (R.length + 1) → ℕ) 0 = c 0 - 1 := by simp
      simp only [e1]
      erw [e2]
      have e3 : c 0 = (c 0 - 1) + 1 := by omega
      rw [e3, add_smul, one_smul, hb] at h
      have h2 := add_right_cancel (a := (c 0 - 1) • (toN r : Fin n → ℕ) + ∑ j : Fin R.length, c j.succ • (toN (R.get j) : Fin n → ℕ)) (b := (toN r : Fin n → ℕ)) (c := b') (by rw [← h]; abel)
      exact h2
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)
      · simp [Pi.single_apply]
  · rintro ⟨c', h, rfl⟩
    refine ⟨?_, by simp⟩
    rw [sol_cons] at h ⊢
    have e1 : ∀ j : Fin R.length, (c' + Pi.single 0 1 : Fin (R.length + 1) → ℕ) j.succ = c' j.succ := by
      intro j
      simp [Pi.single_apply]
    have e2 : (c' + Pi.single 0 1 : Fin (R.length + 1) → ℕ) 0 = c' 0 + 1 := by simp
    simp only [e1]
    erw [e2]
    rw [add_smul, one_smul, hb, ← h]
    abel

theorem loop_spec {n : ℕ} (R : List (List ℕ)) (f : List ℕ → ℕ)
    (hf : ∀ b : List ℕ, b.length = n → (∀ i : Fin n, toN b i ≤ 6) →
      (Sol R (toN b : Fin n → ℕ)).Finite ∧ (Sol R (toN b : Fin n → ℕ)).ncard = f b)
    (r : List ℕ) (hr : r.length = n) (i0 : Fin n) (hi0 : 1 ≤ toN r i0) :
    ∀ k : ℕ, ∀ b : List ℕ, b.length = n → (∀ i : Fin n, toN b i ≤ 6) → toN b i0 ≤ k →
      (Sol (r :: R) (toN b : Fin n → ℕ)).Finite ∧
        (Sol (r :: R) (toN b : Fin n → ℕ)).ncard = loop f r k b := by
  have split : ∀ b : Fin n → ℕ, Sol (r :: R) b =
      {c | c ∈ Sol (r :: R) b ∧ c 0 = 0} ∪ {c | c ∈ Sol (r :: R) b ∧ c 0 ≠ 0} := by
    intro b
    ext c
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have inj0 : Function.Injective (fun c : Fin R.length → ℕ => (Fin.cons 0 c : Fin (R.length + 1) → ℕ)) := by
    intro a b h
    exact (Fin.cons_injective2 h).2
  have inj1 : Function.Injective (fun c : Fin (R.length + 1) → ℕ => c + Pi.single 0 1) := by
    intro a b h
    exact add_right_cancel h
  have disj : ∀ b : Fin n → ℕ, Disjoint {c | c ∈ Sol (r :: R) b ∧ c 0 = 0} {c | c ∈ Sol (r :: R) b ∧ c 0 ≠ 0} := by
    intro b
    rw [Set.disjoint_left]
    rintro c ⟨_, h⟩ ⟨_, h'⟩
    exact h' h
  have emp : ∀ b : List ℕ, (∃ i : Fin n, toN b i < toN r i) →
      {c | c ∈ Sol (r :: R) (toN b : Fin n → ℕ) ∧ c 0 ≠ 0} = ∅ := by
    rintro b ⟨i, hi⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨h, h0⟩
    rw [sol_cons] at h
    have h2 := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    have : toN r i ≤ c 0 * toN r i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
    omega
  have noneCase : ∀ b : List ℕ, b.length = n → (∀ i : Fin n, toN b i ≤ 6) → (∃ i : Fin n, toN b i < toN r i) →
      (Sol (r :: R) (toN b : Fin n → ℕ)).Finite ∧
        (Sol (r :: R) (toN b : Fin n → ℕ)).ncard = f b := by
    intro b hb hb6 hex
    rw [split, emp b hex, Set.union_empty, sol_zero_part]
    exact ⟨(hf b hb hb6).1.image _, by rw [Set.ncard_image_of_injective _ inj0]; exact (hf b hb hb6).2⟩
  intro k
  induction k with
  | zero =>
    intro b hb hb6 hk
    exact noneCase b hb hb6 ⟨i0, by omega⟩
  | succ k ih =>
    intro b hb hb6 hk
    rw [loop]
    cases hs : subL b r with
    | none =>
      obtain ⟨i, hi, hi'⟩ := subL_none b r (by rw [hr, hb]) hs
      simpa using noneCase b hb hb6 ⟨⟨i, by omega⟩, hi'⟩
    | some b' =>
      obtain ⟨hl, he⟩ := subL_some b r b' (by rw [hr, hb]) hs
      have hb' : (toN b : Fin n → ℕ) = toN b' + toN r := by
        funext i
        exact he i
      have hle : ∀ i : Fin n, toN b i = toN b' i + toN r i := fun i => congrFun hb' i
      obtain ⟨hfin, hcard⟩ := ih b' (by rw [hl, hb]) (fun i => by have := hle i; have := hb6 i; omega)
        (by have := hle i0; omega)
      have h0 := hf b hb hb6
      have F0 : {c | c ∈ Sol (r :: R) (toN b : Fin n → ℕ) ∧ c 0 = 0}.Finite := by
        rw [sol_zero_part]; exact h0.1.image _
      have F1 : {c | c ∈ Sol (r :: R) (toN b : Fin n → ℕ) ∧ c 0 ≠ 0}.Finite := by
        rw [sol_succ_part r R _ _ hb']; exact hfin.image _
      have C0 : {c | c ∈ Sol (r :: R) (toN b : Fin n → ℕ) ∧ c 0 = 0}.ncard = f b := by
        rw [sol_zero_part, Set.ncard_image_of_injective _ inj0]; exact h0.2
      have C1 : {c | c ∈ Sol (r :: R) (toN b : Fin n → ℕ) ∧ c 0 ≠ 0}.ncard = loop f r k b' := by
        rw [sol_succ_part r R _ _ hb', Set.ncard_image_of_injective _ inj1]; exact hcard
      rw [split]
      refine ⟨F0.union F1, ?_⟩
      rw [Set.ncard_union_eq (disj _) F0 F1, C0, C1]

theorem cnt_spec {n : ℕ} (base : List (List ℕ))
    (hs : ∀ b : Fin n → ℕ, (Sol base b).Finite ∧ (Sol base b).ncard = 1) :
    ∀ l : List (List ℕ), (∀ r ∈ l, r.length = n ∧ ∃ i : Fin n, 1 ≤ toN r i) →
    ∀ b : List ℕ, b.length = n → (∀ i : Fin n, toN b i ≤ 6) →
      (Sol (l ++ base) (toN b : Fin n → ℕ)).Finite ∧
        (Sol (l ++ base) (toN b : Fin n → ℕ)).ncard = cnt l b := by
  intro l
  induction l with
  | nil => intro _ b _ _; exact hs _
  | cons r l ih =>
    intro hl b hb hb6
    obtain ⟨hr, i0, hi0⟩ := hl r (by simp)
    exact loop_spec (l ++ base) (cnt l) (fun b hb hb6 => ih (fun r hr => hl r (by simp [hr])) b hb hb6)
      r hr i0 hi0 6 b hb hb6 (hb6 i0)

/-! ### The Kostant partition function at `t = 1` -/

def emb {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) : Fin n → ℤ := ∑ i, z i • C i

def embN {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℕ) : Fin n → ℤ := ∑ i, (b i : ℤ) • C i

theorem embN_eq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℕ) :
    embN C b = emb C (fun i => (b i : ℤ)) := rfl

theorem emb_add {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    emb C (x + y) = emb C x + emb C y := by
  simp [emb, add_smul, Finset.sum_add_distrib]

theorem emb_sub {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    emb C (x - y) = emb C x - emb C y := by
  simp [emb, sub_smul, Finset.sum_sub_distrib]

theorem emb_smul {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) (x : Fin n → ℤ) :
    emb C (k • x) = k • emb C x := by
  simp [emb, Finset.smul_sum, mul_smul]

theorem emb_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : emb C 0 = 0 := by simp [emb]

theorem emb_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) {ι : Type} (s : Finset ι) (x : ι → Fin n → ℤ) :
    emb C (∑ j ∈ s, x j) = ∑ j ∈ s, emb C (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, emb_add, ih]

theorem emb_single {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (k : ℤ) :
    emb C (Pi.single i k) = k • C i := by
  unfold emb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem emb_inj {n : ℕ} (C E : Matrix (Fin n) (Fin n) ℤ) (q : ℤ) (hq : q ≠ 0) (hE : C * E = q • 1)
    : Function.Injective (emb C) := by
  have key : ∀ z, emb C z = z ᵥ* C := fun z => (vecMul_eq_sum z C).symm
  intro x y h
  rw [key, key] at h
  have h2 := congrArg (fun v => v ᵥ* E) h
  simp only [vecMul_vecMul, hE, vecMul_smul, vecMul_one] at h2
  funext i
  have := congrFun h2 i
  simpa [hq] using this

structure RootData {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (R : List (List ℕ)) : Prop where
  inj : Function.Injective (emb C)
  mem : ∀ β, β ∈ positiveRoots C ↔ ∃ j : Fin R.length, embN C (toN (R.get j)) = β
  ndp : Function.Injective fun j : Fin R.length => embN C (toN (R.get j))

noncomputable def rootEquiv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R) :
    Fin R.length ≃ positiveRoots C :=
  Equiv.ofBijective (fun j => ⟨embN C (toN (R.get j)), (h.mem _).2 ⟨j, rfl⟩⟩)
    ⟨fun a b hab => h.ndp (congrArg Subtype.val hab), fun ⟨β, hβ⟩ => by
      obtain ⟨j, hj⟩ := (h.mem β).1 hβ
      exact ⟨j, Subtype.ext hj⟩⟩

noncomputable def phi {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R)
    (c : Fin R.length → ℕ) : positiveRoots C →₀ ℕ :=
  Finsupp.equivMapDomain (rootEquiv h) (Finsupp.equivFunOnFinite.symm c)

theorem phi_inj {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R) :
    Function.Injective (phi h) := by
  intro a b hab
  have := (Finsupp.equivCongrLeft (rootEquiv h)).injective hab
  exact Finsupp.equivFunOnFinite.symm.injective this

theorem phi_surj {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R) :
    Function.Surjective (phi h) := by
  intro m
  obtain ⟨c, hc⟩ := (Finsupp.equivCongrLeft (rootEquiv h)).surjective m
  exact ⟨Finsupp.equivFunOnFinite c, by rw [← hc]; simp [phi, Finsupp.equivCongrLeft]⟩

theorem phi_sum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R)
    (c : Fin R.length → ℕ) :
    ((phi h c).sum fun α k => (k : ℤ) • (α : Fin n → ℤ)) =
      embN C (∑ j, c j • (toN (R.get j) : Fin n → ℕ)) := by
  unfold phi
  rw [Finsupp.sum_equivMapDomain, Finsupp.sum_fintype _ _ (by simp)]
  have : (fun i => (((∑ j, c j • (toN (R.get j) : Fin n → ℕ)) i : ℕ) : ℤ)) =
      ∑ j, (c j : ℤ) • (fun i => ((toN (R.get j) i : ℕ) : ℤ)) := by
    funext i
    simp [Finset.sum_apply]
  rw [embN_eq, this, emb_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [emb_smul]
  rfl

theorem partition_eval {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R)
    (b : Fin n → ℕ) (hb : (Sol R b).Finite) :
    (kostantPartition C (embN C b)).eval 1 = ((Sol R b).ncard : ℤ) := by
  have hS : {m : positiveRoots C →₀ ℕ | (m.sum fun α k => (k : ℤ) • (α : Fin n → ℤ)) = embN C b} =
      phi h '' Sol R b := by
    ext m
    obtain ⟨c, rfl⟩ := phi_surj h m
    rw [(phi_inj h).mem_set_image, Set.mem_ofPred_eq, phi_sum]
    unfold Sol
    rw [Set.mem_ofPred_eq]
    constructor
    · intro hh
      have := h.inj hh
      funext i
      have := congrFun this i
      exact_mod_cast this
    · intro hh; rw [hh]
  unfold kostantPartition
  rw [hS, finsum_mem_eq_finite_toFinset_sum _ (hb.image _), eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Set.ncard_eq_toFinset_card _ (hb.image _), Set.ncard_image_of_injective _ (phi_inj h)]

theorem partition_eval_neg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {R : List (List ℕ)} (h : RootData C R)
    (z : Fin n → ℤ) (i : Fin n) (hz : z i < 0) :
    (kostantPartition C (emb C z)).eval 1 = 0 := by
  have hS : {m : positiveRoots C →₀ ℕ | (m.sum fun α k => (k : ℤ) • (α : Fin n → ℤ)) = emb C z} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨c, rfl⟩ := phi_surj h m
    rw [Set.mem_ofPred_eq, phi_sum] at hm
    have h3 : (((∑ j, c j • (toN (R.get j) : Fin n → ℕ)) i : ℕ) : ℤ) = z i := congrFun (h.inj hm) i
    omega
  unfold kostantPartition
  rw [hS]
  simp

/-! ### Enumeration of the Weyl group -/

def wordMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (w : List (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  (w.map (simpleReflection C)).prod

theorem wordMat_cons {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (w : List (Fin n)) :
    wordMat C (i :: w) = simpleReflection C i * wordMat C w := by simp [wordMat]

theorem wordMat_append {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v w : List (Fin n)) :
    wordMat C (v ++ w) = wordMat C v * wordMat C w := by simp [wordMat]

theorem wordMat_mem {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (w : List (Fin n)) :
    wordMat C w ∈ weylGroup C := by
  refine Submonoid.list_prod_mem _ ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact Submonoid.subset_closure ⟨i, rfl⟩

theorem refl_mulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (v : Fin n → ℤ) :
    simpleReflection C i *ᵥ v = v - v i • C i := by
  unfold simpleReflection
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec]
  ext j
  simp [mul_comm]

theorem det_refl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2) (i : Fin n) :
    (simpleReflection C i).det = -1 := by
  have h : simpleReflection C i =
      1 + replicateCol Unit (-(C i)) * replicateRow Unit (Pi.single i 1 : Fin n → ℤ) := by
    unfold simpleReflection
    rw [← vecMulVec_eq, neg_vecMulVec, sub_eq_add_neg]
  rw [h, det_one_add_replicateCol_mul_replicateRow]
  simp [hC]

def sgn {n : ℕ} : List (Fin n) → ℤ
  | [] => 1
  | _ :: w => - sgn w

theorem sgn_append {n : ℕ} (v w : List (Fin n)) : sgn (v ++ w) = sgn v * sgn w := by
  induction v with
  | nil => simp [sgn]
  | cons i v ih => simp [sgn, ih]

theorem det_wordMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2) (w : List (Fin n)) :
    (wordMat C w).det = sgn w := by
  induction w with
  | nil => simp [wordMat, sgn]
  | cons i w ih => rw [wordMat_cons, det_mul, det_refl C hC, ih, sgn]; ring

theorem sgn_unit {n : ℕ} (w : List (Fin n)) : IsUnit (sgn w) := by
  induction w with
  | nil => simp [sgn]
  | cons i w ih => simpa [sgn] using ih

theorem wordMat_unit {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2) (w : List (Fin n)) :
    IsUnit (wordMat C w) := by
  rw [isUnit_iff_isUnit_det, det_wordMat C hC]
  exact sgn_unit w

def chk {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : List (List (Fin n) × Matrix (Fin n) (Fin n) ℤ) → Bool
  | [] => true
  | (w, m) :: rest => chk C rest && (match w with
    | [] => decide (m = 1)
    | i :: w' => rest.any fun q => decide (q.1 = w') && decide (m = simpleReflection C i * q.2))

theorem chk_spec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    ∀ l : List (List (Fin n) × Matrix (Fin n) (Fin n) ℤ), chk C l = true →
      ∀ q ∈ l, q.2 = wordMat C q.1 := by
  intro l
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨w, m⟩ := a
    intro h q hq
    rw [chk.eq_def] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hq with rfl | hq
    · cases w with
      | nil => simpa [wordMat] using h2
      | cons i w' =>
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨q, hq, hq1, hq2⟩ := h2
        simp only
        rw [hq2, wordMat_cons, ih h1 q hq, hq1]
    · exact ih h1 q hq

structure Inv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (J : List (Fin n)) (L : List (List (Fin n))) : Prop where
  nil : [] ∈ L
  cl : ∀ i ∈ J, ∀ y ∈ L, ∃ z ∈ L, wordMat C z = simpleReflection C i * wordMat C y
  nd : (L.map (wordMat C)).Nodup

def prodW {n : ℕ} : List (List (List (Fin n))) → List (List (Fin n))
  | [] => [[]]
  | X :: Xs => X.flatMap fun x => (prodW Xs).map fun y => x ++ y

theorem inv_nil {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Inv C [] (prodW []) :=
  ⟨by simp [prodW], by simp, by simp [prodW]⟩

theorem fix_prodW {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℤ) :
    ∀ Xs : List (List (List (Fin n))), (∀ X ∈ Xs, ∀ x ∈ X, wordMat C x *ᵥ e = e) →
      ∀ y ∈ prodW Xs, wordMat C y *ᵥ e = e := by
  intro Xs
  induction Xs with
  | nil => intro _ y hy; simp [prodW] at hy; subst hy; simp [wordMat]
  | cons X Xs ih =>
    intro h y hy
    simp only [prodW, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨x, hx, z, hz, rfl⟩ := hy
    rw [wordMat_append, ← mulVec_mulVec, ih (fun X hX => h X (by simp [hX])) z hz, h X (by simp) x hx]

theorem inv_step {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2) (J J' : List (Fin n))
    (Xs : List (List (List (Fin n)))) (hL : Inv C J (prodW Xs)) (k : Fin n)
    (Xl : List (List (Fin n) × Matrix (Fin n) (Fin n) ℤ)) (hchk : chk C Xl = true)
    (h1 : ∃ q ∈ Xl, q.1 = [])
    (h2 : ∀ i ∈ J', ∀ x ∈ Xl, ∃ y ∈ Xl, simpleReflection C i * x.2 = y.2 ∨
      ∃ j ∈ J, simpleReflection C i * x.2 = y.2 * simpleReflection C j)
    (h3 : ∀ X ∈ Xs, ∀ x ∈ X, wordMat C x *ᵥ (Pi.single k 1) = Pi.single k 1)
    (h4 : (Xl.map fun x => x.2 *ᵥ (Pi.single k 1)).Nodup) :
    Inv C J' (prodW (Xl.map Prod.fst :: Xs)) := by
  have hX := chk_spec C Xl hchk
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq, hq'⟩ := h1
    simp only [prodW, List.mem_flatMap, List.mem_map]
    exact ⟨[], ⟨q, hq, hq'⟩, [], hL.nil, rfl⟩
  · intro i hi y hy
    simp only [prodW, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨x, ⟨q, hq, rfl⟩, y, hy, rfl⟩ := hy
    obtain ⟨p, hp, hp'⟩ := h2 i hi q hq
    rcases hp' with hp' | ⟨j, hj, hp'⟩
    · refine ⟨p.1 ++ y, ?_, ?_⟩
      · simp only [prodW, List.mem_flatMap, List.mem_map]
        exact ⟨p.1, ⟨p, hp, rfl⟩, y, hy, rfl⟩
      · rw [wordMat_append, wordMat_append, ← hX p hp, ← hX q hq, ← mul_assoc, hp']
    · obtain ⟨z, hz, hz'⟩ := hL.cl j hj y hy
      refine ⟨p.1 ++ z, ?_, ?_⟩
      · simp only [prodW, List.mem_flatMap, List.mem_map]
        exact ⟨p.1, ⟨p, hp, rfl⟩, z, hz, rfl⟩
      · rw [wordMat_append, wordMat_append, ← hX p hp, ← hX q hq, ← mul_assoc, hp', hz', mul_assoc]
  · rw [prodW, List.map_flatMap, List.nodup_flatMap]
    constructor
    · intro x _
      rw [List.map_map]
      have : (wordMat C ∘ fun y => x ++ y) = (fun m => wordMat C x * m) ∘ wordMat C := by
        funext y; simp [wordMat_append]
      rw [this, ← List.map_map]
      exact hL.nd.map (fun a b hab => (wordMat_unit C hC x).mul_left_cancel hab)
    · rw [List.pairwise_map]
      have h5 : (Xl.map fun x => x.2 *ᵥ (Pi.single k 1)).Pairwise (· ≠ ·) := h4
      rw [List.pairwise_map] at h5
      refine (List.Pairwise.and_mem.1 h5).imp ?_
      rintro a b ⟨ha, hb, hab⟩
      change List.Disjoint _ _
      intro m hm hm'
      simp only [List.mem_map] at hm hm'
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hm
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hm'
      apply hab
      have h6 := congrArg (fun m => m *ᵥ (Pi.single k 1 : Fin n → ℤ)) hz'
      simp only [wordMat_append, ← mulVec_mulVec] at h6
      rw [fix_prodW C _ Xs h3 y hy, fix_prodW C _ Xs h3 z hz, ← hX a ha, ← hX b hb] at h6
      exact h6.symm

theorem weyl_sum {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (J : List (Fin n)) (hJ : ∀ i, i ∈ J)
    (L : List (List (Fin n))) (hL : Inv C J L) {M : Type} [AddCommMonoid M] (f : Matrix (Fin n) (Fin n) ℤ → M) :
    ∑ᶠ w ∈ (weylGroup C : Set (Matrix (Fin n) (Fin n) ℤ)), f w = (L.map fun y => f (wordMat C y)).sum := by
  classical
  have hS : (weylGroup C : Set (Matrix (Fin n) (Fin n) ℤ)) = ((L.map (wordMat C)).toFinset : Finset _) := by
    ext w
    simp only [SetLike.mem_coe, List.coe_toFinset, List.mem_map]
    constructor
    · intro hw
      change w ∈ Submonoid.closure _ at hw
      induction hw using Submonoid.closure_induction_left with
      | one => exact ⟨[], hL.nil, by simp [wordMat]⟩
      | mul_left x hx y hy ih =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨z, hz, rfl⟩ := ih
        exact hL.cl i (hJ i) z hz
    · rintro ⟨y, _, rfl⟩
      exact wordMat_mem C y
  rw [hS, finsum_mem_coe_finset, List.sum_toFinset _ hL.nd, List.map_map]
  rfl

/-! ### The orbit of `λ + ρ`, in simple root coordinates of `λ + ρ - w (λ + ρ)` -/

def toZ {n : ℕ} (c : List ℤ) (i : Fin n) : ℤ := c.getD i 0

def forceZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat m => forceN m fun m => k (Int.ofNat m)
  | Int.negSucc m => forceN m fun m => k (Int.negSucc m)

theorem forceZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceZ x k = k x := by
  cases x <;> simp [forceZ, forceN_eq]

def forceZL {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | x :: xs, k => forceZ x fun x => forceZL xs fun xs => k (x :: xs)

theorem forceZL_eq {α : Type} (l : List ℤ) : ∀ k : List ℤ → α, forceZL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih => intro k; rw [forceZL, forceZ_eq, ih]

def reflL {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) (i : Fin n) (c : List ℤ) : List ℤ :=
  c.set i (v0.getD i 0 + ((nb i).map fun k : Fin n => c.getD k 0).sum - c.getD i 0)

def actR {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) : List (Fin n) → List ℤ → List ℤ
  | [], c => c
  | i :: w, c => forceZL (reflL v0 nb i c) (actR v0 nb w)

theorem actR_append {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) (v w : List (Fin n)) :
    ∀ c, actR v0 nb (v ++ w) c = actR v0 nb w (actR v0 nb v c) := by
  induction v with
  | nil => intro c; rfl
  | cons i v ih => intro c; simp only [List.cons_append, actR, forceZL_eq, ih]

theorem actR_length {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) (w : List (Fin n)) :
    ∀ c, (actR v0 nb w c).length = c.length := by
  induction w with
  | nil => intro c; rfl
  | cons i w ih => intro c; rw [actR, forceZL_eq, ih]; simp [reflL]

theorem reflL_spec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v0 : List ℤ) (nb : Fin n → List (Fin n))
    (hnb : ∀ i, ∀ c : Fin n → ℤ, emb C c i = 2 * c i - ((nb i).map c).sum) (i : Fin n) (c : List ℤ)
    (hc : c.length = n) :
    toZ v0 - emb C (toZ (reflL v0 nb i c)) = simpleReflection C i *ᵥ (toZ v0 - emb C (toZ c)) := by
  have h : (toZ (reflL v0 nb i c) : Fin n → ℤ) =
      toZ c + Pi.single i ((toZ v0 - emb C (toZ c) : Fin n → ℤ) i) := by
    funext j
    rw [Pi.add_apply, Pi.sub_apply, hnb]
    unfold toZ reflL
    by_cases hj : j = i
    · subst hj
      have : (j : ℕ) < c.length := by rw [hc]; exact j.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self this, Pi.single_eq_same, Option.getD_some]
      ring
    · have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [List.getElem?_set_ne this, hj]
  rw [h, emb_add, emb_single, refl_mulVec]
  abel

def orb {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) (z : List ℤ) :
    List (List (List (Fin n))) → List (ℤ × List ℤ)
  | [] => [(1, z)]
  | X :: Xs => X.flatMap fun x => (orb v0 nb z Xs).map fun p => (sgn x * p.1, actR v0 nb x.reverse p.2)

theorem orb_eq {n : ℕ} (v0 : List ℤ) (nb : Fin n → List (Fin n)) (z : List ℤ) :
    ∀ Xs, orb v0 nb z Xs = (prodW Xs).map fun y => (sgn y, actR v0 nb y.reverse z) := by
  intro Xs
  induction Xs with
  | nil => simp [orb, prodW, sgn, actR]
  | cons X Xs ih =>
    rw [orb, prodW, List.map_flatMap, ih]
    congr 1
    funext x
    rw [List.map_map, List.map_map]
    congr 1
    funext y
    simp [sgn_append, actR_append]

theorem act_spec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (v0 : List ℤ) (nb : Fin n → List (Fin n))
    (hnb : ∀ i, ∀ c : Fin n → ℤ, emb C c i = 2 * c i - ((nb i).map c).sum) (z : List ℤ)
    (hz : z.length = n) (hz0 : (toZ z : Fin n → ℤ) = 0) (w : List (Fin n)) :
    toZ v0 - emb C (toZ (actR v0 nb w.reverse z)) = wordMat C w *ᵥ (toZ v0) := by
  induction w with
  | nil => simp [actR, hz0, emb_zero, wordMat]
  | cons i w ih =>
    rw [List.reverse_cons, actR_append, actR, forceZL_eq, actR,
      reflL_spec C v0 nb hnb i _ (by rw [actR_length, hz]), ih, wordMat_cons, mulVec_mulVec]

def subZ : List ℤ → List ℤ → Option (List ℕ)
  | [], _ => some []
  | _ :: _, [] => none
  | x :: xs, y :: ys => match x - y with
    | Int.ofNat m => match subZ xs ys with
      | none => none
      | some l => forceN m fun m => some (m :: l)
    | Int.negSucc _ => none

theorem subZ_some : ∀ (d c : List ℤ) (b : List ℕ), c.length = d.length → subZ d c = some b →
    b.length = d.length ∧ ∀ i : ℕ, d.getD i 0 - c.getD i 0 = (b.getD i 0 : ℤ)
  | [], c, b, h, h' => by
      have : c = [] := List.length_eq_zero_iff.1 (by simpa using h)
      subst this
      simp [subZ] at h'
      subst h'
      simp
  | x :: xs, [], b, h, h' => by simp at h
  | x :: xs, y :: ys, b, h, h' => by
      rw [subZ] at h'
      split at h'
      · rename_i m hm
        split at h'
        · simp at h'
        · rename_i l hl
          rw [forceN_eq] at h'
          have := subZ_some xs ys l (by simpa using h) hl
          simp only [Option.some.injEq] at h'
          subst h'
          refine ⟨by simp [this.1], ?_⟩
          intro i
          cases i with
          | zero => simpa using hm
          | succ i => simpa using this.2 i
      · simp at h'

theorem subZ_none : ∀ (d c : List ℤ), c.length = d.length → subZ d c = none →
    ∃ i : ℕ, i < d.length ∧ d.getD i 0 - c.getD i 0 < 0
  | [], c, h, h' => by simp [subZ] at h'
  | x :: xs, [], h, h' => by simp at h
  | x :: xs, y :: ys, h, h' => by
      rw [subZ] at h'
      split at h'
      · split at h'
        · rename_i hl
          obtain ⟨i, hi, hi'⟩ := subZ_none xs ys (by simpa using h) hl
          exact ⟨i + 1, by simpa using hi, by simpa using hi'⟩
        · rw [forceN_eq] at h'
          simp at h'
      · rename_i m hm
        refine ⟨0, by simp, ?_⟩
        simp only [List.getD_cons_zero]
        rw [hm]
        exact Int.negSucc_lt_zero m

def pz (l : List (List ℕ)) (d c : List ℤ) : ℤ :=
  match subZ d c with
  | none => 0
  | some b => (cnt l b : ℤ)

def okc (dmax : List ℤ) (p : ℤ × List ℤ) : Bool := (subZ dmax p.2).isSome

theorem sum_filter_zero {α : Type} (p : α → Bool) (f : α → ℤ) (l : List α)
    (h : ∀ a ∈ l, p a = false → f a = 0) : (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · have hp' : p a = false := by simpa using hp
      simp [List.filter_cons, hp', ih', h a (by simp) hp']

theorem weight_eval {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2)
    (J : List (Fin n)) (hJ : ∀ i, i ∈ J) (Xs : List (List (List (Fin n)))) (hL : Inv C J (prodW Xs))
    (base l : List (List ℕ)) (hR : RootData C (l ++ base))
    (hs : ∀ b : Fin n → ℕ, (Sol base b).Finite ∧ (Sol base b).ncard = 1)
    (hl : ∀ r ∈ l, r.length = n ∧ ∃ i : Fin n, 1 ≤ toN r i)
    (v0 : List ℤ) (nb : Fin n → List (Fin n))
    (hnb : ∀ i, ∀ c : Fin n → ℤ, emb C c i = 2 * c i - ((nb i).map c).sum)
    (z : List ℤ) (hz : z.length = n) (hz0 : (toZ z : Fin n → ℤ) = 0)
    (lam : Fin n → ℤ) (hlam : lam + 1 = toZ v0)
    (dmax : List ℤ) (hdl : dmax.length = n) (hd6 : ∀ i : Fin n, toZ dmax i ≤ 6)
    (T : List (ℤ × List ℤ)) (hT : (orb v0 nb z Xs).filter (okc dmax) = T)
    (hT0 : ∀ p ∈ T, ∀ i : Fin n, 0 ≤ toZ p.2 i)
    (d : List ℤ) (hd : d.length = n) (hdm : ∀ i : Fin n, toZ d i ≤ toZ dmax i) :
    weightMultiplicity C lam (lam - emb C (toZ d)) = (T.map fun p => p.1 * pz l d p.2).sum := by
  have key : ∀ y : List (Fin n), wordMat C y *ᵥ (lam + 1) - (lam - emb C (toZ d) + 1) =
      emb C (toZ d - toZ (actR v0 nb y.reverse z)) := by
    intro y
    rw [hlam, ← act_spec C v0 nb hnb z hz hz0 y, emb_sub, ← hlam]
    abel
  unfold weightMultiplicity kostkaFoulkes
  rw [weyl_sum C J hJ _ hL]
  have e1 : ∀ L : List (List (Fin n)), eval 1 ((L.map fun y => (wordMat C y).det •
      kostantPartition C (wordMat C y *ᵥ (lam + 1) - (lam - emb C (toZ d) + 1))).sum) =
      (L.map fun y => sgn y * (kostantPartition C (emb C (toZ d - toZ (actR v0 nb y.reverse z)))).eval 1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.map_cons, List.sum_cons, eval_add, ih, List.map_cons, List.sum_cons, key, det_wordMat C hC,
        eval_smul, smul_eq_mul]
  rw [e1]
  have e2 : ((prodW Xs).map fun y =>
      sgn y * (kostantPartition C (emb C (toZ d - toZ (actR v0 nb y.reverse z)))).eval 1).sum =
      ((orb v0 nb z Xs).map fun p =>
        p.1 * (kostantPartition C (emb C (toZ d - toZ p.2))).eval 1).sum := by
    rw [orb_eq, List.map_map]
    rfl
  have hlen : ∀ p ∈ orb v0 nb z Xs, p.2.length = n := by
    intro p hp
    rw [orb_eq, List.mem_map] at hp
    obtain ⟨y, _, rfl⟩ := hp
    simp [actR_length, hz]
  rw [e2, sum_filter_zero (okc dmax) _ _ (fun p hp hp' => ?_), hT]
  · congr 1
    refine List.map_congr_left fun p hp => ?_
    have hpl : p.2.length = n := hlen p (List.mem_of_mem_filter (hT ▸ hp))
    congr 1
    unfold pz
    cases hsub : subZ d p.2 with
    | none =>
      obtain ⟨i, hi, hi'⟩ := subZ_none d p.2 (by rw [hpl, hd]) hsub
      exact partition_eval_neg hR _ ⟨i, by omega⟩ hi'
    | some b =>
      obtain ⟨hbl, hb⟩ := subZ_some d p.2 b (by rw [hpl, hd]) hsub
      have hb' : (toZ d - toZ p.2 : Fin n → ℤ) = fun i => ((toN b i : ℕ) : ℤ) := by
        funext i
        exact hb i
      have hb6 : ∀ i : Fin n, toN b i ≤ 6 := by
        intro i
        have h1 := congrFun hb' i
        rw [Pi.sub_apply] at h1
        have h2 := hT0 p hp i
        have h3 := hdm i
        have h4 := hd6 i
        omega
      obtain ⟨hf, hc⟩ := cnt_spec base hs l hl b (by rw [hbl, hd]) hb6
      rw [hb', ← embN_eq, partition_eval hR _ hf, hc]
  · have hn : subZ dmax p.2 = none := by
      unfold okc at hp'
      simpa using hp'
    obtain ⟨i, hi, hi'⟩ := subZ_none dmax p.2 (by rw [hlen p hp, hdl]) hn
    have h1 : d.getD i 0 ≤ dmax.getD i 0 := hdm ⟨i, by omega⟩
    have h2 : (toZ d - toZ p.2 : Fin n → ℤ) ⟨i, by omega⟩ < 0 := by
      change d.getD i 0 - p.2.getD i 0 < 0
      omega
    rw [partition_eval_neg hR _ ⟨i, by omega⟩ h2, mul_zero]

/-! ### The positive roots -/

def reach {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : List (Fin n → ℤ) → Bool
  | [] => true
  | v :: rest => reach C rest && (((List.finRange n).any fun i => (List.finRange n).all fun j => decide (v j = C i j)) ||
      rest.any fun u => (List.finRange n).any fun i => (List.finRange n).all fun j =>
        decide (v j = u j - u i * C i j))

theorem reach_spec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    ∀ l : List (Fin n → ℤ), reach C l = true → ∀ v ∈ l, ∃ w ∈ weylGroup C, ∃ i, v = w *ᵥ C i := by
  intro l
  induction l with
  | nil => simp
  | cons a rest ih =>
    intro h v hv
    rw [reach, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv
    · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_finRange,
        true_and, forall_const] at h2
      rcases h2 with ⟨i, hi⟩ | ⟨u, hu, i, hi⟩
      · exact ⟨1, Submonoid.one_mem _, i, by rw [one_mulVec]; exact funext hi⟩
      · obtain ⟨w, hw, j, hj⟩ := ih h1 u hu
        refine ⟨simpleReflection C i * w, Submonoid.mul_mem _ (Submonoid.subset_closure ⟨i, rfl⟩) hw, j, ?_⟩
        rw [← mulVec_mulVec, ← hj, refl_mulVec]
        funext k
        rw [hi k]
        simp
    · exact ih h1 v hv

theorem rootData_of {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : ∀ i, C i i = 2) (R : List (List ℕ))
    (RW : List (Fin n → ℤ)) (hRW : R.map (fun r => embN C (toN r)) = RW) (hnd : RW.Nodup)
    (hrefl' : ∀ v ∈ RW, ∀ i : Fin n, ((fun j => v j - v i * C i j) ∈ RW) ∨ v = fun j => C i j)
    (hsimp' : ∀ i : Fin n, (fun j => C i j) ∈ RW)
    (hreach : reach C RW = true) (hinj : Function.Injective (emb C))
    (hpos : ∀ r ∈ R, ∃ i : Fin n, 1 ≤ toN r i) : RootData C R := by
  have hrefl : ∀ v ∈ RW, ∀ i, (v - v i • C i ∈ RW) ∨ v = C i := hrefl'
  have hsimp : ∀ i, C i ∈ RW := hsimp'
  have hmem : ∀ β, β ∈ RW ↔ ∃ j : Fin R.length, embN C (toN (R.get j)) = β := by
    intro β
    rw [← hRW, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, hj⟩ := List.get_of_mem hr
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, List.get_mem R j, rfl⟩
  refine ⟨hinj, ?_, ?_⟩
  · intro β
    rw [← hmem]
    constructor
    · rintro ⟨⟨w, hw, i, rfl⟩, c, hc⟩
      have key : ∀ v, (v ∈ RW ∨ -v ∈ RW) → (w *ᵥ v ∈ RW ∨ -(w *ᵥ v) ∈ RW) := by
        clear hc
        change w ∈ Submonoid.closure _ at hw
        induction hw using Submonoid.closure_induction_left with
        | one => intro v hv; simpa using hv
        | mul_left x hx y hy ih =>
          obtain ⟨j, rfl⟩ := hx
          have pos : ∀ v ∈ RW, (simpleReflection C j *ᵥ v ∈ RW ∨ -(simpleReflection C j *ᵥ v) ∈ RW) := by
            intro v hv
            rw [refl_mulVec]
            rcases hrefl v hv j with h | h
            · exact Or.inl h
            · right
              have : -(v - v j • C j) = v := by
                rw [h, hC, two_smul]; abel
              rw [this]; exact hv
          intro v hv
          rw [← mulVec_mulVec]
          rcases ih v hv with hv | hv
          · exact pos _ hv
          · have := pos _ hv
            rw [mulVec_neg, neg_neg] at this
            exact this.symm
      rcases key (C i) (Or.inl (hsimp i)) with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj⟩ := (hmem _).1 h
        obtain ⟨k, hk⟩ := hpos _ (List.get_mem R j)
        rw [zero_add] at hc
        have h0 : emb C ((fun i => ((toN (R.get j) i : ℕ) : ℤ)) + fun i => (c i : ℤ)) = emb C 0 := by
          rw [emb_add, emb_zero, ← embN_eq, ← embN_eq, hj, hc]
          unfold embN
          abel
        have h1 := congrFun (hinj h0) k
        simp only [Pi.add_apply, Pi.zero_apply] at h1
        omega
    · intro hβ
      refine ⟨reach_spec C RW hreach β hβ, ?_⟩
      obtain ⟨j, hj⟩ := (hmem β).1 hβ
      exact ⟨toN (R.get j), by rw [zero_add, ← hj]; rfl⟩
  · intro a b hab
    have h2 : (R.map (fun r => embN C (toN r))).Nodup := hRW ▸ hnd
    have h3 := List.Nodup.of_map _ h2
    have h4 := List.inj_on_of_nodup_map h2 (List.get_mem R a) (List.get_mem R b) hab
    exact List.nodup_iff_injective_get.1 h3 h4

/-! ### Dominant weights below `λ`, and atomic expansions -/

theorem fix_of {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℤ)
    (Xls : List (List (List (Fin n) × Matrix (Fin n) (Fin n) ℤ))) (h : ∀ X ∈ Xls, chk C X = true)
    (h' : ∀ X ∈ Xls, ∀ q ∈ X, q.2 *ᵥ e = e) :
    ∀ X ∈ Xls.map (List.map Prod.fst), ∀ x ∈ X, wordMat C x *ᵥ e = e := by
  intro X hX x hx
  obtain ⟨Xl, hXl, rfl⟩ := List.mem_map.1 hX
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [← chk_spec C Xl (h Xl hXl) q hq]
  exact h' Xl hXl q hq

structure DomData {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) (Ds : List (List ℤ)) : Prop where
  inj : Function.Injective (emb C)
  complete : ∀ c : Fin n → ℕ, (∀ i, 0 ≤ (lam - embN C c) i) → List.ofFn (fun i => (c i : ℤ)) ∈ Ds
  sound : ∀ d ∈ Ds, (∀ i, 0 ≤ (lam - emb C (toZ d)) i) ∧ ∀ i : Fin n, 0 ≤ toZ d i
  nd : (Ds.map fun d => (toZ d : Fin n → ℤ)).Nodup

theorem rootLE_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hinj : Function.Injective (emb C))
    (lam x y : Fin n → ℤ) : RootLE C (lam - emb C x) (lam - emb C y) ↔ ∀ i, y i ≤ x i := by
  constructor
  · rintro ⟨c, hc⟩ i
    have h : emb C x = emb C (y + fun i => (c i : ℤ)) := by
      rw [emb_add]
      change _ = _ + ∑ i, (c i : ℤ) • C i
      have := congrArg (fun v => v + emb C x + emb C y - lam) hc
      have e1 : lam - emb C y + emb C x + emb C y - lam = emb C x := by abel
      have e2 : emb C x = lam - emb C x + (∑ i, (c i : ℤ) • C i) + emb C x + emb C y - lam := e1.symm.trans this
      exact e2.trans (by abel)
    have := congrFun (hinj h) i
    simp only [Pi.add_apply] at this
    omega
  · intro h
    refine ⟨fun i => (x i - y i).toNat, ?_⟩
    have e : (fun i => (((x i - y i).toNat : ℕ) : ℤ)) = x - y := by
      funext i
      have := h i
      rw [Pi.sub_apply, Int.toNat_of_nonneg (by omega)]
    change _ = _ + emb C (fun i => (((x i - y i).toNat : ℕ) : ℤ))
    rw [e, emb_sub]
    abel

theorem dom_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {lam : Fin n → ℤ} {Ds : List (List ℤ)}
    (h : DomData C lam Ds) (μ : Fin n → ℤ) :
    μ ∈ dominantBelow C lam ↔ μ ∈ Ds.map fun d => lam - emb C (toZ d) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨hpos, c, hc⟩
    have hμ : μ = lam - embN C c := by
      rw [hc]; unfold embN; abel
    refine ⟨_, h.complete c (fun i => by rw [← hμ]; exact hpos i), ?_⟩
    rw [hμ, embN_eq]
    congr 2
    funext i
    simp [toZ]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(h.sound d hd).1, ?_⟩
    have := (rootLE_iff h.inj lam (toZ d) 0).2 (fun i => (h.sound d hd).2 i)
    rwa [emb_zero, sub_zero] at this

theorem dom_finite {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {lam : Fin n → ℤ} {Ds : List (List ℤ)}
    (h : DomData C lam Ds) : (dominantBelow C lam).Finite := by
  have : dominantBelow C lam = {μ | μ ∈ Ds.map fun d => lam - emb C (toZ d)} := by
    ext μ; exact dom_iff h μ
  rw [this]
  exact List.finite_toSet _

theorem dom_sum {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {lam : Fin n → ℤ} {Ds : List (List ℤ)}
    (h : DomData C lam Ds) (g : (Fin n → ℤ) → ℤ) :
    ∑ᶠ μ ∈ dominantBelow C lam, g μ = (Ds.map fun d => g (lam - emb C (toZ d))).sum := by
  classical
  have hS : dominantBelow C lam = ((Ds.map fun d => lam - emb C (toZ d)).toFinset : Finset _) := by
    ext μ
    rw [dom_iff h, List.coe_toFinset]
    rfl
  have hnd : (Ds.map fun d => lam - emb C (toZ d)).Nodup := by
    have e : (fun d : List ℤ => lam - emb C (toZ d)) = (fun x => lam - emb C x) ∘ fun d => (toZ d : Fin n → ℤ) := rfl
    rw [e, ← List.map_map]
    refine h.nd.map ?_
    intro a b hab
    exact h.inj (sub_right_injective hab)
  rw [hS, finsum_mem_coe_finset, List.sum_toFinset _ hnd, List.map_map]
  rfl

theorem expansion_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {lam : Fin n → ℤ} {Ds : List (List ℤ)}
    (h : DomData C lam Ds) (A : (Fin n → ℤ) → ℤ) :
    IsAtomicExpansion C lam A ↔ ∀ d ∈ Ds, weightMultiplicity C lam (lam - emb C (toZ d)) =
      (Ds.map fun e => A (lam - emb C (toZ e)) * if (∀ i : Fin n, toZ e i ≤ toZ d i) then 1 else 0).sum := by
  have key : ∀ d : List ℤ, ∑ᶠ μ ∈ dominantBelow C lam, A μ * (layerCoeff C μ (lam - emb C (toZ d))).eval 1 =
      (Ds.map fun e => A (lam - emb C (toZ e)) * if (∀ i : Fin n, toZ e i ≤ toZ d i) then 1 else 0).sum := by
    intro d
    rw [dom_sum h]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    congr 1
    unfold layerCoeff
    by_cases hh : ∀ i : Fin n, toZ e i ≤ toZ d i
    · rw [if_pos ((rootLE_iff h.inj lam _ _).2 hh), if_pos hh]; simp
    · rw [if_neg (fun h' => hh ((rootLE_iff h.inj lam _ _).1 h')), if_neg hh]; simp
  constructor
  · intro hA d hd
    rw [← key]
    exact hA _ ((dom_iff h _).2 (List.mem_map.2 ⟨d, hd, rfl⟩))
  · intro hA ν hν
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((dom_iff h _).1 hν)
    rw [key]
    exact hA d hd

theorem eval_one_expansion {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {lam : Fin n → ℤ}
    (hfin : (dominantBelow C lam).Finite) (A : (Fin n → ℤ) → ℤ[X]) (hA : IsTAtomicExpansion C lam A) :
    IsAtomicExpansion C lam fun μ => (A μ).eval 1 := by
  intro ν hν
  unfold weightMultiplicity
  rw [hA ν hν]
  have := (Polynomial.evalRingHom (1 : ℤ)).toAddMonoidHom.map_finsum_mem
    (fun μ => A μ * layerCoeff C μ ν) hfin
  simpa using this

theorem eval_one_nonneg (p : ℤ[X]) (h : ∀ k, 0 ≤ p.coeff k) : 0 ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => by simpa using h k

/-! ### Data -/

def X4_0 : List (List (Fin 4) × Matrix (Fin 4) (Fin 4) ℤ) := [
  ([0, 1, 3, 2, 1, 0], !![-1, -2, -1, -1; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]),
  ([1, 3, 2, 1, 0], !![1, 2, 1, 1; -1, -1, -1, -1; 0, 0, 0, 1; 0, 0, 1, 0]),
  ([3, 2, 1, 0], !![0, 1, 0, 0; 1, 1, 1, 1; -1, -1, -1, 0; -1, -1, 0, -1]),
  ([3, 1, 0], !![0, 1, 0, 0; 0, 0, 0, 1; 1, 1, 1, 0; -1, -1, 0, -1]),
  ([2, 1, 0], !![0, 1, 0, 0; 0, 0, 1, 0; -1, -1, -1, 0; 1, 1, 0, 1]),
  ([1, 0], !![0, 1, 0, 0; -1, -1, 0, 0; 1, 1, 1, 0; 1, 1, 0, 1]),
  ([0], !![-1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]),
  ([], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])]

def X4_1 : List (List (Fin 4) × Matrix (Fin 4) (Fin 4) ℤ) := [
  ([1, 3, 2, 1], !![1, 2, 1, 1; 0, -1, -1, -1; 0, 0, 0, 1; 0, 0, 1, 0]),
  ([3, 2, 1], !![1, 1, 0, 0; 0, 1, 1, 1; 0, -1, -1, 0; 0, -1, 0, -1]),
  ([3, 1], !![1, 1, 0, 0; 0, 0, 0, 1; 0, 1, 1, 0; 0, -1, 0, -1]),
  ([2, 1], !![1, 1, 0, 0; 0, 0, 1, 0; 0, -1, -1, 0; 0, 1, 0, 1]),
  ([1], !![1, 1, 0, 0; 0, -1, 0, 0; 0, 1, 1, 0; 0, 1, 0, 1]),
  ([], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])]

def X4_2 : List (List (Fin 4) × Matrix (Fin 4) (Fin 4) ℤ) := [
  ([2], !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, -1, 0; 0, 0, 0, 1]),
  ([], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])]

def X4_3 : List (List (Fin 4) × Matrix (Fin 4) (Fin 4) ℤ) := [
  ([3], !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, -1]),
  ([], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1])]

def nb4 : Fin 4 → List (Fin 4) := ![[1], [0, 2, 3], [1], [1]]

def O4_1 : List (ℤ × List ℤ) := [(-1, [0, 0, 0, 1]),
  (1, [0, 0, 0, 0])]

def O4_2 : List (ℤ × List ℤ) := [(1, [0, 0, 1, 1]),
  (-1, [0, 0, 1, 0]),
  (-1, [0, 0, 0, 1]),
  (1, [0, 0, 0, 0])]

def O4_3 : List (ℤ × List ℤ) := [(1, [0, 8, 5, 5]),
  (-1, [0, 8, 4, 5]),
  (-1, [0, 8, 5, 4]),
  (1, [0, 8, 4, 4]),
  (-1, [0, 5, 5, 5]),
  (1, [0, 4, 4, 5]),
  (1, [0, 4, 5, 4]),
  (-1, [0, 3, 4, 4]),
  (1, [0, 5, 1, 5]),
  (-1, [0, 4, 1, 5]),
  (-1, [0, 4, 0, 4]),
  (1, [0, 3, 0, 4]),
  (1, [0, 5, 5, 1]),
  (-1, [0, 4, 4, 0]),
  (-1, [0, 4, 5, 1]),
  (1, [0, 3, 4, 0]),
  (-1, [0, 5, 1, 1]),
  (1, [0, 4, 1, 0]),
  (1, [0, 4, 0, 1]),
  (-1, [0, 3, 0, 0]),
  (1, [0, 0, 1, 1]),
  (-1, [0, 0, 1, 0]),
  (-1, [0, 0, 0, 1]),
  (1, [0, 0, 0, 0])]

def T4 : List (ℤ × List ℤ) := [(1, [3, 6, 0, 0]),
  (-1, [3, 0, 1, 1]),
  (1, [3, 0, 1, 0]),
  (1, [3, 0, 0, 1]),
  (-1, [3, 0, 0, 0]),
  (-1, [0, 5, 1, 1]),
  (1, [0, 4, 1, 0]),
  (1, [0, 4, 0, 1]),
  (-1, [0, 3, 0, 0]),
  (1, [0, 0, 1, 1]),
  (-1, [0, 0, 1, 0]),
  (-1, [0, 0, 0, 1]),
  (1, [0, 0, 0, 0])]

def non4 : List (List ℕ) := [[1, 2, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0], [0, 1, 0, 1], [0, 1, 1, 0], [1, 1, 0, 0]]

def base4 : List (List ℕ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def RW4 : List (Fin 4 → ℤ) := [![0, 1, 0, 0], ![1, -1, 1, 1], ![-1, 0, 1, 1], ![1, 0, -1, 1], ![1, 0, 1, -1], ![-1, 1, -1, 1], ![-1, 1, 1, -1], ![1, 1, -1, -1], ![2, -1, 0, 0], ![-1, 2, -1, -1], ![0, -1, 2, 0], ![0, -1, 0, 2]]

def Ds4 : List (List ℤ) := [[0, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [0, 2, 1, 1], [1, 2, 0, 1], [1, 2, 1, 0], [2, 2, 0, 0], [1, 2, 1, 1], [2, 2, 0, 1], [2, 2, 1, 0], [2, 2, 1, 1], [2, 3, 1, 1], [2, 4, 2, 2], [3, 4, 1, 2], [3, 4, 2, 1], [3, 4, 2, 2], [4, 6, 3, 3]]

def Ks4 : List ℤ := [1, 1, 1, 2, 2, 3, 3, 3, 7, 4, 4, 9, 13, 24, 18, 18, 31, 48]

def As4 : List ℤ := [1, 0, 0, 1, 1, 1, 1, 1, 2, 0, 0, 1, 4, 11, 5, 5, -3, 17]


theorem D4_eq : CartanMatrix.D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide

theorem hC4 : ∀ i, CartanMatrix.D 4 i i = 2 := by decide

theorem hinj4 : Function.Injective (emb (CartanMatrix.D 4)) :=
  emb_inj _ !![2, 2, 1, 1; 2, 4, 2, 2; 1, 2, 2, 1; 1, 2, 1, 2] 2 (by norm_num) (by decide)

theorem hnb4 : ∀ i, ∀ c : Fin 4 → ℤ, emb (CartanMatrix.D 4) c i = 2 * c i - ((nb4 i).map c).sum := by
  intro i c
  rw [D4_eq]
  fin_cases i <;> simp [emb, Fin.sum_univ_succ, nb4] <;> ring

theorem hs4 (b : Fin 4 → ℕ) : (Sol base4 b).Finite ∧ (Sol base4 b).ncard = 1 := by
  have h : Sol base4 b = {(b : Fin base4.length → ℕ)} := by
    ext c
    change (∑ j : Fin 4, c j • (toN (base4.get j) : Fin 4 → ℕ) = b) ↔ c = b
    have e : (∑ j : Fin 4, c j • (toN (base4.get j) : Fin 4 → ℕ)) = c := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_succ, toN, base4]
    rw [e]
    exact Iff.rfl
  rw [h]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

theorem hl4 : ∀ r ∈ non4, r.length = 4 ∧ ∃ i : Fin 4, 1 ≤ toN r i := by decide +kernel

theorem hR4 : RootData (CartanMatrix.D 4) (non4 ++ base4) :=
  rootData_of _ hC4 _ RW4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hinj4 (by decide +kernel)

theorem chk4_0 : chk (CartanMatrix.D 4) X4_0 = true := by decide +kernel

theorem chk4_1 : chk (CartanMatrix.D 4) X4_1 = true := by decide +kernel

theorem chk4_2 : chk (CartanMatrix.D 4) X4_2 = true := by decide +kernel

theorem chk4_3 : chk (CartanMatrix.D 4) X4_3 = true := by decide +kernel

def W4 (l : List (List (List (Fin 4) × Matrix (Fin 4) (Fin 4) ℤ))) : List (List (List (Fin 4))) := l.map (List.map Prod.fst)

theorem I4_4 : Inv (CartanMatrix.D 4) [] (prodW (W4 [])) := inv_nil _

theorem I4_3 : Inv (CartanMatrix.D 4) [3] (prodW (W4 (X4_3 :: []))) :=
  inv_step _ hC4 [] [3] (W4 []) I4_4 3 X4_3 chk4_3 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]) (by decide +kernel)) (by decide +kernel)

theorem I4_2 : Inv (CartanMatrix.D 4) [2, 3] (prodW (W4 (X4_2 :: [X4_3]))) :=
  inv_step _ hC4 [3] [2, 3] (W4 [X4_3]) I4_3 2 X4_2 chk4_2 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X4_3] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk4_3]) (by decide +kernel)) (by decide +kernel)

theorem I4_1 : Inv (CartanMatrix.D 4) [1, 2, 3] (prodW (W4 (X4_1 :: [X4_2, X4_3]))) :=
  inv_step _ hC4 [2, 3] [1, 2, 3] (W4 [X4_2, X4_3]) I4_2 1 X4_1 chk4_1 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X4_2, X4_3] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk4_2, chk4_3]) (by decide +kernel)) (by decide +kernel)

theorem I4_0 : Inv (CartanMatrix.D 4) [0, 1, 2, 3] (prodW (W4 (X4_0 :: [X4_1, X4_2, X4_3]))) :=
  inv_step _ hC4 [1, 2, 3] [0, 1, 2, 3] (W4 [X4_1, X4_2, X4_3]) I4_1 0 X4_0 chk4_0 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X4_1, X4_2, X4_3] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk4_1, chk4_2, chk4_3]) (by decide +kernel)) (by decide +kernel)

theorem oo4_1 : orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 (X4_3 :: [])) = O4_1 := by
  decide +kernel

theorem oo4_2 : orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 (X4_2 :: [X4_3])) = O4_2 := by
  rw [W4, List.map_cons, orb]; change (List.flatMap (fun x => (orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 [X4_3])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1] nb4 x.reverse p.2)) _) = _; rw [oo4_1]; decide +kernel

theorem oo4_3 : orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 (X4_1 :: [X4_2, X4_3])) = O4_3 := by
  rw [W4, List.map_cons, orb]; change (List.flatMap (fun x => (orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 [X4_2, X4_3])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1] nb4 x.reverse p.2)) _) = _; rw [oo4_2]; decide +kernel

theorem hT4 : (orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 (X4_0 :: [X4_1, X4_2, X4_3]))).filter (okc [4, 6, 3, 3]) = T4 := by
  rw [W4, List.map_cons, orb]
  change (List.flatMap (fun x => (orb [3, 3, 1, 1] nb4 [0, 0, 0, 0] (W4 [X4_1, X4_2, X4_3])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1] nb4 x.reverse p.2)) _).filter _ = _
  rw [oo4_3]
  decide +kernel

theorem wm4 : ∀ d ∈ Ds4, weightMultiplicity (CartanMatrix.D 4) ![2, 2, 0, 0] (![2, 2, 0, 0] - emb (CartanMatrix.D 4) (toZ d)) =
    (T4.map fun p => p.1 * pz non4 d p.2).sum := by
  intro d hd
  have h1 : ∀ d ∈ Ds4, d.length = 4 ∧ ∀ i : Fin 4, toZ d i ≤ toZ [4, 6, 3, 3] i := by decide +kernel
  exact weight_eval _ hC4 _ (by decide) _ I4_0 base4 non4 hR4 hs4 hl4 [3, 3, 1, 1] nb4 hnb4 [0, 0, 0, 0] rfl (by decide)
    _ (by decide) [4, 6, 3, 3] rfl (by decide) T4 hT4 (by decide +kernel) d (h1 d hd).1 (h1 d hd).2

theorem box4 : ∀ c0 ∈ List.range 5, ∀ c1 ∈ List.range 7, ∀ c2 ∈ List.range 4, ∀ c3 ∈ List.range 4, (0 : ℤ) ≤ 2 - (2 * c0 - (c1)) → (0 : ℤ) ≤ 2 - (2 * c1 - (c0 + c2 + c3)) → (0 : ℤ) ≤ 0 - (2 * c2 - (c1)) → (0 : ℤ) ≤ 0 - (2 * c3 - (c1)) → [(c0 : ℤ), (c1 : ℤ), (c2 : ℤ), (c3 : ℤ)] ∈ Ds4 := by
  decide +kernel

theorem dom4 (c : Fin 4 → ℕ) (h : ∀ i, 0 ≤ ((![2, 2, 0, 0] : Fin 4 → ℤ) - embN (CartanMatrix.D 4) c) i) :
    List.ofFn (fun i => (c i : ℤ)) ∈ Ds4 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Pi.sub_apply, embN_eq, hnb4] at h0 h1 h2 h3
  simp [nb4] at h0 h1 h2 h3
  have := box4 (c 0) (List.mem_range.2 (by omega)) (c 1) (List.mem_range.2 (by omega)) (c 2) (List.mem_range.2 (by omega)) (c 3) (List.mem_range.2 (by omega))
    (by omega) (by omega) (by omega) (by omega)
  simpa [List.ofFn_succ] using this

theorem DP4 : DomData (CartanMatrix.D 4) ![2, 2, 0, 0] Ds4 :=
  ⟨hinj4, dom4, by decide +kernel, by decide +kernel⟩

def X5_0 : List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ) := [
  ([0, 1, 2, 4, 3, 2, 1, 0], !![-1, -2, -2, -1, -1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([1, 2, 4, 3, 2, 1, 0], !![1, 2, 2, 1, 1; -1, -1, -2, -1, -1; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([2, 4, 3, 2, 1, 0], !![0, 1, 0, 0, 0; 1, 1, 2, 1, 1; -1, -1, -1, -1, -1; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([4, 3, 2, 1, 0], !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 1, 1, 1, 1, 1; -1, -1, -1, -1, 0; -1, -1, -1, 0, -1]),
  ([4, 2, 1, 0], !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 1, 1, 1, 1, 0; -1, -1, -1, 0, -1]),
  ([3, 2, 1, 0], !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; -1, -1, -1, -1, 0; 1, 1, 1, 0, 1]),
  ([2, 1, 0], !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; -1, -1, -1, 0, 0; 1, 1, 1, 1, 0; 1, 1, 1, 0, 1]),
  ([1, 0], !![0, 1, 0, 0, 0; -1, -1, 0, 0, 0; 1, 1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]),
  ([0], !![-1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]),
  ([], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])]

def X5_1 : List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ) := [
  ([1, 2, 4, 3, 2, 1], !![1, 2, 2, 1, 1; 0, -1, -2, -1, -1; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([2, 4, 3, 2, 1], !![1, 1, 0, 0, 0; 0, 1, 2, 1, 1; 0, -1, -1, -1, -1; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([4, 3, 2, 1], !![1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 1, 1, 1; 0, -1, -1, -1, 0; 0, -1, -1, 0, -1]),
  ([4, 2, 1], !![1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 1, 1, 1, 0; 0, -1, -1, 0, -1]),
  ([3, 2, 1], !![1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, -1, -1, -1, 0; 0, 1, 1, 0, 1]),
  ([2, 1], !![1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, -1, -1, 0, 0; 0, 1, 1, 1, 0; 0, 1, 1, 0, 1]),
  ([1], !![1, 1, 0, 0, 0; 0, -1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]),
  ([], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])]

def X5_2 : List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ) := [
  ([2, 4, 3, 2], !![1, 0, 0, 0, 0; 0, 1, 2, 1, 1; 0, 0, -1, -1, -1; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]),
  ([4, 3, 2], !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 1; 0, 0, -1, -1, 0; 0, 0, -1, 0, -1]),
  ([4, 2], !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 1, 0; 0, 0, -1, 0, -1]),
  ([3, 2], !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, -1, -1, 0; 0, 0, 1, 0, 1]),
  ([2], !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, -1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 1, 0, 1]),
  ([], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])]

def X5_3 : List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ) := [
  ([3], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, 1]),
  ([], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])]

def X5_4 : List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ) := [
  ([4], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, 0; 0, 0, 0, 0, -1]),
  ([], !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])]

def nb5 : Fin 5 → List (Fin 5) := ![[1], [0, 2], [1, 3, 4], [2], [2]]

def O5_1 : List (ℤ × List ℤ) := [(-1, [0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0])]

def O5_2 : List (ℤ × List ℤ) := [(1, [0, 0, 0, 1, 1]),
  (-1, [0, 0, 0, 1, 0]),
  (-1, [0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0])]

def O5_3 : List (ℤ × List ℤ) := [(1, [0, 0, 4, 3, 3]),
  (-1, [0, 0, 4, 2, 3]),
  (-1, [0, 0, 4, 3, 2]),
  (1, [0, 0, 4, 2, 2]),
  (-1, [0, 0, 3, 3, 3]),
  (1, [0, 0, 2, 2, 3]),
  (1, [0, 0, 2, 3, 2]),
  (-1, [0, 0, 1, 2, 2]),
  (1, [0, 0, 3, 1, 3]),
  (-1, [0, 0, 2, 1, 3]),
  (-1, [0, 0, 2, 0, 2]),
  (1, [0, 0, 1, 0, 2]),
  (1, [0, 0, 3, 3, 1]),
  (-1, [0, 0, 2, 2, 0]),
  (-1, [0, 0, 2, 3, 1]),
  (1, [0, 0, 1, 2, 0]),
  (-1, [0, 0, 3, 1, 1]),
  (1, [0, 0, 2, 1, 0]),
  (1, [0, 0, 2, 0, 1]),
  (-1, [0, 0, 1, 0, 0]),
  (1, [0, 0, 0, 1, 1]),
  (-1, [0, 0, 0, 1, 0]),
  (-1, [0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0])]

def O5_4 : List (ℤ × List ℤ) := [(1, [0, 10, 14, 8, 8]),
  (-1, [0, 10, 14, 8, 7]),
  (-1, [0, 10, 14, 7, 8]),
  (1, [0, 10, 14, 7, 7]),
  (-1, [0, 10, 13, 8, 8]),
  (1, [0, 10, 12, 8, 7]),
  (1, [0, 10, 12, 7, 8]),
  (-1, [0, 10, 11, 7, 7]),
  (1, [0, 10, 13, 8, 6]),
  (-1, [0, 10, 12, 8, 6]),
  (-1, [0, 10, 12, 7, 5]),
  (1, [0, 10, 11, 7, 5]),
  (1, [0, 10, 13, 6, 8]),
  (-1, [0, 10, 12, 5, 7]),
  (-1, [0, 10, 12, 6, 8]),
  (1, [0, 10, 11, 5, 7]),
  (-1, [0, 10, 13, 6, 6]),
  (1, [0, 10, 12, 5, 6]),
  (1, [0, 10, 12, 6, 5]),
  (-1, [0, 10, 11, 5, 5]),
  (1, [0, 10, 10, 6, 6]),
  (-1, [0, 10, 10, 5, 6]),
  (-1, [0, 10, 10, 6, 5]),
  (1, [0, 10, 10, 5, 5]),
  (-1, [0, 7, 14, 8, 8]),
  (1, [0, 7, 14, 8, 7]),
  (1, [0, 7, 14, 7, 8]),
  (-1, [0, 7, 14, 7, 7]),
  (1, [0, 6, 13, 8, 8]),
  (-1, [0, 5, 12, 8, 7]),
  (-1, [0, 5, 12, 7, 8]),
  (1, [0, 4, 11, 7, 7]),
  (-1, [0, 6, 13, 8, 6]),
  (1, [0, 5, 12, 8, 6]),
  (1, [0, 5, 12, 7, 5]),
  (-1, [0, 4, 11, 7, 5]),
  (-1, [0, 6, 13, 6, 8]),
  (1, [0, 5, 12, 5, 7]),
  (1, [0, 5, 12, 6, 8]),
  (-1, [0, 4, 11, 5, 7]),
  (1, [0, 6, 13, 6, 6]),
  (-1, [0, 5, 12, 5, 6]),
  (-1, [0, 5, 12, 6, 5]),
  (1, [0, 4, 11, 5, 5]),
  (-1, [0, 3, 10, 6, 6]),
  (1, [0, 3, 10, 5, 6]),
  (1, [0, 3, 10, 6, 5]),
  (-1, [0, 3, 10, 5, 5]),
  (1, [0, 7, 10, 8, 8]),
  (-1, [0, 7, 9, 8, 7]),
  (-1, [0, 7, 9, 7, 8]),
  (1, [0, 7, 8, 7, 7]),
  (-1, [0, 6, 10, 8, 8]),
  (1, [0, 5, 9, 8, 7]),
  (1, [0, 5, 9, 7, 8]),
  (-1, [0, 4, 8, 7, 7]),
  (1, [0, 6, 8, 8, 6]),
  (-1, [0, 5, 8, 8, 6]),
  (-1, [0, 5, 6, 7, 5]),
  (1, [0, 4, 6, 7, 5]),
  (1, [0, 6, 8, 6, 8]),
  (-1, [0, 5, 6, 5, 7]),
  (-1, [0, 5, 8, 6, 8]),
  (1, [0, 4, 6, 5, 7]),
  (-1, [0, 6, 6, 6, 6]),
  (1, [0, 5, 5, 5, 6]),
  (1, [0, 5, 5, 6, 5]),
  (-1, [0, 4, 4, 5, 5]),
  (1, [0, 3, 6, 6, 6]),
  (-1, [0, 3, 5, 5, 6]),
  (-1, [0, 3, 5, 6, 5]),
  (1, [0, 3, 4, 5, 5]),
  (-1, [0, 7, 10, 3, 8]),
  (1, [0, 7, 9, 2, 7]),
  (1, [0, 7, 9, 3, 8]),
  (-1, [0, 7, 8, 2, 7]),
  (1, [0, 6, 10, 3, 8]),
  (-1, [0, 5, 9, 2, 7]),
  (-1, [0, 5, 9, 3, 8]),
  (1, [0, 4, 8, 2, 7]),
  (-1, [0, 6, 8, 1, 6]),
  (1, [0, 5, 8, 1, 6]),
  (1, [0, 5, 6, 0, 5]),
  (-1, [0, 4, 6, 0, 5]),
  (-1, [0, 6, 8, 3, 8]),
  (1, [0, 5, 6, 2, 7]),
  (1, [0, 5, 8, 3, 8]),
  (-1, [0, 4, 6, 2, 7]),
  (1, [0, 6, 6, 1, 6]),
  (-1, [0, 5, 5, 1, 6]),
  (-1, [0, 5, 5, 0, 5]),
  (1, [0, 4, 4, 0, 5]),
  (-1, [0, 3, 6, 1, 6]),
  (1, [0, 3, 5, 1, 6]),
  (1, [0, 3, 5, 0, 5]),
  (-1, [0, 3, 4, 0, 5]),
  (-1, [0, 7, 10, 8, 3]),
  (1, [0, 7, 9, 8, 3]),
  (1, [0, 7, 9, 7, 2]),
  (-1, [0, 7, 8, 7, 2]),
  (1, [0, 6, 10, 8, 3]),
  (-1, [0, 5, 9, 8, 3]),
  (-1, [0, 5, 9, 7, 2]),
  (1, [0, 4, 8, 7, 2]),
  (-1, [0, 6, 8, 8, 3]),
  (1, [0, 5, 8, 8, 3]),
  (1, [0, 5, 6, 7, 2]),
  (-1, [0, 4, 6, 7, 2]),
  (-1, [0, 6, 8, 6, 1]),
  (1, [0, 5, 6, 5, 0]),
  (1, [0, 5, 8, 6, 1]),
  (-1, [0, 4, 6, 5, 0]),
  (1, [0, 6, 6, 6, 1]),
  (-1, [0, 5, 5, 5, 0]),
  (-1, [0, 5, 5, 6, 1]),
  (1, [0, 4, 4, 5, 0]),
  (-1, [0, 3, 6, 6, 1]),
  (1, [0, 3, 5, 5, 0]),
  (1, [0, 3, 5, 6, 1]),
  (-1, [0, 3, 4, 5, 0]),
  (1, [0, 7, 10, 3, 3]),
  (-1, [0, 7, 9, 2, 3]),
  (-1, [0, 7, 9, 3, 2]),
  (1, [0, 7, 8, 2, 2]),
  (-1, [0, 6, 10, 3, 3]),
  (1, [0, 5, 9, 2, 3]),
  (1, [0, 5, 9, 3, 2]),
  (-1, [0, 4, 8, 2, 2]),
  (1, [0, 6, 8, 1, 3]),
  (-1, [0, 5, 8, 1, 3]),
  (-1, [0, 5, 6, 0, 2]),
  (1, [0, 4, 6, 0, 2]),
  (1, [0, 6, 8, 3, 1]),
  (-1, [0, 5, 6, 2, 0]),
  (-1, [0, 5, 8, 3, 1]),
  (1, [0, 4, 6, 2, 0]),
  (-1, [0, 6, 6, 1, 1]),
  (1, [0, 5, 5, 1, 0]),
  (1, [0, 5, 5, 0, 1]),
  (-1, [0, 4, 4, 0, 0]),
  (1, [0, 3, 6, 1, 1]),
  (-1, [0, 3, 5, 1, 0]),
  (-1, [0, 3, 5, 0, 1]),
  (1, [0, 3, 4, 0, 0]),
  (-1, [0, 7, 4, 3, 3]),
  (1, [0, 7, 4, 2, 3]),
  (1, [0, 7, 4, 3, 2]),
  (-1, [0, 7, 4, 2, 2]),
  (1, [0, 6, 3, 3, 3]),
  (-1, [0, 5, 2, 2, 3]),
  (-1, [0, 5, 2, 3, 2]),
  (1, [0, 4, 1, 2, 2]),
  (-1, [0, 6, 3, 1, 3]),
  (1, [0, 5, 2, 1, 3]),
  (1, [0, 5, 2, 0, 2]),
  (-1, [0, 4, 1, 0, 2]),
  (-1, [0, 6, 3, 3, 1]),
  (1, [0, 5, 2, 2, 0]),
  (1, [0, 5, 2, 3, 1]),
  (-1, [0, 4, 1, 2, 0]),
  (1, [0, 6, 3, 1, 1]),
  (-1, [0, 5, 2, 1, 0]),
  (-1, [0, 5, 2, 0, 1]),
  (1, [0, 4, 1, 0, 0]),
  (-1, [0, 3, 0, 1, 1]),
  (1, [0, 3, 0, 1, 0]),
  (1, [0, 3, 0, 0, 1]),
  (-1, [0, 3, 0, 0, 0]),
  (1, [0, 0, 4, 3, 3]),
  (-1, [0, 0, 4, 2, 3]),
  (-1, [0, 0, 4, 3, 2]),
  (1, [0, 0, 4, 2, 2]),
  (-1, [0, 0, 3, 3, 3]),
  (1, [0, 0, 2, 2, 3]),
  (1, [0, 0, 2, 3, 2]),
  (-1, [0, 0, 1, 2, 2]),
  (1, [0, 0, 3, 1, 3]),
  (-1, [0, 0, 2, 1, 3]),
  (-1, [0, 0, 2, 0, 2]),
  (1, [0, 0, 1, 0, 2]),
  (1, [0, 0, 3, 3, 1]),
  (-1, [0, 0, 2, 2, 0]),
  (-1, [0, 0, 2, 3, 1]),
  (1, [0, 0, 1, 2, 0]),
  (-1, [0, 0, 3, 1, 1]),
  (1, [0, 0, 2, 1, 0]),
  (1, [0, 0, 2, 0, 1]),
  (-1, [0, 0, 1, 0, 0]),
  (1, [0, 0, 0, 1, 1]),
  (-1, [0, 0, 0, 1, 0]),
  (-1, [0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0])]

def T5 : List (ℤ × List ℤ) := [(1, [3, 6, 0, 1, 1]),
  (-1, [3, 6, 0, 1, 0]),
  (-1, [3, 6, 0, 0, 1]),
  (1, [3, 6, 0, 0, 0]),
  (-1, [3, 0, 4, 3, 3]),
  (1, [3, 0, 4, 2, 3]),
  (1, [3, 0, 4, 3, 2]),
  (-1, [3, 0, 4, 2, 2]),
  (1, [3, 0, 3, 3, 3]),
  (-1, [3, 0, 2, 2, 3]),
  (-1, [3, 0, 2, 3, 2]),
  (1, [3, 0, 1, 2, 2]),
  (-1, [3, 0, 3, 1, 3]),
  (1, [3, 0, 2, 1, 3]),
  (1, [3, 0, 2, 0, 2]),
  (-1, [3, 0, 1, 0, 2]),
  (-1, [3, 0, 3, 3, 1]),
  (1, [3, 0, 2, 2, 0]),
  (1, [3, 0, 2, 3, 1]),
  (-1, [3, 0, 1, 2, 0]),
  (1, [3, 0, 3, 1, 1]),
  (-1, [3, 0, 2, 1, 0]),
  (-1, [3, 0, 2, 0, 1]),
  (1, [3, 0, 1, 0, 0]),
  (-1, [3, 0, 0, 1, 1]),
  (1, [3, 0, 0, 1, 0]),
  (1, [3, 0, 0, 0, 1]),
  (-1, [3, 0, 0, 0, 0]),
  (-1, [0, 5, 6, 0, 2]),
  (1, [0, 4, 6, 0, 2]),
  (-1, [0, 5, 6, 2, 0]),
  (1, [0, 4, 6, 2, 0]),
  (-1, [0, 6, 6, 1, 1]),
  (1, [0, 5, 5, 1, 0]),
  (1, [0, 5, 5, 0, 1]),
  (-1, [0, 4, 4, 0, 0]),
  (1, [0, 3, 6, 1, 1]),
  (-1, [0, 3, 5, 1, 0]),
  (-1, [0, 3, 5, 0, 1]),
  (1, [0, 3, 4, 0, 0]),
  (1, [0, 6, 3, 3, 3]),
  (-1, [0, 5, 2, 2, 3]),
  (-1, [0, 5, 2, 3, 2]),
  (1, [0, 4, 1, 2, 2]),
  (-1, [0, 6, 3, 1, 3]),
  (1, [0, 5, 2, 1, 3]),
  (1, [0, 5, 2, 0, 2]),
  (-1, [0, 4, 1, 0, 2]),
  (-1, [0, 6, 3, 3, 1]),
  (1, [0, 5, 2, 2, 0]),
  (1, [0, 5, 2, 3, 1]),
  (-1, [0, 4, 1, 2, 0]),
  (1, [0, 6, 3, 1, 1]),
  (-1, [0, 5, 2, 1, 0]),
  (-1, [0, 5, 2, 0, 1]),
  (1, [0, 4, 1, 0, 0]),
  (-1, [0, 3, 0, 1, 1]),
  (1, [0, 3, 0, 1, 0]),
  (1, [0, 3, 0, 0, 1]),
  (-1, [0, 3, 0, 0, 0]),
  (1, [0, 0, 4, 3, 3]),
  (-1, [0, 0, 4, 2, 3]),
  (-1, [0, 0, 4, 3, 2]),
  (1, [0, 0, 4, 2, 2]),
  (-1, [0, 0, 3, 3, 3]),
  (1, [0, 0, 2, 2, 3]),
  (1, [0, 0, 2, 3, 2]),
  (-1, [0, 0, 1, 2, 2]),
  (1, [0, 0, 3, 1, 3]),
  (-1, [0, 0, 2, 1, 3]),
  (-1, [0, 0, 2, 0, 2]),
  (1, [0, 0, 1, 0, 2]),
  (1, [0, 0, 3, 3, 1]),
  (-1, [0, 0, 2, 2, 0]),
  (-1, [0, 0, 2, 3, 1]),
  (1, [0, 0, 1, 2, 0]),
  (-1, [0, 0, 3, 1, 1]),
  (1, [0, 0, 2, 1, 0]),
  (1, [0, 0, 2, 0, 1]),
  (-1, [0, 0, 1, 0, 0]),
  (1, [0, 0, 0, 1, 1]),
  (-1, [0, 0, 0, 1, 0]),
  (-1, [0, 0, 0, 0, 1]),
  (1, [0, 0, 0, 0, 0])]

def non5 : List (List ℕ) := [[1, 2, 2, 1, 1], [1, 1, 2, 1, 1], [0, 1, 2, 1, 1], [1, 1, 1, 1, 1], [0, 1, 1, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 0], [0, 0, 1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [1, 1, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 1, 1, 0, 0], [1, 1, 0, 0, 0]]

def base5 : List (List ℕ) := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

def RW5 : List (Fin 5 → ℤ) := [![0, 1, 0, 0, 0], ![1, -1, 1, 0, 0], ![-1, 0, 1, 0, 0], ![1, 0, -1, 1, 1], ![-1, 1, -1, 1, 1], ![1, 0, 0, -1, 1], ![1, 0, 0, 1, -1], ![0, -1, 0, 1, 1], ![-1, 1, 0, -1, 1], ![-1, 1, 0, 1, -1], ![1, 0, 1, -1, -1], ![0, -1, 1, -1, 1], ![0, -1, 1, 1, -1], ![-1, 1, 1, -1, -1], ![1, 1, -1, 0, 0], ![2, -1, 0, 0, 0], ![-1, 2, -1, 0, 0], ![0, -1, 2, -1, -1], ![0, 0, -1, 2, 0], ![0, 0, -1, 0, 2]]

def Ds5 : List (List ℤ) := [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [1, 2, 1, 0, 0], [2, 2, 0, 0, 0], [2, 2, 1, 0, 0], [0, 2, 2, 1, 1], [1, 2, 2, 1, 1], [2, 2, 2, 1, 1], [2, 3, 2, 0, 1], [2, 3, 2, 1, 0], [2, 3, 2, 1, 1], [3, 4, 3, 1, 1], [2, 4, 4, 2, 2], [3, 4, 4, 2, 2], [4, 6, 6, 3, 3]]

def Ks5 : List ℤ := [1, 1, 1, 2, 3, 3, 4, 3, 10, 13, 6, 6, 19, 27, 44, 59, 110]

def As5 : List ℤ := [1, 0, 0, 1, 1, 1, 0, 2, 5, 2, 2, 2, 2, 8, 25, 7, 51]

theorem D5_eq : CartanMatrix.D 5 = !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, -1; 0, 0, -1, 2, 0; 0, 0, -1, 0, 2] := by decide

theorem hC5 : ∀ i, CartanMatrix.D 5 i i = 2 := by decide

theorem hinj5 : Function.Injective (emb (CartanMatrix.D 5)) :=
  emb_inj _ !![4, 4, 4, 2, 2; 4, 8, 8, 4, 4; 4, 8, 12, 6, 6; 2, 4, 6, 5, 3; 2, 4, 6, 3, 5] 4 (by norm_num) (by decide)

theorem hnb5 : ∀ i, ∀ c : Fin 5 → ℤ, emb (CartanMatrix.D 5) c i = 2 * c i - ((nb5 i).map c).sum := by
  intro i c
  rw [D5_eq]
  fin_cases i <;> simp [emb, Fin.sum_univ_succ, nb5] <;> ring

theorem hs5 (b : Fin 5 → ℕ) : (Sol base5 b).Finite ∧ (Sol base5 b).ncard = 1 := by
  have h : Sol base5 b = {(b : Fin base5.length → ℕ)} := by
    ext c
    change (∑ j : Fin 5, c j • (toN (base5.get j) : Fin 5 → ℕ) = b) ↔ c = b
    have e : (∑ j : Fin 5, c j • (toN (base5.get j) : Fin 5 → ℕ)) = c := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_succ, toN, base5]
    rw [e]
    exact Iff.rfl
  rw [h]
  exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩

theorem hl5 : ∀ r ∈ non5, r.length = 5 ∧ ∃ i : Fin 5, 1 ≤ toN r i := by decide +kernel

theorem hR5 : RootData (CartanMatrix.D 5) (non5 ++ base5) :=
  rootData_of _ hC5 _ RW5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hinj5 (by decide +kernel)

theorem chk5_0 : chk (CartanMatrix.D 5) X5_0 = true := by decide +kernel

theorem chk5_1 : chk (CartanMatrix.D 5) X5_1 = true := by decide +kernel

theorem chk5_2 : chk (CartanMatrix.D 5) X5_2 = true := by decide +kernel

theorem chk5_3 : chk (CartanMatrix.D 5) X5_3 = true := by decide +kernel

theorem chk5_4 : chk (CartanMatrix.D 5) X5_4 = true := by decide +kernel

def W5 (l : List (List (List (Fin 5) × Matrix (Fin 5) (Fin 5) ℤ))) : List (List (List (Fin 5))) := l.map (List.map Prod.fst)

theorem I5_5 : Inv (CartanMatrix.D 5) [] (prodW (W5 [])) := inv_nil _

theorem I5_4 : Inv (CartanMatrix.D 5) [4] (prodW (W5 (X5_4 :: []))) :=
  inv_step _ hC5 [] [4] (W5 []) I5_5 4 X5_4 chk5_4 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]) (by decide +kernel)) (by decide +kernel)

theorem I5_3 : Inv (CartanMatrix.D 5) [3, 4] (prodW (W5 (X5_3 :: [X5_4]))) :=
  inv_step _ hC5 [4] [3, 4] (W5 [X5_4]) I5_4 3 X5_3 chk5_3 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X5_4] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk5_4]) (by decide +kernel)) (by decide +kernel)

theorem I5_2 : Inv (CartanMatrix.D 5) [2, 3, 4] (prodW (W5 (X5_2 :: [X5_3, X5_4]))) :=
  inv_step _ hC5 [3, 4] [2, 3, 4] (W5 [X5_3, X5_4]) I5_3 2 X5_2 chk5_2 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X5_3, X5_4] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk5_3, chk5_4]) (by decide +kernel)) (by decide +kernel)

theorem I5_1 : Inv (CartanMatrix.D 5) [1, 2, 3, 4] (prodW (W5 (X5_1 :: [X5_2, X5_3, X5_4]))) :=
  inv_step _ hC5 [2, 3, 4] [1, 2, 3, 4] (W5 [X5_2, X5_3, X5_4]) I5_2 1 X5_1 chk5_1 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X5_2, X5_3, X5_4] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk5_2, chk5_3, chk5_4]) (by decide +kernel)) (by decide +kernel)

theorem I5_0 : Inv (CartanMatrix.D 5) [0, 1, 2, 3, 4] (prodW (W5 (X5_0 :: [X5_1, X5_2, X5_3, X5_4]))) :=
  inv_step _ hC5 [1, 2, 3, 4] [0, 1, 2, 3, 4] (W5 [X5_1, X5_2, X5_3, X5_4]) I5_1 0 X5_0 chk5_0 (by decide +kernel) (by decide +kernel)
    (fix_of _ _ [X5_1, X5_2, X5_3, X5_4] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, chk5_1, chk5_2, chk5_3, chk5_4]) (by decide +kernel)) (by decide +kernel)

theorem oo5_1 : orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 (X5_4 :: [])) = O5_1 := by
  decide +kernel

theorem oo5_2 : orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 (X5_3 :: [X5_4])) = O5_2 := by
  rw [W5, List.map_cons, orb]; change (List.flatMap (fun x => (orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 [X5_4])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1, 1] nb5 x.reverse p.2)) _) = _; rw [oo5_1]; decide +kernel

theorem oo5_3 : orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 (X5_2 :: [X5_3, X5_4])) = O5_3 := by
  rw [W5, List.map_cons, orb]; change (List.flatMap (fun x => (orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 [X5_3, X5_4])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1, 1] nb5 x.reverse p.2)) _) = _; rw [oo5_2]; decide +kernel

theorem oo5_4 : orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 (X5_1 :: [X5_2, X5_3, X5_4])) = O5_4 := by
  rw [W5, List.map_cons, orb]; change (List.flatMap (fun x => (orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 [X5_2, X5_3, X5_4])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1, 1] nb5 x.reverse p.2)) _) = _; rw [oo5_3]; decide +kernel

theorem hT5 : (orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 (X5_0 :: [X5_1, X5_2, X5_3, X5_4]))).filter (okc [4, 6, 6, 3, 3]) = T5 := by
  rw [W5, List.map_cons, orb]
  change (List.flatMap (fun x => (orb [3, 3, 1, 1, 1] nb5 [0, 0, 0, 0, 0] (W5 [X5_1, X5_2, X5_3, X5_4])).map fun p => (sgn x * p.1, actR [3, 3, 1, 1, 1] nb5 x.reverse p.2)) _).filter _ = _
  rw [oo5_4]
  decide +kernel

theorem wm5 : ∀ d ∈ Ds5, weightMultiplicity (CartanMatrix.D 5) ![2, 2, 0, 0, 0] (![2, 2, 0, 0, 0] - emb (CartanMatrix.D 5) (toZ d)) =
    (T5.map fun p => p.1 * pz non5 d p.2).sum := by
  intro d hd
  have h1 : ∀ d ∈ Ds5, d.length = 5 ∧ ∀ i : Fin 5, toZ d i ≤ toZ [4, 6, 6, 3, 3] i := by decide +kernel
  exact weight_eval _ hC5 _ (by decide) _ I5_0 base5 non5 hR5 hs5 hl5 [3, 3, 1, 1, 1] nb5 hnb5 [0, 0, 0, 0, 0] rfl (by decide)
    _ (by decide) [4, 6, 6, 3, 3] rfl (by decide) T5 hT5 (by decide +kernel) d (h1 d hd).1 (h1 d hd).2

theorem box5 : ∀ c0 ∈ List.range 5, ∀ c1 ∈ List.range 7, ∀ c2 ∈ List.range 7, ∀ c3 ∈ List.range 4, ∀ c4 ∈ List.range 4, (0 : ℤ) ≤ 2 - (2 * c0 - (c1)) → (0 : ℤ) ≤ 2 - (2 * c1 - (c0 + c2)) → (0 : ℤ) ≤ 0 - (2 * c2 - (c1 + c3 + c4)) → (0 : ℤ) ≤ 0 - (2 * c3 - (c2)) → (0 : ℤ) ≤ 0 - (2 * c4 - (c2)) → [(c0 : ℤ), (c1 : ℤ), (c2 : ℤ), (c3 : ℤ), (c4 : ℤ)] ∈ Ds5 := by
  decide +kernel

theorem dom5 (c : Fin 5 → ℕ) (h : ∀ i, 0 ≤ ((![2, 2, 0, 0, 0] : Fin 5 → ℤ) - embN (CartanMatrix.D 5) c) i) :
    List.ofFn (fun i => (c i : ℤ)) ∈ Ds5 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [Pi.sub_apply, embN_eq, hnb5] at h0 h1 h2 h3 h4
  simp [nb5] at h0 h1 h2 h3 h4
  have := box5 (c 0) (List.mem_range.2 (by omega)) (c 1) (List.mem_range.2 (by omega)) (c 2) (List.mem_range.2 (by omega)) (c 3) (List.mem_range.2 (by omega)) (c 4) (List.mem_range.2 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa [List.ofFn_succ] using this

theorem DP5 : DomData (CartanMatrix.D 5) ![2, 2, 0, 0, 0] Ds5 :=
  ⟨hinj5, dom5, by decide +kernel, by decide +kernel⟩

def A5 (μ : Fin 5 → ℤ) : ℤ :=
  ((Ds5.zip As5).map fun p => if μ = ![2, 2, 0, 0, 0] - emb (CartanMatrix.D 5) (toZ p.1) then p.2 else 0).sum

theorem exp5 : IsAtomicExpansion (CartanMatrix.D 5) ![2, 2, 0, 0, 0] A5 := by
  rw [expansion_iff DP5]
  intro d hd
  rw [wm5 d hd]
  revert d
  decide +kernel

theorem exp4 : IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] exampleCoeff := by
  rw [expansion_iff DP4]
  intro d hd
  rw [wm4 d hd]
  revert d
  decide +kernel

theorem uniq4 (A : (Fin 4 → ℤ) → ℤ) (hA : IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] A) :
    A ![0, 1, 0, 0] = -3 := by
  rw [expansion_iff DP4] at hA
  have h1 := hA [3, 4, 2, 2] (by decide)
  have h2 := hA [2, 4, 2, 2] (by decide)
  have h3 := hA [3, 4, 1, 2] (by decide)
  have h4 := hA [3, 4, 2, 1] (by decide)
  have h5 := hA [2, 3, 1, 1] (by decide)
  rw [wm4 _ (by decide), show (T4.map fun p => p.1 * pz non4 [3, 4, 2, 2] p.2).sum = 31 by decide +kernel] at h1
  rw [wm4 _ (by decide), show (T4.map fun p => p.1 * pz non4 [2, 4, 2, 2] p.2).sum = 24 by decide +kernel] at h2
  rw [wm4 _ (by decide), show (T4.map fun p => p.1 * pz non4 [3, 4, 1, 2] p.2).sum = 18 by decide +kernel] at h3
  rw [wm4 _ (by decide), show (T4.map fun p => p.1 * pz non4 [3, 4, 2, 1] p.2).sum = 18 by decide +kernel] at h4
  rw [wm4 _ (by decide), show (T4.map fun p => p.1 * pz non4 [2, 3, 1, 1] p.2).sum = 13 by decide +kernel] at h5
  have hw : (![2, 2, 0, 0] : Fin 4 → ℤ) - emb (CartanMatrix.D 4) (toZ [3, 4, 2, 2]) = ![0, 1, 0, 0] := by
    decide +kernel
  rw [← hw]
  generalize hB : (fun e : List ℤ => A (![2, 2, 0, 0] - emb (CartanMatrix.D 4) (toZ e))) = B
  have hB' : ∀ e : List ℤ, A (![2, 2, 0, 0] - emb (CartanMatrix.D 4) (toZ e)) = B e := fun e => congrFun hB e
  simp only [hB'] at h1 h2 h3 h4 h5 ⊢
  simp [Ds4, Fin.forall_fin_succ, toZ] at h1 h2 h3 h4 h5
  linarith

theorem final :
    IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] exampleCoeff ∧
    (∀ A, IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] A → A ![0, 1, 0, 0] = -3) ∧
    ¬ HasAtomicDecomposition (CartanMatrix.D 4) ![2, 2, 0, 0] ∧
    ¬ HasTAtomicDecomposition (CartanMatrix.D 4) ![2, 2, 0, 0] ∧
    HasAtomicDecomposition (CartanMatrix.D 5) ![2, 2, 0, 0, 0] := by
  have hmem : (![0, 1, 0, 0] : Fin 4 → ℤ) ∈ dominantBelow (CartanMatrix.D 4) ![2, 2, 0, 0] := by
    rw [dom_iff DP4]
    decide +kernel
  refine ⟨exp4, uniq4, ?_, ?_, A5, exp5, ?_⟩
  · rintro ⟨A, hA, hpos⟩
    have h1 := uniq4 A hA
    have h2 := hpos _ hmem
    omega
  · rintro ⟨A, hA, hpos⟩
    have h1 : (A ![0, 1, 0, 0]).eval 1 = -3 := uniq4 _ (eval_one_expansion (dom_finite DP4) A hA)
    have h2 := eval_one_nonneg _ (hpos _ hmem)
    omega
  · intro μ hμ
    rw [dom_iff DP5] at hμ
    revert μ
    decide +kernel

end P1809

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262_c2.main := P1809.final
