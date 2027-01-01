import OMAStatements.S_oeis_a362861
import Mathlib

/-!
# Zhi-Wei Sun's fixed-base distinct-summand conjectures in OEIS A362861

The final theorem proves both clauses of Conjecture 1(i), proposed May 5, 2023.
The independent `three_seven` theorem proves the distinct-summand clause of 1(ii).
The finite checks use a proved subset-sum bit recurrence. Disjoint geometric
rows of distinct summands extend the verified intervals without bound.
https://oeis.org/A362861
-/

/-! A contiguous interval of subsums extends along disjoint geometric rows. -/

namespace SunDistinctPowers

def RepIn (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, P x) ∧ ∑ x ∈ s, x = n

def Covers (P : ℕ → Prop) (L W : ℕ) : Prop := ∀ n, L≤n → n≤L+W → RepIn P n

theorem RepIn.mono {P Q : ℕ → Prop} {n : ℕ} (h : RepIn P n) (hp : ∀ x, P x → Q x) :
    RepIn Q n := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun x hx => hp x (hs x hx),he⟩

private theorem add_row {P : ℕ → Prop} {L W : ℕ} (seed : Covers P L W) (r : Finset ℕ)
    (fresh : ∀ x∈r, ¬ P x) (small : ∀ x∈r, x≤W+1) :
    Covers (fun x => P x ∨ x∈r) L (W+∑ x∈r,x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero, Finset.notMem_empty, or_false] using seed
  | @insert x r hx ih =>
    have hi := ih (fun y hy => fresh y (Finset.mem_insert_of_mem hy))
      (fun y hy => small y (Finset.mem_insert_of_mem hy))
    intro n hn htop
    rw [Finset.sum_insert hx] at htop
    by_cases fixed : n ≤ L+(W+∑ y∈r,y)
    · exact (hi n hn fixed).mono fun y hy => hy.imp_right Finset.mem_insert_of_mem
    · have hsm := small x (Finset.mem_insert_self x r)
      obtain ⟨s,hs,he⟩ := hi (n-x) (by omega) (by omega)
      have hxs : x ∉ s := fun h => (hs x h).elim (fresh x (Finset.mem_insert_self x r)) hx
      refine ⟨insert x s, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact (hs y hy).imp_right Finset.mem_insert_of_mem
      · rw [Finset.sum_insert hxs, he]; omega

end SunDistinctPowers

namespace SunFixedOdd
open SunDistinctPowers

def Good (k m n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ v∈s, ∃ a b : ℕ, v=k^a+m^b) ∧ ∑ v∈s,v=2*n

def exceptions : Finset ℕ := {2,7,10,11,12,27,35,50,51,52,55,60,135,255}

def normTerm (k m x : ℕ) : Prop := ∃ a b : ℕ, 2*x=k^a+m^b

theorem good_of_norm {k m n} (h : RepIn (normTerm k m) n) : Good k m n := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s.image (2*·),?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact hs x hx
  · rw [Finset.sum_image (fun a _ b _ hh => by omega), ←Finset.mul_sum, he]

/-- Bit `n` records whether a subset of the supplied distinct denominations sums to `n`. -/
def coinBits : List ℕ → ℕ
  | [] => 1
  | x::xs => let prev := coinBits xs; prev ||| (prev <<< x)

theorem bits_iff {ds : List ℕ} (nd : ds.Nodup) (n : ℕ) :
    (coinBits ds).testBit n = true ↔ RepIn (fun x => x∈ds) n := by
  induction ds generalizing n with
  | nil =>
    rw [coinBits,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨∅,by simp,by simp⟩
    · rintro ⟨s,hs,he⟩
      have hh : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
      simpa [hh] using he.symm
  | cons x ds ih =>
    obtain ⟨hx,hds⟩ := List.nodup_cons.mp nd
    rw [coinBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih hds,ih hds]
    constructor
    · rintro (hh|⟨hle,s,hs,he⟩)
      · exact hh.mono fun y hy => List.mem_cons_of_mem _ hy
      · have hn : x∉s := fun h => hx (hs x h)
        refine ⟨insert x s,?_,?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl|ho
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs y ho)
        · rw [Finset.sum_insert hn,he]; omega
    · rintro ⟨s,hs,he⟩
      by_cases hh : x∈s
      · have hsum := Finset.sum_erase_add s (fun y => y) hh
        refine Or.inr ⟨by omega,s.erase x,?_,by omega⟩
        intro y hy
        have hE := Finset.mem_erase.mp hy
        exact (List.mem_cons.mp (hs y hE.2)).resolve_left hE.1
      · refine Or.inl ⟨s,?_,he⟩
        intro y hy
        exact (List.mem_cons.mp (hs y hy)).resolve_left (fun h => hh (h ▸ hy))

end SunFixedOdd

namespace SunFixedOdd
open SunDistinctPowers

def coins (k m g u v : ℕ) : List ℕ :=
  ((List.range u).flatMap (fun a => (List.range v).map fun b => (k^a+m^b)/g)).dedup

theorem coins_nd (k m g u v : ℕ) : (coins k m g u v).Nodup := List.nodup_dedup _

theorem mem_coins {k m g u v x : ℕ} : x∈coins k m g u v ↔
    ∃ a<u, ∃ b<v, (k^a+m^b)/g=x := by simp [coins]

theorem coins_give {k m u v x : ℕ} (hk : Odd k) (hm : Odd m) (hx : x∈coins k m 2 u v) :
    normTerm k m x := by
  obtain ⟨a,_,b,_,rfl⟩ := mem_coins.mp hx
  exact ⟨a,b,Nat.mul_div_cancel' ((hk.pow.add_odd hm.pow).two_dvd)⟩

private def seedOK (ds : List ℕ) (L W : ℕ) : Bool :=
  (List.range (W+1)).all fun j => (coinBits ds).testBit (L+j)

theorem checked_seed {k m u v A L W : ℕ} (hk : Odd k) (hm : Odd m)
    (bound : (coins k m 2 u v).all (fun x => decide (2*x<k^A+1)) = true)
    (h : seedOK (coins k m 2 u v) L W = true) :
    Covers (fun x => normTerm k m x ∧ 2*x<k^A+1) L W := by
  intro n hn ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply ((bits_iff (coins_nd k m 2 u v) _).mp _).mono
  · intro x hx
    exact ⟨coins_give hk hm hx, of_decide_eq_true (List.all_eq_true.mp bound x hx)⟩
  · exact List.all_eq_true.mp h j (List.mem_range.mpr (by omega))

theorem five_seed : Covers (fun x => normTerm 5 5 x ∧ 2*x<5^5+1) 256 1831 :=
  checked_seed (u:=5) (v:=5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem ternary_seed : Covers (fun x => normTerm 3 3 x ∧ 2*x<3^2+1) 0 6 :=
  checked_seed (u:=2) (v:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem mixed_seed : Covers (fun x => normTerm 3 7 x ∧ 2*x<3^3+1) 0 20 :=
  checked_seed (u:=3) (v:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exceptional_bounds {n : ℕ} (he : n∈exceptions) : n<256 := by
  have h : ∀ x∈exceptions, x<256 := by decide +kernel
  exact h n he

theorem small_five {n : ℕ} (hn : n<256) (he : n∉exceptions) : Good 5 5 n := by
  have h : (List.range 256).all (fun t => decide (t∈exceptions) ||
      (coinBits (coins 5 5 2 5 5)).testBit t) = true := by decide +kernel
  have hh := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  exact good_of_norm (((bits_iff (coins_nd _ _ _ _ _) _).mp (hh.resolve_left he)).mono
    (fun _ hx => coins_give (by decide) (by decide) hx))

theorem no_exception {n : ℕ} (he : n∈exceptions) : ¬Good 5 5 n := by
  have hbad : ∀ t∈exceptions, (coinBits (coins 5 5 1 5 5)).testBit (2*t)=false := by decide +kernel
  have hl := exceptional_bounds he
  rintro ⟨s,hs,hsum⟩
  have hrep : RepIn (fun x => x∈coins 5 5 1 5 5) (2*n) := by
    refine ⟨s,?_,hsum⟩
    intro x hx
    obtain ⟨a,b,heq⟩ := hs x hx
    have hu : x≤∑ i∈s,i := Finset.single_le_sum (fun i _ => Nat.zero_le i) hx
    have cut {i : ℕ} (h : 5^i≤x) : i<5 := by
      by_contra! hbig
      have := Nat.pow_le_pow_right (by decide : 0<5) hbig
      norm_num at this
      omega
    exact mem_coins.mpr ⟨a,cut (by rw [heq]; exact Nat.le_add_right _ _),
      b,cut (by rw [heq]; exact Nat.le_add_left _ _),by simpa using heq.symm⟩
  have ht := (bits_iff (coins_nd 5 5 1 5 5) _).mpr hrep
  rw [hbad n he] at ht
  contradiction

end SunFixedOdd

namespace SunFixedOdd
open SunDistinctPowers

theorem complete_fixed {k m A L W : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (ho : Odd k) (ho' : Odd m)
    (separated : m^(k-2)<k^A) (width : k^A+m^(k-2)≤2*W)
    (seed : Covers (fun x => normTerm k m x ∧ 2*x<k^A+1) L W) :
    ∀ n≥L, Good k m n := by
  classical
  -- The same bound serves twice. It separates earlier summands from
  -- the next row, and the covered interval already spans this entire row.
  have cover (a : ℕ) (ha : A ≤ a) :
      Covers (fun x => normTerm k m x ∧ 2*x < k^a+1) L ((k^a + m^(k-2))/2) := by
    induction a, ha using Nat.le_induction with
    | base => exact fun n hn ht => seed n hn (by omega)
    | succ a ha ih =>
      let v (j : ℕ) := (k^a + m^j)/2
      let row := (Finset.range (k-1)).image v
      have eqv (j : ℕ) : 2*v j = k^a + m^j :=
        Nat.mul_div_cancel' ((ho.pow.add_odd ho'.pow).two_dvd)
      have bounds (x : ℕ) (hx : x ∈ row) :
          normTerm k m x ∧ k^a + 1 ≤ 2*x ∧ 2*x ≤ k^a + m^(k-2) := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.mem_range.mp hj
        refine ⟨⟨a,j,eqv j⟩, ?_⟩
        rw [eqv]
        exact ⟨Nat.add_le_add_left (show 1 ≤ m^j from pow_pos (by omega : 0 < m) j) _,
          Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega : j ≤ k-2)) _⟩
      have hsz : row.card = k-1 := by
        unfold row
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro d _ e _ he
        apply Nat.pow_right_injective (by omega : 1 < m)
        exact Nat.add_left_cancel ((eqv d).symm.trans ((congrArg (2*·) he).trans (eqv e)))
      have hmass : k^(a+1) ≤ k^a + 2 * ∑ x ∈ row, x := by
        have h := Finset.sum_le_sum (s := row)
          (f := fun _ => k^a) (g := fun x => 2*x) (fun x hx => le_trans (Nat.le_succ _) (bounds x hx).2.1)
        rw [Finset.sum_const, smul_eq_mul, hsz, ← Finset.mul_sum, Nat.sub_mul, one_mul] at h
        rw [pow_succ, mul_comm]; omega
      have sep := separated.trans_le (Nat.pow_le_pow_right (by omega) ha)
      have big : k^a * 2 ≤ k^(a+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hk
      have ext := add_row ih row (fun x hx hh => by have := (bounds x hx).2.1; omega)
        (fun x hx => by have := (bounds x hx).2.2; omega)
      intro n hn ht
      apply (ext n hn (by omega)).mono
      rintro x (⟨h, hl⟩ | h)
      · exact ⟨h, by omega⟩
      · obtain ⟨hx, _, hu⟩ := bounds x h
        exact ⟨hx, by omega⟩
  intro n hn
  have h := (Nat.lt_two_pow_self : A+2*n < 2 ^ (A+2*n)).trans_le (Nat.pow_le_pow_left hk (A+2*n))
  exact good_of_norm ((cover (A+2*n) (by omega) n hn (by omega)).mono fun _ hx => hx.1)

end SunFixedOdd

namespace SunFixedOdd

theorem five_five (n : ℕ) : Good 5 5 n ↔ n∉exceptions := by
  constructor
  · exact fun good h => no_exception h good
  · intro h
    by_cases small : n<256
    · exact small_five small h
    · exact complete_fixed (k:=5) (m:=5) (A:=5) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) five_seed n (by omega)

theorem three_three (n : ℕ) : Good 3 3 n :=
  complete_fixed (k:=3) (m:=3) (A:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ternary_seed n (Nat.zero_le n)

theorem three_seven (n : ℕ) : Good 3 7 n :=
  complete_fixed (k:=3) (m:=7) (A:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) mixed_seed n (Nat.zero_le n)

end SunFixedOdd

theorem OMA.solution : type_of% @OMA.S_oeis_a362861.main := by
  constructor
  · intro n _
    change (¬ SunFixedOdd.Good 5 5 n) ↔ _
    rw [SunFixedOdd.five_five, not_not]
    simp [SunFixedOdd.exceptions]
  · intro n _
    exact SunFixedOdd.three_three n
