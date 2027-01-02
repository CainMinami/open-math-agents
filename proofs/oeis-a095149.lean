import OMAStatements.S_oeis_a095149
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! # Distinct-multiplicity superprimorial divisors in the Bell–Aitken triangle

This proves Gus Wiseman's conjecture for OEIS A095149. A divisor is recorded by its exponent vector on the
primes in increasing order, so row `i` of a staircase board holds a value at most `n-1-i`, and the nonzero
values are distinct. Deleting row 0, closing the gap left by its value and rotating the rows gives Aitken's
recursion for the number of boards with a given entry in row 0.
-/

noncomputable section
open Finset

def boards (n : ℕ) : Finset (Fin n → ℕ) :=
  {v ∈ Fintype.piFinset fun i : Fin n => range (n-i) | ∀ i j, v i≠0 → v i=v j → i=j}

theorem mem_boards {n : ℕ} {v : Fin n → ℕ} :
    v∈boards n ↔ (∀ i : Fin n, v i<n-i) ∧ ∀ i j, v i≠0 → v i=v j → i=j := by
  simp [boards]

/-- Deleting row 0, whose value `k` is then forbidden in the other rows. -/
theorem delete_row {n k : ℕ} (hk : k≤n+1) :
    #{v ∈ boards (n+2) | v 0=k} = #{w ∈ boards (n+1) | ∀ i, w i=k → k=0} := by
  refine card_nbij' Fin.tail (Fin.cons (α := fun _ => ℕ) k) (fun v h => ?_) (fun w h => ?_)
    (fun v h => by rw [← (mem_filter.1 h).2]; exact Fin.cons_self_tail v) (fun w _ => Fin.tail_cons _ _)
  · obtain ⟨hv,rfl⟩ := mem_filter.1 h
    obtain ⟨h1,h2⟩ := mem_boards.1 hv
    exact mem_filter.2 ⟨mem_boards.2 ⟨fun i => by simpa [Fin.tail] using h1 i.succ,
      fun i j hi e => Fin.succ_injective _ (h2 _ _ hi e)⟩,
      fun i e => by_contra fun a => Fin.succ_ne_zero i (h2 _ _ (ne_of_eq_of_ne e a) e)⟩
  · obtain ⟨h,h'⟩ := mem_filter.1 h
    obtain ⟨h1,h2⟩ := mem_boards.1 h
    refine mem_filter.2 ⟨mem_boards.2 ⟨Fin.cases ?_ fun i => ?_,?_⟩,Fin.cons_zero _ _⟩
    · simp [Fin.forall_fin_succ]; grind
    · simp; omega
    · simpa using h1 i

/-- Closing the gap at `k+1` and moving row `n-k` to the front. -/
theorem close_gap {n k : ℕ} (hk : k≤n) :
    #{w ∈ boards (n+1) | ∀ i, w i≠k+1} = ∑ j ∈ range (k+1), #{v ∈ boards (n+1) | v 0=j} := by
  rw [sum_card_fiberwise_eq_card_filter]
  obtain ⟨p,hp⟩ : ∃ p : Fin (n+1), p.val=n-k := ⟨⟨n-k,by omega⟩,rfl⟩
  let c := (finSuccEquiv n).trans (finSuccEquiv' p).symm
  refine card_nbij' (fun w i => if w (c i)≤k then w (c i) else w (c i)-1)
    (fun u i => if u (c.symm i)≤k then u (c.symm i) else u (c.symm i)+1)
    (fun w h => ?_) (fun u h => ?_) (fun w h => ?_) (fun u _ => ?_)
  · obtain ⟨h,h3⟩ := mem_filter.1 h
    obtain ⟨h1,h2⟩ := mem_boards.1 h
    have h0 : w p<k+1 := (h1 p).trans_eq (by omega)
    refine mem_filter.2 ⟨mem_boards.2 ⟨Fin.cases ?_ fun i => ?_,
      fun i j hi e => c.injective (h2 _ _ ?_ ?_)⟩,?_⟩
    · dsimp only at hi
      split_ifs at hi <;> omega
    · have := h3 (c i)
      have := h3 (c j)
      dsimp only at e
      split_ifs at e <;> omega
    · simp [c,Nat.le_of_lt_succ h0]
    · simp [c,Nat.le_of_lt_succ h0]; omega
    · have := h1 (p.succAbove i)
      have := h3 (p.succAbove i)
      simp [c,Fin.succAbove,Fin.lt_def] at *
      split_ifs at * <;> simp at * <;> omega
  · obtain ⟨h,h0⟩ := mem_filter.1 h
    obtain ⟨h1,h2⟩ := mem_boards.1 h
    rw [mem_range] at h0
    refine mem_filter.2 ⟨mem_boards.2 ⟨c.surjective.forall.2 (Fin.cases ?_ fun i => ?_),
      fun i j hi e => c.symm.injective (h2 _ _ ?_ ?_)⟩,fun i => ?_⟩
    · dsimp only at hi
      split_ifs at hi <;> omega
    · dsimp only at e
      split_ifs at e <;> omega
    · dsimp only
      split_ifs <;> omega
    · simp [c]; split_ifs <;> omega
    · have := h1 i.succ
      simp only [c.symm_apply_apply]
      simp [c,Fin.succAbove,Fin.lt_def] at *
      split_ifs <;> simp at * <;> omega
  · funext i
    have := (mem_filter.1 h).2 i
    simp only [c.apply_symm_apply]
    split_ifs <;> omega
  · funext i
    simp only [c.symm_apply_apply]
    split_ifs <;> omega

theorem boards_bell (n k : ℕ) (hk : k≤n) : ∑ j ∈ range (k+1), #{v ∈ boards (n+1) | v 0=j} =
    ∑ i ∈ range (k+1), k.choose i * (n-i).bell := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    simp; rfl
  | succ n ih =>
    induction k with
    | zero =>
      rw [sum_range_one,sum_range_one,delete_row (Nat.zero_le _),Nat.choose_self,one_mul,Nat.sub_zero,
        Nat.bell_succ,← Nat.range_succ_eq_Iic,← ih n le_rfl,sum_card_fiberwise_eq_card_filter]
      exact congrArg card (filter_congr fun v hv => by simpa using (mem_boards.1 hv).1 0)
    | succ k ik =>
      rw [sum_range_succ,ik (by omega),delete_row (by omega)]
      simp only [Nat.add_one_ne_zero,imp_false]
      rw [close_gap (by omega),ih k (by omega)]
      simpa using (sum_choose_succ_mul (fun i _ => (n+1-i).bell) k).symm

def enc {n : ℕ} (v : Fin n → ℕ) := ∏ i : Fin n, Nat.nth Nat.Prime i ^ v i

theorem nth_isPrime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem nth_inj (n : ℕ) : Function.Injective fun i : Fin n => Nat.nth Nat.Prime i :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective

theorem enc_ne {n : ℕ} (v : Fin n → ℕ) : enc v≠0 :=
  prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (nth_isPrime _).ne_zero

theorem enc_fac {n : ℕ} (v : Fin n → ℕ) : (enc v).factorization =
    Finsupp.mapDomain (fun i : Fin n => Nat.nth Nat.Prime i) (Finsupp.equivFunOnFinite.symm v) := by
  rw [enc,Nat.factorization_prod fun _ _ => pow_ne_zero _ (nth_isPrime _).ne_zero]
  simp [(nth_isPrime _).factorization_pow,Finsupp.mapDomain,Finsupp.sum_fintype]

theorem enc_at {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : (enc v).factorization (Nat.nth Nat.Prime i) = v i := by
  rw [enc_fac]
  exact Finsupp.mapDomain_apply (nth_inj n) _ i

theorem two_part {d k : ℕ} (hd : d≠0) : (∃ m, Odd m ∧ d=m*2^k) ↔ d.factorization 2=k := by
  constructor
  · rintro ⟨m,hm,rfl⟩
    simp [Nat.factorization_mul hm.pos.ne',Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat,
      Nat.prime_two.factorization_self]
  · rintro rfl
    exact ⟨_,Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two hd)),
      (Nat.ordProj_mul_ordCompl_eq_self d 2).symm.trans (mul_comm _ _)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a095149.main := by
  intro n k hk
  have hN : OMA.S_oeis_a095149.superprimorial n = enc fun i : Fin (n+1) => n-i := by
    simp [enc,OMA.S_oeis_a095149.superprimorial,Fin.prod_univ_castSucc]
  rw [Nat.subtype_card ({v ∈ boards (n+1) | v 0=k}.image enc),card_image_of_injective]
  · cases k with
    | zero => simpa [OMA.S_oeis_a095149.triangle] using boards_bell n 0 hk
    | succ k =>
      cases n with
      | zero => omega
      | succ n =>
        rw [delete_row (by omega)]
        simp only [Nat.add_one_ne_zero,imp_false]
        rw [close_gap (by omega),boards_bell n k (by omega)]
        rfl
  · exact fun a b h => funext fun i => by rw [← enc_at a,h,enc_at]
  · intro d
    rw [mem_image,hN]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨hv,h0⟩ := mem_filter.1 hv
      obtain ⟨h1,h2⟩ := mem_boards.1 hv
      have h3 : ∀ p, 0<(enc v).factorization p → ∃ i : Fin (n+1), Nat.nth Nat.Prime i=p := fun p hp =>
        by_contra fun h => hp.ne' (by rw [enc_fac,Finsupp.mapDomain_of_notMem_range _ _ h])
      refine ⟨prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (by have := h1 i; dsimp; omega),
        fun p q _ _ hp e => ?_,(two_part (enc_ne v)).2 (by simpa [h0] using enc_at v 0)⟩
      obtain ⟨i,rfl⟩ := h3 p hp
      obtain ⟨j,rfl⟩ := h3 q (e ▸ hp)
      rw [enc_at,enc_at] at e
      rw [enc_at] at hp
      rw [h2 i j hp.ne' e]
    · rintro ⟨hd,hu,hm⟩
      have h0 := ne_zero_of_dvd_ne_zero (enc_ne _) hd
      have h := (Nat.factorization_le_iff_dvd h0 (enc_ne _)).2 hd
      refine ⟨fun i => d.factorization (Nat.nth Nat.Prime i),mem_filter.2 ⟨mem_boards.2 ⟨fun i => ?_,
        fun i j hi e => nth_inj _ (hu _ _ (nth_isPrime _) (nth_isPrime _) (Nat.pos_of_ne_zero hi) e)⟩,
        by simpa using (two_part h0).1 hm⟩,Nat.eq_of_factorization_eq (enc_ne _) h0 fun p => ?_⟩
      · have := h (Nat.nth Nat.Prime i)
        rw [enc_at] at this
        omega
      · by_cases hp : p∈Set.range fun i : Fin (n+1) => Nat.nth Nat.Prime i
        · obtain ⟨i,rfl⟩ := hp
          exact enc_at _ i
        · have := h p
          rw [enc_fac,Finsupp.mapDomain_of_notMem_range _ _ hp] at this ⊢
          exact (Nat.eq_zero_of_le_zero this).symm

end
