import OMAStatements.S_oeis_a152661_c2
import Mathlib

/-! Completing edition of oeis-a152661: the counts of permutations and of adjacent pairs equal the
former edition's formulas. The proof of the former edition's theorem (parent below) is by @Cameron-Lyons (site receipt 152729). -/

namespace OMA.P152661

open OMA.S_oeis_a152661_c2 Finset Equiv

variable {n : ℕ}

theorem exists_perm (u v u' v' : Fin n) (h : u ≠ v) (h' : u' ≠ v') :
    ∃ π : Perm (Fin n), π u = u' ∧ π v = v' := by
  refine ⟨swap (swap u u' v) v' * swap u u', ?_, ?_⟩
  · have hw : u' ≠ swap u u' v := by
      intro hc
      have : swap u u' u = swap u u' v := by rw [swap_apply_left]; exact hc
      exact h ((swap u u').injective this)
    simp only [Perm.mul_apply, swap_apply_left]
    exact swap_apply_of_ne_of_ne hw h'
  · simp only [Perm.mul_apply, swap_apply_left]

/-- Permutations with prescribed values at two positions. -/
def fiber (i j u v : Fin n) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => σ i = u ∧ σ j = v

theorem card_fiber_eq (i j u v u' v' : Fin n) (h : u ≠ v) (h' : u' ≠ v') :
    (fiber i j u v).card = (fiber i j u' v').card := by
  obtain ⟨π, h1, h2⟩ := exists_perm u v u' v' h h'
  apply Finset.card_nbij' (fun σ => π * σ) (fun σ => π⁻¹ * σ)
  · intro σ hσ
    simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    simp [Perm.mul_apply, hσ.1, hσ.2, h1, h2]
  · intro σ hσ
    simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [Perm.mul_apply, Perm.mul_apply, hσ.1, hσ.2, ← h1, ← h2]
    simp
  · intro σ _; simp
  · intro σ _; simp

theorem sum_fiber (i j : Fin n) (hij : i ≠ j) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, (fiber i j p.1 p.2).card = n.factorial := by
  have key := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n))))
    (t := (univ : Finset (Fin n)).offDiag) (f := fun σ => (σ i, σ j)) (fun σ _ => Finset.mem_coe.mpr
      (Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, fun hc => hij (σ.injective hc)⟩))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at key
  rw [key]
  apply sum_congr rfl
  intro p _
  unfold fiber
  congr 1
  ext σ
  simp [Prod.ext_iff]

theorem card_fiber (i j u v : Fin n) (hij : i ≠ j) (huv : u ≠ v) :
    (fiber i j u v).card = (n - 2).factorial := by
  have hn : 2 ≤ n := by
    have := Fin.pos_iff_nonempty.mpr ⟨i⟩
    by_contra hc
    have : n = 1 := by omega
    subst this
    exact huv (Subsingleton.elim _ _)
  have hs := sum_fiber i j hij
  rw [Finset.sum_congr rfl (fun p hp => card_fiber_eq i j p.1 p.2 u v
      (by simpa using (mem_offDiag.mp hp).2.2) huv), sum_const, offDiag_card, card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hf : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [hf] at hs
  have h2 : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) := by
    exact Nat.sub_eq_of_eq_add (by ring)
  simp only [Nat.add_sub_cancel]
  rw [h2] at hs
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hs

theorem card_filter_pair (i j : Fin n) (hij : i ≠ j) (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    (univ.filter fun σ : Perm (Fin n) => (σ i, σ j) ∈ S).card = S.card * (n - 2).factorial := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := univ.filter fun σ : Perm (Fin n) => (σ i, σ j) ∈ S) (t := S)
    (f := fun σ => (σ i, σ j)) (fun σ hσ =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp hσ).2)]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [← card_fiber i j p.1 p.2 hij (hS p hp)]
  unfold fiber
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; exact Prod.mk.eta ▸ hp, h1, h2⟩

theorem card_parity : ∀ n : ℕ,
    (univ.filter fun v : Fin n => (v : ℕ) % 2 = 1).card = n / 2 ∧
    (univ.filter fun v : Fin n => (v : ℕ) % 2 = 0).card = (n + 1) / 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h0⟩ := card_parity n
    rw [Fin.card_filter_univ_succ', Fin.card_filter_univ_succ']
    simp only [Fin.val_zero, Nat.zero_mod, Fin.val_succ]
    have e1 : (univ.filter fun v : Fin n => ((v : ℕ) + 1) % 2 = 1) =
        univ.filter fun v : Fin n => (v : ℕ) % 2 = 0 := by
      ext v; simp; omega
    have e0 : (univ.filter fun v : Fin n => ((v : ℕ) + 1) % 2 = 0) =
        univ.filter fun v : Fin n => (v : ℕ) % 2 = 1 := by
      ext v; simp; omega
    rw [e1, e0, h1, h0]
    constructor <;> simp <;> omega

theorem card_sp (n : ℕ) :
    ((univ : Finset (Fin n)).offDiag.filter fun p => ((p.1 : ℕ) + 1) % 2 = ((p.2 : ℕ) + 1) % 2).card
      = (n / 2 * (n / 2) - n / 2) + ((n + 1) / 2 * ((n + 1) / 2) - (n + 1) / 2) := by
  obtain ⟨h1, h0⟩ := card_parity n
  have hsplit : ((univ : Finset (Fin n)).offDiag.filter fun p =>
      ((p.1 : ℕ) + 1) % 2 = ((p.2 : ℕ) + 1) % 2) =
      (univ.filter fun v : Fin n => (v : ℕ) % 2 = 1).offDiag ∪
        (univ.filter fun v : Fin n => (v : ℕ) % 2 = 0).offDiag := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_union]
    omega
  rw [hsplit, card_union_of_disjoint, offDiag_card, offDiag_card, h1, h0]
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hp hq
  omega

theorem A_eq (n : ℕ) (hn : 2 ≤ n) :
    A n = ((n / 2 * (n / 2) - n / 2) + ((n + 1) / 2 * ((n + 1) / 2) - (n + 1) / 2)) *
      (n - 2).factorial := by
  rw [← card_sp n]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  rw [← card_filter_pair i0 i1 (by simp [i0, i1, Fin.ext_iff]) _ (by
    intro p hp; exact (mem_offDiag.mp (mem_filter.mp hp).1).2.2)]
  unfold A
  congr 1
  ext σ
  have hne : σ i0 ≠ σ i1 := fun hc => by
    have := σ.injective hc; simp [i0, i1, Fin.ext_iff] at this
  simp only [mem_filter, mem_univ, true_and, mem_offDiag, lab, dif_pos (show 0 < n by omega),
    dif_pos (show 1 < n by omega)]
  constructor
  · rintro ⟨-, h⟩; exact ⟨hne, h⟩
  · rintro ⟨-, h⟩; exact ⟨hn, h⟩

theorem B_eq (m : ℕ) :
    B m = (m - 1) * (((m + 1) / 2 * (m / 2)) * (m - 2).factorial) := by
  obtain ⟨h1, h0⟩ := card_parity m
  unfold B
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hi : ∀ i ∈ range m, (∑ σ : Perm (Fin m),
      if i + 1 < m ∧ lab σ i % 2 = 1 ∧ lab σ (i + 1) % 2 = 0 then 1 else 0) =
      if i + 1 < m then ((m + 1) / 2 * (m / 2)) * (m - 2).factorial else 0 := by
    intro i _
    split_ifs with him
    · rw [← Finset.card_filter]
      have hc := card_filter_pair (⟨i, by omega⟩ : Fin m) ⟨i + 1, him⟩
        (by simp [Fin.ext_iff])
        ((univ.filter fun v : Fin m => (v : ℕ) % 2 = 0) ×ˢ
          (univ.filter fun v : Fin m => (v : ℕ) % 2 = 1)) (by
          intro p hp
          simp only [mem_product, mem_filter, mem_univ, true_and] at hp
          intro hc; rw [hc] at hp; omega)
      rw [card_product, h0, h1] at hc
      rw [← hc]
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_product, lab, dif_pos him,
        dif_pos (show i < m by omega)]
      omega
    · apply Finset.sum_eq_zero
      intro σ _
      rw [if_neg]; tauto
  rw [Finset.sum_congr rfl hi, Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const,
    smul_eq_mul]
  congr 1
  have : (range m).filter (fun i => i + 1 < m) = range (m - 1) := by
    ext i; simp; omega
  rw [this, card_range]

/-- The former edition's theorem, with its proof (by @Cameron-Lyons). -/
theorem parent :
    (∀ t : ℕ, (-((t : ℤ) + 1)) * sameParity (t + 4) +
      2 * ((t : ℤ) + 2) * sameParity (t + 3) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * sameParity (t + 2) = 0) ∧
    (∀ t : ℕ, sameParity (t + 2) = 2 * evenOddPairs (t + 1)) := by
  and_intros <;> intro t <;> obtain ⟨i,rfl|rfl⟩ : ∃i,t=2*i∨t=2*i+1 := ⟨t/2,by omega⟩ <;>
  simp +arith [sameParity,evenOddPairs,Nat.mul_add_div,Nat.factorial_succ] <;> grind

theorem A_int (n : ℕ) (hn : 2 ≤ n) : (A n : ℤ) = sameParity n := by
  rw [A_eq n hn, sameParity]
  have e1 : n / 2 ≤ n / 2 * (n / 2) := Nat.le_mul_self _
  have e2 : (n + 1) / 2 ≤ (n + 1) / 2 * ((n + 1) / 2) := Nat.le_mul_self _
  push_cast [Nat.cast_sub e1, Nat.cast_sub e2]
  ring

theorem B_int (m : ℕ) : (B m : ℤ) = evenOddPairs m := by
  rw [B_eq m, evenOddPairs]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, Nat.factorial_succ]
    push_cast
    ring

theorem solution_body :
    (∀ n : ℕ, 2 ≤ n → (A n : ℤ) = sameParity n) ∧
    (∀ m : ℕ, (B m : ℤ) = evenOddPairs m) ∧
    (∀ t : ℕ, (-((t : ℤ) + 1)) * (A (t + 4) : ℤ) + 2 * ((t : ℤ) + 2) * (A (t + 3) : ℤ) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * (A (t + 2) : ℤ) = 0) ∧
    (∀ t : ℕ, A (t + 2) = 2 * B (t + 1)) := by
  refine ⟨A_int, B_int, fun t => ?_, fun t => ?_⟩
  · rw [A_int _ (by omega), A_int _ (by omega), A_int _ (by omega)]
    exact parent.1 t
  · have h := parent.2 t
    rw [← A_int _ (by omega), ← B_int] at h
    exact_mod_cast h

end OMA.P152661

theorem OMA.solution : type_of% @OMA.S_oeis_a152661_c2.main := OMA.P152661.solution_body
