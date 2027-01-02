import OMAReductions.R_oeis_a244264_R1

/-
Source: https://oeis.org/A244264
Credit: @djinyus. Adapted the nth-prime indexing argument from our
earlier weighted approach. The consecutive-pattern lemma is credited below.

Use the offsets 2,4,8,...,2^L. An odd common multiple of the small odd
numbers blocks every intervening offset which is not a power of two.
Only one high-density sample is needed per desired length b: fewer
than N composite entries in b*N offsets leave a whole block of b primes.
Increasing b also makes the starting index arbitrarily large.

H1 asks for the local admissibility of this construction. H2 asks for
a single sample for admissible forms of the same slope, allowing misses.
Dickson's conjecture would give H2 even with N = 1.
-/

namespace OMA.R_oeis_a244264_R1_H1_R1

open OMA.S_oeis_a244264 Finset

def H1 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, Odd C ∧ (∀ d : ℕ, d ≤ 2^L → Odd d → d ∣ C) ∧
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < L, ¬ p ∣ C*(2*t+1)+2^(i+1)

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ∃ N : ℕ, 0 < N ∧ ∀ C : ℕ, Odd C →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < b*N, ¬ p ∣ C*(2*t+1)+2^(i+1)) →
    ∃ t : ℕ, ((range (b*N)).filter fun i => ¬ (C*(2*t+1)+2^(i+1)).Prime).card < N

-- Credit: @perturbedmuffin (consecutive_pattern_eq_nth)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a001223.R1.lean#L34-L56 (via LTS Wiki)
theorem consecutive_pattern_eq_nth (f : ℕ → ℕ) (m : ℕ) (hf : StrictMono f)
    (hprime : ∀ i ≤ m, (f i).Prime)
    (hbetween : ∀ i < m, ∀ q, f i < q → q < f (i + 1) → ¬q.Prime) :
    ∃ k, ∀ i ≤ m, Nat.nth Nat.Prime (k + i) = f i := by
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (hprime 0 (Nat.zero_le _))
  refine ⟨k, ?_⟩
  intro i
  induction i with
  | zero => exact fun _ => hk
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hstep : f i < Nat.nth Nat.Prime (k + i + 1) := by
      rw [← hprev]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
    apply le_antisymm
    · by_contra! hlarge
      have hle : f (i + 1) ≤ Nat.nth Nat.Prime (k + i) :=
        Nat.le_nth_of_lt_nth_succ hlarge (hprime (i + 1) hi)
      exact (hf (Nat.lt_succ_self i)).not_ge (hle.trans_eq hprev)
    · by_contra! hsmall
      exact hbetween i hi _ hstep hsmall
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + i + 1))

theorem clean {b N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (few : ((range (b*N)).filter fun i => ¬ P i).card < N) :
    ∃ a : ℕ, a+b ≤ b*N ∧ ∀ i < b, P (a+i) := by
  by_contra! h
  have bad (j : Fin N) : ∃ i < b, ¬ P (b*j.val+i) :=
    h (b*j.val) (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left b j.isLt)
  choose g hg hn using bad
  let f := fun j : Fin N => b*j.val+g j
  have lt (j : Fin N) : f j < b*(j.val+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (hg j) _
  have inc : StrictMono f := by
    intro i j hij
    exact (lt i).trans_le ((Nat.mul_le_mul_left b (show i.val+1 ≤ j.val from hij)).trans
      (Nat.le_add_right _ _))
  have sub : univ.image f ⊆ (range (b*N)).filter fun i => ¬ P i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((lt j).trans_le (Nat.mul_le_mul_left _ j.isLt)),hn j⟩
  have hcard := card_le_card sub
  rw [card_image_of_injective _ inc.injective,card_univ,Fintype.card_fin] at hcard
  exact few.not_ge hcard

theorem block {C L t j : ℕ} (ho : Odd C) (hC : ∀ d : ℕ, d ≤ 2^L → Odd d → d ∣ C)
    (hj : j+1 ≤ L) {q : ℕ} (lo : C*(2*t+1)+2^j < q)
    (hi : q < C*(2*t+1)+2^(j+1)) : ¬ q.Prime := by
  let n := C*(2*t+1)
  have hn : 0 < n := Nat.mul_pos ho.pos (by omega)
  let d := q-n
  have dl : 2^j < d := by unfold d n; omega
  have dh : d < 2^(j+1) := by unfold d n; omega
  have dp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) dl
  obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd dp.ne' 2 (by decide)
  have ne : u ≠ 1 := by
    intro he
    rw [he,mul_one] at eq
    rcases le_or_gt e j with h|h
    · exact dl.not_ge (eq.le.trans (Nat.pow_le_pow_right (by decide) h))
    · exact dh.not_ge ((Nat.pow_le_pow_right (by decide) h).trans_eq eq.symm)
  have ud : u ∣ d := ⟨2^e,eq.trans (mul_comm _ _)⟩
  have le := Nat.le_of_dvd dp ud
  have uc := hC u (le.trans (dh.le.trans (Nat.pow_le_pow_right (by decide) hj)))
    (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hu))
  have un : u ∣ n := dvd_mul_of_dvd_left uc _
  have qeq : d+n = q := Nat.sub_add_cancel (by unfold n; omega)
  have uq : u ∣ q := qeq ▸ dvd_add ud un
  intro hq
  rcases (Nat.dvd_prime hq).mp uq with h|h
  · exact ne h
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a244264_R1.H1 := by
  intro wheel dense m _ _ finite
  obtain ⟨B,hB⟩ := finite.bddAbove
  let b := B+m+1
  obtain ⟨N,_,hN⟩ := dense b (by unfold b; omega)
  obtain ⟨C,ho,hC,adm⟩ := wheel (b*N)
  obtain ⟨t,ht⟩ := hN C ho adm
  obtain ⟨a,ha,good⟩ := clean (b := b) (N := N)
    (fun i => (C*(2*t+1)+2^(i+1)).Prime) ht
  let f := fun i : ℕ => C*(2*t+1)+2^(a+i+1)
  have inc : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega :
      a+i+1 < a+j+1)) _
  have prime (i : ℕ) (hi : i ≤ B+m) : (f i).Prime := good i (by unfold b; omega)
  have between (i : ℕ) (hi : i < B+m) (q : ℕ) (lo : f i < q)
      (up : q < f (i+1)) : ¬ q.Prime := by
    exact block (t := t) (j := a+i+1) ho hC (by unfold b at ha ⊢; omega) lo up
  obtain ⟨k,hk⟩ := consecutive_pattern_eq_nth f (B+m) inc prime between
  have big : k+B+1 ≤ B := by
    apply hB
    refine ⟨by omega,?_⟩
    intro i hi
    refine ⟨a+(B+i)+1,?_⟩
    unfold primeGapAt
    rw [show k+B+1+i = k+(B+i+1) by omega, show k+(B+i+1)-1 = k+(B+i) by omega,
      hk (B+i+1) (by omega), hk (B+i) (by omega)]
    unfold f
    rw [Nat.add_sub_add_left, show a+(B+i+1)+1 = a+(B+i)+1+1 by omega, pow_succ]
    omega
  omega

end OMA.R_oeis_a244264_R1_H1_R1
