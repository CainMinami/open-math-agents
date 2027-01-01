import OMAStatements.S_arxiv_2207_01448_c2
import Mathlib

namespace ArxivEnotsWolley

open OMA.S_arxiv_2207_01448_c2

/-- admissible next value after `x, y`, avoiding `U` -/
def C (x y : ℕ) (U : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ U ∧ ¬ Nat.Coprime m y ∧ Nat.Coprime m x ∧ ∃ p, p.Prime ∧ p ∣ m ∧ ¬ p ∣ y

open Classical in
noncomputable def nxt (x y : ℕ) (U : Finset ℕ) : ℕ :=
  if h : ∃ m, C x y U m then Nat.find h else 0

noncomputable def st : ℕ → ℕ × ℕ × Finset ℕ
  | 0 => (1, 2, {1, 2})
  | n + 1 => ((st n).2.1, nxt (st n).1 (st n).2.1 (st n).2.2,
      insert (nxt (st n).1 (st n).2.1 (st n).2.2) (st n).2.2)

noncomputable def seq (n : ℕ) : ℕ := (st n).1

theorem seq_succ (n : ℕ) : seq (n + 1) = (st n).2.1 := rfl

theorem seq_add_two (n : ℕ) : seq (n + 2) = nxt (seq n) (seq (n + 1)) (st n).2.2 := rfl

theorem exists_C (x y : ℕ) (U : Finset ℕ) (hx : 0 < x) (hy : 0 < y)
    (hp : ∃ p, p.Prime ∧ p ∣ y ∧ ¬ p ∣ x) : ∃ m, C x y U m := by
  obtain ⟨p, pp, hpy, hpx⟩ := hp
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (x + y + U.sup id + 1)
  have hqx : ¬ q ∣ x := fun h => by have := Nat.le_of_dvd hx h; omega
  have hqy : ¬ q ∣ y := fun h => by have := Nat.le_of_dvd hy h; omega
  refine ⟨p * q, Nat.mul_pos pp.pos qp.pos, ?_, ?_, ?_, q, qp, dvd_mul_left _ _, hqy⟩
  · intro hm
    have h1 : p * q ≤ U.sup id := Finset.le_sup (f := id) hm
    have : q ≤ p * q := Nat.le_mul_of_pos_left q pp.pos
    omega
  · intro hc
    exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, pp, dvd_mul_right _ _, hpy⟩ hc
  · apply Nat.Coprime.mul_left
    · exact (Nat.Prime.coprime_iff_not_dvd pp).2 hpx
    · exact (Nat.Prime.coprime_iff_not_dvd qp).2 hqx

theorem nxt_spec (x y : ℕ) (U : Finset ℕ) (h : ∃ m, C x y U m) :
    C x y U (nxt x y U) ∧ ∀ m, C x y U m → nxt x y U ≤ m := by
  classical
  unfold nxt
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

/-- the invariant -/
theorem inv (n : ℕ) : (st n).2.2 = (Finset.range (n + 2)).image seq ∧
    (∀ u ∈ (st n).2.2, 0 < u) ∧ ∃ p, p.Prime ∧ p ∣ seq (n + 1) ∧ ¬ p ∣ seq n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, 2, Nat.prime_two, ?_, ?_⟩
    · decide +revert
    · intro u hu
      simp only [st, Finset.mem_insert, Finset.mem_singleton] at hu
      omega
    · show 2 ∣ 2
      exact dvd_refl 2
    · show ¬ 2 ∣ 1
      omega
  | succ n ih =>
    obtain ⟨hU, hpos, hp⟩ := ih
    have h1 : 0 < seq n := hpos _ (by rw [hU]; exact Finset.mem_image_of_mem _ (by simp))
    have h2 : 0 < seq (n + 1) := hpos _ (by rw [hU]; exact Finset.mem_image_of_mem _ (by simp))
    obtain ⟨hC, -⟩ := nxt_spec _ _ _ (exists_C _ _ (st n).2.2 h1 h2 hp)
    obtain ⟨hz0, -, -, -, q, qp, hqz, hqy⟩ := hC
    have hst : (st (n + 1)).2.2 = insert (seq (n + 2)) (st n).2.2 := rfl
    refine ⟨?_, ?_, q, qp, ?_, hqy⟩
    · rw [hst, hU, Finset.range_add_one (n := n + 2), Finset.image_insert]
    · intro u hu
      rw [hst, Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact hz0
      · exact hpos u hu
    · exact hqz

theorem step (n : ℕ) : C (seq n) (seq (n + 1)) (st n).2.2 (seq (n + 2)) ∧
    ∀ m, C (seq n) (seq (n + 1)) (st n).2.2 m → seq (n + 2) ≤ m := by
  obtain ⟨hU, hpos, hp⟩ := inv n
  have h1 : 0 < seq n := hpos _ (by rw [hU]; exact Finset.mem_image_of_mem _ (by simp))
  have h2 : 0 < seq (n + 1) := hpos _ (by rw [hU]; exact Finset.mem_image_of_mem _ (by simp))
  exact nxt_spec _ _ _ (exists_C _ _ _ h1 h2 hp)

theorem seq_isEW : IsEnotsWolley seq := by
  have hnew : ∀ n j, j < n + 2 → seq j ≠ seq (n + 2) := by
    intro n j hj heq
    obtain ⟨⟨-, hnot, -⟩, -⟩ := step n
    apply hnot
    rw [(inv n).1, ← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨n, rfl⟩ | h1 : (∃ n, j = n + 2) ∨ j = 1 := by
        rcases j with _ | _ | n
        · omega
        · exact Or.inr rfl
        · exact Or.inl ⟨n, rfl⟩
      · exact hnew n i h hij
      · subst h1
        have : i = 0 := by omega
        subst this
        exact absurd hij (by decide : (1 : ℕ) ≠ 2)
    · obtain ⟨n, rfl⟩ | h1 : (∃ n, i = n + 2) ∨ i = 1 := by
        rcases i with _ | _ | n
        · omega
        · exact Or.inr rfl
        · exact Or.inl ⟨n, rfl⟩
      · exact hnew n j h hij.symm
      · subst h1
        have : j = 0 := by omega
        subst this
        exact absurd hij (by decide : (2 : ℕ) ≠ 1)
  · intro i
    obtain ⟨hU, hpos, -⟩ := inv i
    exact hpos _ (by rw [hU]; exact Finset.mem_image_of_mem _ (by simp))
  · intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    obtain ⟨⟨h0, -, h3, h4, h5⟩, -⟩ := step n
    exact ⟨hi, h0, h3, h4, h5⟩
  · intro i k hk hunused
    obtain ⟨hi, h0, h3, h4, h5⟩ := hk
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    apply (step n).2
    refine ⟨h0, ?_, h3, h4, h5⟩
    rw [(inv n).1]
    intro hm
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hm
    exact hunused j (Finset.mem_range.1 hj) hjk

theorem unique (a b : ℕ → ℕ) (ha : IsEnotsWolley a) (hb : IsEnotsWolley b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨a0, a1, ainj, -, acand, amin⟩ := ha
  obtain ⟨b0, b1, binj, -, bcand, bmin⟩ := hb
  rcases n with _ | _ | m
  · rw [a0, b0]
  · rw [a1, b1]
  · have e1 : a (m + 2 - 1) = b (m + 2 - 1) := ih _ (by omega)
    have e2 : a (m + 2 - 2) = b (m + 2 - 2) := ih _ (by omega)
    have hab : ∀ k, Candidate a (m + 2) k ↔ Candidate b (m + 2) k := by
      intro k
      simp only [Candidate, e1, e2]
    apply le_antisymm
    · apply amin _ _ ((hab _).2 (bcand _ (by omega)))
      intro j hj heq
      rw [ih j hj] at heq
      exact absurd (binj heq) (by omega)
    · apply bmin _ _ ((hab _).1 (acand _ (by omega)))
      intro j hj heq
      rw [← ih j hj] at heq
      exact absurd (ainj heq) (by omega)

end ArxivEnotsWolley

open ArxivEnotsWolley OMA.S_arxiv_2207_01448_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448_c2.main := by
  refine ⟨⟨seq, seq_isEW, fun b hb => unique b seq hb seq_isEW⟩, ?_⟩
  intro a ha i hi
  obtain ⟨-, -, -, hpos, hcand, -⟩ := ha
  obtain ⟨-, -, hnc, -, p, pp, hpk, hpy⟩ := hcand i hi
  obtain ⟨r, rp, hrk, hry⟩ := (show ∃ r, r.Prime ∧ r ∣ a i ∧ r ∣ a (i - 1) from
    by
      obtain ⟨r, rp, hr1, hr2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      exact ⟨r, rp, hr1, hr2⟩)
  have hne : p ≠ r := by
    rintro rfl
    exact hpy hry
  have h0 : a i ≠ 0 := (hpos i).ne'
  apply Finset.one_lt_card.2
  refine ⟨p, ?_, r, ?_, hne⟩
  · exact Nat.mem_primeFactors.2 ⟨pp, hpk, h0⟩
  · exact Nat.mem_primeFactors.2 ⟨rp, hrk, h0⟩
