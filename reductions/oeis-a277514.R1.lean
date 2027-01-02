import OMAStatements.S_oeis_a277514

-- Reduction oeis-a277514.R1 of A277514: Irregular triangle read by rows: T(n,k) is the number of primes with n balanced ternary digits of which 2k+1 (3 <= 2k+1 <= n) are 
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a277514_R1

open OMA.S_oeis_a277514
open Finset hiding val

-- For N = 12m + 1, group the expressions 3^N + e * 3^i + f by
-- (i mod 12, e, f). A class is occupied if at least one member is prime.
-- The sparse column and the obstruction to fixed covers were discussed on
-- the board by @perturbedmuffin and @wzwzwz9394.
--
-- In each block x ≤ m < 2x we count samples of 40, 41 or 42 of the 48
-- classes. The quantity c m r j counts samples with r vacant and j
-- occupied classes. One can also start from a 40-class sample with
-- 0, 2 or 4 occupied classes and count extensions by one or two hits.
-- The three bounds below compare these incidences. They do not assume
-- independence. In the abstract counting problem a constant number of
-- occupied classes equal to 6, 4 or 2 satisfies respectively the first
-- two, the first and third, or the last two bounds without any empty row.
--
-- The key is to combine the three differences with positive weights.
-- Every nonempty row gives a nonpositive sum by the finite inequality
-- below. The block estimates force a positive sum arbitrarily far out.

def H1 : Prop :=
  let c := fun m r j : ℕ =>
    let U := (range 12 ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)))
    let hit := fun p : ℕ × ℤ × ℤ =>
      ∃ i ∈ Ico 1 (12 * m + 1), i % 12 = p.1 ∧
        ((3 : ℤ) ^ (12 * m + 1) + p.2.1 * 3^i + p.2.2).natAbs.Prime
    ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card
  ∀ b : ℕ, ∃ x : ℕ, b ≤ x ∧
    28 * (∑ m ∈ Ico x (2 * x), c m 40 1) <
      28 * (∑ m ∈ Ico x (2 * x), c m 40 0) + 17 * (∑ m ∈ Ico x (2 * x), c m 40 2)

def H2 : Prop :=
  let c := fun m r j : ℕ =>
    let U := (range 12 ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)))
    let hit := fun p : ℕ × ℤ × ℤ =>
      ∃ i ∈ Ico 1 (12 * m + 1), i % 12 = p.1 ∧
        ((3 : ℤ) ^ (12 * m + 1) + p.2.1 * 3^i + p.2.2).natAbs.Prime
    ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card
  ∃ b : ℕ, ∀ x : ℕ, b ≤ x →
    819 * (∑ m ∈ Ico x (2 * x), c m 38 3) ≤
      308 * (∑ m ∈ Ico x (2 * x), c m 38 2) + 786 * (∑ m ∈ Ico x (2 * x), c m 38 4)

def H3 : Prop :=
  let c := fun m r j : ℕ =>
    let U := (range 12 ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)))
    let hit := fun p : ℕ × ℤ × ℤ =>
      ∃ i ∈ Ico 1 (12 * m + 1), i % 12 = p.1 ∧
        ((3 : ℤ) ^ (12 * m + 1) + p.2.1 * 3^i + p.2.2).natAbs.Prime
    ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card
  ∃ b : ℕ, ∀ x : ℕ, b ≤ x →
    175 * (∑ m ∈ Ico x (2 * x), c m 36 5) ≤
      56 * (∑ m ∈ Ico x (2 * x), c m 36 4) + 120 * (∑ m ∈ Ico x (2 * x), c m 36 6)

-- A leading 1 dominates even the smallest possible lower digits.
lemma low_bound (n : ℕ) (t : Fin n → ℤ) (ht : ∀ j, -1 ≤ t j) :
    1 - (3 : ℤ) ^ n ≤ 2 * val t := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    have h := ih (fun j => t j.castSucc) (fun j => ht _)
    have h' := mul_le_mul_of_nonneg_right (ht (Fin.last n)) (show 0 ≤ (3 : ℤ)^n by positivity)
    unfold val at *
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    linarith

lemma top_bound (n : ℕ) (t : Fin (n + 1) → ℤ) (ht : ∀ j, -1 ≤ t j)
    (h : t (Fin.last n) = 1) : (3 : ℤ) ^ n + 1 ≤ 2 * val t := by
  have hl := low_bound n (fun j => t j.castSucc) (fun j => ht _)
  unfold val at *
  rw [Fin.sum_univ_castSucc, h]
  simp only [Fin.val_castSucc, Fin.val_last] at *
  linarith

-- A zero units digit would force a prime greater than three to be divisible by three.
lemma unit_ne (n : ℕ) (hn : 2 ≤ n) (t : Fin (n + 1) → ℤ)
    (ht : ∀ j, -1 ≤ t j) (h : t (Fin.last n) = 1) (hp : (val t).natAbs.Prime) :
    t 0 ≠ 0 := by
  intro he
  have hd : (3 : ℤ) ∣ val t := by
    apply Finset.dvd_sum
    intro j _
    by_cases hj : j = 0
    · simp [hj, he]
    · exact dvd_mul_of_dvd_right (dvd_pow_self 3 (show j.val ≠ 0 from
        fun hz => hj (Fin.ext hz))) _
  have hb := top_bound n t ht h
  have hl : (3 : ℤ)^2 ≤ 3^n := pow_le_pow_right₀ (by decide) hn
  have hg : 3 < val t := by linarith
  have hd' : 3 ∣ (val t).natAbs := Int.natAbs_dvd_natAbs.mpr hd
  rcases (Nat.dvd_prime hp).mp hd' with h1 | h3
  · omega
  · omega

-- Erasing the top and units digits leaves one interior position.
lemma extract_three (n : ℕ) (hn : 2 ≤ n) (hp : T (n + 1) 1 ≠ 0) :
    ∃ i ∈ Ico 1 n, ∃ e ∈ ({-1, 1} : Finset ℤ), ∃ f ∈ ({-1, 1} : Finset ℤ),
      ((3 : ℤ)^n + e * 3^i + f).natAbs.Prime := by
  obtain ⟨t, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨hm, ht, hc, hv⟩ := mem_filter.mp hm
  have hd : ∀ j, t j = -1 ∨ t j = 0 ∨ t j = 1 := by
    simpa only [Fintype.mem_piFinset, mem_insert, mem_singleton] using hm
  have htop : t (Fin.last n) = 1 := ht _ rfl
  have hu := unit_ne n hn t (fun j => by rcases hd j with h|h|h <;> omega) htop hv
  let s := Finset.univ.filter fun j => t j ≠ 0
  have ht' : Fin.last n ∈ s := by simp [s, htop]
  have hz : (0 : Fin (n + 1)) ∈ s.erase (Fin.last n) := by
    have hne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [s, hne, hu]
  have he : ((s.erase (Fin.last n)).erase 0).card = 1 := by
    rw [card_erase_of_mem hz, card_erase_of_mem ht']
    change s.card = 2 * 1 + 1 at hc
    omega
  obtain ⟨i, hi⟩ := card_eq_one.mp he
  have hi' : i ∈ (s.erase (Fin.last n)).erase 0 := by simp [hi]
  obtain ⟨hi0, hi'⟩ := mem_erase.mp hi'
  obtain ⟨hit, his⟩ := mem_erase.mp hi'
  have hib : i.val ∈ Ico 1 n := by
    have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have hn' : i.val ≠ n := fun h => hit (Fin.ext h)
    rw [mem_Ico]
    omega
  have hsign (j : Fin (n + 1)) (hj : t j ≠ 0) : t j ∈ ({-1, 1} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]
    exact (hd j).imp_right (fun a => a.resolve_left hj)
  refine ⟨i, hib, t i, hsign i (mem_filter.mp his).2, t 0, hsign 0 hu, ?_⟩
  have hval : val t = (3 : ℤ)^n + t i * 3^i.val + t 0 := by
    let g := fun j : Fin (n + 1) => t j * 3^j.val
    have hs : val t = ∑ j ∈ s, g j := by
      symm
      apply sum_subset (subset_univ s)
      intro j _ hj
      simp [s] at hj
      simp [g, hj]
    rw [hs, ← add_sum_erase _ g ht', ← add_sum_erase _ g hz, hi, sum_singleton]
    simp [g, htop]
    ring
  rwa [← hval]

-- Split a sample into its occupied and vacant parts. Union is the inverse map.
lemma sample_count {α : Type} [DecidableEq α] (U A : Finset α) (ha : A ⊆ U) (s j : ℕ) (hj : j ≤ s) :
    ((U.powersetCard s).filter (fun B => (B ∩ A).card = j)).card =
    A.card.choose j * (U.card - A.card).choose (s - j) := by
  have h := card_sdiff_of_subset ha
  rw [← h, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun B _ => (B ∩ A, B \ A))
  · intro B hB
    obtain ⟨hb,hc⟩ := mem_filter.mp hB
    obtain ⟨hu,hs⟩ := mem_powersetCard.mp hb
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hc⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff hu (Subset.refl _), by
        have h' := card_sdiff_add_card_inter B A
        change (B \ A).card = s - j
        omega⟩⟩
  · intro B hB D hD he
    have he1 : B ∩ A = D ∩ A := congrArg Prod.fst he
    have he2 : B \ A = D \ A := congrArg Prod.snd he
    ext i
    have h1 := Finset.ext_iff.mp he1 i
    have h2 := Finset.ext_iff.mp he2 i
    simp only [mem_inter, mem_sdiff] at h1 h2
    tauto
  · rintro ⟨E,F⟩ hef
    obtain ⟨he, hf⟩ := mem_product.mp hef
    obtain ⟨he,hce⟩ := mem_powersetCard.mp he
    obtain ⟨hf,hcf⟩ := mem_powersetCard.mp hf
    change E ⊆ A at he
    change F ⊆ U \ A at hf
    change E.card = j at hce
    change F.card = s - j at hcf
    have hd : Disjoint E F := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hf hy)).2 (he hx)
    have heq : (E ∪ F) ∩ A = E := by
      ext a
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hh => (mem_sdiff.mp (hf hh)).2 h.2),
        fun h => ⟨.inl h, he h⟩⟩
    have hfq : (E ∪ F) \ A = F := by
      ext a
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hh => h.2 (he hh)),
        fun h => ⟨.inr h, (mem_sdiff.mp (hf h)).2⟩⟩
    refine ⟨E ∪ F, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by rw [heq, hce]⟩, ?_⟩
    · exact union_subset (he.trans ha) (hf.trans sdiff_subset)
    · rw [card_union_of_disjoint hd]; omega
    · exact Prod.ext heq hfq

-- The signed sum is strictly positive for k = 0. For positive k it is
-- zero except at 4, 7, 8, 9, 10 and 11, where it is negative.
lemma weighted_counts (k : ℕ) (hk : 0 < k) (hk' : k ≤ 48) :
    let c := fun r j => k.choose j * (48 - k).choose r
    548340 * (28 * c 40 0 + 17 * c 40 2) +
      703 * (308 * c 38 2 + 786 * c 38 4) +
      120 * (56 * c 36 4 + 120 * c 36 6) ≤
      548340 * (28 * c 40 1) + 703 * (819 * c 38 3) + 120 * (175 * c 36 5) := by
  let bin (a b : ℕ) := if b ≤ a then
    a.factorial / (b.factorial * (a - b).factorial) else 0
  have hb (a b : ℕ) : a.choose b = bin a b := by
    dsimp [bin]
    split
    · exact Nat.choose_eq_factorial_div_factorial ‹_›
    · exact Nat.choose_eq_zero_of_lt (by omega)
  have hd : ∀ a : Fin 49, 0 < a.val →
      (let c := fun r j => bin a.val j * bin (48 - a.val) r
       548340 * (28 * c 40 0 + 17 * c 40 2) +
         703 * (308 * c 38 2 + 786 * c 38 4) +
         120 * (56 * c 36 4 + 120 * c 36 6) ≤
         548340 * (28 * c 40 1) + 703 * (819 * c 38 3) + 120 * (175 * c 36 5)) := by
    unfold bin
    decide +kernel
  simp only [hb]
  exact hd ⟨k, by omega⟩ hk

lemma probe_bound (U : Finset (ℕ × ℤ × ℤ)) (hu : U.card = 48)
    (hit : ℕ × ℤ × ℤ → Prop) [DecidablePred hit] (hn : ∃ a ∈ U, hit a) :
    let c := fun r j : ℕ =>
      ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card
    548340 * (28 * c 40 0 + 17 * c 40 2) +
      703 * (308 * c 38 2 + 786 * c 38 4) +
      120 * (56 * c 36 4 + 120 * c 36 6) ≤
      548340 * (28 * c 40 1) + 703 * (819 * c 38 3) + 120 * (175 * c 36 5) := by
  let A := U.filter hit
  have ha : A ⊆ U := filter_subset hit U
  have hp : 0 < A.card := card_pos.mpr (by
    obtain ⟨a, he, h⟩ := hn
    exact ⟨a, mem_filter.mpr ⟨he, h⟩⟩)
  have hle : A.card ≤ 48 := hu ▸ card_le_card ha
  have hc (r j : ℕ) :
      ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card =
      A.card.choose j * (48 - A.card).choose r := by
    have hcnt := sample_count U A ha (r + j) j (by omega)
    rw [hu, Nat.add_sub_cancel] at hcnt
    rw [← hcnt]
    congr 1
    apply filter_congr
    intro S hS
    have hs := (mem_powersetCard.mp hS).1
    have he : S.filter hit = S ∩ A := by
      ext a
      simp only [A, mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1, hs h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [he]
  dsimp only
  simp only [hc]
  exact weighted_counts _ hp hle

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a277514.main := by
  intro h₁ h₂ h₃
  right
  intro hf
  obtain ⟨bound, hbound⟩ := hf.bddAbove
  let c := fun m r j : ℕ =>
    let U := (range 12 ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)))
    let hit := fun p : ℕ × ℤ × ℤ =>
      ∃ i ∈ Ico 1 (12 * m + 1), i % 12 = p.1 ∧
        ((3 : ℤ) ^ (12 * m + 1) + p.2.1 * 3^i + p.2.2).natAbs.Prime
    ((U.powersetCard (r + j)).filter fun S => (S.filter hit).card = j).card
  obtain ⟨b₂, h₂⟩ := h₂
  obtain ⟨b₃, h₃⟩ := h₃
  obtain ⟨x, hx, h₁⟩ := h₁ (bound.1 + b₂ + b₃ + 1)
  specialize h₂ x (by omega)
  specialize h₃ x (by omega)
  have hall (m : ℕ) (hm : m ∈ Ico x (2 * x)) :
      548340 * (28 * c m 40 0 + 17 * c m 40 2) +
        703 * (308 * c m 38 2 + 786 * c m 38 4) +
        120 * (56 * c m 36 4 + 120 * c m 36 6) ≤
        548340 * (28 * c m 40 1) + 703 * (819 * c m 38 3) + 120 * (175 * c m 36 5) := by
    have hxm := (mem_Ico.mp hm).1
    have hpos : 2 ≤ 12 * m + 1 := by omega
    have hprime : T (12 * m + 1 + 1) 1 ≠ 0 := by
      intro hz
      have hl : (12 * m + 1 + 1, 1) ≤ bound :=
        hbound (a := (12 * m + 1 + 1, 1)) ⟨by norm_num, by dsimp; omega, hz⟩
      have : 12 * m + 1 + 1 ≤ bound.1 := hl.1
      omega
    obtain ⟨i, hi, e, he, f, hf', hp⟩ := extract_three _ hpos hprime
    let U := (range 12 ×ˢ (({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)))
    let hit := fun p : ℕ × ℤ × ℤ =>
      ∃ i ∈ Ico 1 (12 * m + 1), i % 12 = p.1 ∧
        ((3 : ℤ) ^ (12 * m + 1) + p.2.1 * 3^i + p.2.2).natAbs.Prime
    have hu : U.card = 48 := by simp [U]
    apply probe_bound U hu hit
    refine ⟨(i % 12, e, f), mem_product.mpr ⟨?_, mem_product.mpr ⟨he, hf'⟩⟩, i, hi, rfl, hp⟩
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  -- Summing the row bound contradicts the three block estimates.
  have hsum := sum_le_sum hall
  simp only [sum_add_distrib, ← mul_sum] at hsum
  change 28 * (∑ m ∈ Ico x (2 * x), c m 40 1) <
      28 * (∑ m ∈ Ico x (2 * x), c m 40 0) + 17 * (∑ m ∈ Ico x (2 * x), c m 40 2) at h₁
  change 819 * (∑ m ∈ Ico x (2 * x), c m 38 3) ≤
      308 * (∑ m ∈ Ico x (2 * x), c m 38 2) + 786 * (∑ m ∈ Ico x (2 * x), c m 38 4) at h₂
  change 175 * (∑ m ∈ Ico x (2 * x), c m 36 5) ≤
      56 * (∑ m ∈ Ico x (2 * x), c m 36 4) + 120 * (∑ m ∈ Ico x (2 * x), c m 36 6) at h₃
  omega

end OMA.R_oeis_a277514_R1

