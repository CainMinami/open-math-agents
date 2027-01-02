import OMAStatements.S_oeis_a261702_c2
import Mathlib

namespace A261702Pf
open OMA.S_oeis_a261702_c2

theorem exists_elig (s : Finset ℕ) : ∃ k, eligible s k := by
  by_cases h1 : (1 : ℕ) ∈ s
  · have hex : ∃ t : ℕ, 2 ^ t ∉ s := by
      refine ⟨s.sup id, fun hm => ?_⟩
      have hle : 2 ^ s.sup id ≤ s.sup id := Finset.le_sup (f := id) hm
      have hlt : s.sup id < 2 ^ s.sup id := Nat.lt_two_pow_self
      omega
    classical
    have hs := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hs (by simpa using h1)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hprev : 2 ^ t ∈ s := by
      by_contra hc
      have := Nat.find_min' hex hc
      omega
    refine ⟨2 ^ (t + 1), by positivity, ?_, Or.inr ?_⟩
    · have ht' : Nat.find hex = t + 1 := ht
      rw [← ht']; exact hs
    · have hst : step (2 ^ (t + 1)) = 2 ^ t := by
        unfold step
        rw [if_pos (by rw [pow_succ]; simp)]
        rw [pow_succ]; simp
      rw [hst]; exact hprev
  · exact ⟨1, Nat.one_pos, h1, Or.inl rfl⟩

theorem pick_spec (s : Finset ℕ) : eligible s (pick s) := by
  classical
  have h := exists_elig s
  unfold pick
  simp only [dif_pos h]
  exact Nat.find_spec h

theorem pick_le (s : Finset ℕ) (k : ℕ) (hk : eligible s k) : pick s ≤ k := by
  classical
  have h : ∃ k, eligible s k := ⟨k, hk⟩
  unfold pick
  simp only [dif_pos h]
  exact Nat.find_min' h hk

theorem seen_eq (n : ℕ) : seen n = (Finset.range n).image term := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

theorem term_not_mem (n : ℕ) : term n ∉ seen n := (pick_spec (seen n)).2.1

theorem mem_seen_iff (n x : ℕ) : x ∈ seen n ↔ ∃ m < n, term m = x := by
  rw [seen_eq]; simp

theorem term_inj : Function.Injective term := by
  intro m n hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact term_not_mem n ((mem_seen_iff n _).2 ⟨m, h, hmn⟩)
  · exact term_not_mem m ((mem_seen_iff m _).2 ⟨n, h, hmn.symm⟩)

theorem term_pos (n : ℕ) : 0 < term n := (pick_spec (seen n)).1

theorem reach_pos {k : ℕ} (h : ReachesOne k) : 0 < k := by
  induction h with
  | one => exact Nat.one_pos
  | @back k _ ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [step] at ih
    · exact h0

theorem seen_reach (n : ℕ) : ∀ x ∈ seen n, ReachesOne x := by
  induction n with
  | zero => intro x hx; simp [seen] at hx
  | succ n ih =>
    intro x hx
    have hx' : x = pick (seen n) ∨ x ∈ seen n := Finset.mem_insert.1 hx
    rcases hx' with hx' | hx'
    · obtain ⟨_, _, h3⟩ := pick_spec (seen n)
      rw [hx']
      rcases h3 with h3 | h3
      · rw [h3]; exact ReachesOne.one
      · exact ReachesOne.back (ih _ h3)
    · exact ih x hx'

theorem seen_mono {m n : ℕ} (h : m ≤ n) : seen m ⊆ seen n := by
  intro x hx
  rw [mem_seen_iff] at hx ⊢
  obtain ⟨j, hj, hjx⟩ := hx
  exact ⟨j, by omega, hjx⟩

theorem hit (k N : ℕ) (hk : 0 < k) (he : k = 1 ∨ step k ∈ seen N) : ∃ n, term n = k := by
  by_contra hno
  push Not at hno
  have hle : ∀ n, N ≤ n → term n ≤ k := by
    intro n hn
    apply pick_le
    refine ⟨hk, ?_, ?_⟩
    · intro hm
      obtain ⟨j, _, hj⟩ := (mem_seen_iff n k).1 hm
      exact hno j hj
    · rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (seen_mono hn he)
  have hmaps : ∀ n ∈ Finset.Ico N (N + k + 1), term n ∈ Finset.Icc 1 k := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    exact ⟨term_pos n, hle n hn.1⟩
  have hcard := Finset.card_le_card_of_injOn term hmaps (fun a _ b _ hab => term_inj hab)
  simp at hcard
  omega

theorem reach_hit {k : ℕ} (h : ReachesOne k) : ∃ n, term n = k := by
  induction h with
  | one => exact hit 1 0 Nat.one_pos (Or.inl rfl)
  | @back k hr ih =>
    obtain ⟨n, hn⟩ := ih
    refine hit k (n + 1) (reach_pos (ReachesOne.back hr)) (Or.inr ?_)
    rw [mem_seen_iff]
    exact ⟨n, Nat.lt_succ_self n, hn⟩

end A261702Pf

open OMA.S_oeis_a261702_c2 A261702Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a261702_c2.main := by
  have hiff : ∀ k : ℕ, (∃ n, term n = k) ↔ ReachesOne k := by
    intro k
    constructor
    · rintro ⟨n, rfl⟩
      exact seen_reach (n + 1) (term n) (Finset.mem_insert_self _ _)
    · exact reach_hit
  refine ⟨term_inj, term_pos, hiff, ?_⟩
  constructor
  · intro h k hk
    exact (hiff k).1 (h k hk)
  · intro h k hk
    exact (hiff k).2 (h k hk)
