import OMAStatements.S_oeis_a289193_c2

open Finset OMA.S_oeis_a289193_c2

namespace A289193Proof

private def pairs (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Icc (m / 3) (m - 4)).filter Nat.Prime).sigma fun p =>
    (Icc ((m - p) / 2 + 1) (min (m - p) (p - 1))).filter
      fun q => Nat.Prime q ∧ Nat.Prime (m - p - q)

private lemma mem_pairs (m p q : ℕ) :
    ⟨p, q⟩ ∈ pairs m ↔
      p.Prime ∧ q.Prime ∧ (m - p - q).Prime ∧
      m - p - q < q ∧ q < p ∧ p + q + (m - p - q) = m := by
  simp only [pairs, mem_sigma, mem_filter, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, hp⟩, ⟨h₃, h₄, h₅⟩, hq, hr⟩
    have := hp.two_le
    exact ⟨hp, hq, hr, by omega, by omega, by omega⟩
  · rintro ⟨hp, hq, hr, h₁, h₂, h₃⟩
    have hq' := hq.two_le
    have hr' := hr.two_le
    exact ⟨⟨⟨by omega, by omega⟩, hp⟩, ⟨by omega, by omega, by omega⟩, hq, hr⟩

private lemma mem_parts (m : ℕ) (s : Finset ℕ) :
    s ∈ primePartitions m ↔
    (s ⊆ range (m + 1) ∧ s.card = 3) ∧ (∀ p ∈ s, Nat.Prime p) ∧ ∑ p ∈ s, p = m := by
  simp only [primePartitions, mem_filter, mem_powersetCard]

private lemma triple_mem {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrq : r < q) (hqp : q < p) (hs : p + q + r = m) :
    ({p, q, r} : Finset ℕ) ∈ primePartitions m := by
  rw [mem_parts]
  refine ⟨⟨?_, card_eq_three.mpr ⟨p, q, r, hqp.ne', (hrq.trans hqp).ne', hrq.ne', rfl⟩⟩,
    ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_range]
    omega
  · simp [hp, hq, hr]
  · simp [hqp.ne', (hrq.trans hqp).ne', hrq.ne', ← add_assoc, hs]

private lemma sorted_three {s : Finset ℕ} (hc : s.card = 3) :
    ∃ p q r : ℕ, r < q ∧ q < p ∧ s = {p, q, r} := by
  let f := s.orderEmbOfFin hc
  have h₁ : f 0 < f 1 := f.strictMono (by decide)
  have h₂ : f 1 < f 2 := f.strictMono (by decide)
  refine ⟨f 2, f 1, f 0, h₁, h₂, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨s.orderEmbOfFin_mem hc 2, s.orderEmbOfFin_mem hc 1, s.orderEmbOfFin_mem hc 0⟩
  · rw [hc]
    exact le_of_eq (card_eq_three.mpr
      ⟨f 2, f 1, f 0, h₂.ne', (h₁.trans h₂).ne', h₁.ne', rfl⟩).symm

private lemma unique_pair {p q r a b c : ℕ} (hrq : r < q) (hqp : q < p)
    (hcb : c < b) (hba : b < a)
    (h : ({p, q, r} : Finset ℕ) = {a, b, c}) : p = a ∧ q = b := by
  have hp : p ∈ ({a, b, c} : Finset ℕ) := h ▸ mem_insert_self _ _
  have ha : a ∈ ({p, q, r} : Finset ℕ) := h.symm ▸ mem_insert_self _ _
  have hq : q ∈ ({a, b, c} : Finset ℕ) := by rw [← h]; simp
  have hb : b ∈ ({p, q, r} : Finset ℕ) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at hp ha hq hb
  omega

private theorem count (m : ℕ) : (primePartitions m).card = pariCount m := by
  have hcard : (pairs m).card = pariCount m := by
    unfold pairs pariCount
    rw [card_sigma]
  rw [← hcard]
  symm
  refine card_bij (fun t _ => {t.1, t.2, m - t.1 - t.2}) ?_ ?_ ?_
  · rintro ⟨p, q⟩ ht
    obtain ⟨hp, hq, hr, hrq, hqp, hs⟩ := (mem_pairs m p q).mp ht
    exact triple_mem hp hq hr hrq hqp hs
  · rintro ⟨p, q⟩ ht ⟨a, b⟩ hu he
    obtain ⟨_, _, _, hrq, hqp, _⟩ := (mem_pairs m p q).mp ht
    obtain ⟨_, _, _, hcb, hba, _⟩ := (mem_pairs m a b).mp hu
    obtain ⟨rfl, rfl⟩ := unique_pair hrq hqp hcb hba he
    rfl
  · intro s hs
    obtain ⟨⟨_, hc⟩, hprime, hsum⟩ := (mem_parts m s).mp hs
    obtain ⟨p, q, r, hrq, hqp, rfl⟩ := sorted_three hc
    simp only [forall_mem_insert, mem_singleton, forall_eq] at hprime
    simp [hqp.ne', (hrq.trans hqp).ne', hrq.ne'] at hsum
    have he : m - p - q = r := by omega
    refine ⟨⟨p, q⟩, (mem_pairs m p q).mpr ?_, ?_⟩
    · rw [he]
      exact ⟨hprime.1, hprime.2.1, hprime.2.2, hrq, hqp, by omega⟩
    · change ({p, q, m - p - q} : Finset ℕ) = _
      rw [he]

end A289193Proof

open A289193Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289193_c2.main := by
  have h₁ : primeCube 1 = 8 := by
    have h : Nat.nth Nat.Prime (1 - 1) = 2 := by
      rw [show 1 - 1 = Nat.count Nat.Prime 2 by decide +kernel]
      exact Nat.nth_count Nat.prime_two
    unfold primeCube
    rw [h]
    rfl
  have h₂ : primeCube 2 = 27 := by
    have h : Nat.nth Nat.Prime (2 - 1) = 3 := by
      rw [show 2 - 1 = Nat.count Nat.Prime 3 by decide +kernel]
      exact Nat.nth_count Nat.prime_three
    unfold primeCube
    rw [h]
    rfl
  have h27 : (primePartitions 27).card = 3 := by
    rw [A289193Proof.count]
    decide +kernel
  refine ⟨fun n _ => A289193Proof.count (primeCube n), ?_, ?_, ?_⟩
  · rw [a289193, h₁, A289193Proof.count]
    decide +kernel
  · rw [a289193, h₂, h27]
  · rw [h₂]
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff, mem_parts]
      decide +kernel
    · rw [h27]
      decide +kernel
