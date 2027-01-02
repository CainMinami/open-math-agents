import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/49 (exact maximality variant)
/-!
An exchange argument for the mixed composite chain. A competing dyadic chain
gaining k places must force at least k+1 deletions among the exceptions.
In particular, inserting one dyadic term compatible with the selected
dyadic part must be blocked by at least two exceptions. This condition
uses all dyadic competitors, including ones rearranging the selected part.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H2_R1

-- The pure dyadic bound with one extra place reserved for a singleton.
def H1 : Prop :=
  ∀ N ≥ 4,
    let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
      (fun a => 2 ^ a.1 * a.2)
    ∀ A : Finset ℕ, A ⊆ D → StrictMonoOn Nat.totient (A : Set ℕ) →
      A.card + 2 ≤ Nat.primeCounting N

-- Only configurations satisfying strict exchange inequalities remain.
-- F consists of any exceptions we can retain with the competitor B.
def H2 : Prop :=
  ∀ N ≥ 4,
    let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
      (fun a => 2 ^ a.1 * a.2)
    ∀ E A : Finset ℕ, 2 ≤ E.card → E ⊆ Finset.Icc 3 N \ D →
      (∀ n ∈ E, ¬ n.Prime) → A ⊆ D →
      StrictMonoOn Nat.totient (E : Set ℕ) →
      StrictMonoOn Nat.totient (A : Set ℕ) →
      (∀ x ∈ A, ∀ y ∈ E,
        (x < y → x.totient < y.totient) ∧ (y < x → y.totient < x.totient)) →
      (∀ B : Finset ℕ, B ⊆ D → A.card < B.card →
        StrictMonoOn Nat.totient (B : Set ℕ) →
        ∀ F : Finset ℕ, F ⊆ E →
          (∀ x ∈ B, ∀ y ∈ F,
            (x < y → x.totient < y.totient) ∧ (y < x → y.totient < x.totient)) →
          B.card < A.card + (E \ F).card) →
      E.card + A.card + 1 ≤ Nat.primeCounting N

theorem exchange (hp : H1) (hm : H2) (N : ℕ) (hN : 4 ≤ N) :
    let D := ((Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2).image
      (fun a => 2 ^ a.1 * a.2)
    ∀ E A : Finset ℕ, E ⊆ Finset.Icc 3 N \ D →
      (∀ n ∈ E, ¬ n.Prime) → A ⊆ D →
      StrictMonoOn Nat.totient (E : Set ℕ) →
      StrictMonoOn Nat.totient (A : Set ℕ) →
      (∀ x ∈ A, ∀ y ∈ E,
        (x < y → x.totient < y.totient) ∧ (y < x → y.totient < x.totient)) →
      E.card + A.card + 1 ≤ Nat.primeCounting N := by
  intro D E
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    intro A he hc ha me ma hcross
    by_cases small : E.card < 2
    · have h := hp N hN A ha ma
      omega
    by_contra bad
    apply bad
    apply hm N hN E A (by omega) he hc ha me ma hcross
    intro B hb hgain mb F hf hcompat
    by_cases eq : F = E
    · subst F
      obtain ⟨e, he'⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
      have hs := Finset.erase_subset e E
      have h := ih (E.erase e) (Finset.erase_ssubset he') B
        (hs.trans he) (fun n hn => hc n (hs hn)) hb (me.mono hs) mb
        (fun x hx y hy => hcompat x hx y (hs hy))
      rw [Finset.card_erase_of_mem he'] at h
      omega
    · have h := ih F (lt_of_le_of_ne hf eq) B (hf.trans he)
        (fun n hn => hc n (hf hn)) hb (me.mono hf) mb hcompat
      have hsize := Finset.card_sdiff_add_card_eq_card hf
      omega

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1.H2 := by
  intro hp hm N _ D E hne he hc me C
  have hn : 4 ≤ N := by
    obtain ⟨n, hn⟩ := hne
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (he hn)).1
    have h3 : n ≠ 3 := fun e => hc n hn (e.symm ▸ Nat.prime_three)
    omega
  refine exchange hp hm N hn E _ he hc ?_ me ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx y hy hxy
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 hxy
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H2_R1
