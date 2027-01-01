import OMAStatements.S_oeis_a023192_c2

/-!
# Forcing the composite positions in a recurring prime pattern

Source: https://oeis.org/A023192
Credit: @thatoneguy006
Credit: @Dugongue for the corrected statement.

H3 is the ordinary prime tuple conjecture. It imposes no conditions on
positions outside a finite set of offsets. To force an unmarked position
j to be composite, enlarge that set until j is its only missing residue
at some prime q. Above q, the translate can then start only at -j mod q.

H2 is a finite construction problem. A way to approach it is to take
q larger than n and all old offsets. For each residue other than j mod q,
choose a new offset at least n in this residue and in a common safe class
modulo each other prime up to the new size bound A.card + q. Larger
primes cannot be covered. The induction below needs only one such
extension at a time and keeps the old exclusions.
-/

namespace OMA.R_oeis_a023192_c2_R1

/-- A large prime translate excludes one residue of its offset. -/
def H1 : Prop :=
  ∀ q k i : ℕ, q.Prime → q < k → (k+i).Prime → (i : ZMod q) ≠ -(k : ZMod q)

/-- Saturate the residues at one auxiliary prime without changing
the marked positions below n or introducing a local obstruction. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (A : Finset ℕ), j < n → j ∉ A →
    (∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ A, (a : ZMod p) ≠ r) →
    ∃ (B : Finset ℕ) (q : ℕ), A ⊆ B ∧
      (∀ i < n, i ∈ B → i ∈ A) ∧
      (∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ B, (a : ZMod p) ≠ r) ∧
      q.Prime ∧ ∀ r : ZMod q, r ≠ (j : ZMod q) → ∃ b ∈ B, (b : ZMod q) = r

/-- Only the listed positions must be prime. -/
def H3 : Prop :=
  ∀ A : Finset ℕ,
    (∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ A, (a : ZMod p) ≠ r) →
    ∀ N : ℕ, ∃ k > N, ∀ a ∈ A, (k+a).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a023192_c2.main := by
  intro miss extend tuples n _ f
  constructor
  · intro many q hq
    obtain ⟨k, pattern, hk⟩ := many.exists_gt q
    exact ⟨-(k : ZMod q), fun i hi => miss q k i hq hk ((pattern i).mp hi)⟩
  intro admissible
  have grow (s : Finset (Fin n)) :
      ∃ (A : Finset ℕ) (T : ℕ),
        (∀ i : Fin n, i.val ∈ A ↔ f i = true) ∧
        (∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ A, (a : ZMod p) ≠ r) ∧
        ∀ k > T, (∀ a ∈ A, (k+a).Prime) →
          ∀ i ∈ s, (k+i.val).Prime → f i = true := by
    induction s using Finset.induction_on with
    | empty =>
      let A := ((Finset.univ : Finset (Fin n)).filter fun i => f i = true).image Fin.val
      refine ⟨A, 0, ?_, ?_, ?_⟩
      · intro i
        constructor
        · intro hi
          obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
          have e : j = i := Fin.ext he
          exact e ▸ (Finset.mem_filter.mp hj).2
        · intro hi
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · intro p hp
        obtain ⟨r, hr⟩ := admissible p hp
        refine ⟨r, ?_⟩
        intro a ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        exact hr j (Finset.mem_filter.mp hj).2
      · intro k hk prime i hi
        exact (Finset.notMem_empty i hi).elim
    | @insert i s _ ih =>
      obtain ⟨A, T, marks, localA, old⟩ := ih
      by_cases hi : f i = true
      · refine ⟨A, T, marks, localA, ?_⟩
        intro k hk prime j hj hp
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact hi
        · exact old k hk prime j h hp
      obtain ⟨B, q, sub, keep, localB, hq, cover⟩ :=
        extend n i.val A i.isLt (fun h => hi ((marks i).mp h)) localA
      refine ⟨B, max T q, ?_, localB, ?_⟩
      · intro j
        exact ⟨fun h => (marks j).mp (keep j j.isLt h), fun h => sub ((marks j).mpr h)⟩
      intro k hk prime j hj hp
      obtain ⟨ht, hqk⟩ := max_lt_iff.mp hk
      rcases Finset.mem_insert.mp hj with eq | h
      · subst j
        obtain ⟨b, hb, he⟩ := cover (-(k : ZMod q)) (miss q k i hq hqk hp).symm
        exact (miss q k b hq hqk (prime b hb) he).elim
      · exact old k ht (fun a ha => prime a (sub ha)) j h hp
  obtain ⟨A, T, marks, localA, forced⟩ := grow Finset.univ
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨k, hk, prime⟩ := tuples A localA (max N T)
  obtain ⟨hn, ht⟩ := max_lt_iff.mp hk
  apply hn.not_ge
  apply hN
  intro i
  exact ⟨fun h => prime i ((marks i).mpr h), forced k ht prime i (Finset.mem_univ _)⟩

end OMA.R_oeis_a023192_c2_R1
