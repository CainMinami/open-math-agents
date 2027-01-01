import OMAReductions.R_oeis_a247225_R1

-- Reduction oeis-a247225.R1.H1.R3
-- Credit: @Cameron-Lyons

/-!
# A247225, R1.H1.R3. Minimal sets of primes that never occur together

Say a finite set of primes is realized if its elements all divide one
term of the sequence. In this definition the index is positive, and a
zero value could never realize a nonempty set (its primeFactors is empty).

* H1 asks for a realization for sets of size at most three and for
  arbitrarily large sets satisfying either of two explicit inequalities.
  The first inequality comes from avoiding the primes other than one
  chosen pivot. The second is for the difficult case containing 2 and
  3, by adjoining both of them first. The bounds are chosen for a
  direct proof by density comparisons and harmonic summation.
* H2 concerns only the remaining sets of size at least four. It asks
  for a single realization when all the one-prime deletions are already
  realized. In particular there is no need to prescribe exponents or
  a time, or to consider composite values that never occur.

The proof uses induction on finite sets. To obtain arbitrarily late
witnesses, adjoin just one prime larger than every term of a prescribed
prefix. The two positions before the simultaneous hit give the requested
adjacent pair. The missing-value and non-prime-power hypotheses are
unnecessary for this implication.

Related work: @PythonProgrammer77's R1.H1.R2 also uses simultaneous
divisibility. Its split is into odd supports and extension by 2. Here
the second question concerns only minimal failures beyond both totient
bounds. The proof needs only nonzero witnesses, using the infimum
definition locally.
-/

namespace OMA.R_oeis_a247225_R1_H1_R3
open Finset OMA.S_oeis_a247225

/-- A single term realizes all the primes in any support of size at most
three, or satisfying one of the two totient inequalities. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
    (S.card ≤ 3 ∨
      (∃ p ∈ S, let Q := ∏ q ∈ S.erase p, q
                2 * Q < 3 * Q.totient) ∨
      (let B := ∏ q ∈ S.filter (fun q => 3 < q), q
       6 * B ≤ 7 * B.totient)) →
    ∃ i : ℕ, 1 ≤ i ∧ S ⊆ (a i).primeFactors

/-- For the other supports, combine witnesses for the one-prime deletions.
The witnesses may occur at unrelated indices and contain other factors. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → 4 ≤ S.card →
    (∀ p ∈ S, let Q := ∏ q ∈ S.erase p, q
              3 * Q.totient ≤ 2 * Q) →
    (let B := ∏ q ∈ S.filter (fun q => 3 < q), q
     7 * B.totient < 6 * B) →
    (∀ p ∈ S, ∃ i : ℕ, 1 ≤ i ∧ S.erase p ⊆ (a i).primeFactors) →
    ∃ i : ℕ, 1 ≤ i ∧ S ⊆ (a i).primeFactors

lemma combine (h₁ : H1) (h₂ : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ i : ℕ, 1 ≤ i ∧ S ⊆ (a i).primeFactors := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 3 ∨
        (∃ p ∈ S, let Q := ∏ q ∈ S.erase p, q
                  2 * Q < 3 * Q.totient) ∨
        (let B := ∏ q ∈ S.filter (fun q => 3 < q), q
         6 * B ≤ 7 * B.totient)
    · exact h₁ S hs h
    push Not at h
    refine h₂ S hs h.1 (fun p hp => le_of_not_gt (h.2.1 p hp)) (lt_of_not_ge h.2.2) ?_
    intro p hp
    exact ih _ (erase_ssubset hp) (fun q hq => hs _ (mem_of_mem_erase hq))

-- The indexing lemmas through a_from_front are from @RoaringRagnar, R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0bf3dce4f1bc6c9fbb17597edcb6bcc5bad6967b/reductions/oeis-a247225.R1.lean#L19-L60
lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

lemma reverse_terms_succ (n : ℕ) :
    (terms (n+1)).reverse = (terms n).reverse ++ [next (terms n)] := by
  simp [terms]

lemma reverse_terms_prefix {n m : ℕ} (h : n ≤ m) :
    (terms n).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [reverse_terms_succ]
    exact ih.trans (List.prefix_append ..)

lemma reverse_terms_getD {n m i : ℕ} (h : n ≤ m) (hi : i < n+4) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨tail,he⟩ := reverse_terms_prefix h
  rw [← he, List.getD_append]
  simpa [terms_length] using hi

lemma a_from_terms {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k+4) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · symm
    exact reverse_terms_getD h (by omega)
  · exact reverse_terms_getD h (by omega)

lemma a_at_next (k : ℕ) : a (k+5) = next (terms k) := by
  rw [a_from_terms (k := k+1) (by omega) (by omega),reverse_terms_succ,
    List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

lemma a_from_front (k i : ℕ) (hi : i < k+4) :
    (terms k).getD i 0 = a (k+4-i) := by
  rw [a_from_terms (k := k) (by omega) (by omega), List.getD_reverse]
  · rw [terms_length, show k+4-1-(k+4-i-1)=i by omega]
  · rw [terms_length]; omega

/-- Only needed at a nonzero witness, so the defining set for the
infimum is nonempty without any separate totality argument. -/
lemma prior_pair (k : ℕ) (hx : a (k+5) ≠ 0) :
    (a (k+5)).Coprime (a (k+3) * a (k+4)) := by
  let l := terms k
  let F := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
    Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1}
  rw [a_at_next] at hx ⊢
  have he : F.Nonempty := by
    by_contra h
    change sInf F ≠ 0 at hx
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hx
    exact hx Nat.sInf_empty
  have hu := (Nat.sInf_mem he : sInf F ∈ F).2.2.2
  change Nat.gcd (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) = 1 at hu
  rw [a_from_front k 0 (by omega), a_from_front k 1 (by omega), Nat.sub_zero,
    show k+4-1 = k+3 by omega, mul_comm] at hu
  exact hu

/-- Enlarge a finite support by a single prime to put a simultaneous
occurrence past any prescribed initial segment. -/
lemma late_witness (h₁ : H1) (h₂ : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∃ k ≥ N, S ⊆ (a (k+5)).primeFactors ∧ a (k+5) ≠ 0 := by
  let V := range (N+5)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes ((∑ j ∈ V, a j)+1)
  obtain ⟨i,_,hw⟩ := combine h₁ h₂ (insert p S) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact hpr
    exact hs _ h)
  have he := Nat.mem_primeFactors.mp (hw (mem_insert_self p S))
  have hi : N+5 ≤ i := by
    by_contra! hl
    have hlo := Nat.le_of_dvd (Nat.pos_of_ne_zero he.2.2) he.2.1
    have hhi : a i ≤ ∑ j ∈ V, a j := single_le_sum (f:=a)
      (fun _ _ => Nat.zero_le _) (show i ∈ V from mem_range.mpr hl)
    omega
  refine ⟨i-5, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 5 ≤ i)]
  exact ⟨fun _ h => hw (mem_insert_of_mem h),he.2.2⟩

lemma escape (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 1 < m) (N : ℕ) :
    ∃ i ≥ N, m.Coprime (a i) ∧ m.Coprime (a (i+1)) := by
  obtain ⟨k,hk,hs,he⟩ := late_witness h₁ h₂ m.primeFactors
      (fun _ h => Nat.prime_of_mem_primeFactors h) N
  have hc : m.Coprime (a (k+3) * a (k+4)) := by
    apply Nat.coprime_of_dvd
    intro p hp hd
    have hd' := Nat.dvd_of_mem_primeFactors (hs (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    exact hp.coprime_iff_not_dvd.mp ((prior_pair k he).of_dvd_left hd')
  exact ⟨k+3,by omega,Nat.coprime_mul_iff_right.mp hc⟩

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1.H1 := by
  intro h₁ h₂ m hm _ _
  exact escape h₁ h₂ m hm

end OMA.R_oeis_a247225_R1_H1_R3
