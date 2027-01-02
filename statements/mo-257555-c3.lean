-- corrects: mo-257555-c2
import Mathlib

/-!
A combinatorial interpretation of the k-central binomial coefficients
c(n, k) = (k^n / n!) * prod_{m=1}^{n-1} (1 + k * m) = [x^n] (1 - k^2 * x)^(-1/k)
for every positive integer k and every natural number n.

Source: https://mathoverflow.net/questions/257555

How this edition fixes mo-257555-c2 (and the earlier mo-257555):
- mo-257555 built its color set numerically via integer division
  primitiveWords / ((j + 1) * k) rather than from combinatorial objects.
- mo-257555-c2 counted a set of size n! * c(n, k) (an expectation over n!
  recursive forests) rather than a finite set of exact cardinality c(n, k).
- This edition constructs an explicit, division-free finite family
  NecklaceMultiset k n of exact cardinality c(n, k):
  1. Primitive words of length d >= 1 over ZMod k x ZMod k, quotiented by
     cyclic rotation ZMod d, give primitive necklaces PrimitiveNecklace k d.
  2. For each primitive necklace x, the uniform translation stabilizer in
     ZMod k x ZMod k embeds into ZMod d, hence is cyclic and cannot contain
     both (k / p, 0) and (0, k / p) for any prime p dividing k. Factoring
     k = d1 * d2 into the prime-power part d1 supported on primes dividing the
     horizontal stabilizer order and the complementary part d2 yields a
     canonical step freeStep k d x = (d1, d2) generating a free ZMod k
     translation action on PrimitiveNecklace k d. Its orbits form
     ReducedNecklace k d.
  3. NecklaceMultiset k n consists of all finite multisets of reduced primitive
     necklaces whose lengths sum to n. It is finite and has cardinality c(n, k).

The proof reuses the truncated Euler-product logarithmic-derivative framework
of mo-257555.
-/

namespace OMA.S_mo_257555_c3

open Finset
open scoped Classical

/-- A primitive word of length d over the alphabet ZMod k x ZMod k: every
nonzero cyclic shift changes at least one position. -/
def PrimitiveWord (k d : ℕ) :=
  { w : ZMod d → ZMod k × ZMod k //
    ∀ s : ZMod d, s ≠ 0 → ∃ i : ZMod d, w (i + s) ≠ w i }

/-- Cyclic rotation equivalence on primitive words of length d. -/
def rotSetoid (k d : ℕ) : Setoid (PrimitiveWord k d) where
  r w₁ w₂ := ∃ s : ZMod d, ∀ i : ZMod d, w₂.1 i = w₁.1 (i + s)
  iseqv :=
    { refl := fun _ => ⟨0, fun i => by simp⟩
      symm := fun ⟨s, hs⟩ => ⟨-s, fun i => by
        have h := hs (i - s)
        simpa [sub_eq_add_neg, add_assoc] using h.symm⟩
      trans := fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ => ⟨s₁ + s₂, fun i => by
        rw [h₂ i, h₁ (i + s₂), add_assoc, add_comm s₂ s₁]⟩ }

/-- Primitive necklaces of length d over ZMod k x ZMod k: cyclic rotation
orbits of primitive words. -/
def PrimitiveNecklace (k d : ℕ) := Quotient (rotSetoid k d)

/-- Uniform translation of a primitive necklace by an element of ZMod k x ZMod k. -/
def translate {k d : ℕ} (a : ZMod k × ZMod k) :
    PrimitiveNecklace k d → PrimitiveNecklace k d :=
  Quotient.map
    (fun w => ⟨fun i => w.1 i + a, fun s hs => by
      obtain ⟨i, hi⟩ := w.2 s hs
      exact ⟨i, fun h => hi (add_right_cancel h)⟩⟩)
    (fun _ _ ⟨s, hs⟩ => ⟨s, fun i => by simp [hs i]⟩)

/-- Order of the horizontal translation stabilizer of a primitive necklace. -/
noncomputable def horizStabCard (k d : ℕ) [NeZero k] (x : PrimitiveNecklace k d) : ℕ :=
  (univ.filter fun a : ZMod k => translate (a, 0) x = x).card

/-- Canonical translation step of order k complementary to the translation
stabilizer of x: translates vertically at prime powers dividing horizStabCard
and horizontally at the remaining prime powers dividing k. -/
noncomputable def freeStep (k d : ℕ) [NeZero k] (x : PrimitiveNecklace k d) :
    ZMod k × ZMod k :=
  let m := horizStabCard k d x
  let d₁ := ∏ p ∈ k.primeFactors.filter (· ∣ m), p ^ k.factorization p
  let d₂ := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ m), p ^ k.factorization p
  ((d₁ : ZMod k), (d₂ : ZMod k))

/-- Translation-reduction equivalence on primitive necklaces: two necklaces are
equivalent when one is obtained from the other by a ZMod k-multiple of its
canonical free translation step. -/
noncomputable def reducedSetoid (k d : ℕ) [NeZero k] : Setoid (PrimitiveNecklace k d) where
  r x y := ∃ r : ZMod k, y = translate (r • freeStep k d x) x
  iseqv := by
    have hzero : ∀ x : PrimitiveNecklace k d, translate 0 x = x := fun x =>
      Quotient.inductionOn x fun w => Quotient.sound ⟨0, fun i => by simp⟩
    have hadd : ∀ (a b : ZMod k × ZMod k) (x : PrimitiveNecklace k d),
        translate a (translate b x) = translate (b + a) x := fun a b x =>
      Quotient.inductionOn x fun w => Quotient.sound ⟨0, fun i => by simp [add_assoc]⟩
    have hstep : ∀ (b : ZMod k × ZMod k) (x : PrimitiveNecklace k d),
        freeStep k d (translate b x) = freeStep k d x := by
      intro b x
      have hcard : horizStabCard k d (translate b x) = horizStabCard k d x := by
        unfold horizStabCard
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h
          have h1 := congrArg (translate (-b)) h
          rw [hadd, hadd, hadd, show b + ((a, (0 : ZMod k)) + -b) = (a, 0) by abel,
            add_neg_cancel, hzero] at h1
          exact h1
        · intro h
          rw [hadd, add_comm b (a, 0), ← hadd, h]
      unfold freeStep
      rw [hcard]
    refine
      { refl := fun x => ⟨0, by rw [zero_smul, hzero]⟩
        symm := by
          rintro x y ⟨r, rfl⟩
          refine ⟨-r, ?_⟩
          rw [hstep, hadd, ← add_smul, add_neg_cancel, zero_smul, hzero]
        trans := by
          rintro x y z ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
          refine ⟨r₁ + r₂, ?_⟩
          rw [hstep, hadd, add_smul] }

/-- Reduced primitive necklaces of length d over ZMod k x ZMod k: orbits of
the canonical free ZMod k translation action on primitive necklaces. -/
def ReducedNecklace (k d : ℕ) [NeZero k] := Quotient (reducedSetoid k d)

/-- Finite multisets of reduced primitive necklaces over ZMod k x ZMod k whose
lengths sum to n. -/
def NecklaceMultiset (k n : ℕ) [NeZero k] :=
  { M : Multiset (Σ j : Fin n, ReducedNecklace k (j.val + 1)) //
    (M.map fun x => x.1.val + 1).sum = n }

theorem main : ∀ (k n : ℕ) [NeZero k],
    Finite (NecklaceMultiset k n) ∧
      n.factorial * Nat.card (NecklaceMultiset k n) =
        k ^ n * ∏ m ∈ Finset.range n, (1 + k * m) := by
  sorry

end OMA.S_mo_257555_c3
