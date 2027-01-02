-- corrects: mo-161917
import Mathlib

/-!
MathOverflow 161917, asked by jaredwilder.

The answer below is an exact finite algorithm. For positive cutoff it only
searches paths, independently of the other axis. The line search tests
lengths below n, with n supplied by the unary code. At nonpositive cutoff
the board can be flattened in any order. No efficiency claim is intended.
-/

namespace OMA.S_mo_161917_c2

abbrev Word (L : ℕ) := Fin L → Bool

def hamming {L : ℕ} (u v : Word L) : ℕ :=
  ∑ i, if u i = v i then 0 else 1

def manhattan {m n : ℕ} (p q : Fin m × Fin n) : ℕ :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val

def lineOK {n L : ℕ} (C : ℤ) (f : Fin n → Word L) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  ∀ i j, (Nat.dist i.val j.val : ℤ) ≤ C →
    hamming (f i) (f j) = Nat.dist i.val j.val

instance {n L : ℕ} (C : ℤ) (f : Fin n → Word L) : Decidable (lineOK C f) := by
  unfold lineOK
  infer_instance

def lengths (n : ℕ) (C : ℤ) : Finset ℕ :=
  insert n ((Finset.range n).filter fun L => ∃ f : Fin n → Word L, lineOK C f)

def bits (n : ℕ) (C : ℤ) : ℕ :=
  (lengths n C).min' ⟨n, Finset.mem_insert_self _ _⟩

def boardOK {m n L : ℕ} (C : ℤ) (F : Fin m × Fin n → Word L) : Prop :=
  Function.Injective F ∧ ∀ p q, (manhattan p q : ℤ) ≤ C →
    hamming (F p) (F q) = manhattan p q

def optimum (m n : ℕ) (C : ℤ) : ℕ :=
  if 1 ≤ C then bits m C + bits n C else bits (m * n) C

theorem main :
    ∀ (m n : ℕ) (C : ℤ), 0 < m → 0 < n →
      (∀ L (F : Fin m × Fin n → Word L), boardOK C F → optimum m n C ≤ L) ∧
      (if 1 ≤ C then
        ∃ (f : Fin m → Word (bits m C)) (g : Fin n → Word (bits n C)),
          lineOK C f ∧ lineOK C g ∧
          boardOK C (fun p : Fin m × Fin n => Fin.append (f p.1) (g p.2))
       else
        ∃ f : Fin (m * n) → Word (bits (m * n) C),
          lineOK C f ∧ boardOK C (f ∘ finProdFinEquiv)) := by
  sorry

end OMA.S_mo_161917_c2
