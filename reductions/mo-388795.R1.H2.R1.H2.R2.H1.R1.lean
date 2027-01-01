import OMAReductions.R_mo_388795_R1_H2_R1_H2_R2
import Mathlib

/-!
# An additional sieve for both length-50 patterns

Credit: @ckpxgfnksd-max
Source: https://mathoverflow.net/questions/388795 (statement by @jarrettbranch).
Parent: @kumagi, https://github.com/lefttosolve2/open-math-agents/pull/401955
The two patterns are due to @alinamuliak and @sunidhiashtekar.

In each pair (p, mask), bit r of mask records exactly whether all
fifteen polynomial values starting at r are coprime to p. The kernel
checks every residue, including zero. The surviving counts, in order,
are 11, 21, 33, 32, 54, 58, 79, 79, 83, 107, 109, 122 in both orientations.
Each p is coprime to 445740, so this sieve applies within each phase.
-/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R2_H1_R1
open OMA.R_mo_388795_R1_H2_R1_H2_R2

private theorem retain (a j : ℕ) (ha : 51 ≤ a)
    (prime : ∀ i ∈ ({0,j,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ),
      (((a+i)^2-(a+i)+4)/2).Prime)
    (table : List (ℕ × ℕ))
    (checked : ∀ w ∈ table, 0 < w.1 ∧ w.1 ≤ 510 ∧ w.1.Coprime 2 ∧
      w.1.Coprime 445740 ∧
      ∀ r : Fin w.1, w.2.testBit r.val =
        [0,j,4,9,13,16,21,24,25,28,33,36,40,45,49].all (fun i =>
          decide (Nat.Coprime (((r.val+i)^2-(r.val+i)+4)/2) w.1))) :
    ∀ w ∈ table, w.2.testBit (a % w.1) = true := by
  intro w hw
  obtain ⟨pos,small,odd,_,bits⟩ := checked w hw
  have row := bits ⟨a % w.1, Nat.mod_lt a pos⟩
  rw [row]
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  have pi := prime i (by simpa using hi)
  have he : a+i ≡ a%w.1+i [MOD w.1] :=
    (Nat.mod_modEq a w.1).symm.add_right i
  have half : ((a+i)^2-(a+i)+4)/2 ≡
      ((a%w.1+i)^2-(a%w.1+i)+4)/2 [MOD w.1] :=
    Nat.ModEq.cancel_left_of_coprime odd (congr_twice he)
  rw [Nat.coprime_iff_gcd_eq_one, ← half.gcd_eq]
  exact Nat.coprime_iff_gcd_eq_one.mp (sieve (by omega : 50 ≤ a+i) pos small pi
    (Nat.ModEq.refl _))

def H1 : Prop :=
  ∀ a : ℕ, 51 ≤ a →
    a % 445740 ∈ ({26886,40146,201306,214566,298206,388986} : Finset ℕ) →
    (∀ w ∈ ([(31,0x44c889c8),
       (47,0x4c88dc9d8899),
       (53,0x19bd98dccdecde),
       (61,0x1acd89dcad9a4b34),
       (79,0x33bbffffe6e6676666e6),
       (83,0x377bbffe6f76e6676e667),
       (107,0x3d98daadccdeddeefffffff37bb),
       (109,0x17b77ba6f76f66f6ef77f9bddbd9),
       (113,0xfffffffffff9bdda4934b24d6ef7),
       (137,0x1ddfffffffcdeedecdeddeefcdeedecdedd),
       (139,0x37b77a2f76f66f6ef77fffffffffe6f76f6),
       (151,0x6f6ef737bb7b37b77bbffffffffffffcdeedec)] : List (ℕ × ℕ)),
      w.2.testBit (a % w.1) = true) →
    ∃ i ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ),
      ¬ (((a+i)^2-(a+i)+4)/2).Prime

def H2 : Prop :=
  ∀ a : ℕ, 51 ≤ a →
    a % 445740 ∈ ({56706,147486,231126,244386,405546,418806} : Finset ℕ) →
    (∀ w ∈ ([(31,0x44c889c8),
       (47,0x4c88dc9d8899),
       (53,0x19bd99d8cdecde),
       (61,0x12cda9dc8d9acb34),
       (79,0x33b3ffffeee6676666e6),
       (83,0x377b3ffeef76e6676e667),
       (107,0x3d99daad8cdeddecfffffff77bb),
       (109,0x17b77b2ef76f66f6ef67fbbddbd9),
       (113,0xfffffffffffbbddac934b2496ef6),
       (137,0x1d9fffffffddeedecdeddecfddeedecdedd),
       (139,0x37b77a2f76f66f6ef67fffffffffeef76f6),
       (151,0x6f6ef677bb7b37b77b3ffffffffffffddeedec)] : List (ℕ × ℕ)),
      w.2.testBit (a % w.1) = true) →
    ∃ i ∈ ({0,48,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ),
      ¬ (((a+i)^2-(a+i)+4)/2).Prime

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 a ha j hj
  rcases hj with ⟨rfl,phase⟩ | ⟨rfl,phase⟩
  · by_contra! allPrime
    obtain ⟨i,hi,miss⟩ := h1 a ha phase (retain a 1 ha allPrime _ (by decide +kernel))
    exact miss (allPrime i hi)
  · by_contra! allPrime
    obtain ⟨i,hi,miss⟩ := h2 a ha phase (retain a 48 ha allPrime _ (by decide +kernel))
    exact miss (allPrime i hi)

end OMA.R_mo_388795_R1_H2_R1_H2_R2_H1_R1
