-- corrects: mo-408653
import Mathlib
/-!
Macdonald II (2.3), https://mathoverflow.net/questions/408653.
A partition of n is encoded by the cumulative column heights of its Young
diagram, padded to n columns. Concavity says the heights are decreasing.
The module type is specified by the cardinalities of the radical powers.
The input Hall multiplication rule is the iterated flag-count definition
for products of semisimple classes. Zero heights contribute the unit.
-/
namespace OMA.S_mo_408653_c2
noncomputable section

def HallPartition (n : ℕ) := {p : Fin (n+1) → Fin (n+1) //
  p 0 = 0 ∧ p (Fin.last n) = Fin.last n ∧ Monotone p ∧
  Antitone (fun i : Fin n => (p i.succ).val - (p i.castSucc).val)}

instance (n : ℕ) : Fintype (HallPartition n) := by classical unfold HallPartition; infer_instance

def col (r : ℕ) : HallPartition r :=
  ⟨fun i => if i = 0 then 0 else Fin.last r, by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · dsimp only; split <;> simp_all
    · intro i j h
      dsimp only
      split
      · exact Fin.zero_le _
      · split
        · grind
        · exact le_rfl
    · intro i j h
      simp only [Fin.succ_ne_zero, if_false]
      split <;> split <;> simp_all <;> grind⟩

def dominates {n : ℕ} (p t : HallPartition n) : Prop := p.val ≤ t.val

abbrev Shape := Σ n, HallPartition n

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]

def q := Nat.card (IsLocalRing.ResidueField R)

def rad (M : Type) [AddCommGroup M] [Module R M] : ℕ → Submodule R M
  | 0 => ⊤
  | k+1 => IsLocalRing.maximalIdeal R • rad M k

structure Model (s : Shape) where
  M : Type
  [group : AddCommGroup M]
  [modR : Module R M]
  [fin : Finite M]
  last : rad R M s.1 = ⊥
  sizes : ∀ i : Fin (s.1+1), Nat.card (rad R M i.val) = q R ^ (s.1 - (s.2.val i).val)

instance {s : Shape} (T : Model R s) : AddCommGroup T.M := T.group
instance {s : Shape} (T : Model R s) : Module R T.M := T.modR
instance {s : Shape} (T : Model R s) : Finite T.M := T.fin

def Flags {n : ℕ} (p : HallPartition n) {s : Shape} (T : Model R s) :=
  {F : Fin (n+1) → Submodule R T.M //
    F 0 = ⊤ ∧ F (Fin.last n) = ⊥ ∧ Antitone F ∧
    (∀ i : Fin n, IsLocalRing.maximalIdeal R • F i.castSucc ≤ F i.succ) ∧
    ∀ i, Nat.card (F i) = q R ^ (n - (p.val i).val)}

variable {A : Type} [CommRing A]

def gen (b : Module.Basis Shape ℤ A) (r : ℕ+) := b ⟨r, col r⟩

def word (b : Module.Basis Shape ℤ A) {n : ℕ} (p : HallPartition n) : A :=
  ∏ i : Fin n, let r := (p.val i.succ).val - (p.val i.castSucc).val
               if h : 0 < r then gen b ⟨r,h⟩ else 1

def block (b : Module.Basis Shape ℤ A) (n : ℕ) : Matrix (HallPartition n) (HallPartition n) ℤ :=
  fun p t => b.repr (word b p) ⟨n,t⟩

theorem main : ∀ (T : ∀ s : Shape, Model R s) (b : Module.Basis Shape ℤ A)
    (hall : ∀ n (p : HallPartition n) s, b.repr (word b p) s = (Nat.card (Flags R p (T s)) : ℤ)),
    (∀ n (p : HallPartition n),
      (∀ s, b.repr (word b p) s ≠ 0 → s.1 = n) ∧
      word b p = ∑ t : HallPartition n, block b n p t • b ⟨n,t⟩ ∧
      block b n p p = 1 ∧
      ∀ t, block b n p t ≠ 0 → dominates p t) ∧
    (∀ s, ∃ P : MvPolynomial ℕ+ ℤ, MvPolynomial.aeval (gen b) P = b s) ∧
    Algebra.adjoin ℤ (Set.range (gen b)) = ⊤ := by sorry
end
end OMA.S_mo_408653_c2
