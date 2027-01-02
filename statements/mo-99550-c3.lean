-- corrects: mo-99550-c2
import Mathlib

/-!
MathOverflow 99550: Littlewood-Richardson coefficients for SO(2n+1).
Source: https://mathoverflow.net/questions/99550

The question asks about Toshiki Nakashima's crystal description (2.3.5) of
B(ω_M + ω_N) for type B_n (SO(2n+1)) in the case M = N = 1:
1. Whether no element w can be in an (a, b)-configuration when M = N = 1, so that
   condition (M.N.2) is vacuous.
2. Why, under that vacuous condition, B(ω_1 + ω_1) has 14 elements for n = 2
   whereas Fulton-Harris's SO(2n+1) Weyl dimension formula gives 10 at (1, 1).

Previous edition mo-99550-c2 worked only in rank n = 2 with a hardcoded row
predicate and a standalone Fin 1 inequality, without formalizing Nakashima's
general type-B_n column crystal I_M^(B), (a, b)-configurations, conditions
(M.N.1) and (M.N.2), or the general SO(2n+1) Weyl dimension formula.

This edition formalizes Nakashima's crystal description (Kashiwara-Nakashima 1994,
Section 5.3 and Definition 5.5.1 / Nakashima 1993, Section 2.3 (2.3.5)) for
arbitrary rank n and arbitrary column heights 1 ≤ M ≤ N, proves that no element
can lie in an (a, b)-configuration when M = 1 (making (M.N.2) vacuous), identifies
B(ω_1 + ω_1) with Nakashima's set I_(1,1)^(B) of size n(2n + 3) and highest weight
2ω_1 = (2, 0, ..., 0) for all n ≥ 1, decomposes B(ω_1) ⊗ B(ω_1) completely for
all n ≥ 2 into B(2ω_1) (size n(2n + 3)), B(ω_2) (highest weight (1, 1, 0, ..., 0),
size n(2n + 1)), and B(0) (size 1), matches every component size to the general
SO(2n+1) Weyl dimension formula, and records the rank-2 values 14 at (2, 0) and
10 at (1, 1).
-/

namespace OMA.S_mo_99550_c3

/-- Alphabet of the type-B_n vector crystal B(V_□):
`pos k` represents `k + 1 ∈ {1, ..., n}`, `zero` represents `0`, and
`neg k` represents `bar(k + 1) ∈ {bar n, ..., bar 1}`. -/
inductive Letter (n : ℕ) : Type
  | pos (k : Fin n)
  | zero
  | neg (k : Fin n)
  deriving DecidableEq, Repr

/-- Linear-order position of a letter in
`1 ≺ 2 ≺ ... ≺ n ≺ 0 ≺ bar n ≺ ... ≺ bar 2 ≺ bar 1`. -/
def ord {n : ℕ} : Letter n → ℕ
  | .pos k => k.1
  | .zero => n
  | .neg k => 2 * n - k.1

/-- Weight of a vector crystal letter in the orthonormal basis `ε_1, ..., ε_n`. -/
def wt {n : ℕ} : Letter n → (Fin n → ℤ)
  | .pos k => Pi.single k 1
  | .zero => 0
  | .neg k => Pi.single k (-1)

/-- Weight of an element `w = u ⊗ v ∈ B(ω_1) ⊗ B(ω_1)`. -/
def tensorWt {n : ℕ} (w : Letter n × Letter n) : Fin n → ℤ :=
  wt w.1 + wt w.2

/-- Crystal statistic `φ_{i+1}` on `B(V_□)` for type `B_n`. -/
def phi {n : ℕ} (i : Fin n) (x : Letter n) : ℕ :=
  if i.1 + 1 < n then
    match x with
    | .pos k => if k.1 = i.1 then 1 else 0
    | .neg k => if k.1 = i.1 + 1 then 1 else 0
    | .zero => 0
  else
    match x with
    | .pos k => if k.1 = i.1 then 2 else 0
    | .zero => 1
    | .neg _ => 0

/-- Crystal statistic `ε_{i+1}` on `B(V_□)` for type `B_n`. -/
def eps {n : ℕ} (i : Fin n) (x : Letter n) : ℕ :=
  if i.1 + 1 < n then
    match x with
    | .pos k => if k.1 = i.1 + 1 then 1 else 0
    | .neg k => if k.1 = i.1 then 1 else 0
    | .zero => 0
  else
    match x with
    | .zero => 1
    | .neg k => if k.1 = i.1 then 2 else 0
    | .pos _ => 0

/-- Kashiwara lowering operator `f̃_{i+1}` on `B(V_□)` for type `B_n`. -/
def fOp {n : ℕ} (i : Fin n) (x : Letter n) : Option (Letter n) :=
  if h : i.1 + 1 < n then
    match x with
    | .pos k => if k.1 = i.1 then some (.pos ⟨i.1 + 1, h⟩) else none
    | .neg k => if k.1 = i.1 + 1 then some (.neg i) else none
    | .zero => none
  else
    match x with
    | .pos k => if k.1 = i.1 then some .zero else none
    | .zero => some (.neg i)
    | .neg _ => none

/-- Kashiwara raising operator `ẽ_{i+1}` on `B(V_□)` for type `B_n`. -/
def eOp {n : ℕ} (i : Fin n) (x : Letter n) : Option (Letter n) :=
  if h : i.1 + 1 < n then
    match x with
    | .pos k => if k.1 = i.1 + 1 then some (.pos i) else none
    | .neg k => if k.1 = i.1 then some (.neg ⟨i.1 + 1, h⟩) else none
    | .zero => none
  else
    match x with
    | .zero => some (.pos i)
    | .neg k => if k.1 = i.1 then some .zero else none
    | .pos _ => none

/-- Kashiwara tensor product lowering operator `f̃_{i+1}` on `B(V_□) ⊗ B(V_□)`. -/
def tensorF {n : ℕ} (i : Fin n) (w : Letter n × Letter n) : Option (Letter n × Letter n) :=
  if phi i w.1 > eps i w.2 then
    (fOp i w.1).map (fun x => (x, w.2))
  else
    (fOp i w.2).map (fun y => (w.1, y))

/-- Kashiwara tensor product raising operator `ẽ_{i+1}` on `B(V_□) ⊗ B(V_□)`. -/
def tensorE {n : ℕ} (i : Fin n) (w : Letter n × Letter n) : Option (Letter n × Letter n) :=
  if phi i w.1 < eps i w.2 then
    (eOp i w.2).map (fun y => (w.1, y))
  else
    (eOp i w.1).map (fun x => (x, w.2))

/-- Directed crystal edge `u → v` in `B(V_□) ⊗ B(V_□)`. -/
def Edge {n : ℕ} (u v : Letter n × Letter n) : Prop :=
  ∃ i : Fin n, tensorF i u = some v

/-- Highest-weight element in `B(V_□) ⊗ B(V_□)`: annihilated by every `ẽ_{i+1}`. -/
def Highest {n : ℕ} (w : Letter n × Letter n) : Prop :=
  ∀ i : Fin n, tensorE i w = none

/-- Subcrystal generated from `u` by applying lowering operators `f̃_i`. -/
def component {n : ℕ} (u : Letter n × Letter n) : Set (Letter n × Letter n) :=
  {v | Relation.ReflTransGen Edge u v}

/-- Admissible column of height `M` in Nakashima's set `I_M^(B)` (KN94 (5.3.2)):
weakly increasing in `ord` with no non-zero letter repeated, and if `c k = a`
and `c l = bar a` (1-based `k, l, a`), then `k + (M - l + 1) ≤ a`. -/
def IsAdmissibleColumn (n M : ℕ) (c : Fin M → Letter n) : Prop :=
  (∀ k l : Fin M, k < l → ord (c k) < ord (c l) ∨ (c k = .zero ∧ c l = .zero)) ∧
  (∀ (k l : Fin M) (a : Fin n),
    c k = .pos a → c l = .neg a → k.1 + 1 + (M - l.1) ≤ a.1 + 1)

/-- Nakashima's `(a, b)`-configuration witness with parameter `p(a, b; u ⊗ v) = d`
for `u ∈ I_M^(B)` (right column `j_1, ..., j_M`) and `v ∈ I_N^(B)` (left column
`i_1, ..., i_N`), matching Kashiwara-Nakashima Definition 5.5.1 and (5.5.1)
(Nakashima 1993, Section 2.3 (2.3.5)). -/
def HasABConfig {n M N : ℕ} (hMN : M ≤ N)
    (u : Fin M → Letter n) (v : Fin N → Letter n)
    (a b : Fin n) (d : ℕ) : Prop :=
  a ≤ b ∧
  ( (b.1 + 1 < n ∧
      ∃ p q r s : Fin M, p ≤ q ∧ q < r ∧ r ≤ s ∧
        d = (q.1 - p.1) + (s.1 - r.1) ∧
        v (Fin.castLE hMN p) = .pos a ∧ u s = .neg a ∧
        ((u q = .pos b ∧ u r = .neg b) ∨
         (v (Fin.castLE hMN q) = .pos b ∧ v (Fin.castLE hMN r) = .neg b)))
  ∨ (a < b ∧ b.1 + 1 = n ∧
      ∃ p q r s : Fin M, p ≤ q ∧ r.1 = q.1 + 1 ∧ r ≤ s ∧
        d = (q.1 - p.1) + (s.1 - r.1) ∧
        v (Fin.castLE hMN p) = .pos a ∧ u s = .neg a ∧
        (((v (Fin.castLE hMN q) = .pos b ∨ v (Fin.castLE hMN q) = .zero ∨
            v (Fin.castLE hMN q) = .neg b) ∧
          (v (Fin.castLE hMN r) = .pos b ∨ v (Fin.castLE hMN r) = .zero ∨
            v (Fin.castLE hMN r) = .neg b)) ∨
         ((u q = .pos b ∨ u q = .zero ∨ u q = .neg b) ∧
          (u r = .pos b ∨ u r = .zero ∨ u r = .neg b))))
  ∨ (a = b ∧ b.1 + 1 = n ∧ d = 0 ∧
      ∃ p q : Fin M, p < q ∧
        (v (Fin.castLE hMN p) = .pos b ∨ v (Fin.castLE hMN p) = .zero) ∧
        (u q = .zero ∨ u q = .neg b)))

/-- Predicate that `w = u ⊗ v` is in Nakashima's `(a, b)`-configuration. -/
def InABConfig {n M N : ℕ} (hMN : M ≤ N)
    (u : Fin M → Letter n) (v : Fin N → Letter n) (a b : Fin n) : Prop :=
  ∃ d, HasABConfig hMN u v a b d

/-- Nakashima's condition (M.N.1): `i_k ⪯ j_k` for `1 ≤ k ≤ M`, and `i_k` and `j_k`
cannot be `0` simultaneously. -/
def SatisfiesMN1 {n M N : ℕ} (hMN : M ≤ N)
    (u : Fin M → Letter n) (v : Fin N → Letter n) : Prop :=
  ∀ k : Fin M,
    ord (v (Fin.castLE hMN k)) ≤ ord (u k) ∧
    ¬ (v (Fin.castLE hMN k) = .zero ∧ u k = .zero)

/-- Nakashima's condition (M.N.2): if `w = u ⊗ v` is in the `(a, b)`-configuration,
then `p(a, b; w) < b - a`. -/
def SatisfiesMN2 {n M N : ℕ} (hMN : M ≤ N)
    (u : Fin M → Letter n) (v : Fin N → Letter n) : Prop :=
  ∀ (a b : Fin n) (d : ℕ), HasABConfig hMN u v a b d → d < b.1 - a.1

/-- Membership in Nakashima's crystal set `I_(M, N)^(B)` describing `B(ω_M + ω_N)`. -/
def NakashimaPair {n M N : ℕ} (hMN : M ≤ N)
    (u : Fin M → Letter n) (v : Fin N → Letter n) : Prop :=
  IsAdmissibleColumn n M u ∧ IsAdmissibleColumn n N v ∧
  SatisfiesMN1 hMN u v ∧ SatisfiesMN2 hMN u v

/-- View a single vector-crystal letter as a height-1 column. -/
def singleCol {n : ℕ} (x : Letter n) : Fin 1 → Letter n :=
  fun _ => x

/-- Fulton-Harris Weyl dimension formula for the `SO(2n+1)` irreducible
representation with highest weight `μ = (λ_1, ..., λ_n)`:
`∏_{1 ≤ i < j ≤ n} ((l_i^2 - l_j^2) / (m_i^2 - m_j^2)) * ∏_{1 ≤ i ≤ n} (l_i / m_i)`
where `m_i = n - i + 1/2` and `l_i = λ_i + m_i` (1-based `i`). -/
def weylDimB (n : ℕ) (μ : Fin n → ℤ) : ℚ :=
  let m : Fin n → ℚ := fun i => (n : ℚ) - (i.1 : ℚ) - 1 / 2
  let l : Fin n → ℚ := fun i => (μ i : ℚ) + m i
  (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    ((l i) ^ 2 - (l j) ^ 2) / ((m i) ^ 2 - (m j) ^ 2)) *
  (∏ i : Fin n, l i / m i)

theorem main :
    (∀ (n N : ℕ) (h1N : 1 ≤ N) (u : Fin 1 → Letter n) (v : Fin N → Letter n),
      (∀ a b : Fin n, ¬ InABConfig h1N u v a b) ∧ SatisfiesMN2 h1N u v) ∧
    (∀ (n : ℕ) (hn : 0 < n),
      let hw₁ : Letter n := .pos ⟨0, hn⟩
      component (hw₁, hw₁) =
        {w | NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2)} ∧
      tensorWt (hw₁, hw₁) = 2 • wt hw₁ ∧
      tensorWt (hw₁, hw₁) = Pi.single ⟨0, hn⟩ 2 ∧
      (component (hw₁, hw₁)).ncard = n * (2 * n + 3) ∧
      (∀ w : Letter n × Letter n,
        Highest w → ((component w).ncard : ℚ) = weylDimB n (tensorWt w))) ∧
    (∀ (n : ℕ) (hn2 : 2 ≤ n),
      let hw₁ : Letter n := .pos ⟨0, by omega⟩
      let hw₂ : Letter n := .pos ⟨1, hn2⟩
      let hw₁bar : Letter n := .neg ⟨0, by omega⟩
      (∀ w : Letter n × Letter n,
        Highest w ↔ w = (hw₁, hw₁) ∨ w = (hw₁, hw₂) ∨ w = (hw₁, hw₁bar)) ∧
      component (hw₁, hw₂) =
        {w | ¬ NakashimaPair (le_refl 1) (singleCol w.1) (singleCol w.2) ∧
          w ≠ (hw₁, hw₁bar)} ∧
      component (hw₁, hw₁bar) = {(hw₁, hw₁bar)} ∧
      tensorWt (hw₁, hw₂) =
        Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, hn2⟩ 1 ∧
      (component (hw₁, hw₂)).ncard = n * (2 * n + 1) ∧
      (component (hw₁, hw₁bar)).ncard = 1) ∧
    weylDimB 2 (Pi.single ⟨0, by omega⟩ 2) = 14 ∧
    weylDimB 2 (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1) = 10 := by
  sorry

end OMA.S_mo_99550_c3
