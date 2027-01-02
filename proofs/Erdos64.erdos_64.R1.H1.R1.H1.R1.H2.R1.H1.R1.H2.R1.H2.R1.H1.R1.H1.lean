import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Complete step proof of
`Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`:
Every finite odd-order nilpotent 2-generated group `G = ⟨a, b⟩` (with `a, b, 1` distinct)
has a dyadic cycle `C_{2^k}` (`k ≥ 2`) in its cubic Haar graph `Haar(G; a, b)`.

Proof architecture (pure Mathlib, strong induction on `Nat.card G`):
1. **Abelian base case (`Commute a b`):** Hexagonal lattice projection (`chart`, `exclude2`,
   `exclude4`, `nineteen`, `gap`) gives a 4-, 8-, or 16-cycle directly.
2. **Non-abelian nilpotent quotient (`¬ Commute a b`):** Take a minimal non-abelian quotient
   `Q` of `G`. Since `Q` is finite nilpotent and nontrivial, `Z(Q) ≠ ⊥`, so `Q ⧸ Z(Q)` is a
   finite odd-order non-cyclic 2-generated abelian group. Hence there is an odd prime `p` and a
   surjection `f : G →* Multiplicative (ZMod p × ZMod p)` with `f a = (1, 0)` and `f b = (0, 1)`.
3. **Explicit theta graphs (`θ = true`, length `2^l`) in a quotient of `ZMod p × ZMod p`:**
   - `p = 3`: quotient `ZMod 3` with `(1, 2)`, length `2` (`l = 1`).
   - `p = 5`: `ZMod 5 × ZMod 5`, length `8` (`l = 3`).
   - `p ≥ 7`: universal `Z^2` theta of length `16` (`l = 4`) in `[0..4] × [-1..4]`,
     collision-free modulo every prime `p ≥ 7`.
4. **Lifting & descent:** Lift the three arms (`raiseThree`). If the resulting displacements in
   `f.ker` degenerate, `degenerate` yields a `2^(l+1)`-cycle immediately. Otherwise they generate
   a strictly smaller odd-order nilpotent subgroup `B ≤ f.ker`, and the induction hypothesis
   gives a `2^k`-cycle in `Haar(B; d₁, d₂)` that lifts via `realize` to a `2^(k+l)`-cycle in
   `Haar(G; a, b)`.
-/

namespace NilpotentHaarProof

open SimpleGraph

private lemma cycleNext {m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ i = j + 1 ∨ j = i + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · left; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
    · right; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
  · rintro (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

lemma cyclicOrder {V : Type} {X : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 1 < m)
    (v : Fin m → V) (inj : Function.Injective v)
    (edge : ∀ i, X.Adj (v i) (v (i+1))) : cycleGraph m ⊑ X := by
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  intro i j h
  rcases (cycleNext hm i j).mp h with rfl | rfl
  · exact (edge j).symm
  · exact edge i

/-- A list of lattice positions gives a simple cycle after projection.
The last step can use the displacement d. For any two positions on one
side it suffices to check a short nonzero difference modulo this relation. -/
lemma chart {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (r : ℤ)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) → F z ≠ 1)
    (d : ℤ × ℤ) (rel : F d = 1)
    {m : ℕ} [NeZero m] (hm : 1 < m) (W : Fin m → Bool × ℤ × ℤ)
    (edge : let port := fun z : ℤ × ℤ => (z = (0,0) ∨ z = (1,0) ∨ z = (0,1))
            ∀ i, let u := W i
                 let v := W (i+1)
                 let z := if u.1 then u.2-v.2 else v.2-u.2
                 u.1 ≠ v.1 ∧ (port z ∨ port (z+d) ∨ port (z-d)))
    (apart : let ok := fun z : ℤ × ℤ => (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r)
             ∀ i j, i ≠ j → (W i).1 = (W j).1 →
               let z := (W i).2 - (W j).2
               ok z ∨ ok (z+d) ∨ ok (z-d)) :
    cycleGraph m ⊑ X := by
  have plus (v) : F (v+d) = F v := by rw [add,rel,mul_one]
  have minus (v) : F (v-d) = F v := by simpa only [sub_add_cancel] using (plus (v-d)).symm
  have link (u v : ℤ × ℤ)
      (h : let port := fun z : ℤ × ℤ => (z = (0,0) ∨ z = (1,0) ∨ z = (0,1))
           port (v-u) ∨ port (v-u+d) ∨ port (v-u-d)) :
      X.Adj (false,F u) (true,F v) := by
    rcases h with h | h | h
    · exact edges u v h
    · rw [← plus v]
      exact edges u (v+d) (by rw [add_sub_right_comm]; exact h)
    · rw [← minus v]
      exact edges u (v-d) (by rw [sub_right_comm]; exact h)
  apply cyclicOrder hm (fun i => ((W i).1,F (W i).2))
  · intro i j h
    by_contra ne
    have e := congrArg Prod.fst h
    have c := congrArg Prod.snd h
    have hz : F ((W i).2 - (W j).2) = 1 := by
      apply mul_right_cancel (b := F (W j).2)
      rw [← add,sub_add_cancel,one_mul]
      exact c
    rcases apart i j ne e with a | a | a
    · exact small _ a hz
    · exact small _ a ((plus _).trans hz)
    · exact small _ a ((minus _).trans hz)
  · intro i
    have e := edge i
    generalize W i = u at e ⊢
    generalize W (i+1) = v at e ⊢
    obtain ⟨x,g⟩ := u
    obtain ⟨y,h⟩ := v
    cases x <;> cases y
    · exact (e.1 rfl).elim
    · exact link g h e.2
    · exact (link h g e.2).symm
    · exact (e.1 rfl).elim

lemma signed {G : Type} [Group G] (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (zero : F (0,0) = 1) (r : ℤ)
    (pos : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) →
      (0 < z.1 ∨ (z.1 = 0 ∧ 0 < z.2)) → F z ≠ 1) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ r ∧ |z.2| ≤ r ∧ |z.1+z.2| ≤ r) → F z ≠ 1 := by
  rintro ⟨x,y⟩ h he
  by_cases a : 0 < x ∨ x = 0 ∧ 0 < y
  · exact pos _ h a he
  have inv : F (-x,-y) = 1 := by
    have e := add (x,y) (-x,-y)
    rw [he,one_mul,show ((x,y) : ℤ × ℤ) + (-x,-y) = (0,0) by ext <;> simp,zero] at e
    exact e.symm
  simp only [ne_eq,Prod.mk.injEq,abs_le] at h
  refine pos _ ?_ ?_ inv <;> simp only [ne_eq,Prod.mk.injEq,abs_le] <;> omega

set_option maxHeartbeats 3200000 in
lemma exclude2 {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1) → F z ≠ 1)
    (bad : ¬cycleGraph 4 ⊑ X) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2) → F z ≠ 1 := by
  apply signed F add zero
  intro z h hp e
  by_cases easy : (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1)
  · exact small _ easy e
  have split : z = (0,2) ∨
      z = (1,-2) ∨
      z = (1,1) ∨
      z = (2,-1) ∨
      z = (2,-2) ∨
      z = (2,0) := by
    obtain ⟨x,y⟩ := z
    simp only [ne_eq,Prod.mk.injEq,abs_le] at h hp easy ⊢
    have low : 0 ≤ x := by omega
    have high : x ≤ 2 := by omega
    interval_cases x <;> norm_num at h hp easy ⊢ <;> omega
  apply bad
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chart F add edges 1 small (0,2) e (by decide)
      ![(false,0,0),(true,0,1),(false,0,1),(true,0,2)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (1,-2) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (1,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,-2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,-1),(true,2,-1)]
      (by decide) (by decide)
  · exact chart F add edges 1 small (2,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0)]
      (by decide) (by decide)

set_option maxHeartbeats 3200000 in
lemma exclude4 {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2) → F z ≠ 1)
    (bad : ¬cycleGraph 8 ⊑ X) :
    ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) → F z ≠ 1 := by
  apply signed F add zero
  intro z h hp e
  by_cases easy : (z ≠ (0,0) ∧ |z.1| ≤ 2 ∧ |z.2| ≤ 2 ∧ |z.1+z.2| ≤ 2)
  · exact small _ easy e
  have split : z = (0,3) ∨
      z = (0,4) ∨
      z = (1,-3) ∨
      z = (1,-4) ∨
      z = (1,2) ∨
      z = (1,3) ∨
      z = (2,-3) ∨
      z = (2,-4) ∨
      z = (2,1) ∨
      z = (2,2) ∨
      z = (3,-1) ∨
      z = (3,-2) ∨
      z = (3,-3) ∨
      z = (3,-4) ∨
      z = (3,0) ∨
      z = (3,1) ∨
      z = (4,-1) ∨
      z = (4,-2) ∨
      z = (4,-3) ∨
      z = (4,-4) ∨
      z = (4,0) := by
    obtain ⟨x,y⟩ := z
    simp only [ne_eq,Prod.mk.injEq,abs_le] at h hp easy ⊢
    have low : 0 ≤ x := by omega
    have high : x ≤ 4 := by omega
    interval_cases x <;> norm_num at h hp easy ⊢ <;> omega
  apply bad
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chart F add edges 2 small (0,3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,0,2),(true,0,3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (0,4) e (by decide)
      ![(false,0,0),(true,0,1),(false,0,1),(true,0,2),(false,0,2),(true,0,3),(false,0,3),(true,0,4)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,-1,0),(true,-1,0),(false,-1,-1),(true,0,-1),(false,0,-2),(true,1,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,0,-2),(false,0,-3),(true,1,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,1,1),(true,1,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (1,3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,1,2),(true,1,3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,1,-2),(false,1,-2),(true,2,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,0,-1),(false,0,-2),(true,1,-2),(false,1,-3),(true,2,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,1,2),(false,1,2),(true,2,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (2,2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,2,1),(true,2,2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,1,1),(false,1,1),(true,2,1),(false,2,0),(true,3,0)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-2) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-1),(true,2,-1),(false,2,-1),(true,3,-1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-3) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-1),(true,2,-1),(false,2,-2),(true,3,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,-4) e (by decide)
      ![(false,0,0),(true,0,0),(false,0,-1),(true,1,-1),(false,1,-2),(true,2,-2),(false,2,-3),(true,3,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,2,1),(false,2,1),(true,3,1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (3,1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,3,1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-1) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,4,0)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-2) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,-1),(true,4,-1)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-3) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,-1),(true,3,-1),(false,3,-2),(true,4,-2)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,-4) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,-1),(true,2,-1),(false,2,-2),(true,3,-2),(false,3,-3),(true,4,-3)]
      (by decide) (by decide)
  · exact chart F add edges 2 small (4,0) e (by decide)
      ![(false,0,0),(true,1,0),(false,1,0),(true,2,0),(false,2,0),(true,3,0),(false,3,0),(true,4,0)]
      (by decide) (by decide)

set_option maxHeartbeats 1500000 in
/-- If the two smaller cycles are absent, all nineteen positions of
the hexagon of radius two survive. The bound is attained modulo 19. -/
theorem nineteen {G : Type} [Group G] {X : SimpleGraph (Bool × G)}
    (F : ℤ × ℤ → G) (add : ∀ x y, F (x+y) = F x * F y)
    (edges : ∀ u v : ℤ × ℤ, let z := v-u
      (z = (0,0) ∨ z = (1,0) ∨ z = (0,1)) → X.Adj (false,F u) (true,F v))
    [Fintype G] (zero : F (0,0) = 1)
    (small : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) → F z ≠ 1) :
    19 ≤ Nat.card G ∧ cycleGraph 16 ⊑ X := by
  let S : Fin 19 → ℤ × ℤ :=
    ![(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),
      (0,-1),(0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-2),(2,-1),(2,0)]
  have ok : ∀ i j, i ≠ j → let z := S i - S j
    (z ≠ (0,0) ∧ |z.1| ≤ 4 ∧ |z.2| ≤ 4 ∧ |z.1+z.2| ≤ 4) := by decide
  have inj : Function.Injective (fun i => F (S i)) := by
    intro i j h
    by_contra he
    apply small _ (ok i j he)
    apply mul_right_cancel (b := F (S j))
    rw [← add,sub_add_cancel,one_mul]
    exact h
  constructor
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  · exact chart F add edges 4 small (0,0) zero (by decide)
      ![(false,0,0),(true,0,0),(false,-1,0),(true,-1,0),(false,-2,0),(true,-2,0),(false,-3,0),(true,-3,1),(false,-3,1),(true,-2,1),(false,-2,1),(true,-2,2),(false,-2,2),(true,-1,2),(false,-1,1),(true,0,1)]
      (by decide) (by decide)

theorem gap {G : Type} [Group G] [Fintype G] {a b : G} {X : SimpleGraph (Bool × G)}
    (ha : a ≠ 1) (hb : b ≠ 1) (ne : a ≠ b) (hc : Commute a b)
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (n4 : ¬cycleGraph 4 ⊑ X) (n8 : ¬cycleGraph 8 ⊑ X) :
    19 ≤ Nat.card G ∧ cycleGraph 16 ⊑ X := by
  let F := fun z : ℤ × ℤ => a ^ z.1 * b ^ z.2
  have zero : F (0,0) = 1 := by simp [F]
  have add (u v) : F (u+v) = F u * F v := by
    simp only [F,Prod.fst_add,Prod.snd_add,zpow_add]
    rw [mul_assoc, ← mul_assoc (a^v.1), ((hc.zpow_left v.1).zpow_right u.2).eq]
    simp only [mul_assoc]
  have edge (u v : ℤ × ℤ) (e : v-u = (0,0) ∨ v-u = (1,0) ∨ v-u = (0,1)) :
      X.Adj (false,F u) (true,F v) := by
    rw [hx,fromRel_adj]
    refine ⟨by simp,Or.inl ⟨rfl,rfl,?_⟩⟩
    change F v = F u ∨ F v = a * F u ∨ F v = b * F u
    have eq : F v = F (v-u)*F u := by rw [← add,sub_add_cancel]
    rcases e with e | e | e <;> rw [eq,e] <;> simp [F]
  have one : ∀ z : ℤ × ℤ, (z ≠ (0,0) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1+z.2| ≤ 1) → F z ≠ 1 := by
    apply signed F add zero
    intro z h p
    have split : z = (0,1) ∨ z = (1,0) ∨ z = (1,-1) := by
      obtain ⟨x,y⟩ := z
      simp only [ne_eq,Prod.mk.injEq,abs_le] at h p ⊢
      omega
    rcases split with rfl | rfl | rfl <;> simp [F,ha,hb,mul_inv_eq_one,ne]
  have two := exclude2 F add edge zero one n4
  exact nineteen F add edge zero (exclude4 F add edge zero two n8)

theorem smallBound {G : Type} [Group G] [Fintype G] {a b : G} {X : SimpleGraph (Bool × G)}
    (odd : Odd (Nat.card G)) (ha : a ≠ 1) (hb : b ≠ 1) (ne : a ≠ b) (hc : Commute a b)
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2)))) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X := by
  have large (n : ℕ) (h : cycleGraph n ⊑ X) : n ≤ 2 * Nat.card G := by
    obtain ⟨C⟩ := h
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
      using Fintype.card_le_of_injective C C.injective
  by_cases h : cycleGraph 4 ⊑ X
  · have size : 3 ≤ Nat.card G := by
      let F : Fin 3 → G := ![1,a,b]
      have inj : Function.Injective F := by
        intro i j e
        fin_cases i <;> fin_cases j <;> simp [F,ha,ha.symm,hb,hb.symm,ne,ne.symm] at e ⊢
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Fintype.card_le_of_injective F inj
    exact ⟨2,le_rfl,by decide,by nlinarith,h⟩
  by_cases g : cycleGraph 8 ⊑ X
  · have size := large 8 g
    obtain ⟨s,hs⟩ := odd
    have fifth : 5 ≤ Nat.card G := by omega
    exact ⟨3,by decide,by decide,by nlinarith,g⟩
  obtain ⟨size,c⟩ := gap ha hb ne hc hx h g
  exact ⟨4,by decide,by decide,by nlinarith,c⟩

lemma liftSequence {V U : Type} {X : SimpleGraph V} {Y : SimpleGraph U}
    (π : V → U) (loc : ∀ u v, Y.Adj (π u) v → ∃ w, X.Adj u w ∧ π w = v)
    {m : ℕ} (W : ℕ → U) (edge : ∀ i < m, Y.Adj (W i) (W (i+1)))
    (s : V) (hs : π s = W 0) :
    ∃ P : ℕ → V, P 0 = s ∧ (∀ i ≤ m, π (P i) = W i) ∧
      ∀ i < m, X.Adj (P i) (P (i+1)) := by
  classical
  have next (u : V) (v : U) : ∃ w, Y.Adj (π u) v → X.Adj u w ∧ π w = v := by
    by_cases h : Y.Adj (π u) v
    · obtain ⟨w, hw⟩ := loc u v h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun e => (h e).elim⟩
  choose F hf using next
  let P : ℕ → V := Nat.rec s (fun i z => F z (W (i+1)))
  have proj (i : ℕ) (hi : i ≤ m) : π (P i) = W i := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      have e := edge i hi
      rw [← ih (by omega)] at e
      exact (hf _ _ e).2
  refine ⟨P, rfl, proj, ?_⟩
  intro i hi
  have e := edge i hi
  rw [← proj i hi.le] at e
  exact (hf _ _ e).1

lemma localHaar {G A : Type} [Group G] [Group A] (a b : G) (f : G →* A)
    {X : SimpleGraph (Bool × G)} {Z : SimpleGraph (Bool × A)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (hz : Z = (SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))))
    (u : Bool × G) (v : Bool × A) (h : Z.Adj (u.1, f u.2) v) :
    ∃ w, X.Adj u w ∧ (w.1, f w.2) = v := by
  rw [hz,fromRel_adj] at h
  rw [hx]
  have front (s : u.1 = false) (t : v.1 = true) (g)
      (step : g = u.2 ∨ g = a*u.2 ∨ g = b*u.2) (e : f g = v.2) :
      ∃ w, (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj u w ∧ (w.1, f w.2) = v := by
    refine ⟨(true,g),⟨?_,Or.inl ⟨s,rfl,step⟩⟩,Prod.ext t.symm e⟩
    intro eq
    exact Bool.false_ne_true (s.symm.trans (congrArg Prod.fst eq))
  have back (s : v.1 = false) (t : u.1 = true) (g)
      (step : u.2 = g ∨ u.2 = a*g ∨ u.2 = b*g) (e : f g = v.2) :
      ∃ w, (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj u w ∧ (w.1, f w.2) = v := by
    refine ⟨(false,g),⟨?_,Or.inr ⟨rfl,t,step⟩⟩,Prod.ext s.symm e⟩
    intro eq
    exact Bool.false_ne_true (t.symm.trans (congrArg Prod.fst eq)).symm
  dsimp only at h
  rcases h.2 with ⟨s,t,e | e | e⟩ | ⟨s,t,e | e | e⟩
  · exact front s t _ (Or.inl rfl) e.symm
  · exact front s t _ (Or.inr (Or.inl rfl)) ((map_mul f _ _).trans e.symm)
  · exact front s t _ (Or.inr (Or.inr rfl)) ((map_mul f _ _).trans e.symm)
  · exact back s t _ (Or.inl rfl) e
  · exact back s t (a⁻¹*u.2) (Or.inr (Or.inl (mul_inv_cancel_left _ _).symm))
      (by rw [map_mul,map_inv,e,inv_mul_cancel_left])
  · exact back s t (b⁻¹*u.2) (Or.inr (Or.inr (mul_inv_cancel_left _ _).symm))
      (by rw [map_mul,map_inv,e,inv_mul_cancel_left])

lemma translateHaar {G : Type} [Group G] {a b : G} {X : SimpleGraph (Bool × G)}
    (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (u v : Bool × G) (g : G) (h : X.Adj u v) :
    X.Adj (u.1, u.2*g) (v.1, v.2*g) := by
  rw [hx, fromRel_adj] at h ⊢
  refine ⟨fun e => h.1 (Prod.ext (by
    have he := congrArg Prod.fst e
    exact he) (by
    have he := congrArg Prod.snd e
    exact mul_right_cancel he)), ?_⟩
  have shift (x y : G) (s : y = x ∨ y = a*x ∨ y = b*x) :
      y*g = x*g ∨ y*g = a*(x*g) ∨ y*g = b*(x*g) := by
    rcases s with rfl | rfl | rfl <;> simp only [mul_assoc] <;> tauto
  rcases h.2 with ⟨s,t,e⟩ | ⟨s,t,e⟩
  · exact Or.inl ⟨s,t,shift _ _ e⟩
  · exact Or.inr ⟨s,t,shift _ _ e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/proofs/mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R2.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.lean#L55-L66 (via LTS Wiki)
theorem card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by
  have h_eq : Nat.card (G ⧸ K) * Nat.card K = Nat.card G :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
  have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
  calc
    Nat.card (G ⧸ K) = Nat.card (G ⧸ K) * 1 := (mul_one _).symm
    _ < Nat.card (G ⧸ K) * Nat.card K :=
      (Nat.mul_lt_mul_left hQ_pos).mpr hK_gt
    _ = Nat.card G := h_eq

/-- Choose a quotient of least cardinality retaining noncommuting marks.
Every nontrivial normal subgroup must contain the marked commutator. -/
theorem minimal {G : Type} [Group G] [Fintype G] {a b : G} (nc : ¬ Commute a b) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
      Function.Surjective p ∧ ¬ Commute (p a) (p b) ∧
      ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → p a * p b * (p a)⁻¹ * (p b)⁻¹ ∈ N := by
  classical
  let Good := fun n : ℕ => ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
    Function.Surjective p ∧ ¬ Commute (p a) (p b) ∧ Nat.card Q = n
  have someQ : ∃ n, Good n :=
    ⟨_,G,inferInstance,inferInstance,MonoidHom.id _,Function.surjective_id,nc,rfl⟩
  obtain ⟨Q,gq,fq,p,hp,hn,size⟩ := Nat.find_spec someQ
  refine ⟨Q,gq,fq,p,hp,hn,?_⟩
  intro N hN h
  let q := QuotientGroup.mk' N
  have comm : Commute (q (p a)) (q (p b)) := by
    by_contra ht
    have least := Nat.find_min' someQ (show Good (Nat.card (Q ⧸ N)) from
      ⟨Q ⧸ N,inferInstance,inferInstance,q.comp p,(QuotientGroup.mk'_surjective N).comp hp,ht,rfl⟩)
    exact (card_quotient_lt_of_ne_bot h).not_ge (size.le.trans least)
  apply (QuotientGroup.eq_one_iff _).mp
  change q (p a * p b * (p a)⁻¹ * (p b)⁻¹) = 1
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,comm.eq,mul_inv_cancel_right,mul_inv_cancel]

lemma closePath {V : Type} {X : SimpleGraph V} {m : ℕ} (hm : 1 < m) (P : ℕ → V)
    (step : ∀ i < m, X.Adj (P i) (P (i+1))) (back : P m = P 0)
    (inj : ∀ i < m, ∀ j < m, P i = P j → i = j) : cycleGraph m ⊑ X := by
  let : NeZero m := ⟨by omega⟩
  apply cyclicOrder hm (fun i => P i.val)
  · intro i j h
    exact Fin.ext (inj i i.isLt j j.isLt h)
  intro i
  have one : (1 : Fin m).val = 1 := (Fin.val_one' m).trans (Nat.mod_eq_of_lt hm)
  change X.Adj (P i.val) (P (i+1).val)
  rw [Fin.val_add, one]
  have e := step _ i.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    exact e
  · have he : i.val + 1 = m := by omega
    rw [he,Nat.mod_self]
    rwa [he,back] at e

lemma twoArms {V : Type} {X : SimpleGraph V} {m : ℕ} (hm : 1 < m)
    (P Q : ℕ → V) (p : ∀ i < m, X.Adj (P i) (P (i+1)))
    (q : ∀ i < m, X.Adj (Q i) (Q (i+1)))
    (hs : P 0 = Q 0) (ht : P m = Q m)
    (pi : ∀ i < m, ∀ j < m, P i = P j → i = j)
    (qi : ∀ i, 0 < i → i ≤ m → ∀ j, 0 < j → j ≤ m → Q i = Q j → i = j)
    (disj : ∀ i < m, ∀ j, 0 < j → j ≤ m → P i ≠ Q j) :
    cycleGraph (m*2) ⊑ X := by
  let W := fun i => if i < m then P i else Q (m*2-i)
  have left (i) (hi : i ≤ m) : W i = P i := by
    rcases hi.eq_or_lt with rfl | h
    · simp [W,ht,show i*2-i = i by omega]
    · simp [W,h]
  have right (i) (hi : m ≤ i) : W i = Q (m*2-i) := if_neg hi.not_gt
  apply closePath (by omega) W
  · intro i hi
    by_cases h : i < m
    · rw [left i h.le,left (i+1) h]
      exact p i h
    · rw [right i (by omega),right (i+1) (by omega)]
      have e := q (m*2-(i+1)) (by omega)
      rw [show m*2-(i+1)+1 = m*2-i by omega] at e
      exact e.symm
  · rw [right _ (by omega),left 0 (by omega),Nat.sub_self,hs]
  · intro i hi j hj h
    by_cases a : i < m <;> by_cases b : j < m
    · rw [left i a.le,left j b.le] at h
      exact pi _ a _ b h
    · rw [left i a.le,right j (by omega)] at h
      exact (disj _ a _ (by omega) (by omega) h).elim
    · rw [right i (by omega),left j b.le] at h
      exact (disj _ b _ (by omega) (by omega) h.symm).elim
    · rw [right i (by omega),right j (by omega)] at h
      have := qi _ (by omega) (by omega) _ (by omega) (by omega) h
      omega

/-- The two orientations of a path need not be chosen compatibly. Every
interior point determines the undirected edge and its original index. -/
theorem assemble {V U I : Type} {X : SimpleGraph V} {Y : SimpleGraph U} {m : ℕ}
    (F : U → V) (s t : I → U) (Z : I → ℕ → V)
    (edges : ∀ u v, Y.Adj u v → ∃ e, (u = s e ∧ v = t e) ∨ (u = t e ∧ v = s e))
    (inj : Function.Injective F)
    (left : ∀ e, Z e 0 = F (s e)) (right : ∀ e, Z e m = F (t e))
    (step : ∀ e i, i < m → X.Adj (Z e i) (Z e (i+1)))
    (avoid : ∀ e i, 0 < i → i < m → ∀ u, Z e i ≠ F u)
    (unique : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      Z e i = Z d j → e = d ∧ i = j) :
    ∃ P : U → U → ℕ → V,
      (∀ u v, Y.Adj u v → ∀ i < m, X.Adj (P u v i) (P u v (i+1))) ∧
      (∀ u v w, Y.Adj u v → Y.Adj v w → P u v m = P v w 0) ∧
      (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < m, ∀ j < m,
        P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)) := by
  classical
  have pick (u v : U) : ∃ P : ℕ → V, Y.Adj u v →
      P 0 = F u ∧ P m = F v ∧ (∀ i < m, X.Adj (P i) (P (i+1))) ∧
        ∀ i, 0 < i → i < m → ∃ e k, 0 < k ∧ k < m ∧ P i = Z e k ∧
          ((u = s e ∧ v = t e ∧ k = i) ∨ (u = t e ∧ v = s e ∧ k = m-i)) := by
    by_cases h : Y.Adj u v
    · obtain ⟨e,he⟩ := edges u v h
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨Z e, fun _ => ⟨left e,right e,step e,fun i hi hi' =>
          ⟨e,i,hi,hi',rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩⟩
      · refine ⟨fun i => Z e (m-i), fun _ => ⟨right e, by simp [left], ?_, ?_⟩⟩
        · intro i hi
          have r := step e (m-(i+1)) (by omega)
          rw [show m-(i+1)+1 = m-i by omega] at r
          exact r.symm
        · exact fun i hi hi' => ⟨e,m-i,by omega,by omega,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨fun _ => F u,fun a => (h a).elim⟩
  choose P hP using pick
  refine ⟨P, fun u v h => (hP u v h).2.2.1, fun u v w h h' =>
    (hP u v h).2.1.trans (hP v w h').1.symm, ?_⟩
  intro u v w z huv hwz i hi j hj h
  obtain ⟨start,_,_,one⟩ := hP u v huv
  obtain ⟨start',_,_,two⟩ := hP w z hwz
  by_cases a : i = 0
  · subst i
    rw [start] at h
    by_cases b : j = 0
    · subst j
      rw [start'] at h
      exact Or.inl ⟨inj h,rfl⟩
    obtain ⟨e,k,lo,up,eq,_⟩ := two j (by omega) hj
    exact (avoid e k lo up u (eq.symm.trans h.symm)).elim
  obtain ⟨e,k,lo,up,eq,dir⟩ := one i (by omega) hi
  by_cases b : j = 0
  · subst j
    rw [start'] at h
    exact (avoid e k lo up w (eq.symm.trans h)).elim
  obtain ⟨d,r,lo',up',eq',dir'⟩ := two j (by omega) hj
  rw [eq,eq'] at h
  obtain ⟨rfl,rfl⟩ := unique _ _ lo up _ _ lo' up' h
  rcases dir with ⟨rfl,rfl,hk⟩ | ⟨rfl,rfl,hk⟩ <;>
    rcases dir' with ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,by omega⟩

lemma countPositions {A : Type} [Fintype A] {m : ℕ} (hm : 1 < m)
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j) :
    3 * m ≤ 2 * Nat.card A + 1 := by
  let F : Bool ⊕ Fin 3 × Fin (m-1) → Bool × A :=
    Sum.elim U (fun p => W p.1 (p.2.val+1))
  have inj : Function.Injective F := by
    rintro (a | ⟨e,i⟩) (b | ⟨d,j⟩) h
    · exact congrArg Sum.inl (hu h)
    · exact (away d (j.val+1) (by omega) (by omega) a h.symm).elim
    · exact (away e (i.val+1) (by omega) (by omega) b h).elim
    · obtain ⟨rfl,he⟩ := sep e (i.val+1) (by omega) (by omega) d (j.val+1)
        (by omega) (by omega) h
      have hh : i = j := Fin.ext (by omega)
      rw [hh]
  have size := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at size
  rw [Nat.card_eq_fintype_card]
  omega

/-- Normalize the branch labels by using the first lift itself to choose
the representative at the second branch. This makes its displacement one. -/
theorem raiseThree {G A : Type} [Group G] [Group A] {X : SimpleGraph (Bool × G)}
    {Z : SimpleGraph (Bool × A)} {m : ℕ} (f : G →* A) (hf : Function.Surjective f)
    (π : Bool × G → Bool × A) (hπ : ∀ p, π p = (p.1, f p.2))
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (loc : ∀ u v, Z.Adj (π u) v → ∃ w, X.Adj u w ∧ π w = v)
    (s t : Fin 3 → Bool) (hs : s 0 = false) (ht : t 0 = true)
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A)
    (ini : ∀ e, W e 0 = U (s e)) (fin : ∀ e, W e m = U (t e))
    (edge : ∀ e i, i < m → Z.Adj (W e i) (W e (i+1))) :
    ∃ (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G),
      D 0 = 1 ∧ (∀ e, f (D e) = 1) ∧ (∀ c, π (L c) = U c) ∧
      (∀ e, P e 0 = L (s e)) ∧ (∀ e, P e m = R (L (t e)) (D e)) ∧
      (∀ e i, i ≤ m → π (P e i) = W e i) ∧
      (∀ e i, i < m → X.Adj (P e i) (P e (i+1))) := by
  obtain ⟨g,hg⟩ := hf (U false).2
  let u := ((U false).1,g)
  have he : π u = W 0 0 := by rw [hπ,ini,hs]; exact Prod.ext rfl hg
  obtain ⟨C,c0,cp,ce⟩ := liftSequence π loc _ (edge 0) u he
  let L : Bool → Bool × G := fun c => if c then C m else u
  have rep (c) : π (L c) = U c := by
    cases c
    · exact he.trans ((ini 0).trans (congrArg U hs))
    · exact (cp m le_rfl).trans ((fin 0).trans (congrArg U ht))
  have arms (e) : ∃ P : ℕ → Bool × G, P 0 = L (s e) ∧ P m = (if e = 0 then L true else P m) ∧
      (∀ i ≤ m, π (P i) = W e i) ∧ ∀ i < m, X.Adj (P i) (P (i+1)) := by
    by_cases h : e = 0
    · subst e
      exact ⟨C,by rw [hs,c0]; rfl,by rw [if_pos rfl]; rfl,cp,ce⟩
    obtain ⟨P,p0,pp,pe⟩ := liftSequence π loc _ (edge e) (L (s e)) ((rep _).trans (ini e).symm)
    exact ⟨P,p0,(if_neg h).symm,pp,pe⟩
  choose P hP using arms
  let D := fun e => (L (t e)).2⁻¹ * (P e m).2
  have same (e) : π (P e m) = π (L (t e)) :=
    ((hP e).2.2.1 m le_rfl).trans ((fin e).trans (rep _).symm)
  refine ⟨D,L,P,?_,?_,rep,fun e => (hP e).1,?_,fun e => (hP e).2.2.1,fun e => (hP e).2.2.2⟩
  · have eq := (hP 0).2.1
    rw [if_pos rfl] at eq
    simp [D,ht,eq]
  · intro e
    have eq := same e
    rw [hπ,hπ] at eq
    have ev : f (P e m).2 = f (L (t e)).2 := congrArg Prod.snd eq
    simp [D,ev]
  · intro e
    have eq := same e
    rw [hπ,hπ] at eq
    rw [hr]
    exact Prod.ext (by have a := congrArg Prod.fst eq; exact a)
      (mul_inv_cancel_left _ _).symm

/-- A trivial loop or two coinciding arms give a cycle immediately.
The tests for degeneracy only involve the two remaining displacements. -/
theorem degenerate {G A : Type} [Group G] {X : SimpleGraph (Bool × G)}
    {m : ℕ} (hm : 1 < m) (π : Bool × G → Bool × A)
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (θ : Bool) (s t : Fin 3 → Bool) (hs : s = ![false,false,!θ]) (ht : t = ![true,θ,true])
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j)
    (ini : ∀ e, W e 0 = U (s e)) (fin : ∀ e, W e m = U (t e))
    (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G)
    (start : ∀ e, P e 0 = L (s e)) (last : ∀ e, P e m = R (L (t e)) (D e))
    (proj : ∀ e i, i ≤ m → π (P e i) = W e i)
    (step : ∀ e i, i < m → X.Adj (P e i) (P e (i+1))) (d0 : D 0 = 1) :
    ((θ = false ∧ cycleGraph m ⊑ X) ∨ cycleGraph (m*2) ⊑ X) ∨
      (D 1 ≠ 1 ∧ D 2 ≠ 1 ∧ (θ = true → D 1 ≠ D 2)) := by
  have cmp (e i) (hi : i ≤ m) (d j) (hj : j ≤ m) (h : P e i = P d j) :
      W e i = W d j :=
    (proj _ _ hi).symm.trans ((congrArg π h).trans (proj _ _ hj))
  have distinct (e i) (li : 0 < i) (hi : i < m) (d j) (hj : j ≤ m)
      (h : P e i = P d j) : e = d ∧ i = j := by
    have eq := cmp _ _ hi.le _ _ hj h
    by_cases h0 : j = 0
    · subst j
      rw [ini] at eq
      exact (away _ _ li hi _ eq).elim
    by_cases h1 : j = m
    · subst j
      rw [fin] at eq
      exact (away _ _ li hi _ eq).elim
    exact sep _ _ li hi _ _ (by omega) (by omega) eq
  have pinj (e i) (hi : i < m) (j) (hj : j < m) (h : P e i = P e j) : i = j := by
    by_cases a : 0 < i
    · exact (distinct _ _ a hi _ _ hj.le h).2
    by_cases b : 0 < j
    · exact (distinct _ _ b hj _ _ hi.le h.symm).2.symm
    omega
  have qinj (e i) (li : 0 < i) (hi : i ≤ m) (j) (lj : 0 < j) (hj : j ≤ m)
      (h : P e i = P e j) : i = j := by
    by_cases a : i < m
    · exact (distinct _ _ li a _ _ hj h).2
    by_cases b : j < m
    · exact (distinct _ _ lj b _ _ hi h.symm).2.symm
    omega
  have loop (e) (st : s e = t e) (h : D e = 1) : cycleGraph m ⊑ X := by
    refine closePath hm _ (step e) ?_ (pinj e)
    rw [start,last,hr,h,mul_one,st]
  have parallel (e d) (ne : e ≠ d) (a : θ = true) (h : D e = D d) :
      cycleGraph (m*2) ⊑ X := by
    have b (j) : s j = false := by rw [hs,a]; fin_cases j <;> rfl
    have c (j) : t j = true := by rw [ht,a]; fin_cases j <;> rfl
    refine twoArms hm _ _ (step e) (step d) ?_ ?_ (pinj e) (qinj d) ?_
    · rw [start,start,b,b]
    · rw [last,last,c,c,h]
    · intro i hi j lj hj hij
      by_cases x : 0 < i
      · exact ne (distinct _ _ x hi _ _ hj hij).1
      by_cases y : j < m
      · exact ne (distinct _ _ lj y _ _ hi.le hij.symm).1.symm
      have eq := cmp _ _ hi.le _ _ hj hij
      rw [show i = 0 by omega,show j = m by omega,ini,fin,b,c] at eq
      exact Bool.false_ne_true (hu eq)
  by_cases a : θ = true
  · by_cases h : D 1 = 1
    · exact Or.inl (Or.inr (parallel 1 0 (by decide) a (h.trans d0.symm)))
    by_cases h' : D 2 = 1
    · exact Or.inl (Or.inr (parallel 2 0 (by decide) a (h'.trans d0.symm)))
    by_cases b : D 1 = D 2
    · exact Or.inl (Or.inr (parallel 1 2 (by decide) a b))
    exact Or.inr ⟨h,h',fun _ => b⟩
  have b : θ = false := by cases θ; rfl; exact (a rfl).elim
  by_cases h : D 1 = 1
  · exact Or.inl (Or.inl ⟨b,loop 1 (by rw [hs,ht,b]; rfl) h⟩)
  by_cases h' : D 2 = 1
  · exact Or.inl (Or.inl ⟨b,loop 2 (by rw [hs,ht,b]; rfl) h'⟩)
  exact Or.inr ⟨h,h',fun k => (a k).elim⟩

lemma compressed {B : Type} [Group B] (θ : Bool) (s t : Fin 3 → Bool) (hs : s = ![false,false,!θ]) (ht : t = ![true,θ,true])
    (x y : B) (d : Fin 3 → B) (d0 : d 0 = 1) (dx : d 1 = x) (dy : d 2 = y)
    (diff : θ = true → x ≠ y) :
    ∃ Y : SimpleGraph (Bool × B),
      ((x ≠ y ∧ Y = (SimpleGraph.fromRel (fun u v : Bool × B =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2)))) ∨
       Y = (SimpleGraph.fromRel (fun u v : Bool × B =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2)))) ∧
      ∀ u v, Y.Adj u v → ∃ p : Fin 3 × B,
        (u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)) ∨
        (u = (t p.1,d p.1*p.2) ∧ v = (s p.1,p.2)) := by
  let T := fun u v : Bool × B =>
    ∃ p : Fin 3 × B, u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)
  let r := fun u v : Bool × B =>
    if θ then
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x*u.2 ∨ v.2 = y*u.2)
    else
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then y else x)*u.2)
  have orient (u v) (h : r u v) : T u v := by
    have port (e) (a : u.1 = s e) (b : v.1 = t e) (c : v.2 = d e*u.2) : T u v :=
      ⟨(e,u.2),Prod.ext a rfl,Prod.ext b c⟩
    cases a : θ
    · simp only [r,a,Bool.false_eq_true,if_false] at h
      rcases h with ⟨i,j,k⟩ | ⟨i,k⟩
      · exact port 0 (by rw [hs,i]; rfl) (by rw [ht,j]; rfl) (by rwa [d0,one_mul])
      cases b : u.1
      · apply port 1
        · rw [hs,b]; rfl
        · rw [ht,← i,b,a]; rfl
        · simpa only [b,Bool.false_eq_true,if_false,dx] using k
      · apply port 2
        · rw [hs,b,a]; rfl
        · rw [ht,← i,b]; rfl
        · simpa only [b,if_true,dy] using k
    · simp only [r,a,if_true] at h
      obtain ⟨i,j,k⟩ := h
      rcases k with k | k | k
      · exact port 0 (by rw [hs,i]; rfl) (by rw [ht,j]; rfl) (by rwa [d0,one_mul])
      · exact port 1 (by rw [hs,i]; rfl) (by rw [ht,j,a]; rfl) (by rwa [dx])
      · exact port 2 (by rw [hs,i,a]; rfl) (by rw [ht,j]; rfl) (by rwa [dy])
  refine ⟨fromRel r,?_,?_⟩
  · cases a : θ
    · right
      simp only [r,a,Bool.false_eq_true,if_false]
    · left
      exact ⟨diff a,by simp only [r,a,if_true]⟩
  intro u v h
  rcases (fromRel_adj r u v).mp h with ⟨_,h | h⟩
  · obtain ⟨p,hp⟩ := orient _ _ h
    exact ⟨p,Or.inl hp⟩
  · obtain ⟨p,hp⟩ := orient _ _ h
    exact ⟨p,Or.inr hp.symm⟩

theorem realize {G A : Type} [Group G] [Group A] {X : SimpleGraph (Bool × G)}
    {m : ℕ} (a b : G) (hx : X = (SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))))
    (f : G →* A) (π : Bool × G → Bool × A) (hπ : ∀ p, π p = (p.1, f p.2))
    (R : Bool × G → G → Bool × G)
    (hr : ∀ p g, R p g = (p.1, p.2*g))
    (s t : Fin 3 → Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A) (hu : Function.Injective U)
    (away : ∀ e i, 0 < i → i < m → ∀ c, W e i ≠ U c)
    (sep : ∀ e i, 0 < i → i < m → ∀ d j, 0 < j → j < m →
      W e i = W d j → e = d ∧ i = j)
    (D : Fin 3 → G) (L : Bool → Bool × G) (P : Fin 3 → ℕ → Bool × G)
    (hL : ∀ c, π (L c) = U c)
    (start : ∀ e, P e 0 = L (s e)) (last : ∀ e, P e m = R (L (t e)) (D e))
    (proj : ∀ e i, i ≤ m → π (P e i) = W e i)
    (step : ∀ e i, i < m → X.Adj (P e i) (P e (i+1)))
    (B : Subgroup G) (ker : B ≤ f.ker) (d : Fin 3 → B) (hd : ∀ e, (d e : G) = D e)
    (Y : SimpleGraph (Bool × B)) (edge : ∀ u v, Y.Adj u v → ∃ p : Fin 3 × B,
        (u = (s p.1,p.2) ∧ v = (t p.1,d p.1*p.2)) ∨
        (u = (t p.1,d p.1*p.2) ∧ v = (s p.1,p.2))) :
    ∃ P : (Bool × B) → (Bool × B) → ℕ → (Bool × G),
      (∀ u v, Y.Adj u v → ∀ i < m, X.Adj (P u v i) (P u v (i+1))) ∧
      (∀ u v w, Y.Adj u v → Y.Adj v w → P u v (m) = P v w 0) ∧
      (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < m, ∀ j < m,
        P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)) := by
  let F : Bool × B → Bool × G := fun u => R (L u.1) u.2
  let Z : Fin 3 × B → ℕ → Bool × G := fun p i => R (P p.1 i) p.2
  have act (v) (g : B) : π (R v g) = π v := by
    have hg : f g = 1 := ker g.2
    rw [hr,hπ,hπ]
    simp only [map_mul,hg,mul_one]
  have free (v) (g h : B) (eq : R v g = R v h) : g = h := by
    rw [hr,hr] at eq
    have e := congrArg Prod.snd eq
    exact Subtype.ext (mul_left_cancel e)
  have base (u : Bool × B) : π (F u) = U u.1 := (act _ _).trans (hL _)
  have pos (p : Fin 3 × B) (i) (hi : i < m) : π (Z p i) = W p.1 i :=
    (act _ _).trans (proj _ _ hi.le)
  refine assemble F (fun p : Fin 3 × B => (s p.1,p.2)) (fun p => (t p.1,d p.1*p.2))
    Z edge ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,g⟩ ⟨j,h⟩ eq
    have e := congrArg π eq
    rw [base,base] at e
    have ij : i = j := hu e
    subst j
    exact Prod.ext rfl (free (L i) g h eq)
  · intro p
    change R (P p.1 0) p.2 = R (L (s p.1)) p.2
    rw [start]
  · intro p
    change R (P p.1 m) p.2 = R (L (t p.1)) (↑(d p.1*p.2) : G)
    simp only [last,hr,Subgroup.coe_mul,hd,mul_assoc]
  · intro p i hi
    simp only [Z,hr]
    exact translateHaar hx _ _ _ (step _ _ hi)
  · intro p i li hi u h
    have eq := congrArg π h
    rw [pos _ _ hi,base] at eq
    exact away _ _ li hi _ eq
  · rintro ⟨e,g⟩ i li hi ⟨k,h⟩ j lj hj he
    have eq := congrArg π he
    rw [pos _ _ hi,pos _ _ hj] at eq
    obtain ⟨ek,ij⟩ := sep e i li hi k j lj hj eq
    subst k j
    exact ⟨Prod.ext rfl (free (P e i) g h he),rfl⟩

/- ### Subdivision lifting of a dyadic cycle -/

private lemma lift_cycle_of_subdivision {V U : Type} {X : SimpleGraph V} {Y : SimpleGraph U}
    {m n : ℕ} (hm : 1 < m) (hn : 3 ≤ n)
    (P : U → U → ℕ → V)
    (step : ∀ u v, Y.Adj u v → ∀ i < m, X.Adj (P u v i) (P u v (i + 1)))
    (glue : ∀ u v w, Y.Adj u v → Y.Adj v w → P u v m = P v w 0)
    (sep : ∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < m, ∀ j < m,
      P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w))
    (hY : cycleGraph n ⊑ Y) :
    cycleGraph (n * m) ⊑ X := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨⟨c, hc_inj⟩⟩ := hY
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  let idx : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt k hn0⟩
  have hidx_succ : ∀ k : ℕ, idx (k + 1) = idx k + 1 := fun k => by
    apply Fin.ext
    change (k + 1) % n = (k % n + (1 : Fin n).val) % n
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hadj : ∀ k : ℕ, Y.Adj (c (idx k)) (c (idx (k + 1))) := fun k => by
    apply c.map_rel'
    rw [cycleNext (by omega : 1 < n), hidx_succ]
    right; rfl
  let Q : ℕ → V := fun t => P (c (idx (t / m))) (c (idx (t / m + 1))) (t % m)
  have hQ_step : ∀ t < n * m, X.Adj (Q t) (Q (t + 1)) := by
    intro t _
    have hdm := Nat.div_add_mod t m
    have hlt := Nat.mod_lt t hm0
    by_cases hr : t % m + 1 < m
    · have hdiv : (t + 1) / m = t / m := by
        have h1 : t + 1 = m * (t / m) + (t % m + 1) := by omega
        rw [h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt hr, add_zero]
      have hmod : (t + 1) % m = t % m + 1 := by
        have h1 : t + 1 = m * (t / m) + (t % m + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      change X.Adj (P _ _ (t % m)) (P _ _ ((t + 1) % m))
      rw [hdiv, hmod]
      exact step _ _ (hadj (t / m)) (t % m) hlt
    · have hrm : t % m + 1 = m := by omega
      have hdiv : (t + 1) / m = t / m + 1 := by
        have h1 : t + 1 = m * (t / m + 1) := by nlinarith
        rw [h1, Nat.mul_div_right _ hm0]
      have hmod : (t + 1) % m = 0 := by
        have h1 : t + 1 = m * (t / m + 1) := by nlinarith
        rw [h1, Nat.mul_mod_right]
      have hs := step _ _ (hadj (t / m)) (t % m) hlt
      rw [hrm, glue _ _ _ (hadj (t / m)) (hadj (t / m + 1))] at hs
      change X.Adj (P _ _ (t % m)) (P _ _ ((t + 1) % m))
      rw [hdiv, hmod]
      exact hs
  have hQ_back : Q (n * m) = Q 0 := by
    simp only [Q, Nat.mul_div_cancel _ hm0, Nat.mul_mod_left, Nat.zero_div, Nat.zero_mod]
    have h0 : idx n = idx 0 := Fin.ext (by simp [idx])
    have h1 : idx (n + 1) = idx 1 := Fin.ext (by simp [idx, Nat.add_mod])
    rw [h0, h1]
  have hQ_inj : ∀ i < n * m, ∀ j < n * m, Q i = Q j → i = j := by
    intro i hi j hj heq
    have qi_lt : i / m < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have qj_lt : j / m < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ri_lt : i % m < m := Nat.mod_lt i hm0
    have rj_lt : j % m < m := Nat.mod_lt j hm0
    rcases sep _ _ _ _ (hadj (i / m)) (hadj (j / m)) (i % m) ri_lt (j % m) rj_lt heq with
      ⟨hu, hr⟩ | ⟨huz, hvw⟩
    · have hq_fin : idx (i / m) = idx (j / m) := hc_inj hu
      have hq : i / m = j / m := by
        have := congrArg Fin.val hq_fin
        simpa [idx, Nat.mod_eq_of_lt qi_lt, Nat.mod_eq_of_lt qj_lt] using this
      calc i = m * (i / m) + i % m := (Nat.div_add_mod i m).symm
        _ = m * (j / m) + j % m := by rw [hq, hr]
        _ = j := Nat.div_add_mod j m
    · have h1 : idx (i / m) = idx (j / m + 1) := hc_inj huz
      have h2 : idx (i / m + 1) = idx (j / m) := hc_inj hvw
      have h3 : idx (i / m) = idx (i / m) + 1 + 1 := by
        calc idx (i / m) = idx (j / m + 1) := h1
          _ = idx (j / m) + 1 := hidx_succ _
          _ = idx (i / m + 1) + 1 := by rw [← h2]
          _ = idx (i / m) + 1 + 1 := by rw [hidx_succ]
      have hval := congrArg Fin.val h3
      have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
      simp only [Fin.val_add, h1v] at hval
      set a := (idx (i / m)).val
      have ha : a < n := (idx (i / m)).isLt
      by_cases hlt1 : a + 1 < n
      · rw [Nat.mod_eq_of_lt hlt1] at hval
        by_cases hlt2 : a + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
        · have heq2 : a + 1 + 1 = n := by omega
          rw [heq2, Nat.mod_self] at hval; omega
      · have heq1 : a + 1 = n := by omega
        rw [heq1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
        omega
  exact closePath (by nlinarith) Q hQ_step hQ_back hQ_inj

/- ### Nilpotent group surjection onto `ZMod p × ZMod p` -/

private lemma isCyclic_of_commGroup_sylow_cyclic {M : Type*} [CommGroup M] [Fintype M]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∀ P : Sylow p M, IsCyclic P) :
    IsCyclic M := by
  classical
  have hcard : Nat.card M = ∏ p ∈ (Nat.card M).primeFactors,
      p ^ (Nat.card M).factorization p :=
    (Nat.factorization_prod_pow_eq_self (Nat.card_pos (α := M)).ne').symm
  have hex : ∀ p : ℕ, ∃ g : M, p ∈ (Nat.card M).primeFactors →
      orderOf g = p ^ (Nat.card M).factorization p := by
    intro p
    by_cases hp : p ∈ (Nat.card M).primeFactors
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ Nat.card M := Nat.dvd_of_mem_primeFactors hp
      haveI : Fact p.Prime := ⟨hprime⟩
      let P : Sylow p M := default
      haveI : IsCyclic P := h p hprime hdvd P
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
      refine ⟨x.1, fun _ => ?_⟩
      have hordP : orderOf x = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hx
      have hcardP : Nat.card P = p ^ (Nat.card M).factorization p := P.card_eq_multiplicity
      rw [Subgroup.orderOf_coe, hordP, hcardP]
    · exact ⟨1, fun hp' => (hp hp').elim⟩
  choose g hg using hex
  let S := (Nat.card M).primeFactors
  have hprod : ∀ T : Finset ℕ, T ⊆ S →
      orderOf (∏ p ∈ T, g p) = ∏ p ∈ T, p ^ (Nat.card M).factorization p := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert a T) hsub
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (orderOf (g a)) (orderOf (∏ p ∈ T, g p)) := by
        rw [hg a haS, ih hTsub]
        apply Nat.Coprime.prod_right
        intro q hq
        have hqS : q ∈ S := hTsub hq
        have hne : a ≠ q := fun e => ha (e ▸ hq)
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors haS)
          (Nat.prime_of_mem_primeFactors hqS)).mpr hne).pow _ _
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hg a haS, ih hTsub]
  refine isCyclic_of_orderOf_eq_card (∏ p ∈ S, g p) ?_
  rw [hprod S (Finset.Subset.refl S), ← hcard]

private lemma isCyclic_of_pGroup_quot_le {P : Type*} [CommGroup P] [Fintype P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (hle : Nat.card (P ⧸ (powMonoidHom p : P →* P).range) ≤ p) :
    IsCyclic P := by
  classical
  let φ : P →* P := powMonoidHom p
  let Q := P ⧸ φ.range
  have hQcyc : IsCyclic Q := by
    rcases (Nat.le_iff_lt_or_eq.mp hle) with hlt | heq
    · have hcardQ_dvd : Nat.card Q ∣ Nat.card P := Subgroup.card_quotient_dvd_card φ.range
      obtain ⟨k, hk⟩ := hP.exists_card_eq
      have hQ_eq1 : Nat.card Q = 1 := by
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Fact.out).mp (hk ▸ hcardQ_dvd)
        cases j with
        | zero => simpa using hj
        | succ j' =>
          have hp_le : p ≤ p ^ (j' + 1) := Nat.le_self_pow (Nat.succ_ne_zero j') p
          rw [hj] at hlt
          omega
      haveI : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card heq
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective φ.range q
  refine ⟨⟨x, fun y => ?_⟩⟩
  have hstep : ∀ k : ℕ, ∀ z : P, ∃ m : ℤ, ∃ w : P, z = x ^ m * w ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      intro z
      exact ⟨0, z, by simp⟩
    | succ k ih =>
      intro z
      obtain ⟨m, w, hzw⟩ := ih z
      obtain ⟨r, hr⟩ := hq (QuotientGroup.mk' φ.range w)
      have hquot : QuotientGroup.mk' φ.range (x ^ r) = QuotientGroup.mk' φ.range w := by
        simpa [map_zpow] using hr
      rw [QuotientGroup.mk'_eq_mk'] at hquot
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hquot
      have hw : w = x ^ r * v ^ p := hv.symm
      refine ⟨m + r * (p ^ k : ℕ), v, ?_⟩
      rw [hzw, hw, mul_pow, ← pow_mul, ← zpow_natCast (x ^ r), ← zpow_mul, ← mul_assoc,
        ← zpow_add, pow_succ']
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  obtain ⟨m, w, hmw⟩ := hstep k y
  have hw1 : w ^ (p ^ k) = 1 := by
    rw [← hk, Nat.card_eq_fintype_card]
    exact pow_card_eq_one (x := w)
  rw [hw1, mul_one] at hmw
  exact ⟨m, hmw.symm⟩

private lemma center_ne_bot_of_isNilpotent {Q : Type*} [Group Q] [Nontrivial Q]
    [Group.IsNilpotent Q] : Subgroup.center Q ≠ ⊥ := by
  intro hbot
  have htop : Subgroup.upperCentralSeries Q (Group.nilpotencyClass Q) = ⊤ :=
    upperCentralSeries_nilpotencyClass
  have hall : ∀ n : ℕ, Subgroup.upperCentralSeries Q n = ⊥ := by
    intro n
    induction n with
    | zero => exact Subgroup.upperCentralSeries_zero Q
    | succ n ih =>
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_upperCentralSeries_succ_iff, ih] at hx
      have hxc : x ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun g => by
        have h1 : x * g * x⁻¹ * g⁻¹ = 1 := Subgroup.mem_bot.mp (hx g)
        calc g * x = (x * g * x⁻¹ * g⁻¹)⁻¹ * (x * g) := by group
          _ = 1⁻¹ * (x * g) := by rw [h1]
          _ = x * g := by group
      rwa [hbot] at hxc
  have : (⊤ : Subgroup Q) = ⊥ := htop.symm.trans (hall _)
  exact top_ne_bot this

private lemma nilpotent_surj_zmod_prod {G : Type} [Group G] [Fintype G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hnilp : Group.IsNilpotent G) (hodd : Odd (Nat.card G)) (hnc : ¬ Commute a b) :
    ∃ (p : ℕ), p.Prime ∧ Odd p ∧
      ∃ f : G →* Multiplicative (ZMod p × ZMod p),
        Function.Surjective f ∧
        f a = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) ∧
        f b = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) := by
  classical
  obtain ⟨Q, _, _, q, hq_surj, hq_nc, hq_min⟩ := minimal hnc
  haveI : Group.IsNilpotent Q := Group.nilpotent_of_surjective q hq_surj
  haveI : Nontrivial Q := ⟨⟨q a, q b, fun h => hq_nc (by rw [h])⟩⟩
  have hZ_ne : Subgroup.center Q ≠ ⊥ := center_ne_bot_of_isNilpotent
  have hcomm_mem : q a * q b * (q a)⁻¹ * (q b)⁻¹ ∈ Subgroup.center Q :=
    hq_min (Subgroup.center Q) inferInstance hZ_ne
  let M := Q ⧸ Subgroup.center Q
  let πM : G →* M := (QuotientGroup.mk' (Subgroup.center Q)).comp q
  have hπM_surj : Function.Surjective πM :=
    (QuotientGroup.mk'_surjective _).comp hq_surj
  have hgenM : Subgroup.closure ({πM a, πM b} : Set M) = ⊤ := by
    have e := MonoidHom.map_closure πM ({a, b} : Set G)
    rw [hgen, Subgroup.map_top_of_surjective πM hπM_surj, Set.image_insert_eq,
      Set.image_singleton] at e
    exact e.symm
  have hM_comm : ∀ x y : M, x * y = y * x := by
    have hab_comm : Commute (πM a) (πM b) := by
      change (QuotientGroup.mk' (Subgroup.center Q)) (q a) *
        (QuotientGroup.mk' (Subgroup.center Q)) (q b) =
        (QuotientGroup.mk' (Subgroup.center Q)) (q b) *
        (QuotientGroup.mk' (Subgroup.center Q)) (q a)
      rw [← map_mul (QuotientGroup.mk' (Subgroup.center Q)),
          ← map_mul (QuotientGroup.mk' (Subgroup.center Q))]
      change (↑(q a * q b) : Q ⧸ Subgroup.center Q) = ↑(q b * q a)
      apply QuotientGroup.eq.mpr
      have h1 : (q b * q a)⁻¹ * (q a * q b) ∈ Subgroup.center Q := by
        have heq : q a * q b = (q a * q b * (q a)⁻¹ * (q b)⁻¹) * (q b * q a) := by group
        have h2 : (q b * q a)⁻¹ * (q a * q b) = q a * q b * (q a)⁻¹ * (q b)⁻¹ := by
          calc (q b * q a)⁻¹ * (q a * q b)
              = (q b * q a)⁻¹ * ((q a * q b * (q a)⁻¹ * (q b)⁻¹) * (q b * q a)) := by rw [← heq]
            _ = (q b * q a)⁻¹ * ((q b * q a) * (q a * q b * (q a)⁻¹ * (q b)⁻¹)) := by
                rw [Subgroup.mem_center_iff.mp hcomm_mem]
            _ = q a * q b * (q a)⁻¹ * (q b)⁻¹ := by group
        rwa [h2]
      have h2 : (q a * q b)⁻¹ * (q b * q a) = ((q b * q a)⁻¹ * (q a * q b))⁻¹ := by group
      rw [h2]
      exact (Subgroup.center Q).inv_mem h1
    intro x y
    have hx : x ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hy : y ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hcomm_sub : ∀ u ∈ Subgroup.closure ({πM a, πM b} : Set M),
        ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v := by
      intro u hu
      refine Subgroup.closure_induction (p := fun u _ =>
          ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v) ?_ ?_ ?_ ?_ hu
      · intro s hs v hv
        refine Subgroup.closure_induction (p := fun v _ => Commute s v) ?_ ?_ ?_ ?_ hv
        · intro t ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact Commute.refl _
          · exact hab_comm
          · exact hab_comm.symm
          · exact Commute.refl _
        · exact Commute.one_right _
        · intro v1 v2 _ _ h1 h2; exact h1.mul_right h2
        · intro v1 _ h1; exact h1.inv_right
      · intro v _; exact Commute.one_left _
      · intro u1 u2 _ _ h1 h2 v hv; exact (h1 v hv).mul_left (h2 v hv)
      · intro u1 _ h1 v hv; exact (h1 v hv).inv_left
    exact (hcomm_sub x hx y hy).eq
  letI : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_comm }
  have hM_not_cyc : ¬ IsCyclic M := by
    intro hcyc
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := M)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Q) g0
    have rep : ∀ x : Q, ∃ m : ℤ, ∃ z ∈ Subgroup.center Q, x = g ^ m * z := by
      intro x
      obtain ⟨m, hm⟩ := hg0 (QuotientGroup.mk' (Subgroup.center Q) x)
      have hq' : (↑(g ^ m) : Q ⧸ Subgroup.center Q) = ↑x := by
        simpa [QuotientGroup.mk'_apply, map_zpow] using hm
      exact ⟨m, (g ^ m)⁻¹ * x, QuotientGroup.eq.mp hq', by group⟩
    obtain ⟨m1, z1, hz1, ha_eq⟩ := rep (q a)
    obtain ⟨m2, z2, hz2, hb_eq⟩ := rep (q b)
    apply hq_nc
    change q a * q b = q b * q a
    rw [ha_eq, hb_eq]
    have c1 : z1 * g ^ m2 = g ^ m2 * z1 := (Subgroup.mem_center_iff.mp hz1 _).symm
    have c2 : z1 * z2 = z2 * z1 := (Subgroup.mem_center_iff.mp hz1 _).symm
    have c3 : z2 * g ^ m1 = g ^ m1 * z2 := (Subgroup.mem_center_iff.mp hz2 _).symm
    calc g ^ m1 * z1 * (g ^ m2 * z2)
        = g ^ m1 * (z1 * g ^ m2) * z2 := by group
      _ = g ^ m1 * (g ^ m2 * z1) * z2 := by rw [c1]
      _ = g ^ m1 * g ^ m2 * (z1 * z2) := by group
      _ = g ^ (m1 + m2) * (z2 * z1) := by rw [← zpow_add, c2]
      _ = g ^ (m2 + m1) * (z2 * z1) := by rw [add_comm]
      _ = g ^ m2 * (g ^ m1 * z2) * z1 := by rw [zpow_add]; group
      _ = g ^ m2 * (z2 * g ^ m1) * z1 := by rw [← c3]
      _ = g ^ m2 * z2 * (g ^ m1 * z1) := by group
  have hoddM : Odd (Nat.card M) := hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective πM hπM_surj)
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card M ∧ ∃ P : Sylow p M, ¬ IsCyclic P := by
    by_contra hall
    push_neg at hall
    exact hM_not_cyc (isCyclic_of_commGroup_sylow_cyclic hall)
  obtain ⟨p, hp_prime, hp_dvd, P, hP_nc⟩ := hex_p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := hoddM.of_dvd_nat hp_dvd
  let φM : M →* M := powMonoidHom p
  let φP : P →* P := powMonoidHom p
  have hcardP_gt : p < Nat.card (P ⧸ φP.range) := by
    by_contra hle
    exact hP_nc (isCyclic_of_pGroup_quot_le P.isPGroup' (not_lt.mp hle))
  have hker_eq : ∀ (H : Type) [CommGroup H] [Fintype H],
      Nat.card (H ⧸ (powMonoidHom p : H →* H).range) =
      Nat.card (powMonoidHom p : H →* H).ker := fun H _ _ => by
    let ψ : H →* H := powMonoidHom p
    have h1 : Nat.card (H ⧸ ψ.range) * Nat.card ψ.range = Nat.card H :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.range).symm
    have h2 : Nat.card ψ.range * Nat.card ψ.ker = Nat.card H := by
      have iso := QuotientGroup.quotientKerEquivRange ψ
      have hsub := (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker).symm
      rw [Nat.card_congr iso.toEquiv] at hsub
      exact hsub
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    nlinarith
  have hker_le : Nat.card φP.ker ≤ Nat.card φM.ker := by
    simp only [Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun x : φP.ker => (⟨x.1.1, by
        change (x.1.1 : M) ^ p = 1
        have hx : x.1 ^ p = 1 := x.2
        exact_mod_cast congrArg Subtype.val hx⟩ : φM.ker)) ?_
    intro x y h
    have hv : (x.1.1 : M) = (y.1.1 : M) := congrArg (fun z : φM.ker => (z : M)) h
    exact Subtype.ext (Subtype.ext hv)
  have hcardQ_gt : p < Nat.card (M ⧸ φM.range) := by
    rw [hker_eq M]
    rw [hker_eq P] at hcardP_gt
    exact lt_of_lt_of_le hcardP_gt hker_le
  let E := M ⧸ φM.range
  let qE : M →* E := QuotientGroup.mk' φM.range
  let e1 : E := qE (πM a)
  let e2 : E := qE (πM b)
  have hpow_p : ∀ x : E, x ^ p = 1 := by
    intro x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective φM.range x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
  have hgenE : Subgroup.closure ({e1, e2} : Set E) = ⊤ := by
    have e := MonoidHom.map_closure qE ({πM a, πM b} : Set M)
    rw [hgenM, Subgroup.map_top_of_surjective qE (QuotientGroup.mk'_surjective _),
      Set.image_insert_eq, Set.image_singleton] at e
    exact e.symm
  let ψ : Multiplicative (ZMod p × ZMod p) →* E :=
    { toFun := fun z => e1 ^ (Multiplicative.toAdd z).1.val * e2 ^ (Multiplicative.toAdd z).2.val
      map_one' := by simp
      map_mul' := fun z1 z2 => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        have hpow_mod : ∀ (u : E) (n : ℕ), u ^ (n % p) = u ^ n := fun u n => by
          conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hpow_p u, one_pow, one_mul]
        have h1 : e1 ^ ((Multiplicative.toAdd z1).1 + (Multiplicative.toAdd z2).1).val =
            e1 ^ (Multiplicative.toAdd z1).1.val * e1 ^ (Multiplicative.toAdd z2).1.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        have h2 : e2 ^ ((Multiplicative.toAdd z1).2 + (Multiplicative.toAdd z2).2).val =
            e2 ^ (Multiplicative.toAdd z1).2.val * e2 ^ (Multiplicative.toAdd z2).2.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        rw [h1, h2]
        exact mul_mul_mul_comm _ _ _ _ }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ Subgroup.closure ({e1, e2} : Set E) := by rw [hgenE]; trivial
    have hmem : y ∈ ψ.range := by
      refine Subgroup.closure_induction (p := fun w _ => w ∈ ψ.range) ?_ (ψ.range.one_mem)
        (fun _ _ _ _ h1 h2 => ψ.range.mul_mem h1 h2) (fun _ _ h1 => ψ.range.inv_mem h1) hy
      intro s hs
      rcases hs with rfl | rfl
      · refine ⟨Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
      · refine ⟨Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
    exact hmem
  have hcard_dom : Nat.card (Multiplicative (ZMod p × ZMod p)) = p * p := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hcardE_dvd : Nat.card E ∣ p * p := by
    rw [← hcard_dom]
    exact Subgroup.card_dvd_of_surjective ψ hψ_surj
  have hcardE_eq : Nat.card E = p * p := by
    have hpow : ∃ j ≤ 2, Nat.card E = p ^ j := by
      rw [← sq] at hcardE_dvd
      exact (Nat.dvd_prime_pow hp_prime).mp hcardE_dvd
    obtain ⟨j, hj_le, hj⟩ := hpow
    interval_cases j
    · simp only [pow_zero] at hj
      have : 2 ≤ p := hp_prime.two_le
      have : p < Nat.card E := hcardQ_gt
      omega
    · simp only [pow_one] at hj
      have : p < Nat.card E := hcardQ_gt
      omega
    · simpa [sq] using hj
  have hψ_bij : Function.Bijective ψ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using hcard_dom.trans hcardE_eq.symm))).mpr hψ_surj
      |> fun hinj => ⟨hinj, hψ_surj⟩
  let iso : E ≃* Multiplicative (ZMod p × ZMod p) := (MulEquiv.ofBijective ψ hψ_bij).symm
  let f : G →* Multiplicative (ZMod p × ZMod p) := iso.toMonoidHom.comp (qE.comp πM)
  refine ⟨p, hp_prime, hp_odd, f, iso.surjective.comp ((QuotientGroup.mk'_surjective _).comp hπM_surj), ?_, ?_⟩
  · change iso e1 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]
  · change iso e2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]

/- ### Explicit theta graphs for `p = 3`, `p = 5`, and all `p ≥ 7` -/

private lemma theta_p3 :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod 3 × ZMod 3) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let g : Multiplicative (ZMod 3 × ZMod 3) →* Multiplicative (ZMod 3) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z).1 + 2 * (Multiplicative.toAdd z).2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
        congr 1; ring }
  let U : Bool → Bool × Multiplicative (ZMod 3) :=
    fun c => if c then (false, Multiplicative.ofAdd (1 : ZMod 3))
             else (false, Multiplicative.ofAdd (0 : ZMod 3))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3) := fun e i =>
    if i = 0 then (false, Multiplicative.ofAdd (0 : ZMod 3))
    else if i = 1 then (true, Multiplicative.ofAdd (e.val : ZMod 3))
    else (false, Multiplicative.ofAdd (1 : ZMod 3))
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, g, 1, U, W, ?_, le_rfl,
    by simp [Nat.card_eq_fintype_card], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, (0 : ZMod 3)), ?_⟩
    simp [g]
  · intro a b h
    cases a <;> cases b <;> simp [U] at h ⊢ <;> exact absurd h (by decide)
  · intro e; simp [W, U]
  · intro e; simp [W, U]
  · intro e i hi
    have : i = 0 ∨ i = 1 := by omega
    fin_cases e <;> rcases this with rfl | rfl <;>
      simp only [W, g, fromRel_adj, ne_eq, Prod.mk.injEq] <;> decide
  · intro e i h0 hi c
    have : i = 1 := by omega
    subst this
    cases c <;> simp [W, U]
  · intro e i h0 hi d j hj0 hj h
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1 hj1
    fin_cases e <;> fin_cases d <;> simp [W] at h ⊢ <;> contradiction

private def rawP5 : Fin 3 → Fin 9 → Bool × ZMod 5 × ZMod 5
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (4, 0)), (true, (4, 0)), (false, (3, 0)),
           (true, (3, 0)), (false, (2, 0)), (true, (2, 0)), (false, (2, 4))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 4)), (true, (1, 4)), (false, (1, 3)),
           (true, (2, 3)), (false, (2, 3)), (true, (2, 4)), (false, (2, 4))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (4, 2)),
           (true, (4, 3)), (false, (3, 3)), (true, (3, 4)), (false, (2, 4))]

private lemma rawP5_step_dec : ∀ (e : Fin 3) (i : Fin 8),
    let u := rawP5 e ⟨i.val, by omega⟩
    let v := rawP5 e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = ((1 : ZMod 5), (0 : ZMod 5)) + u.2 ∨ v.2 = ((0 : ZMod 5), (1 : ZMod 5)) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = ((1 : ZMod 5), (0 : ZMod 5)) + v.2 ∨ u.2 = ((0 : ZMod 5), (1 : ZMod 5)) + v.2)) := by
  decide

private lemma rawP5_away_dec : ∀ (e : Fin 3) (i : Fin 9), 0 < i.val → i.val < 8 →
    rawP5 e i ≠ (false, ((0 : ZMod 5), (0 : ZMod 5))) ∧
    rawP5 e i ≠ (false, ((2 : ZMod 5), (4 : ZMod 5))) := by decide

private lemma rawP5_sep_dec : ∀ (e d : Fin 3) (i j : Fin 9),
    0 < i.val → i.val < 8 → 0 < j.val → j.val < 8 →
    rawP5 e i = rawP5 d j → e = d ∧ i = j := by decide

private lemma theta_p5 :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5)),
      1 ≤ l ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod 5 × ZMod 5) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let enc : Bool × ZMod 5 × ZMod 5 → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun p => (p.1, Multiplicative.ofAdd p.2)
  have henc : Function.Injective enc := fun a b h => by
    cases a; cases b; simp [enc] at h; exact Prod.ext h.1 h.2
  let U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun c => enc (if c then (false, ((2 : ZMod 5), (4 : ZMod 5))) else (false, ((0 : ZMod 5), (0 : ZMod 5))))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun e i => enc (if h : i < 9 then rawP5 e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨3, U, W, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp [U, enc] at h ⊢
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi8 : i < 8 := hi
    have hd := rawP5_step_dec e ⟨i, hi8⟩
    simp only [W, show i < 9 by omega, show i + 1 < 9 by omega, dite_true, enc, fromRel_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (rawP5 e ⟨i, by omega⟩).1 = (rawP5 e ⟨i + 1, by omega⟩).1 := congrArg Prod.fst heq
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · left; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
      · right; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
  · intro e i h0 hi c heq
    have hraw := henc (by simpa [W, U, show i < 9 by omega] using heq)
    have ha := rawP5_away_dec e ⟨i, by omega⟩ h0 hi
    cases c
    · exact ha.1 hraw
    · exact ha.2 hraw
  · intro e i h0 hi d j hj0 hj heq
    have hraw := henc (by simpa [W, show i < 9 by omega, show j < 9 by omega] using heq)
    obtain ⟨hed, hij⟩ := rawP5_sep_dec e d ⟨i, by omega⟩ ⟨j, by omega⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private def rawZ : Fin 3 → Fin 17 → Bool × ℤ × ℤ
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (0, -1)), (true, (1, -1)), (false, (1, -1)),
           (true, (2, -1)), (false, (2, -1)), (true, (3, -1)), (false, (3, -1)), (true, (4, -1)),
           (false, (4, -1)), (true, (4, 0)), (false, (4, 0)), (true, (4, 1)), (false, (4, 1)),
           (true, (4, 2)), (false, (3, 2))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 0)), (true, (1, 1)), (false, (1, 1)),
           (true, (1, 2)), (false, (1, 2)), (true, (2, 2)), (false, (2, 1)), (true, (2, 1)),
           (false, (2, 0)), (true, (3, 0)), (false, (3, 0)), (true, (3, 1)), (false, (3, 1)),
           (true, (3, 2)), (false, (3, 2))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (0, 2)),
           (true, (0, 3)), (false, (0, 3)), (true, (0, 4)), (false, (0, 4)), (true, (1, 4)),
           (false, (1, 4)), (true, (2, 4)), (false, (2, 4)), (true, (3, 4)), (false, (3, 3)),
           (true, (3, 3)), (false, (3, 2))]

private lemma rawZ_box : ∀ (e : Fin 3) (i : Fin 17),
    -1 ≤ (rawZ e i).2.1 ∧ (rawZ e i).2.1 ≤ 4 ∧
    -1 ≤ (rawZ e i).2.2 ∧ (rawZ e i).2.2 ≤ 4 := by decide

private lemma rawZ_step_dec : ∀ (e : Fin 3) (i : Fin 16),
    let u := rawZ e ⟨i.val, by omega⟩
    let v := rawZ e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = (1, 0) + u.2 ∨ v.2 = (0, 1) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = (1, 0) + v.2 ∨ u.2 = (0, 1) + v.2)) := by decide

private lemma rawZ_away_dec : ∀ (e : Fin 3) (i : Fin 17), 0 < i.val → i.val < 16 →
    rawZ e i ≠ (false, (0, 0)) ∧ rawZ e i ≠ (false, (3, 2)) := by decide

private lemma rawZ_sep_dec : ∀ (e d : Fin 3) (i j : Fin 17),
    0 < i.val → i.val < 16 → 0 < j.val → j.val < 16 →
    rawZ e i = rawZ d j → e = d ∧ i = j := by decide

private lemma int_cast_zmod_eq {p : ℕ} (hp : 7 ≤ p) {a b : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 4) (hb : -1 ≤ b ∧ b ≤ 4) (h : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hdvd : (p : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_zero] using h
  obtain ⟨k, hk⟩ := hdvd
  have hpZ : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma theta_ge7 {p : ℕ} (hp : 7 ≤ p) :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod p × ZMod p))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p)),
      1 ≤ l ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod p × ZMod p) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let proj : Bool × ℤ × ℤ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun q => (q.1, Multiplicative.ofAdd ((q.2.1 : ZMod p), (q.2.2 : ZMod p)))
  have hproj_inj : ∀ (q1 q2 : Bool × ℤ × ℤ),
      (-1 ≤ q1.2.1 ∧ q1.2.1 ≤ 4) → (-1 ≤ q1.2.2 ∧ q1.2.2 ≤ 4) →
      (-1 ≤ q2.2.1 ∧ q2.2.1 ≤ 4) → (-1 ≤ q2.2.2 ∧ q2.2.2 ≤ 4) →
      proj q1 = proj q2 → q1 = q2 := by
    rintro ⟨b1, x1, y1⟩ ⟨b2, x2, y2⟩ hx1 hy1 hx2 hy2 h
    simp only [proj, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext (int_cast_zmod_eq hp hx1 hx2 h.2.1)
      (int_cast_zmod_eq hp hy1 hy2 h.2.2))
  let U : Bool → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun c => proj (if c then (false, (3, 2)) else (false, (0, 0)))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun e i => proj (if h : i < 17 then rawZ e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨4, U, W, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · exfalso
      have := hproj_inj (false, (0, 0)) (false, (3, 2))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · exfalso
      have := hproj_inj (false, (3, 2)) (false, (0, 0))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · rfl
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi16 : i < 16 := hi
    have hi17 : i < 17 := by omega
    have hi17' : i + 1 < 17 := by omega
    have hW1 : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hW2 : W e (i + 1) = proj (rawZ e ⟨i + 1, hi17'⟩) := by dsimp only [W]; rw [dif_pos hi17']
    rw [hW1, hW2, fromRel_adj]
    have hd := rawZ_step_dec e ⟨i, hi16⟩
    have hcast : ∀ (x y : ℤ × ℤ),
        (y = x ∨ y = (1, 0) + x ∨ y = (0, 1) + x) →
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ (h | h | h)
      · left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · right; left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
      · right; right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (proj (rawZ e ⟨i, hi17⟩)).1 = (proj (rawZ e ⟨i + 1, hi17'⟩)).1 := congrArg Prod.fst heq
      dsimp only [proj] at h1
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · exact Or.inl ⟨h0, h2, hcast _ _ h3⟩
      · exact Or.inr ⟨h0, h2, hcast _ _ h3⟩
  · intro e i h0 hi c heq
    have hi17 : i < 17 := by omega
    have hb := rawZ_box e ⟨i, hi17⟩
    have ha := rawZ_away_dec e ⟨i, hi17⟩ h0 hi
    simp only [W, hi17, dite_true, U] at heq
    cases c
    · exact ha.1 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
    · exact ha.2 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
  · intro e i h0 hi d j hj0 hj heq
    have hi17 : i < 17 := by omega
    have hj17 : j < 17 := by omega
    have hbi := rawZ_box e ⟨i, hi17⟩
    have hbj := rawZ_box d ⟨j, hj17⟩
    have hWe : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hWd : W d j = proj (rawZ d ⟨j, hj17⟩) := by dsimp only [W]; rw [dif_pos hj17]
    have heq' : proj (rawZ e ⟨i, hi17⟩) = proj (rawZ d ⟨j, hj17⟩) := by
      rwa [hWe, hWd] at heq
    have hraw := hproj_inj (rawZ e ⟨i, hi17⟩) (rawZ d ⟨j, hj17⟩)
      ⟨hbi.1, hbi.2.1⟩ ⟨hbi.2.2.1, hbi.2.2.2⟩
      ⟨hbj.1, hbj.2.1⟩ ⟨hbj.2.2.1, hbj.2.2.2⟩ heq'
    obtain ⟨hed, hij⟩ := rawZ_sep_dec e d ⟨i, hi17⟩ ⟨j, hj17⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private lemma theta_for_odd_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod p × ZMod p) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, rfl⟩
    omega
  by_cases h3 : p = 3
  · subst h3; exact theta_p3
  by_cases h5 : p = 5
  · subst h5
    obtain ⟨l, U, W, hl, hU, h0, h1, hedge, haway, hsep⟩ := theta_p5
    exact ⟨Multiplicative (ZMod 5 × ZMod 5), inferInstance, inferInstance, MonoidHom.id _,
      l, U, W, Function.surjective_id, hl, by simp [Nat.card_eq_fintype_card],
      hU, h0, h1, hedge, haway, hsep⟩
  have hp7 : 7 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨l, U, W, hl, hU, h0, h1, hedge, haway, hsep⟩ := theta_ge7 hp7
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcardA : 1 < Nat.card (Multiplicative (ZMod p × ZMod p)) := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
    nlinarith
  exact ⟨Multiplicative (ZMod p × ZMod p), inferInstance, inferInstance, MonoidHom.id _,
    l, U, W, Function.surjective_id, hl, hcardA, hU, h0, h1, hedge, haway, hsep⟩

/- ### Main strong induction on `Nat.card G` -/

theorem nilpotent_haar_cycle :
    ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (a b : G),
      Nat.card G = n →
      Subgroup.closure ({a, b} : Set G) = ⊤ →
      Group.IsNilpotent G →
      Odd (Nat.card G) →
      a ≠ 1 → b ≠ 1 → a ≠ b →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
        (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
          (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ a b hcard hgen hnilp hodd ha hb hab
    classical
    by_cases hcomm : Commute a b
    · obtain ⟨k, hk, _, _, hc⟩ := smallBound hodd ha hb hab hcomm rfl
      exact ⟨k, hk, hc⟩
    obtain ⟨p, hp_prime, hp_odd, f0, hf0_surj, hf0a, hf0b⟩ :=
      nilpotent_surj_zmod_prod hgen hnilp hodd hcomm
    obtain ⟨A, _, _, g, l, U, W, hg_surj, hl1, hcardA, hU_inj, hW0, hW1, hW_edge, hW_away, hW_sep⟩ :=
      theta_for_odd_prime p hp_prime hp_odd
    let f : G →* A := g.comp f0
    have hf_surj : Function.Surjective f := hg_surj.comp hf0_surj
    have hfa : f a = g (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) := by
      simp [f, hf0a]
    have hfb : f b = g (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) := by
      simp [f, hf0b]
    let m := 2 ^ l
    have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : l ≠ 0)
    let π : Bool × G → Bool × A := fun u => (u.1, f u.2)
    let R : Bool × G → G → Bool × G := fun u x => (u.1, u.2 * x)
    let s : Fin 3 → Bool := ![false, false, false]
    let t : Fin 3 → Bool := ![true, true, true]
    have hW_edge' : ∀ e i, i < m →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i + 1)) := by
      simpa only [hfa, hfb] using hW_edge
    have hW0' : ∀ e, W e 0 = U (s e) := fun e => by fin_cases e <;> exact hW0 _
    have hW1' : ∀ e, W e m = U (t e) := fun e => by fin_cases e <;> exact hW1 _
    obtain ⟨D, L, P, hd0, hker, hL, hP0, hPm, hPproj, hPstep⟩ :=
      raiseThree (m := m) f hf_surj π (fun _ => rfl) R (fun _ _ => rfl)
        (localHaar a b f rfl rfl) s t rfl rfl U W hW0' hW1' hW_edge'
    rcases degenerate hm π R (fun _ _ => rfl) true s t rfl rfl U W hU_inj hW_away hW_sep
      hW0' hW1' D L P hP0 hPm hPproj hPstep hd0 with (loop | pair) | ⟨hD1, hD2, hD12⟩
    · exact Bool.noConfusion loop.1
    · exact ⟨l + 1, by omega, by rwa [pow_succ]⟩
    let B := Subgroup.closure ({D 1, D 2} : Set G)
    have hB_le : B ≤ f.ker := by
      apply (Subgroup.closure_le f.ker).2
      intro w hw
      rcases (show w = D 1 ∨ w = D 2 from hw) with rfl | rfl
      · exact hker 1
      · exact hker 2
    have hmem : ∀ e : Fin 3, D e ∈ B := fun e => by
      fin_cases e
      · change D 0 ∈ B; rw [hd0]; exact B.one_mem
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    let d : Fin 3 → B := fun e => ⟨D e, hmem e⟩
    have hgenB : Subgroup.closure ({d 1, d 2} : Set B) = ⊤ := by
      have he : ({d 1, d 2} : Set B) = B.subtype ⁻¹' ({D 1, D 2} : Set G) := by
        ext z; simp [Subtype.ext_iff, d]
      rw [he]
      exact Subgroup.closure_preimage_eq_top ({D 1, D 2} : Set G)
    have hd1 : d 1 ≠ 1 := fun e => hD1 (congrArg B.subtype e)
    have hd2 : d 2 ≠ 1 := fun e => hD2 (congrArg B.subtype e)
    have hd12 : d 1 ≠ d 2 := fun e => hD12 rfl (congrArg B.subtype e)
    have hoddB : Odd (Nat.card B) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card B)
    have hB_lt : Nat.card B < n := by
      rw [← hcard]
      have h1 : Nat.card B ≤ Nat.card f.ker := Subgroup.card_le_of_le hB_le
      have h2 : Nat.card A * Nat.card f.ker = Nat.card G := by
        simpa only [Subgroup.index_ker, f.range_eq_top_of_surjective hf_surj, Subgroup.card_top]
          using f.ker.index_mul_card
      have hker_pos : 0 < Nat.card f.ker := Nat.card_pos
      nlinarith
    obtain ⟨k, hk2, hcycB⟩ := ih (Nat.card B) hB_lt B (d 1) (d 2) rfl hgenB inferInstance hoddB hd1 hd2 hd12
    let Y : SimpleGraph (Bool × B) := SimpleGraph.fromRel (fun u v : Bool × B =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = d 1 * u.2 ∨ v.2 = d 2 * u.2))
    have hYeq : Y = SimpleGraph.fromRel (fun u v : Bool × B =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = d 1 * u.2 ∨ v.2 = d 2 * u.2)) := rfl
    have hd0' : d 0 = 1 := Subtype.ext hd0
    have hYadj : ∀ u v : Bool × B, Y.Adj u v → ∃ p : Fin 3 × B,
        (u = (s p.1, p.2) ∧ v = (t p.1, d p.1 * p.2)) ∨
        (u = (t p.1, d p.1 * p.2) ∧ v = (s p.1, p.2)) := by
      intro u v huv
      rw [SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with ⟨hu, hv, h | h | h⟩ | ⟨hv, hu, h | h | h⟩
      · exact ⟨(0, u.2), Or.inl ⟨Prod.ext hu rfl, Prod.ext hv (by rw [hd0', one_mul]; exact h)⟩⟩
      · exact ⟨(1, u.2), Or.inl ⟨Prod.ext hu rfl, Prod.ext hv h⟩⟩
      · exact ⟨(2, u.2), Or.inl ⟨Prod.ext hu rfl, Prod.ext hv h⟩⟩
      · exact ⟨(0, v.2), Or.inr ⟨Prod.ext hu (by rw [hd0', one_mul]; exact h), Prod.ext hv rfl⟩⟩
      · exact ⟨(1, v.2), Or.inr ⟨Prod.ext hu h, Prod.ext hv rfl⟩⟩
      · exact ⟨(2, v.2), Or.inr ⟨Prod.ext hu h, Prod.ext hv rfl⟩⟩
    obtain ⟨Psub, hsub_step, hsub_glue, hsub_sep⟩ :=
      realize a b rfl f π (fun _ => rfl) R (fun _ _ => rfl) s t U W hU_inj hW_away hW_sep
        D L P hL hP0 hPm hPproj hPstep B hB_le d (fun _ => rfl) Y hYadj
    have h3 : 3 ≤ 2 ^ k := by
      have : 4 ≤ 2 ^ k := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk2)
      omega
    have hlift := lift_cycle_of_subdivision hm h3 Psub hsub_step hsub_glue hsub_sep (hYeq ▸ hcycB)
    refine ⟨k + l, by omega, ?_⟩
    rwa [pow_add]

end NilpotentHaarProof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro G _ _ a b hgen hnilp hodd _ ha hb hab _ _ _ _
  exact NilpotentHaarProof.nilpotent_haar_cycle (Nat.card G) G a b rfl hgen hnilp hodd ha hb hab
