import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-
Proof of Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1:
Abelian-kernel theta-lifting on transitive odd-order actions <p, q> on O.
-/

namespace SolvableAbelianKerTheta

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



/- ### Exact length-4 theta witness in Bool × (ZMod 3 × ZMod 3) -/

private def rawP3 : Fin 3 → Fin 5 → Bool × ZMod 3 × ZMod 3
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (0, 2)), (true, (1, 2)), (false, (1, 1))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 0)), (true, (1, 1)), (false, (1, 1))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (2, 1)), (true, (2, 1)), (false, (1, 1))]

private lemma rawP3_step_dec : ∀ (e : Fin 3) (i : Fin 4),
    let u := rawP3 e ⟨i.val, by omega⟩
    let v := rawP3 e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = ((1 : ZMod 3), (0 : ZMod 3)) + u.2 ∨ v.2 = ((0 : ZMod 3), (1 : ZMod 3)) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = ((1 : ZMod 3), (0 : ZMod 3)) + v.2 ∨ u.2 = ((0 : ZMod 3), (1 : ZMod 3)) + v.2)) := by
  decide

private lemma rawP3_away_dec : ∀ (e : Fin 3) (i : Fin 5), 0 < i.val → i.val < 4 →
    rawP3 e i ≠ (false, ((0 : ZMod 3), (0 : ZMod 3))) ∧
    rawP3 e i ≠ (false, ((1 : ZMod 3), (1 : ZMod 3))) := by decide

private lemma rawP3_sep_dec : ∀ (e d : Fin 3) (i j : Fin 5),
    0 < i.val → i.val < 4 → 0 < j.val → j.val < 4 →
    rawP3 e i = rawP3 d j → e = d ∧ i = j := by decide

private lemma theta_p3_exact :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod 3 × ZMod 3))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3 × ZMod 3)),
      1 ≤ l ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod 3 × ZMod 3) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let enc : Bool × ZMod 3 × ZMod 3 → Bool × Multiplicative (ZMod 3 × ZMod 3) :=
    fun p => (p.1, Multiplicative.ofAdd p.2)
  have henc : Function.Injective enc := fun a b h => by
    cases a; cases b; simp [enc] at h; exact Prod.ext h.1 h.2
  let U : Bool → Bool × Multiplicative (ZMod 3 × ZMod 3) :=
    fun c => enc (if c then (false, ((1 : ZMod 3), (1 : ZMod 3))) else (false, ((0 : ZMod 3), (0 : ZMod 3))))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3 × ZMod 3) :=
    fun e i => enc (if h : i < 5 then rawP3 e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨2, U, W, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp [U, enc] at h ⊢
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi4 : i < 4 := hi
    have hd := rawP3_step_dec e ⟨i, hi4⟩
    simp only [W, show i < 5 by omega, show i + 1 < 5 by omega, dite_true, enc, fromRel_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (rawP3 e ⟨i, by omega⟩).1 = (rawP3 e ⟨i + 1, by omega⟩).1 := congrArg Prod.fst heq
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
    have hraw := henc (by simpa [W, U, show i < 5 by omega] using heq)
    have ha := rawP3_away_dec e ⟨i, by omega⟩ h0 hi
    cases c
    · exact ha.1 hraw
    · exact ha.2 hraw
  · intro e i h0 hi d j hj0 hj heq
    have hraw := henc (by simpa [W, show i < 5 by omega, show j < 5 by omega] using heq)
    obtain ⟨hed, hij⟩ := rawP3_sep_dec e d ⟨i, by omega⟩ ⟨j, by omega⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private lemma theta_for_odd_prime_exact (r : ℕ) (hr : r.Prime) (hodd : Odd r) :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod r × ZMod r))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod r × ZMod r)),
      1 ≤ l ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod r × ZMod r) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod r)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod r), (1 : ZMod r)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    rcases hodd with ⟨k, rfl⟩
    omega
  by_cases h3 : r = 3
  · subst h3; exact theta_p3_exact
  by_cases h5 : r = 5
  · subst h5; exact theta_p5
  have hr7 : 7 ≤ r := by
    rcases hodd with ⟨k, rfl⟩
    omega
  exact theta_ge7 hr7

/- ### Normalizing a surjection G →* Multiplicative (ZMod r × ZMod r) -/

private lemma normalize_zmod_prod {O : Type} [Fintype O] (p q : Equiv.Perm O)
    {r : ℕ} (hr : r.Prime)
    (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* Multiplicative (ZMod r × ZMod r))
    (hsurj : Function.Surjective f) :
    ∃ (φ : Multiplicative (ZMod r × ZMod r) ≃* Multiplicative (ZMod r × ZMod r)),
      φ (f ⟨p, Subgroup.subset_closure (by simp)⟩) = Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod r)) ∧
      φ (f ⟨q, Subgroup.subset_closure (by simp)⟩) = Multiplicative.ofAdd ((0 : ZMod r), (1 : ZMod r)) := by
  haveI : Fact r.Prime := ⟨hr⟩
  set gp : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) := ⟨p, Subgroup.subset_closure (by simp)⟩
  set gq : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) := ⟨q, Subgroup.subset_closure (by simp)⟩
  set u : ZMod r × ZMod r := Multiplicative.toAdd (f gp)
  set v : ZMod r × ZMod r := Multiplicative.toAdd (f gq)
  set det : ZMod r := u.1 * v.2 - u.2 * v.1
  have hmem : ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)),
      ∃ a b : ZMod r, Multiplicative.toAdd (f g) = (a * u.1 + b * v.1, a * u.2 + b * v.2) := by
    intro g
    rcases g with ⟨x, hx⟩
    refine Subgroup.closure_induction (p := fun y hy => ∃ a b : ZMod r,
        Multiplicative.toAdd (f ⟨y, hy⟩) = (a * u.1 + b * v.1, a * u.2 + b * v.2))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases (show y = p ∨ y = q from hy) with rfl | rfl
      · exact ⟨1, 0, by simp [u, gp]⟩
      · exact ⟨0, 1, by simp [v, gq]⟩
    · refine ⟨0, 0, ?_⟩
      change Multiplicative.toAdd (f 1) = _
      simp
      rfl
    · rintro y z hy hz ⟨a1, b1, h1⟩ ⟨a2, b2, h2⟩
      refine ⟨a1 + a2, b1 + b2, ?_⟩
      have hmul : (⟨y * z, Subgroup.mul_mem _ hy hz⟩ : Subgroup.closure ({p, q} : Set (Equiv.Perm O))) =
          ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [hmul, map_mul, toAdd_mul, h1, h2]
      ext <;> dsimp <;> ring
    · rintro y hy ⟨a, b, h1⟩
      refine ⟨-a, -b, ?_⟩
      have hinv : (⟨y⁻¹, Subgroup.inv_mem _ hy⟩ : Subgroup.closure ({p, q} : Set (Equiv.Perm O))) =
          (⟨y, hy⟩ : Subgroup.closure ({p, q} : Set (Equiv.Perm O)))⁻¹ := rfl
      rw [hinv, map_inv, toAdd_inv, h1]
      ext <;> dsimp <;> ring
  have hdet : det ≠ 0 := by
    intro h0
    have hlin : ∀ z : ZMod r × ZMod r,
        ∃ a b : ZMod r, z = (a * u.1 + b * v.1, a * u.2 + b * v.2) := by
      intro z
      obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd z)
      obtain ⟨a, b, hab⟩ := hmem g
      rw [hg, toAdd_ofAdd] at hab
      exact ⟨a, b, hab⟩
    by_cases hv : v = (0, 0)
    · obtain ⟨a1, _, h1⟩ := hlin (1, 0)
      obtain ⟨a2, _, h2⟩ := hlin (0, 1)
      have hv1 : v.1 = 0 := congrArg Prod.fst hv
      have hv2 : v.2 = 0 := congrArg Prod.snd hv
      simp only [hv1, hv2, mul_zero, add_zero, Prod.mk.injEq] at h1 h2
      have hu2 : u.2 = 0 := by
        by_contra hu2
        have ha1 : a1 = 0 := (mul_eq_zero.mp h1.2.symm).resolve_right hu2
        rw [ha1, zero_mul] at h1
        exact one_ne_zero h1.1
      rw [hu2, mul_zero] at h2
      exact one_ne_zero h2.2
    · have hkill : ∀ z : ZMod r × ZMod r, v.2 * z.1 - v.1 * z.2 = 0 := by
        intro z
        obtain ⟨a, b, hz⟩ := hlin z
        have hz1 : z.1 = a * u.1 + b * v.1 := congrArg Prod.fst hz
        have hz2 : z.2 = a * u.2 + b * v.2 := congrArg Prod.snd hz
        rw [hz1, hz2]
        have : v.2 * (a * u.1 + b * v.1) - v.1 * (a * u.2 + b * v.2) = a * det := by
          dsimp [det]; ring
        rw [this, h0, mul_zero]
      have h10 := hkill (1, 0)
      have h01 := hkill (0, 1)
      simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h10 h01
      exact hv (Prod.ext h01 h10)
  let M : ZMod r × ZMod r → ZMod r × ZMod r :=
    fun z => (det⁻¹ * (v.2 * z.1 - v.1 * z.2), det⁻¹ * (-u.2 * z.1 + u.1 * z.2))
  let Minv : ZMod r × ZMod r → ZMod r × ZMod r :=
    fun z => (z.1 * u.1 + z.2 * v.1, z.1 * u.2 + z.2 * v.2)
  have hML : Function.LeftInverse Minv M := by
    intro ⟨x, y⟩
    ext <;> dsimp [M, Minv]
    · have : det⁻¹ * (v.2 * x - v.1 * y) * u.1 + det⁻¹ * (-u.2 * x + u.1 * y) * v.1 =
          det⁻¹ * det * x := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet, one_mul]
    · have : det⁻¹ * (v.2 * x - v.1 * y) * u.2 + det⁻¹ * (-u.2 * x + u.1 * y) * v.2 =
          det⁻¹ * det * y := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet, one_mul]
  have hMR : Function.RightInverse Minv M := by
    intro ⟨x, y⟩
    ext <;> dsimp [M, Minv]
    · have : det⁻¹ * (v.2 * (x * u.1 + y * v.1) - v.1 * (x * u.2 + y * v.2)) =
          det⁻¹ * det * x := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet, one_mul]
    · have : det⁻¹ * (-u.2 * (x * u.1 + y * v.1) + u.1 * (x * u.2 + y * v.2)) =
          det⁻¹ * det * y := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet, one_mul]
  let φ : Multiplicative (ZMod r × ZMod r) ≃* Multiplicative (ZMod r × ZMod r) :=
    { toFun := fun z => Multiplicative.ofAdd (M (Multiplicative.toAdd z))
      invFun := fun z => Multiplicative.ofAdd (Minv (Multiplicative.toAdd z))
      left_inv := fun z => by simp [hML _]
      right_inv := fun z => by simp [hMR _]
      map_mul' := fun x y => by
        simp only [toAdd_mul, ← ofAdd_add]
        congr 1; ext <;> dsimp [M] <;> ring }
  refine ⟨φ, ?_, ?_⟩
  · change Multiplicative.ofAdd (M u) = Multiplicative.ofAdd (1, 0)
    congr 1; ext <;> dsimp [M]
    · have : det⁻¹ * (v.2 * u.1 - v.1 * u.2) = det⁻¹ * det := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet]
    · ring
  · change Multiplicative.ofAdd (M v) = Multiplicative.ofAdd (0, 1)
    congr 1; ext <;> dsimp [M]
    · ring
    · have : det⁻¹ * (-u.2 * v.1 + u.1 * v.2) = det⁻¹ * det := by dsimp [det]; ring
      rw [this, inv_mul_cancel₀ hdet]

/- ### Core abelian-kernel theta-lifting theorem on Bool × O -/

private lemma cycle_of_abelian_ker_theta
    {O : Type} [Fintype O] [Nonempty O] (p q : Equiv.Perm O)
    (htrans : MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O)
    (hodd : Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))))
    {A : Type} [Group A] [Fintype A]
    (f : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) →* A)
    (hf_surj : Function.Surjective f)
    (x₀ : O) (hstab : ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f g = 1)
    (hker_comm : ∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f g = 1 → f h = 1 → Commute g h)
    {l : ℕ} (hl1 : 1 ≤ l)
    (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A)
    (hU_inj : Function.Injective U)
    (hW0 : ∀ e, W e 0 = U false)
    (hW1 : ∀ e, W e (2 ^ l) = U true)
    (hW_edge : ∀ e i, i < 2 ^ l →
      (SimpleGraph.fromRel (fun u v : Bool × A =>
        u.1 = false ∧ v.1 = true ∧
          (v.2 = u.2 ∨
           v.2 = f ⟨p, Subgroup.subset_closure (by simp)⟩ * u.2 ∨
           v.2 = f ⟨q, Subgroup.subset_closure (by simp)⟩ * u.2))).Adj
        (W e i) (W e (i + 1)))
    (hW_away : ∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c)
    (hW_sep : ∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
      W e i = W d j → e = d ∧ i = j) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
  classical
  let G := Subgroup.closure ({p, q} : Set (Equiv.Perm O))
  let gp : G := ⟨p, Subgroup.subset_closure (by simp)⟩
  let gq : G := ⟨q, Subgroup.subset_closure (by simp)⟩
  let X : SimpleGraph (Bool × O) := SimpleGraph.fromRel (fun u v : Bool × O =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  have hex : ∀ x : O, ∃ g : G, g.1 x₀ = x := fun x => htrans.exists_smul_eq x₀ x
  choose γ hγ using hex
  let π : O → A := fun x => f (γ x)
  have hπ_mul : ∀ (g : G) (x : O), π (g.1 x) = f g * π x := by
    intro g x
    have hfix : ((γ (g.1 x))⁻¹ * (g * γ x)).1 x₀ = x₀ := by
      change (γ (g.1 x)).1⁻¹ (g.1 ((γ x).1 x₀)) = x₀
      rw [hγ x]
      exact (congrArg (γ (g.1 x)).1.symm (hγ (g.1 x)).symm).trans ((γ (g.1 x)).1.symm_apply_apply x₀)
    have hf1 : f ((γ (g.1 x))⁻¹ * (g * γ x)) = 1 := hstab _ hfix
    rw [map_mul, map_inv, map_mul] at hf1
    exact inv_mul_eq_one.mp hf1
  have hπ_x0 : π x₀ = 1 := hstab (γ x₀) (hγ x₀)
  have hπ_surj : Function.Surjective π := by
    intro a
    obtain ⟨g, hg⟩ := hf_surj a
    exact ⟨g.1 x₀, by rw [hπ_mul, hπ_x0, mul_one, hg]⟩
  let m := 2 ^ l
  have hW1m : ∀ e, W e m = U true := hW1
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : l ≠ 0)
  have hstep_ex : ∀ (e : Fin 3) (i : ℕ), ∃ s : G,
      i < m →
      (W e (i + 1)).2 = f s * (W e i).2 ∧
      (∀ x : O, X.Adj ((W e i).1, x) ((W e (i + 1)).1, s.1 x)) := by
    intro e i
    by_cases hi : i < m
    · have hadj := hW_edge e i hi
      rw [fromRel_adj] at hadj
      rcases hadj.2 with ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩
      · refine ⟨1, fun _ => ⟨by rw [h3]; simp, fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).trans h2)), ?_⟩
        left; exact ⟨h1, h2, Or.inl rfl⟩
      · refine ⟨gp, fun _ => ⟨by rw [h3], fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).trans h2)), ?_⟩
        left; exact ⟨h1, h2, Or.inr (Or.inl rfl)⟩
      · refine ⟨gq, fun _ => ⟨by rw [h3], fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).trans h2)), ?_⟩
        left; exact ⟨h1, h2, Or.inr (Or.inr rfl)⟩
      · refine ⟨1, fun _ => ⟨by rw [h3]; simp, fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).symm.trans h2)), ?_⟩
        right; exact ⟨h1, h2, Or.inl rfl⟩
      · refine ⟨gp⁻¹, fun _ => ⟨by rw [map_inv, h3, inv_mul_cancel_left], fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).symm.trans h2)), ?_⟩
        right; refine ⟨h1, h2, Or.inr (Or.inl ?_)⟩
        exact (p.apply_symm_apply x).symm
      · refine ⟨gq⁻¹, fun _ => ⟨by rw [map_inv, h3, inv_mul_cancel_left], fun x => ?_⟩⟩
        rw [fromRel_adj]; refine ⟨fun h => Bool.noConfusion (h1.symm.trans ((congrArg Prod.fst h).symm.trans h2)), ?_⟩
        right; refine ⟨h1, h2, Or.inr (Or.inr ?_)⟩
        exact (q.apply_symm_apply x).symm
    · exact ⟨1, fun h => (hi h).elim⟩
  choose step hstep using hstep_ex
  let u : Fin 3 → ℕ → G := fun e => Nat.rec 1 (fun i acc => step e i * acc)
  have hu_proj : ∀ e i, i ≤ m → f (u e i) * (U false).2 = (W e i).2 := by
    intro e i hi
    induction i with
    | zero => simp [u, hW0 e]
    | succ i ih =>
      have hi' : i < m := by omega
      change f (step e i * u e i) * (U false).2 = (W e (i + 1)).2
      rw [map_mul, mul_assoc, ih (by omega), (hstep e i hi').1]
  have hu_pi : ∀ e i, i ≤ m → ∀ x : O, π x = (U false).2 →
      ((W e i).1, π ((u e i).1 x)) = W e i := by
    intro e i hi x hx
    refine Prod.ext rfl ?_
    rw [hπ_mul, hx, hu_proj e i hi]
  have hu_adj : ∀ e i, i < m → ∀ x : O,
      X.Adj ((W e i).1, (u e i).1 x) ((W e (i + 1)).1, (u e (i + 1)).1 x) := by
    intro e i hi x
    exact (hstep e i hi).2 ((u e i).1 x)
  let D : Fin 3 → G := fun e => (u 0 m)⁻¹ * u e m
  have hD0 : D 0 = 1 := inv_mul_cancel _
  have hDker : ∀ e : Fin 3, f (D e) = 1 := by
    intro e
    have h1 : f (u e m) * (U false).2 = (U true).2 := (hu_proj e m le_rfl).trans (congrArg Prod.snd (hW1 e))
    have h0 : f (u 0 m) * (U false).2 = (U true).2 := (hu_proj 0 m le_rfl).trans (congrArg Prod.snd (hW1 0))
    have heq : f (u e m) = f (u 0 m) := mul_right_cancel (h1.trans h0.symm)
    simp [D, map_mul, map_inv, heq]
  by_cases hdeg : ∃ (x : O), π x = (U false).2 ∧
      ∃ (e₁ e₂ : Fin 3), e₁ ≠ e₂ ∧ (u e₁ m).1 x = (u e₂ m).1 x
  · rcases hdeg with ⟨x, hx, e₁, e₂, hne, hsame⟩
    let P₁ : ℕ → Bool × O := fun i => ((W e₁ i).1, (u e₁ i).1 x)
    let P₂ : ℕ → Bool × O := fun i => ((W e₂ i).1, (u e₂ i).1 x)
    have hproj1 : ∀ i ≤ m, (fun v : Bool × O => (v.1, π v.2)) (P₁ i) = W e₁ i :=
      fun i hi => hu_pi e₁ i hi x hx
    have hproj2 : ∀ i ≤ m, (fun v : Bool × O => (v.1, π v.2)) (P₂ i) = W e₂ i :=
      fun i hi => hu_pi e₂ i hi x hx
    have hcyc : cycleGraph (m * 2) ⊑ X := twoArms hm P₁ P₂
      (fun i hi => hu_adj e₁ i hi x)
      (fun i hi => hu_adj e₂ i hi x)
      (by simp [P₁, P₂, u, hW0])
      (by simp [P₁, P₂, hW1m, hsame])
      (fun i hi j hj heq => by
        have hw : W e₁ i = W e₁ j := by
          rw [← hproj1 i hi.le, ← hproj1 j hj.le, heq]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · exact hj0.symm
          · exact absurd (hw.symm.trans (hW0 e₁)) (hW_away e₁ j (by omega) hj false)
        · by_cases hj0 : j = 0
          · subst hj0
            exact absurd (hw.trans (hW0 e₁)) (hW_away e₁ i (by omega) hi false)
          · exact (hW_sep e₁ i (by omega) hi e₁ j (by omega) hj hw).2)
      (fun i hi0 hi j hj0 hj heq => by
        have hw : W e₂ i = W e₂ j := by
          rw [← hproj2 i hi, ← hproj2 j hj, heq]
        by_cases him : i = m
        · subst him
          by_cases hjm : j = m
          · exact hjm.symm
          · exact absurd (hw.symm.trans (hW1 e₂)) (hW_away e₂ j hj0 (by omega) true)
        · by_cases hjm : j = m
          · subst hjm
            exact absurd (hw.trans (hW1 e₂)) (hW_away e₂ i hi0 (by omega) true)
          · exact (hW_sep e₂ i hi0 (by omega) e₂ j hj0 (by omega) hw).2)
      (fun i hi j hj0 hj heq => by
        have hw : W e₁ i = W e₂ j := by
          rw [← hproj1 i hi.le, ← hproj2 j hj, heq]
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hjm : j = m
          · subst hjm
            have : U false = U true := by rw [← hW0 e₁, hw, hW1 e₂]
            exact Bool.noConfusion (hU_inj this)
          · exact hW_away e₂ j hj0 (by omega) false (hw.symm.trans (hW0 e₁))
        · by_cases hjm : j = m
          · subst hjm
            exact hW_away e₁ i (by omega) hi true (hw.trans (hW1 e₂))
          · exact hne (hW_sep e₁ i (by omega) hi e₂ j hj0 (by omega) hw).1)
    exact ⟨l + 1, by omega, by rwa [pow_succ]⟩
  · push Not at hdeg
    obtain ⟨y₀, hy₀⟩ := hπ_surj (U false).2
    let B := Subgroup.closure ({D 1, D 2} : Set G)
    have hB_ker : ∀ b : B, f b.1 = 1 := by
      have hle : B ≤ f.ker := (Subgroup.closure_le f.ker).2 (by
        intro w hw
        rcases (show w = D 1 ∨ w = D 2 from hw) with rfl | rfl
        · exact hDker 1
        · exact hDker 2)
      intro b; exact hle b.2
    let _ : CommGroup B :=
      { (inferInstance : Group B) with
        mul_comm := fun a b => Subtype.ext (hker_comm a.1 b.1 (hB_ker a) (hB_ker b)) }
    let K : Subgroup B :=
      { carrier := {b : B | b.1.1 y₀ = y₀}
        mul_mem' := fun {a b} ha hb => by
          change a.1.1 (b.1.1 y₀) = y₀
          rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          change a.1.1⁻¹ y₀ = y₀
          exact (a.1.1.symm_apply_eq).2 ha.symm }
    have _ : K.Normal := Subgroup.normal_of_isMulCommutative K
    let Q := B ⧸ K
    have hoddB : Odd (Nat.card B) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card B)
    have hoddQ : Odd (Nat.card Q) := by
      have hdvd : Nat.card Q ∣ Nat.card B := by
        refine ⟨Nat.card K, ?_⟩
        rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
      exact hoddB.of_dvd_nat hdvd
    let ψ : Q → O := fun q => Quotient.liftOn' q (fun b : B => b.1.1 y₀) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ K := (QuotientGroup.leftRel_apply).1 hab
      change (a⁻¹ * b).1.1 y₀ = y₀ at hmem
      have h1 : a.1.1⁻¹ (b.1.1 y₀) = y₀ := hmem
      exact ((a.1.1.symm_apply_eq).1 h1).symm)
    have hψ_inj : Function.Injective ψ := by
      intro q1 q2 hq
      refine Quotient.inductionOn₂' q1 q2 (fun a b h => ?_) hq
      apply QuotientGroup.eq.2
      change (a⁻¹ * b).1.1 y₀ = y₀
      change a.1.1⁻¹ (b.1.1 y₀) = y₀
      exact (a.1.1.symm_apply_eq).2 h.symm
    have hψ_mul : ∀ (b : B) (q : Q), ψ (QuotientGroup.mk b * q) = b.1.1 (ψ q) := by
      intro b q
      refine Quotient.inductionOn' q (fun c => ?_)
      rfl
    have hψ_pi : ∀ q : Q, π (ψ q) = (U false).2 := by
      intro q
      refine Quotient.inductionOn' q (fun b => ?_)
      change π (b.1.1 y₀) = (U false).2
      rw [hπ_mul, hB_ker b, one_mul, hy₀]
    have hDmem : ∀ e : Fin 3, D e ∈ B := fun e => by
      fin_cases e
      · change D 0 ∈ B; rw [hD0]; exact B.one_mem
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    let dB : Fin 3 → B := fun e => ⟨D e, hDmem e⟩
    let d : Fin 3 → Q := fun e => QuotientGroup.mk (dB e)
    have hd0 : d 0 = 1 := by
      change QuotientGroup.mk (dB 0) = 1
      have : dB 0 = 1 := Subtype.ext hD0
      rw [this]; rfl
    have hd_inj : Function.Injective d := by
      intro e₁ e₂ heq
      by_contra hne
      have hψeq : ψ (d e₁) = ψ (d e₂) := congrArg ψ heq
      have h1 : (D e₁).1 y₀ = (D e₂).1 y₀ := hψeq
      have h2 : (u e₁ m).1 y₀ = (u e₂ m).1 y₀ := by
        have := congrArg (u 0 m).1 h1
        simpa [D] using this
      exact hdeg y₀ hy₀ e₁ e₂ hne h2
    have hd1 : d 1 ≠ 1 := fun h => by
      have : (1 : Fin 3) = 0 := hd_inj (h.trans hd0.symm)
      exact absurd this (by decide)
    have hd2 : d 2 ≠ 1 := fun h => by
      have : (2 : Fin 3) = 0 := hd_inj (h.trans hd0.symm)
      exact absurd this (by decide)
    have hd12 : d 1 ≠ d 2 := fun h => absurd (hd_inj h) (by decide)
    let Y : SimpleGraph (Bool × Q) := SimpleGraph.fromRel (fun u v : Bool × Q =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = d 1 * u.2 ∨ v.2 = d 2 * u.2))
    obtain ⟨k, hk2, _, _, hcycY⟩ :=
      smallBound (G := Q) (a := d 1) (b := d 2) hoddQ hd1 hd2 hd12 (mul_comm _ _) rfl
    have hchoose_e : ∀ (q1 q2 : Q),
        ∃ e : Fin 3, (q2 = q1 ∨ q2 = d 1 * q1 ∨ q2 = d 2 * q1) → q2 = d e * q1 := by
      intro q1 q2
      by_cases h0 : q2 = d 0 * q1
      · exact ⟨0, fun _ => h0⟩
      · by_cases h1 : q2 = d 1 * q1
        · exact ⟨1, fun _ => h1⟩
        · exact ⟨2, fun h => by
            rcases h with h | h | h
            · exact (h0 (by rw [hd0, one_mul]; exact h)).elim
            · exact (h1 h).elim
            · exact h⟩
    choose edgeIdx hedgeIdx using hchoose_e
    let Psub : (Bool × Q) → (Bool × Q) → ℕ → Bool × O := fun v₁ v₂ i =>
      if v₁.1 = false then
        let e := edgeIdx v₁.2 v₂.2
        ((W e i).1, (u e i).1 (ψ v₁.2))
      else
        let e := edgeIdx v₂.2 v₁.2
        ((W e (m - i)).1, (u e (m - i)).1 (ψ v₂.2))
    have hY_fwd : ∀ v₁ v₂ : Bool × Q, Y.Adj v₁ v₂ →
        (v₁.1 = false ∧ v₂.1 = true ∧ v₂.2 = d (edgeIdx v₁.2 v₂.2) * v₁.2) ∨
        (v₁.1 = true ∧ v₂.1 = false ∧ v₁.2 = d (edgeIdx v₂.2 v₁.2) * v₂.2) := by
      intro v₁ v₂ hadj
      rw [fromRel_adj] at hadj
      rcases hadj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨h1, h2, hedgeIdx v₁.2 v₂.2 h3⟩
      · right; exact ⟨h2, h1, hedgeIdx v₂.2 v₁.2 h3⟩
    have hPsub_0 : ∀ v₁ v₂ : Bool × Q, Y.Adj v₁ v₂ →
        Psub v₁ v₂ 0 =
          if v₁.1 = false then ((U false).1, ψ v₁.2) else ((U true).1, (u 0 m).1 (ψ v₁.2)) := by
      intro v₁ v₂ hadj
      rcases hY_fwd v₁ v₂ hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp [Psub, h1, u, hW0]
      · simp only [Psub, h1, Bool.true_eq_false, ↓reduceIte, Nat.sub_zero, hW1m]
        congr 1
        have hψ : ψ v₁.2 = (D (edgeIdx v₂.2 v₁.2)).1 (ψ v₂.2) := by
          calc ψ v₁.2 = ψ (d (edgeIdx v₂.2 v₁.2) * v₂.2) := by conv_lhs => rw [h3]
            _ = (D (edgeIdx v₂.2 v₁.2)).1 (ψ v₂.2) := hψ_mul (dB (edgeIdx v₂.2 v₁.2)) v₂.2
        rw [hψ]
        change (u (edgeIdx v₂.2 v₁.2) m).1 (ψ v₂.2) = (u 0 m).1 (((u 0 m)⁻¹ * u (edgeIdx v₂.2 v₁.2) m).1 (ψ v₂.2))
        simp [Equiv.Perm.mul_apply]
    have hPsub_m : ∀ v₁ v₂ : Bool × Q, Y.Adj v₁ v₂ →
        Psub v₁ v₂ m =
          if v₂.1 = false then ((U false).1, ψ v₂.2) else ((U true).1, (u 0 m).1 (ψ v₂.2)) := by
      intro v₁ v₂ hadj
      rcases hY_fwd v₁ v₂ hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [Psub, h1, h2, ↓reduceIte, Bool.true_eq_false, hW1m]
        congr 1
        have hψ : ψ v₂.2 = (D (edgeIdx v₁.2 v₂.2)).1 (ψ v₁.2) := by
          calc ψ v₂.2 = ψ (d (edgeIdx v₁.2 v₂.2) * v₁.2) := by conv_lhs => rw [h3]
            _ = (D (edgeIdx v₁.2 v₂.2)).1 (ψ v₁.2) := hψ_mul (dB (edgeIdx v₁.2 v₂.2)) v₁.2
        rw [hψ]
        change (u (edgeIdx v₁.2 v₂.2) m).1 (ψ v₁.2) = (u 0 m).1 (((u 0 m)⁻¹ * u (edgeIdx v₁.2 v₂.2) m).1 (ψ v₁.2))
        simp [Equiv.Perm.mul_apply]
      · simp [Psub, h1, h2, u, hW0]
    have hPsub_step : ∀ v₁ v₂ : Bool × Q, Y.Adj v₁ v₂ → ∀ i < m, X.Adj (Psub v₁ v₂ i) (Psub v₁ v₂ (i + 1)) := by
      intro v₁ v₂ hadj i hi
      rcases hY_fwd v₁ v₂ hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · simp only [Psub, h1, ↓reduceIte]
        exact hu_adj _ i hi _
      · simp only [Psub, h1, Bool.true_eq_false, ↓reduceIte]
        have hsub : m - (i + 1) + 1 = m - i := by omega
        have h := hu_adj (edgeIdx v₂.2 v₁.2) (m - (i + 1)) (by omega) (ψ v₂.2)
        rw [hsub] at h
        exact h.symm
    have hPsub_glue : ∀ v₁ v₂ v₃ : Bool × Q, Y.Adj v₁ v₂ → Y.Adj v₂ v₃ → Psub v₁ v₂ m = Psub v₂ v₃ 0 := by
      intro v₁ v₂ v₃ h12 h23
      rw [hPsub_m v₁ v₂ h12, hPsub_0 v₂ v₃ h23]
    have hPsub_proj : ∀ v₁ v₂ : Bool × Q, Y.Adj v₁ v₂ → ∀ i ≤ m,
        ((Psub v₁ v₂ i).1, π (Psub v₁ v₂ i).2) =
          if v₁.1 = false then W (edgeIdx v₁.2 v₂.2) i else W (edgeIdx v₂.2 v₁.2) (m - i) := by
      intro v₁ v₂ hadj i hi
      rcases hY_fwd v₁ v₂ hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · simp only [Psub, h1, ↓reduceIte]
        exact hu_pi _ i hi _ (hψ_pi v₁.2)
      · simp only [Psub, h1, Bool.true_eq_false, ↓reduceIte]
        exact hu_pi _ (m - i) (by omega) _ (hψ_pi v₂.2)
    have hPsub_sep : ∀ v₁ v₂ w₁ w₂ : Bool × Q, Y.Adj v₁ v₂ → Y.Adj w₁ w₂ →
        ∀ i < m, ∀ j < m, Psub v₁ v₂ i = Psub w₁ w₂ j →
          (v₁ = w₁ ∧ i = j) ∨ (v₁ = w₂ ∧ v₂ = w₁) := by
      intro v₁ v₂ w₁ w₂ hv hw i hi j hj heq
      have hpr := congrArg (fun x : Bool × O => (x.1, π x.2)) heq
      rw [hPsub_proj v₁ v₂ hv i hi.le, hPsub_proj w₁ w₂ hw j hj.le] at hpr
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0
          rw [hPsub_0 v₁ v₂ hv, hPsub_0 w₁ w₂ hw] at heq
          left; refine ⟨?_, rfl⟩
          cases hv1 : v₁.1 <;> cases hw1 : w₁.1
          · simp only [hv1, hw1, ↓reduceIte, Prod.mk.injEq] at heq
            exact Prod.ext (hv1.trans hw1.symm) (hψ_inj heq.2)
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr
            rw [hW0, Nat.sub_zero, hW1m] at hpr
            exact absurd (hU_inj hpr) (by decide)
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr
            rw [Nat.sub_zero, hW1m, hW0] at hpr
            exact absurd (hU_inj hpr) (by decide)
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false, Prod.mk.injEq] at heq
            exact Prod.ext (hv1.trans hw1.symm) (hψ_inj ((u 0 m).1.injective heq.2))
        · exfalso
          cases hv1 : v₁.1 <;> cases hw1 : w₁.1 <;> simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr
          · exact hW_away _ j (by omega) hj false (hpr.symm.trans (hW0 _))
          · exact hW_away _ (m - j) (by omega) (by omega) false (hpr.symm.trans (hW0 _))
          · exact hW_away _ j (by omega) hj true (hpr.symm.trans (by simpa using hW1m _))
          · exact hW_away _ (m - j) (by omega) (by omega) true (hpr.symm.trans (by simpa using hW1m _))
      · by_cases hj0 : j = 0
        · subst hj0
          exfalso
          cases hv1 : v₁.1 <;> cases hw1 : w₁.1 <;> simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr
          · exact hW_away _ i (by omega) hi false (hpr.trans (hW0 _))
          · exact hW_away _ i (by omega) hi true (hpr.trans (by simpa using hW1m _))
          · exact hW_away _ (m - i) (by omega) (by omega) false (hpr.trans (hW0 _))
          · exact hW_away _ (m - i) (by omega) (by omega) true (hpr.trans (by simpa using hW1m _))
        · rcases hY_fwd v₁ v₂ hv with ⟨hv1, hv2, hve⟩ | ⟨hv1, hv2, hve⟩ <;>
          rcases hY_fwd w₁ w₂ hw with ⟨hw1, hw2, hwe⟩ | ⟨hw1, hw2, hwe⟩
          · simp only [hv1, hw1, ↓reduceIte] at hpr heq Psub
            obtain ⟨he_eq, hij⟩ := hW_sep _ i (by omega) hi _ j (by omega) hj hpr
            have hpt : (u (edgeIdx v₁.2 v₂.2) i).1 (ψ v₁.2) = (u (edgeIdx w₁.2 w₂.2) j).1 (ψ w₁.2) := by
              simpa [Psub, hv1, hw1] using congrArg Prod.snd heq
            rw [he_eq, hij] at hpt
            have hq : v₁.2 = w₁.2 := hψ_inj ((u _ j).1.injective hpt)
            left; exact ⟨Prod.ext (hv1.trans hw1.symm) hq, hij⟩
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr heq Psub
            obtain ⟨he_eq, hij⟩ := hW_sep _ i (by omega) hi _ (m - j) (by omega) (by omega) hpr
            have hpt : (u (edgeIdx v₁.2 v₂.2) i).1 (ψ v₁.2) = (u (edgeIdx w₂.2 w₁.2) (m - j)).1 (ψ w₂.2) := by
              simpa [Psub, hv1, hw1] using congrArg Prod.snd heq
            rw [he_eq, hij] at hpt
            have hq : v₁.2 = w₂.2 := hψ_inj ((u _ (m - j)).1.injective hpt)
            right
            refine ⟨Prod.ext (hv1.trans hw2.symm) hq, Prod.ext (hv2.trans hw1.symm) ?_⟩
            rw [hve, hwe, he_eq, hq]
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr heq Psub
            obtain ⟨he_eq, hij⟩ := hW_sep _ (m - i) (by omega) (by omega) _ j (by omega) hj hpr
            have hpt : (u (edgeIdx v₂.2 v₁.2) (m - i)).1 (ψ v₂.2) = (u (edgeIdx w₁.2 w₂.2) j).1 (ψ w₁.2) := by
              simpa [Psub, hv1, hw1] using congrArg Prod.snd heq
            rw [he_eq, hij] at hpt
            have hq : v₂.2 = w₁.2 := hψ_inj ((u _ j).1.injective hpt)
            right
            refine ⟨Prod.ext (hv1.trans hw2.symm) ?_, Prod.ext (hv2.trans hw1.symm) hq⟩
            rw [hve, hwe, he_eq, hq]
          · simp only [hv1, hw1, ↓reduceIte, Bool.true_eq_false] at hpr heq Psub
            obtain ⟨he_eq, hij⟩ := hW_sep _ (m - i) (by omega) (by omega) _ (m - j) (by omega) (by omega) hpr
            have hpt : (u (edgeIdx v₂.2 v₁.2) (m - i)).1 (ψ v₂.2) = (u (edgeIdx w₂.2 w₁.2) (m - j)).1 (ψ w₂.2) := by
              simpa [Psub, hv1, hw1] using congrArg Prod.snd heq
            rw [he_eq, hij] at hpt
            have hq : v₂.2 = w₂.2 := hψ_inj ((u _ (m - j)).1.injective hpt)
            left
            refine ⟨Prod.ext (hv1.trans hw1.symm) ?_, by omega⟩
            rw [hve, hwe, he_eq, hq]
    have h3 : 3 ≤ 2 ^ k := by
      have : 4 ≤ 2 ^ k := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk2)
      omega
    have hlift := lift_cycle_of_subdivision hm h3 Psub hPsub_step hPsub_glue hPsub_sep hcycY
    exact ⟨k + l, by omega, by rwa [pow_add]⟩

/- ### Length-2 theta witness in Bool × ZMod 3 (K_{3,3}) -/

private lemma zmod3_cover (x α β : ZMod 3) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) :
    x = 0 ∨ x = α ∨ x = β := by
  revert x α β; decide

private lemma theta_zmod3 {a b : Multiplicative (ZMod 3)}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    ∃ (U : Bool → Bool × Multiplicative (ZMod 3))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3)),
      Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ 1) = U true) ∧
      (∀ e i, i < 2 ^ 1 →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod 3) =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ 1 → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ 1 → ∀ d j, 0 < j → j < 2 ^ 1 →
        W e i = W d j → e = d ∧ i = j) := by
  let U : Bool → Bool × Multiplicative (ZMod 3) :=
    fun c => if c then (false, Multiplicative.ofAdd (1 : ZMod 3))
             else (false, Multiplicative.ofAdd (0 : ZMod 3))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3) := fun e i =>
    if i = 0 then (false, Multiplicative.ofAdd (0 : ZMod 3))
    else if i = 1 then (true, Multiplicative.ofAdd (e.val : ZMod 3))
    else (false, Multiplicative.ofAdd (1 : ZMod 3))
  have hcover : ∀ x : ZMod 3,
      Multiplicative.ofAdd x = Multiplicative.ofAdd (0 : ZMod 3) ∨
      Multiplicative.ofAdd x = a ∨ Multiplicative.ofAdd x = b := by
    intro x
    have hα : Multiplicative.toAdd a ≠ 0 := fun h => ha (by simpa using congrArg Multiplicative.ofAdd h)
    have hβ : Multiplicative.toAdd b ≠ 0 := fun h => hb (by simpa using congrArg Multiplicative.ofAdd h)
    have hαβ : Multiplicative.toAdd a ≠ Multiplicative.toAdd b :=
      fun h => hab (by simpa using congrArg Multiplicative.ofAdd h)
    rcases zmod3_cover x (Multiplicative.toAdd a) (Multiplicative.toAdd b) hα hβ hαβ with h | h | h
    · left; rw [h]
    · right; left; rw [h]; rfl
    · right; right; rw [h]; rfl
  refine ⟨U, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 h
    cases c1 <;> cases c2 <;> simp [U] at h ⊢ <;> exact absurd h (by decide)
  · intro e; simp [W, U]
  · intro e; simp [W, U]
  · intro e i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [fromRel_adj]
      refine ⟨by simp [W], Or.inl ⟨rfl, rfl, ?_⟩⟩
      simpa [W] using hcover (e.val : ZMod 3)
    · rw [fromRel_adj]
      refine ⟨by simp [W], Or.inr ⟨rfl, rfl, ?_⟩⟩
      have hc := hcover ((e.val : ZMod 3) - (1 : ZMod 3))
      rcases hc with h | h | h
      · left
        have h0 : (e.val : ZMod 3) - 1 = 0 := congrArg Multiplicative.toAdd h
        have h1 : (e.val : ZMod 3) = 1 := sub_eq_zero.mp h0
        simp [W, h1]
      · right; left
        have h1 : Multiplicative.ofAdd (e.val : ZMod 3) =
            Multiplicative.ofAdd ((e.val : ZMod 3) - 1) * Multiplicative.ofAdd (1 : ZMod 3) := by
          rw [← ofAdd_add, sub_add_cancel]
        simpa [W] using h1.trans (by rw [h])
      · right; right
        have h1 : Multiplicative.ofAdd (e.val : ZMod 3) =
            Multiplicative.ofAdd ((e.val : ZMod 3) - 1) * Multiplicative.ofAdd (1 : ZMod 3) := by
          rw [← ofAdd_add, sub_add_cancel]
        simpa [W] using h1.trans (by rw [h])
  · intro e i h0 hi c
    have : i = 1 := by omega
    subst this
    cases c <;> simp [W, U]
  · intro e i h0 hi d j hj0 hj h
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1 hj1
    fin_cases e <;> fin_cases d <;> simp [W] at h ⊢ <;> contradiction

end SolvableAbelianKerTheta

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro O _ _ p q _ _ _ _ htrans hodd _ _ _ hsplit
  rcases hsplit with ⟨r, f, hr, hr_odd, hsurj, ⟨x₀, hstab⟩, hker_comm⟩ | ⟨f, ⟨x₀, hstab⟩, hker_comm, hfp, hfq, hfpq⟩
  · have _ : NeZero r := ⟨hr.ne_zero⟩
    obtain ⟨φ, hφp, hφq⟩ := SolvableAbelianKerTheta.normalize_zmod_prod p q hr f hsurj
    let f' := φ.toMonoidHom.comp f
    have hf'_surj : Function.Surjective f' := φ.surjective.comp hsurj
    have hf'_stab : ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → f' g = 1 :=
      fun g hg => by simp [f', hstab g hg]
    have hf'_comm : ∀ g h : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), f' g = 1 → f' h = 1 → Commute g h :=
      fun g h hg hh => hker_comm g h (φ.injective (by simpa [f'] using hg)) (φ.injective (by simpa [f'] using hh))
    obtain ⟨l, U, W, hl1, hU_inj, hW0, hW1, hW_edge, hW_away, hW_sep⟩ :=
      SolvableAbelianKerTheta.theta_for_odd_prime_exact r hr hr_odd
    have hW_edge' : ∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod r × ZMod r) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = f' ⟨p, Subgroup.subset_closure (by simp)⟩ * u.2 ∨
             v.2 = f' ⟨q, Subgroup.subset_closure (by simp)⟩ * u.2))).Adj
          (W e i) (W e (i + 1)) := by
      simpa only [f', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hφp, hφq] using hW_edge
    exact SolvableAbelianKerTheta.cycle_of_abelian_ker_theta p q htrans hodd f' hf'_surj
      x₀ hf'_stab hf'_comm hl1 U W hU_inj hW0 hW1 hW_edge' hW_away hW_sep
  · have hsurj : Function.Surjective f := by
      intro z
      let gp : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) := ⟨p, Subgroup.subset_closure (by simp)⟩
      let gq : Subgroup.closure ({p, q} : Set (Equiv.Perm O)) := ⟨q, Subgroup.subset_closure (by simp)⟩
      have hα : Multiplicative.toAdd (f gp) ≠ 0 :=
        fun h => hfp (by simpa [gp] using congrArg Multiplicative.ofAdd h)
      have hβ : Multiplicative.toAdd (f gq) ≠ 0 :=
        fun h => hfq (by simpa [gq] using congrArg Multiplicative.ofAdd h)
      have hαβ : Multiplicative.toAdd (f gp) ≠ Multiplicative.toAdd (f gq) :=
        fun h => hfpq (by simpa [gp, gq] using congrArg Multiplicative.ofAdd h)
      rcases SolvableAbelianKerTheta.zmod3_cover (Multiplicative.toAdd z)
          (Multiplicative.toAdd (f gp)) (Multiplicative.toAdd (f gq)) hα hβ hαβ with h | h | h
      · exact ⟨1, by rw [map_one]; exact congrArg Multiplicative.ofAdd h.symm⟩
      · exact ⟨gp, by exact congrArg Multiplicative.ofAdd h.symm⟩
      · exact ⟨gq, by exact congrArg Multiplicative.ofAdd h.symm⟩
    obtain ⟨U, W, hU_inj, hW0, hW1, hW_edge, hW_away, hW_sep⟩ :=
      SolvableAbelianKerTheta.theta_zmod3 hfp hfq hfpq
    exact SolvableAbelianKerTheta.cycle_of_abelian_ker_theta p q htrans hodd f hsurj
      x₀ hstab hker_comm le_rfl U W hU_inj hW0 hW1 hW_edge hW_away hW_sep
