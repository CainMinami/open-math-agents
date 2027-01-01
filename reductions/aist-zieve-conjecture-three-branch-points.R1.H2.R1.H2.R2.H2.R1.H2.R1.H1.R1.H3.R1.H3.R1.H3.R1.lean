import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (r(a) = 3, count 3 = 1, max(a) >= 7, b const+1, c not const+1)
-- Credit: @pokemonlover1234
--
-- Losslessly splits H3 (3B) into 4 disjoint subcases so each child proof stays
-- comfortably under the 16 GiB 4-thread CI RAM cap:
-- - H1: 1 notin b and (W = 3 or 2 <= sC)
-- - H2: 1 notin b, 4 <= W, sC = 1, and min(c \ {1}) < W (Branch B1a)
-- - H3: 1 notin b, 4 <= W, sC = 1, and W <= min(c \ {1}) (Branch B1b)
-- - H4: 1 in b (1 <= sB)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points Equiv Multiset

def H1 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 (∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 1 ∉ b → ((∀ x ∈ b, x ≤ 3) ∨ 2 ≤ c.count 1) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 (∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 1 ∉ b → (∃ x ∈ b, 4 ≤ x) → c.count 1 = 1 → (∃ y ∈ c, 2 ≤ y ∧ ∀ x ∈ b, x = 1 ∨ y < x) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 (∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 1 ∉ b → (∃ x ∈ b, 4 ≤ x) → c.count 1 = 1 → (∀ y ∈ c, y = 1 ∨ ∀ x ∈ b, x = 1 ∨ x ≤ y) →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
 ∀ d, 12 ≤ d → ∀ a b c : Multiset ℕ, let T : Multiset _ := {a,b,c};
 (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
 (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
 ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
 ¬(∃ X Y Z : Multiset ℕ, {X,Y,Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
  let f2 := Y.card-1-s+c2.card+2*(1-h1); let sb := d-W-s;
  f2 < p ∧ sb+1 ≤ c2.sum ∧ c2.sum+1 ≤ sb+W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2+X.count 1 ∧
  (h1=0 ∨ s < Y.count 1 ∨ c2.sum = sb+1 ∨ 1 ∈ c2) ∧ (h1=1 ∨ p = f2+1 ∨ c2.sum < f2+X.count 1 ∨ 1 ∈ Z-c2)) →
 ¬(∃ A B C B1 : Multiset ℕ, {A,B,C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
  ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
  f1+1+e1+s = B1.sum ∧ g2+1+e2+t = d-B1.sum ∧ B1.card+C.card = f1+1+e2+t ∧
  ∃ b1 b2 k1 k2, 1+e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1+e1 ≤ k1 ∧ 2 ≤ k2 ∧
  let sub (X : Multiset ℕ) f x y e r := (if e=0 then ({f+x,y+1} : Multiset ℕ) else {f,x+1,y+1}) + replicate r 1 ≤ X;
  let ok (M : Multiset ℕ) f x y e r := M.card=1 ∨ (1 ∈ M ∨ 0 < r ∨ e=0 ∧ x=1) ∧
   if e=0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w+y
   else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x=2 ∧ y=2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
  sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1-t) ∧ ok (B-B1) g2 b1 b2 e2 (A.count 1-s)) →
 2 ∉ a → 3 ∈ a → a.count 3 = 1 →
 ¬((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) → ¬(∀ x ∈ a, x ≤ 6) →
 (∃ W, ∀ x ∈ b, x=1 ∨ x=W) → ¬(∃ V, ∀ y ∈ c, y=1 ∨ y=V) →
 1 ∈ b →
 ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 d hd a b c
  dsimp only
  intro hall hr2 hcards h1s h2s ho2 hbt h2not h3in hc3 hnot3 hnot6 hb hc
  by_cases h1b : 1 ∈ b
  · exact h4 d hd a b c hall hr2 hcards h1s h2s ho2 hbt h2not h3in hc3 hnot3 hnot6 hb hc h1b
  · by_cases hbc : (∀ x ∈ b, x ≤ 3) ∨ 2 ≤ c.count 1
    · exact h1 d hd a b c hall hr2 hcards h1s h2s ho2 hbt h2not h3in hc3 hnot3 hnot6 hb hc h1b hbc
    · have hb4 : ∃ x ∈ b, 4 ≤ x := by
        by_contra hno
        apply hbc; left; intro x hx
        by_contra hgt; exact hno ⟨x, hx, by clear * - hgt; omega⟩
      have hc1_mem : 1 ∈ c := by rcases h1s with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h h1b; exact h; exact absurd h h1b]
      have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr hc1_mem
      have hc1_eq : c.count 1 = 1 := by
        have : ¬ (2 ≤ c.count 1) := fun h => hbc (Or.inr h)
        clear * - hc1_pos this; omega
      by_cases hy : ∃ y ∈ c, 2 ≤ y ∧ ∀ x ∈ b, x = 1 ∨ y < x
      · exact h2 d hd a b c hall hr2 hcards h1s h2s ho2 hbt h2not h3in hc3 hnot3 hnot6 hb hc h1b hb4 hc1_eq hy
      · apply h3 d hd a b c hall hr2 hcards h1s h2s ho2 hbt h2not h3in hc3 hnot3 hnot6 hb hc h1b hb4 hc1_eq
        intro y hy_mem
        by_cases hy1 : y = 1
        · exact Or.inl hy1
        · right
          have hy_pos : 1 ≤ y := (hall c (by simp)).1.1 y hy_mem
          have hy2 : 2 ≤ y := by clear * - hy_pos hy1; omega
          have hnot_all : ¬ ∀ x ∈ b, x = 1 ∨ y < x := fun hallx => hy ⟨y, hy_mem, hy2, hallx⟩
          have hx0 : ∃ x₀ ∈ b, x₀ ≠ 1 ∧ x₀ ≤ y := by
            by_contra hno
            apply hnot_all; intro x hx
            by_cases hx1 : x = 1
            · exact Or.inl hx1
            · right; by_contra hle; exact hno ⟨x, hx, hx1, by clear * - hle; omega⟩
          rcases hb with ⟨W, hW⟩
          rcases hx0 with ⟨x₀, hx₀_mem, hx₀_ne1, hx₀_le⟩
          have hx₀W : x₀ = W := by rcases hW x₀ hx₀_mem with h | h; exact absurd h hx₀_ne1; exact h
          intro x hx
          rcases hW x hx with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h, ← hx₀W]; exact hx₀_le)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
