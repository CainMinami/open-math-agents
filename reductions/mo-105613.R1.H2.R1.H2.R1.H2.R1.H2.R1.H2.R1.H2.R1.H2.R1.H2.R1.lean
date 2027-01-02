import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Reconstruct using the full joint degree histogram and all homomorphism motifs on five vertices to identify incident marks on a single deletion card, up to permutations of twins. This strictly subsumes the previous local/source and forest criteria. -/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ A B : Fin n → Fin n → Prop, WellFounded A → WellFounded B →
    (∃ (b : Bool) (a : Fin n) (r : {x : Fin n // x≠a} → Fin (n+1) × Fin (n+1)),
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let c := fun x : {x : Fin n // x≠a} => @ite (Fin 3) (R a x) (Classical.propDecidable (R a x)) 1 (@ite (Fin 3) (R x a) (Classical.propDecidable (R x a)) 2 0)
      (∀ x y,r x=r y→c x≠c y→∀ z : {x : Fin n // x≠a},(R x z↔R y z) ∧ (R z x↔R z y)) ∧
      ∀ d : {x : Fin n // x≠a}→Fin 3,
        let T : Option {x : Fin n // x≠a}→Option {x : Fin n // x≠a}→Prop := fun x y=>match x,y with
          | none,none=>False
          | none,some y=>d y=1
          | some x,none=>d x=2
          | some x,some y=>R x y
        let h := fun {V : Type} (G : V→V→Prop) (i j : ℕ) => Nat.card {v : V // Nat.card {u // G u v}=i ∧ Nat.card {u // G v u}=j}
        let g := fun {V : Type} (M : Fin 5→Fin 5→Prop) (G : V→V→Prop) => Nat.card {f : Fin 5→V // ∀ x y,M x y→G (f x) (f y)}
        WellFounded T → (∀ i j,h T i j=h R i j) → (∀ M,g M T=g M R) →
        ∀ i t,Nat.card {x // r x=i ∧ c x=t}=Nat.card {x // r x=i ∧ d x=t}) → HaveSameDeck A B → Isomorphic A B

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ A B : Fin n → Fin n → Prop,
    let i := fun (R : Fin n → Fin n → Prop) x => Nat.card {u // R u x}
    let o := fun R => i (Function.swap R)
    WellFounded A → WellFounded B →
    (∀ R, R = A ∨ R = B →
      (∃ x y z, R x y ∧ R y z ∧ ¬ R x z) ∧ (∀ v, ∃ w, R v w ∨ R w v) ∧
      ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) → (let t0 := fun v => i A v + o A v
      ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧ t0 x = t0 u ∧ t0 y = t0 v ∧ (A x y ∨ A y x) ∧ ¬ (A u v ∨ A v u)) →
    (∃ x y, i A x = i A y + 1) → (∃ x y, o A x = o A y + 1) →
    ¬ (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
      ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1) → ¬ (∃ (b : Bool) (a : Fin n) (r : {x : Fin n // x≠a} → Fin (n+1) × Fin (n+1)),
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let c := fun x : {x : Fin n // x≠a} => @ite (Fin 3) (R a x) (Classical.propDecidable (R a x)) 1 (@ite (Fin 3) (R x a) (Classical.propDecidable (R x a)) 2 0)
      (∀ x y,r x=r y→c x≠c y→∀ z : {x : Fin n // x≠a},(R x z↔R y z) ∧ (R z x↔R z y)) ∧
      ∀ d : {x : Fin n // x≠a}→Fin 3,
        let T : Option {x : Fin n // x≠a}→Option {x : Fin n // x≠a}→Prop := fun x y=>match x,y with
          | none,none=>False
          | none,some y=>d y=1
          | some x,none=>d x=2
          | some x,some y=>R x y
        let h := fun {V : Type} (G : V→V→Prop) (i j : ℕ) => Nat.card {v : V // Nat.card {u // G u v}=i ∧ Nat.card {u // G v u}=j}
        let g := fun {V : Type} (M : Fin 5→Fin 5→Prop) (G : V→V→Prop) => Nat.card {f : Fin 5→V // ∀ x y,M x y→G (f x) (f y)}
        WellFounded T → (∀ i j,h T i j=h R i j) → (∀ M,g M T=g M R) →
        ∀ i t,Nat.card {x // r x=i ∧ c x=t}=Nat.card {x // r x=i ∧ d x=t}) → HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn A B
  dsimp only
  intro wa wb hs mixed iaa oaa ng ns nf deck
  by_cases hg : (∃ (b : Bool) (a : Fin n) (r : {x : Fin n // x≠a} → Fin (n+1) × Fin (n+1)),
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let c := fun x : {x : Fin n // x≠a} => @ite (Fin 3) (R a x) (Classical.propDecidable (R a x)) 1 (@ite (Fin 3) (R x a) (Classical.propDecidable (R x a)) 2 0)
      (∀ x y,r x=r y→c x≠c y→∀ z : {x : Fin n // x≠a},(R x z↔R y z) ∧ (R z x↔R z y)) ∧
      ∀ d : {x : Fin n // x≠a}→Fin 3,
        let T : Option {x : Fin n // x≠a}→Option {x : Fin n // x≠a}→Prop := fun x y=>match x,y with
          | none,none=>False
          | none,some y=>d y=1
          | some x,none=>d x=2
          | some x,some y=>R x y
        let h := fun {V : Type} (G : V→V→Prop) (i j : ℕ) => Nat.card {v : V // Nat.card {u // G u v}=i ∧ Nat.card {u // G v u}=j}
        let g := fun {V : Type} (M : Fin 5→Fin 5→Prop) (G : V→V→Prop) => Nat.card {f : Fin 5→V // ∀ x y,M x y→G (f x) (f y)}
        WellFounded T → (∀ i j,h T i j=h R i j) → (∀ M,g M T=g M R) →
        ∀ i t,Nat.card {x // r x=i ∧ c x=t}=Nat.card {x // r x=i ∧ d x=t})
  · exact hi n (by omega) A B wa wb hg deck
  · exact hr n hn A B wa wb hs mixed iaa oaa ng hg deck
end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
