import OMAStatements.S_mo_416255_c2

open OMA.S_mo_416255_c2 Polynomial
namespace Stair

abbrev Digits (n : ℕ) := (k : Fin n) → (j : Fin k.val) → Fin (j.val + 1)

def build {n} (d : Digits n) : Plane n := by
  refine ⟨fun k j => ⟨floorHeight n k.val j.val + (d k j).val, ?_⟩, ?_, ?_⟩
  · unfold floorHeight
    have := Nat.mul_le_mul_left n (show k.val - j.val ≤ n by omega)
    omega
  · intro k j
    dsimp
    omega
  · intro k l j i hl hj
    dsimp [floorHeight]
    by_cases h : l.val - i.val = k.val - j.val
    · have e : l = k := Fin.ext (by omega)
      subst l
      have e' : i = j := Fin.ext (by omega)
      subst i
      exact le_rfl
    · have hm := Nat.mul_le_mul_left n (show l.val - i.val + 1 ≤ k.val - j.val by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega

theorem unpack {n} (d : Digits n) (k : Fin n) (j : Fin k.val) :
    excess (build d) k j = (d k j).val := by
  simp [excess, build]

def model (n) : Digits n ≃ Plane n where
  toFun := build
  invFun p k j := ⟨excess p k j, by
    have := p.property.1 k j
    unfold excess
    omega⟩
  left_inv d := by
    funext k j
    exact Fin.ext (unpack d k j)
  right_inv p := by
    apply Subtype.ext
    funext k j
    apply Fin.ext
    exact Nat.add_sub_of_le (p.property.1 k j).1

theorem volume (n : ℕ) :
    (∑ p : Plane n, (X : ℕ[X]) ^ (∑ k, ∑ j, excess p k j)) = phi n X := by
  rw [← (model n).sum_comp]
  unfold phi
  have hm (d : Digits n) : model n d = build d := rfl
  simp only [Fintype.prod_sum, Finset.prod_pow_eq_pow_sum, hm, unpack]

noncomputable def code {n} (c : CommClass n) : Digits n := by
  classical
  refine fun k j => ⟨reversedCount c k.val j.val, ?_⟩
  unfold reversedCount
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)

theorem recover {n} {c d : CommClass n} (he : code c = code d) : c = d := by
  classical
  obtain ⟨t, ht, ct⟩ := c.property
  obtain ⟨u, hu, du⟩ := d.property
  have same : ∀ k j i : ℕ, (i,j,k) ∈ c.val ↔ (i,j,k) ∈ d.val := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j i
      by_cases valid : i < j ∧ j < k ∧ k < n
      · obtain ⟨hi, hj, hk⟩ := valid
        have cmp : ∀ a b : ℕ, a < b → b < j → (t b j < t a j ↔ u b j < u a j) := by
          intro a b hab hb
          have e := ih j hj b a
          rw [ct, du] at e
          rcases ht.2 a b j hab hb (by omega) with h1|h1 <;>
            rcases hu.2 a b j hab hb (by omega) with h2|h2 <;> omega
        let A := (Finset.range j).filter fun a => (a,j,k) ∈ c.val
        let B := (Finset.range j).filter fun a => (a,j,k) ∈ d.val
        have eq : A.card = B.card :=
          congrArg Fin.val (congrFun (congrFun he ⟨k,hk⟩) ⟨j,hj⟩)
        have sets : A = B := by
          by_contra hne
          have h1 : ¬ A ⊆ B := fun h => hne (Finset.eq_of_subset_of_card_le h eq.ge)
          have h2 : ¬ B ⊆ A := fun h => hne (Finset.eq_of_subset_of_card_le h eq.le).symm
          obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h1
          obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp h2
          simp only [A, B, Finset.mem_filter, Finset.mem_range, ct, du] at ha ha' hb hb'
          rcases lt_trichotomy a b with h|h|h
          · have := cmp a b h hb.1
            omega
          · subst b
            exact ha' hb
          · have := cmp b a h ha.1
            omega
        have e : i ∈ A ↔ i ∈ B := by rw [sets]
        simpa [A, B, hi] using e
      · rw [ct, du]
        omega
  apply Subtype.ext
  ext ⟨i,j,k⟩
  exact same k j i

end Stair

open Stair

theorem OMA.solution : type_of% @OMA.S_mo_416255_c2.main := by
  intro n
  refine ⟨volume n, ⟨fun c => build (code c), ?_⟩, ?_⟩
  · intro c d h
    exact recover ((model n).injective h)
  · intro c k j
    exact unpack (code c) k j
