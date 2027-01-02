import OMAStatements.S_mo_160270_c2

open Finset OMA.S_mo_160270_c2
open scoped BigOperators Classical

namespace CurveCount

variable {A G : Type} [Fintype A] [AddCommGroup G]

private lemma charSum (χ : AddChar G ℂ) {m : ℕ} (f : Fin m → G) (s : Finset (Fin m)) :
    ∏ i ∈ s, χ (f i) = χ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, χ.map_add_eq_mul]

private lemma expandPower (v : A → G) (S : Finset (Finset A)) (m : ℕ)
    (χ : AddChar G ℂ) :
    (∑ a : A, if ∀ D ∈ S, a ∈ D then χ (v a) else 0) ^ m =
      ∑ x : Fin m → A, (∏ D ∈ S, if ∀ i, x i ∈ D then (1 : ℂ) else 0) *
        χ (∑ i, v (x i)) := by
  let w := fun a : A => if ∀ D ∈ S, a ∈ D then χ (v a) else 0
  have hw (a : A) : w a = (∏ D ∈ S, if a ∈ D then (1 : ℂ) else 0) * χ (v a) := by
    rw [prod_boole]
    simp [w, ite_mul]
  calc
    _ = ∏ _i : Fin m, ∑ a, w a := by simp [w]
    _ = ∑ x : Fin m → A, ∏ i, w (x i) := Fintype.prod_sum (fun _ : Fin m => w)
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp_rw [hw]
      rw [prod_mul_distrib, prod_comm, charSum]
      simp_rw [Fintype.prod_boole]
      congr 1
      apply prod_congr rfl
      intro D _
      by_cases hD : ∀ i, x i ∈ D <;> simp [hD]

private lemma sieve (L : Finset (Finset A)) {m : ℕ} (x : Fin m → A) :
    (∑ S ∈ L.powerset, (-1 : ℂ) ^ S.card *
      ∏ D ∈ S, if ∀ i, x i ∈ D then (1 : ℂ) else 0) =
    if ∀ D ∈ L, ¬ ∀ i, x i ∈ D then 1 else 0 := by
  have h := prod_sub (fun _ : Finset A => (1 : ℂ))
    (fun D => if ∀ i, x i ∈ D then (1 : ℂ) else 0) L
  simp only [prod_const_one, mul_one] at h
  rw [← h]
  split
  · rename_i hgood
    apply prod_eq_one
    intro D hD
    simp [hgood D hD]
  · rename_i hbad
    push Not at hbad
    obtain ⟨D, hD, hall⟩ := hbad
    exact prod_eq_zero hD (by simp [hall])

private lemma evaluate [Finite G] (v : A → G) (L : Finset (Finset A)) (m : ℕ) :
    moment v L m = ∑ x : Fin m → A,
      if (∑ i, v (x i)) = 0 ∧ (∀ D ∈ L, ¬ ∀ i, x i ∈ D) then (1 : ℂ) else 0 := by
  unfold moment
  simp_rw [expandPower, expect_sum_comm, ← mul_expect, AddChar.expect_apply_eq_ite, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [← mul_assoc]
  rw [← sum_mul, sieve]
  split_ifs <;> simp_all

private lemma primitive {k : Type} [Field k] [Fintype k] {m t : ℕ}
    (x : Fin m → Form k t) :
    (∀ D ∈ loci k t, ¬ ∀ i, x i ∈ D) ↔
      ∀ p : B k, (∀ i, p ∣ poly (x i)) → IsUnit p := by
  constructor
  · intro h p hp
    by_contra hn
    let D := univ.filter fun a : Form k t => p ∣ poly a
    have hd (a : Form k t) : a ∈ D ↔ p ∣ poly a := by simp [D]
    exact h D (mem_filter.mpr ⟨mem_univ _, p, hn, hd⟩) fun i => (hd _).mpr (hp i)
  · intro h D hD hx
    obtain ⟨p, hn, hd⟩ := (mem_filter.mp hD).2
    exact hn (h p fun i => (hd _).mp (hx i))

lemma count (k : Type) [Field k] [Fintype k] (m d t : ℕ) :
    E k m d t = ((M k m d t).card : ℂ) := by
  let _ : Module.Finite k (V k d t) := Module.Finite.span_of_finite k (Set.finite_range _)
  let _ : Finite (V k d t) := Module.finite_of_finite k
  unfold E M
  rw [evaluate, ← sum_boole]
  apply sum_congr rfl
  intro x _
  have hz : (∑ i, powerVec d (x i)) = 0 ↔ (∑ i, poly (x i) ^ d) = 0 := by
    rw [← Subtype.val_inj, Submodule.coe_sum]
    rfl
  simp only [hz, primitive]

end CurveCount

theorem OMA.solution : type_of% @OMA.S_mo_160270_c2.main := by
  intro k _ _ n d r _
  rw [CurveCount.count, CurveCount.count]
  simp
