import OMAStatements.S_mo_275343_c2

namespace OMA.S_mo_275343_c2
variable {n : ℕ}

private theorem signed_count (G : Fin n → Fin n → Bool) :
    (incidence G).det = (matchings G 1 : ℚ) - matchings G (-1) := by
  have count (s : ℤˣ) : (matchings G s : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), if Equiv.Perm.sign σ = s ∧
        (∀ j, G (σ j) j = true) then (1 : ℚ) else 0 := by
    rw [← Finset.sum_filter]
    simp [matchings]
  rw [Matrix.det_apply, count, count, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [incidence, Matrix.of_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    by_cases hm : ∀ j, G (σ j) j = true <;> norm_num [h, hm]

private theorem fibers {B : Type} (f g : Fin n → B) :
    (∀ v, Nat.card {j // g j = v} = Nat.card {j // f j = v}) ↔
    ∃ q : Equiv.Perm (Fin n), ∀ j, g (q j) = f j := by
  constructor
  · intro h
    let e := fun v => Classical.choice (Finite.card_eq.mp (h v).symm)
    refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun j => ?_⟩
    exact (e (f j) ⟨j, rfl⟩).property
  · rintro ⟨q, h⟩ v
    symm
    exact Nat.card_congr (Equiv.subtypeEquiv q fun j => by rw [h])

private theorem points (G : Fin n → Fin n → Bool) :
    pointTransitive G ↔ rowTest (incidence G) := by
  have test (p : Equiv.Perm (Fin n)) :
      (∀ v, multiplicity ((incidence G).submatrix p id) v = multiplicity (incidence G) v) ↔
      ∃ q : Equiv.Perm (Fin n), ∀ i j, G (p i) (q j) = G i j := by
    rw [show (∀ v, multiplicity ((incidence G).submatrix p id) v = multiplicity (incidence G) v) ↔ _ from
      fibers (fun j i => incidence G i j) (fun j i => incidence G (p i) j)]
    apply exists_congr
    intro q
    rw [forall_comm (α := Fin n) (β := Fin n) (p := fun i j => G (p i) (q j) = G i j)]
    apply forall_congr'
    intro j
    rw [funext_iff]
    apply forall_congr'
    intro i
    cases a : G (p i) (q j) <;> cases b : G i j <;> simp [incidence, a, b]
  unfold pointTransitive rowTest
  simp_rw [test, exists_and_left]

end OMA.S_mo_275343_c2

open OMA.S_mo_275343_c2

theorem OMA.solution : type_of% @OMA.S_mo_275343_c2.main := by
  intro n G
  refine ⟨?_, points G, ?_⟩
  · rw [signed_count, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm (1 : ℚ)]
    have h (a b : ℚ) : a = -1 + b ↔ b = a + 1 := by constructor <;> intro <;> linarith
    rw [h]
    norm_cast
  · change lineTransitive G ↔ rowTest (incidence (fun i j => G j i))
    rw [← points]
    constructor
    · intro h x y
      obtain ⟨p, q, e, a⟩ := h x y
      exact ⟨q, p, e, fun i j => a j i⟩
    · intro h x y
      obtain ⟨p, q, e, a⟩ := h x y
      exact ⟨q, p, e, fun i j => a j i⟩

