import OMAStatements.S_mo_260997_c2

open Equiv Finset OMA.S_mo_260997_c2
open scoped Kronecker

namespace Insertion

variable {n : ℕ}

private def initial (n m : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun g => ∀ i : Fin n, m ≤ i.val → g i = i

private lemma mem_initial {m : ℕ} {g : Perm (Fin n)} :
    g ∈ initial n m ↔ ∀ i : Fin n, m ≤ i.val → g i = i := by
  simp [initial]

private lemma step {A : Type} [AddCommMonoid A] (f : Perm (Fin n) → A)
    (p : Fin n) :
    (∑ j ∈ Iic p, ∑ g ∈ initial n p.val, f (swap p j * g)) =
      ∑ g ∈ initial n (p.val + 1), f g := by
  rw [← sum_product']
  refine sum_bij (fun a _ => swap p a.1 * a.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨j,g⟩ ha
    obtain ⟨hj,hg⟩ := mem_product.mp ha
    have hj' : j ≤ p := mem_Iic.mp hj
    apply mem_initial.mpr
    intro i hi
    change swap p j (g i) = i
    rw [mem_initial.mp hg i (by omega)]
    exact swap_apply_of_ne_of_ne (by omega) (by omega)
  · rintro ⟨j,g⟩ ha ⟨l,u⟩ hb he
    have hg := mem_initial.mp (mem_product.mp ha).2 p le_rfl
    have hu := mem_initial.mp (mem_product.mp hb).2 p le_rfl
    change swap p j * g = swap p l * u at he
    have hj : j = l := by
      have e := congrArg (fun v : Perm (Fin n) => v p) he
      simpa only [Perm.mul_apply, hg, hu, swap_apply_left] using e
    subst l
    rw [mul_left_cancel he]
  · intro g hg
    have hfix := mem_initial.mp hg
    have hle : (g p).val ≤ p.val := by
      by_contra! h
      have e : g p = p := g.injective (hfix (g p) h)
      omega
    refine ⟨(g p, swap p (g p) * g), mem_product.mpr ⟨mem_Iic.mpr hle, ?_⟩, ?_⟩
    · apply mem_initial.mpr
      intro i hi
      change swap p (g p) (g i) = i
      by_cases e : i = p
      · subst i
        exact swap_apply_right _ _
      rw [hfix i (by omega)]
      exact swap_apply_of_ne_of_ne e (by omega)
    · change swap p (g p) * (swap p (g p) * g) = g
      rw [← mul_assoc, swap_mul_self, one_mul]

private lemma evaluate {A : Type} [Semiring A] (T f : Perm (Fin n) → A)
    (act : ∀ s g, T s * f g = f (s * g)) :
    insertPoints T (f 1) n = ∑ g, f g := by
  have aux (m : ℕ) (hm : m ≤ n) :
      insertPoints T (f 1) m = ∑ g ∈ initial n m, f g := by
    induction m with
    | zero =>
      have e : initial n 0 = {1} := by
        ext g
        rw [mem_initial, mem_singleton]
        exact ⟨fun h => Equiv.ext fun i => h i (Nat.zero_le _), by rintro rfl i _; rfl⟩
      rw [insertPoints, e, sum_singleton]
    | succ m ih =>
      have h : m < n := hm
      rw [insertPoints, dif_pos h, ih (by omega), sum_mul]
      simp only [mul_sum, act]
      exact step f ⟨m,h⟩
  have e : initial n n = univ := by
    ext g
    rw [mem_initial, iff_true_intro (mem_univ g), iff_true]
    intro i hi
    omega
  rw [aux n le_rfl, e]

end Insertion

theorem OMA.solution : type_of% @OMA.S_mo_260997_c2.main := by
  intro n I J K _ _ _ _ _ _ ρ τ υ h k
  let T := fun s => (ρ s ⊗ₖ τ s) ⊗ₖ υ s
  let f := fun g => (ρ g ⊗ₖ τ (g * h)) ⊗ₖ υ (g * k)
  have act : ∀ s g, T s * f g = f (s * g) := by
    intro s g
    simp only [T, f, ← Matrix.mul_kronecker_mul, mul_assoc, map_mul]
  have e := Insertion.evaluate T f act
  simp only [f, map_one, one_mul] at e
  rw [Fintype.card_perm, Fintype.card_fin, e, Matrix.trace_sum]
  simp only [Matrix.trace_kronecker]
