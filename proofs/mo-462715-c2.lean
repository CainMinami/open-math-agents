import OMAStatements.S_mo_462715_c2

open OMA.S_mo_462715_c2

namespace CoordinateDetection

variable {p n : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]

-- On the r-th cyclic subgroup the only carry occurs on the last step.
private theorem detect (i : ZMod p →+ E) (hi : Function.Injective i)
    (hp : ∀ g : E, p • g = 0) (t : V p n → E) (a : Fin n → ZMod p)
    (ht : ∀ x y : V p n, i (∑ j, a j * carry (x j) (y j)) =
      t x + t y - t (x + y)) (r : Fin n) : a r = 0 := by
  have hprime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hprime.one_lt⟩
  let e : V p n := fun j => if j = r then 1 else 0
  have step (k : ℕ) (hk : k < p) :
      i (if p ≤ k + 1 then a r else 0) =
        t (k • e) + t e - t ((k + 1) • e) := by
    rw [succ_nsmul, ← ht]
    congr 1
    rw [Finset.sum_eq_single r]
    · by_cases h : p ≤ k + 1 <;>
        simp [Pi.smul_apply, e, carry, nsmul_eq_mul, Nat.mod_eq_of_lt hk, ZMod.val_one, h]
    · intro j _ hj
      simp [Pi.smul_apply, e, hj, carry, hprime.ne_zero]
    · simp
  have h1 := hprime.one_lt
  have ht0 : t 0 = 0 := by
    have h := step 0 hprime.pos
    simp [show ¬ p ≤ 1 by omega] at h
    exact h.symm
  have small (k : ℕ) (hk : k < p) : t (k • e) = k • t e := by
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      have h := step k (by omega)
      rw [if_neg (by omega), map_zero, eq_comm, sub_eq_zero, ih (by omega)] at h
      rw [h.symm, succ_nsmul]
  have he : p • e = 0 := by
    ext j
    simp [Pi.smul_apply, nsmul_eq_mul]
  have h := step (p - 1) (by omega)
  rw [Nat.sub_add_cancel hprime.pos, if_pos le_rfl, he, ht0, sub_zero,
    small _ (by omega), ← succ_nsmul, Nat.sub_add_cancel hprime.pos, hp] at h
  exact hi (h.trans (map_zero i).symm)

end CoordinateDetection

theorem OMA.solution : type_of% @OMA.S_mo_462715_c2.main := by
  intro p n inst hodd span E _ i π hi _ hp s γ _ hγ
  obtain ⟨A, a, f, hskew, hf, hc⟩ := span (cls γ)
  obtain ⟨b, hb⟩ : ∃ b : V p n → ZMod p, ∀ x y,
      f.val x y = γ.val x y + (b x + b y - b (x + y)) :=
    Quotient.exact (s := cohomologous p n) hc
  -- Changing the cocycle by a coboundary changes the lifts by i ∘ b.
  let t : V p n → E := fun x => s x + i (b x)
  have ht (x y : V p n) : i (f.val x y) = t x + t y - t (x + y) := by
    rw [hb, map_add, hγ, map_sub, map_add]
    dsimp only [t]
    abel
  have hprime : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd
    have := hprime.two_le
    have hv := ZMod.val_natCast_of_lt (show 2 < p by omega)
    intro h
    norm_num at hv
    rw [h, ZMod.val_zero] at hv
    omega
  -- The commutator detects twice the alternating representative.
  have hA (x y : V p n) : A x y = 0 := by
    have h : f.val x y = f.val y x := by
      apply hi
      rw [ht, ht, add_comm x y, add_comm (t x)]
    have hs : (∑ j, a j * carry (x j) (y j)) = ∑ j, a j * carry (y j) (x j) := by
      simp only [carry, Nat.add_comm]
    rw [hf, hf, hs] at h
    have ha := add_right_cancel h
    apply (mul_eq_zero.mp _).resolve_left htwo
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact ha.trans (hskew y x)
  have ha : ∀ r, a r = 0 := by
    apply CoordinateDetection.detect i hi hp t a
    intro x y
    simpa only [hf, hA, zero_add] using ht x y
  rw [← hc]
  have hz : f = (⟨fun _ _ => 0, by intros; simp⟩ : Z2 p n) := by
    apply Subtype.ext
    funext x y
    simp [hf, hA, ha]
  rw [hz]
  rfl
