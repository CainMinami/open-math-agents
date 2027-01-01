import OMAStatements.S_mo_233932_c2

namespace OMA.S_mo_233932_c2

private theorem laws (n : ℕ) (x y z : P n) :
    (prefixDist x y = 0 ↔ x = y) ∧ prefixDist x y = prefixDist y x ∧
    prefixDist x z ≤ max (prefixDist x y) (prefixDist y z) := by
  induction n with
  | zero => simp [prefixDist, Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨_, hs, ht⟩ := ih (parent x) (parent y) (parent z)
    refine ⟨by simp [prefixDist], ?_, ?_⟩
    · by_cases h : x = y
      · subst y; rfl
      simp [prefixDist, h, Ne.symm h, hs]
    · by_cases a : x = y
      · subst y; exact le_max_right _ _
      by_cases b : y = z
      · subst z; exact le_max_left _ _
      by_cases c : x = z
      · subst z; simp [prefixDist]
      simp only [prefixDist, if_neg a, if_neg b, if_neg c]
      omega

private def liftP {n : ℕ} (x : P n) : P (n+1) :=
  Equiv.Perm.decomposeFin.symm (0, x)

@[simp] private theorem down {n : ℕ} (x : P n) : parent (liftP x) = x := by
  simp [parent, liftP]

private theorem stepBall {n r : ℕ} (x y : P (n+1)) :
    prefixDist x y ≤ r+1 ↔ prefixDist (parent x) (parent y) ≤ r := by
  by_cases h : x = y
  · subst y
    simp [(laws n (parent x) (parent x) (parent x)).1.mpr rfl, prefixDist]
  simp [prefixDist, h]

private theorem budget (n K r : ℕ) :
    (∃ C : Finset (P n), C.card ≤ K ∧ ∀ x : P n, ∃ y ∈ C, prefixDist x y ≤ r) ↔
      (n-r).factorial ≤ K := by
  induction n generalizing r with
  | zero =>
    constructor
    · rintro ⟨C,h,hc⟩
      obtain ⟨y,hy,_⟩ := hc 1
      simpa using (show 1 ≤ K from (Finset.card_pos.mpr ⟨y,hy⟩).trans_le h)
    · intro h
      exact ⟨{1}, by simpa using h, fun x => ⟨1, by simp, by simp [prefixDist]⟩⟩
  | succ n ih =>
    cases r with
    | zero =>
      constructor
      · rintro ⟨C,h,hc⟩
        have he : C = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro x
          obtain ⟨y,hy,hd⟩ := hc x
          rwa [(laws _ x y y).1.mp (Nat.eq_zero_of_le_zero hd)]
        subst C
        simpa [P, Fintype.card_perm] using h
      · intro h
        exact ⟨Finset.univ, by simpa [P, Fintype.card_perm] using h,
          fun x => ⟨x, Finset.mem_univ _, le_of_eq ((laws _ x x x).1.mpr rfl)⟩⟩
    | succ r =>
      rw [Nat.succ_sub_succ_eq_sub, ← ih r]
      constructor
      · rintro ⟨C,h,hc⟩
        refine ⟨C.image parent, Finset.card_image_le.trans h, fun x => ?_⟩
        obtain ⟨y,hy,hd⟩ := hc (liftP x)
        exact ⟨parent y, Finset.mem_image_of_mem _ hy, by simpa using (stepBall _ _).mp hd⟩
      · rintro ⟨C,h,hc⟩
        refine ⟨C.image liftP, Finset.card_image_le.trans h, fun x => ?_⟩
        obtain ⟨y,hy,hd⟩ := hc (parent x)
        exact ⟨liftP y, Finset.mem_image_of_mem _ hy, (stepBall _ _).mpr (by simpa using hd)⟩

private theorem criterion (n K r : ℕ) :
    feasible n K r ↔ (n-r).factorial ≤ K ∧ K ≤ n.factorial := by
  have size : (Finset.univ : Finset (P n)).card = n.factorial := by
    simp [P, Fintype.card_perm]
  constructor
  · rintro ⟨C,h,hc⟩
    exact ⟨(budget n K r).mp ⟨C,h.le,hc⟩, by rw [← size, ← h]; exact Finset.card_le_univ C⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨C,h,hc⟩ := (budget n K r).mpr lo
    obtain ⟨D,sub,_,eq⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C) h (hi.trans size.ge)
    refine ⟨D,eq,fun x => ?_⟩
    obtain ⟨y,hy,hd⟩ := hc x
    exact ⟨y,sub hy,hd⟩

end OMA.S_mo_233932_c2

open OMA.S_mo_233932_c2

theorem OMA.solution : type_of% @OMA.S_mo_233932_c2.main := by
  refine ⟨laws, criterion, ?_⟩
  intro n m hm hn r
  rw [criterion]
  constructor
  · rintro ⟨h,_⟩
    by_contra hr
    have a := (Nat.factorial_le (show m+1 ≤ n-r by omega)).trans h
    rw [Nat.factorial_succ, Nat.succ_mul] at a
    have b := Nat.mul_pos hm (Nat.factorial_pos m)
    omega
  · intro h
    exact ⟨Nat.factorial_le (by omega), Nat.factorial_le hn⟩
