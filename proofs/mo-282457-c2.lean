import OMAStatements.S_mo_282457_c2
open Polynomial OMA.S_mo_282457_c2
variable (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (r : ℤ)

private theorem descent :
    soluble f p r ↔ ∃ x : K p, starts f p r x ∧ x ^ p = x := by
  have ev (n : ℤ) : (reduction f p).IsRoot (n : K p) ↔ (p : ℤ) ∣ f.eval n := by
    change eval (Int.castRingHom (K p) n) (f.map (Int.castRingHom (K p))) = 0 ↔ _
    rw [eval_map_apply]
    exact CharP.intCast_eq_zero_iff (K p) p _
  simp only [← Subfield.mem_bot_iff_pow_eq_self (K p) p, mem_bot_iff_intCast p (K p)]
  constructor
  · rintro ⟨n, h, g⟩
    exact ⟨n, ⟨(ev n).2 h, by rw [← Int.cast_add]; exact (ev _).2 g⟩, n, rfl⟩
  · rintro ⟨_, ⟨h, g⟩, n, rfl⟩
    exact ⟨n, (ev n).1 h, (ev _).1 (by rw [Int.cast_add]; exact g)⟩

private theorem stable (x : K p) (hx : starts f p r x) : starts f p r (x ^ p) := by
  let F := frobenius (K p) p
  have step (z : K p) (hz : (reduction f p).IsRoot z) :
      (reduction f p).IsRoot (F z) := by
    change eval z (f.map _) = 0 at hz
    rw [← eval₂_eq_eval_map] at hz
    have e := congrArg F hz
    rw [hom_eval₂, map_zero, show F.comp (Int.castRingHom (K p)) =
      Int.castRingHom (K p) from Subsingleton.elim _ _, eval₂_eq_eval_map] at e
    exact e
  have g := step _ hx.2
  rw [map_add, map_intCast] at g
  exact ⟨step _ hx.1, g⟩

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_282457_c2.main := by
  intro f p hp r _ ha _
  have a : (f.leadingCoeff : K p) ≠ 0 := fun h =>
    ha (dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (K p) p _).1 h) 6)
  have key : tildeMod f p r = 0 ↔ ∃ x : K p, starts f p r x ∧
      (x + r : K p) ∈ (reduction f p).roots.erase x := by
    simp only [tildeMod, mul_eq_zero, pow_ne_zero _ a, false_or,
      Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      have eq : y = x + r := by rw [e]; abel
      subst y
      exact ⟨x, ⟨isRoot_of_mem_roots hx, isRoot_of_mem_roots (Multiset.mem_of_mem_erase hy)⟩, hy⟩
    · rintro ⟨x, h, g⟩
      exact ⟨x, (mem_roots (ne_zero_of_mem_roots (Multiset.mem_of_mem_erase g))).2 h.1,
        x + r, g, by abel⟩
  rw [key, descent]
  constructor
  · simp only [not_exists, not_and]
  · rintro ⟨x, h, _⟩ hs
    exact ⟨x, h, hs (stable f p r x h) h⟩
