import OMAStatements.S_mo_279890_c2

open Polynomial OMA.S_mo_279890_c2

variable {A : Type} {f : A → A} {P : A → ℝ[X]}

private theorem stepCount {k : ℕ}
    (h : ∀ x, ∃ s : Finset A, (∀ y, y ∈ s ↔ f^[k] y = x) ∧
      (P x).eval (k : ℝ) = (s.card : ℝ))
    (x : A) (s : Finset A) (hs : ∀ y, y ∈ s ↔ f y = x) :
    ∃ u : Finset A, (∀ y, y ∈ u ↔ f^[k+1] y = x) ∧
      (∑ y ∈ s, P y).eval (k : ℝ) = (u.card : ℝ) := by
  classical
  choose t ht he using h
  refine ⟨s.biUnion t, ?_, ?_⟩
  · intro y
    simp only [Finset.mem_biUnion, ht, hs, Function.iterate_succ_apply']
    exact ⟨fun ⟨z, hz, hy⟩ => hy.symm ▸ hz, fun hy => ⟨_, hy, rfl⟩⟩
  · have hd : (s : Set A).PairwiseDisjoint t := by
      intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun y ha hb =>
        hab (((ht a y).mp ha).symm.trans ((ht b y).mp hb))
    rw [Finset.card_biUnion hd, Polynomial.eval_finsetSum]
    simp only [he, Nat.cast_sum]

private theorem characterize : Counts f P ↔ LocalRule f P := by
  constructor
  · intro h x
    obtain ⟨s, hs, he⟩ := h x 1 le_rfl
    simp only [Function.iterate_one, Nat.cast_one] at hs he
    refine ⟨s, hs, he, ?_⟩
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℝ)) := by
      intro a b hab
      exact Nat.succ.inj (Nat.cast_injective hab)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    obtain ⟨u, hu, eu⟩ := stepCount (k := n+1) (fun y => h y _ (by omega)) x s hs
    obtain ⟨v, hv, ev⟩ := h x (n+1+1) (by omega)
    have huv : u = v := Finset.ext fun y => (hu y).trans (hv y).symm
    change ((P x).comp (X + 1)).eval ↑(n+1 : ℕ) = _
    rw [eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_succ, ev, eu, huv]
  · intro h x k hk
    induction k, hk using Nat.le_induction generalizing x with
    | base =>
      obtain ⟨s, hs, he, _⟩ := h x
      exact ⟨s, by simpa using hs, by simpa using he⟩
    | succ k _ ih =>
      obtain ⟨s, hs, _, he⟩ := h x
      obtain ⟨u, hu, eu⟩ := stepCount ih x s hs
      rw [← he, eval_comp, eval_add, eval_X, eval_one] at eu
      exact ⟨u, hu, by rw [Nat.cast_succ]; exact eu⟩

theorem OMA.solution : type_of% @OMA.S_mo_279890_c2.main := by
  constructor
  · intro A _ f
    constructor
    · intro h
      choose P hp using h
      exact ⟨P, characterize.mp hp⟩
    · rintro ⟨P, hp⟩ x
      exact ⟨P x, characterize.mpr hp x⟩
  · intro A B _ _ f g P Q hp hq z k hk
    obtain ⟨s, hs, es⟩ := hp z.1 k hk
    obtain ⟨t, ht, et⟩ := hq z.2 k hk
    refine ⟨s ×ˢ t, ?_, ?_⟩
    · intro y
      have hm : (Prod.map f g)^[k] y = (f^[k] y.1, g^[k] y.2) := by
        clear hk hs ht es et
        induction k with
        | zero => rfl
        | succ k ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
      rw [Finset.mem_product, hs, ht, hm, Prod.ext_iff]
    · simp only [eval_mul, es, et, Finset.card_product, Nat.cast_mul]
