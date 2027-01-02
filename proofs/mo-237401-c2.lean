import OMAStatements.S_mo_237401_c2

open Finset OMA.S_mo_237401_c2

private theorem inversion {α : Type} (S : Finset α) (w : ℕ → ℤ) (i : ℕ) :
    (∑ T ∈ S.powerset, diff w T.card i) = w (i + S.card) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty => simp [diff]
  | @insert a S ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, ← sum_add_distrib,
      show i + (S.card + 1) = i + 1 + S.card by omega, ← ih (i+1)]
    refine sum_congr rfl fun T hT => ?_
    have h : a ∉ T := fun ht => ha (mem_powerset.mp hT ht)
    rw [card_insert_of_notMem h, diff]
    rw [add_comm, sub_add_cancel]

private theorem count {n : ℕ} (G : Finset (Edges n)) (P : ℕ → Prop) [DecidablePred P] :
    ((G.filter fun E => P (cycles E).card).card : ℤ) =
      sieve G (fun i => if P i then 1 else 0) := by
  let w : ℕ → ℤ := fun i => if P i then 1 else 0
  change _ = sieve G w
  unfold sieve
  have expand (T : Finset (Rect n)) :
      diff w T.card 0 * (extensions G T : ℤ) =
        ∑ E ∈ G, if (∀ r ∈ T, r.1 ×ˢ r.2 ⊆ E) then diff w T.card 0 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [expand]
  rw [sum_comm, ← sum_boole]
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_filter]
  have sets : ((rectangles n).powerset.filter fun T =>
      ∀ r ∈ T, r.1 ×ˢ r.2 ⊆ E) = (cycles E).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, cycles, subset_iff]
    exact ⟨fun h r hr => ⟨h.1 hr, h.2 r hr⟩,
      fun h => ⟨fun _ hr => (h hr).1, fun _ hr => (h hr).2⟩⟩
  rw [sets, inversion, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_237401_c2.main := by
  intro n k hn exactDeg f
  dsimp only
  constructor
  · intro t
    exact count _ (fun i => i = t)
  · exact count _ (fun i => (i : NNReal) ≤ f ⟨n, by exact_mod_cast hn⟩)
