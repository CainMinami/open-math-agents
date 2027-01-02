import OMAStatements.S_mo_411878_c2

open MeasureTheory
open scoped ENNReal
namespace OMA.S_mo_411878_c2

private theorem shiftGap (x : Point) (s : ℕ → Move) (n : ℕ) :
    gap x s (n+1) = gap (advance x (s 0)) (fun k => s (k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gap, ih] <;> rfl

private theorem shiftHit (x : Point) (s : ℕ → Move) (n : ℕ) :
    firstHit x s (n+1) ↔ x ≠ 0 ∧
      firstHit (advance x (s 0)) (fun k => s (k+1)) n := by
  unfold firstHit
  rw [shiftGap]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨hp 0 (Nat.zero_lt_succ _), h, ?_⟩
    intro k hk
    rw [← shiftGap]
    exact hp _ (Nat.succ_lt_succ hk)
  · rintro ⟨hx, h, hp⟩
    refine ⟨h, ?_⟩
    rintro (_ | k) hk
    · exact hx
    · rw [shiftGap]
      exact hp k (Nat.lt_of_succ_lt_succ hk)

variable {Ω : Type} [MeasurableSpace Ω]

private def event (S : Ω → ℕ → Move) (l : List Move) (x : Point) (n : ℕ) : Set Ω :=
  {ω | history (S ω) l.length = l ∧ firstHit x (fun i => S ω (l.length + i)) n}

private theorem splitEvent (S : Ω → ℕ → Move) (l : List Move) (x : Point)
    (hx : x ≠ 0) (n : ℕ) :
    event S l x (n+1) = ⋃ d : Move, event S (d :: l) (advance x d) n := by
  ext ω
  simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion, List.length_cons, history,
    List.cons.injEq, shiftHit, Nat.add_zero, Nat.succ_add, Nat.add_succ]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨_, ⟨rfl, hl⟩, h.2⟩
  · rintro ⟨d, ⟨rfl, hl⟩, h⟩
    exact ⟨hl, hx, h⟩

private theorem eventLaw (μ : Measure Ω) (S : Ω → ℕ → Move)
    (hc : ∀ l : List Move, MeasurableSet {ω | history (S ω) l.length = l} ∧
      μ {ω | history (S ω) l.length = l} = ((16 : ℝ≥0∞)⁻¹)^l.length)
    (n : ℕ) (l : List Move) (x : Point) :
    MeasurableSet (event S l x n) ∧
    μ (event S l x n) = ((16 : ℝ≥0∞)⁻¹)^l.length * mass n x := by
  induction n generalizing l x with
  | zero =>
    by_cases hx : x = 0
    · simpa [event, firstHit, gap, mass, hx] using hc l
    · simp [event, firstHit, gap, mass, hx]
  | succ n ih =>
    by_cases hx : x = 0
    · have he : event S l x (n+1) = ∅ := by
        ext ω
        simp [event, shiftHit, hx]
      rw [he]
      simp [mass, hx]
    rw [splitEvent S l x hx n]
    have hm := fun d : Move => (ih (d :: l) (advance x d)).1
    refine ⟨MeasurableSet.iUnion hm, ?_⟩
    have hd : Pairwise (Function.onFun Disjoint
        (fun d : Move => event S (d :: l) (advance x d) n)) := by
      intro d e hne
      apply Set.disjoint_left.mpr
      intro ω hd he
      exact hne (List.cons.inj (hd.1.symm.trans he.1)).1
    rw [measure_iUnion hd hm, tsum_fintype, mass, if_neg hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [(ih (d :: l) (advance x d)).2, List.length_cons, pow_succ, mul_assoc]

end OMA.S_mo_411878_c2

open OMA.S_mo_411878_c2

theorem OMA.solution : type_of% @OMA.S_mo_411878_c2.main := by
  intro a b Ω m μ hμ S hc
  let E := fun n : ℕ => {ω | firstHit (a,b) (S ω) n}
  have law (n : ℕ) : MeasurableSet (E n) ∧ μ (E n) = mass n (a,b) := by
    simpa [E, event, history] using eventLaw μ S hc n [] (a,b)
  refine ⟨fun n => (law n).2, ?_⟩
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have he : {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} = (⋃ n, E n)ᶜ := by
    ext ω
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro h ⟨n, hn⟩
      exact h n hn.1
    · intro h n hn
      have ex : ∃ k, gap (a,b) (S ω) k = 0 := ⟨n, hn⟩
      exact h ⟨Nat.find ex, Nat.find_spec ex, fun _ hk => Nat.find_min ex hk⟩
  have hm := fun n => (law n).1
  rw [he, prob_compl_eq_one_sub (MeasurableSet.iUnion hm), measure_iUnion hd hm]
  exact congrArg (fun t : ℝ≥0∞ => 1 - t) (tsum_congr fun n => (law n).2)
