import OMAStatements.S_mo_472443_c2

open Finset OMA.S_mo_472443_c2

namespace Patrol
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {S : Finset G} {q : ℝ} {d : G → G}

omit [Fintype G] [DecidableEq G] in
lemma step_mono (hq : q ∈ Set.Icc (0 : ℝ) 1) {u v : G → ℝ}
    (h : ∀ y, u y ≤ v y) (x : G) : step S q d x u ≤ step S q d x v := by
  unfold step
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (sub_nonneg.mpr hq.2))
    (by positivity)) (mul_le_mul_of_nonneg_left (h _) hq.1)

omit [Fintype G] [DecidableEq G] in
lemma step_sub (S : Finset G) (q : ℝ) (d : G → G) (x : G) (u v : G → ℝ) :
    step S q d x u - step S q d x v = step S q d x (fun y => u y - v y) := by
  simp only [step, sum_sub_distrib]
  ring

omit [Fintype G] in
lemma upper (hS : S.Nonempty) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset G) (k : ℕ) (x : G) : reach S q d A k x ≤ 1 := by
  induction k generalizing x with
  | zero => by_cases hx : x ∈ A <;> simp [reach, hx]
  | succ k ih =>
    rw [reach]
    split
    · exact le_rfl
    refine (step_mono (S := S) (d := d) hq (v := fun _ => 1) ih x).trans ?_
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
    simp [step, mul_div_cancel_right₀ _ hc]

omit [Fintype G] in
lemma inc (hS : S.Nonempty) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {A B : Finset G} (h : A ⊆ B) (k : ℕ) (x : G) :
    reach S q d A k x ≤ reach S q d B k x := by
  induction k generalizing x with
  | zero =>
    by_cases ha : x ∈ A
    · simp [reach, ha, h ha]
    by_cases hb : x ∈ B <;> simp [reach, ha, hb]
  | succ k ih =>
    by_cases hb : x ∈ B
    · exact (upper hS hq A (k+1) x).trans (by simp [reach, hb])
    have ha : x ∉ A := fun hx => hb (h hx)
    simpa only [reach, if_neg hb, if_neg ha] using
      (step_mono (S := S) (d := d) hq ih x :
        step S q d x (reach S q d A k) ≤ step S q d x (reach S q d B k))

def DR (f : Finset G → ℝ) : Prop :=
  ∀ A B : Finset G, A ⊆ B → ∀ y : G,
    f (insert y B) - f B ≤ f (insert y A) - f A

lemma diminishing (hS : S.Nonempty) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (d : G → G) (k : ℕ) : DR (hit S q d k) := by
  intro A B h y
  unfold hit
  rw [← sub_div, ← sub_div, ← sum_sub_distrib, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  induction k generalizing x with
  | zero =>
    by_cases hb : x ∈ B
    · simp only [reach, if_pos hb, if_pos (mem_insert_of_mem hb), sub_self]
      exact sub_nonneg.mpr (inc (d := d) hS hq (subset_insert y A) 0 x)
    have ha : x ∉ A := fun hx => hb (h hx)
    simp [reach, ha, hb]
  | succ k ih =>
    by_cases hb : x ∈ B
    · have z : reach S q d (insert y B) (k+1) x - reach S q d B (k+1) x = 0 := by
        simp [reach, hb]
      rw [z]
      exact sub_nonneg.mpr (inc hS hq (subset_insert y A) _ x)
    have ha : x ∉ A := fun hx => hb (h hx)
    by_cases he : x = y
    · apply sub_le_sub _ (inc hS hq h _ _)
      simp [reach, he]
    simp only [reach, mem_insert, he, hb, ha, or_self, if_false]
    rw [step_sub, step_sub]
    exact step_mono hq (fun t => ih t (mem_univ _)) x

omit [Group G] [Fintype G] in
lemma cap {f : Finset G → ℝ} (hf : DR f) (A D : Finset G) (b : ℝ)
    (h : ∀ y ∈ D, f (insert y A) - f A ≤ b) :
    f (A ∪ D) ≤ f A + (D.card : ℝ) * b := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have t := (hf A (A ∪ D) subset_union_left x).trans (h x (mem_insert_self _ _))
    have u := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [union_insert, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith

def feasible (L : List G) (A : Finset G) (n : ℕ) (B : Finset G) : Prop :=
  ∃ D : Finset G, D ⊆ L.toFinset ∧ D.card = n ∧ B = A ∪ D

omit [Group G] in
lemma solve {f : Finset G → ℝ} (hf : DR f) (L : List G) (hl : L.Nodup)
    (A : Finset G) (n : ℕ) (hn : n ≤ L.length) :
    feasible L A n (search f L A n) ∧
    ∀ D : Finset G, D ⊆ L.toFinset → D.card = n → f (A ∪ D) ≤ f (search f L A n) := by
  induction L generalizing A n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst n
    simp [search, feasible]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hl
    cases n with
    | zero =>
      rw [search]
      refine ⟨⟨∅, empty_subset _, rfl, by simp⟩, ?_⟩
      intro D _ hd
      simp [card_eq_zero.mp hd]
    | succ n =>
      let I := search f xs (insert x A) n
      let E := search f xs A (n+1)
      let B := search f (x :: xs) A (n+1)
      obtain ⟨⟨U, hu, cu, eu⟩, hi⟩ := ih hs (insert x A) n (by simpa using hn)
      have fi : feasible (x :: xs) A (n+1) I := by
        refine ⟨insert x U, ?_, ?_, ?_⟩
        · rw [List.toFinset_cons]
          exact insert_subset_insert x hu
        · rw [card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp (hu h))), cu]
        · exact eu.trans (by simp)
      have aux : feasible (x :: xs) A (n+1) B ∧ f I ≤ f B ∧
          ∀ D : Finset G, D ⊆ xs.toFinset → D.card = n+1 → f (A ∪ D) ≤ f B := by
        unfold B
        rw [search]
        dsimp only
        split
        next hp =>
          refine ⟨fi, le_rfl, ?_⟩
          intro D hd cd
          rcases hp with short | bound
          · have hc := card_le_card hd
            rw [List.toFinset_card_of_nodup hs, cd] at hc
            omega
          obtain ⟨y, hy, maxy⟩ := exists_max_image D (fun z => f (insert z A) - f A)
            (card_pos.mp (by omega))
          have hcap := cap hf A D _ maxy
          rw [cd, Nat.cast_succ] at hcap
          exact hcap.trans (bound y (hd hy))
        next hp =>
          obtain ⟨⟨V, hv, cv, ev⟩, he⟩ := ih hs A (n+1) (le_of_not_gt fun h => hp (.inl h))
          have fe : feasible (x :: xs) A (n+1) E := by
            refine ⟨V, ?_, cv, ev⟩
            rw [List.toFinset_cons]
            exact hv.trans (subset_insert _ _)
          split
          next h => exact ⟨fe, h, he⟩
          next h => exact ⟨fi, le_rfl, fun D hd cd => (he D hd cd).trans (le_of_not_ge h)⟩
      refine ⟨aux.1, ?_⟩
      intro D hd cd
      rw [List.toFinset_cons] at hd
      by_cases h : x ∈ D
      · have sd : D.erase x ⊆ xs.toFinset := by
          intro z hz
          exact (mem_insert.mp (hd (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
        have t := hi (D.erase x) sd (by rw [card_erase_of_mem h, cd]; omega)
        rw [insert_union, ← union_insert, insert_erase h] at t
        exact t.trans aux.2.1
      apply aux.2.2 D _ cd
      intro z hz
      exact (mem_insert.mp (hd hz)).resolve_left (by rintro rfl; contradiction)

lemma translate (S T : Finset G) (a : G) (k : ℕ) :
    hit S 0 (fun _ => 1) k (T.image (a * ·)) = hit S 0 (fun _ => 1) k T := by
  let d : G → G := fun _ => 1
  have eq (x : G) : reach S 0 d (T.image (a * ·)) k (a*x) = reach S 0 d T k x := by
    induction k generalizing x with
    | zero => simp [reach]
    | succ k ih =>
      have hm : a*x ∈ T.image (a * ·) ↔ x ∈ T := by simp
      simp only [reach, hm, step, mul_assoc, ih, zero_mul, add_zero]
  unfold hit
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (reach S 0 (fun _ => 1) (T.image (a * ·)) k)]
  exact congrArg (· / (Fintype.card G : ℝ)) (sum_congr rfl fun x _ => eq x)

end Patrol

open Patrol

theorem OMA.solution : type_of% @OMA.S_mo_472443_c2.main := by
  intro G _ _ _ S hS _ k N hN
  constructor
  · let f := hit S 0 (fun _ => 1) k
    change optimal f N (anchored f N) ∧ (0 < N → 1 ∈ anchored f N)
    cases N with
    | zero =>
      simp [anchored, optimal]
    | succ n =>
      have hf : DR f := diminishing hS (by constructor <;> norm_num) _ _
      have hl : n ≤ (univ.erase (1 : G)).toList.length := by
        rw [length_toList, card_erase_of_mem (mem_univ _), card_univ]
        omega
      obtain ⟨⟨D, hd, cd, e⟩, best⟩ := solve hf _ (nodup_toList _) {1} n hl
      rw [toList_toFinset] at hd best
      have h1 : (1 : G) ∉ D := fun h => (mem_erase.mp (hd h)).1 rfl
      rw [anchored]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [e, singleton_union, card_insert_of_notMem h1, cd]
      · intro T ct
        obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by omega)
        let U := T.image (a⁻¹ * ·)
        have hu : (1 : G) ∈ U := mem_image.mpr ⟨a, ha, inv_mul_cancel a⟩
        have cu : U.card = n+1 := by
          exact (card_image_of_injective T (mul_right_injective a⁻¹)).trans ct
        have sub : U.erase 1 ⊆ univ.erase 1 := erase_subset_erase _ (subset_univ _)
        have b := best _ sub (by rw [card_erase_of_mem hu, cu]; omega)
        rw [singleton_union, insert_erase hu] at b
        exact (translate S T a⁻¹ k).ge.trans b
      · intro _
        rw [e]
        simp
  · intro noise q hq
    constructor
    · choose d hd using fun x : G => exists_min_image S
        (fun s => potential S noise (x * s)) hS
      exact ⟨d, hd⟩
    intro d _
    obtain ⟨⟨D, _, cd, e⟩, best⟩ := solve (diminishing hS hq d k)
      univ.toList (nodup_toList _) ∅ N (by simpa using hN)
    refine ⟨by rw [e, empty_union, cd], ?_⟩
    intro T ct
    simpa only [empty_union] using best T (by simp) ct
