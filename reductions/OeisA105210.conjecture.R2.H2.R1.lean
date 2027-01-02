import OMAReductions.R_OeisA105210_conjecture_R2

/-!
Source: https://oeis.org/A105210
Credit: @djinyus. The boundary argument uses @zianyan233's parent
reduction, including its containment from small_tail_height.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/203760

A remote cut yields r sites meeting all trajectories from [1,S].
Keep the reachable vertices up to W = (S+1)². Every remaining exposed
site is the landing of a reachable edge across W. The two questions
below concern only ordered families of those edges, with no tail
variable. They are still open.

Peel off the left-to-right weak minima of the landing list. They
are nonincreasing, and any increasing subsequence left over can be
extended on the left in the original list. Thus m layers of at most
n distinct values suffice. Repeated landings cost nothing extra.
-/

namespace OMA.R_OeisA105210_conjecture_R2_H2_R1

open OeisA105210
open OMA.R_OeisA105210_conjecture_R2
  (lt_nextTermFn boundary_hits mem_sequenceSet_iff self_mem_sequenceSet)

theorem ordered (f : ℕ → ℕ) (A : Finset ℕ) (m n : ℕ)
    (up : ∀ B ⊆ A, StrictMonoOn f (B : Set ℕ) → B.card ≤ m)
    (down : ∀ B ⊆ A, AntitoneOn f (B : Set ℕ) → (B.image f).card ≤ n) :
    (A.image f).card ≤ m*n := by
  classical
  induction m generalizing A with
  | zero =>
    have h : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := up {x} (Finset.singleton_subset_iff.mpr hx) (by
        intro a ha b hb hab
        simp at ha hb
        omega)
      simp at hh
    simp [h]
  | succ m ih =>
    let B := A.filter fun x => ∀ y ∈ A, y < x → f x ≤ f y
    have sub : B ⊆ A := Finset.filter_subset _ _
    have hb : (B.image f).card ≤ n := by
      apply down B sub
      intro x hx y hy le
      rcases le.eq_or_lt with he | lt
      · exact le_of_eq (congrArg f he.symm)
      exact (Finset.mem_filter.mp hy).2 x (sub hx) lt
    have hc : ((A \ B).image f).card ≤ m*n := by
      apply ih
      · intro C hC inc
        by_cases ne : C.Nonempty
        · let z := C.min' ne
          have hz : z ∈ C := C.min'_mem ne
          obtain ⟨za,zb⟩ := Finset.mem_sdiff.mp (hC hz)
          have miss : ¬ ∀ y ∈ A, y < z → f z ≤ f y :=
            fun h => zb (Finset.mem_filter.mpr ⟨za,h⟩)
          push Not at miss
          obtain ⟨y,ya,yz,fy⟩ := miss
          have low (x : ℕ) (hx : x ∈ C) : y < x :=
            yz.trans_le (Finset.min'_le C x hx)
          have step (x : ℕ) (hx : x ∈ C) : f y < f x :=
            fy.trans_le (inc.monotoneOn hz hx (Finset.min'_le C x hx))
          have hinc : StrictMonoOn f (↑(insert y C : Finset ℕ) : Set ℕ) := by
            intro a ha b hb' ab
            rcases Finset.mem_insert.mp ha with rfl | haC
            · rcases Finset.mem_insert.mp hb' with rfl | hb'
              · exact (lt_irrefl _ ab).elim
              exact step b hb'
            rcases Finset.mem_insert.mp hb' with rfl | hb'
            · exact (lt_asymm ab (low a haC)).elim
            exact inc haC hb' ab
          have hle := up (insert y C)
            (Finset.insert_subset_iff.mpr ⟨ya, hC.trans Finset.sdiff_subset⟩) hinc
          rw [Finset.card_insert_of_notMem (fun hy => lt_irrefl _ (low y hy))] at hle
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
      · exact fun C hC => down C (hC.trans Finset.sdiff_subset)
    have hUnion : A.image f ⊆ B.image f ∪ (A \ B).image f := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      by_cases h : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    rw [Nat.succ_mul]
    exact (Finset.card_le_card hUnion).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add hb hc).trans_eq (Nat.add_comm _ _)))

def H1 : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ (S : ℕ) (E : Finset ℕ), E.card ≤ r →
    (∀ a ∈ Finset.Icc 1 S, ∃ e ∈ E, e ∈ sequenceSet a) →
    ∀ B : Finset ℕ,
    (∀ x ∈ B, x ≤ (S+1)^2 ∧ (S+1)^2 < nextTermFn x ∧
      ∃ a ∈ Finset.Icc 1 S, x ∈ sequenceSet a) →
    StrictMonoOn nextTermFn (B : Set ℕ) → B.card ≤ k

def H2 : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ (S : ℕ) (E : Finset ℕ), E.card ≤ r →
    (∀ a ∈ Finset.Icc 1 S, ∃ e ∈ E, e ∈ sequenceSet a) →
    ∀ B : Finset ℕ,
    (∀ x ∈ B, x ≤ (S+1)^2 ∧ (S+1)^2 < nextTermFn x ∧
      ∃ a ∈ Finset.Icc 1 S, x ∈ sequenceSet a) →
    AntitoneOn nextTermFn (B : Set ℕ) → (B.image nextTermFn).card ≤ k

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_R2.H2 := by
  classical
  intro h₁ h₂ r
  obtain ⟨m, hm⟩ := h₁ r
  obtain ⟨n, hn⟩ := h₂ r
  refine ⟨m*n, ?_⟩
  intro S T _ L small
  let U := Finset.Icc 1 S ∪ T
  let E := U.image nextTermFn \ U
  have sub : U.image nextTermFn \ U ⊆ (L ∪ T.image nextTermFn) \ T := by
    intro z hz
    obtain ⟨him, hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp him
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, fun h => hout (Finset.mem_union_right _ h)⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · have hs : S < nextTermFn a := by
        by_contra! h
        have hpos' := lt_nextTermFn a
        exact hout (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h⟩))
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hs⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have bound : E.card ≤ r := (Finset.card_le_card sub).trans small
  have hits (a : ℕ) (ha : a ∈ Finset.Icc 1 S) : ∃ e ∈ E, e ∈ sequenceSet a :=
    boundary_hits a U (Finset.mem_union_left _ ha)
  let W := (S+1)^2
  let reaches := fun x => ∃ a ∈ Finset.Icc 1 S, x ∈ sequenceSet a
  let V := (Finset.Ioc S W).filter reaches
  let A := (Finset.Iic W).filter fun x => W < nextTermFn x ∧ reaches x
  have spec (B : Finset ℕ) (hB : B ⊆ A) (x : ℕ) (hx : x ∈ B) :
      x ≤ W ∧ W < nextTermFn x ∧ reaches x := by
    obtain ⟨h,hh⟩ := Finset.mem_filter.mp (hB hx)
    exact ⟨Finset.mem_Iic.mp h, hh⟩
  have width : (A.image nextTermFn).card ≤ m*n :=
    ordered _ A m n (fun B hB => hm S E bound hits B (spec B hB))
      (fun B hB => hn S E bound hits B (spec B hB))
  refine ⟨V, Finset.filter_subset _ _, le_trans (Finset.card_le_card ?_) width⟩
  intro y hy
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hy
  have cross (x : ℕ) (hx : x ≤ W) (hr : reaches x) (lt : S < nextTermFn x)
      (no : nextTermFn x ∉ V) : nextTermFn x ∈ A.image nextTermFn := by
    apply Finset.mem_image_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Iic.mpr hx, ?_, hr⟩
    by_contra! h
    apply no
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt,h⟩, ?_⟩
    obtain ⟨a,ha,ha'⟩ := hr
    obtain ⟨j,hj⟩ := (mem_sequenceSet_iff _ _).mp ha'
    refine ⟨a,ha,(mem_sequenceSet_iff _ _).mpr ⟨j+1,?_⟩⟩
    rw [Function.iterate_succ_apply', hj]
  rcases Finset.mem_union.mp hin with hl | hv
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hi,lt⟩ := Finset.mem_filter.mp hx
    have le : S ≤ W := by unfold W; nlinarith
    exact cross x ((Finset.mem_Icc.mp hi).2.trans le)
      ⟨x,hi,self_mem_sequenceSet x⟩ lt hout
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
    exact cross x up hr (lo.trans (lt_nextTermFn x)) hout

end OMA.R_OeisA105210_conjecture_R2_H2_R1
