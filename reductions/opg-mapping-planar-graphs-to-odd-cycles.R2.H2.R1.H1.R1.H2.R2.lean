import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1

-- Credit: @djinyus
-- Source: https://openproblemgarden.org/op/mapping_planar_graphs_to_odd_cycles/
/-
Cut the odd cycle at the edge between 0 and 2k. On the remaining path
the parity classes alternate. The edges omitted from the bipartite graph
must run between two sets of even vertices at distance at least 2k.

We prove the path extension in full, including for disconnected graphs.
Take the shortest walk to A, capped at 2k or 2k-1 according to parity.
The converse shows that this separation requirement is necessary.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R2
open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

/-- Find a bipartite spanning graph whose omitted edges go between
two separated subsets of one side. -/
def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    ∃ (H : SimpleGraph V) (b : V → ℕ) (A B : Set V),
      (∀ x, b x ≤ 1) ∧ (∀ x y, H.Adj x y → b x + b y = 1) ∧
      (∀ x ∈ A, b x = 0) ∧ (∀ x ∈ B, b x = 0) ∧
      (∀ x ∈ B, ∀ y ∈ A, ∀ w : H.Walk x y, 2*k ≤ w.length) ∧
      ∀ x y, G.Adj x y → H.Adj x y ∨ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

/-- The endpoint constraints extend to the entire bipartite graph. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) (H : SimpleGraph V) (b : V → ℕ) (A B : Set V),
    (∀ x, b x ≤ 1) → (∀ x y, H.Adj x y → b x + b y = 1) →
    (∀ x ∈ A, b x = 0) → (∀ x ∈ B, b x = 0) →
    (∀ x ∈ B, ∀ y ∈ A, ∀ w : H.Walk x y, 2*k ≤ w.length) →
    ∃ d : V → ℕ, (∀ x, d x ≤ 2*k) ∧ (∀ x ∈ A, d x = 0) ∧ (∀ x ∈ B, d x = 2*k) ∧
      ∀ x y, H.Adj x y → d x + 1 = d y ∨ d y + 1 = d x

theorem extension : H2 := by
  classical
  intro k hk V H b A B bound flip left right sep
  let P (x : V) (n : ℕ) := n = 2*k - b x ∨ ∃ y ∈ A, ∃ w : H.Walk x y, w.length = n
  have ex (x : V) : ∃ n, P x n := ⟨_,Or.inl rfl⟩
  let d (x : V) := Nat.find (ex x)
  have spec (x : V) : P x (d x) := Nat.find_spec (ex x)
  have cap (x : V) : d x ≤ 2*k - b x := Nat.find_min' (ex x) (Or.inl rfl)
  have parityWalk {x y : V} (w : H.Walk x y) (hy : y ∈ A) :
      w.length % 2 = b x := by
    induction w with
    | nil => simp [left _ hy]
    | @cons u v z h w ih =>
      rw [Walk.length_cons]
      have := flip u v h
      have := ih hy
      omega
  have parity (x : V) : d x % 2 = b x := by
    rcases spec x with h | ⟨y,hy,w,hw⟩
    · have := bound x
      omega
    · rw [← hw]
      exact parityWalk w hy
  have step (x y : V) (h : H.Adj x y) : d x ≤ d y + 1 := by
    rcases spec y with he | ⟨z,hz,w,hw⟩
    · have := cap x
      have := bound y
      omega
    · exact Nat.find_min' (ex x) (Or.inr ⟨z,hz,.cons h w,by rw [Walk.length_cons,hw]⟩)
  refine ⟨d,fun x => (cap x).trans (Nat.sub_le _ _),?_,?_,?_⟩
  · intro x hx
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (ex x) (Or.inr ⟨x,hx,.nil,rfl⟩))
  · intro x hx
    rcases spec x with h | ⟨y,hy,w,hw⟩
    · simpa [right x hx] using h
    · have := sep x hx y hy w
      have := cap x
      omega
  · intro x y h
    have := parity x
    have := parity y
    have := flip x y h
    have := step x y h
    have := step y x h.symm
    omega

theorem cycleStep {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2*k+1)) :
    (u-v).val = 1 ↔ u.val = v.val+1 ∨ (u.val = 0 ∧ v.val = 2*k) := by
  by_cases le : v ≤ u
  · rw [Fin.sub_val_of_le le]
    omega
  · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge le)]
    omega

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1.H2 := by
  intro cut extend k lo hi hk V _ G planar girth odd
  obtain ⟨H,b,A,B,bound,flip,left,right,sep,edges⟩ := cut k lo hi hk V G planar girth odd
  obtain ⟨d,cap,da,db,step⟩ := extend k hk V H b A B bound flip left right sep
  let f (x : V) : Fin (2*k+1) := ⟨d x,Nat.lt_succ_of_le (cap x)⟩
  refine ⟨⟨f,?_⟩⟩
  intro x y h
  rw [cycleGraph_adj', cycleStep hk, cycleStep hk]
  dsimp only [f]
  rcases edges x y h with hxy | ⟨ax,by'⟩ | ⟨bx,ay⟩
  · rcases step x y hxy with e | e
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inl (Or.inl e.symm)
  · exact Or.inl (Or.inr ⟨da _ ax,db _ by'⟩)
  · exact Or.inr (Or.inr ⟨da _ ay,db _ bx⟩)

theorem necessary
    (maps : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1.H2) : H1 := by
  intro k lo hi hk V _ G planar girth odd
  obtain ⟨f⟩ := maps k lo hi hk V G planar girth odd
  let d (x : V) := (f x).val
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (d x + 1 = d y ∨ d y + 1 = d x)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨H,fun x => d x % 2,{x | d x = 0},{x | d x = 2*k},?_,?_,?_,?_,?_,?_⟩
  · intro x
    change d x % 2 ≤ 1
    omega
  · intro x y h
    change d x % 2 + d y % 2 = 1
    have e : d x + 1 = d y ∨ d y + 1 = d x := h.2
    omega
  · intro x hx
    change d x = 0 at hx
    simp [hx]
  · intro x hx
    change d x = 2*k at hx
    change d x % 2 = 0
    omega
  · have dist {x y : V} (w : H.Walk x y) : d x ≤ w.length + d y := by
      induction w with
      | nil => simp
      | @cons u v z h w ih =>
        rw [Walk.length_cons]
        have e : d u + 1 = d v ∨ d v + 1 = d u := h.2
        omega
    intro x hx y hy w
    change d x = 2*k at hx
    change d y = 0 at hy
    have := dist w
    omega
  · intro x y h
    have e : (cycleGraph (2*k+1)).Adj (f x) (f y) := f.map_rel' h
    rw [cycleGraph_adj', cycleStep hk, cycleStep hk] at e
    rcases e with (e | wrap) | (e | wrap)
    · exact Or.inl ⟨h,Or.inr e.symm⟩
    · exact Or.inr (Or.inl wrap)
    · exact Or.inl ⟨h,Or.inl e.symm⟩
    · exact Or.inr (Or.inr ⟨wrap.2,wrap.1⟩)

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R2
