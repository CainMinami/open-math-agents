import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

-- Reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2 of step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2
-- Credit: @flash631

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2

-- Localize a strict violation to an inclusion-minimal induced subgraph.
-- Its internal diameter is at least three. Its vertices are at ambient
-- distance at most 19 from each other and at most radius + 7 from every vertex.
-- The first case collects the two known gap-three results, R3.H1 and R3.H2.
-- The remaining cases ask for bounds on the independent neighborhoods in the core.
-- Credit: @MrSeizy and @jagong-cmu for the parent lemmas and definitions,
-- @mattdax for the minimal subgraph approach (desk note 3329244),
-- @xor2k and @akhtyamovpavel for the rooted counting argument cited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H2.lean

open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2

def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    3 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.path = G.radius.toNat + 3 → G.l ≤ 3

def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    G.radius.toNat = 3 → k = 4 → G.path = G.radius.toNat + k →
    2 * G.radius.toNat - 1 ≤ G.path → A.Nonempty →
    ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) → (∀ v, I v ⊆ A) →
    (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) →
    (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2 * (I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ G.radius.toNat + 7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ T : Finset α, T ⊆ A → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T) →
    (∑ v ∈ A, (I v).card) ≤ k * A.card

def H3 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    G.radius.toNat = 3 → 5 ≤ k → G.path = G.radius.toNat + k →
    2 * G.radius.toNat - 1 ≤ G.path →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v → A.Nonempty →
    ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) → (∀ v, I v ⊆ A) →
    (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) →
    (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2 * (I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ G.radius.toNat + 7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ T : Finset α, T ⊆ A → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T) →
    (∑ v ∈ A, (I v).card) ≤ k * A.card

def H4 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    4 ≤ G.radius.toNat → 4 ≤ k → G.path = G.radius.toNat + k →
    2 * G.radius.toNat - 1 ≤ G.path →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v → A.Nonempty →
    ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) → (∀ v, I v ⊆ A) →
    (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) →
    (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2 * (I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ G.radius.toNat + 7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ T : Finset α, T ⊆ A → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T) →
    (∑ v ∈ A, (I v).card) ≤ k * A.card

namespace WowCore.Weight

variable {α : Type} [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19704db3c684f02a173e68f084babf65e07a0ec8/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.lean#L2805-L3485
-- Credit: @akhtyamovpavel, adapting @xor2k's rooted counting lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1.lean
-- Apache-2.0. The branch estimates and path concatenation below supply a terminal-dependent inequality.
variable (G : SimpleGraph α) (I : α → Finset α)

lemma splitWt (U S : Finset α) (v : α) :
    (I v ∩ (U ∪ S)).card ≤ (I v ∩ U).card + (I v ∩ S).card := by
  rw [inter_union_distrib_left]
  exact card_union_le _ _

lemma incoming [DecidableRel G.Adj] (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    {x : α} {S U : Finset α}
    (hs : ∀ y ∈ S, G.Adj x y) (hu : x ∉ U) :
    (∑ y ∈ S, (I y ∩ U).card) ≤ U.card := by
  calc
    _ ≤ ∑ y ∈ S, (U.filter (G.Adj y)).card := by
      apply sum_le_sum
      intro y _
      apply card_le_card
      intro v hv
      obtain ⟨m, u⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨u, hi.1 y v m⟩
    _ = ∑ v ∈ U, (S.filter (fun y => G.Adj y v)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ U, 1 := by
      apply sum_le_sum
      intro v mv
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨aS,av⟩ := mem_filter.mp ma
      obtain ⟨bS,bv⟩ := mem_filter.mp mb
      exact h (show x ≠ v from fun e => hu (e.symm ▸ mv)) (hs a aS) av.symm (hs b bS) bv.symm
    _ = _ := by simp

lemma localOne (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) {y v : α} (hy : G.Adj y v)
    {T : Finset α} (ht : ∀ a ∈ T, G.Adj v a → a = y ∨ G.Adj y a) : (I v ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ma b mb
  obtain ⟨ai,at'⟩ := mem_inter.mp ma
  obtain ⟨bi,bt⟩ := mem_inter.mp mb
  by_contra ab
  rcases ht a at' (hi.1 v a ai) with rfl|ha <;> rcases ht b bt (hi.1 v b bi) with eb|hb
  · exact ab eb.symm
  · exact hi.2 v ai bi ab hb
  · subst b
    exact hi.2 v ai bi ab ha.symm
  · exact ab (h hy.ne ha (hi.1 v _ ai) hb (hi.1 v _ bi))

lemma terminal_drop {x y : α} {S U D : Finset α} {H : α → ℕ} {m : ℕ}
    (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hs : ∀ a ∈ S, G.Adj x a) (my : y ∈ S)
    (hd : D ⊆ U) (ha : ∀ v ∈ D, G.Adj y v)
    (hb : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ U) → n + m ≤ H (f (n-1)) + 2)) :
    (∀ v ∈ D, m + 1 ≤ H v) ∧ (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = y → f 1 ∈ D → (∀ i, 2 ≤ i → i < n → f i ∈ (U \ D)) → n + (m+1) ≤ H (f (n-1)) + 2) := by
  let Chain (f : ℕ → α) (n : ℕ) : Prop :=
    (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
    ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j
  let front (x : α) (f : ℕ → α) : ℕ → α := fun i => Nat.casesOn i x f
  have prepend {x : α} {f : ℕ → α} {n : ℕ} (h : Chain f n)
      (ha : G.Adj x (f 0)) (hb : ∀ i, 1 ≤ i → i < n → ¬ G.Adj x (f i) ∧ x ≠ f i) :
      Chain (front x f) (n+1) := by
    constructor
    · rintro (_|i) hi
      · exact ha
      · exact h.1 i (by omega)
    · rintro (_|i) (_|j) hj hij
      · omega
      · exact hb j (by omega) (by omega)
      · omega
      · exact h.2 i j (by omega) (by omega)
  have aux (f : ℕ → α) (n : ℕ) (hn : 2 ≤ n) (hf : Chain f n)
      (h0 : f 0 = y) (h1 : f 1 ∈ D) (hU : ∀ i, 2 ≤ i → i < n → f i ∈ U \ D) :
      n+1+m ≤ H (f (n-1))+2 := by
    have allU (i) (il : 1 ≤ i) (ir : i < n) : f i ∈ U := by
      by_cases e : i = 1
      · rw [e]
        exact hd h1
      exact (mem_sdiff.mp (hU i (by omega) ir)).1
    have last : front x f (n+1-1) = f (n-1) := by
      cases n with
      | zero => omega
      | succ j => rfl
    rw [← last]
    apply hb (front x f) (n+1) (by omega)
    · exact prepend hf (by rw [h0]; exact hs _ my) (fun i l r => hu _ (allU i l r))
    · rfl
    · change f 0 ∈ S
      rwa [h0]
    · rintro (_|i) l r
      · omega
      exact allU i (by omega) (by omega)
  constructor
  · intro v mv
    have path : Chain (front y (fun _ => v)) 2 := by
      constructor
      · intro i h
        obtain rfl : i = 0 := by omega
        exact ha _ mv
      · intros
        omega
    have small := aux _ _ le_rfl path rfl mv (by intros; omega)
    change 2+1+m ≤ H v+2 at small
    omega
  · intro f n hn hf h0 h1 hU
    have := aux f n (by omega) hf h0 h1 hU
    omega

end WowCore.Weight

namespace WowCore.Weight

variable {α : Type} [DecidableEq α]

lemma cover_sum {β : Type} [DecidableEq β] (U : Finset α) (Y : Finset β)
    (D : β → Finset α) (W H : α → ℕ)
    (many : 2 ≤ Y.card) (dis : Set.PairwiseDisjoint (Y : Set β) D)
    (cover : Y.biUnion D = U)
    (other : ∀ y ∈ Y, (∑ v ∈ U \ D y, W v) ≤ ∑ v ∈ U \ D y, H v) :
    (∑ v ∈ U, W v) ≤ ∑ v ∈ U, H v := by
  have h_sub (y : β) (hy : y ∈ Y) : D y ⊆ U := by
    intro v hv
    rw [← cover]
    exact mem_biUnion.mpr ⟨y, hy, hv⟩
  have h_piece (y : β) (hy : y ∈ Y) :
      (∑ v ∈ U, W v) + (∑ v ∈ D y, H v) ≤ (∑ v ∈ U, H v) + (∑ v ∈ D y, W v) := by
    have hW : (∑ v ∈ U \ D y, W v) + (∑ v ∈ D y, W v) = ∑ v ∈ U, W v :=
      sum_sdiff (h_sub y hy)
    have hH : (∑ v ∈ U \ D y, H v) + (∑ v ∈ D y, H v) = ∑ v ∈ U, H v :=
      sum_sdiff (h_sub y hy)
    have h_le := other y hy
    omega
  have h_sum (g : α → ℕ) : (∑ y ∈ Y, ∑ v ∈ D y, g v) = ∑ v ∈ U, g v := by
    rw [← sum_biUnion dis, cover]
  have h_all : Y.card * (∑ v ∈ U, W v) + (∑ v ∈ U, H v) ≤
      Y.card * (∑ v ∈ U, H v) + (∑ v ∈ U, W v) := by
    simpa [sum_add_distrib, sum_const, h_sum] using (sum_le_sum fun y hy => h_piece y hy)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Y.card = n + 1 := ⟨Y.card - 1, by omega⟩
  rw [hn] at many h_all
  simp only [Nat.add_mul, Nat.one_mul] at h_all
  by_contra h_not
  have h_lt : (∑ v ∈ U, H v) < ∑ v ∈ U, W v := Nat.lt_of_not_ge h_not
  have h_mul := mul_lt_mul_of_pos_left h_lt (show 0 < n by omega)
  omega

end WowCore.Weight

namespace WowCore.Weight

variable {α : Type} [DecidableEq α] (G : SimpleGraph α) (I : α → Finset α)

/-- Each end vertex has its own upper bound H on path order minus two.
The common offset m records how much of the path has already been used.
The estimate charges weight and distance against those individual bounds. -/
lemma terminal_sum (hc : G.Connected) [DecidableRel G.Adj] (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (x : α) (S U : Finset α) (H : α → ℕ) (m : ℕ)
    (hs : ∀ a ∈ S, G.Adj x a) (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hr : (∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b)) (hb : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ U) → n + m ≤ H (f (n-1)) + 2)) :
    (∑ v ∈ U, ((I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ U, H v := by
  classical
  induction U using Finset.strongInductionOn generalizing x S m with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ne
    · simp
    by_cases hw : (∀ T : Finset α, T ⊆ U → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → U ⊆ T)
    case neg =>
      push Not at hw
      obtain ⟨T,ts,tn,tc,nt⟩ := hw
      have part (V : Finset α) (lt : V ⊂ U)
          (cl : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
          (∑ v ∈ V, ((I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ V, H v := by
        have reach : (∀ T : Finset α, T ⊆ V → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ V, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
          intro A av an ac
          apply hr A (av.trans lt.1) an
          exact fun a ma b mb e => ac a ma b (cl a (av ma) b mb e) e
        have bound : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ V) → n + m ≤ H (f (n-1)) + 2) := by
          intro f n hn hf h0 h1 hU
          exact hb f n hn hf h0 h1 (fun i l r => lt.1 (hU i l r))
        refine le_trans (sum_le_sum ?_) (ih V lt x S m hs (fun v mv => hu v (lt.1 mv)) reach bound)
        intro v mv
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply card_le_card
        intro a ma
        obtain ⟨ai,m⟩ := mem_inter.mp ma
        refine mem_inter.mpr ⟨ai, ?_⟩
        exact (mem_union.mp m).elim
          (fun au => mem_union_left _ (cl v mv a au (hi.1 v a ai))) (mem_union_right _)
      have p := part T ⟨ts,nt⟩ tc
      have q := part (U \ T) (by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := tn
        exact fun s => (mem_sdiff.mp (s (ts mv))).2 mv) (by
          intro a ma b mb e
          exact mem_sdiff.mpr ⟨mb, fun bt => (mem_sdiff.mp ma).2
            (tc b bt a (mem_sdiff.mp ma).1 e.symm)⟩)
      rw [← sum_sdiff ts, ← sum_sdiff ts (f := H)]
      exact Nat.add_le_add q p
    let D (y : α) := U.filter (G.Adj y)
    let A := S.filter (fun y => (D y).Nonempty)
    let B := A.biUnion D
    have sub (y) : D y ⊆ U := filter_subset _ _
    have adj (y) (v) (mv : v ∈ D y) : G.Adj y v := (mem_filter.mp mv).2
    have act (y) (my : y ∈ A) : y ∈ S ∧ (D y).Nonempty := mem_filter.mp my
    have touch (v) (mv : v ∈ U) (y) (my : y ∈ S) (e : G.Adj y v) : v ∈ B := by
      have m : v ∈ D y := mem_filter.mpr ⟨mv,e⟩
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨my,v,m⟩,m⟩
    have an : A.Nonempty := by
      obtain ⟨y,my,v,mv,e⟩ := hr U (by exact Subset.rfl) ne (by tauto)
      exact ⟨y,mem_filter.mpr ⟨my,v,mem_filter.mpr ⟨mv,e⟩⟩⟩
    have dis : Set.PairwiseDisjoint (A : Set α) D := by
      intro y my z mz yz
      apply Finset.disjoint_left.mpr
      intro v vy vz
      exact yz (h (hu v (sub y vy)).2 (hs y (act y my).1) (adj y v vy).symm
        (hs z (act z mz).1) (adj z v vz).symm)
    have bu : B ⊆ U := by
      intro v m
      obtain ⟨y,_,mv⟩ := mem_biUnion.mp m
      exact sub y mv
    have step (y) (my : y ∈ A) :
        (∀ v ∈ D y, m+1 ≤ H v) ∧
        (∑ v ∈ U \ D y, ((I v ∩ U).card + (G.dist y v - 3) + (m+1))) ≤
          ∑ v ∈ U \ D y, H v := by
      obtain ⟨ys,dn⟩ := act y my
      have hy (v) (mv : v ∈ U \ D y) : ¬ G.Adj y v ∧ y ≠ v := by
        obtain ⟨vu,vd⟩ := mem_sdiff.mp mv
        exact ⟨fun e => vd (mem_filter.mpr ⟨vu,e⟩), fun e => (hu v vu).1 (e ▸ hs y ys)⟩
      have reach : (∀ T : Finset α, T ⊆ (U \ D y) → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ (U \ D y), G.Adj a b → b ∈ T) → ∃ a ∈ (D y), ∃ b ∈ T, G.Adj a b) := by
        intro T ts tn tc
        by_contra ng
        have ut : U ⊆ T := by
          apply hw T (ts.trans sdiff_subset) tn
          intro a ma b mb e
          by_cases bd : b ∈ D y
          · exact (ng ⟨b,bd,a,ma,e.symm⟩).elim
          exact tc a ma b (mem_sdiff.mpr ⟨mb,bd⟩) e
        obtain ⟨v,mv⟩ := dn
        exact (mem_sdiff.mp (ts (ut (sub y mv)))).2 mv
      have lt : U \ D y ⊂ U := by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := dn
        exact fun s => (mem_sdiff.mp (s (sub y mv))).2 mv
      obtain ⟨pos,bd⟩ := terminal_drop G hu hs ys (sub y) (adj y) hb
      have recBound := ih _ lt y (D y) (m+1) (adj y) hy reach bd
      rw [sdiff_union_of_subset (sub y)] at recBound
      exact ⟨pos,recBound⟩
    obtain ⟨z,mz⟩ := an
    let W (v : α) := (I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m
    let C := U.filter fun v => v ∉ B ∧ G.dist x v ≤ 3
    -- Deleting one group pays for all of C in the complement.
    have other (y : α) (my : y ∈ A) :
        (∑ v ∈ U \ D y, W v) + C.card ≤ ∑ v ∈ U \ D y, H v := by
      have subB : D y ⊆ B := fun v mv => mem_biUnion.mpr ⟨y,my,mv⟩
      have xy : G.Adj x y := hs y (act y my).1
      have out (v : α) (mv : v ∈ U \ D y) :
          W v + (if v ∈ C then 1 else 0) ≤ (I v ∩ U).card + (G.dist y v - 3) + (m+1) := by
        have vu := (mem_sdiff.mp mv).1
        have spl := splitWt I U S v
        have est := hc.dist_triangle (u := x) (v := y) (w := v)
        rw [dist_eq_one_iff_adj.mpr xy] at est
        unfold W
        by_cases vb : v ∈ B
        · obtain ⟨a,ma,va⟩ := mem_biUnion.mp vb
          have hh := hc.dist_triangle (u := x) (v := a) (w := v)
          rw [dist_eq_one_iff_adj.mpr (hs a (act a ma).1), dist_eq_one_iff_adj.mpr (adj a v va)] at hh
          have sm : (I v ∩ S).card ≤ 1 := by
            apply card_le_one.mpr
            intro i mi j mj
            obtain ⟨ii,is'⟩ := mem_inter.mp mi
            obtain ⟨ji,js⟩ := mem_inter.mp mj
            exact h (hu v vu).2 (hs i is') (hi.1 v i ii) (hs j js) (hi.1 v j ji)
          rw [if_neg (show v ∉ C from fun m => (mem_filter.mp m).2.1 vb)]
          omega
        have sm : (I v ∩ S).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_of_forall_notMem
          intro a ma
          obtain ⟨ai,as'⟩ := mem_inter.mp ma
          exact vb (touch v vu a as' (hi.1 v a ai).symm)
        split
        · rename_i m
          have := (mem_filter.mp m).2.2
          omega
        · omega
      have csub : C ⊆ U \ D y := by
        intro v mv
        obtain ⟨vu,vb,_⟩ := mem_filter.mp mv
        exact mem_sdiff.mpr ⟨vu,fun m => vb (subB m)⟩
      have sm := (sum_le_sum out).trans (step y my).2
      have eq : (U \ D y).filter (fun v => v ∈ C) = C := by
        ext v
        exact mem_filter.trans ⟨fun z => z.2, fun z => ⟨csub z,z⟩⟩
      rwa [sum_add_distrib, ← card_filter, eq] at sm
    change (∑ v ∈ U, W v) ≤ ∑ v ∈ U, H v
    by_cases full : B = U
    · by_cases many : 2 ≤ A.card
      · apply cover_sum U A D W H many dis full
        exact fun y my => le_trans (Nat.le_add_right _ _) (other y my)
      have one : A.card ≤ 1 := by omega
      have allD (v) (mv : v ∈ U) : v ∈ D z := by
        obtain ⟨y,my,vd⟩ := mem_biUnion.mp (show v ∈ B by rwa [full])
        have ey : y = z := Finset.card_le_one.mp one y my z mz
        rwa [← ey]
      apply sum_le_sum
      intro v mv
      have vz := adj z v (allD v mv)
      have xz : G.Adj x z := hs z (act z mz).1
      have degree : (I v ∩ (U ∪ S)).card ≤ 1 := by
        apply localOne G I h hi vz
        intro a ma va
        rcases mem_union.mp ma with aU|aS
        · exact Or.inr (adj z a (allD a aU))
        · exact Or.inl (h (hu v mv).2 (hs _ aS) va xz vz.symm)
      have short := hc.dist_triangle (u := x) (v := z) (w := v)
      rw [dist_eq_one_iff_adj.mpr xz, dist_eq_one_iff_adj.mpr vz] at short
      have lower := (step z mz).1 v (allD v mv)
      dsimp [W]
      omega
    -- When a vertex is not in a boundary group, the union is smaller.
    have reachedB : (∀ T : Finset α, T ⊆ B → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ B, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
      intro T ts tn _
      obtain ⟨v,mv⟩ := tn
      obtain ⟨y,my,vy⟩ := mem_biUnion.mp (ts mv)
      exact ⟨y,(act y my).1,v,mv,adj y v vy⟩
    have boundB : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ B) → n + m ≤ H (f (n-1)) + 2) := by
      intro f n hn hf h0 h1 hU
      exact hb f n hn hf h0 h1 fun i l r => bu (hU i l r)
    have totalB := ih B (lt_of_le_of_ne bu full) x S m hs (fun v mv => hu v (bu mv))
      reachedB boundB
    have good : ∃ y ∈ A, (∑ v ∈ D y,
        ((I v ∩ (B ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ D y, H v := by
      by_contra! ng
      have q := sum_lt_sum_of_nonempty (show A.Nonempty from ⟨z,mz⟩) ng
      rw [← sum_biUnion dis, ← sum_biUnion dis] at q
      exact (not_lt_of_ge totalB) q
    obtain ⟨y,my,goodY⟩ := good
    have xy : G.Adj x y := hs y (act y my).1
    have near (v) (mv : v ∈ D y) : G.dist x v ≤ 2 := by
      have hh := hc.dist_triangle (u := x) (v := y) (w := v)
      rwa [dist_eq_one_iff_adj.mpr xy, dist_eq_one_iff_adj.mpr (adj y v mv)] at hh
    have inside : (∑ v ∈ D y, W v) ≤ (∑ v ∈ D y, H v) + C.card := by
      have inc := incoming G I h hi (adj y) (show y ∉ C from
        fun m => (hu y (mem_filter.mp m).1).1 xy)
      refine le_trans ?_ (Nat.add_le_add goodY inc)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v mv
      unfold W
      rw [Nat.add_right_comm _ m ((I v ∩ C).card),
        Nat.add_right_comm _ (G.dist x v - 3) ((I v ∩ C).card)]
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      refine le_trans ?_ (splitWt I (B ∪ S) C v)
      apply card_le_card
      intro w mw
      obtain ⟨wi,ws⟩ := mem_inter.mp mw
      refine mem_inter.mpr ⟨wi, ?_⟩
      rcases mem_union.mp ws with wu|ws
      · by_cases wb : w ∈ B
        · exact mem_union_left _ (mem_union_left _ wb)
        refine mem_union_right _ (mem_filter.mpr ⟨wu,wb,?_⟩)
        have hh := hc.dist_triangle (u := x) (v := v) (w := w)
        rw [dist_eq_one_iff_adj.mpr (hi.1 v w wi)] at hh
        have := near v mv
        omega
      exact mem_union_left _ (mem_union_right _ ws)
    have rest := other y my
    rw [← sum_sdiff (sub y), ← sum_sdiff (sub y) (f := H)]
    omega

end WowCore.Weight

-- Removing U loses its internal weight and at most two units per crossing edge.
namespace WowCore

variable {α : Type} [DecidableEq α]

lemma cut_score (G : SimpleGraph α) [DecidableRel G.Adj] (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (U : Finset α) (hU : U ⊆ A) (ne : U.Nonempty) :
    k * U.card < ∑ v ∈ U, ((I v ∩ U).card + 2 * ((A \ U).filter (G.Adj v)).card) := by
  let W := A \ U
  have hW : W ⊆ A := sdiff_subset
  have h_disjoint : Disjoint U W := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvU hvW
    exact (mem_sdiff.mp hvW).2 hvU
  have h_union : U ∪ W = A := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hvU | hvW
      · exact hU hvU
      · exact hW hvW
    · intro hv
      by_cases hvU : v ∈ U
      · exact mem_union.mpr (Or.inl hvU)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hv, hvU⟩))
  have h_proper : W ⊂ A := by
    refine lt_of_le_of_ne hW ?_
    obtain ⟨v, hv⟩ := ne
    intro he
    have hvW : v ∈ W := by rw [he]; exact hU hv
    exact (mem_sdiff.mp hvW).2 hv
  have h_card : A.card = U.card + W.card := by
    rw [← h_union, card_union_of_disjoint h_disjoint]
  have h_sum (g : α → ℕ) : (∑ v ∈ A, g v) = (∑ v ∈ U, g v) + ∑ v ∈ W, g v := by
    rw [← h_union, sum_union h_disjoint]
  have h_partition (v : α) : (I v ∩ A).card = (I v ∩ U).card + (I v ∩ W).card := by
    have h_parts : (I v ∩ U) ∪ (I v ∩ W) = I v ∩ A := by
      rw [← h_union]
      ext x
      simp only [mem_inter, mem_union]
      tauto
    have h_separate : Disjoint (I v ∩ U) (I v ∩ W) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxU hxW
      exact Finset.disjoint_left.mp h_disjoint (mem_inter.mp hxU).2 (mem_inter.mp hxW).2
    rw [← h_parts, card_union_of_disjoint h_separate]
  have h_edges (X : Finset α) (v : α) :
      (I v ∩ X).card ≤ (X.filter (G.Adj v)).card := by
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨(mem_inter.mp hw).2, hI.1 v w (mem_inter.mp hw).1⟩
  have h_symm : (∑ v ∈ W, (U.filter (G.Adj v)).card) =
      ∑ v ∈ U, (W.filter (G.Adj v)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    exact if_congr (show G.Adj w v ↔ G.Adj v w from ⟨Adj.symm, Adj.symm⟩) rfl rfl
  have h_out : (∑ v ∈ U, (I v ∩ W).card) ≤ ∑ v ∈ U, (W.filter (G.Adj v)).card :=
    sum_le_sum fun v _ => h_edges W v
  have h_in : (∑ v ∈ W, (I v ∩ U).card) ≤ ∑ v ∈ U, (W.filter (G.Adj v)).card := by
    rw [← h_symm]
    exact sum_le_sum fun v _ => h_edges U v
  have h_rest := hmin W h_proper
  rw [h_card, Nat.mul_add, h_sum] at dense
  simp only [h_partition, sum_add_distrib] at dense
  change k * U.card < ∑ v ∈ U, ((I v ∩ U).card + 2 * (W.filter (G.Adj v)).card)
  rw [sum_add_distrib, ← mul_sum]
  omega

lemma degree_lower (G : SimpleGraph α) [DecidableRel G.Adj] (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (v : α) (hv : v ∈ A) : k < 2 * (A.filter (G.Adj v)).card := by
  have h_cut := cut_score G I hI k A dense hmin {v} (singleton_subset_iff.mpr hv) ⟨v, by simp⟩
  rw [card_singleton, Nat.mul_one, sum_singleton] at h_cut
  have h_self : I v ∩ {v} = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxI, hxv⟩ := mem_inter.mp hx
      have he : x = v := mem_singleton.mp hxv
      subst x
      exact (G.irrefl (hI.1 v v hxI)).elim
    · intro hx
      simp at hx
  rw [h_self, card_empty, zero_add] at h_cut
  have h_subset : (A \ {v}).filter (G.Adj v) ⊆ A.filter (G.Adj v) := by
    intro x hx
    obtain ⟨hxA, h_adj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp hxA).1, h_adj⟩
  exact h_cut.trans_le (Nat.mul_le_mul_left 2 (card_le_card h_subset))

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma away_component (G : SimpleGraph α) {A : Finset α} {f : ℕ → α} {L : ℕ} {u s : α}
    (mu : u ∈ A) (had : G.Adj s u)
    (hu : ∀ i, i ≤ L → ¬ G.Adj u (f i) ∧ u ≠ f i) :
    ∃ U : Finset α, U ⊆ A ∧ U.Nonempty ∧
      (∀ v ∈ U, ∀ i, i ≤ L → ¬ G.Adj v (f i) ∧ v ≠ f i) ∧
      (∀ v ∈ U, ∀ w ∈ A \ U, G.Adj v w → ∃ i, i ≤ L ∧ G.Adj w (f i)) ∧
      (∀ T : Finset α, T ⊆ U → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ ({s} : Finset α), ∃ b ∈ T, G.Adj a b) := by
  classical
  let R := (univ : Finset α).filter fun v =>
    v ∈ A ∧ ∀ i, i ≤ L → ¬ G.Adj v (f i) ∧ v ≠ f i
  have memR (v : α) : v ∈ R ↔ v ∈ A ∧ ∀ i, i ≤ L → ¬ G.Adj v (f i) ∧ v ≠ f i := by
    simp [R]
  let candidates := R.powerset.filter fun S =>
    u ∈ S ∧ ∀ a ∈ S, ∀ b ∈ R, G.Adj a b → b ∈ S
  have memC (S : Finset α) : S ∈ candidates ↔
      S ⊆ R ∧ u ∈ S ∧ ∀ a ∈ S, ∀ b ∈ R, G.Adj a b → b ∈ S := by
    simp [candidates]
  have hr : R ∈ candidates :=
    (memC R).2 ⟨Subset.rfl, (memR u).2 ⟨mu, hu⟩, fun _ _ _ hb _ => hb⟩
  obtain ⟨U, hUC, hUmin⟩ := Finset.exists_min_image candidates Finset.card ⟨R, hr⟩
  obtain ⟨hUR, huU, hUclosed⟩ := (memC U).1 hUC
  refine ⟨U, fun _ hv => ((memR _).1 (hUR hv)).1, ⟨u, huU⟩,
    fun v hv => ((memR v).1 (hUR hv)).2, ?_, ?_⟩
  · intro v hv w hw hvw
    obtain ⟨hwA, hnU⟩ := Finset.mem_sdiff.mp hw
    by_contra hn
    have hwR : w ∈ R := by
      apply (memR w).2
      refine ⟨hwA, fun i hi => ⟨fun h => hn ⟨i, hi, h⟩, ?_⟩⟩
      intro he
      exact (((memR v).1 (hUR hv)).2 i hi).1 (by simpa only [he] using hvw)
    exact hnU (hUclosed v hv w hwR hvw)
  · intro T hTU hT hTclosed
    have huT : u ∈ T := by
      by_contra hnuT
      have hcompetitor : U \ T ∈ candidates := by
        apply (memC _).2
        refine ⟨fun _ ha => hUR (Finset.mem_sdiff.mp ha).1,
          Finset.mem_sdiff.mpr ⟨huU, hnuT⟩, ?_⟩
        intro a ha b hb hab
        obtain ⟨haU, hnaT⟩ := Finset.mem_sdiff.mp ha
        have hbU := hUclosed a haU b hb hab
        exact Finset.mem_sdiff.mpr ⟨hbU, fun hbT => hnaT (hTclosed b hbT a haU hab.symm)⟩
      have hproper : U \ T ⊂ U := by
        refine lt_of_le_not_ge Finset.sdiff_subset ?_
        intro h
        obtain ⟨b, hb⟩ := hT
        exact (Finset.mem_sdiff.mp (h (hTU hb))).2 hb
      exact (not_lt_of_ge (hUmin _ hcompetitor)) (Finset.card_lt_card hproper)
    exact ⟨s, Finset.mem_singleton_self s, u, huT, had⟩

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma prefix_bound (G : SimpleGraph α)
    {f : ℕ → α} {L : ℕ} (ha : ∀ i, i < L → G.Adj (f i) (f (i+1)))
    (hf : ∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    {s : α} (hsx : G.Adj (f 0) s)
    (hs : ∀ i, 1 ≤ i → i ≤ L → ¬ G.Adj s (f i) ∧ s ≠ f i)
    {U : Finset α} (hu : ∀ v ∈ U, ∀ i, i ≤ L → ¬ G.Adj v (f i) ∧ v ≠ f i) :
    L + 2 ≤ G.path ∧
    (∀ (g : ℕ → α) (n : ℕ), 2 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (g i) (g (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j) →
      g 0 = (f 0) → g 1 ∈ ({s} : Finset α) → (∀ i, 2 ≤ i → i < n → g i ∈ U) → n ≤ (G.path - L - 2) + 2) := by

  have extend (g : ℕ → α) (n : ℕ) (hn : 2 ≤ n)
      (hga : ∀ i, i + 1 < n → G.Adj (g i) (g (i+1)))
      (hgf : ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j)
      (g0 : g 0 = f 0) (g1 : g 1 = s)
      (hgu : ∀ i, 2 ≤ i → i < n → g i ∈ U) : L + n ≤ G.path := by
    let rev : ℕ → α := fun i => f (L-i)
    have between (i j : ℕ) (hi : i < L+1) (hj : 1 ≤ j) (hjn : j ≤ n-1) :
        ((i+1 < L+1 ∨ 1 < j) → ¬ G.Adj (rev i) (g j)) ∧ rev i ≠ g j := by
      by_cases hj' : j = 1
      · subst j
        change ((i+1 < L+1 ∨ 1 < 1) → ¬ G.Adj (f (L-i)) (g 1)) ∧ f (L-i) ≠ g 1
        rw [g1]
        constructor
        · intro h hij
          exact (hs (L-i) (by omega) (by omega)).1 hij.symm
        · by_cases hil : i < L
          · exact (hs (L-i) (by omega) (by omega)).2.symm
          · rw [show L-i = 0 by omega]
            exact G.ne_of_adj hsx
      · have hu' := hu (g j) (hgu j (by omega) (by omega)) (L-i) (by omega)
        exact ⟨fun _ h => hu'.1 h.symm, hu'.2.symm⟩
    rw [show L+n = (L+1) + (n-1+1-1) by omega]
    refine glue G rev (L+1) (by omega) g 1 (n-1) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      change G.Adj (f (L-i)) (f (L-(i+1)))
      rw [show L-i = L-(i+1)+1 by omega]
      exact (ha (L-(i+1)) (by omega)).symm
    · intro i j hj hij
      have hf' := hf (L-j) (L-i) (by omega) (by omega)
      exact ⟨fun h => hf'.1 h.symm, hf'.2.symm⟩
    · intro j _ hj
      exact hga j (by omega)
    · intro i j _ hj hij
      exact hgf i j (by omega) hij
    · change G.Adj (f (L-(L+1-1))) (g 1)
      rw [show L-(L+1-1) = 0 by omega, ← g0]
      exact hga 0 (by omega)
    · intro i j hi hj hjn hij
      exact (between i j hi hj hjn).1 hij
    · intro i j hi hj hjn
      exact (between i j hi hj hjn).2
  have base : L+2 ≤ G.path := by
    let g : ℕ → α := fun i => if i = 0 then f 0 else s
    refine extend g 2 (by omega) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have he : i = 0 := by omega
      subst i
      simpa [g] using hsx
    · intro i j hj hij
      omega
    · simp [g]
    · simp [g]
    · intro i hi hi'
      omega
  refine ⟨base, ?_⟩
  intro g n hn hag g0 g1 hgu
  have hbound := extend g n hn hag.1 hag.2 g0 (Finset.mem_singleton.mp g1) hgu
  omega

end WowCore

namespace WowCore

variable {α : Type}

lemma turn_subpath_dist (G : SimpleGraph α) (hc : G.Connected) (s : α)
    (q : ℕ → α) (D : ℕ)
    (qd : ∀ i, i ≤ D → G.dist s (q i) = i)
    (qa : ∀ i, i < D → G.Adj (q i) (q (i+1)))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ D) :
    G.dist (q i) (q j) = j-i := by
  have hchain := dist_chain_le G hc q D qa i (j-i) (by omega)
  rw [show i + (j-i) = j by omega] at hchain
  have htri := hc.dist_triangle (u := s) (v := q i) (w := q j)
  rw [qd i (by omega), qd j hj] at htri
  omega

lemma turn_far (G : SimpleGraph α) {v w : α} (hd : 2 ≤ G.dist v w) :
    ¬ G.Adj v w ∧ v ≠ w := by
  constructor
  · intro hvw
    rw [dist_eq_one_iff_adj.mpr hvw] at hd
    omega
  · rintro rfl
    rw [dist_self] at hd
    omega

variable [Fintype α]

lemma turn_radius_witness (G : SimpleGraph α) (hc : G.Connected) (p : α) :
    ∃ y, G.radius.toNat ≤ G.dist p y := by
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite p
  refine ⟨y, ?_⟩
  have hr : G.radius ≤ G.eccent p := G.radius_le_eccent
  rw [← hy, ← (hc p y).coe_dist_eq_edist] at hr
  simpa using ENat.toNat_le_toNat hr (ENat.natCast_ne_top (G.dist p y))

end WowCore

-- Choose a long induced path from one end of a diameter. Keep the strict distance bound near the turn.
namespace WowCore

variable {α : Type}

lemma best_assemble (G : SimpleGraph α) (hc : G.Connected)
    (a b y : α) (u t : ℕ → α) (h C : ℕ)
    (hstart : u 0 = a ∨ u 0 = b) (hh : 10 ≤ h)
    (hlen : G.radius.toNat + 10 ≤ h+C)
    (ud : ∀ i j, i ≤ j → j ≤ h → G.dist (u i) (u j) = j-i)
    (ta : ∀ k, k < C → G.Adj (t k) (t (k+1)))
    (ty : ∀ k, k ≤ C → G.dist (t k) y = C-k)
    (meet : u h = t 0)
    (cross : ∀ i k, i ≤ h → 0 < k → k ≤ C → k ≤ G.dist (u i) (t k))
    (outer : ∀ i, i < h → 0 < C → ¬ G.Adj (u i) (t 1))
    (clear : ∀ i, i ≤ h → i + h + 1 < 20 → C < G.dist (u i) y) :
    ∃ (f : ℕ → α) (h L : ℕ), (f 0 = a ∨ f 0 = b) ∧ 10 ≤ h ∧ G.radius.toNat + 10 ≤ L ∧ h ≤ L ∧
      (∀ i, i < L → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
      (∀ i, i ≤ h → G.dist (f 0) (f i) = i) ∧
      (∀ i j, h ≤ i → i ≤ j → j ≤ L → j ≤ i + G.dist (f i) (f j)) ∧
      (∀ i j, i ≤ h → h ≤ j → j ≤ L → j ≤ h + G.dist (f i) (f j)) ∧
      (∀ i j, i ≤ h → h ≤ j → j ≤ L → i + h + 1 < 20 → j+1 ≤ h + G.dist (f i) (f j)) := by
  let f : ℕ → α := fun i => if i ≤ h then u i else t (i-h)
  have hu (i : ℕ) (hi : i ≤ h) : f i = u i := if_pos hi
  have ht (i : ℕ) (hi : h ≤ i) : f i = t (i-h) := by
    by_cases hi' : i ≤ h
    · have he : i = h := by omega
      subst i
      simpa only [hu h (Nat.le_refl h), Nat.sub_self] using meet
    · exact if_neg hi'
  have td (i j : ℕ) (hij : i ≤ j) (hj : j ≤ C) : j-i ≤ G.dist (t i) (t j) := by
    have htri := hc.dist_triangle (u := t i) (v := t j) (w := y)
    rw [ty i (by omega), ty j hj] at htri
    omega
  refine ⟨f, h, h+C, ?_, hh, hlen, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hu 0 (Nat.zero_le h)] using hstart
  · intro i hi
    by_cases hi' : i < h
    · rw [hu i (by omega), hu (i+1) (by omega), ← dist_eq_one_iff_adj, ud i (i+1) (by omega) (by omega)]
      omega
    · rw [ht i (by omega), ht (i+1) (by omega), show i+1-h = i-h+1 by omega]
      exact ta (i-h) (by omega)
  · intro i j hj hij
    by_cases hj' : j ≤ h
    · rw [hu i (by omega), hu j hj']
      apply turn_far G
      rw [ud i j (by omega) hj']
      omega
    · by_cases hi : h ≤ i
      · rw [ht i hi, ht j (by omega)]
        have hd := td (i-h) (j-h) (by omega) (by omega)
        exact turn_far G (by omega)
      · rw [hu i (by omega), ht j (by omega)]
        have hd := cross i (j-h) (by omega) (by omega) (by omega)
        by_cases he : j = h+1
        · rw [show j-h = 1 by omega] at hd ⊢
          refine ⟨outer i (by omega) (by omega), ?_⟩
          intro heq
          rw [heq, dist_self] at hd
          omega
        · exact turn_far G (by omega)
  · intro i hi
    rw [hu 0 (Nat.zero_le h), hu i hi, ud 0 i (Nat.zero_le i) hi, Nat.sub_zero]
  · intro i j hh' hij hj
    rw [ht i hh', ht j (by omega)]
    have hd := td (i-h) (j-h) (by omega) (by omega)
    omega
  · intro i j hi hh' hj
    by_cases hj' : j = h
    · omega
    · rw [hu i hi, ht j hh']
      have hd := cross i (j-h) hi (by omega) (by omega)
      omega
  · intro i j hi hij hj hs
    rw [hu i hi, ht j hij]
    have htri := hc.dist_triangle (u := u i) (v := t (j-h)) (w := y)
    rw [ty (j-h) (by omega)] at htri
    have hclear := clear i hi hs
    omega

variable [Fintype α] [DecidableEq α]

lemma best_turn (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (a b : α) (hab : 20 ≤ G.dist a b) :
    ∃ (f : ℕ → α) (h L : ℕ), (f 0 = a ∨ f 0 = b) ∧ 10 ≤ h ∧ G.radius.toNat + 10 ≤ L ∧ h ≤ L ∧
      (∀ i, i < L → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
      (∀ i, i ≤ h → G.dist (f 0) (f i) = i) ∧
      (∀ i j, h ≤ i → i ≤ j → j ≤ L → j ≤ i + G.dist (f i) (f j)) ∧
      (∀ i j, i ≤ h → h ≤ j → j ≤ L → j ≤ h + G.dist (f i) (f j)) ∧
      (∀ i j, i ≤ h → h ≤ j → j ≤ L → i + h + 1 < 20 → j+1 ≤ h + G.dist (f i) (f j)) := by
  classical
  let D := G.dist a b
  let m := D / 2
  have hm : 10 ≤ m := by omega
  have hmD : m ≤ D := by omega
  obtain ⟨q, q0, qD, qd, -, qa⟩ := exists_geodesic2 G hc a b
  have qdist (i j : ℕ) (hij : i ≤ j) (hjD : j ≤ D) :
      G.dist (q i) (q j) = j-i :=
    turn_subpath_dist G hc a q D qd qa i j hij hjD
  obtain ⟨y, hyr⟩ := turn_radius_witness G hc (q m)

  -- Of the nearest points, choose one farthest from at least one endpoint.
  let P : ℕ → Prop := fun n => ∃ k, k ≤ D ∧ G.dist (q k) y = n
  have hex : ∃ n, P n := ⟨G.dist (q 0) y, 0, Nat.zero_le D, rfl⟩
  let C := Nat.find hex
  have hfound : P C := Nat.find_spec hex
  obtain ⟨c₀, hc₀D, hc₀y⟩ := hfound
  let S : Finset ℕ := (Finset.range (D+1)).filter (fun l => G.dist (q l) y = C)
  have inCandidates (l : ℕ) : l ∈ S ↔ l ≤ D ∧ G.dist (q l) y = C := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hS : S.Nonempty := ⟨c₀, (inCandidates c₀).mpr ⟨hc₀D, hc₀y⟩⟩
  obtain ⟨c, hc', hbest⟩ := Finset.exists_max_image S (fun l => max l (D-l)) hS
  obtain ⟨hcD, hcy⟩ := (inCandidates c).mp hc'
  have hmin (k : ℕ) (hk : k ≤ D) : C ≤ G.dist (q k) y :=
    Nat.find_min' hex ⟨k, hk, rfl⟩
  obtain ⟨t, t0, -, -, ty, ta⟩ := exists_geodesic2 G hc (q c) y
  rw [hcy] at ty ta
  have hcross (i k : ℕ) (hi : i ≤ D) (hk : k ≤ C) : k ≤ G.dist (q i) (t k) := by
    have htri := hc.dist_triangle (u := q i) (v := t k) (w := y)
    rw [ty k hk] at htri
    have hl := hmin i hi
    omega

  -- Only the successor of the joining point can touch the main geodesic.
  let contact : ℕ → Prop := fun k => k ≤ D ∧
    ((C = 0 ∧ q k = y) ∨ (0 < C ∧ G.Adj (t 1) (q k)))
  have cc : contact c := by
    refine ⟨hcD, ?_⟩
    by_cases hC : C = 0
    · exact Or.inl ⟨hC, hc.dist_eq_zero_iff.mp (hcy.trans hC)⟩
    · exact Or.inr ⟨by omega, by simpa only [t0] using (ta 0 (by omega)).symm⟩
  have exLo : ∃ k, contact k := ⟨c, cc⟩
  let i := Nat.find exLo
  have ci : contact i := Nat.find_spec exLo
  have hLo (k : ℕ) (hk : contact k) : i ≤ k := Nat.find_min' exLo hk
  have exRev : ∃ k, contact (D-k) := ⟨D-c, by
    rwa [show D-(D-c) = c by omega]⟩
  let j := D - Nat.find exRev
  have cj : contact j := Nat.find_spec exRev
  have hHi (k : ℕ) (hk : contact k) : k ≤ j := by
    have hkD : k ≤ D := hk.1
    have hs : contact (D-(D-k)) := by rwa [show D-(D-k) = k by omega]
    have hle := Nat.find_min' exRev hs
    omega
  have hiD : i ≤ D := ci.1
  have hjD : j ≤ D := cj.1
  have hij : i ≤ j := hLo j cj
  have contact_dist (k : ℕ) (hk : contact k) : G.dist (q k) y = C := by
    rcases hk with ⟨hkD, ⟨hC, he⟩ | ⟨hC, ha⟩⟩
    · rw [hC, he, dist_self]
    · have htri := hc.dist_triangle (u := q k) (v := t 1) (w := y)
      rw [dist_eq_one_iff_adj.mpr ha.symm, ty 1 (by omega)] at htri
      exact le_antisymm (by omega) (hmin k hkD)
  have contact_adj (k : ℕ) (hk : contact k) (hC : 0 < C) :
      G.Adj (t 1) (q k) := by
    rcases hk.2 with ⟨hz, -⟩ | ⟨-, ha⟩
    · omega
    · exact ha
  have span : j ≤ i+1 := by
    by_contra! hgap
    have hfar := turn_far G (show 2 ≤ G.dist (q i) (q j) by
      rw [qdist i j hij hjD]
      omega)
    by_cases hC : C = 0
    · have hiy := hc.dist_eq_zero_iff.mp ((contact_dist i ci).trans hC)
      have hjy := hc.dist_eq_zero_iff.mp ((contact_dist j cj).trans hC)
      exact hfar.2 (hiy.trans hjy.symm)
    · have ai := contact_adj i ci (by omega)
      have aj := contact_adj j cj (by omega)
      have htri := hc.dist_triangle (u := q i) (v := t 1) (w := q j)
      rw [qdist i j hij hjD, dist_eq_one_iff_adj.mpr ai.symm,
        dist_eq_one_iff_adj.mpr aj] at htri
      have hji : i+1+1 = j := by omega
      have hjadj : G.Adj (q j) (q (i+1)) := by
        rw [← hji]
        exact (qa (i+1) (by omega)).symm
      have he := thin hfar.2 (qa i (by omega)) hjadj ai.symm aj.symm
      have hd := hcross (i+1) 1 (by omega) (by omega)
      rw [he, dist_self] at hd
      omega

  -- The farther endpoint is reached from the outermost contact on its side.
  let h := max i (D-j)
  have hleft : i ≤ h := le_max_left _ _
  have hright : D-j ≤ h := le_max_right _ _
  have hhD : h ≤ D := max_le hiD (Nat.sub_le _ _)
  have hhm : m ≤ h := by omega
  have hlen : G.radius.toNat + 10 ≤ h+C := by
    by_cases him : m ≤ i
    · have htri := hc.dist_triangle (u := q m) (v := q i) (w := y)
      rw [qdist m i him hiD, contact_dist i ci] at htri
      omega
    · have hjm : j ≤ m := by omega
      have htri := hc.dist_triangle (u := q m) (v := q j) (w := y)
      rw [dist_comm (u := q m) (v := q j), qdist j m hjm hmD, contact_dist j cj] at htri
      omega
  have hbestBound : max c (D-c) ≤ h+1 := by
    have hic := hLo c cc
    have hcj := hHi c cc
    exact max_le (by omega) (by omega)
  let index : ℕ → ℕ := fun l => if D-j ≤ i then l else D-l
  let u : ℕ → α := fun l => q (index l)
  let t' : ℕ → α := fun k => if k = 0 then u h else t k
  have hindex (l : ℕ) (hl : l ≤ h) : index l ≤ D := by
    by_cases hor : D-j ≤ i
    · simpa only [index, if_pos hor] using (show l ≤ D by omega)
    · simpa only [index, if_neg hor] using Nat.sub_le D l
  have hcontact : contact (index h) := by
    by_cases hor : D-j ≤ i
    · have he : h = i := max_eq_left hor
      simpa only [index, if_pos hor, he] using ci
    · have he : h = D-j := max_eq_right (by omega)
      have hrev : D-h = j := by omega
      simpa only [index, if_neg hor, hrev] using cj
  have ht' (k : ℕ) (hk : 0 < k) : t' k = t k := if_neg (by omega)
  refine best_assemble G hc a b y u t' h C ?_ (by omega) hlen ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases hor : D-j ≤ i
    · exact Or.inl (by simpa only [u, index, if_pos hor] using q0)
    · exact Or.inr (by simpa only [u, index, if_neg hor, Nat.sub_zero] using qD)
  · intro l k hlk hk
    by_cases hor : D-j ≤ i
    · simpa only [u, index, if_pos hor] using qdist l k hlk (by omega)
    · simp only [u, index, if_neg hor]
      rw [dist_comm (u := q (D-l)) (v := q (D-k)), qdist (D-k) (D-l) (by omega) (by omega)]
      omega
  · intro k hk
    rw [ht' (k+1) (by omega)]
    by_cases hk' : k = 0
    · subst k
      simp only [t', if_pos rfl, Nat.zero_add]
      exact (contact_adj _ hcontact (by omega)).symm
    · rw [ht' k (by omega)]
      exact ta k hk
  · intro k hk
    by_cases hk' : k = 0
    · subst k
      simpa only [t', if_pos rfl, Nat.sub_zero, u] using contact_dist _ hcontact
    · rw [ht' k (by omega)]
      exact ty k hk
  · exact (if_pos rfl).symm
  · intro l k hl hk hkC
    rw [ht' k hk]
    exact hcross (index l) k (hindex l hl) hkC
  · intro l hl hC hadj
    rw [ht' 1 (by omega)] at hadj
    have hlc : contact (index l) := ⟨hindex l (by omega), Or.inr ⟨hC, hadj.symm⟩⟩
    by_cases hor : D-j ≤ i
    · have he : h = i := max_eq_left hor
      have hb := hLo _ hlc
      simp only [index, if_pos hor] at hb
      omega
    · have he : h = D-j := max_eq_right (by omega)
      have hb := hHi _ hlc
      simp only [index, if_neg hor] at hb
      omega
  · intro l hl hs
    change C < G.dist (q (index l)) y
    have hiD' := hindex l hl
    by_contra! hs'
    have he : G.dist (q (index l)) y = C := le_antisymm hs' (hmin _ hiD')
    have hbound := (hbest _ ((inCandidates _).mpr ⟨hiD', he⟩)).trans hbestBound
    by_cases hor : D-j ≤ i
    · have hd := (le_max_right (index l) (D-index l)).trans hbound
      simp only [index, if_pos hor] at hd
      omega
    · have hd := (le_max_left (index l) (D-index l)).trans hbound
      simp only [index, if_neg hor] at hd
      omega

end WowCore

namespace WowCore

variable {α : Type}

lemma extend_two [Fintype α] [DecidableEq α] (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    {f : ℕ → α} {h L : ℕ} (hh : 7 ≤ h) (hl : h ≤ L)
    (ha : ∀ i, i < L → G.Adj (f i) (f (i+1)))
    (hf : ∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (hd : ∀ i, i ≤ h → G.dist (f 0) (f i) = i)
    (hc2 : ∀ i j, i ≤ h → h ≤ j → j ≤ L → j ≤ h + G.dist (f i) (f j))
    [DecidableRel G.Adj] (A : Finset α) (hx : f 0 ∈ A)
    (δ : ∀ x ∈ A, 5 ≤ (A.filter (G.Adj x)).card) :
    ∃ s ∈ A, ∃ u ∈ A, G.Adj (f 0) s ∧ G.Adj s u ∧
      (∀ i, 1 ≤ i → i ≤ L → ¬ G.Adj s (f i) ∧ s ≠ f i) ∧
      (∀ i, i ≤ L → ¬ G.Adj u (f i) ∧ u ≠ f i) := by
  have pick (x : α) (hxA : x ∈ A) (g : ℕ → α) (k : ℕ) (hk : k < 5)
      (hne : ∀ i, i < k → x ≠ g i) :
      ∃ y ∈ A, G.Adj x y ∧ ∀ i, i < k → ¬ G.Adj y (g i) := by
    let N := A.filter (G.Adj x)
    let bad (n : ℕ) := N.filter fun y => ∃ i ∈ range n, G.Adj y (g i)
    have bound (n : ℕ) : n ≤ k → (bad n).card ≤ n := by
      induction n with
      | zero => simp [bad]
      | succ n ih =>
        intro hn
        let C := N.filter fun y => G.Adj y (g n)
        have hC : C.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a hCa b hCb
          obtain ⟨haN, hag⟩ := Finset.mem_filter.mp hCa
          obtain ⟨hbN, hbg⟩ := Finset.mem_filter.mp hCb
          exact thin (hne n (by omega)) (Finset.mem_filter.mp haN).2 hag.symm
            (Finset.mem_filter.mp hbN).2 hbg.symm
        have hsub : bad (n + 1) ⊆ bad n ∪ C := by
          intro a ha'
          obtain ⟨haN, i, hi, hia⟩ := Finset.mem_filter.mp ha'
          rw [Finset.mem_range] at hi
          by_cases he : i = n
          · subst i
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haN, hia⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨haN, i, Finset.mem_range.mpr (by omega), hia⟩)
        have hcard := Finset.card_le_card hsub
        have hUnion := Finset.card_union_le (bad n) C
        have hprev := ih (by omega)
        omega
    have hcard : (bad k).card < N.card := by
      have hN : 5 ≤ N.card := δ x hxA
      have hbad := bound k (le_refl k)
      omega
    obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨hyA, hxy⟩ := Finset.mem_filter.mp hy
    refine ⟨y, hyA, hxy, ?_⟩
    intro i hi hyi
    exact hy' (Finset.mem_filter.mpr ⟨hy, i, Finset.mem_range.mpr hi, hyi⟩)
  have hfar (i : ℕ) (hi : h < i) (hiL : i ≤ L) : 4 ≤ G.dist (f 0) (f i) := by
    have htrail := dist_chain_le G hc f L ha h (i - h) (by omega)
    rw [show h + (i - h) = i by omega] at htrail
    have htriangle := hc.dist_triangle (u := f 0) (v := f i) (w := f h)
    rw [hd h (le_refl h), G.dist_comm (u := f i) (v := f h)] at htriangle
    have hshort := hc2 0 i (Nat.zero_le h) (by omega) hiL
    omega
  have avoid_far {v : α} {d i : ℕ} (hv : G.dist (f 0) v ≤ d)
      (hd2 : d ≤ 2) (hi : d + 2 ≤ i) (hiL : i ≤ L) : ¬ G.Adj v (f i) ∧ v ≠ f i := by
    have hdist : d + 2 ≤ G.dist (f 0) (f i) := by
      by_cases hih : i ≤ h
      · simpa only [hd i hih] using hi
      · have := hfar i (by omega) hiL
        omega
    constructor
    · intro hadj
      have hstep := dist_le_of_adj G hc (v := f 0) hadj
      omega
    · intro he
      rw [← he] at hdist
      omega
  have ha01 : G.Adj (f 0) (f 1) := ha 0 (by omega)
  have ha12 : G.Adj (f 1) (f 2) := ha 1 (by omega)
  have hsmall (i : ℕ) (hi : i < 2) : f 0 ≠ f (i + 1) := by
    by_cases hi0 : i = 0
    · subst i
      exact G.ne_of_adj ha01
    · exact (hf 0 (i + 1) (by omega) (by omega)).2
  obtain ⟨s, hsA, hs0, hsavoid⟩ := pick (f 0) hx (fun i => f (i + 1)) 2 (by decide) hsmall
  have hsd : G.dist (f 0) s ≤ 1 := le_of_eq (dist_eq_one_iff_adj.mpr hs0)
  have hsp (i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L) : ¬ G.Adj s (f i) ∧ s ≠ f i := by
    have hs1 : ¬ G.Adj s (f 1) := hsavoid 0 (by decide)
    have hs2 : ¬ G.Adj s (f 2) := hsavoid 1 (by decide)
    by_cases hi1 : i = 1
    · subst i
      exact ⟨hs1, fun he => hs2 (by simpa only [he] using ha12)⟩
    by_cases hi2 : i = 2
    · subst i
      exact ⟨hs2, fun he => hs1 (by simpa only [he] using ha12.symm)⟩
    exact avoid_far hsd (by decide) (by omega) hiL
  have hsv (i : ℕ) (hi : i < 4) : s ≠ f i := by
    by_cases hi0 : i = 0
    · subst i
      exact (G.ne_of_adj hs0).symm
    · exact (hsp i (by omega) (by omega)).2
  obtain ⟨u, huA, hsu, huavoid⟩ := pick s hsA f 4 (by decide) hsv
  have hud : G.dist (f 0) u ≤ 2 := by
    have := dist_le_of_adj G hc (v := f 0) hsu
    omega
  refine ⟨s, hsA, u, huA, hs0, hsu, hsp, ?_⟩
  intro i hiL
  by_cases hi : i < 4
  · refine ⟨huavoid i hi, ?_⟩
    intro he
    by_cases hi0 : i = 0
    · subst i
      exact huavoid 1 (by decide) (by simpa only [he] using ha01)
    · have hp := ha (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, ← he] at hp
      exact huavoid (i - 1) (by omega) hp.symm
  · exact avoid_far hud (by decide) (by omega) hiL

end WowCore

-- Bound the cost of the neighbors excluded by a path. A straight path saves two units.
namespace WowCore

variable {α : Type} [DecidableEq α]

lemma best_loss (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    {f : ℕ → α} {h L : ℕ} (hh : 10 ≤ h) (_hl : h ≤ L)
    (ha : ∀ i, i < L → G.Adj (f i) (f (i+1)))
    (_hf : ∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (hd : ∀ i, i ≤ h → G.dist (f 0) (f i) = i)
    (hc1 : ∀ i j, h ≤ i → i ≤ j → j ≤ L → j ≤ i + G.dist (f i) (f j))
    (hc2 : ∀ i j, i ≤ h → h ≤ j → j ≤ L → j ≤ h + G.dist (f i) (f j))
    (strict : ∀ i j, i ≤ h → h ≤ j → j ≤ L → i + h + 1 < 20 → j+1 ≤ h + G.dist (f i) (f j))
    (v : α) (hv : ∀ i, i ≤ L → ¬ G.Adj v (f i) ∧ v ≠ f i)
    (B : Finset α) (hb : ∀ w ∈ B, G.Adj v w ∧ ∃ i, i ≤ L ∧ G.Adj w (f i)) :
    2 * B.card ≤ (if h = L then 10 else 12) + (G.dist (f 0) v - 3) := by
  classical
  have hex (w : α) : ∃ j : ℕ, w ∈ B → j ≤ L ∧ G.Adj w (f j) := by
    by_cases hw : w ∈ B
    · obtain ⟨j, hj, h_adj⟩ := (hb w hw).2
      exact ⟨j, fun _ => ⟨hj, h_adj⟩⟩
    · exact ⟨0, fun hw' => (hw hw').elim⟩
  choose i hi using hex
  have h_inj : Set.InjOn i (↑B : Set α) := by
    intro x hx y hy he
    exact thin (hv _ (hi x hx).1).2 (hb x hx).1 (hi x hx).2.symm (hb y hy).1
      (by rw [he]; exact (hi y hy).2.symm)
  let d := G.dist (f 0) v
  have h_near (w : α) (hw : w ∈ B) : G.dist v (f (i w)) ≤ 2 := by
    have h_triangle := hc.dist_triangle (u := v) (v := w) (w := f (i w))
    rw [dist_eq_one_iff_adj.mpr (hb w hw).1, dist_eq_one_iff_adj.mpr (hi w hw).2] at h_triangle
    exact h_triangle
  have h_close (x y : α) (hx : x ∈ B) (hy : y ∈ B) :
      G.dist (f (i x)) (f (i y)) ≤ 4 := by
    have h_triangle := hc.dist_triangle (u := f (i x)) (v := v) (w := f (i y))
    rw [(SimpleGraph.dist_comm : G.dist (f (i x)) v = G.dist v (f (i x)))] at h_triangle
    have hx_near := h_near x hx
    have hy_near := h_near y hy
    omega
  have h_count (S : Finset α) (hS : S ⊆ B) (lo up : ℕ)
      (hI : ∀ w ∈ S, i w ∈ Icc lo up) : S.card ≤ up + 1 - lo := by
    have h_image : S.image i ⊆ Icc lo up := by
      intro j hj
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
      exact hI w hw
    have h_card := card_le_card h_image
    rw [card_image_of_injOn (h_inj.mono hS), Nat.card_Icc] at h_card
    exact h_card
  let A := B.filter (fun w => i w ≤ h)
  let C := B.filter (fun w => ¬ i w ≤ h)
  have hA_sub : A ⊆ B := filter_subset _ _
  have hC_sub : C ⊆ B := filter_subset _ _
  have h_disjoint : Disjoint A C := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwA hwC
    exact (mem_filter.mp hwC).2 (mem_filter.mp hwA).2
  have h_union : A ∪ C = B := by
    ext w
    simp only [A, C, mem_union, mem_filter]
    tauto
  have h_parts := card_union_of_disjoint h_disjoint
  rw [h_union] at h_parts
  have hA_card : A.card ≤ 5 := by
    have hA_interval (w : α) (hw : w ∈ A) : i w ∈ Icc (d - 2) (d + 2) := by
      have hw_h := (mem_filter.mp hw).2
      have hw_near := h_near w (hA_sub hw)
      have h_upper := hc.dist_triangle (u := f 0) (v := v) (w := f (i w))
      have h_lower := hc.dist_triangle (u := f 0) (v := f (i w)) (w := v)
      rw [hd _ hw_h] at h_upper
      rw [hd _ hw_h,
        (SimpleGraph.dist_comm : G.dist (f (i w)) v = G.dist v (f (i w)))] at h_lower
      change i w ≤ d + G.dist v (f (i w)) at h_upper
      change d ≤ i w + G.dist v (f (i w)) at h_lower
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have h_card := h_count A hA_sub (d - 2) (d + 2) hA_interval
    omega
  change 2 * B.card ≤ (if h = L then 10 else 12) + (d - 3)
  by_cases h_end : h = L
  · rw [if_pos h_end]
    have hC_zero : C.card = 0 := by
      by_contra h_nonzero
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < C.card by omega)
      have hw_le := (hi w (hC_sub hw)).1
      exact (mem_filter.mp hw).2 (by omega)
    omega
  rw [if_neg h_end]
  by_cases hA_ne : A.Nonempty
  · obtain ⟨x, hx⟩ := hA_ne
    have hx_h := (mem_filter.mp hx).2
    let low := max (h + 1) (h + ((h - 2) - d))
    have h_first : h + 1 ≤ low := le_max_left _ _
    have h_second : h + ((h - 2) - d) ≤ low := le_max_right _ _
    have hC_interval (w : α) (hw : w ∈ C) : i w ∈ Icc low (h + 4) := by
      have hwB := hC_sub hw
      have hw_h : h < i w := Nat.lt_of_not_ge (mem_filter.mp hw).2
      have hw_le := (hi w hwB).1
      have hw_close := h_close x w (hA_sub hx) hwB
      have h_upper := hc2 (i x) (i w) hx_h hw_h.le hw_le
      have h_chain := dist_chain_le G hc f L ha h (i w - h) (by omega)
      rw [show h + (i w - h) = i w by omega] at h_chain
      have h_dist := hc.dist_triangle (u := f 0) (v := v) (w := f (i w))
      change G.dist (f 0) (f (i w)) ≤ d + G.dist v (f (i w)) at h_dist
      have h_to_turn := hc.dist_triangle (u := f 0) (v := f (i w)) (w := f h)
      rw [hd h le_rfl,
        (SimpleGraph.dist_comm : G.dist (f (i w)) (f h) = G.dist (f h) (f (i w)))] at h_to_turn
      have hw_near := h_near w hwB
      exact mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩
    have h_card := h_count C hC_sub low (h + 4) hC_interval
    have hC_four : C.card ≤ 4 := by omega
    by_cases hC_zero : C.card = 0
    · omega
    have hC_d : C.card + h ≤ d + 7 := by omega
    by_cases hA_four : A.card ≤ 4
    · omega
    by_cases h_long : 12 ≤ h
    · omega
    have h_left : ∃ y ∈ A, i y ≤ h - 4 := by
      by_contra h_none
      have h_late (y : α) (hy : y ∈ A) : i y ∈ Icc (h - 3) h := by
        have h_not : ¬ i y ≤ h - 4 := fun hy_le => h_none ⟨y, hy, hy_le⟩
        exact mem_Icc.mpr ⟨by omega, (mem_filter.mp hy).2⟩
      have h_late_card := h_count A hA_sub (h - 3) h h_late
      omega
    obtain ⟨y, hy, hy_le⟩ := h_left
    have hC_strict (w : α) (hw : w ∈ C) : i w ∈ Icc low (h + 3) := by
      have h_bounds := mem_Icc.mp (hC_interval w hw)
      have hy_h := (mem_filter.mp hy).2
      have hw_h : h ≤ i w := (Nat.lt_of_not_ge (mem_filter.mp hw).2).le
      have h_strict := strict (i y) (i w) hy_h hw_h (hi w (hC_sub hw)).1 (by omega)
      have h_dist := h_close y w (hA_sub hy) (hC_sub hw)
      exact mem_Icc.mpr ⟨h_bounds.1, by omega⟩
    have h_tight := h_count C hC_sub low (h + 3) hC_strict
    have hC_three : C.card ≤ 3 := by omega
    have hC_tight : C.card + h ≤ d + 6 := by omega
    omega
  · have hA_zero : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hA_ne)
    by_cases hC_ne : C.Nonempty
    · let S := C.image i
      have hS_ne : S.Nonempty := hC_ne.image i
      let lo := S.min' hS_ne
      have hlo : lo ∈ S := min'_mem S hS_ne
      obtain ⟨x, hx, hx_lo⟩ := mem_image.mp hlo
      have hx_h : h ≤ i x := by
        have hnot := (mem_filter.mp hx).2
        omega
      have hC_interval (w : α) (hw : w ∈ C) : i w ∈ Icc lo (lo + 4) := by
        have hw_lo : lo ≤ i w := min'_le S (i w) (mem_image_of_mem i hw)
        have hxw : i x ≤ i w := by omega
        have h_upper := hc1 (i x) (i w) hx_h hxw (hi w (hC_sub hw)).1
        have hw_close := h_close x w (hC_sub hx) (hC_sub hw)
        exact mem_Icc.mpr ⟨hw_lo, by omega⟩
      have h_card := h_count C hC_sub lo (lo + 4) hC_interval
      omega
    · have hC_zero : C.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hC_ne)
      omega

end WowCore

-- Compare the costs of removing a component with the remaining budget for path extensions.
namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma clipped (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (hk : G.path = G.radius.toNat + k)
    {f : ℕ → α} {h L : ℕ} (hh : 10 ≤ h) (hl : h ≤ L)
    (ha : ∀ i, i < L → G.Adj (f i) (f (i+1)))
    (hf : ∀ i j, j ≤ L → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (hd : ∀ i, i ≤ h → G.dist (f 0) (f i) = i)
    (hc1 : ∀ i j, h ≤ i → i ≤ j → j ≤ L → j ≤ i + G.dist (f i) (f j))
    (hc2 : ∀ i j, i ≤ h → h ≤ j → j ≤ L → j ≤ h + G.dist (f i) (f j))
    (strict : ∀ i j, i ≤ h → h ≤ j → j ≤ L → i + h + 1 < 20 → j+1 ≤ h + G.dist (f i) (f j))
    (mx : f 0 ∈ A) (big : 8 ≤ k) :
    L + 3 ≤ G.radius.toNat + (if h = L then 10 else 12) := by
  classical
  by_contra! far
  have deg (x : α) (mx' : x ∈ A) : 5 ≤ (A.filter (G.Adj x)).card := by
    have := degree_lower G I hI k A dense hmin x mx'
    omega
  obtain ⟨s, -, u, mu, hxs, hsu, hs, hu⟩ :=
    extend_two G hc thin (h := h) (by omega) hl ha hf hd hc2 A mx deg
  obtain ⟨U, sub, ne, away, edge, reaches⟩ := away_component G mu hsu hu
  obtain ⟨fit, hb⟩ := prefix_bound G ha hf hxs hs away
  let t := G.path - L - 2
  let B : ℕ := if h = L then 10 else 12
  have budget : t + B ≤ k := by dsimp [t,B]; omega
  have hs' : ∀ z ∈ ({s} : Finset α), G.Adj (f 0) z := by
    simpa only [Finset.mem_singleton, forall_eq] using hxs
  have hu' : ∀ v ∈ U, ¬ G.Adj (f 0) v ∧ f 0 ≠ v := by
    intro v mv
    have e := away v mv 0 (Nat.zero_le _)
    exact ⟨fun h => e.1 h.symm, Ne.symm e.2⟩
  have wt := Weight.terminal_sum G I hc thin hI (f 0) {s} U (fun _ => t) 0 hs' hu' reaches
    (fun g n hn hg h0 h1 hU => hb g n (by omega) hg h0 h1 hU)
  simp only [Nat.add_zero, sum_const, smul_eq_mul, Nat.mul_comm U.card t] at wt
  apply (not_lt_of_ge ?_) (cut_score G I hI k A dense hmin U sub ne)
  calc
    _ ≤ ∑ v ∈ U, ((I v ∩ (U ∪ {s})).card + (G.dist (f 0) v - 3) + B) := by
      apply sum_le_sum
      intro v mv
      have lost := best_loss G hc thin hh hl ha hf hd hc1 hc2 strict v (away v mv)
          ((A \ U).filter (G.Adj v)) (by
        intro w mw
        obtain ⟨m, e⟩ := mem_filter.mp mw
        exact ⟨e, edge v mv w m e⟩)
      have inc : (I v ∩ U).card ≤ (I v ∩ (U ∪ {s})).card := by
        apply card_le_card
        intro w mw
        obtain ⟨m, m'⟩ := mem_inter.mp mw
        exact mem_inter.mpr ⟨m, mem_union_left _ m'⟩
      omega
    _ ≤ (t + B) * U.card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, add_mul, Nat.mul_comm U.card B]
      exact Nat.add_le_add_right wt _
    _ ≤ k * U.card := Nat.mul_le_mul_right _ budget

lemma core_distance (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (hk : G.path = G.radius.toNat + k) (hpr : 2 * G.radius.toNat - 1 ≤ G.path)
    (a : α) (ma : a ∈ A) (b : α) (mb : b ∈ A) : G.dist a b ≤ 19 := by
  classical
  by_contra! far
  have big := add_one_le_path G hc a b
  obtain ⟨f,h,L,hx,hh,hL,hl,ha,hf,hd,hc1,hc2,strict⟩ :=
    best_turn G hc thin a b (by omega)
  have mx : f 0 ∈ A := hx.elim (fun e => e.symm ▸ ma) (fun e => e.symm ▸ mb)
  have := clipped G hc thin I hI k A dense hmin hk hh hl ha hf hd hc1 hc2 strict mx (by omega)
  split at this <;> omega

lemma core_eccentricity (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (hk : G.path = G.radius.toNat + k) (hr : 3 ≤ G.radius.toNat)
    (x : α) (mx : x ∈ A) (y : α) : G.dist x y ≤ G.radius.toNat + 7 := by
  classical
  by_contra! far
  have big := add_one_le_path G hc x y
  obtain ⟨f, h0, _, hd, _, ha⟩ := exists_geodesic2 G hc x y
  let D := G.dist x y
  have hf (i j : ℕ) (hj : j ≤ D) (hij : i + 2 ≤ j) :
      ¬ G.Adj (f i) (f j) ∧ f i ≠ f j := by
    apply turn_far
    rw [turn_subpath_dist G hc x f D hd ha i j (by omega) hj]
    omega
  have hdist (i : ℕ) (hi : i ≤ D) : G.dist (f 0) (f i) = i := by rw [h0]; exact hd i hi
  have cut := clipped G hc thin I hI k A dense hmin hk (f := f) (h := D) (L := D)
    (by omega) le_rfl ha hf hdist (fun i j hi _ hj => by omega)
    (fun i j _ _ hj => by omega) (by
      intro i j hi hj hj' small
      rw [turn_subpath_dist G hc x f D hd ha i j (by omega) hj']
      omega) (by rwa [h0]) (by omega)
  rw [if_pos rfl] at cut
  omega

end WowCore

-- Minimize the vertex set first, then maximize each independent neighborhood inside it.
namespace WowCore

variable {α : Type} [Fintype α]

-- Adapted from the merged parent by @MrSeizy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean#L818-L823
lemma mean_of_sum [Nonempty α] (G : SimpleGraph α) (k : ℕ)
    (h : (∑ x, indepNeighborsCard G x) ≤ k * Fintype.card α) : SimpleGraph.l G ≤ k := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  rw [div_le_iff₀ hn]
  exact_mod_cast h

variable [DecidableEq α]

lemma minimum_witness [Nonempty α] (G : SimpleGraph α) (k : ℕ)
    (bad : (k : ℝ) < SimpleGraph.l G) :
    ∃ (A : Finset α) (I : α → Finset α), ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) ∧ (∀ v, I v ⊆ A) ∧
      (k * A.card < ∑ v ∈ A, (I v).card) ∧
      (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) ∧
      (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) := by

  classical
  let admissible (J : α → Finset α) : Prop :=
    (∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)
  let violates (T : Finset α) : Prop :=
    ∃ J : α → Finset α, admissible J ∧ k * T.card < ∑ v ∈ T, (J v ∩ T).card
  have hsum : k * Fintype.card α < ∑ v, indepNeighborsCard G v :=
    lt_of_not_ge fun h => (not_le_of_gt bad) (mean_of_sum G k h)
  choose J hJa hJi hJcard using
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G
  have huniv : violates (univ : Finset α) := by
    refine ⟨J, ⟨hJa, hJi⟩, ?_⟩
    simpa only [Finset.card_univ, Finset.inter_univ, hJcard] using hsum

  -- Choose the smallest cardinality for which any admissible choices violate the bound.
  have hex : ∃ n : ℕ, ∃ T : Finset α, T.card = n ∧ violates T :=
    ⟨Fintype.card α, univ, Finset.card_univ, huniv⟩
  obtain ⟨A, hAcard, K, hK, hbadA⟩ := Nat.find_spec hex
  have proper (T : Finset α) (hT : T ⊂ A) (J' : α → Finset α) (hJ' : admissible J') :
      (∑ v ∈ T, (J' v ∩ T).card) ≤ k * T.card := by
    by_contra! hTbad
    have hleast := Nat.find_min' hex
      (show ∃ B : Finset α, B.card = T.card ∧ violates B from ⟨T, rfl, J', hJ', hTbad⟩)
    have hlt := Finset.card_lt_card hT
    omega

  -- Within A, each vertex may independently choose a largest admissible subset.
  have largest (v : α) : ∃ S : Finset α, S ⊆ A ∧ (∀ a ∈ S, G.Adj v a) ∧
      G.IsIndepSet (S : Set α) ∧ ∀ T : Finset α, T ⊆ A → (∀ a ∈ T, G.Adj v a) →
        G.IsIndepSet (T : Set α) → T.card ≤ S.card := by
    let B := A.powerset.filter (fun (S : Finset α) => (∀ a ∈ S, G.Adj v a) ∧ G.IsIndepSet (S : Set α))
    have hne : B.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), ?_⟩⟩
      simp [SimpleGraph.isIndepSet_iff]
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image B Finset.card hne
    obtain ⟨hSA, hSa, hSi⟩ := Finset.mem_filter.mp hS
    refine ⟨S, Finset.mem_powerset.mp hSA, hSa, hSi, ?_⟩
    intro T hTA hTa hTi
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTA, hTa, hTi⟩)
  choose I hIA hIa hIi hImax using largest
  have hle : (∑ v ∈ A, (K v ∩ A).card) ≤ ∑ v ∈ A, (I v).card := by
    apply Finset.sum_le_sum
    intro v _
    apply hImax v (K v ∩ A) Finset.inter_subset_right
    · intro a ha
      exact hK.1 v a (Finset.mem_of_mem_inter_left ha)
    · intro a ha b hb hab
      exact hK.2 v (Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (Finset.mem_coe.mp ha)))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (Finset.mem_coe.mp hb))) hab
  exact ⟨A, I, ⟨hIa, hIi⟩, hIA, lt_of_lt_of_le hbadA hle, proper, fun v _ => hImax v⟩

end WowCore

namespace WowCore

variable {α : Type} [DecidableEq α]

lemma independent_floor (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (A : Finset α) (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (inc : ∀ v, I v ⊆ A)
    (dense : k * A.card < ∑ v ∈ A, (I v).card)
    (hmin : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card)
    (hm : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card)
    (x : α) (hx : x ∈ A) : k < 2 * (I x).card := by
  classical
  let T := A.erase x
  have hT : T ⊂ A := by
    refine lt_of_le_of_ne (erase_subset x A) ?_
    intro he
    have hxT : x ∈ T := by rw [he]; exact hx
    exact (mem_erase.mp hxT).1 rfl
  have h_card : T.card + 1 = A.card := card_erase_add_one hx
  have h_insert {S : Finset α} {z : α} (hS : G.IsIndepSet (S : Set α))
      (hZ : ∀ a ∈ S, ¬ G.Adj z a) : G.IsIndepSet (↑(insert z S) : Set α) := by
    intro a ha b hb hab
    rcases mem_insert.mp (show a ∈ insert z S from ha) with ha_eq | ha'
    · subst a
      rcases mem_insert.mp (show b ∈ insert z S from hb) with rfl | hb'
      · exact (hab rfl).elim
      · exact hZ b hb'
    · rcases mem_insert.mp (show b ∈ insert z S from hb) with rfl | hb'
      · exact fun h => hZ a ha' h.symm
      · exact hS ha' hb' hab
  have h_local (v : α) : ∃ S : Finset α, S ⊆ T ∧
      (∀ a ∈ S, G.Adj v a) ∧ G.IsIndepSet (S : Set α) ∧
      (v ∈ T → (I v).card ≤ S.card + (if v ∈ I x then 1 else 0)) := by
    by_cases hv : v ∈ T
    · obtain ⟨hv_ne, hv_A⟩ := mem_erase.mp hv
      let E := (I v).erase x
      have hE_in : E ⊆ I v := erase_subset x (I v)
      have hE_T : E ⊆ T := fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1, inc v (hE_in ha)⟩
      have hE_adj : ∀ a ∈ E, G.Adj v a := fun a ha => hI.1 v a (hE_in ha)
      have hE_ind : G.IsIndepSet (E : Set α) := by
        intro a ha b hb hab
        exact hI.2 v (hE_in ha) (hE_in hb) hab
      by_cases hv_I : v ∈ I x
      · refine ⟨E, hE_T, hE_adj, hE_ind, fun _ => ?_⟩
        rw [if_pos hv_I]
        by_cases hx_I : x ∈ I v
        · exact (card_erase_add_one hx_I).ge
        · rw [show E = I v from erase_eq_of_notMem hx_I]
          omega
      · by_cases hx_I : x ∈ I v
        · have hvx := hI.1 v x hx_I
          have h_touch : ∃ w ∈ I x, G.Adj v w := by
            by_contra h_none
            have h_sub : insert v (I x) ⊆ A := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha'
              · exact hv_A
              · exact inc x ha'
            have h_adj : ∀ a ∈ insert v (I x), G.Adj x a := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha'
              · exact hvx.symm
              · exact hI.1 x a ha'
            have h_max := hm x hx (insert v (I x)) h_sub h_adj
              (h_insert (hI.2 x) fun a ha h => h_none ⟨a, ha, h⟩)
            rw [card_insert_of_notMem hv_I] at h_max
            omega
          obtain ⟨w, hw_I, hvw⟩ := h_touch
          have hxw := hI.1 x w hw_I
          have hw_T : w ∈ T := mem_erase.mpr ⟨hxw.ne.symm, inc x hw_I⟩
          have hw_not : w ∉ E := fun hw => hI.2 v hx_I (hE_in hw) hxw.ne hxw
          have hw_ind : ∀ a ∈ E, ¬ G.Adj w a := by
            intro a ha hwa
            exact (mem_erase.mp ha).1 (thin hvw.ne hvx hxw.symm (hE_adj a ha) hwa).symm
          refine ⟨insert w E, ?_, ?_, h_insert hE_ind hw_ind, fun _ => ?_⟩
          · intro a ha
            rcases mem_insert.mp ha with rfl | ha'
            · exact hw_T
            · exact hE_T ha'
          · intro a ha
            rcases mem_insert.mp ha with rfl | ha'
            · exact hvw
            · exact hE_adj a ha'
          · rw [if_neg hv_I, Nat.add_zero, card_insert_of_notMem hw_not]
            exact (card_erase_add_one hx_I).ge
        · refine ⟨I v, ?_, hI.1 v, hI.2 v, fun _ => by simp [hv_I]⟩
          intro a ha
          exact mem_erase.mpr ⟨fun he => hx_I (he ▸ ha), inc v ha⟩
    · refine ⟨∅, empty_subset _, ?_, ?_, fun hv' => (hv hv').elim⟩
      · intro a ha
        simp at ha
      · intro a ha
        simp at ha
  choose J hJ using h_local
  have h_int (v : α) : J v ∩ T = J v := inter_eq_left.mpr (hJ v).1
  have h_min := hmin T hT J ⟨fun v => (hJ v).2.1, fun v => (hJ v).2.2.1⟩
  simp only [h_int] at h_min
  have h_choices : (∑ v ∈ T, (I v).card) ≤
      ∑ v ∈ T, ((J v).card + (if v ∈ I x then 1 else 0)) :=
    sum_le_sum fun v hv => (hJ v).2.2.2 hv
  rw [sum_add_distrib] at h_choices
  have h_loss : (∑ v ∈ T, if v ∈ I x then 1 else 0) ≤ (I x).card := by
    rw [← card_filter]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have h_total : (∑ v ∈ T, (I v).card) + (I x).card = ∑ v ∈ A, (I v).card :=
    sum_erase_add A (fun v => (I v).card) hx
  rw [← h_card, Nat.mul_add, Nat.mul_one, ← h_total] at dense
  omega

end WowCore

-- In a core of diameter at most two, counting walks forces a constant degree sum on edges after subtracting the common-neighbor count.
namespace WowCore

variable {α : Type} [DecidableEq α]

lemma diameter_balance (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (N I : α → Finset α)
    (mem : ∀ v w, w ∈ N v ↔ w ∈ A ∧ G.Adj v w)
    (ind : ∀ v, G.IsIndepSet (I v : Set α)) (sub : ∀ v, I v ⊆ N v)
    (floorI : ∀ v ∈ A, 2 ≤ (I v).card)
    (two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z) :
    ∃ K : ℕ, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      (N u).card + (N v).card = K + (N u ∩ N v).card := by

  classical
  let walks (u v : α) : ℕ := ∑ w ∈ N u, (N w ∩ N v).card
  have inter_sum (w v : α) :
      (N w ∩ N v).card = ∑ x ∈ N v, if G.Adj w x then 1 else 0 := by
    have hfilter : N w ∩ N v = (N v).filter (fun x => G.Adj w x) := by
      ext x
      rw [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨hw, hv⟩
        exact ⟨hv, ((mem w x).mp hw).2⟩
      · rintro ⟨hv, ha⟩
        exact ⟨(mem w x).mpr ⟨((mem v x).mp hv).1, ha⟩, hv⟩
    rw [hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have walks_symm (u v : α) : walks u v = walks v u := by
    calc
      walks u v = ∑ w ∈ N u, ∑ x ∈ N v, if G.Adj w x then 1 else 0 :=
        Finset.sum_congr rfl (fun w _ => inter_sum w v)
      _ = ∑ x ∈ N v, ∑ w ∈ N u, if G.Adj w x then 1 else 0 := Finset.sum_comm
      _ = walks v u := by
        apply Finset.sum_congr rfl
        intro x _
        rw [inter_sum x u]
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : G.Adj w x
        · simp [h, h.symm]
        · have hs : ¬ G.Adj x w := fun e => h e.symm
          simp [h, hs]

  -- All first steps other than z leave exactly one choice for the second step.
  have count_walks (u v z : α) (hv : v ∈ A) (hz : z ∈ A)
      (hne : u ≠ v) (huv : ¬ G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z) :
      walks u v + 1 = (N u).card + (N z ∩ N v).card := by
    have hzu : z ∈ N u := (mem u z).mpr ⟨hz, huz⟩
    have hother (w : α) (hw : w ∈ (N u).erase z) : (N w ∩ N v).card = 1 := by
      obtain ⟨hwA, huw⟩ := (mem u w).mp (Finset.mem_of_mem_erase hw)
      have hwv : w ≠ v := fun e => huv (e ▸ huw)
      have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
      have hmiss : ¬ G.Adj w v := fun h => hwz (thin hne huz hvz huw h.symm).symm
      obtain ⟨r, hrA, hwr, hvr⟩ := two w hwA v hv hwv hmiss
      have hsing : N w ∩ N v = {r} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
        · exact Finset.mem_inter.mpr ⟨(mem w r).mpr ⟨hrA, hwr⟩, (mem v r).mpr ⟨hrA, hvr⟩⟩
        · intro x hx
          obtain ⟨hxw, hxv⟩ := Finset.mem_inter.mp hx
          exact thin hwv ((mem w x).mp hxw).2 ((mem v x).mp hxv).2 hwr hvr
      rw [hsing, Finset.card_singleton]
    have hsum : (∑ w ∈ (N u).erase z, (N w ∩ N v).card) = ((N u).erase z).card := by
      calc
        _ = ∑ _ ∈ (N u).erase z, (1 : ℕ) := Finset.sum_congr rfl hother
        _ = _ := (Finset.card_eq_sum_ones _).symm
    have herase := Finset.sum_erase_add (N u) (fun w => (N w ∩ N v).card) hzu
    change (∑ w ∈ (N u).erase z, (N w ∩ N v).card) + (N z ∩ N v).card = walks u v at herase
    rw [hsum, Finset.card_erase_of_mem hzu] at herase
    have hpos := Finset.card_pos.mpr ⟨z, hzu⟩
    omega

  let edge (u v : α) : ℕ := (N u).card + (N v).card - (N u ∩ N v).card
  have edge_symm (u v : α) : edge u v = edge v u := by
    simp only [edge, Nat.add_comm, Finset.inter_comm]
  have balance_nonadj (z u v : α) (hz : z ∈ A) (hu : u ∈ A) (hv : v ∈ A)
      (huz : G.Adj u z) (hvz : G.Adj v z) (hne : u ≠ v) (huv : ¬ G.Adj u v) :
      edge z u = edge z v := by
    have h₁ := count_walks u v z hv hz hne huv huz hvz
    have h₂ := count_walks v u z hu hz hne.symm (fun h => huv h.symm) hvz huz
    rw [walks_symm u v] at h₁
    dsimp only [edge]
    omega
  have balance_at (z u v : α) (hz : z ∈ A) (hu : u ∈ A) (hv : v ∈ A)
      (hzu : G.Adj z u) (hzv : G.Adj z v) : edge z u = edge z v := by
    by_cases hne : u = v
    · subst v
      rfl
    by_cases huv : G.Adj u v
    · have hbig := floorI z hz
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < (I z).card by omega)
      have hpq_na := ind z (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hpq
      have third : ∃ t ∈ I z, t ≠ u ∧ t ≠ v := by
        by_cases hp' : p ≠ u ∧ p ≠ v
        · exact ⟨p, hp, hp'⟩
        · refine ⟨q, hq, ?_⟩
          by_contra hq'
          have endpoint (x : α) (hx : ¬ (x ≠ u ∧ x ≠ v)) : x = u ∨ x = v := by
            by_contra hm
            exact hx ⟨fun hxu => hm (Or.inl hxu), fun hxv => hm (Or.inr hxv)⟩
          have hpu := endpoint p hp'
          have hqu := endpoint q hq'
          rcases hpu with rfl | rfl <;> rcases hqu with rfl | rfl
          · exact hpq rfl
          · exact hpq_na huv
          · exact hpq_na huv.symm
          · exact hpq rfl
      obtain ⟨t, ht, htu, htv⟩ := third
      obtain ⟨htA, hzt⟩ := (mem z t).mp (sub z ht)
      have hut : ¬ G.Adj u t := fun h => htv (thin hzu.ne hzv huv hzt h).symm
      have hvt : ¬ G.Adj v t := fun h => htu (thin hzv.ne hzu huv.symm hzt h).symm
      exact (balance_nonadj z u t hz hu htA hzu.symm hzt.symm htu.symm hut).trans
        (balance_nonadj z v t hz hv htA hzv.symm hzt.symm htv.symm hvt).symm
    · exact balance_nonadj z u v hz hu hv hzu.symm hzv.symm hne huv

  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hai := floorI a ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (I a).card by omega)
    obtain ⟨hbA, hab⟩ := (mem a b).mp (sub a hb)
    refine ⟨edge a b, ?_⟩
    intro u hu v hv huv
    have hconst : edge u v = edge a b := by
      by_cases h : u = a
      · subst u
        exact balance_at a v b ha hv hbA huv hab
      by_cases hau : G.Adj a u
      · calc
          edge u v = edge u a := balance_at u v a hu hv ha huv hau.symm
          _ = edge a u := edge_symm u a
          _ = edge a b := balance_at a u b ha hu hbA hau hab
      · obtain ⟨z, hz, haz, huz⟩ := two a ha u hu (fun h' => h h'.symm) hau
        calc
          edge u v = edge u z := balance_at u v z hu hv hz huv huz
          _ = edge z u := edge_symm u z
          _ = edge z a := balance_at z u a hz hu ha huz.symm haz.symm
          _ = edge a z := edge_symm z a
          _ = edge a b := balance_at a z b ha hz hbA haz hab
    have hle : (N u ∩ N v).card ≤ (N u).card := Finset.card_le_card Finset.inter_subset_left
    change (N u).card + (N v).card - (N u ∩ N v).card = edge a b at hconst
    omega
  · exact ⟨0, fun u hu => False.elim (hA ⟨u, hu⟩)⟩

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma balance_lower (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (N I : α → Finset α)
    (mem : ∀ v w, w ∈ N v ↔ w ∈ A ∧ G.Adj v w)
    (_ind : ∀ v, G.IsIndepSet (I v : Set α)) (sub : ∀ v, I v ⊆ N v)
    (floorI : ∀ v ∈ A, 2 ≤ (I v).card)
    (two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z)
    (K : ℕ) (eq : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      (N u).card + (N v).card = K + (N u ∩ N v).card)
    (x : α) (mx : x ∈ A) (largest : ∀ v ∈ A, (N v).card ≤ (N x).card) :
    2 * (N x).card ≤ K + 1 := by
  have common_le (u v : α) (huv : u ≠ v) : (N u ∩ N v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨hau, hav⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbu, hbv⟩ := Finset.mem_inter.mp hb
    exact thin huv ((mem u a).mp hau).2 ((mem v a).mp hav).2
      ((mem u b).mp hbu).2 ((mem v b).mp hbv).2
  have common_eq (u v w : α) (huv : u ≠ v) (hw : w ∈ A)
      (huw : G.Adj u w) (hvw : G.Adj v w) : (N u ∩ N v).card = 1 := by
    have hpos : 0 < (N u ∩ N v).card := Finset.card_pos.mpr
      ⟨w, Finset.mem_inter.mpr ⟨(mem u w).mpr ⟨hw, huw⟩, (mem v w).mpr ⟨hw, hvw⟩⟩⟩
    have hle := common_le u v huv
    omega
  by_cases htri : ∃ v ∈ A, ∃ w ∈ A, G.Adj x v ∧ G.Adj x w ∧ G.Adj v w
  · obtain ⟨v, hv, w, hw, hxv, hxw, hvw⟩ := htri
    have hev := eq x mx v hv hxv
    have hew := eq x mx w hw hxw
    have hec := eq v hv w hw hvw
    rw [common_eq x v w (G.ne_of_adj hxv) hw hxw hvw] at hev
    rw [common_eq x w v (G.ne_of_adj hxw) hv hxv hvw.symm] at hew
    rw [common_eq v w x (G.ne_of_adj hvw) mx hxv.symm hxw.symm] at hec
    omega
  · have common_zero (v : α) (hv : v ∈ A) (hxv : G.Adj x v) : (N x ∩ N v).card = 0 := by
      have hnot : ¬ 0 < (N x ∩ N v).card := by
        intro hp
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
        obtain ⟨hxw, hvw⟩ := Finset.mem_inter.mp hw
        obtain ⟨hwA, hxwA⟩ := (mem x w).mp hxw
        exact htri ⟨v, hv, w, hwA, hxv, hxwA, ((mem v w).mp hvw).2⟩
      omega
    classical
    let outside := (univ : Finset α).filter fun y => y ∈ A ∧ x ≠ y ∧ ¬ G.Adj x y
    have mem_outside (y : α) : y ∈ outside ↔ y ∈ A ∧ x ≠ y ∧ ¬ G.Adj x y := by
      simp [outside]
    have same_degree (y : α) (hy : y ∈ outside) : (N y).card = (N x).card := by
      obtain ⟨hyA, hxy, hnx⟩ := (mem_outside y).mp hy
      obtain ⟨v, hv, hxv, hyv⟩ := two x mx y hyA hxy hnx
      have ex := eq x mx v hv hxv
      rw [common_zero v hv hxv] at ex
      have ey := eq y hyA v hv hyv
      have hmax := largest y hyA
      omega
    have other (v : α) (hv : v ∈ A) (a : α) : ∃ b ∈ A, G.Adj v b ∧ b ≠ a := by
      have hcard : ({a} : Finset α).card < (I v).card := by
        have htwo := floorI v hv
        rw [Finset.card_singleton]
        omega
      obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨hbA, hvb⟩ := (mem v b).mp (sub v hb)
      exact ⟨b, hbA, hvb, by simpa using hba⟩
    obtain ⟨v, hv, hxv, _⟩ := other x mx x
    obtain ⟨y, hy, hvy, hyx⟩ := other v hv x
    have hxy : ¬ G.Adj x y := fun h => htri ⟨v, hv, y, hy, hxv, h, hvy⟩
    obtain ⟨z, hz, hyz, hzv⟩ := other y hy v
    have hxz_ne : x ≠ z := by
      intro he
      exact hxy (by simpa only [← he] using hyz.symm)
    have hxz : ¬ G.Adj x z := by
      intro hxz
      exact hzv (thin hyx.symm hxz hyz hxv hvy.symm)
    have hyd := same_degree y ((mem_outside y).mpr ⟨hy, hyx.symm, hxy⟩)
    have hzd := same_degree z ((mem_outside z).mpr ⟨hz, hxz_ne, hxz⟩)
    have he := eq y hy z hz hyz
    have hle := common_le y z (G.ne_of_adj hyz)
    omega

end WowCore

namespace WowCore

variable {α : Type} [DecidableEq α]

lemma balance_deficit (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (N I : α → Finset α)
    (mem : ∀ v w, w ∈ N v ↔ w ∈ A ∧ G.Adj v w)
    (ind : ∀ v, G.IsIndepSet (I v : Set α)) (sub : ∀ v, I v ⊆ N v)
    (_floorI : ∀ v ∈ A, 2 ≤ (I v).card)
    (two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z)
    (d : ℕ) (hd : 4 ≤ d)
    (eq : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      (N u).card + (N v).card = (2*d-1) + (N u ∩ N v).card)
    (largest : ∀ v ∈ A, (N v).card ≤ d)
    (x : α) (mx : x ∈ A) (full : (I x).card = d) :
    (∑ v ∈ A, (I v).card) ≤ (d-1) * A.card := by
  classical
  have hx_card : (N x).card = d := by
    have h_lower := card_le_card (sub x)
    have h_upper := largest x mx
    omega
  have hx_full : I x = N x := eq_of_subset_of_card_le (sub x) (by rw [hx_card, full])
  have hx_ind : G.IsIndepSet (N x : Set α) := by simpa only [hx_full] using ind x
  have h_no (w : α) (hw : w ∈ N x) (z : α) (hz : z ∈ N w) : z ∉ N x := by
    intro hz'
    have hwz := ((mem w z).mp hz).2
    exact hx_ind hw hz' hwz.ne hwz
  have h_near (w : α) (hw : w ∈ N x) : (N w).card = d - 1 := by
    obtain ⟨hwA, hxw⟩ := (mem x w).mp hw
    have h_empty : N x ∩ N w = ∅ := by
      ext z
      constructor
      · intro hz
        exact (h_no w hw z (mem_inter.mp hz).2 (mem_inter.mp hz).1).elim
      · intro hz
        simp at hz
    have h_eq := eq x mx w hwA hxw
    rw [hx_card, h_empty, card_empty] at h_eq
    omega
  have h_far_degree (z : α) (hzA : z ∈ A) (hzx : z ≠ x) (hzN : z ∉ N x) :
      (N z).card = d := by
    have hxz : ¬ G.Adj x z := fun h => hzN ((mem x z).mpr ⟨hzA, h⟩)
    obtain ⟨w, hwA, hxw, hzw⟩ := two x mx z hzA hzx.symm hxz
    have hw_card := h_near w ((mem x w).mpr ⟨hwA, hxw⟩)
    have hz_card := largest z hzA
    have h_eq := eq w hwA z hzA hzw.symm
    omega
  have h_deficit (z : α) (hzA : z ∈ A) (hzx : z ≠ x) (hzN : z ∉ N x) :
      (I z).card ≤ d - 2 := by
    by_contra h_large
    let S := I z \ N x
    have hz_card := h_far_degree z hzA hzx hzN
    have hx_out : x ∉ N z := fun hx => hzN ((mem x z).mpr ⟨hzA, ((mem z x).mp hx).2.symm⟩)
    have h_small : (I z ∩ N x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨haI, haN⟩ := mem_inter.mp ha
      obtain ⟨hbI, hbN⟩ := mem_inter.mp hb
      exact thin hzx ((mem z a).mp (sub z haI)).2 ((mem x a).mp haN).2
        ((mem z b).mp (sub z hbI)).2 ((mem x b).mp hbN).2
    have h_parts : (I z).card = S.card + (I z ∩ N x).card := by
      have h_union : S ∪ (I z ∩ N x) = I z := by
        ext a
        simp only [S, mem_union, mem_sdiff, mem_inter]
        tauto
      have h_disj : Disjoint S (I z ∩ N x) := by
        refine Finset.disjoint_left.mpr ?_
        intro a haS haI
        exact (mem_sdiff.mp haS).2 (mem_inter.mp haI).2
      calc
        (I z).card = (S ∪ (I z ∩ N x)).card := congrArg Finset.card h_union.symm
        _ = _ := card_union_of_disjoint h_disj
    have h_size : 1 < S.card := by omega
    have h_pair : ¬ ∀ a ∈ S, ∀ b ∈ S, a = b :=
      fun h => (not_le_of_gt h_size) (card_le_one.mpr h)
    push Not at h_pair
    obtain ⟨a, ha, b, hb, hab⟩ := h_pair
    have h_omitted : (N z \ I z).card ≤ 1 := by
      rw [card_sdiff, inter_eq_left.mpr (sub z)]
      omega
    have h_common (y : α) (hy : y ∈ S) : ∃ p ∈ N z \ I z, G.Adj p y := by
      obtain ⟨hyI, hyN⟩ := mem_sdiff.mp hy
      have hyz := sub z hyI
      obtain ⟨hyA, hzy⟩ := (mem z y).mp hyz
      have hyx : y ≠ x := fun he => hx_out (he ▸ hyz)
      have hy_card := h_far_degree y hyA hyx hyN
      have h_eq := eq z hzA y hyA hzy
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (N z ∩ N y).card by omega)
      obtain ⟨hpZ, hpY⟩ := mem_inter.mp hp
      have hyp := ((mem y p).mp hpY).2
      have hp_not : p ∉ I z := fun hpI => ind z hyI hpI hyp.ne hyp
      exact ⟨p, mem_sdiff.mpr ⟨hpZ, hp_not⟩, hyp.symm⟩
    obtain ⟨p, hp, hpa⟩ := h_common a ha
    obtain ⟨q, hq, hqb⟩ := h_common b hb
    have hpq := card_le_one.mp h_omitted p hp q hq
    subst q
    have hzp := ((mem z p).mp (mem_sdiff.mp hp).1).2
    have hza := ((mem z a).mp (sub z (mem_sdiff.mp ha).1)).2
    have hzb := ((mem z b).mp (sub z (mem_sdiff.mp hb).1)).2
    exact hab (thin hzp.ne hza hpa hzb hqb)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (N x).card by omega)
  have hw_card := h_near w hw
  have h_larger : ({x} : Finset α).card < (N w).card := by
    rw [card_singleton]
    omega
  obtain ⟨z, hz, hzx⟩ := exists_mem_notMem_of_card_lt_card h_larger
  have hzx' : z ≠ x := fun he => hzx (mem_singleton.mpr he)
  have hzA := ((mem w z).mp hz).1
  have hz_deficit := h_deficit z hzA hzx' (h_no w hw z hz)
  let R := (A.erase x).erase z
  have hz_erase : z ∈ A.erase x := mem_erase.mpr ⟨hzx', hzA⟩
  have h_R_sum : (∑ v ∈ R, (I v).card) + (I z).card + (I x).card = ∑ v ∈ A, (I v).card := by
    change (∑ v ∈ (A.erase x).erase z, (I v).card) + (I z).card + (I x).card =
      ∑ v ∈ A, (I v).card
    rw [sum_erase_add _ _ hz_erase, sum_erase_add _ _ mx]
  have h_R_card : R.card + 1 + 1 = A.card := by
    change ((A.erase x).erase z).card + 1 + 1 = A.card
    rw [card_erase_add_one hz_erase, card_erase_add_one mx]
  have h_R_bound : (∑ v ∈ R, (I v).card) ≤ (d - 1) * R.card := calc
    _ ≤ ∑ _v ∈ R, (d - 1) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hvx, hvA⟩ := mem_erase.mp (mem_erase.mp hv).2
      by_cases hvN : v ∈ N x
      · rw [← h_near v hvN]
        exact card_le_card (sub v)
      · have h_v := h_deficit v hvA hvx hvN
        omega
    _ = _ := by simp [sum_const, Nat.mul_comm]
  rw [← h_R_sum, ← h_R_card, Nat.mul_add, Nat.mul_add, Nat.mul_one, full]
  omega

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma large_edge (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (N I : α → Finset α)
    (mem : ∀ v w, w ∈ N v ↔ w ∈ A ∧ G.Adj v w)
    (ind : ∀ v, G.IsIndepSet (I v : Set α)) (sub : ∀ v, I v ⊆ N v)
    (floorI : ∀ v ∈ A, 2 ≤ (I v).card)
    (two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z)
    (k : ℕ) (hk : 3 ≤ k) (dense : k * A.card < ∑ v ∈ A, (I v).card) :
    ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      k + 1 + (N u ∩ N v).card ≤ (N v).card := by
  classical
  have big : ∃ x ∈ A, k < (I x).card := by
    by_contra! bad
    apply (not_lt_of_ge ?_) dense
    calc
      _ ≤ ∑ _v ∈ A, k := sum_le_sum bad
      _ = k * A.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  obtain ⟨x,mx,hx⟩ := big
  obtain ⟨m, mm, hm⟩ := Finset.exists_max_image A (fun v => (N v).card) ⟨x,mx⟩
  obtain ⟨K, eq⟩ := diameter_balance G thin A N I mem ind sub floorI two
  have bound := balance_lower G thin A N I mem ind sub floorI two K eq m mm hm
  have hxN := card_le_card (sub x)
  have xm : (N x).card ≤ (N m).card := hm x mx
  have margin : (N m).card + k + 1 ≤ K := by
    by_contra! small
    have deq : (N m).card = k+1 := by omega
    have keq : K = 2*(N m).card-1 := by omega
    rw [keq] at eq
    have pay := balance_deficit G thin A N I mem ind sub floorI two
      (N m).card (by omega) eq hm x mx (by omega)
    rw [show (N m).card - 1 = k by omega] at pay
    exact (not_lt_of_ge pay) dense
  intro u mu v mv huv
  have h := eq u mu v mv huv
  have hu : (N u).card ≤ (N m).card := hm u mu
  omega

end WowCore

-- Extend inside a diameter-two core from a single attachment. Each older vertex obstructs at most one choice.
namespace WowCore

variable {α : Type} [DecidableEq α]

lemma grow_arm (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (N : α → Finset α)
    (mem : ∀ v w, w ∈ N v ↔ w ∈ A ∧ G.Adj v w)
    (k : ℕ) (hk : 3 ≤ k) (large : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
      k + 1 + (N u ∩ N v).card ≤ (N v).card)
    (s b : α) (ms : s ∈ A) (mb : b ∈ A) (e : G.Adj s b) :
    ∃ f : ℕ → α, f 0 = s ∧ f 1 = b ∧
      (∀ i, i ≤ k + 2 → f i ∈ A) ∧
      (∀ i, i < k + 2 → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ k + 2 → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) := by

  classical
  let good (n : ℕ) (f : ℕ → α) : Prop :=
    f 0 = s ∧ f 1 = b ∧
      (∀ i, i ≤ n → f i ∈ A) ∧
      (∀ i, i < n → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
  have base : ∃ f, good 1 f := by
    let f : ℕ → α := fun i => if i = 0 then s else b
    refine ⟨f, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = 0
      · simpa only [f, if_pos h] using ms
      · simpa only [f, if_neg h] using mb
    · intro i hi
      have h : i = 0 := by omega
      subst i
      exact e
    · intro i j hj hij
      omega
  have step (n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k+1)
      (h : ∃ f, good n f) : ∃ f, good (n+1) f := by
    obtain ⟨f, f0, f1, ha, he, hf⟩ := h
    have hpv := he (n-1) (by omega)
    rw [show n-1+1 = n by omega] at hpv

    -- Each vertex before the last two edges can exclude at most one choice.
    let common (i : ℕ) : Finset α := N (f i) ∩ N (f n)
    let early : Finset α := (Finset.range (n-2)).biUnion common
    let bad : Finset α := insert (f (n-1)) (common (n-1) ∪ early)
    have hone (i : ℕ) (hi : i ∈ Finset.range (n-2)) : (common i).card ≤ 1 := by
      have hil := Finset.mem_range.mp hi
      have hne := (hf i n (by omega) (by omega)).2
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxi, hxn⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyi, hyn⟩ := Finset.mem_inter.mp hy
      exact thin hne ((mem (f i) x).mp hxi).2 ((mem (f n) x).mp hxn).2
        ((mem (f i) y).mp hyi).2 ((mem (f n) y).mp hyn).2
    have hearly : early.card ≤ n-2 := by
      calc
        early.card ≤ ∑ i ∈ Finset.range (n-2), (common i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.range (n-2), (1 : ℕ) := Finset.sum_le_sum hone
        _ = n-2 := by simp
    have hbad : bad.card ≤ (common (n-1)).card + k := by
      have hi := Finset.card_insert_le (f (n-1)) (common (n-1) ∪ early)
      have hu := Finset.card_union_le (common (n-1)) early
      change bad.card ≤ (common (n-1) ∪ early).card + 1 at hi
      omega
    have hlarge : k+1+(common (n-1)).card ≤ (N (f n)).card :=
      large (f (n-1)) (ha (n-1) (by omega)) (f n) (ha n (by omega)) hpv
    obtain ⟨x, hxn, hxgood⟩ : ∃ x ∈ N (f n), x ∉ bad := by
      by_contra hn'
      have hsub : N (f n) ⊆ bad := by
        intro x hx
        by_contra hx'
        exact hn' ⟨x, hx, hx'⟩
      have hcard := Finset.card_le_card hsub
      omega
    obtain ⟨hxA, hvx⟩ := (mem (f n) x).mp hxn
    have hxp : x ≠ f (n-1) := fun h => hxgood (Finset.mem_insert.mpr (Or.inl h))
    have hpna : ¬ G.Adj (f (n-1)) x := by
      intro hp
      have hx : x ∈ common (n-1) :=
        Finset.mem_inter.mpr ⟨(mem (f (n-1)) x).mpr ⟨hxA, hp⟩, hxn⟩
      exact hxgood (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    have hxf (i : ℕ) (hi : i+1 ≤ n) : ¬ G.Adj (f i) x ∧ f i ≠ x := by
      by_cases hip : i+1 = n
      · have hir : i = n-1 := by omega
        rw [hir]
        exact ⟨hpna, hxp.symm⟩
      have hfi := hf i n (by omega) (by omega)
      refine ⟨?_, fun hix => hfi.1 (hix ▸ hvx.symm)⟩
      intro hix
      by_cases hpp : i+2 = n
      · have hpred := he i (by omega)
        rw [show i+1 = n-1 by omega] at hpred
        exact hxp (thin hfi.2 hpred hpv.symm hix hvx).symm
      · have hxcommon : x ∈ common i :=
          Finset.mem_inter.mpr ⟨(mem (f i) x).mpr ⟨hxA, hix⟩, hxn⟩
        have hxearly : x ∈ early :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hxcommon⟩
        exact hxgood (Finset.mem_insert_of_mem (Finset.mem_union_right _ hxearly))

    let g : ℕ → α := fun i => if i ≤ n then f i else x
    have hold (i : ℕ) (hi : i ≤ n) : g i = f i := if_pos hi
    have hnew : g (n+1) = x := if_neg (by omega)
    refine ⟨g, (hold 0 (by omega)).trans f0, (hold 1 hn).trans f1, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hil : i ≤ n
      · rw [hold i hil]
        exact ha i hil
      · rw [show i = n+1 by omega, hnew]
        exact hxA
    · intro i hi
      by_cases hil : i < n
      · rw [hold i (by omega), hold (i+1) (by omega)]
        exact he i hil
      · rw [show i = n by omega, hold n (by omega), hnew]
        exact hvx
    · intro i j hj hij
      by_cases hjl : j ≤ n
      · rw [hold i (by omega), hold j hjl]
        exact hf i j hjl hij
      · rw [show j = n+1 by omega, hold i (by omega), hnew]
        exact hxf i (by omega)
  have chain (m : ℕ) : m ≤ k+1 → ∃ f, good (m+1) f := by
    induction m with
    | zero =>
      intro _
      exact base
    | succ m ih =>
      intro hm
      exact step (m+1) (by omega) (by omega) (ih (by omega))
  exact chain (k+1) (by omega)

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma exterior_stem (G : SimpleGraph α) (hc : G.Connected) (hr : 3 ≤ G.radius.toNat)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α) (hne : A.Nonempty)
    (two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z) :
    ∃ (q : ℕ → α) (n : ℕ) (s : α), s ∈ A ∧ 1 ≤ n ∧ G.radius.toNat ≤ n + 2 ∧
      (∀ i, i < n → q i ∉ A) ∧
      (∀ i, i + 1 < n → G.Adj (q i) (q (i+1))) ∧
      (∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (q i) (q j) ∧ q i ≠ q j) ∧
      G.Adj (q (n-1)) s ∧
      (∀ i, i + 1 < n → ∀ z ∈ A, ¬ G.Adj (q i) z) ∧
      (∀ z ∈ A, G.Adj (q (n-1)) z → s ≠ z → G.Adj s z) := by
  obtain ⟨c, hcA⟩ := hne
  obtain ⟨y, hy⟩ := turn_radius_witness G hc c
  obtain ⟨s, hsA, hmin⟩ := Finset.exists_min_image A (G.dist y) ⟨c, hcA⟩
  have hclose : G.dist c s ≤ 2 := by
    by_cases he : c = s
    · subst s
      simp
    by_cases hadj : G.Adj c s
    · rw [dist_eq_one_iff_adj.mpr hadj]
      decide
    · obtain ⟨z, _, hcz, hsz⟩ := two c hcA s hsA he hadj
      have htriangle := hc.dist_triangle (u := c) (v := z) (w := s)
      rw [dist_eq_one_iff_adj.mpr hcz, dist_eq_one_iff_adj.mpr hsz.symm] at htriangle
      exact htriangle
  let n := G.dist y s
  have hmin' (a : α) (ha : a ∈ A) : n ≤ G.dist y a := hmin a ha
  have hbound : G.radius.toNat ≤ n + 2 := by
    have htriangle := hc.dist_triangle (u := c) (v := s) (w := y)
    rw [G.dist_comm (u := s) (v := y)] at htriangle
    have hstep : G.dist c y ≤ G.dist c s + n := htriangle
    omega
  have hn : 1 ≤ n := by omega
  obtain ⟨q, _, hqs, hqd, _, hqa⟩ := exists_geodesic2 G hc y s
  change q n = s at hqs
  change ∀ i, i ≤ n → G.dist y (q i) = i at hqd
  change ∀ i, i < n → G.Adj (q i) (q (i + 1)) at hqa
  have qout (i : ℕ) (hi : i < n) : q i ∉ A := by
    intro hqi
    have hmi := hmin' (q i) hqi
    have hdi := hqd i (by omega)
    omega
  have hlast : G.Adj (q (n - 1)) s := by
    have hstep := hqa (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hqs] at hstep
    exact hstep
  refine ⟨q, n, s, hsA, hn, hbound, qout, ?_, ?_, hlast, ?_, ?_⟩
  · intro i hi
    exact hqa i (by omega)
  · intro i j hj hgap
    have hdi := hqd i (by omega)
    have hdj := hqd j (by omega)
    constructor
    · intro hij
      have hstep := dist_le_of_adj G hc (v := y) hij
      omega
    · intro hij
      rw [hij] at hdi
      omega
  · intro i hi z hz hiz
    have hstep := dist_le_of_adj G hc (v := y) hiz
    have hdi := hqd i (by omega)
    have hminz := hmin' z hz
    omega
  · intro z hz haq hsz
    by_contra hszAdj
    obtain ⟨w, hw, hsw, hzw⟩ := two s hsA z hz hsz hszAdj
    have he := thin hsz hlast.symm haq.symm hsw hzw
    exact qout (n - 1) (by omega) (he.symm ▸ hw)

end WowCore

namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma core_three (G : SimpleGraph α) (hc : G.Connected) (hr : 3 ≤ G.radius.toNat)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (hk : 3 ≤ k) (hp : G.path = G.radius.toNat + k)
    (A : Finset α) (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (inc : ∀ v, I v ⊆ A)
    (floorI : ∀ v ∈ A, 2 ≤ (I v).card)
    (dense : k * A.card < ∑ v ∈ A, (I v).card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z := by
  classical
  by_contra bad
  have two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y → ∃ z ∈ A, G.Adj x z ∧ G.Adj y z := by
    intro x mx y my ne na
    by_contra none
    exact bad ⟨x, mx, y, my, ne, na, fun z mz e e' => none ⟨z,mz,e,e'⟩⟩
  have hne : A.Nonempty := by
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp] at dense
    simp at dense
  let N (v : α) := A.filter (G.Adj v)
  have mem (v w : α) : w ∈ N v ↔ w ∈ A ∧ G.Adj v w := mem_filter
  have sub (v) : I v ⊆ N v := fun w m => (mem v w).mpr ⟨inc v m,hI.1 v w m⟩
  have deg := large_edge G thin A N I mem hI.2 sub floorI two k hk dense
  obtain ⟨q,n,s,ms,hn,hnr,out,qa,qf,hit,early,late⟩ := exterior_stem G hc hr thin A hne two
  have escape : ∃ b ∈ I s, ¬ G.Adj (q (n-1)) b := by
    by_contra! allh
    have small : (I s).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b mb c mc
      exact thin hit.ne (allh b mb) (hI.1 s b mb) (allh c mc) (hI.1 s c mc)
    have := floorI s ms
    omega
  obtain ⟨b,mb,miss⟩ := escape
  obtain ⟨f,h0,h1,inside,fa,ff⟩ := grow_arm G thin A N mem k hk deg s b ms
    (inc s mb) (hI.1 s b mb)
  have long : n + (k + 2 + 1 - 0) ≤ G.path := by
    refine glue G q n hn f 0 (k+2) (Nat.zero_le _) qa qf (fun j _ => fa j)
      (fun i j _ => ff i j) ?_ ?_ ?_
    · rwa [h0]
    · intro i j hi _ hj apart
      by_cases he : i+1 < n
      · exact early i he (f j) (inside j hj)
      rw [show i = n-1 by omega]
      have pos : 0 < j := apart.resolve_left he
      by_cases one : j = 1
      · rwa [one, h1]
      have far := ff 0 j hj (by omega)
      rw [h0] at far
      exact fun e => far.1 (late (f j) (inside j hj) e far.2)
    · intro i j hi _ hj e
      exact out i hi (e.symm ▸ inside j hj)
  omega

end WowCore

-- Combine the two metric estimates, the independence bound and connectedness.
namespace WowCore

variable {α : Type} [Fintype α] [DecidableEq α]

lemma localized_core [Nonempty α] (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (hp : G.path = G.radius.toNat + k)
    (hr : 3 ≤ G.radius.toNat) (hk : 3 ≤ k)
    (hpr : 2 * G.radius.toNat - 1 ≤ G.path)
    (bad : (k : ℝ) < SimpleGraph.l G) :
    ∃ (A : Finset α) (I : α → Finset α), A.Nonempty ∧
      ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) ∧ (∀ v, I v ⊆ A) ∧
      (k * A.card < ∑ v ∈ A, (I v).card) ∧
      (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) ∧
      (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) ∧
      (∀ x ∈ A, k < 2 * (I x).card) ∧
      (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) ∧
      (∀ x ∈ A, ∀ y, G.dist x y ≤ G.radius.toNat + 7) ∧
      (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) ∧
      (∀ T : Finset α, T ⊆ A → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T) := by
  classical
  obtain ⟨A, I, hi, inc, dense, hmin, hm⟩ := minimum_witness G k bad
  have ne : A.Nonempty := by
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp] at dense
    simp at dense
  have score : k * A.card < ∑ v ∈ A, (I v ∩ A).card := by
    rw [sum_congr rfl (g := fun v => (I v).card) (fun v _ => by
      rw [inter_eq_left.mpr (inc v)])]
    exact dense
  have minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card :=
    fun T st => hmin T st I hi
  have floorI := independent_floor G thin k A I hi inc dense hmin hm
  have diameter := core_distance G hc thin I hi k A score minimal hp hpr
  have ecc := core_eccentricity G hc thin I hi k A score minimal hp hr
  have far := core_three G hc hr thin k hk hp A I hi inc (by
    intro v mv
    have := floorI v mv
    omega) dense
  refine ⟨A,I,ne,hi,inc,dense,hmin,hm,floorI,diameter,ecc,far,?_⟩
  intro T ta tn cl
  by_contra ns
  have m := minimal T ⟨ta, ns⟩
  have cut := cut_score G I hi k A score minimal T ta tn
  have zero (v : α) (mv : v ∈ T) : ((A \ T).filter (G.Adj v)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨mw, e⟩ := mem_filter.mp hw
    obtain ⟨ma, nt⟩ := mem_sdiff.mp mw
    exact nt (cl v mv w ma e)
  rw [sum_congr rfl (g := fun v => (I v ∩ T).card)
    (fun v mv => by rw [zero v mv, card_empty, Nat.mul_zero, add_zero])] at cut
  exact (not_lt_of_ge m) cut

end WowCore

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 α _ _ _ G hc sq hr hgap hpr _ _ _
  have thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b →
      G.Adj y b → a = b := by
    intro x y a b ne xa ya xb yb
    by_contra ab
    exact sq ⟨x, a, y, b, xa.ne, ne, xb.ne, ya.ne.symm, ab, yb.ne, xa, ya.symm, yb, xb.symm⟩
  let k := G.path - G.radius.toNat
  have hp : G.path = G.radius.toNat + k := by omega
  have hk : 3 ≤ k := by omega
  have bound : G.l ≤ (k : ℝ) := by
    by_cases eq : k = 3
    · rw [eq]
      exact_mod_cast h1 G hc thin hr hpr (by omega)
    refine le_of_not_gt fun bad => ?_
    obtain ⟨A, I, ne, hi, inc, dense, mini, mx, fl, diam, ecc, far, cl⟩ :=
      WowCore.localized_core G hc thin k hp hr hk hpr bad
    have total : k * Fintype.card α < ∑ v, indepNeighborsCard G v :=
      lt_of_not_ge fun h => (not_lt_of_ge (WowCore.mean_of_sum G k h)) bad
    apply (not_le_of_gt dense)
    by_cases r3 : G.radius.toNat = 3
    · by_cases k4 : k = 4
      · exact h2 G hc thin k A I r3 k4 hp hpr ne hi inc mini mx fl diam ecc far cl
      · exact h3 G hc thin k A I r3 (by omega) hp hpr total ne hi inc mini mx fl diam ecc far cl
    · exact h4 G hc thin k A I (by omega) (by omega) hp hpr total ne hi inc mini mx fl diam ecc far cl
  rw [hp, Nat.cast_add]
  exact add_le_add le_rfl bound

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2
