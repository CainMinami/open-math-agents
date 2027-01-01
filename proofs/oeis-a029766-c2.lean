import OMAStatements.S_oeis_a029766_c2

open OMA.S_oeis_a029766_c2 OMA.S_oeis_a029766_c2.Shape

namespace A029766

private theorem positive_nodes (t : Shape) : 0 < t.nodes := by
  cases t <;> simp [nodes]

private theorem bounded_finite (n : ℕ) : {t : Shape | t.nodes ≤ n}.Finite := by
  induction n with
  | zero =>
    exact Set.finite_empty.subset (fun t ht => (positive_nodes t).not_ge ht |>.elim)
  | succ n ih =>
    refine ((Set.finite_singleton leaf).union ((ih.image unary).union
      ((ih.prod ih).image (fun p => binary p.1 p.2)))).subset ?_
    rintro (_ | t | ⟨l, r⟩) h
    · exact Or.inl rfl
    · change t.nodes + 1 ≤ n + 1 at h
      exact Or.inr (Or.inl ⟨t, Nat.le_of_succ_le_succ h, rfl⟩)
    · change l.nodes + r.nodes + 1 ≤ n + 1 at h
      exact Or.inr (Or.inr ⟨(l, r), ⟨show l.nodes ≤ n by omega,
        show r.nodes ≤ n by omega⟩, rfl⟩)

def shapes (n : ℕ) : Set Shape := {t | t.nodes = n}

private theorem shapes_finite (n : ℕ) : (shapes n).Finite :=
  (bounded_finite n).subset fun _ h => le_of_eq h

private theorem labelled (n : ℕ) :
    Nat.card (UnaryBinary n) = n.factorial * (shapes n).ncard := by
  unfold UnaryBinary
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin, Nat.mul_comm]
  rfl

/-!
What the right hand side counts. In the binary-tree interpretation in
A040039 (Wiseman, 2018), remove the external leaves. A vertex with one
remaining child is unary. Two remaining children must have identical
shapes. Conversely, restore missing leaves to obtain a full binary tree
on 2n+1 vertices. Thus the following condition is on shapes before
labelling. We prove the count directly from the A033485 recurrence.
-/

def uniform : Shape → Prop
  | .leaf => True
  | .unary t => uniform t
  | .binary l r => l = r ∧ uniform l

def uniformShapes (n : ℕ) : Set Shape := {t | t.nodes = n ∧ uniform t}

private theorem uniform_finite (n : ℕ) : (uniformShapes n).Finite :=
  (shapes_finite n).subset fun _ h => h.1

private def twin (t : Shape) : Shape := binary t t

private theorem uniform_one : uniformShapes 1 = {leaf} := by
  ext t
  cases t with
  | leaf => simp [uniformShapes, nodes, uniform]
  | unary t => simp [uniformShapes, nodes, (positive_nodes t).ne']
  | binary l r =>
    have := positive_nodes l
    simp [uniformShapes, nodes, this.ne']

private theorem uniform_even (k : ℕ) :
    uniformShapes (2*k+2) = unary '' uniformShapes (2*k+1) := by
  ext t
  cases t with
  | leaf => simp [uniformShapes, nodes]
  | unary t => simp [uniformShapes, nodes, uniform]
  | binary l r =>
    simp only [uniformShapes, Set.mem_ofPred_eq, nodes, uniform, Set.mem_image]
    constructor
    · rintro ⟨h, rfl, _⟩
      omega
    · rintro ⟨_, _, h⟩
      cases h

private theorem uniform_odd (k : ℕ) :
    uniformShapes (2*k+3) =
      unary '' uniformShapes (2*k+2) ∪ twin '' uniformShapes (k+1) := by
  ext t
  cases t with
  | leaf => simp [uniformShapes, nodes, twin]
  | unary t => simp [uniformShapes, nodes, uniform, twin]
  | binary l r =>
    simp only [uniformShapes, Set.mem_ofPred_eq, nodes, uniform, Set.mem_union,
      Set.mem_image, twin]
    constructor
    · rintro ⟨h, rfl, hu⟩
      exact Or.inr ⟨l, ⟨by omega, hu⟩, rfl⟩
    · rintro (⟨_, _, h⟩ | ⟨t, ⟨ht, hu⟩, h⟩)
      · cases h
      · cases h
        exact ⟨by omega, rfl, hu⟩

private theorem even_count (k : ℕ) :
    (uniformShapes (2*k+2)).ncard = (uniformShapes (2*k+1)).ncard := by
  rw [uniform_even, Set.ncard_image_of_injective _ (fun _ _ h => unary.inj h)]

private theorem odd_count (k : ℕ) :
    (uniformShapes (2*k+3)).ncard =
      (uniformShapes (2*k+2)).ncard + (uniformShapes (k+1)).ncard := by
  have hd : Disjoint (unary '' uniformShapes (2*k+2)) (twin '' uniformShapes (k+1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  have hi : Function.Injective twin := fun _ _ h => (binary.inj h).1
  rw [uniform_odd, Set.ncard_union_eq hd ((uniform_finite _).image _)
    ((uniform_finite _).image _), Set.ncard_image_of_injective _ hi,
    Set.ncard_image_of_injective _ (fun _ _ h => unary.inj h)]

theorem uniform_count (n : ℕ) : (uniformShapes (n+1)).ncard = a040039 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [uniform_one, Set.ncard_singleton, a040039, a033485.eq_def]
      decide
    | succ n =>
      by_cases he : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
        rw [even_count, ih (2*k) (by omega)]
        unfold a040039
        congr 1
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
        rw [odd_count, ih (2*k+1) (by omega), ih k (by omega)]
        unfold a040039
        rw [show (2*k+1+1)/2+1 = k+2 by omega, a033485.eq_def (k+2),
          if_neg (by omega), show (2*k+1)/2+1 = k+2-1 by omega,
          show (k+2)/2 = k/2+1 by omega]

theorem uniform_labelled (n : ℕ) (hn : 0 < n) :
    Nat.card (↥(uniformShapes n) × Equiv.Perm (Fin n)) =
      n.factorial * a040039 (n-1) := by
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin, Nat.card_coe_set_eq, Nat.mul_comm,
    ← uniform_count, Nat.sub_add_cancel hn]

/-- The proposed values, including the conventional zero for the empty size. -/
private def proposed (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorial * a040039 (n-1)

/-- The complete A029766 table at the time of the review. -/
theorem published_values : (List.range 20).map proposed =
    [0, 1, 2, 12, 48, 360, 2160, 25200, 201600, 2540160, 25401600,
     399168000, 4790016000, 80951270400, 1133317785600, 23538138624000,
     376610217984000, 8180810846208000, 147254595231744000, 3649353012264960000] := by
  decide +kernel

private theorem one_node {t : Shape} (h : t.nodes = 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | unary t => have := positive_nodes t; simp [nodes, this.ne'] at h
  | binary l r => have := positive_nodes l; simp [nodes, this.ne'] at h

private theorem two_nodes {t : Shape} (h : t.nodes = 2) : t = unary leaf := by
  cases t with
  | leaf => contradiction
  | unary t => exact congrArg unary (one_node (Nat.succ.inj h))
  | binary l r =>
    have := positive_nodes l
    have := positive_nodes r
    simp only [nodes] at h
    omega

private theorem small_uniform (t : Shape) (h : t.nodes ≤ 3) : uniform t := by
  induction t with
  | leaf => trivial
  | unary t ih =>
    simp only [nodes] at h
    exact ih (by omega)
  | binary l r _ _ =>
    have := positive_nodes l
    have := positive_nodes r
    simp only [nodes] at h
    rw [one_node (t := l) (by omega), one_node (t := r) (by omega)]
    exact ⟨rfl, trivial⟩

theorem small_count (n : ℕ) (hn : 0 < n) (hs : n ≤ 3) :
    Nat.card (UnaryBinary n) = n.factorial * a040039 (n-1) := by
  have e : shapes n = uniformShapes n :=
    Set.Subset.antisymm (fun t ht => ⟨ht, small_uniform t (le_trans (le_of_eq ht) hs)⟩)
      (fun _ h => h.1)
  rw [labelled, e, ← uniform_count, Nat.sub_add_cancel hn]

/-- The two orders of a leaf and a two-node chain are exactly the extra shapes. -/
private theorem four_shapes :
    shapes 4 = insert (binary leaf (unary leaf))
      (insert (binary (unary leaf) leaf) (uniformShapes 4)) := by
  apply Set.Subset.antisymm
  · intro t ht
    change t.nodes = 4 at ht
    cases t with
    | leaf => contradiction
    | unary t =>
      exact Or.inr (Or.inr ⟨ht, small_uniform t (by simp only [nodes] at ht; omega)⟩)
    | binary l r =>
      have := positive_nodes l
      have := positive_nodes r
      simp only [nodes] at ht
      rcases show (l.nodes = 1 ∧ r.nodes = 2) ∨ (l.nodes = 2 ∧ r.nodes = 1) by omega with h | h
      · rw [one_node h.1, two_nodes h.2]
        exact Or.inl rfl
      · rw [two_nodes h.1, one_node h.2]
        exact Or.inr (Or.inl rfl)
  · rintro t (rfl | rfl | ht)
    · rfl
    · rfl
    · exact ht.1

theorem four_count : Nat.card (UnaryBinary 4) = 96 := by
  have h₁ : binary leaf (unary leaf) ∉
      insert (binary (unary leaf) leaf) (uniformShapes 4) := by
    simp [uniformShapes, uniform]
  have h₂ : binary (unary leaf) leaf ∉ uniformShapes 4 := by
    simp [uniformShapes, uniform]
  rw [labelled, four_shapes, Set.ncard_insert_of_notMem h₁ ((uniform_finite 4).insert _),
    Set.ncard_insert_of_notMem h₂ (uniform_finite 4), uniform_count 3]
  decide +kernel

/-- Add any number of unary ancestors to the first asymmetric fork. -/
private theorem extra_shape (k : ℕ) :
    ∃ t : Shape, t.nodes = k + 4 ∧ ¬uniform t := by
  induction k with
  | zero => exact ⟨binary leaf (unary leaf), rfl, by simp [uniform]⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    exact ⟨unary t, by simp [nodes, ht, Nat.add_assoc], h⟩

theorem strict_count (n : ℕ) (hn : 4 ≤ n) :
    n.factorial * a040039 (n-1) < Nat.card (UnaryBinary n) := by
  obtain ⟨t, ht, h⟩ := extra_shape (n-4)
  rw [Nat.sub_add_cancel hn] at ht
  have hs : uniformShapes n ⊂ shapes n :=
    ⟨fun _ hx => hx.1, fun back => h (back (show t ∈ shapes n from ht)).2⟩
  rw [labelled, ← uniform_count, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  exact Nat.mul_lt_mul_of_pos_left (Set.ncard_lt_ncard hs (shapes_finite n))
    (Nat.factorial_pos _)

end A029766

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766_c2.main) := by
  intro h
  exact (A029766.strict_count 4 le_rfl).ne' (h 4 (by decide))
