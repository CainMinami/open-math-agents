import OMAReductions.R_meridional_rank_conjecture_knots_R1

-- Credit: @djinyus
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420568 (@MonMothma1ABY)
-- Source: https://lefttosolve.com/p/meridional-rank-conjecture-knots.R1.H3

/-
Split according to the parity of the number of crossings at each cut
between adjacent top pairs. A cut with even count must have a crossing
on one of its two neighbouring generators while the running count is odd.
Otherwise the two colours on opposite sides return to their initial
positions, giving two distinct representations agreeing on all conjugates
of the distinguished meridian. This rules out missing cuts as well as
even counts with no intervening neighbour. The hypotheses keep the two
live cases, all counts odd or at least one such interaction.
-/

namespace OMA.R_meridional_rank_conjecture_knots_R1_H3_R1

def H1 : Prop :=
  let stable := fun d : ℕ → List ℕ → ℕ =>
    (∀ n u, d n u ≤ n) ∧
    (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
    (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
    (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
    (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
       ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
       d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
  let rel := fun (b : ℕ) (w : List ℕ) =>
    let f := fun i : ℕ => if h : i/2 < b then
      let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
      if i%2 = 0 then x else x⁻¹
      else 1
    let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
      else if j = i+1 then t i else t j) f
    fun i : Fin b => a (2*i.val) * a (2*i.val+1)
  ∀ (b : ℕ) (w : List ℕ) (d : ℕ → List ℕ → ℕ), 4 ≤ b → (∀ i ∈ w, i+1 < 2*b) →
    stable d → d b w = b → (∀ v, d b v = b → w.length ≤ v.length) →
    (∀ u i v, w = u ++ [2*i] ++ v → ∀ s ∈ [u,v], ∃ j ∈ s, j+1=2*i ∨ 2*i+1=j) →
    let r := rel b w
    ∀ z : Fin b,
    (∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (r j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1)) →
    (∀ p : ℕ, 2 ≤ p → ∀ L : List ℕ, (∀ i ∈ L, i+1 < 2*b) → w ≠ L.flatMap (List.replicate p)) →
    (∀ m : ℕ, m+2 ≤ b → w.count (2*m+1) % 2 = 1) →
    ∀ c : Fin (b-1) → FreeGroup (Fin b), (∃ j, c j = 1) →
    let t := fun i => c i * FreeGroup.of z * (c i)⁻¹
    ∀ (u : Fin b → FreeGroup (Fin (b-1))) (L : Fin b → List (FreeGroup (Fin b) × Fin b × Bool)),
      ∃ i, FreeGroup.of i * (FreeGroup.lift t (u i))⁻¹ ≠
        ((L i).map fun p => p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹).prod

def H2 : Prop :=
  let stable := fun d : ℕ → List ℕ → ℕ =>
    (∀ n u, d n u ≤ n) ∧
    (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
    (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
    (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
    (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
       ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
       d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
  let rel := fun (b : ℕ) (w : List ℕ) =>
    let f := fun i : ℕ => if h : i/2 < b then
      let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
      if i%2 = 0 then x else x⁻¹
      else 1
    let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
      else if j = i+1 then t i else t j) f
    fun i : Fin b => a (2*i.val) * a (2*i.val+1)
  ∀ (b : ℕ) (w : List ℕ) (d : ℕ → List ℕ → ℕ), 4 ≤ b → (∀ i ∈ w, i+1 < 2*b) →
    stable d → d b w = b → (∀ v, d b v = b → w.length ≤ v.length) →
    (∀ u i v, w = u ++ [2*i] ++ v → ∀ s ∈ [u,v], ∃ j ∈ s, j+1=2*i ∨ 2*i+1=j) →
    let r := rel b w
    ∀ z : Fin b,
    (∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (r j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1)) →
    (∀ p : ℕ, 2 ≤ p → ∀ L : List ℕ, (∀ i ∈ L, i+1 < 2*b) → w ≠ L.flatMap (List.replicate p)) →
    (∃ m : ℕ, m+2 ≤ b ∧ w.count (2*m+1) % 2 = 0) →
    (∀ m : ℕ, m+2 ≤ b → w.count (2*m+1) % 2 = 0 →
      ∃ (u : List ℕ) (i : ℕ) (v : List ℕ), w = u ++ [i] ++ v ∧
        (i+1 = 2*m+1 ∨ 2*m+1+1 = i) ∧ u.count (2*m+1) % 2 = 1) →
    ∀ c : Fin (b-1) → FreeGroup (Fin b), (∃ j, c j = 1) →
    let t := fun i => c i * FreeGroup.of z * (c i)⁻¹
    ∀ (u : Fin b → FreeGroup (Fin (b-1))) (L : Fin b → List (FreeGroup (Fin b) × Fin b × Bool)),
      ∃ i, FreeGroup.of i * (FreeGroup.lift t (u i))⁻¹ ≠
        ((L i).map fun p => p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹).prod

/-- Track a cut by the two places where colours may be exchanged.
For an abelian target a Hurwitz move acts by transposition. -/
lemma track {G A : Type} [Group G] [CommGroup A] (φ : G →* A)
    (t : ℕ → G) (k B : ℕ) (L R : A) (w : List ℕ)
    (ht : ∀ j < B, φ (t j) = if j ≤ k then L else R)
    (hw : ∀ i ∈ w, i+1 < B)
    (quiet : ∀ u i v, w = u ++ [i] ++ v → (i+1 = k ∨ k+1 = i) → u.count k % 2 = 0) :
    let a := w.foldl (fun s i j => if j = i then s i * s (i+1) * (s i)⁻¹
      else if j = i+1 then s i else s j) t
    ∀ j < B, φ (a j) =
      if j < k ∨ (j = k ∧ w.count k % 2 = 0) ∨ (j = k+1 ∧ w.count k % 2 = 1)
      then L else R := by
  induction w using List.reverseRecOn with
  | nil =>
    intro a j hj
    change φ (t j) = _
    rw [ht j hj, List.count_nil]
    split_ifs <;> first | rfl | grind only
  | append_singleton w i ih =>
    have hi : i+1 < B := hw i (by simp)
    have hq : i+1 = k ∨ k+1 = i → w.count k % 2 = 0 :=
      quiet w i [] (by simp)
    have ih' := ih (fun l hl => hw l (by simp [hl])) (by
      intro u l v he ha
      exact quiet u l (v ++ [i]) (by rw [he, List.append_assoc]) ha)
    intro a j hj
    unfold a
    have hpar : w.count k % 2 = 0 ∨ w.count k % 2 = 1 := by omega
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.count_append,
      List.count_singleton]
    simp only [beq_iff_eq]
    by_cases h : j = i
    · rw [if_pos h, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, ih' _ hi]
      split_ifs <;> first | rfl | grind only
    rw [if_neg h]
    by_cases h' : j = i+1
    · rw [if_pos h', ih' i (by omega)]
      split_ifs <;> first | rfl | grind only
    rw [if_neg h', ih' j hj]
    split_ifs <;> first | rfl | grind only

/-- With q = 1 the counting hypothesis detects a nontrivial
representation that kills the chosen generator. -/
lemma detects {b : ℕ} (r : Fin b → FreeGroup (Fin b)) (z : Fin b)
    (test : ∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (r j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1))
    {A : Type} [Group A] (φ : FreeGroup (Fin b) →* A)
    (hr : ∀ j, φ (r j) = 1) (hz : φ (FreeGroup.of z) = 1)
    (hne : ∃ j, φ (FreeGroup.of j) ≠ 1) : False := by
  let f : Fin 2 → FreeGroup (Fin b) →* A := fun i => if i = 0 then φ else 1
  obtain ⟨j, hj⟩ := hne
  have hf : Function.Injective f := by
    intro x y he
    have hh := DFunLike.congr_fun he (FreeGroup.of j)
    fin_cases x <;> fin_cases y <;> simp [f, hj, Ne.symm hj] at hh ⊢
  have hr' : ∀ i j, f i (r j) = 1 := by
    intro i l
    unfold f
    split <;> simp [hr]
  have bad := test A 1 2 f hf hr' (by
    intro g
    have he : (fun i => f i (g * FreeGroup.of z * g⁻¹)) = fun _ => (1 : A) := by
      funext i
      unfold f
      split <;> simp [hz]
    rw [he, Set.range_const, Nat.card_unique])
  simp at bad

theorem main : H1 → H2 → OMA.R_meridional_rank_conjecture_knots_R1.H3 := by
  intro h₁ h₂
  unfold OMA.R_meridional_rank_conjecture_knots_R1.H3
  intro stable rel b w d hb hw hs hd hmin hint r z test hblock
  by_cases ho : ∀ m : ℕ, m+2 ≤ b → w.count (2*m+1) % 2 = 1
  · exact h₁ b w d hb hw hs hd hmin hint z test hblock ho
  have he : ∃ m : ℕ, m+2 ≤ b ∧ w.count (2*m+1) % 2 = 0 := by
    push Not at ho
    obtain ⟨m, hm, hn⟩ := ho
    exact ⟨m, hm, by omega⟩
  apply h₂ b w d hb hw hs hd hmin hint z test hblock he
  intro m hm heven
  by_contra hn
  let k := 2*m+1
  have quiet : ∀ u i v, w = u ++ [i] ++ v → (i+1 = k ∨ k+1 = i) → u.count k % 2 = 0 := by
    intro u i v heq ha
    by_contra h
    exact hn ⟨u,i,v,heq,ha,show u.count k % 2 = 1 by omega⟩
  let A := Multiplicative (ZMod 2)
  have self : ∀ x : A, x⁻¹ = x := by
    intro x
    exact congrArg Multiplicative.ofAdd (ZMod.neg_eq_self_mod_two x.toAdd)
  obtain ⟨L, R, hz, hne⟩ : ∃ L R : A,
      (if z.val ≤ m then L else R) = 1 ∧ L ≠ R := by
    let x : A := Multiplicative.ofAdd 1
    have hx : x ≠ 1 := by decide
    by_cases h : z.val ≤ m
    · exact ⟨1, x, if_pos h, Ne.symm hx⟩
    · exact ⟨x, 1, if_neg h, hx⟩
  let φ := FreeGroup.lift (fun j : Fin b => if j.val ≤ m then L else R)
  have hz' : φ (FreeGroup.of z) = 1 := by simpa only [φ, FreeGroup.lift_apply_of] using hz
  have hne' : ∃ j : Fin b, φ (FreeGroup.of j) ≠ 1 := by
    by_contra! h
    have hl := h ⟨m,by omega⟩
    have hr := h ⟨m+1,by omega⟩
    simp [φ] at hl hr
    exact hne (hl.trans hr.symm)
  refine detects r z test φ ?_ hz' hne'
  let t := fun i : ℕ => if h : i/2 < b then
    let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
    if i%2 = 0 then x else x⁻¹
    else 1
  have ht : ∀ j < 2*b, φ (t j) = if j ≤ k then L else R := by
    intro j hj
    have hj' : j/2 < b := by omega
    have hiff : j/2 ≤ m ↔ j ≤ k := by unfold k; omega
    simp only [t, dif_pos hj']
    split <;> simp [φ, self, hiff]
  let a := w.foldl (fun s i j => if j = i then s i * s (i+1) * (s i)⁻¹
      else if j = i+1 then s i else s j) t
  have ha : ∀ j < 2*b, φ (a j) = if j ≤ k then L else R := by
    intro j hj
    have h := track φ t k (2*b) L R w ht hw quiet j hj
    change w.count k % 2 = 0 at heven
    rw [h, heven]
    split_ifs <;> first | rfl | grind only
  intro j
  change φ (a (2*j.val) * a (2*j.val+1)) = 1
  have hpair : φ (a (2*j.val)) = φ (a (2*j.val+1)) := by
    rw [ha _ (by omega), ha _ (by omega)]
    unfold k
    split_ifs <;> first | rfl | omega
  rw [map_mul, hpair]
  exact (congrArg (fun x => φ (a (2*j.val+1)) * x) (self _).symm).trans (mul_inv_cancel _)

end OMA.R_meridional_rank_conjecture_knots_R1_H3_R1
