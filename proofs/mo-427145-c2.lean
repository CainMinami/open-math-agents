import OMAStatements.S_mo_427145_c2

namespace OMA.S_mo_427145_c2

variable {α : Type} {μ : ℕ}

private theorem removePoint (x : α) (n : ℕ) (T : Set α)
    (ht : HasSize (n+1) T) (hx : x ∈ T) :
    ∃ U, HasSize n U ∧ x ∉ U ∧ T = insert x U := by
  induction n generalizing T with
  | zero =>
    obtain ⟨a, U, hu, ha, rfl⟩ := ht
    change U = ∅ at hu
    subst U
    change x = a ∨ False at hx
    exact hx.elim (fun h => h.symm ▸ ⟨∅, rfl, ha, rfl⟩) False.elim
  | succ n ih =>
    obtain ⟨a, U, hu, ha, rfl⟩ := ht
    change x = a ∨ x ∈ U at hx
    cases hx with
    | inl e => subst x; exact ⟨U, hu, ha, rfl⟩
    | inr h =>
      obtain ⟨V, hv, hnx, rfl⟩ := ih U hu h
      refine ⟨insert a V, ⟨a, V, hv, fun h => ha (Or.inr h), rfl⟩, ?_, ?_⟩
      · intro h'
        exact Or.elim h' (fun e => ha (Or.inl (Eq.symm e))) hnx
      · funext y
        exact propext (or_left_comm)

private theorem pigeon (em : ∀ P : Prop, P ∨ ¬ P) (f : ℕ → Fin μ)
    (k N : ℕ) (bound : ∀ n, N ≤ n → (f n).val < k) :
    ∃ i, ∀ b : ℕ, ∃ n, b ≤ n ∧ f n = i := by
  induction k generalizing N with
  | zero => exact False.elim (Nat.not_lt_zero _ (bound N (Nat.le_refl N)))
  | succ k ih =>
    cases em (∃ b : ℕ, ∀ n, b ≤ n → (f n).val ≠ k) with
    | inl h =>
      obtain ⟨b, hb⟩ := h
      apply ih (N+b)
      intro n hn
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ
        (bound n (Nat.le_trans (Nat.le_add_right N b) hn)))
        (hb n (Nat.le_trans (Nat.le_add_left b N) hn))
    | inr h =>
      have freq : ∀ b : ℕ, ∃ n, b ≤ n ∧ (f n).val = k := by
        intro b
        cases em (∃ n, b ≤ n ∧ (f n).val = k) with
        | inl yes => exact yes
        | inr no => exact False.elim (h ⟨b, fun n hn he => no ⟨n, hn, he⟩⟩)
      obtain ⟨m, _, hm⟩ := freq 0
      refine ⟨f m, fun b => ?_⟩
      obtain ⟨n, hn, he⟩ := freq b
      exact ⟨n, hn, Fin.ext (he.trans hm.symm)⟩

private theorem leastHit (em : ∀ P : Prop, P ∨ ¬ P) (P : ℕ → Prop)
    (n : ℕ) (hn : P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases em (∃ k, k < n ∧ P k) with
    | inl h =>
      obtain ⟨k, hk, hp⟩ := h
      exact ih k hk hp
    | inr h => exact ⟨n, hn, fun k hp => Nat.le_of_not_lt (fun hk => h ⟨k, hk, hp⟩)⟩

private theorem escape (em : ∀ P : Prop, P ∨ ¬ P) (f : ℕ → α)
    (sep : ∀ i j, i < j → f i ≠ f j) (l : List α) :
    ∃ b : ℕ, ∀ n, b ≤ n → f n ∉ l := by
  induction l with
  | nil => exact ⟨0, fun _ _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    cases em (∃ i, f i = a) with
    | inl h =>
      obtain ⟨i, rfl⟩ := h
      refine ⟨b + (i+1), fun n hn h => ?_⟩
      exact (List.mem_cons.mp h).elim
        (fun e => sep i n (Nat.le_trans (Nat.le_add_left (i+1) b) hn) e.symm)
        (hb n (Nat.le_trans (Nat.le_add_right b (i+1)) hn))
    | inr h =>
      exact ⟨b, fun n hn he => (List.mem_cons.mp he).elim
        (fun e => h ⟨n, e⟩) (hb n hn)⟩

private def Coloring (S : Set α) (n μ : ℕ) :=
  ∀ T : Set α, HasSize n T → T ⊆ S → Fin μ

private structure Stage {S : Set α} {n : ℕ} (c : Coloring S (n+1) μ) where
  point : α
  rest : Set α
  shade : Fin μ
  inside : point ∈ S
  sub : rest ⊆ S
  big : Large rest
  fresh : point ∉ rest
  good : ∀ (U : Set α) (hu : HasSize n U) (hs : U ⊆ rest),
    c (insert point U) ⟨point, U, hu, fun h => fresh (hs h), rfl⟩
      (by
        intro y hy
        exact Or.elim hy (fun e : y = point => e.symm ▸ inside) (fun h => sub (hs h))) = shade

private theorem ramsey (em : ∀ P : Prop, P ∨ ¬ P) (dc : DependentChoice)
    (n : ℕ) (S : Set α) (hS : Large S) (c : Coloring S n μ) :
    ∃ (H : Set α) (i : Fin μ) (hs : H ⊆ S), Large H ∧
      ∀ (T : Set α) (ht : HasSize n T) (h : T ⊆ H),
        c T ht (fun _ hx => hs (h hx)) = i := by
  induction n generalizing S with
  | zero =>
    refine ⟨S, c ∅ rfl (fun _ h => False.elim h), fun _ h => h, hS, ?_⟩
    intro T ht _
    change T = ∅ at ht
    subst T
    rfl
  | succ n ih =>
    have thin : ∀ A : Set α, A ⊆ S → Large A →
        ∃ s : Stage c, s.point ∈ A ∧ s.rest ⊆ A := by
      intro A ha big
      obtain ⟨x, hx, _⟩ := big []
      let B : Set α := {y | y ∈ A ∧ y ≠ x}
      have hb : Large B := by
        intro l
        obtain ⟨y, hy, out⟩ := big (x :: l)
        exact ⟨y, ⟨hy, fun e => out (List.mem_cons.mpr (Or.inl e))⟩,
          fun h => out (List.mem_cons.mpr (Or.inr h))⟩
      let d : Coloring B n μ := fun U hu hs =>
        c (insert x U) ⟨x, U, hu, fun h => (hs h).2 rfl, rfl⟩
          (by
            intro y hy
            exact Or.elim hy (fun e : y = x => e.symm ▸ ha hx) (fun h => ha (hs h).1))
      obtain ⟨R, i, hr, large, good⟩ := ih B hb d
      exact ⟨⟨x, R, i, ha hx, fun _ h => ha (hr h).1, large,
        fun h => (hr h).2 rfl, good⟩, hx, fun _ h => (hr h).1⟩
    let rel := fun s t : Stage c => t.point ∈ s.rest ∧ t.rest ⊆ s.rest
    obtain ⟨start, _⟩ := thin S (fun _ h => h) hS
    obtain ⟨f, _, step⟩ := dc (Stage c) rel (fun s => thin s.rest s.sub s.big) start
    have nested : ∀ i j : ℕ, i ≤ j → (f j).rest ⊆ (f i).rest := by
      intro i j hij
      induction hij with
      | refl => exact fun _ h => h
      | @step k _ hk => exact fun _ h => hk ((step k).2 h)
    have later : ∀ i j : ℕ, i < j → (f j).point ∈ (f i).rest := by
      intro i j hij
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero i hij)
      | succ k => exact nested i k (Nat.le_of_lt_succ hij) (step k).1
    obtain ⟨i, freq⟩ := pigeon em (fun j => (f j).shade) μ 0 (fun j _ => (f j).shade.isLt)
    let H : Set α := {x | ∃ j, (f j).shade = i ∧ (f j).point = x}
    have sub : H ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := hx
      exact (f j).inside
    refine ⟨H, i, sub, ?_, ?_⟩
    · intro l
      have sep : ∀ j k, j < k → (f j).point ≠ (f k).point := by
        intro j k hjk e
        exact (f j).fresh (e.symm ▸ later j k hjk)
      obtain ⟨b, hb⟩ := escape em (fun j => (f j).point) sep l
      obtain ⟨j, hj, he⟩ := freq b
      exact ⟨(f j).point, ⟨j, he, rfl⟩, hb j hj⟩
    · intro T ht h
      have hit : ∃ j, (f j).shade = i ∧ (f j).point ∈ T := by
        obtain ⟨x, U, _, _, e⟩ := ht
        obtain ⟨j, hj, he⟩ := h (show x ∈ T from e.symm ▸ Or.inl rfl)
        exact ⟨j, hj, by rw [he, e]; exact Or.inl rfl⟩
      obtain ⟨j, hj⟩ := hit
      obtain ⟨m, ⟨hm, hp⟩, first⟩ :=
        leastHit em (fun k => (f k).shade = i ∧ (f k).point ∈ T) j hj
      obtain ⟨U, hu, fresh, rfl⟩ := removePoint (f m).point n T ht hp
      have rest : U ⊆ (f m).rest := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := h (Or.inr hy)
        have le := first k ⟨hk, Or.inr hy⟩
        exact later m k (Nat.lt_of_le_of_ne le (fun e => fresh (e.symm ▸ hy)))
      exact ((f m).good U hu rest).trans hm

end OMA.S_mo_427145_c2

open OMA.S_mo_427145_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_427145_c2.main := by
  intro em dc α S hS r μ _ _ c
  obtain ⟨H, i, sub, large, good⟩ :=
    ramsey em dc r S hS (μ := μ) (fun T ht _ => c ⟨T, ht⟩)
  exact ⟨H, i, sub, large, fun t h => good t.val t.property h⟩

-- #print axioms OMA.solution reports only propext and Quot.sound.
