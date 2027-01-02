import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3

-- Credit: @Qwert-ly

/-!
# Separating internal cycles from matching cuts

The first hypothesis supplies two disjoint strong layers inside each block.
The second asks for a coloring of the matching arcs that meets every
nontrivial directed block cut in both colors.

Arc resilience forces at least k incoming and outgoing matching arcs at
each block whenever there are at least two blocks. Uniqueness of matching
arcs between ordered pairs of blocks then forces at least three blocks.

The final construction colors the internal layers independently and uses
the matching cut condition to propagate reachability between blocks.
-/

namespace OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3_H2_R1

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)

def H1 : Prop :=
  ∀ (k N : ℕ) [NeZero N] (hk : 2 ≤ k), 2 * k ≤ N →
    let jump (i : Fin k) (a : Bool × Fin N) : Bool × Fin N :=
      let d := Fin.ofNat N (2 * i.val)
      if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)
    let j (i : Fin 2) := Fin.castLE hk i
    (∀ a, jump (j 0) a ≠ jump (j 1) a) ∧
      ∀ i : Fin 2, IsStrong fun a b => jump (j i) a = b

def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (N : ℕ) [NeZero N],
    max (2 * k) (Fintype.card V) ≤ N →
    3 ≤ Fintype.card V →
    let W := V × Bool × Fin N
    let jump (i : Fin k) (a : Bool × Fin N) : Bool × Fin N :=
      let d := Fin.ofNat N (2 * i.val)
      if a.1 then (false, a.2 - d + 1) else (true, a.2 + d)
    ∀ M : W → W → Prop,
      (∀ x y, M x y → x.1 ≠ y.1 ∧ x.2.1 = false ∧ y.2.1 = true) →
      (∀ x y z, M x y → M x z → y = z) →
      (∀ x y z, M x z → M y z → x = y) →
      (∀ x y z w, M x y → M z w → x.1 = z.1 → y.1 = w.1 → x = z ∧ y = w) →
      (∀ v : V, ∃ s t : Finset (W × W), k ≤ s.card ∧ k ≤ t.card ∧
        (∀ e ∈ s, M e.1 e.2 ∧ e.1.1 = v) ∧
        (∀ e ∈ t, M e.1 e.2 ∧ e.2.1 = v)) →
      let E := fun x y : W => (x.1 = y.1 ∧ ∃ i, jump i x.2 = y.2) ∨ M x y
      (∀ x y, E x y → ¬ E y x) →
      (∀ F : Finset (W × W), F.card < k → IsStrong fun x y => E x y ∧ (x, y) ∉ F) →
      ∃ m : W → W → Fin 2, ∀ i : Fin 2, ∀ S : Set V,
        S.Nonempty → (∃ v, v ∉ S) →
        ∃ x y : W, M x y ∧ m x y = i ∧ x.1 ∈ S ∧ y.1 ∉ S

section Helpers

private theorem many_crossings {V A : Type} [Fintype V] [Fintype A] {k : ℕ}
    (M E : V × A → V × A → Prop)
    (hE : ∀ x y, E x y → x.1 = y.1 ∨ M x y)
    (hrob : ∀ F : Finset ((V × A) × (V × A)), F.card < k →
      IsStrong fun x y => E x y ∧ (x, y) ∉ F)
    (P : V → Prop) (x y : V × A) (hx : P x.1) (hy : ¬ P y.1) :
    ∃ F : Finset ((V × A) × (V × A)), k ≤ F.card ∧
      ∀ e ∈ F, M e.1 e.2 ∧ P e.1.1 ∧ ¬ P e.2.1 := by
  classical
  let F := Finset.univ.filter fun e : (V × A) × (V × A) =>
    M e.1 e.2 ∧ P e.1.1 ∧ ¬ P e.2.1
  refine ⟨F, ?_, fun e he => (Finset.mem_filter.mp he).2⟩
  by_contra h
  have hp := hrob F (Nat.lt_of_not_ge h) x y
  have stay : ∀ z : V × A,
      Relation.ReflTransGen (fun u v => E u v ∧ (u, v) ∉ F) x z → P z.1 := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ huv ih =>
      rcases hE _ _ huv.1 with heq | hm
      · exact heq ▸ ih
      · by_contra hout
        exact huv.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hm, ih, hout⟩)
  exact hy (stay y hp)

private theorem block_degrees {V A : Type} [Fintype V] [Fintype A]
    [Nontrivial V] {k : ℕ} (a : A)
    (M E : V × A → V × A → Prop)
    (hE : ∀ x y, E x y → x.1 = y.1 ∨ M x y)
    (hrob : ∀ F : Finset ((V × A) × (V × A)), F.card < k →
      IsStrong fun x y => E x y ∧ (x, y) ∉ F) :
    ∀ v : V, ∃ s t : Finset ((V × A) × (V × A)), k ≤ s.card ∧ k ≤ t.card ∧
      (∀ e ∈ s, M e.1 e.2 ∧ e.1.1 = v) ∧
      (∀ e ∈ t, M e.1 e.2 ∧ e.2.1 = v) := by
  intro v
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨s, hs, hs'⟩ :=
    many_crossings M E hE hrob (fun z => z = v) (v, a) (w, a) rfl hw
  obtain ⟨t, ht, ht'⟩ :=
    many_crossings M E hE hrob (fun z => z ≠ v) (w, a) (v, a) hw
      (fun h => h rfl)
  refine ⟨s, t, hs, ht, ?_, ?_⟩
  · intro e he
    exact ⟨(hs' e he).1, (hs' e he).2.1⟩
  · intro e he
    exact ⟨(ht' e he).1, not_not.mp (ht' e he).2.2⟩

private theorem outgoing_card_lt {V A : Type} [Fintype V]
    (M : V × A → V × A → Prop)
    (hloop : ∀ x y, M x y → x.1 ≠ y.1)
    (hpair : ∀ x y z w, M x y → M z w →
      x.1 = z.1 → y.1 = w.1 → x = z ∧ y = w)
    (v : V) (s : Finset ((V × A) × (V × A)))
    (hs : ∀ e ∈ s, M e.1 e.2 ∧ e.1.1 = v) :
    s.card < Fintype.card V := by
  classical
  let dst : (V × A) × (V × A) → V := fun e => e.2.1
  have hinj : Set.InjOn dst (↑s : Set ((V × A) × (V × A))) := by
    intro e he f hf h
    obtain ⟨hem, hev⟩ := hs e he
    obtain ⟨hfm, hfv⟩ := hs f hf
    obtain ⟨h₁, h₂⟩ := hpair _ _ _ _ hem hfm (hev.trans hfv.symm) h
    exact Prod.ext h₁ h₂
  have hsub : s.image dst ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, ?_⟩
    intro hall
    obtain ⟨e, he, hdst⟩ := Finset.mem_image.mp (hall (Finset.mem_univ v))
    obtain ⟨hm, hsrc⟩ := hs e he
    exact hloop _ _ hm (hsrc.trans hdst.symm)
  have hlt := Finset.card_lt_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_univ] at hlt
  exact hlt

private theorem strong_of_block_cuts {V A : Type}
    (R : V × A → V × A → Prop)
    (hblock : ∀ (v : V) (a b : A),
      Relation.ReflTransGen R (v, a) (v, b))
    (hcut : ∀ S : Set V, S.Nonempty → (∃ v, v ∉ S) →
      ∃ x y : V × A, R x y ∧ x.1 ∈ S ∧ y.1 ∉ S) :
    IsStrong R := by
  intro x y
  let S : Set V := {v | ∀ a : A, Relation.ReflTransGen R x (v, a)}
  have hx : x.1 ∈ S := fun a => hblock x.1 x.2 a
  by_contra h
  have hy : y.1 ∉ S := fun hmem => h (hmem y.2)
  obtain ⟨u, v, huv, hu, hv⟩ := hcut S ⟨x.1, hx⟩ ⟨y.1, hy⟩
  apply hv
  intro a
  exact ((hu u.2).tail huv).trans (hblock v.1 v.2 a)

end Helpers

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3.H2 := by
  classical
  intro hlayers hmatching
  obtain ⟨k, hk, hm⟩ := hmatching
  refine ⟨k, hk, ?_⟩
  intro V _ N _ hN W jump M hM hfun hinj hpair E hor hrob
  have hkN : 2 * k ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨hsep, hcycle⟩ := hlayers k N hk hkN
  have hE : ∀ x y : W, E x y → x.1 = y.1 ∨ M x y := by
    intro x y h
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  have hmatch : ∃ m : W → W → Fin 2, ∀ i : Fin 2, ∀ S : Set V,
      S.Nonempty → (∃ v, v ∉ S) →
      ∃ x y : W, M x y ∧ m x y = i ∧ x.1 ∈ S ∧ y.1 ∉ S := by
    rcases subsingleton_or_nontrivial V with hsub | hnon
    · refine ⟨fun _ _ => 0, ?_⟩
      rintro _ S ⟨u, hu⟩ ⟨v, hv⟩
      exact (hv (Subsingleton.elim u v ▸ hu)).elim
    · have hdeg := block_degrees (V := V) (k := k)
        (false, (0 : Fin N)) M E hE hrob
      obtain ⟨v, _, _⟩ := exists_pair_ne V
      obtain ⟨s, _, hs, _, hout, _⟩ := hdeg v
      have hlt := outgoing_card_lt M (fun x y h => (hM x y h).1)
        hpair v s hout
      have hsize : 3 ≤ Fintype.card V :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (hk.trans hs) hlt)
      exact hm V N hN hsize M hM hfun hinj hpair hdeg hor hrob
  obtain ⟨m, hcut⟩ := hmatch
  let j (i : Fin 2) : Fin k := Fin.castLE hk i
  let c (x y : W) : Fin 2 :=
    if x.1 = y.1 then
      if jump (j 0) x.2 = y.2 then 0 else 1
    else m x y
  refine ⟨c, ?_⟩
  intro i
  let R : W → W → Prop := fun x y => E x y ∧ c x y = i
  change IsStrong R
  apply strong_of_block_cuts (V := V) (A := Bool × Fin N) R
  · intro v a b
    have hstep : ∀ p q : Bool × Fin N, jump (j i) p = q →
        R (v, p) (v, q) := by
      rintro p _ rfl
      refine ⟨Or.inl ⟨rfl, j i, rfl⟩, ?_⟩
      dsimp only [c]
      rw [if_pos rfl]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact if_pos rfl
      · exact if_neg (hsep p)
    have hp := hcycle i a b
    induction hp with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hstep _ _ h)
  · intro S hne hproper
    obtain ⟨x, y, hxy, hc, hx, hy⟩ := hcut i S hne hproper
    refine ⟨x, y, ⟨Or.inr hxy, ?_⟩, hx, hy⟩
    unfold c
    rw [if_neg (hM x y hxy).1]
    exact hc

end OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R3_H2_R1
