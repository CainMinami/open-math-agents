import OMAStatements.S_mo_386588_c2

open OMA.S_mo_386588_c2 Finset

private theorem witness (n : ℕ) (A B : Finset ℕ) (cover : Ico 1 n ⊆ A ∪ B)
    (ha : ∀ S ∈ A.powerset, ∑ i ∈ S, i ≠ n)
    (hb : ∀ S ∈ B.powerset, ∑ i ∈ S, i ≠ n) : Can n 2 := by
  refine ⟨fun i => if i ∈ A then 0 else 1, ?_⟩
  intro S hs b h
  by_cases e : b = 0
  · apply ha S
    apply mem_powerset.mpr
    intro i hi
    by_contra hn
    simpa [hn, e] using h i hi
  · apply hb S
    apply mem_powerset.mpr
    intro i hi
    exact (mem_union.mp (cover (hs hi))).resolve_left fun hiA =>
      e (by simpa [hiA] using (h i hi).symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem small (n : ℕ) (l : 3 ≤ n) (u : n ≤ 11) : Can n 2 := by
  interval_cases n
  · exact witness 3 {1} {2} (by decide) (by decide) (by decide)
  · exact witness 4 {1, 2} {3} (by decide) (by decide) (by decide)
  · exact witness 5 {1, 2} {3, 4} (by decide) (by decide) (by decide)
  · exact witness 6 {1, 2} {3, 4, 5} (by decide) (by decide) (by decide)
  · exact witness 7 {1, 2, 3} {4, 5, 6} (by decide) (by decide) (by decide)
  · exact witness 8 {1, 2, 3} {4, 5, 6, 7} (by decide) (by decide) (by decide)
  · exact witness 9 {1, 3, 4, 7} {8, 2, 5, 6} (by decide) (by decide) (by decide)
  · exact witness 10 {8, 1, 3, 4} {2, 5, 6, 7, 9} (by decide) (by decide) (by decide)
  · exact witness 11 {1, 3, 4, 5, 9} {2, 6, 7, 8, 10} (by decide) (by decide) (by decide)

private theorem large (n : ℕ) (hn : 12 ≤ n) : ¬ Can n 2 := by
  rintro ⟨c, h⟩
  have triple (a b d : ℕ) (ha : 0 < a) (hab : a < b) (hbd : b < d)
      (hs : a + b + d = n) (e : c a = c b) (f : c b = c d) : False := by
    apply h {a,b,d} (by simp [Finset.subset_iff]; omega) (c d)
      (by simp [e, f])
    simp [ne_of_lt hab, ne_of_lt hbd, ne_of_lt (hab.trans hbd), ← Nat.add_assoc, hs]
  have add (a b : ℕ) (ha : 0 < a) (hab : a < b) (hs : 2 * (a+b) < n)
      (e : c a = c b) : c (a+b) = c b := by
    let d := n - (a+b)
    have hd : a+b < d := by unfold d; omega
    have sum : a+b+d = n := by unfold d; omega
    have x : c b ≠ c d := fun f => triple a b d ha hab (by omega) sum e f
    have y : c (a+b) ≠ c d := by
      intro f
      apply h {a+b,d} (by simp [Finset.subset_iff]; omega) (c d) (by simp [f])
      simp [ne_of_lt hd, sum]
    omega
  have h12 : c 1 = c 2 → c 3 = c 2 := add 1 2 (by decide) (by decide) (by omega)
  have h13 : c 1 = c 3 → c 4 = c 3 := add 1 3 (by decide) (by decide) (by omega)
  have h14 : c 1 = c 4 → c 5 = c 4 := add 1 4 (by decide) (by decide) (by omega)
  have h23 : c 2 = c 3 → c 5 = c 3 := add 2 3 (by decide) (by decide) (by omega)
  have run (k : ℕ) (lo : 3 ≤ k) (hi : 2*k < n) : c k = c 3 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k ≤ 5
      · interval_cases k <;> omega
      by_cases he : c 1 = c 3
      · have p := ih (k-1) (by omega) (by omega) (by omega)
        have q := add 1 (k-1) (by omega) (by omega) (by omega) (he.trans p.symm)
        rwa [show 1+(k-1) = k by omega, p] at q
      · have p := ih (k-2) (by omega) (by omega) (by omega)
        have q := add 2 (k-2) (by omega) (by omega) (by omega) (by omega)
        rwa [show 2+(k-2) = k by omega, p] at q
  have finish (a b d : ℕ) (ha : 3 ≤ a) (ab : a < b) (bd : b < d)
      (hd : 2*d < n) (s : a+b+d = n) : False :=
    triple a b d (by omega) ab bd s
      ((run a ha (by omega)).trans (run b (by omega) (by omega)).symm)
      ((run b (by omega) (by omega)).trans (run d (by omega) hd).symm)
  by_cases hodd : n % 2 = 1
  · exact finish 3 (n/2-2) (n/2) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact finish 3 (n/2-2) (n/2-1) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_386588_c2.main := by
  intro n hn
  constructor
  · intro h
    constructor
    · by_contra! he
      have one : Can n 1 := by
        refine ⟨fun _ => 0, ?_⟩
        intro S hs b _
        have sub : S ⊆ ({1} : Finset ℕ) := by
          intro i hi
          have := mem_Ico.mp (hs hi)
          simp only [mem_singleton]
          omega
        have bound := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) sub
        simp only [sum_singleton] at bound
        by_cases e : n = 1
        · subst n
          simp at hs
          simp [hs]
        omega
      have : 2 ≤ (1 : ℕ) := h.2 (show 1 ∈ {r | Can n r} from one)
      omega
    · by_contra! he
      exact large n (by omega) h.1
  · rintro ⟨l,u⟩
    refine ⟨small n l u, ?_⟩
    rintro r ⟨c,h⟩
    by_contra! hr
    have e : c 1 = c (n-1) := by omega
    apply h {1,n-1} (by simp [Finset.subset_iff]; omega) (c (n-1)) (by simp [e])
    simp [show 1 ≠ n-1 by omega]
    omega
