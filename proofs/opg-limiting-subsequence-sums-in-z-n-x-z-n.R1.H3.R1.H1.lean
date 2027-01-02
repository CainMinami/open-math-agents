import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H3_R1

/-!
Step opg-limiting-subsequence-sums-in-z-n-x-z-n.R1.H3.R1.H1
Credit: @djinyus

Olson's bound D(Z_n x Z_n) <= 2n - 1 for every n >= 1, by induction on the prime factors of n.
Chevalley-Warning gives zero-sum subsets modulo a prime p, and a subset of size at most p among 3p - 2 terms.
From 2pm - 1 terms one extracts 2m - 1 disjoint subsets with sums divisible by p, divides by p, and uses the bound for m.
-/
namespace Ols
open Finset

theorem cw (p : ℕ) [Fact p.Prime] {κ ι : Type} [Fintype κ] [DecidableEq ι] (s : Finset ι) (f : κ → ι → ℤ)
    (h : Fintype.card κ * (p - 1) < #s) : ∃ t ⊆ s, t.Nonempty ∧ ∀ k, (p : ℤ) ∣ ∑ i ∈ t, f k i := by
  classical
  have hp : p.Prime := Fact.out
  let F : κ → MvPolynomial s (ZMod p) := fun k =>
    ∑ i : s, MvPolynomial.C ((f k i : ℤ) : ZMod p) * MvPolynomial.X i ^ (p - 1)
  have hd : ∀ k, (F k).totalDegree ≤ p - 1 := by
    intro k
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
  have hs : ∑ k, (F k).totalDegree < Fintype.card s := by
    refine (sum_le_sum fun k _ => hd k).trans_lt ?_
    simpa using h
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hs
  let x₀ : {x : s → ZMod p // ∀ k, MvPolynomial.eval x (F k) = 0} := ⟨0, by
    intro k
    simp [F, Nat.sub_eq_zero_iff_le, hp.one_lt]⟩
  have hc : 1 < Fintype.card {x : s → ZMod p // ∀ k, MvPolynomial.eval x (F k) = 0} :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨x₀⟩) hdvd)
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hc x₀
  refine ⟨(univ.filter fun i : s => x i ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.2
  · rw [map_nonempty]
    by_contra h0
    apply hne
    apply Subtype.ext
    funext i
    by_contra hi
    exact h0 ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sum_map, Int.cast_sum, sum_filter]
    have h1 := hx k
    simp only [F, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at h1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
    by_cases hi : x i = 0
    · simp [hi, Nat.sub_eq_zero_iff_le, hp.one_lt]
    · simp [hi, ZMod.pow_card_sub_one_eq_one hi]

theorem L2 (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ) (h : 2 * p - 1 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  have hp : p.Prime := Fact.out
  have := hp.one_lt
  obtain ⟨t, h1, h2, h3⟩ := cw p s ![a, b] (by rw [Fintype.card_fin]; omega)
  exact ⟨t, h1, h2, by simpa using h3 0, by simpa using h3 1⟩

theorem short (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ) (h : 3 * p - 2 ≤ #s) :
    ∃ t ⊆ s, t.Nonempty ∧ #t ≤ p ∧ (p : ℤ) ∣ ∑ i ∈ t, a i ∧ (p : ℤ) ∣ ∑ i ∈ t, b i := by
  have hp : p.Prime := Fact.out
  have h2p := hp.two_le
  obtain ⟨s', hs', hc⟩ := exists_subset_card_eq h
  obtain ⟨t, h1, h2, h3⟩ := cw p s' ![a, b, fun _ => 1] (by rw [Fintype.card_fin]; omega)
  have ha : (p : ℤ) ∣ ∑ i ∈ t, a i := by simpa using h3 0
  have hb : (p : ℤ) ∣ ∑ i ∈ t, b i := by simpa using h3 1
  have ht : (p : ℤ) ∣ (#t : ℤ) := by simpa using h3 2
  rw [Int.natCast_dvd_natCast] at ht
  have h4 := card_le_card h1
  obtain ⟨c, hcc⟩ := ht
  have hc3 : c < 3 := by
    by_contra hh
    have := Nat.mul_le_mul_left p (not_lt.mp hh)
    omega
  have hpos := h2.card_pos
  by_cases c2 : c = 2
  · subst c2
    obtain ⟨t', ht', hct⟩ := exists_subset_card_eq (show 2 * p - 1 ≤ #t by omega)
    obtain ⟨u, u1, u2, u3, u4⟩ := L2 p t' a b hct.ge
    have ut := u1.trans ht'
    have cu := card_le_card u1
    have cs := card_sdiff_add_card_eq_card ut
    by_cases hu : #u ≤ p
    · exact ⟨u, ut.trans (h1.trans hs'), u2, hu, u3, u4⟩
    · refine ⟨t \ u, sdiff_subset.trans (h1.trans hs'), card_pos.mp (by omega), by omega, ?_, ?_⟩
      · have := sum_sdiff (f := a) ut
        exact (Int.dvd_iff_dvd_of_dvd_add (this ▸ ha)).mpr u3
      · have := sum_sdiff (f := b) ut
        exact (Int.dvd_iff_dvd_of_dvd_add (this ▸ hb)).mpr u4
  · refine ⟨t, h1.trans hs', h2, ?_, ha, hb⟩
    have : c ≤ 1 := by omega
    have := Nat.mul_le_mul_left p this
    omega

theorem extract (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (a b : ι → ℤ) : ∀ (k : ℕ) (s : Finset ι),
    k * p + (2 * p - 1) ≤ #s → ∃ F : Finset (Finset ι), #F = k + 1 ∧ (F : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ u ∈ F, u ⊆ s ∧ u.Nonempty ∧ (p : ℤ) ∣ ∑ i ∈ u, a i ∧ (p : ℤ) ∣ ∑ i ∈ u, b i := by
  have hp : p.Prime := Fact.out
  have h2p := hp.two_le
  intro k
  induction k with
  | zero =>
    intro s h
    obtain ⟨t, h1, h2, h3, h4⟩ := L2 p s a b (by omega)
    refine ⟨{t}, by simp, by simp, ?_⟩
    intro u hu
    rw [mem_singleton.mp hu]; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro s h
    rw [add_mul, one_mul] at h
    obtain ⟨t, h1, h2, hc, h3, h4⟩ := short p s a b (by omega)
    have cs := card_sdiff_add_card_eq_card h1
    obtain ⟨F, f1, f2, f3⟩ := ih (s \ t) (by omega)
    have dis : ∀ u ∈ F, Disjoint t u := fun u hu =>
      disjoint_of_subset_right (f3 u hu).1 disjoint_sdiff
    have nt : t ∉ F := fun hh => h2.ne_empty (disjoint_self.mp (dis t hh))
    refine ⟨insert t F, by rw [card_insert_of_notMem nt, f1], ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using nt)]
      exact ⟨f2, fun u hu => dis u hu⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨h1, h2, h3, h4⟩
      · exact ⟨(f3 u hu).1.trans sdiff_subset, (f3 u hu).2⟩

def Dav (n : ℕ) : Prop := 0 < n → ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ), 2 * n - 1 ≤ #s →
  ∃ t ⊆ s, t.Nonempty ∧ (n : ℤ) ∣ ∑ i ∈ t, a i ∧ (n : ℤ) ∣ ∑ i ∈ t, b i

theorem dav (n : ℕ) : Dav n := by
  induction n using induction_on_primes with
  | zero => intro h; omega
  | one =>
    intro _ ι _ s a b h
    exact ⟨s, Subset.refl _, card_pos.mp (by omega), by simp, by simp⟩
  | prime_mul p m hp ih =>
    intro hpos ι _ s a b h
    have : Fact p.Prime := ⟨hp⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_left hpos
    have e : (2 * m - 2) * p + (2 * p - 1) = 2 * (p * m) - 1 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := hp.two_le
      have h3 : (2 * (m' + 1) - 2) * p = 2 * (p * m') := by
        rw [show 2 * (m' + 1) - 2 = 2 * m' by omega]; ring
      rw [h3, mul_add, mul_one]; omega
    obtain ⟨F, f1, f2, f3⟩ := extract p a b (2 * m - 2) s (by omega)
    obtain ⟨G, g1, g2, g3, g4⟩ := ih hm (Finset ι) F (fun u => (∑ i ∈ u, a i) / p) (fun u => (∑ i ∈ u, b i) / p) (by omega)
    have key : ∀ c : ι → ℤ, (∀ u ∈ F, (p : ℤ) ∣ ∑ i ∈ u, c i) → (m : ℤ) ∣ ∑ u ∈ G, (∑ i ∈ u, c i) / p →
        ((p * m : ℕ) : ℤ) ∣ ∑ i ∈ G.biUnion id, c i := by
      intro c hc hd
      rw [sum_biUnion (f2.subset (by simpa using g1))]
      have : ∑ u ∈ G, ∑ i ∈ id u, c i = p * ∑ u ∈ G, (∑ i ∈ u, c i) / p := by
        rw [mul_sum]
        exact sum_congr rfl fun u hu => (Int.mul_ediv_cancel' (hc u (g1 hu))).symm
      rw [this, Nat.cast_mul]
      exact mul_dvd_mul_left _ hd
    refine ⟨G.biUnion id, biUnion_subset.mpr fun u hu => (f3 u (g1 hu)).1, ?_,
      key a (fun u hu => (f3 u hu).2.2.1) g3, key b (fun u hu => (f3 u hu).2.2.2) g4⟩
    obtain ⟨u, hu⟩ := g2
    obtain ⟨i, hi⟩ := (f3 u (g1 hu)).2.1
    exact ⟨i, mem_biUnion.mpr ⟨u, hu, hi⟩⟩

theorem fin (n : ℕ) (hn : 0 < n) (c : Fin (2 * n - 1) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (2 * n - 1)), I.Nonempty ∧ ∑ i ∈ I, c i = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t, _, h2, h3, h4⟩ := dav n hn _ univ (fun i => ((c i).1.val : ℤ)) (fun i => ((c i).2.val : ℤ)) (by simp)
  refine ⟨t, h2, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3 h4
  refine Prod.ext ?_ ?_
  · simpa [Prod.fst_sum] using h3
  · simpa [Prod.snd_sum] using h4
end Ols

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H3_R1.H1 := by
  intro n hn _ b
  obtain ⟨I, hI, h⟩ := Ols.fin n (by omega) b
  simp only [OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨I, ⟨Finset.subset_univ _, hI⟩, h⟩
