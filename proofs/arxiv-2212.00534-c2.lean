import OMAStatements.S_arxiv_2212_00534_c2
import Mathlib

/-!
Proof of arxiv-2212.00534-c2. Source of the argument: J. Borga, E. Gwynne, M. Park, On the geometry of uniform
meandric systems, Section 6 (https://arxiv.org/abs/2212.00534), reorganised so that it uses no planar topology, no
pointwise ergodic theorem and no second Borel-Cantelli lemma.

Plan. Let `u` and `d` be the involutions of `ℤ` given by the upper arcs and by the uncut lower arcs (`d` fixes the cut
ends), and `τ = d ∘ u`. (1) Re-rooting the coins at the next cut end preserves the law given that `0` is a cut end,
and is mixing (`push`, `mix`). (2) If a cut end had an infinite `τ`-orbit with positive probability, the number of
such ends among the first `k` would be of order `k` in mean square, but it is at most the number of upper arcs which
leave the corresponding interval, and this is a small multiple of `k` with probability bounded below at arbitrarily
large scales (maximal inequality for `L`, central limit theorem for `R`) (`A0_null`). (3) Two cuts which no orbit
crosses are at an even distance; mixing at odd times shows that such cuts do not exist (`X0_null`). (4) Hence there
are orbits joining cut ends on the two sides of any window; a parity count of the vertices of such an orbit replaces
the Jordan curve theorem and encloses the component of a given point in a finite set (`shield`, `closed`).
-/

open OMA.S_arxiv_2212_00534_c2 MeasureTheory ProbabilityTheory

namespace Det

lemma even_nofix (X : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ x, f (f x) = x) (hX : ∀ x ∈ X, f x ∈ X)
    (hne : ∀ x ∈ X, f x ≠ x) : X.card % 2 = 0 := by
  have h : ∑ x ∈ X, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => f a) ?_ ?_ ?_ ?_
    · intro a _; decide
    · intro a ha _; exact hne a ha
    · intro a ha; exact hX a ha
    · intro a _; exact hf a
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact Nat.even_iff.mp ((ZMod.natCast_eq_zero_iff_even).mp h)

lemma card_fix (X : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ x, f (f x) = x) (hX : ∀ x ∈ X, f x ∈ X) :
    X.card % 2 = (X.filter (fun x => f x = x)).card % 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := X) (fun x => f x = x)
  have h2 : (X.filter (fun x => ¬ f x = x)).card % 2 = 0 := by
    apply even_nofix _ f hf
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hX x hx.1, ?_⟩
      rw [hf]; exact fun h => hx.2 h.symm
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  omega

structure Sys (u d : ℤ → ℤ) : Prop where
  uu : ∀ x, u (u x) = x
  une : ∀ x, u x ≠ x
  unc : ∀ x a, x < a → a < u x → x < u a ∧ u a < u x
  dd : ∀ x, d (d x) = x
  dnc : ∀ x a, x < a → a < d x → x < d a ∧ d a < d x ∧ d a ≠ a

def tau (u d : ℤ → ℤ) (x : ℤ) : ℤ := d (u x)

def Orb (u d : ℤ → ℤ) (x : ℤ) : Set ℤ :=
  {y | ∃ n : ℕ, y = (tau u d)^[n] x ∨ y = u ((tau u d)^[n] x)}

variable {u d : ℤ → ℤ}

lemma orb_self (x : ℤ) : x ∈ Orb u d x := ⟨0, Or.inl rfl⟩

lemma orb_it (x : ℤ) (n : ℕ) : (tau u d)^[n] x ∈ Orb u d x := ⟨n, Or.inl rfl⟩

lemma orb_u (h : Sys u d) {f y : ℤ} (hy : y ∈ Orb u d f) : u y ∈ Orb u d f := by
  obtain ⟨n, rfl | rfl⟩ := hy
  · exact ⟨n, Or.inr rfl⟩
  · exact ⟨n, Or.inl (h.uu _)⟩

lemma orb_d (h : Sys u d) {f y : ℤ} (hf : d f = f) (hy : y ∈ Orb u d f) : d y ∈ Orb u d f := by
  obtain ⟨n, rfl | rfl⟩ := hy
  · cases n with
    | zero => exact ⟨0, Or.inl hf⟩
    | succ n =>
      refine ⟨n, Or.inr ?_⟩
      rw [Function.iterate_succ_apply']
      exact h.dd _
  · refine ⟨n + 1, Or.inl ?_⟩
    rw [Function.iterate_succ_apply']; rfl

lemma orb_min {f : ℤ} {K : Set ℤ} (hf : f ∈ K) (hu : ∀ x ∈ K, u x ∈ K) (hd : ∀ x ∈ K, d x ∈ K) :
    Orb u d f ⊆ K := by
  have key : ∀ n : ℕ, (tau u d)^[n] f ∈ K := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact hd _ (hu _ ih)
  rintro y ⟨n, rfl | rfl⟩
  · exact key n
  · exact hu _ (key n)

lemma orb_sym (h : Sys u d) {f g x : ℤ} (hf : d f = f) (hg : d g = g)
    (hxf : x ∈ Orb u d f) (hxg : x ∈ Orb u d g) : g ∈ Orb u d f := by
  by_contra hc
  have : Orb u d g ⊆ (Orb u d f)ᶜ := by
    apply orb_min hc
    · intro y hy hy'
      apply hy
      have := orb_u h hy'
      rwa [h.uu] at this
    · intro y hy hy'
      apply hy
      have := orb_d h hf hy'
      rwa [h.dd] at this
  exact this hxg hxf

lemma orb_fin {f : ℤ} (hp : f ∈ Function.periodicPts (tau u d)) : (Orb u d f).Finite := by
  obtain ⟨N, hN, hp⟩ := hp
  have h1 : (Set.range (fun n : Fin N => (tau u d)^[(n : ℕ)] f)).Finite := Set.finite_range _
  refine (h1.union (h1.image u)).subset ?_
  have key : ∀ n : ℕ, (tau u d)^[n] f ∈ Set.range (fun n : Fin N => (tau u d)^[(n : ℕ)] f) := by
    intro n
    exact ⟨⟨n % N, Nat.mod_lt _ hN⟩, hp.iterate_mod_apply n⟩
  rintro y ⟨n, rfl | rfl⟩
  · exact Or.inl (key n)
  · exact Or.inr ⟨_, key n, rfl⟩

lemma orb_fix (h : Sys u d) {f y : ℤ} (hy : y ∈ Orb u d f) (hdy : d y = y) :
    ∃ n : ℕ, y = (tau u d)^[n] f := by
  obtain ⟨n, hn | hn⟩ := hy
  · exact ⟨n, hn⟩
  · refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', tau, ← hn, hdy]

lemma tau_d (h : Sys u d) (n : ℕ) (x : ℤ) : (tau u d)^[n] (d ((tau u d)^[n] x)) = d x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    simp only [tau, h.dd, h.uu]

lemma tau_two (h : Sys u d) {f : ℤ} (hf : d f = f) {n : ℕ}
    (hn : d ((tau u d)^[n] f) = (tau u d)^[n] f) : (tau u d)^[n + n] f = f := by
  have := tau_d h n f
  rw [hn, hf] at this
  rw [Function.iterate_add_apply]; exact this

lemma orb_two (h : Sys u d) {f g k : ℤ} (hf : d f = f) (hp : f ∈ Function.periodicPts (tau u d))
    (hg : g ∈ Orb u d f) (hk : k ∈ Orb u d f) (hdg : d g = g) (hdk : d k = k)
    (hgf : g ≠ f) (hkf : k ≠ f) : g = k := by
  set N := Function.minimalPeriod (tau u d) f with hN
  have hNpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts hp
  have key : ∀ g, g ∈ Orb u d f → d g = g → g ≠ f → ∃ m, m + m = N ∧ g = (tau u d)^[m] f := by
    intro g hg hdg hgf
    obtain ⟨n, hn⟩ := orb_fix h hg hdg
    have hn' : g = (tau u d)^[n % N] f := by
      rw [hn]; exact ((Function.isPeriodicPt_minimalPeriod (tau u d) f).iterate_mod_apply n).symm
    have hlt := Nat.mod_lt n hNpos
    have h2 : (tau u d)^[n % N + n % N] f = f := tau_two h hf (by rw [← hn', hdg])
    have h3 : N ∣ n % N + n % N := Function.IsPeriodicPt.minimalPeriod_dvd h2
    have h0 : n % N ≠ 0 := by
      intro h0; rw [h0] at hn'; exact hgf hn'
    refine ⟨n % N, ?_, hn'⟩
    obtain ⟨c, hc⟩ := h3
    have : c = 1 := by
      have h4 : c < 2 := by
        by_contra hcc
        have : N * 2 ≤ N * c := Nat.mul_le_mul_left _ (by omega)
        omega
      have h5 : c ≠ 0 := by rintro rfl; simp at hc; omega
      omega
    rw [this] at hc; omega
  obtain ⟨m, hm, rfl⟩ := key g hg hdg hgf
  obtain ⟨m', hm', rfl⟩ := key k hk hdk hkf
  rw [show m = m' by omega]

def cnt (O : Finset ℤ) (z : ℤ) : ℕ := (O.filter (fun v => v < z)).card

lemma cnt_add (O : Finset ℤ) {z w : ℤ} (hzw : z < w) (hz : z ∉ O) :
    cnt O w = cnt O z + (O.filter (fun v => z < v ∧ v < w)).card := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy v z with h | h | h
      · exact Or.inl ⟨h1, h⟩
      · exact absurd (h ▸ h1) hz
      · exact Or.inr ⟨h1, h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2.trans hzw⟩
      · exact ⟨h1, h3⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

lemma cnt_u (h : Sys u d) {O : Finset ℤ} (hu : ∀ x ∈ O, u x ∈ O) {z : ℤ} (hz : z ∉ O) :
    cnt O (u z) % 2 = cnt O z % 2 := by
  have main : ∀ z, z ∉ O → z < u z → cnt O (u z) % 2 = cnt O z % 2 := by
    intro z hz hlt
    rw [cnt_add O hlt hz]
    have : (O.filter (fun v => z < v ∧ v < u z)).card % 2 = 0 := by
      apply even_nofix _ u h.uu
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hu x hx.1, h.unc z x hx.2.1 hx.2.2⟩
      · intro x _; exact h.une x
    omega
  rcases lt_trichotomy z (u z) with hl | hl | hl
  · exact main z hz hl
  · exact absurd hl.symm (h.une z)
  · have hz' : u z ∉ O := fun hc => hz (by have := hu _ hc; rwa [h.uu] at this)
    have := main (u z) hz' (by rw [h.uu]; exact hl)
    rw [h.uu] at this; exact this.symm

lemma cnt_d (h : Sys u d) {O : Finset ℤ} (hd : ∀ x ∈ O, d x ∈ O) {z : ℤ} (hz : z ∉ O) :
    cnt O (d z) % 2 = cnt O z % 2 := by
  have main : ∀ z, z ∉ O → z < d z → cnt O (d z) % 2 = cnt O z % 2 := by
    intro z hz hlt
    rw [cnt_add O hlt hz]
    have : (O.filter (fun v => z < v ∧ v < d z)).card % 2 = 0 := by
      apply even_nofix _ d h.dd
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have := h.dnc z x hx.2.1 hx.2.2
        exact ⟨hd x hx.1, this.1, this.2.1⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact (h.dnc z x hx.2.1 hx.2.2).2.2
    omega
  rcases lt_trichotomy z (d z) with hl | hl | hl
  · exact main z hz hl
  · rw [← hl]
  · have hz' : d z ∉ O := fun hc => hz (by have := hd _ hc; rwa [h.dd] at this)
    have := main (d z) hz' (by rw [h.dd]; exact hl)
    rw [h.dd] at this; exact this.symm

lemma cnt_fix (h : Sys u d) {O : Finset ℤ} (hd : ∀ x ∈ O, d x ∈ O) {g : ℤ} (hg : g ∉ O)
    (hdg : d g = g) :
    cnt O g % 2 = (O.filter (fun v => v < g ∧ d v = v)).card % 2 := by
  unfold cnt
  rw [card_fix _ d h.dd, Finset.filter_filter]
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hd x hx.1, ?_⟩
  by_contra hc
  rcases lt_or_eq_of_le (not_lt.mp hc) with h1 | h1
  · exact (h.dnc x g hx.2 h1).2.2 hdg
  · apply hg
    have := hd x hx.1
    rwa [← h1] at this

/-- data of a shield -/
lemma two_pts (h : Sys u d) {O : Finset ℤ} {a b g : ℤ} (hab : a < b) (ha : a ∈ O) (hb : b ∈ O)
    (hda : d a = a) (hdb : d b = b) (hfix : ∀ x ∈ O, d x = x → x = a ∨ x = b)
    (hd : ∀ x ∈ O, d x ∈ O) (hg : g ∉ O) (hdg : d g = g) :
    cnt O g % 2 = 1 ↔ a < g ∧ g < b := by
  rw [cnt_fix h hd hg hdg]
  have hga : g ≠ a := by rintro rfl; exact hg ha
  have hgb : g ≠ b := by rintro rfl; exact hg hb
  have e1 : O.filter (fun v => v < g ∧ d v = v) = ({a, b} : Finset ℤ).filter (fun v => v < g) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨hfix v h1 h3, h2⟩
    · rintro ⟨rfl | rfl, h2⟩
      · exact ⟨ha, h2, hda⟩
      · exact ⟨hb, h2, hdb⟩
  rw [e1, Finset.filter_insert, Finset.filter_singleton]
  have hne : a ∉ ({b} : Finset ℤ) := by simp; omega
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem hne]; simp; omega
  · simp; omega
  · omega
  · simp; omega

lemma exists_next (hub : ∀ N : ℤ, ∃ f, N < f ∧ d f = f) (N : ℤ) :
    ∃ f, N < f ∧ d f = f ∧ ∀ x, x < f → d x = x → x ≤ N := by
  obtain ⟨f, hf, hmin⟩ := Int.exists_least_of_bdd (P := fun f => N < f ∧ d f = f)
    ⟨N, fun z hz => hz.1.le⟩ (hub N)
  refine ⟨f, hf.1, hf.2, fun x hx hdx => ?_⟩
  by_contra hc
  have := hmin x ⟨by omega, hdx⟩
  omega

theorem shield (h : Sys u d) (n0 : ℤ) (hub : ∀ N : ℤ, ∃ f, N < f ∧ d f = f)
    (hper : ∀ f, n0 ≤ f → d f = f → f ∈ Function.periodicPts (tau u d))
    (hexp : ∀ f, n0 ≤ f → d f = f → ∃ x < f, ∃ y ≥ f, d x = x ∧ d y = y ∧ y ∈ Orb u d x)
    (z : ℤ) :
    ∃ (O : Finset ℤ) (a b : ℤ), a < b ∧ a ∈ O ∧ b ∈ O ∧ d a = a ∧ d b = b ∧
      (∀ x ∈ O, d x = x → x = a ∨ x = b) ∧ (∀ x ∈ O, u x ∈ O) ∧ (∀ x ∈ O, d x ∈ O) ∧
      z ∉ O ∧ cnt O z % 2 = 1 := by
  classical
  obtain ⟨hi, hhi, hdhi⟩ := hub (max n0 z)
  have hhi1 : n0 < hi := lt_of_le_of_lt (le_max_left _ _) hhi
  have hhi2 : z < hi := lt_of_le_of_lt (le_max_right _ _) hhi
  set K : Set ℤ := {k | hi < k ∧ d k = k ∧ ∃ g ∈ Orb u d k, g ≤ hi ∧ d g = g} with hK
  by_cases hQ : ∃ k ∈ K, ∀ x ∈ Orb u d k, ¬ (z ≤ x ∧ x ≤ hi)
  · obtain ⟨k, ⟨hk1, hk2, g, hg1, hg2, hg3⟩, hk4⟩ := hQ
    have hpk := hper k (by omega) hk2
    have hfin := orb_fin hpk
    have hmem : ∀ x, x ∈ hfin.toFinset ↔ x ∈ Orb u d k := fun x => hfin.mem_toFinset
    have hghi : g ≠ hi := by
      rintro rfl; exact hk4 _ hg1 ⟨hhi2.le, le_refl _⟩
    have hfix : ∀ x ∈ hfin.toFinset, d x = x → x = g ∨ x = k := by
      intro x hx hdx
      by_cases hxk : x = k
      · exact Or.inr hxk
      · exact Or.inl (orb_two h hk2 hpk ((hmem x).mp hx) hg1 hdx hg3 hxk (by omega))
    have hdO : ∀ x ∈ hfin.toFinset, d x ∈ hfin.toFinset := by
      intro x hx; rw [hmem] at hx ⊢; exact orb_d h hk2 hx
    have hiO : hi ∉ hfin.toFinset := by
      rw [hmem]; intro hc; exact hk4 _ hc ⟨hhi2.le, le_refl _⟩
    have hzO : z ∉ hfin.toFinset := by
      rw [hmem]; intro hc; exact hk4 _ hc ⟨le_refl _, hhi2.le⟩
    refine ⟨hfin.toFinset, g, k, by omega, (hmem g).mpr hg1, (hmem k).mpr (orb_self k), hg3, hk2,
      hfix, ?_, hdO, hzO, ?_⟩
    · intro x hx; rw [hmem] at hx ⊢; exact orb_u h hx
    · have h1 := (two_pts h (show g < k by omega) ((hmem g).mpr hg1) ((hmem k).mpr (orb_self k)) hg3 hk2
        hfix hdO hiO hdhi).mpr ⟨by omega, hk1⟩
      rw [cnt_add _ hhi2 hzO] at h1
      have h2 : (hfin.toFinset.filter (fun v => z < v ∧ v < hi)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hc
        rw [hmem] at hx
        exact hk4 x hx ⟨hc.1.le, hc.2.le⟩
      rw [h2] at h1
      simpa using h1
  · exfalso
    push Not at hQ
    choose! φ hφ1 hφ2 using hQ
    have hKfin : K.Finite := by
      refine Set.Finite.of_finite_image ((Set.finite_Icc z hi).subset ?_) (f := φ) ?_
      · rintro _ ⟨k, hk, rfl⟩; exact hφ2 k hk
      · intro k hk k' hk' hkk'
        have h1 := hφ1 k hk
        have h2 := hφ1 k' hk'
        rw [← hkk'] at h2
        obtain ⟨hk1, hk2, g, hg1, hg2, hg3⟩ := hk
        have h3 := orb_sym h hk2 hk'.2.1 h1 h2
        by_contra hne
        have := orb_two h hk2 (hper k (by omega) hk2) h3 hg1 hk'.2.1 hg3 (Ne.symm hne) (by omega)
        have := hk'.1
        omega
    have hKne : K.Nonempty := by
      obtain ⟨f, hf1, hf2, hf3⟩ := exists_next hub hi
      obtain ⟨x, hx, y, hy, hdx, hdy, hxy⟩ := hexp f (by omega) hf2
      refine ⟨y, by omega, hdy, x, ?_, hf3 x hx hdx, hdx⟩
      exact orb_sym h hdy hdx (orb_self y) hxy
    obtain ⟨k, hk, hkmax⟩ := hKfin.exists_maximal hKne
    have hkmax' : ∀ y ∈ K, y ≤ k := by
      intro y hy
      by_contra hc
      have := hkmax hy (by omega)
      omega
    obtain ⟨hk1, hk2, g, hg1, hg2, hg3⟩ := hk
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_next hub k
    obtain ⟨x, hx, y, hy, hdx, hdy, hxy⟩ := hexp f (by omega) hf2
    have hxk := hf3 x hx hdx
    have hyx : x ∈ Orb u d y := orb_sym h hdy hdx (orb_self y) hxy
    have hxhi : hi < x := by
      by_contra hc
      have := hkmax' y ⟨by omega, hdy, x, hyx, by omega, hdx⟩
      omega
    have hpk := hper k (by omega) hk2
    have hxk' : x ≠ k := by
      rintro rfl
      have := orb_two h hk2 hpk hxy hg1 hdy hg3 (by omega) (by omega)
      omega
    have hpy := hper y (by omega) hdy
    have hfin := orb_fin hpy
    have hmem : ∀ w, w ∈ hfin.toFinset ↔ w ∈ Orb u d y := fun w => hfin.mem_toFinset
    have hfix : ∀ w ∈ hfin.toFinset, d w = w → w = x ∨ w = y := by
      intro w hw hdw
      by_cases hwk : w = y
      · exact Or.inr hwk
      · exact Or.inl (orb_two h hdy hpy ((hmem w).mp hw) hyx hdw hdx hwk (by omega))
    have hdO : ∀ x ∈ hfin.toFinset, d x ∈ hfin.toFinset := by
      intro x hx; rw [hmem] at hx ⊢; exact orb_d h hdy hx
    have huO : ∀ x ∈ hfin.toFinset, u x ∈ hfin.toFinset := by
      intro x hx; rw [hmem] at hx ⊢; exact orb_u h hx
    have hkO : k ∉ hfin.toFinset := by
      intro hc; rcases hfix k hc hk2 with h1 | h1 <;> omega
    have hgO : g ∉ hfin.toFinset := by
      intro hc; rcases hfix g hc hg3 with h1 | h1 <;> omega
    have hsub : Orb u d k ⊆ {w | w ∉ hfin.toFinset ∧ cnt hfin.toFinset w % 2 = cnt hfin.toFinset k % 2} := by
      apply orb_min
      · exact ⟨hkO, rfl⟩
      · rintro w ⟨hw1, hw2⟩
        refine ⟨fun hc => hw1 (by have := huO _ hc; rwa [h.uu] at this), ?_⟩
        rw [cnt_u h huO hw1, hw2]
      · rintro w ⟨hw1, hw2⟩
        refine ⟨fun hc => hw1 (by have := hdO _ hc; rwa [h.dd] at this), ?_⟩
        rw [cnt_d h hdO hw1, hw2]
    have h1 := (hsub hg1).2
    have h2 := (two_pts h (show x < y by omega) ((hmem x).mpr hyx) ((hmem y).mpr (orb_self y)) hdx hdy
        hfix hdO hkO hk2).mpr ⟨by omega, by omega⟩
    rw [h2] at h1
    have := (two_pts h (show x < y by omega) ((hmem x).mpr hyx) ((hmem y).mpr (orb_self y)) hdx hdy
        hfix hdO hgO hg3).mp h1
    omega

lemma enum_unique {e e' : ℤ → ℤ} (he : StrictMono e) (he' : StrictMono e')
    (hr : Set.range e = Set.range e') (h0 : e 0 ≤ 0) (h1 : 0 < e 1) (h0' : e' 0 ≤ 0) (h1' : 0 < e' 1) :
    e = e' := by
  have next : ∀ (e e' : ℤ → ℤ), StrictMono e → StrictMono e' → Set.range e = Set.range e' →
      ∀ i, e i = e' i → e (i + 1) ≤ e' (i + 1) := by
    intro e e' he he' hr i hi
    have : e' (i + 1) ∈ Set.range e := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := this
    have h2 : e i < e k := by rw [hk, hi]; exact he' (by omega)
    have h3 := he.lt_iff_lt.mp h2
    rw [← hk]; exact he.monotone (by omega)
  have prev : ∀ (e e' : ℤ → ℤ), StrictMono e → StrictMono e' → Set.range e = Set.range e' →
      ∀ i, e i = e' i → e' (i - 1) ≤ e (i - 1) := by
    intro e e' he he' hr i hi
    have : e' (i - 1) ∈ Set.range e := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := this
    have h2 : e k < e i := by rw [hk, hi]; exact he' (by omega)
    have h3 := he.lt_iff_lt.mp h2
    rw [← hk]; exact he.monotone (by omega)
  have base : ∀ (e e' : ℤ → ℤ), StrictMono e → Set.range e = Set.range e' →
      e 0 ≤ 0 → 0 < e' 1 → e 1 ≤ e' 1 := by
    intro e e' he hr h0 h1'
    have : e' 1 ∈ Set.range e := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := this
    have h2 : e 0 < e k := by omega
    have h3 := he.lt_iff_lt.mp h2
    rw [← hk]; exact he.monotone (by omega)
  have b : e 1 = e' 1 := le_antisymm (base e e' he hr h0 h1') (base e' e he' hr.symm h0' h1)
  funext i
  induction i using Int.induction_on with
  | zero =>
    have h2 := prev e e' he he' hr 1 b
    have h3 := prev e' e he' he hr.symm 1 b.symm
    norm_num at h2 h3; omega
  | succ i ih =>
    exact le_antisymm (next e e' he he' hr _ ih) (next e' e he' he hr.symm _ ih.symm)
  | pred i ih =>
    exact le_antisymm (prev e' e he' he hr.symm _ ih.symm) (prev e e' he he' hr _ ih)

/-- finite closed set containing z -/
theorem closed (h : Sys u d) {O : Finset ℤ} {a b z : ℤ} (hab : a < b) (ha : a ∈ O) (hb : b ∈ O)
    (hda : d a = a) (hdb : d b = b) (hfix : ∀ x ∈ O, d x = x → x = a ∨ x = b)
    (hu : ∀ x ∈ O, u x ∈ O) (hd : ∀ x ∈ O, d x ∈ O) (hz : z ∉ O) (hz1 : cnt O z % 2 = 1) :
    ∃ K : Set ℤ, K.Finite ∧ z ∈ K ∧ (∀ x ∈ K, u x ∈ K) ∧ (∀ x ∈ K, d x ∈ K) ∧
      ∀ e : ℤ → ℤ, StrictMono e → Set.range e = {x | d x = x} → e 0 ≤ 0 → 0 < e 1 →
        ∀ j : ℤ, (e (2 * j - 1) ∈ K ↔ e (2 * j) ∈ K) := by
  classical
  set S : Set ℤ := {w | w ∉ O ∧ cnt O w % 2 = 1} with hS
  have hOeven : O.card % 2 = 0 := even_nofix O u h.uu hu (fun x _ => h.une x)
  have hSfin : S.Finite := by
    obtain ⟨A, hA⟩ := O.bddBelow
    obtain ⟨B, hB⟩ := O.bddAbove
    refine (Set.finite_Icc A B).subset ?_
    rintro w ⟨hw1, hw2⟩
    constructor
    · by_contra hc
      have : O.filter (fun v => v < w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        have := hA hx
        omega
      rw [cnt, this] at hw2; simp at hw2
    · by_contra hc
      have : O.filter (fun v => v < w) = O := by
        rw [Finset.filter_eq_self]
        intro x hx
        have := hB hx
        omega
      rw [cnt, this] at hw2; omega
  have hSu : ∀ x ∈ S, u x ∈ S := by
    rintro w ⟨hw1, hw2⟩
    exact ⟨fun hc => hw1 (by have := hu _ hc; rwa [h.uu] at this), by rw [cnt_u h hu hw1, hw2]⟩
  have hSd : ∀ x ∈ S, d x ∈ S := by
    rintro w ⟨hw1, hw2⟩
    exact ⟨fun hc => hw1 (by have := hd _ hc; rwa [h.dd] at this), by rw [cnt_d h hd hw1, hw2]⟩
  have hSfix : ∀ g, d g = g → (g ∈ S ↔ a < g ∧ g < b) := by
    intro g hdg
    constructor
    · rintro ⟨h1, h2⟩; exact (two_pts h hab ha hb hda hdb hfix hd h1 hdg).mp h2
    · rintro ⟨h1, h2⟩
      have h3 : g ∉ O := by
        intro hc; rcases hfix g hc hdg with h4 | h4 <;> omega
      exact ⟨h3, (two_pts h hab ha hb hda hdb hfix hd h3 hdg).mpr ⟨h1, h2⟩⟩
  by_cases hE : ∃ e : ℤ → ℤ, StrictMono e ∧ Set.range e = {x | d x = x} ∧ e 0 ≤ 0 ∧ 0 < e 1
  · obtain ⟨e, he, hr, he0, he1⟩ := hE
    have hde : ∀ i, d (e i) = e i := by
      intro i
      have : e i ∈ {x | d x = x} := by rw [← hr]; exact ⟨i, rfl⟩
      exact this
    obtain ⟨ia, hia⟩ : a ∈ Set.range e := by rw [hr]; exact hda
    obtain ⟨ib, hib⟩ : b ∈ Set.range e := by rw [hr]; exact hdb
    have hiab : ia < ib := by rw [← he.lt_iff_lt, hia, hib]; exact hab
    have hSi : ∀ i, e i ∈ S ↔ ia < i ∧ i < ib := by
      intro i
      rw [hSfix _ (hde i), ← hia, ← hib, he.lt_iff_lt, he.lt_iff_lt]
    have hOi : ∀ i, e i ∈ O ↔ i = ia ∨ i = ib := by
      intro i
      constructor
      · intro hi
        rcases hfix _ hi (hde i) with h1 | h1
        · left; rw [← hia] at h1; exact he.injective h1
        · right; rw [← hib] at h1; exact he.injective h1
      · rintro (rfl | rfl)
        · rw [hia]; exact ha
        · rw [hib]; exact hb
    have hpar : (ib - ia) % 2 = 1 := by
      have h1 : hSfin.toFinset.card % 2 = 0 := by
        apply even_nofix _ u h.uu
        · intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢; exact hSu x hx
        · intro x _; exact h.une x
      rw [card_fix _ d h.dd (by intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢; exact hSd x hx)] at h1
      have h2 : hSfin.toFinset.filter (fun x => d x = x) = (Finset.Ioo ia ib).image e := by
        ext x
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image]
        constructor
        · rintro ⟨h3, h4⟩
          obtain ⟨i, rfl⟩ : x ∈ Set.range e := by rw [hr]; exact h4
          exact ⟨i, Finset.mem_Ioo.mpr ((hSi i).mp h3), rfl⟩
        · rintro ⟨i, h3, rfl⟩
          exact ⟨(hSi i).mpr (Finset.mem_Ioo.mp h3), hde i⟩
      rw [h2, Finset.card_image_of_injective _ he.injective, Int.card_Ioo] at h1
      omega
    by_cases hia2 : ia % 2 = 0
    · refine ⟨S, hSfin, ⟨hz, hz1⟩, hSu, hSd, ?_⟩
      intro e' he' hr' h0' h1' j
      obtain rfl := enum_unique he he' (hr.trans hr'.symm) he0 he1 h0' h1'
      rw [hSi, hSi]; omega
    · refine ⟨S ∪ O, hSfin.union O.finite_toSet, Or.inl ⟨hz, hz1⟩, ?_, ?_, ?_⟩
      · rintro x (hx | hx)
        · exact Or.inl (hSu x hx)
        · exact Or.inr (hu x hx)
      · rintro x (hx | hx)
        · exact Or.inl (hSd x hx)
        · exact Or.inr (hd x hx)
      intro e' he' hr' h0' h1' j
      obtain rfl := enum_unique he he' (hr.trans hr'.symm) he0 he1 h0' h1'
      simp only [Set.mem_union, hSi, Finset.mem_coe, hOi]
      omega
  · refine ⟨S, hSfin, ⟨hz, hz1⟩, hSu, hSd, ?_⟩
    intro e he hr h0 h1
    exact absurd ⟨e, he, hr, h0, h1⟩ hE

end Det

namespace Arcs

abbrev Om := ℤ × Bool → Bool

lemma sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

lemma walk_zero (s : ℤ → Bool) : walk s 0 = 0 := by simp [walk]

lemma walk_step (s : ℤ → Bool) (x : ℤ) : walk s x - walk s (x - 1) = sgn (s x) := by
  unfold walk
  rcases le_or_gt 1 x with h | h
  · have h1 : Finset.Ioc 0 x = insert x (Finset.Ioc 0 (x - 1)) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ioc x 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    have h3 : Finset.Ioc (x - 1) 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h1, h2, h3, Finset.sum_insert (by simp)]; simp
  · have h1 : Finset.Ioc (x - 1) 0 = insert x (Finset.Ioc x 0) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ioc 0 x = ∅ := Finset.Ioc_eq_empty (by omega)
    have h3 : Finset.Ioc 0 (x - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h1, h2, h3, Finset.sum_insert (by simp)]; simp

/-- a walk with unit steps -/
def Stp (W : ℤ → ℤ) : Prop := ∀ x, W x = W (x - 1) + 1 ∨ W x = W (x - 1) - 1
def Fwd (W : ℤ → ℤ) : Prop := ∀ x N : ℤ, ∃ y, x < y ∧ W y < N
def Bwd (W : ℤ → ℤ) : Prop := ∀ x N : ℤ, ∃ y, y < x ∧ W y < N

lemma stp_walk (s : ℤ → Bool) : Stp (walk s) := by
  intro x
  have := walk_step s x
  rcases sgn_cases (s x) with h | h <;> omega

def Nb (W : ℤ → ℤ) (x y : ℤ) : Prop := Arc W x y ∨ Arc W y x

lemma nb_symm {W : ℤ → ℤ} {x y : ℤ} (h : Nb W x y) : Nb W y x := h.symm

lemma arc_arc {W : ℤ → ℤ} {x y y' : ℤ} (h : Arc W x y) (h' : Arc W x y') : y = y' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases lt_trichotomy y y' with hl | hl | hl
  · have := h3' y h1.le hl; omega
  · exact hl
  · have := h3 y' h1'.le hl; omega

lemma arc_arc' {W : ℤ → ℤ} {x y y' : ℤ} (h : Arc W y x) (h' : Arc W y' x) : y = y' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases lt_trichotomy y y' with hl | hl | hl
  · have := h3 (y' - 1) (by omega) (by omega); omega
  · exact hl
  · have := h3' (y - 1) (by omega) (by omega); omega

lemma arc_ne {W : ℤ → ℤ} {x y y' : ℤ} (h : Arc W x y) (h' : Arc W y' x) : False := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have := h3 x le_rfl h1
  have := h3' (x - 1) (by omega) (by omega)
  omega

lemma nb_uniq {W : ℤ → ℤ} {x y y' : ℤ} (h : Nb W x y) (h' : Nb W x y') : y = y' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact arc_arc h h'
  · exact (arc_ne h h').elim
  · exact (arc_ne h' h).elim
  · exact arc_arc' h h'

lemma nb_ne {W : ℤ → ℤ} {x y : ℤ} (h : Nb W x y) : y ≠ x := by
  rcases h with h | h
  · exact h.1.ne'
  · exact h.1.ne

lemma nb_exists {W : ℤ → ℤ} (hs : Stp W) (hf : Fwd W) (hb : Bwd W) (x : ℤ) : ∃ y, Nb W x y := by
  rcases hs x with h | h
  · obtain ⟨y0, h0, h0'⟩ := hf x (W (x - 1))
    obtain ⟨y, hy, hmin⟩ := Int.exists_least_of_bdd (P := fun y => x ≤ y ∧ W y ≤ W (x - 1))
      ⟨x, fun z hz => hz.1⟩ ⟨y0, h0.le, h0'.le⟩
    have hxy : x < y := by
      rcases lt_or_eq_of_le hy.1 with h1 | h1
      · exact h1
      · rw [← h1] at hy; omega
    have hlt : ∀ z, x ≤ z → z < y → W (x - 1) < W z := by
      intro z h1 h2
      by_contra hc
      have := hmin z ⟨h1, by omega⟩
      omega
    have h1 := hlt (y - 1) (by omega) (by omega)
    have h2 := hs y
    have h3 : W (x - 1) = W y := by have := hy.2; omega
    exact ⟨y, Or.inl ⟨hxy, h3, fun z h4 h5 => by rw [← h3]; exact hlt z h4 h5⟩⟩
  · obtain ⟨y0, h0, h0'⟩ := hb x (W x)
    obtain ⟨y, hy, hmax⟩ := Int.exists_greatest_of_bdd (P := fun y => y ≤ x - 1 ∧ W y ≤ W x)
      ⟨x, fun z hz => by have := hz.1; omega⟩ ⟨y0, by omega, h0'.le⟩
    have hxy : y < x - 1 := by
      rcases lt_or_eq_of_le hy.1 with h1 | h1
      · exact h1
      · rw [h1] at hy; omega
    have hlt : ∀ z, y < z → z ≤ x - 1 → W x < W z := by
      intro z h1 h2
      by_contra hc
      have := hmax z ⟨h2, by omega⟩
      omega
    have h1 := hlt (y + 1) (by omega) (by omega)
    have h2 := hs (y + 1)
    rw [show y + 1 - 1 = y by ring] at h2
    have h3 : W y = W x := by have := hy.2; omega
    exact ⟨y + 1, Or.inr ⟨by omega, by rw [show y + 1 - 1 = y by ring]; exact h3,
      fun z h4 h5 => hlt z (by omega) (by omega)⟩⟩

lemma nb_nested {W : ℤ → ℤ} {x y a c : ℤ} (h : Nb W x y) (hx : x < a) (hy : a < y) (hc : Nb W a c) :
    x < c ∧ c < y := by
  have h' : Arc W x y := by
    rcases h with h | h
    · exact h
    · have := h.1; omega
  obtain ⟨h1, h2, h3⟩ := h'
  rcases hc with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · have e1 := h3 (a - 1) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    by_contra hcc
    rcases lt_or_eq_of_le (not_lt.mp hcc) with h4 | h4
    · have := k3 y hy.le h4; omega
    · rw [← h4] at k2; omega
  · have e1 := h3 a (by omega) (by omega)
    refine ⟨?_, by omega⟩
    by_contra hcc
    rcases lt_or_eq_of_le (not_lt.mp hcc) with h4 | h4
    · have := k3 (x - 1) (by omega) (by omega); omega
    · rw [h4] at k2; omega

open Classical in
/-- the partner function -/
noncomputable def pt (Q : ℤ → ℤ → Prop) (x : ℤ) : ℤ := if h : ∃ y, Q x y then h.choose else x

lemma pt_spec {Q : ℤ → ℤ → Prop} {x : ℤ} (h : ∃ y, Q x y) : Q x (pt Q x) := by
  unfold pt; rw [dif_pos h]; exact h.choose_spec

lemma pt_eq {Q : ℤ → ℤ → Prop} (hu : ∀ x y y', Q x y → Q x y' → y = y') {x y : ℤ} (h : Q x y) :
    pt Q x = y := hu _ _ _ (pt_spec ⟨y, h⟩) h

lemma pt_neg {Q : ℤ → ℤ → Prop} {x : ℤ} (h : ¬ ∃ y, Q x y) : pt Q x = x := by
  unfold pt; rw [dif_neg h]

lemma pt_iff {Q : ℤ → ℤ → Prop} (hu : ∀ x y y', Q x y → Q x y' → y = y')
    (hne : ∀ x y, Q x y → y ≠ x) {x y : ℤ} :
    pt Q x = y ↔ (Q x y ∨ (y = x ∧ ∀ z, ¬ Q x z)) := by
  constructor
  · intro h
    by_cases hc : ∃ z, Q x z
    · left; rw [← h]; exact pt_spec hc
    · right; rw [pt_neg hc] at h; exact ⟨h.symm, fun z hz => hc ⟨z, hz⟩⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact pt_eq hu h
    · exact pt_neg (fun ⟨z, hz⟩ => h z hz)

lemma pt_shift {Q Q' : ℤ → ℤ → Prop} (hu : ∀ x y y', Q x y → Q x y' → y = y') (n : ℤ)
    (h : ∀ x y, Q' x y ↔ Q (x + n) (y + n)) (x : ℤ) : pt Q' x = pt Q (x + n) - n := by
  have hu' : ∀ x y y', Q' x y → Q' x y' → y = y' := by
    intro x y y' h1 h2
    have := hu _ _ _ ((h _ _).mp h1) ((h _ _).mp h2)
    omega
  by_cases hc : ∃ z, Q (x + n) z
  · have h1 := pt_spec hc
    apply pt_eq hu'
    rw [h]; rw [sub_add_cancel]; exact h1
  · rw [pt_neg hc, pt_neg]
    · ring
    · rintro ⟨z, hz⟩; exact hc ⟨_, (h _ _).mp hz⟩

def UQ (ω : Om) (x y : ℤ) : Prop := Nb (L ω) x y
def DQ (ω : Om) (x y : ℤ) : Prop := Nb (R ω) x y ∧ (0 < x ↔ 0 < y)

noncomputable def uu (ω : Om) : ℤ → ℤ := pt (UQ ω)
noncomputable def dd (ω : Om) : ℤ → ℤ := pt (DQ ω)

lemma UQ_uniq (ω : Om) : ∀ x y y', UQ ω x y → UQ ω x y' → y = y' := fun _ _ _ h h' => nb_uniq h h'
lemma DQ_uniq (ω : Om) : ∀ x y y', DQ ω x y → DQ ω x y' → y = y' := fun _ _ _ h h' => nb_uniq h.1 h'.1
lemma UQ_ne (ω : Om) : ∀ x y, UQ ω x y → y ≠ x := fun _ _ h => nb_ne h
lemma DQ_ne (ω : Om) : ∀ x y, DQ ω x y → y ≠ x := fun _ _ h => nb_ne h.1

structure Good (ω : Om) : Prop where
  lf : Fwd (L ω)
  lb : Bwd (L ω)
  rf : Fwd (R ω)
  rb : Bwd (R ω)

lemma dd_fix_iff {ω : Om} {x : ℤ} : dd ω x = x ↔ ∀ y, ¬ DQ ω x y := by
  unfold dd
  rw [pt_iff (DQ_uniq ω) (DQ_ne ω)]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd rfl (DQ_ne ω _ _ h)
    · exact h
  · intro h; exact Or.inr ⟨rfl, h⟩

lemma sys {ω : Om} (hg : Good ω) : Det.Sys (uu ω) (dd ω) where
  uu := by
    intro x
    have h1 := pt_spec (nb_exists (stp_walk _) hg.lf hg.lb x : ∃ y, UQ ω x y)
    exact pt_eq (UQ_uniq ω) (nb_symm h1)
  une := by
    intro x
    exact UQ_ne ω _ _ (pt_spec (nb_exists (stp_walk _) hg.lf hg.lb x : ∃ y, UQ ω x y))
  unc := by
    intro x a h1 h2
    exact nb_nested (pt_spec (nb_exists (stp_walk _) hg.lf hg.lb x : ∃ y, UQ ω x y)) h1 h2
      (pt_spec (nb_exists (stp_walk _) hg.lf hg.lb a : ∃ y, UQ ω a y))
  dd := by
    intro x
    by_cases hc : ∃ y, DQ ω x y
    · have h1 := pt_spec hc
      exact pt_eq (DQ_uniq ω) ⟨nb_symm h1.1, h1.2.symm⟩
    · have : dd ω x = x := pt_neg hc
      rw [this, this]
  dnc := by
    intro x a h1 h2
    have hc : ∃ y, DQ ω x y := by
      by_contra hc
      have : dd ω x = x := pt_neg hc
      omega
    have h3 : DQ ω x (dd ω x) := pt_spec hc
    obtain ⟨c, hac⟩ := nb_exists (stp_walk _) hg.rf hg.rb a
    have h4 := nb_nested h3.1 h1 h2 hac
    have h5 : DQ ω a c := by
      refine ⟨hac, ?_⟩
      have := h3.2
      omega
    have h6 : dd ω a = c := pt_eq (DQ_uniq ω) h5
    rw [h6]
    exact ⟨h4.1, h4.2, nb_ne hac⟩

lemma cutEnds_eq {ω : Om} (hg : Good ω) : cutEnds (R ω) = {x | dd ω x = x} := by
  ext z
  rw [Set.mem_setOf_eq, dd_fix_iff]
  constructor
  · rintro ⟨x, y, h, hx, hy, rfl | rfl⟩ w ⟨hw1, hw2⟩
    · have := nb_uniq hw1 (Or.inl h); omega
    · have := nb_uniq hw1 (Or.inr h); omega
  · intro h
    obtain ⟨c, hc⟩ := nb_exists (stp_walk _) hg.rf hg.rb z
    have h1 : ¬ (0 < z ↔ 0 < c) := fun h' => h c ⟨hc, h'⟩
    rcases hc with hc | hc
    · have := hc.1
      exact ⟨z, c, hc, by omega, by omega, Or.inl rfl⟩
    · have := hc.1
      exact ⟨c, z, hc, by omega, by omega, Or.inr rfl⟩

/-- final deterministic statement -/
theorem no_path {ω : Om} (hg : Good ω) (n0 : ℤ) (hub : ∀ N : ℤ, ∃ f, N < f ∧ dd ω f = f)
    (hper : ∀ f, n0 ≤ f → dd ω f = f → f ∈ Function.periodicPts (Det.tau (uu ω) (dd ω)))
    (hexp : ∀ f, n0 ≤ f → dd ω f = f → ∃ x < f, ∃ y ≥ f, dd ω x = x ∧ dd ω y = y ∧
      ∃ n : ℕ, (Det.tau (uu ω) (dd ω))^[n] x = y) :
    ¬ ∃ γ : ℕ → ℤ, Function.Injective γ ∧ ∀ n, (UIHPMS ω).Adj (γ n) (γ (n + 1)) := by
  rintro ⟨γ, hinj, hadj⟩
  have h := sys hg
  obtain ⟨O, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Det.shield h n0 hub hper
    (fun f h1 h2 => by
      obtain ⟨x, hx, y, hy, h3, h4, n, h5⟩ := hexp f h1 h2
      exact ⟨x, hx, y, hy, h3, h4, n, Or.inl h5.symm⟩) (γ 0)
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := Det.closed h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have step : ∀ x y, HalfPlaneArc ω x y → (x ∈ K ↔ y ∈ K) := by
    intro x y hxy
    rcases hxy with hxy | ⟨hxy, hs⟩ | ⟨e, he, hr, he0, he1, j, rfl, rfl⟩
    · have e1 : uu ω x = y := pt_eq (UQ_uniq ω) (Or.inl hxy)
      have e2 : uu ω y = x := pt_eq (UQ_uniq ω) (Or.inr hxy)
      exact ⟨fun hx => e1 ▸ k3 x hx, fun hx => e2 ▸ k3 y hx⟩
    · have hlt := hxy.1
      have e1 : dd ω x = y := pt_eq (DQ_uniq ω) ⟨Or.inl hxy, by omega⟩
      have e2 : dd ω y = x := pt_eq (DQ_uniq ω) ⟨Or.inr hxy, by omega⟩
      exact ⟨fun hx => e1 ▸ k4 x hx, fun hx => e2 ▸ k4 y hx⟩
    · exact k5 e he (by rw [hr, cutEnds_eq hg]) he0 he1 j
  have hall : ∀ n, γ n ∈ K := by
    intro n
    induction n with
    | zero => exact k2
    | succ n ih =>
      have := hadj n
      rw [UIHPMS, SimpleGraph.fromRel_adj] at this
      rcases this.2 with h' | h'
      · exact (step _ _ h').mp ih
      · exact (step _ _ h').mpr ih
  exact Set.infinite_of_injective_forall_mem hinj hall k1

/-! the shift -/

def U (n : ℤ) (ω : Om) : Om := fun p => if p = (0, true) then !(ω (n, true)) else ω (p.1 + n, p.2)
def V (n : ℤ) (ω : Om) : Om := fun p => if p = (n, true) then !(ω (0, true)) else ω (p.1 - n, p.2)

lemma UV (n : ℤ) (ω : Om) : U n (V n ω) = ω := by
  funext ⟨x, b⟩
  by_cases h : (x, b) = (0, true)
  · simp [U, V, h]
  · have h2 : ((x + n, b) : ℤ × Bool) ≠ (n, true) := by
      intro h3; apply h; simp only [Prod.mk.injEq] at h3 ⊢; exact ⟨by omega, h3.2⟩
    simp only [U, V, if_neg h, if_neg h2]; simp

lemma VU (n : ℤ) (ω : Om) : V n (U n ω) = ω := by
  funext ⟨x, b⟩
  by_cases h : (x, b) = (n, true)
  · simp [U, V, h]
  · have h2 : ((x - n, b) : ℤ × Bool) ≠ (0, true) := by
      intro h3; apply h; simp only [Prod.mk.injEq] at h3 ⊢; exact ⟨by omega, h3.2⟩
    simp only [U, V, if_neg h, if_neg h2]; simp

lemma L_step (ω : Om) (x : ℤ) : L ω x - L ω (x - 1) = sgn (ω (x, false)) := walk_step _ _
lemma R_step (ω : Om) (x : ℤ) : R ω x - R ω (x - 1) = sgn (ω (x, true)) := walk_step _ _
lemma L_zero (ω : Om) : L ω 0 = 0 := walk_zero _
lemma R_zero (ω : Om) : R ω 0 = 0 := walk_zero _

lemma L_U (n : ℤ) (ω : Om) (x : ℤ) : L (U n ω) x = L ω (x + n) - L ω n := by
  have hs : ∀ x, L (U n ω) x - L (U n ω) (x - 1) = L ω (x + n) - L ω (x + n - 1) := by
    intro x
    rw [L_step, L_step]; simp [U]
  induction x using Int.induction_on with
  | zero => simp [L_zero]
  | succ i ih => have := hs (i + 1); rw [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) + 1 + n - 1 = i + n by ring] at this; omega
  | pred i ih => have := hs (-i); rw [show -(i : ℤ) + n - 1 = -i - 1 + n by ring] at this; omega

lemma R_U_pos (n : ℤ) (ω : Om) (x : ℕ) : R (U n ω) x = R ω (x + n) - R ω n := by
  have hs : ∀ x, x ≠ 0 → R (U n ω) x - R (U n ω) (x - 1) = R ω (x + n) - R ω (x + n - 1) := by
    intro x hx
    rw [R_step, R_step]; simp [U, hx]
  induction x with
  | zero => simp [R_zero]
  | succ i ih =>
    have := hs (i + 1) (by omega)
    rw [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) + 1 + n - 1 = i + n by ring] at this
    push_cast; omega

lemma R_U_neg (n : ℤ) (ω : Om) (hn : R ω n = R ω (n - 1) - 1) (x : ℕ) :
    R (U n ω) (-x - 1) = R ω (-x - 1 + n) - R ω n - 2 := by
  have hs : ∀ x, x ≠ 0 → R (U n ω) x - R (U n ω) (x - 1) = R ω (x + n) - R ω (x + n - 1) := by
    intro x hx
    rw [R_step, R_step]; simp [U, hx]
  have h0 : R (U n ω) 0 - R (U n ω) (0 - 1) = 1 := by
    have h1 := R_step ω n
    have h2 : ω (n, true) = false := by
      cases h : ω (n, true)
      · rfl
      · rw [h] at h1; simp [sgn] at h1; omega
    rw [R_step]; simp [U, h2, sgn]
  rw [R_zero] at h0
  induction x with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_sub] at h0 ⊢
    rw [show -1 + n = n - 1 by ring]; omega
  | succ i ih =>
    have := hs (-i - 1) (by omega)
    push_cast
    rw [show -((i : ℤ) + 1) - 1 = -i - 1 - 1 by ring, show -(i : ℤ) - 1 - 1 + n = -i - 1 + n - 1 by ring]
    omega

/-- `n` is the first positive time at which `R` hits `-1`. -/
def Hit (ω : Om) (n : ℤ) : Prop := 0 < n ∧ R ω n = -1 ∧ ∀ m, 0 ≤ m → m < n → 0 ≤ R ω m

lemma hit_prev {ω : Om} {n : ℤ} (h : Hit ω n) : R ω (n - 1) = 0 := by
  have h1 := stp_walk (fun x => ω (x, true)) n
  have h2 := h.2.2 (n - 1) (by have := h.1; omega) (by omega)
  have h3 := h.2.1
  unfold R at *; omega

lemma R_U1 {ω : Om} {n : ℤ} (h : Hit ω n) {x : ℤ} (hx : 0 ≤ x) : R (U n ω) x = R ω (x + n) + 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  rw [R_U_pos, h.2.1]; ring

lemma R_U2 {ω : Om} {n : ℤ} (h : Hit ω n) {x : ℤ} (hx : x < 0) : R (U n ω) x = R ω (x + n) - 1 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x - 1 by omega)
  obtain rfl : x = -k - 1 := by omega
  rw [R_U_neg n ω (by rw [hit_prev h, h.2.1]; rfl), h.2.1]; ring

lemma arc_U {ω : Om} {n : ℤ} (h : Hit ω n) (x y : ℤ) :
    (Arc (R (U n ω)) x y ∧ (0 < x ↔ 0 < y)) ↔ (Arc (R ω) (x + n) (y + n) ∧ (0 < x + n ↔ 0 < y + n)) := by
  have hn := h.1
  have hp := hit_prev h
  have hR := h.2.1
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    by_cases hx : 0 < x
    · refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [R_U1 h (by omega), R_U1 h (by omega)] at h2
        rw [show x + n - 1 = x - 1 + n by ring]; omega
      · intro z hz1 hz2
        have := h3 (z - n) (by omega) (by omega)
        rw [R_U1 h (by omega), R_U1 h (by omega), sub_add_cancel] at this; omega
    · have hy : y ≤ 0 := by omega
      rcases lt_or_eq_of_le hy with hy | rfl
      · have hA : Arc (R ω) (x + n) (y + n) := by
          refine ⟨by omega, ?_, ?_⟩
          · rw [R_U2 h (by omega), R_U2 h (by omega)] at h2
            rw [show x + n - 1 = x - 1 + n by ring]; omega
          · intro z hz1 hz2
            have := h3 (z - n) (by omega) (by omega)
            rw [R_U2 h (by omega), R_U2 h (by omega), sub_add_cancel] at this; omega
        refine ⟨hA, ?_⟩
        by_contra hc
        have h5 : 0 < y + n ∧ x + n ≤ 0 := by omega
        have h6 := hA.2.2 0 h5.2 h5.1
        have h7 := h.2.2 (y + n) (by omega) (by omega)
        rw [R_zero] at h6; omega
      · exfalso
        have h5 := h3 (-1) (by omega) (by omega)
        rw [R_zero, R_U2 h (show (-1 : ℤ) < 0 by omega), show -1 + n = n - 1 by ring, hp] at h5
        omega
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have hxn : x ≠ 0 := by
      rintro rfl
      have := h3 (0 + n) le_rfl h1
      rw [zero_add] at this h2
      omega
    by_cases hx : 0 < x
    · refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [R_U1 h (by omega), R_U1 h (by omega), show x - 1 + n = x + n - 1 by ring]; omega
      · intro z hz1 hz2
        have := h3 (z + n) (by omega) (by omega)
        rw [R_U1 h (by omega), R_U1 h (by omega)]; omega
    · have hy : y < 0 := by
        by_contra hc
        have h5 : 0 < x + n := by omega
        have h6 := h.2.2 (x + n - 1) (by omega) (by omega)
        rcases lt_or_eq_of_le (not_lt.mp hc) with h7 | h7
        · have := h3 n (by omega) (by omega); omega
        · rw [← h7, zero_add] at h2; omega
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [R_U2 h (by omega), R_U2 h (by omega), show x - 1 + n = x + n - 1 by ring]; omega
      · intro z hz1 hz2
        have := h3 (z + n) (by omega) (by omega)
        rw [R_U2 h (by omega), R_U2 h (by omega)]; omega

lemma uu_U (n : ℤ) (ω : Om) (x : ℤ) : uu (U n ω) x = uu ω (x + n) - n := by
  apply pt_shift (UQ_uniq ω)
  have : ∀ x y, Arc (L (U n ω)) x y ↔ Arc (L ω) (x + n) (y + n) := by
    intro x y
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [L_U, L_U] at h2; rw [show x + n - 1 = x - 1 + n by ring]; omega
      · intro z hz1 hz2
        have := h3 (z - n) (by omega) (by omega)
        rw [L_U, L_U, sub_add_cancel] at this; omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [L_U, L_U, show x - 1 + n = x + n - 1 by ring]; omega
      · intro z hz1 hz2
        have := h3 (z + n) (by omega) (by omega)
        rw [L_U, L_U]; omega
  intro x y
  unfold UQ Nb
  rw [this, this]

lemma dd_U {n : ℤ} {ω : Om} (h : Hit ω n) (x : ℤ) : dd (U n ω) x = dd ω (x + n) - n := by
  apply pt_shift (DQ_uniq ω)
  intro x y
  have h1 := arc_U h x y
  have h2 := arc_U h y x
  unfold DQ Nb
  constructor
  · rintro ⟨h3 | h3, h4⟩
    · have := h1.mp ⟨h3, h4⟩; exact ⟨Or.inl this.1, this.2⟩
    · have := h2.mp ⟨h3, h4.symm⟩; exact ⟨Or.inr this.1, this.2.symm⟩
  · rintro ⟨h3 | h3, h4⟩
    · have := h1.mpr ⟨h3, h4⟩; exact ⟨Or.inl this.1, this.2⟩
    · have := h2.mpr ⟨h3, h4.symm⟩; exact ⟨Or.inr this.1, this.2.symm⟩

noncomputable def tt (ω : Om) : ℤ → ℤ := Det.tau (uu ω) (dd ω)

lemma tt_U {n : ℤ} {ω : Om} (h : Hit ω n) (k : ℕ) (x : ℤ) :
    (tt (U n ω))^[k] x = (tt ω)^[k] (x + n) - n := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 2
    simp only [tt, Det.tau]
    rw [dd_U h, uu_U]; ring_nf

lemma per_U {n : ℤ} {ω : Om} (h : Hit ω n) (x : ℤ) :
    x ∈ Function.periodicPts (tt (U n ω)) ↔ x + n ∈ Function.periodicPts (tt ω) := by
  constructor
  · rintro ⟨k, hk, hp⟩
    refine ⟨k, hk, ?_⟩
    have : (tt (U n ω))^[k] x = x := hp
    rw [tt_U h] at this
    change (tt ω)^[k] (x + n) = x + n
    omega
  · rintro ⟨k, hk, hp⟩
    refine ⟨k, hk, ?_⟩
    have : (tt ω)^[k] (x + n) = x + n := hp
    change (tt (U n ω))^[k] x = x
    rw [tt_U h, this]; ring

lemma hit_exists {ω : Om} {x : ℤ} (hx : 0 ≤ x) (h : R ω x < 0) : ∃ n, Hit ω n ∧ n ≤ x := by
  obtain ⟨y, hy, hmin⟩ := Int.exists_least_of_bdd (P := fun y => 0 ≤ y ∧ R ω y < 0)
    ⟨0, fun z hz => hz.1⟩ ⟨x, hx, h⟩
  have hy0 : 0 < y := by
    rcases lt_or_eq_of_le hy.1 with h1 | h1
    · exact h1
    · rw [← h1, R_zero] at hy; omega
  have hlt : ∀ z, 0 ≤ z → z < y → 0 ≤ R ω z := by
    intro z h1 h2
    by_contra hc
    have := hmin z ⟨h1, by omega⟩
    omega
  have h1 := hlt (y - 1) (by omega) (by omega)
  have h2 : R ω y = R ω (y - 1) + 1 ∨ R ω y = R ω (y - 1) - 1 := stp_walk (fun x => ω (x, true)) y
  exact ⟨y, ⟨hy0, by have := hy.2; omega, hlt⟩, hmin x ⟨hx, h⟩⟩

lemma hit_uniq {ω : Om} {n m : ℤ} (h : Hit ω n) (h' : Hit ω m) : n = m := by
  rcases lt_trichotomy n m with hl | hl | hl
  · have := h'.2.2 n h.1.le hl; have := h.2.1; omega
  · exact hl
  · have := h.2.2 m h'.1.le hl; have := h'.2.1; omega

lemma hit_fix {ω : Om} {n : ℤ} (h : Hit ω n) (h0 : ω (0, true) = true) : dd ω 0 = 0 ∧ dd ω n = n ∧
    ∀ x, 0 < x → x < n → Good ω → dd ω x ≠ x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dd_fix_iff]
    rintro y ⟨h1 | h1, h2⟩
    · have := h1.1; omega
    · have h3 := h1.2.2 (-1) (by have := h1.1; omega) (by omega)
      have := R_step ω 0
      rw [h0] at this; simp [sgn] at this; omega
  · rw [dd_fix_iff]
    have hn := h.1
    have h3 := h.2.1
    have h4 := hit_prev h
    rintro y ⟨h1 | h1, h2⟩
    · have := h1.2.2 n le_rfl h1.1
      have := h1.2.1; omega
    · have := h.2.2 (y - 1) (by omega) (by have := h1.1; omega)
      have := h1.2.1; omega
  · intro x hx1 hx2 hg
    rw [Ne, dd_fix_iff]; push Not
    obtain ⟨c, hc⟩ := nb_exists (stp_walk _) hg.rf hg.rb x
    refine ⟨c, hc, ?_⟩
    rcases hc with hc | hc
    · have := hc.1; omega
    · by_contra hcc
      have h1 := hc.2.2 0 (by omega) (by omega)
      have h2 := h.2.2 x hx1.le hx2
      change R ω x < R ω 0 at h1
      rw [R_zero] at h1; omega

end Arcs

namespace Prob
open Arcs Filter Topology
open scoped ENNReal symmDiff

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
instance : IsProbabilityMeasure P := by unfold P; infer_instance

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma coin_map_not : coin.map (fun b => !b) = coin := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have : (fun b => !b) ⁻¹' ({b} : Set Bool) = {!b} := by ext x; cases x <;> cases b <;> simp
  rw [this, coin_singleton, coin_singleton]

lemma indep_coord : iIndepFun (fun (i : ℤ × Bool) (ω : Om) => ω i) P :=
  iIndepFun_infinitePi (P := fun _ : ℤ × Bool => coin) (X := fun _ => id) (fun _ => measurable_id)

lemma map_coord (i : ℤ × Bool) : P.map (fun ω : Om => ω i) = coin :=
  Measure.infinitePi_map_eval (fun _ : ℤ × Bool => coin) i

def F (I : Set (ℤ × Bool)) : MeasurableSpace Om :=
  ⨆ i ∈ I, MeasurableSpace.comap (fun ω : Om => ω i) inferInstance

lemma F_mono {I J : Set (ℤ × Bool)} (h : I ⊆ J) : F I ≤ F J := biSup_mono h

lemma F_le (I : Set (ℤ × Bool)) : F I ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma F_eval {I : Set (ℤ × Bool)} {i : ℤ × Bool} (h : i ∈ I) : Measurable[F I] (fun ω : Om => ω i) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le i h le_rfl)

lemma into_F {α : Type*} (m : MeasurableSpace α) (J : Set (ℤ × Bool)) (g : α → Om)
    (h : ∀ p ∈ J, Measurable[m] (fun a => g a p)) : @Measurable α Om m (F J) g := by
  rw [measurable_iff_comap_le, F]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun i hi => (h i hi).comap_le

lemma indepF {I J : Set (ℤ × Bool)} (h : Disjoint I J) {A B : Set Om} (hA : MeasurableSet[F I] A)
    (hB : MeasurableSet[F J] B) : P (A ∩ B) = P A * P B := by
  have := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) indep_coord h
  exact (Indep_iff _ _ _).mp this A B hA hB

lemma map_U (n : ℤ) : P.map (U n) = P := by
  have h1 : iIndepFun (fun (i : ℤ × Bool) (ω : Om) => U n ω i) P := by
    have h2 := indep_coord.precomp (g := fun p : ℤ × Bool => (p.1 + n, p.2)) (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by omega, h.2⟩)
    have h3 := h2.comp (fun p b => if p = (0, true) then !b else b) (fun p => measurable_of_finite _)
    convert h3 using 1
    funext p ω
    by_cases hp : p = (0, true)
    · subst hp; simp [U]
    · simp [U, hp]
  have hm : ∀ i : ℤ × Bool, Measurable (fun ω : Om => U n ω i) := by
    intro i
    unfold U
    split_ifs
    · exact (measurable_of_finite (fun b : Bool => !b)).comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  have h4 := h1.map_fun_eq_infinitePi_map hm
  have h5 : ∀ i : ℤ × Bool, P.map (fun ω : Om => U n ω i) = coin := by
    intro i
    by_cases hp : i = (0, true)
    · subst hp
      have : (fun ω : Om => U n ω (0, true)) = (fun b => !b) ∘ (fun ω : Om => ω (n, true)) := by
        funext ω; simp [U]
      rw [this, ← Measure.map_map (g := fun b : Bool => !b) (f := fun ω : Om => ω (n, true))
        (measurable_of_finite _) (measurable_pi_apply _), map_coord, coin_map_not]
    · have : (fun ω : Om => U n ω i) = (fun ω : Om => ω (i.1 + n, i.2)) := by
        funext ω; simp [U, hp]
      rw [this, map_coord]
  simp only [h5] at h4
  exact h4

lemma meas_U (n : ℤ) : Measurable (U n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold U
  split_ifs
  · exact (measurable_of_finite (fun b : Bool => !b)).comp (measurable_pi_apply _)
  · exact measurable_pi_apply _

lemma meas_V (n : ℤ) : Measurable (V n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold V
  split_ifs
  · exact (measurable_of_finite (fun b : Bool => !b)).comp (measurable_pi_apply _)
  · exact measurable_pi_apply _

lemma P_U (n : ℤ) {A : Set Om} (hA : MeasurableSet A) : P (U n ⁻¹' A) = P A := by
  rw [← Measure.map_apply (meas_U n) hA, map_U]

lemma meas_sgn (m : MeasurableSpace Om) {p : ℤ × Bool} (h : Measurable[m] (fun ω : Om => ω p)) :
    Measurable[m] (fun ω : Om => sgn (ω p)) := (measurable_of_finite sgn).comp h

lemma meas_R {m : ℤ} (hm : 0 ≤ m) : Measurable[F {p | 0 < p.1 ∧ p.1 ≤ m}] (fun ω : Om => R ω m) := by
  unfold R walk
  rw [Finset.Ioc_eq_empty (show ¬ m < 0 by omega)]
  simp only [Finset.sum_empty, sub_zero]
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  exact meas_sgn _ (F_eval (i := (i, true)) hi)

lemma meas_Rall (x : ℤ) : Measurable (fun ω : Om => R ω x) := by
  unfold R walk
  exact (Finset.measurable_fun_sum _ fun i _ => meas_sgn _ (measurable_pi_apply _)).sub
    (Finset.measurable_fun_sum _ fun i _ => meas_sgn _ (measurable_pi_apply _))

lemma meas_Lall (x : ℤ) : Measurable (fun ω : Om => L ω x) := by
  unfold L walk
  exact (Finset.measurable_fun_sum _ fun i _ => meas_sgn _ (measurable_pi_apply _)).sub
    (Finset.measurable_fun_sum _ fun i _ => meas_sgn _ (measurable_pi_apply _))

lemma meas_hit (n : ℤ) : MeasurableSet[F {p | 0 < p.1 ∧ p.1 ≤ n}] {ω : Om | Hit ω n} := by
  by_cases hn : 0 < n
  · have : {ω : Om | Hit ω n} = {ω | R ω n = -1} ∩ ⋂ m : ℤ, ⋂ (_ : 0 ≤ m ∧ m < n), {ω | 0 ≤ R ω m} := by
      ext ω
      simp only [Hit, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨h2, fun m hm => h3 m hm.1 hm.2⟩
      · rintro ⟨h2, h3⟩; exact ⟨hn, h2, fun m h4 h5 => h3 m ⟨h4, h5⟩⟩
    rw [this]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm => ?_)
    · exact (meas_R hn.le) (measurableSet_singleton (-1 : ℤ))
    · have h1 : Measurable[F {p | 0 < p.1 ∧ p.1 ≤ n}] (fun ω : Om => R ω m) :=
        (meas_R hm.1).mono (F_mono (by rintro p ⟨h1, h2⟩; exact ⟨h1, by omega⟩)) le_rfl
      exact h1 (measurableSet_Ici (a := (0 : ℤ)))
  · have : {ω : Om | Hit ω n} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hn h.1
    rw [this]; exact @MeasurableSet.empty _ (F _)

lemma meas_hit' (n : ℤ) : MeasurableSet {ω : Om | Hit ω n} := F_le _ _ (meas_hit n)

open Classical in
noncomputable def S (ω : Om) : Om := if h : ∃ n, Hit ω n then U h.choose ω else fun _ => true

lemma S_eq {ω : Om} {n : ℤ} (h : Hit ω n) : S ω = U n ω := by
  have h' : ∃ n, Hit ω n := ⟨n, h⟩
  unfold S; rw [dif_pos h', hit_uniq h'.choose_spec h]

lemma S_neg {ω : Om} (h : ¬ ∃ n, Hit ω n) : S ω = fun _ => true := by
  unfold S; rw [dif_neg h]

def Op : Set Om := {ω | ω (0, true) = true}

lemma S_coord {i : ℕ} {p : ℤ × Bool} (hp : -(i : ℤ) ≤ p.1) :
    Measurable[F {p | -(i : ℤ) < p.1}] (fun ω => S ω p) := by
  refine @measurable_to_bool _ (F {p | -(i : ℤ) < p.1}) _ ?_
  have : (fun ω => S ω p) ⁻¹' {true} = (⋃ n : ℤ, {ω | Hit ω n} ∩ {ω | U n ω p = true}) ∪
      (⋃ n : ℤ, {ω | Hit ω n})ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    by_cases h : ∃ n, Hit ω n
    · obtain ⟨n, hn⟩ := h
      rw [S_eq hn]
      constructor
      · intro h1; exact Or.inl ⟨n, hn, h1⟩
      · rintro (⟨m, hm, h1⟩ | h1)
        · rw [hit_uniq hn hm]; exact h1
        · exact absurd ⟨n, hn⟩ h1
    · rw [S_neg h]; simp only [true_iff]; exact Or.inr h
  rw [this]
  have hH : ∀ n : ℤ, MeasurableSet[F {p | -(i : ℤ) < p.1}] {ω | Hit ω n} := fun n =>
    F_mono (by rintro p ⟨h1, h2⟩; simp only [Set.mem_setOf_eq]; omega) _ (meas_hit n)
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_)
    (MeasurableSet.iUnion fun n => hH n).compl
  by_cases hn : 0 < n
  · refine (hH n).inter ?_
    by_cases hp0 : p = (0, true)
    · have : {ω : Om | U n ω p = true} = (fun ω : Om => ω (n, true)) ⁻¹' {false} := by
        ext ω; simp [U, hp0]
      rw [this]
      exact (F_eval (show ((n, true) : ℤ × Bool) ∈ {p | -(i : ℤ) < p.1} by
        simp only [Set.mem_setOf_eq]; omega)) (measurableSet_singleton _)
    · have : {ω : Om | U n ω p = true} = (fun ω : Om => ω (p.1 + n, p.2)) ⁻¹' {true} := by
        ext ω; simp [U, hp0]
      rw [this]
      exact (F_eval (show ((p.1 + n, p.2) : ℤ × Bool) ∈ {p | -(i : ℤ) < p.1} by
        simp only [Set.mem_setOf_eq]; omega)) (measurableSet_singleton _)
  · have : {ω : Om | Hit ω n} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hn h.1
    rw [this, Set.empty_inter]; exact @MeasurableSet.empty _ (F _)

lemma meas_S : Measurable S := by
  refine measurable_pi_iff.mpr fun p => ?_
  exact (S_coord (i := p.1.natAbs) (by omega)).mono (F_le _) le_rfl

lemma Sit_coord (i : ℕ) : ∀ p : ℤ × Bool, -(i : ℤ) < p.1 →
    Measurable[F {p | 0 < p.1}] (fun ω => S^[i] ω p) := by
  induction i with
  | zero => intro p hp; exact F_eval (by simpa using hp)
  | succ i ih =>
    intro p hp
    have h1 : @Measurable Om Om (F {p | 0 < p.1}) (F {p | -(i : ℤ) < p.1}) (S^[i]) :=
      into_F _ _ _ ih
    have h2 := (S_coord (i := i) (p := p) (by push_cast at hp; omega))
    have h3 := @Measurable.comp _ _ _ (F {p | 0 < p.1}) (F {p | -(i : ℤ) < p.1}) _ _ _ h2 h1
    convert h3 using 1
    funext ω
    rw [Function.iterate_succ_apply']; rfl

lemma Op_meas0 : MeasurableSet[F {p | p.1 ≤ 0}] Op :=
  (F_eval (show ((0, true) : ℤ × Bool) ∈ {p | p.1 ≤ 0} by simp)) (measurableSet_singleton true)

lemma Op_meas : MeasurableSet Op := F_le _ _ Op_meas0

lemma P_Op : P Op = 2⁻¹ := by
  have : Op = (fun ω : Om => ω (0, true)) ⁻¹' {true} := rfl
  rw [this, ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _), map_coord,
    coin_singleton]

/-- one step of the shift -/
lemma push (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) (i : ℕ) {B : Set Om}
    (hB : MeasurableSet[F {p | p.1 ≤ (i : ℤ) + 1}] B) :
    ∃ B' ⊆ Op, MeasurableSet[F {p | p.1 ≤ (i : ℤ)}] B' ∧
      ∀ X, MeasurableSet X → P (Op ∩ B ∩ S ⁻¹' X) = P (B' ∩ X) := by
  have hBm := F_le _ _ hB
  set G : ℤ → Set Om := fun n => V n ⁻¹' (Op ∩ B ∩ {ω | Hit ω n}) with hG
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    (meas_V n) ((Op_meas.inter hBm).inter (meas_hit' n))
  have hkey : ∀ ω n, ω ∈ G n → ω (0, true) = true ∧ R ω (-n - 1) = -2 ∧ ∀ x < 0, -n ≤ x → -1 ≤ R ω x := by
    rintro ω n ⟨⟨h1, h2⟩, h3⟩
    have h3 : Hit (V n ω) n := h3
    have h1 : V n ω (0, true) = true := h1
    have hn := h3.1
    have e : ω = U n (V n ω) := (UV n ω).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; simp only [U, if_true]
      have h4 := R_step (V n ω) n
      rw [hit_prev h3, h3.2.1] at h4
      cases h5 : V n ω (n, true)
      · rfl
      · rw [h5] at h4; simp [sgn] at h4
    · rw [e, R_U2 h3 (by omega), show -n - 1 + n = 0 - 1 by ring]
      have h4 := R_step (V n ω) 0
      rw [h1, R_zero] at h4; simp only [sgn, if_true] at h4; omega
    · intro x hx hx'
      rw [e, R_U2 h3 hx]
      have := h3.2.2 (x + n) (by omega) (by omega)
      omega
  have hpos : ∀ ω n, ω ∈ G n → 0 < n := fun ω n h => h.2.1
  have hdisj : Pairwise (Function.onFun Disjoint G) := by
    have : ∀ n m : ℤ, n < m → Disjoint (G n) (G m) := by
      intro n m hnm
      rw [Set.disjoint_left]
      intro ω h1 h2
      have h3 := (hkey ω n h1).2.1
      have h4 := (hkey ω m h2).2.2 (-n - 1) (by have := hpos ω n h1; omega) (by omega)
      omega
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact this n m h
    · exact (this m n h).symm
  refine ⟨⋃ n, G n, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    exact (hkey ω n hn).1
  · refine MeasurableSet.iUnion fun n => ?_
    by_cases hn : 0 < n
    · have h1 : @Measurable Om Om (F {p | p.1 ≤ (i : ℤ)}) (F {p | p.1 ≤ max ((i : ℤ) + 1) n}) (V n) := by
        apply into_F
        intro p hp
        simp only [Set.mem_setOf_eq] at hp
        unfold V
        split_ifs with h
        · exact (measurable_of_finite (fun b : Bool => !b)).comp
            (F_eval (show ((0, true) : ℤ × Bool) ∈ {p | p.1 ≤ (i : ℤ)} by simp))
        · exact F_eval (show ((p.1 - n, p.2) : ℤ × Bool) ∈ {p | p.1 ≤ (i : ℤ)} by
            simp only [Set.mem_setOf_eq]; omega)
      apply h1
      refine (MeasurableSet.inter ?_ ?_).inter ?_
      · exact F_mono (by intro p hp; simp only [Set.mem_setOf_eq] at hp ⊢; omega) _ Op_meas0
      · exact F_mono (by intro p hp; simp only [Set.mem_setOf_eq] at hp ⊢; omega) _ hB
      · exact F_mono (by intro p hp; simp only [Set.mem_setOf_eq] at hp ⊢; omega) _ (meas_hit n)
    · have : G n = ∅ := by
        ext ω; simp only [Set.mem_empty_iff_false, iff_false]; exact fun h => hn (hpos ω n h)
      rw [this]; exact @MeasurableSet.empty _ (F _)
  · intro X hX
    have h1 : P (Op ∩ B ∩ S ⁻¹' X) = P (⋃ n : ℤ, (Op ∩ B ∩ {ω | Hit ω n}) ∩ U n ⁻¹' X) := by
      apply measure_congr
      filter_upwards [hrec] with ω hω
      apply propext
      obtain ⟨n, hn⟩ := hω
      change (ω ∈ Op ∩ B ∩ S ⁻¹' X) ↔ (ω ∈ ⋃ n : ℤ, (Op ∩ B ∩ {ω | Hit ω n}) ∩ U n ⁻¹' X)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
      rw [S_eq hn]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨n, ⟨h1, hn⟩, h2⟩
      · rintro ⟨m, ⟨h1, h2⟩, h3⟩; rw [hit_uniq hn h2]; exact ⟨h1, h3⟩
    rw [h1, Set.iUnion_inter, measure_iUnion, measure_iUnion]
    · congr 1; funext n
      rw [← P_U n ((hGm n).inter hX)]
      congr 1
      ext ω
      simp only [hG, Set.mem_inter_iff, Set.mem_preimage, VU]
    · intro n m hnm
      exact (hdisj hnm).mono Set.inter_subset_left Set.inter_subset_left
    · intro n; exact (hGm n).inter hX
    · intro n m hnm
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hnm (hit_uniq h1 h2)
    · intro n; exact ((Op_meas.inter hBm).inter (meas_hit' n)).inter (meas_U n hX)

lemma mp_S (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) {X : Set Om} (hX : MeasurableSet X) :
    P (Op ∩ S ⁻¹' X) = P (Op ∩ X) := by
  obtain ⟨B', hB', hm, h⟩ := push hrec 0 (B := Set.univ) MeasurableSet.univ
  have h1 := h X hX
  have h2 := h Set.univ MeasurableSet.univ
  simp only [Set.inter_univ, Set.preimage_univ] at h1 h2
  rw [h1]
  apply le_antisymm (measure_mono (Set.inter_subset_inter_left _ hB'))
  have h3 : P (Op \ B') = 0 := by
    rw [measure_sdiff hB' (F_le _ _ hm).nullMeasurableSet (measure_ne_top _ _), h2, tsub_self]
  calc P (Op ∩ X) ≤ P ((B' ∩ X) ∪ (Op \ B')) := by
        apply measure_mono
        rintro ω ⟨h4, h5⟩
        by_cases h6 : ω ∈ B'
        · exact Or.inl ⟨h6, h5⟩
        · exact Or.inr ⟨h4, h6⟩
    _ ≤ P (B' ∩ X) + P (Op \ B') := measure_union_le _ _
    _ = P (B' ∩ X) := by rw [h3, add_zero]

lemma indep_S (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) {C : Set Om} (hC : MeasurableSet[F {p | 0 < p.1}] C)
    (i : ℕ) : ∀ B, MeasurableSet[F {p | p.1 ≤ (i : ℤ)}] B →
      P (Op ∩ B ∩ S^[i] ⁻¹' C) = P (Op ∩ B) * P C := by
  induction i with
  | zero =>
    intro B hB
    apply indepF (I := {p | p.1 ≤ 0}) (J := {p | 0 < p.1}) _ _ hC
    · rw [Set.disjoint_left]; intro p h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; omega
    · exact Op_meas0.inter (by simpa using hB)
  | succ i ih =>
    intro B hB
    push_cast at hB
    obtain ⟨B', hB', hm, h⟩ := push hrec i hB
    have h1 : S^[i + 1] ⁻¹' C = S ⁻¹' (S^[i] ⁻¹' C) := by
      ext ω; simp only [Set.mem_preimage, Function.iterate_succ_apply]
    rw [h1, h _ ((meas_S.iterate i) (F_le _ _ hC))]
    have h2 := h Set.univ MeasurableSet.univ
    simp only [Set.inter_univ, Set.preimage_univ] at h2
    have h3 := ih B' hm
    rw [Set.inter_eq_self_of_subset_right hB'] at h3
    rw [h3, h2]

noncomputable def nu : Measure Om := (2 : ℝ≥0∞) • P.restrict Op

lemma nu_apply {A : Set Om} (hA : MeasurableSet A) : nu A = 2 * P (Op ∩ A) := by
  rw [nu, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, Set.inter_comm]

instance : IsProbabilityMeasure nu := ⟨by
  rw [nu_apply MeasurableSet.univ, Set.inter_univ, P_Op]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

lemma nu_S (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) : MeasurePreserving S nu nu := by
  refine ⟨meas_S, ?_⟩
  ext A hA
  rw [Measure.map_apply meas_S hA, nu_apply (meas_S hA), nu_apply hA, mp_S hrec hA]

def win (n : ℕ) : Set (ℤ × Bool) := {p | -(n : ℤ) ≤ p.1 ∧ p.1 ≤ n}

lemma mix_cyl (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) {n : ℕ} {B C : Set Om} (hB : MeasurableSet[F (win n)] B)
    (hC : MeasurableSet[F (win n)] C) {j : ℕ} (hj : 2 * n + 1 ≤ j) :
    nu (B ∩ S^[j] ⁻¹' C) = nu B * nu C := by
  have hBm := F_le _ _ hB
  have hCm := F_le _ _ hC
  obtain ⟨i, rfl⟩ : ∃ i, j = (n + 1) + i := ⟨j - (n + 1), by omega⟩
  set C' := S^[n + 1] ⁻¹' C with hC'
  have h1 : MeasurableSet[F {p | 0 < p.1}] C' := by
    have : @Measurable Om Om (F {p | 0 < p.1}) (F (win n)) (S^[n + 1]) := by
      apply into_F
      intro p hp
      apply Sit_coord
      have := hp.1
      push_cast; omega
    exact this hC
  have h2 : S^[n + 1 + i] ⁻¹' C = S^[i] ⁻¹' C' := by
    ext ω; simp only [hC', Set.mem_preimage, Function.iterate_add_apply]
  have h3 := indep_S hrec h1 i B (F_mono (by
    intro p hp; have := hp.2; simp only [Set.mem_setOf_eq]; omega) _ hB)
  have h4 : nu C = P C' := by
    have e1 := ((nu_S hrec).iterate (n + 1)).measure_preimage hCm.nullMeasurableSet
    rw [← e1, nu_apply ((meas_S.iterate _) hCm)]
    have e2 : P (Op ∩ C') = P Op * P C' := by
      apply indepF (I := {p | p.1 ≤ 0}) (J := {p | 0 < p.1}) _ Op_meas0 h1
      rw [Set.disjoint_left]; intro p h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; omega
    rw [e2, P_Op, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [nu_apply (hBm.inter ((meas_S.iterate _) hCm)), h2, ← Set.inter_assoc, h3, h4, nu_apply hBm, mul_assoc]

lemma approx {A : Set Om} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ B, MeasurableSet[F (win n)] B ∧ nu (B ∆ A) < ε := by
  have winmono : ∀ {n m : ℕ}, n ≤ m → F (win n) ≤ F (win m) := by
    intro n m h; apply F_mono; rintro p ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  obtain ⟨t, ⟨n, ht⟩, ht'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := nu)
    (C := {B : Set Om | ∃ n : ℕ, MeasurableSet[F (win n)] B}) (by
      constructor
      · exact ⟨0, @MeasurableSet.empty _ (F _)⟩
      · rintro s t ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, (winmono (le_max_left _ _) _ hn).union (winmono (le_max_right _ _) _ hm)⟩
      · rintro s t ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, (winmono (le_max_left _ _) _ hn).diff (winmono (le_max_right _ _) _ hm)⟩)
    ⟨{Set.univ}, Set.countable_singleton _, by
      rintro _ rfl; exact ⟨0, @MeasurableSet.univ _ (F _)⟩, by simp⟩ (by
      apply le_antisymm
      · refine iSup_le fun p => ?_
        rintro s ⟨t, ht, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨p.1.natAbs, (F_eval (show p ∈ win p.1.natAbs from ⟨by omega, by omega⟩)) ht⟩
      · apply MeasurableSpace.generateFrom_le
        rintro s ⟨n, hn⟩; exact F_le _ _ hn) hA hε
  exact ⟨n, t, ht, ht'⟩

lemma mix (hrec : ∀ᵐ ω ∂P, ∃ n, Hit ω n) {A : Set Om} (hA : MeasurableSet A) :
    Tendsto (fun j : ℕ => nu.real (A ∩ S^[j] ⁻¹' A)) atTop (𝓝 (nu.real A ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, B, hB, hBA⟩ := approx hA (ε := ENNReal.ofReal (ε / 5)) (by simpa using by linarith)
  have hBm := F_le _ _ hB
  have hr : nu.real (B ∆ A) < ε / 5 := by
    rw [Measure.real]; exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hBA
  refine ⟨2 * n + 1, fun j hj => ?_⟩
  have h1 : nu.real (B ∩ S^[j] ⁻¹' B) = nu.real B ^ 2 := by
    rw [Measure.real, mix_cyl hrec hB hB hj, ENNReal.toReal_mul, sq]; rfl
  have mpj := (nu_S hrec).iterate j
  have h2 : nu.real (S^[j] ⁻¹' (B ∆ A)) = nu.real (B ∆ A) := by
    rw [Measure.real, mpj.measure_preimage (hBm.symmDiff hA).nullMeasurableSet]; rfl
  have h3 : nu.real (A ∩ S^[j] ⁻¹' A) ≤ nu.real (B ∩ S^[j] ⁻¹' B) + nu.real (B ∆ A) + nu.real (B ∆ A) := by
    nth_rw 2 [← h2]
    refine (measureReal_mono ?_).trans ((measureReal_union_le (_ ∪ _) _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    rintro ω ⟨k1, k2⟩
    by_cases k3 : ω ∈ B
    · by_cases k4 : S^[j] ω ∈ B
      · exact Or.inl (Or.inl ⟨k3, k4⟩)
      · exact Or.inr (Or.inr ⟨k2, k4⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨k1, k3⟩))
  have h4 : nu.real (B ∩ S^[j] ⁻¹' B) ≤ nu.real (A ∩ S^[j] ⁻¹' A) + nu.real (B ∆ A) + nu.real (B ∆ A) := by
    nth_rw 2 [← h2]
    refine (measureReal_mono ?_).trans ((measureReal_union_le (_ ∪ _) _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    rintro ω ⟨k1, k2⟩
    by_cases k3 : ω ∈ A
    · by_cases k4 : S^[j] ω ∈ A
      · exact Or.inl (Or.inl ⟨k3, k4⟩)
      · exact Or.inr (Or.inl ⟨k2, k4⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨k1, k3⟩))
  have h5 : nu.real A ≤ nu.real B + nu.real (B ∆ A) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω k1
    by_cases k3 : ω ∈ B
    · exact Or.inl k3
    · exact Or.inr (Or.inr ⟨k1, k3⟩)
  have h6 : nu.real B ≤ nu.real A + nu.real (B ∆ A) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω k1
    by_cases k3 : ω ∈ A
    · exact Or.inl k3
    · exact Or.inr (Or.inl ⟨k1, k3⟩)
  have a0 : 0 ≤ nu.real A := measureReal_nonneg
  have b0 : 0 ≤ nu.real B := measureReal_nonneg
  have a1 : nu.real A ≤ 1 := measureReal_le_one
  have b1 : nu.real B ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

end Prob

namespace Prob
open Arcs Filter Topology
open scoped ENNReal symmDiff NNReal

noncomputable def X (ι : ℕ → ℤ × Bool) (c : ℝ) (k : ℕ) (ω : Om) : ℝ := c * (sgn (ω (ι k)) : ℝ)

variable {ι : ℕ → ℤ × Bool} {c : ℝ}

lemma X_meas (k : ℕ) : Measurable (X ι c k) :=
  (measurable_of_finite (fun b : Bool => c * (sgn b : ℝ))).comp (measurable_pi_apply (ι k))

lemma X_indep (hι : Function.Injective ι) : iIndepFun (X ι c) P :=
  (indep_coord.precomp hι).comp (fun _ b => c * (sgn b : ℝ)) (fun _ => measurable_of_finite _)

lemma X_abs (hc : c = 1 ∨ c = -1) (k : ℕ) (ω : Om) : |X ι c k ω| = 1 := by
  unfold X
  rcases hc with rfl | rfl <;> rcases sgn_cases (ω (ι k)) with h | h <;> rw [h] <;> simp

lemma X_sq (hc : c = 1 ∨ c = -1) (k : ℕ) (ω : Om) : X ι c k ω ^ 2 = 1 := by
  rw [← sq_abs, X_abs hc]; norm_num

lemma X_int (k : ℕ) : ∫ ω, X ι c k ω ∂P = 0 := by
  have h1 : ∫ ω, X ι c k ω ∂P = ∫ b, c * (sgn b : ℝ) ∂coin := by
    rw [← map_coord (ι k), integral_map (measurable_pi_apply _).aemeasurable]
    · rfl
    · exact (measurable_of_finite _).aestronglyMeasurable
  rw [h1, integral_fintype (Integrable.of_finite)]
  simp [Measure.real, coin_singleton, sgn]

lemma X_memLp (hc : c = 1 ∨ c = -1) (k : ℕ) (p : ℝ≥0∞) : MemLp (X ι c k) p P :=
  MemLp.of_bound (X_meas k).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, X_abs hc])

lemma X_ident (k : ℕ) : IdentDistrib (X ι c k) (X ι c 0) P P := by
  refine ⟨(X_meas k).aemeasurable, (X_meas 0).aemeasurable, ?_⟩
  have : ∀ k, P.map (X ι c k) = coin.map (fun b => c * (sgn b : ℝ)) := by
    intro k
    rw [← map_coord (ι k), Measure.map_map (g := fun b : Bool => c * (sgn b : ℝ))
      (f := fun ω : Om => ω (ι k)) (measurable_of_finite _) (measurable_pi_apply _)]
    rfl
  rw [this, this]

noncomputable def Y (ι : ℕ → ℤ × Bool) (c : ℝ) (n : ℕ) (ω : Om) : ℝ := ∑ k ∈ Finset.range (n + 1), X ι c k ω

lemma Y_mart (hι : Function.Injective ι) (hc : c = 1 ∨ c = -1) :
    Martingale (Y ι c) (Filtration.natural (X ι c) (fun k => (X_meas k).stronglyMeasurable)) P := by
  have hint : ∀ i, Integrable (Y ι c i) P := fun i =>
    integrable_finset_sum _ fun k _ => (X_memLp hc k 1).integrable le_rfl
  refine martingale_of_condExp_sub_eq_zero_nat ?_ hint ?_
  · intro i
    unfold Y
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact ((Filtration.stronglyAdapted_natural (fun k => (X_meas k).stronglyMeasurable)) k).mono
      (Filtration.mono _ (by omega))
  · intro i
    have h1 : Y ι c (i + 1) - Y ι c i = X ι c (i + 1) := by
      funext ω; simp only [Y, Pi.sub_apply]; rw [Finset.sum_range_succ _ (i + 1)]; ring
    rw [h1]
    have h2 := (X_indep (c := c) hι).condExp_natural_ae_eq_of_lt (fun k => (X_meas k).stronglyMeasurable)
      (Nat.lt_succ_self i)
    refine h2.trans ?_
    refine ae_of_all _ fun ω => ?_
    exact X_int _

lemma Y_unbdd (hι : Function.Injective ι) (hc : c = 1 ∨ c = -1) :
    ∀ᵐ ω ∂P, ¬ BddAbove (Set.range fun n => Y ι c n ω) := by
  have h1 : ∀ i ω, Y ι c (i + 1) ω - Y ι c i ω = X ι c (i + 1) ω := by
    intro i ω; simp only [Y]; rw [Finset.sum_range_succ _ (i + 1)]; ring
  have := (Y_mart hι hc).submartingale.bddAbove_iff_exists_tendsto (R := 1) (ae_of_all _ fun ω i => by
    rw [h1, X_abs hc]; simp)
  filter_upwards [this] with ω hω hb
  obtain ⟨l, hl⟩ := hω.mp hb
  have h2 := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at h2
  have h3 := h2.abs
  simp only [Function.comp, h1, X_abs hc, abs_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

lemma Y_sq (hι : Function.Injective ι) (hc : c = 1 ∨ c = -1) (n : ℕ) :
    ∫ ω, Y ι c n ω ^ 2 ∂P = n + 1 := by
  have h1 : Var[∑ k ∈ Finset.range (n + 1), X ι c k; P] = ∑ k ∈ Finset.range (n + 1), Var[X ι c k; P] :=
    IndepFun.variance_sum (fun k _ => X_memLp hc k 2)
      (fun i _ j _ hij => (X_indep hι).indepFun hij)
  have h2 : ∀ k, Var[X ι c k; P] = 1 := by
    intro k
    rw [variance_of_integral_eq_zero (X_meas k).aemeasurable (X_int k)]
    simp [X_sq hc]
  have h3 : (∑ k ∈ Finset.range (n + 1), X ι c k) = Y ι c n := by
    funext ω; simp [Y]
  have h4 : ∫ ω, Y ι c n ω ∂P = 0 := by
    unfold Y
    rw [integral_finset_sum _ fun k _ => (X_memLp hc k 1).integrable le_rfl]
    simp [X_int]
  have h5 : Measurable (Y ι c n) := by
    unfold Y; exact Finset.measurable_fun_sum _ fun k _ => X_meas k
  rw [h3, variance_of_integral_eq_zero h5.aemeasurable h4] at h1
  rw [h1]; simp [h2]

lemma Y_meas (n : ℕ) : Measurable (Y ι c n) := by
  unfold Y; exact Finset.measurable_fun_sum _ fun k _ => X_meas k

/-- maximal inequality -/
lemma Y_max (hι : Function.Injective ι) (hc : c = 1 ∨ c = -1) (b : ℕ) (hb : 0 < b) :
    P {ω | ∃ k ≤ b ^ 2 - 1, (2 * b : ℝ) ≤ |Y ι c k ω|} ≤ 2⁻¹ := by
  have hm := Y_mart hι hc
  have hs : Submartingale (fun n ω => |Y ι c n ω|) (Filtration.natural (X ι c) (fun k => (X_meas k).stronglyMeasurable)) P := by
    have h1 := hm.submartingale.pos.add hm.neg.submartingale.pos
    have h2 : ((Y ι c)⁺ + (-Y ι c)⁺) = fun n ω => |Y ι c n ω| := by
      funext n ω
      simp only [Pi.add_apply, Pi.sup_apply, Pi.zero_apply, Pi.neg_apply, Pi.posPart_apply]
      rcases le_total 0 (Y ι c n ω) with h | h
      · rw [abs_of_nonneg h]; simp [h]
      · rw [abs_of_nonpos h]; simp [h]
    rw [h2] at h1; exact h1
  set n := b ^ 2 - 1 with hn
  have hbn : ((n : ℝ) + 1) = (b : ℝ) ^ 2 := by
    have : n + 1 = b ^ 2 := by have : 0 < b ^ 2 := by positivity
                               omega
    exact_mod_cast this
  have h1 := maximal_ineq hs (fun n ω => abs_nonneg _) (ε := (2 * b : ℝ≥0)) n
  have h2 : ∫ ω, |Y ι c n ω| ∂P ≤ b := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have e1 : ∀ ω, |Y ι c n ω| ≤ Y ι c n ω ^ 2 * (1 / (2 * b)) + b / 2 := by
      intro ω
      have : 0 ≤ (|Y ι c n ω| - b) ^ 2 := sq_nonneg _
      rw [← sq_abs, ← sub_nonneg]
      have e : |Y ι c n ω| ^ 2 * (1 / (2 * (b : ℝ))) + b / 2 - |Y ι c n ω| = (|Y ι c n ω| - b) ^ 2 / (2 * b) := by
        field_simp; ring
      rw [e]; positivity
    have hY2 : MemLp (Y ι c n) 2 P := by
      have := memLp_finset_sum (Finset.range (n + 1)) (fun k _ => X_memLp (ι := ι) hc k 2)
      exact this
    have i1 : Integrable (fun ω => Y ι c n ω ^ 2) P := hY2.integrable_sq
    calc ∫ ω, |Y ι c n ω| ∂P ≤ ∫ ω, (Y ι c n ω ^ 2 * (1 / (2 * b)) + b / 2) ∂P := by
          apply integral_mono ((hY2.integrable (by norm_num)).abs) ((i1.mul_const _).add (integrable_const _)) e1
      _ = (b : ℝ) ^ 2 * (1 / (2 * b)) + b / 2 := by
          rw [integral_add (i1.mul_const _) (integrable_const _), integral_mul_const, Y_sq hι hc, hbn]
          simp
      _ = b := by field_simp; ring
  have h3 : {ω | ((2 * b : ℝ≥0) : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => |Y ι c k ω|}
      = {ω | ∃ k ≤ n, (2 * b : ℝ) ≤ |Y ι c k ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
    push_cast; rfl
  rw [h3] at h1
  have h4 : ENNReal.ofReal (∫ ω in {ω | ∃ k ≤ n, (2 * b : ℝ) ≤ |Y ι c k ω|}, |Y ι c n ω| ∂P) ≤ b := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ h2
    exact setIntegral_le_integral (hs.integrable n) (ae_of_all _ fun ω => abs_nonneg _)
  have h5 := h1.trans h4
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  push_cast at h5
  rw [ENNReal.le_inv_iff_mul_le]
  have h6 : (b : ℝ≥0∞) * (P {ω | ∃ k ≤ n, (2 * b : ℝ) ≤ |Y ι c k ω|} * 2) ≤ b * 1 := by
    rw [mul_one]; calc _ = _ := by ring
      _ ≤ _ := h5
  exact (ENNReal.mul_le_mul_iff_right hb0 hbt).mp h6

lemma Y_low (hι : Function.Injective ι) (hc : c = 1 ∨ c = -1) (K : ℝ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ P {ω | K * √n < ∑ k ∈ Finset.range n, X ι c k ω} := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (X := X ι c) (Y := id) (P' := gaussianReal 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩ (X_int 0) (by simp [X_sq hc]) (X_indep hι) (fun i => X_ident i)
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto (isOpen_Ioi (a := K))
  have h2 : 0 < gaussianReal 0 1 (Set.Ioi K) := by
    rw [pos_iff_ne_zero]
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h
    simp at this
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  obtain ⟨δ, hδ, hδ'⟩ := exists_between h2
  refine ⟨δ, hδ, ?_⟩
  have h3 := eventually_lt_of_lt_liminf (lt_of_lt_of_le hδ' h1)
  filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
  refine hn.le.trans ?_
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Ioi]
  apply measure_mono
  intro ω hω
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq] at hω ⊢
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  rw [inv_mul_eq_div, lt_div_iff₀ hs] at hω
  exact hω

end Prob

namespace Fin'
open Arcs Prob Filter Topology
open scoped ENNReal symmDiff NNReal

/-! almost sure goodness -/

lemma walk_nat (s : ℤ → Bool) (n : ℕ) : walk s n = ∑ k ∈ Finset.range n, sgn (s ((k : ℤ) + 1)) := by
  induction n with
  | zero => simp [walk_zero]
  | succ n ih =>
    have := walk_step s ((n : ℤ) + 1)
    rw [show (n : ℤ) + 1 - 1 = n by ring] at this
    rw [Finset.sum_range_succ, ← ih]; push_cast; omega

lemma walk_neg (s : ℤ → Bool) (n : ℕ) : walk s (-n) = -∑ k ∈ Finset.range n, sgn (s (-(k : ℤ))) := by
  induction n with
  | zero => simp [walk_zero]
  | succ n ih =>
    have := walk_step s (-(n : ℤ))
    rw [Finset.sum_range_succ, neg_add, ← ih]; push_cast
    rw [show -(n : ℤ) - 1 = -1 + -n by ring] at this
    rw [show -((n : ℤ) + 1) = -1 + -n by ring]; omega

lemma sgn_abs (b : Bool) : |sgn b| ≤ 1 := by cases b <;> simp [sgn]

lemma walk_abs_nat (s : ℤ → Bool) (n : ℕ) : |walk s n| ≤ n ∧ |walk s (-n)| ≤ n := by
  rw [walk_nat, walk_neg, abs_neg]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => sgn_abs _).trans ?_
    simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => sgn_abs _).trans ?_
    simp

def ip (b : Bool) (k : ℕ) : ℤ × Bool := ((k : ℤ) + 1, b)
def im (b : Bool) (k : ℕ) : ℤ × Bool := (-(k : ℤ), b)

lemma ip_inj (b : Bool) : Function.Injective (ip b) := by
  intro i j h; simp only [ip, Prod.mk.injEq] at h; omega
lemma im_inj (b : Bool) : Function.Injective (im b) := by
  intro i j h; simp only [im, Prod.mk.injEq] at h; omega

lemma Y_ip (b : Bool) (c : ℝ) (n : ℕ) (ω : Om) :
    Y (ip b) c n ω = c * (walk (fun x => ω (x, b)) ((n + 1 : ℕ) : ℤ) : ℝ) := by
  rw [walk_nat, Y]; push_cast; rw [Finset.mul_sum]; rfl

lemma Y_im (b : Bool) (n : ℕ) (ω : Om) :
    Y (im b) 1 n ω = -(walk (fun x => ω (x, b)) (-((n + 1 : ℕ) : ℤ)) : ℝ) := by
  rw [walk_neg, Y]; push_cast; rw [neg_neg]
  exact Finset.sum_congr rfl fun k _ => by simp [X, im]

lemma ae_fwd (b : Bool) : ∀ᵐ ω ∂P, Fwd (walk (fun x => ω (x, b))) := by
  filter_upwards [Y_unbdd (c := -1) (ip_inj b) (Or.inr rfl)] with ω hω
  intro x N
  rw [not_bddAbove_iff] at hω
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hω ((max (-N) |x| : ℤ) : ℝ)
  simp only [Y_ip] at hn
  have h1 : max (-N) |x| < -walk (fun x => ω (x, b)) ((n + 1 : ℕ) : ℤ) := by
    have : ((max (-N) |x| : ℤ) : ℝ) < ((-walk (fun x => ω (x, b)) ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast at hn ⊢; linarith
    exact_mod_cast this
  have h2 := (walk_abs_nat (fun x => ω (x, b)) (n + 1)).1
  have h3 := abs_le.mp h2
  have h4 := le_max_left (-N) |x|
  have h5 := le_max_right (-N) |x|
  have h6 := le_abs_self x
  exact ⟨((n + 1 : ℕ) : ℤ), by omega, by omega⟩

lemma ae_bwd (b : Bool) : ∀ᵐ ω ∂P, Bwd (walk (fun x => ω (x, b))) := by
  filter_upwards [Y_unbdd (c := 1) (im_inj b) (Or.inl rfl)] with ω hω
  intro x N
  rw [not_bddAbove_iff] at hω
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hω ((max (-N) |x| : ℤ) : ℝ)
  simp only [Y_im] at hn
  have h1 : max (-N) |x| < -walk (fun x => ω (x, b)) (-((n + 1 : ℕ) : ℤ)) := by
    exact_mod_cast hn
  have h2 := (walk_abs_nat (fun x => ω (x, b)) (n + 1)).2
  have h3 := abs_le.mp h2
  have h4 := le_max_left (-N) |x|
  have h5 := le_max_right (-N) |x|
  have h6 := neg_abs_le x
  exact ⟨-((n + 1 : ℕ) : ℤ), by omega, by omega⟩

lemma ae_good : ∀ᵐ ω ∂P, Good ω := by
  filter_upwards [ae_fwd false, ae_bwd false, ae_fwd true, ae_bwd true] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma ae_hit : ∀ᵐ ω ∂P, ∃ n, Hit ω n := by
  filter_upwards [ae_good] with ω h
  obtain ⟨y, hy, hy'⟩ := h.rf 0 0
  obtain ⟨n, hn, _⟩ := hit_exists hy.le hy'
  exact ⟨n, hn⟩

structure Pl (ω : Om) : Prop where
  op : ∀ k : ℕ, S^[k] ω ∈ Op
  hit : ∀ k : ℕ, ∃ n, Hit (S^[k] ω) n
  good : ∀ k : ℕ, Good (S^[k] ω)

lemma Pl.S {ω : Om} (h : Pl ω) : Pl (S ω) :=
  ⟨fun k => h.op (k + 1), fun k => h.hit (k + 1), fun k => h.good (k + 1)⟩

lemma ae_nu_of_P {p : Om → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂nu, p ω := by
  have : nu ≪ P := (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  exact this.ae_le h

lemma ae_nu_it {p : Om → Prop} (h : ∀ᵐ ω ∂nu, p ω) : ∀ᵐ ω ∂nu, ∀ k : ℕ, p (S^[k] ω) := by
  rw [ae_all_iff]
  intro k
  exact ((nu_S ae_hit).iterate k).quasiMeasurePreserving.ae h

lemma ae_Pl : ∀ᵐ ω ∂nu, Pl ω := by
  have h1 : ∀ᵐ ω ∂nu, ω ∈ Op := by
    refine Measure.ae_smul_measure ?_ _
    exact ae_restrict_mem Op_meas
  filter_upwards [ae_nu_it h1, ae_nu_it (ae_nu_of_P ae_hit), ae_nu_it (ae_nu_of_P ae_good)] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

open Classical in
noncomputable def T (ω : Om) : ℤ := if h : ∃ n, Hit ω n then h.choose else 0

lemma T_hit {ω : Om} (h : ∃ n, Hit ω n) : Hit ω (T ω) := by
  unfold T; rw [dif_pos h]; exact h.choose_spec

noncomputable def pos : ℕ → Om → ℤ
  | 0, _ => 0
  | k + 1, ω => T ω + pos k (S ω)

lemma dd_pos {ω : Om} (h : Pl ω) (k : ℕ) (x : ℤ) :
    dd (S^[k] ω) x = dd ω (x + pos k ω) - pos k ω := by
  induction k generalizing ω x with
  | zero => simp [pos]
  | succ k ih =>
    have hT : Hit ω (T ω) := T_hit (h.hit 0)
    rw [Function.iterate_succ_apply, ih h.S, pos, S_eq hT, dd_U hT]
    rw [show x + pos k (U (T ω) ω) + T ω = x + (T ω + pos k (U (T ω) ω)) by ring]; ring

lemma tt_pos {ω : Om} (h : Pl ω) (k m : ℕ) (x : ℤ) :
    (tt (S^[k] ω))^[m] x = (tt ω)^[m] (x + pos k ω) - pos k ω := by
  induction k generalizing ω x with
  | zero => simp [pos]
  | succ k ih =>
    have hT : Hit ω (T ω) := T_hit (h.hit 0)
    rw [Function.iterate_succ_apply, ih h.S, pos, S_eq hT, tt_U hT]
    rw [show x + pos k (U (T ω) ω) + T ω = x + (T ω + pos k (U (T ω) ω)) by ring]; ring

lemma per_pos {ω : Om} (h : Pl ω) (k : ℕ) :
    0 ∈ Function.periodicPts (tt (S^[k] ω)) ↔ pos k ω ∈ Function.periodicPts (tt ω) := by
  constructor
  · rintro ⟨m, hm, hp⟩
    refine ⟨m, hm, ?_⟩
    have : (tt (S^[k] ω))^[m] 0 = 0 := hp
    rw [tt_pos h, zero_add] at this
    change (tt ω)^[m] (pos k ω) = pos k ω
    omega
  · rintro ⟨m, hm, hp⟩
    refine ⟨m, hm, ?_⟩
    have : (tt ω)^[m] (pos k ω) = pos k ω := hp
    change (tt (S^[k] ω))^[m] 0 = 0
    rw [tt_pos h, zero_add, this]; ring

lemma pos_fix {ω : Om} (h : Pl ω) (k : ℕ) : dd ω (pos k ω) = pos k ω := by
  have h1 := (hit_fix (T_hit (h.hit k)) (h.op k)).1
  rw [dd_pos h, zero_add] at h1; omega

lemma pos_lt_succ {ω : Om} (h : Pl ω) (k : ℕ) : pos k ω < pos (k + 1) ω := by
  induction k generalizing ω with
  | zero => have := (T_hit (h.hit 0)).1; simp only [pos]; simpa using this
  | succ k ih => have := ih h.S; rw [pos, pos]; omega

lemma pos_mono {ω : Om} (h : Pl ω) : StrictMono (fun k => pos k ω) := strictMono_nat_of_lt_succ (pos_lt_succ h)

lemma pos_ge {ω : Om} (h : Pl ω) (k : ℕ) : (k : ℤ) ≤ pos k ω := by
  induction k with
  | zero => simp [pos]
  | succ k ih => have := pos_lt_succ h k; push_cast; omega

lemma pos_all (N : ℕ) : ∀ {ω : Om}, Pl ω → ∀ f : ℤ, 0 ≤ f → f < N → dd ω f = f → ∃ k, f = pos k ω := by
  induction N with
  | zero => intro ω _ f h1 h2; push_cast at h2; omega
  | succ N ih =>
    intro ω h f h1 h2 h3
    have hT := T_hit (h.hit 0)
    simp only [Function.iterate_zero, id] at hT
    have hT0 := hT.1
    rcases lt_or_eq_of_le h1 with h4 | h4
    · have h5 : T ω ≤ f := by
        by_contra hc
        exact (hit_fix hT (h.op 0)).2.2 f h4 (by omega) (h.good 0) h3
      have h6 := dd_U hT (f - T ω)
      rw [sub_add_cancel, h3, ← S_eq hT] at h6
      obtain ⟨k, hk⟩ := ih h.S (f - T ω) (by omega) (by push_cast at h2; omega) h6
      exact ⟨k + 1, by rw [pos]; omega⟩
    · exact ⟨0, by rw [pos]; exact h4.symm⟩

lemma pos_all' {ω : Om} (h : Pl ω) {f : ℤ} (h1 : 0 ≤ f) (h3 : dd ω f = f) : ∃ k, f = pos k ω :=
  pos_all (f.toNat + 1) h f h1 (by push_cast; omega) h3

lemma pos_le {ω : Om} (h : Pl ω) (k : ℕ) (x : ℤ) (hx : 0 ≤ x) (hR : R ω x ≤ -k) : pos k ω ≤ x := by
  induction k generalizing ω x with
  | zero => exact hx
  | succ k ih =>
    push_cast at hR
    obtain ⟨n, hn, hnx⟩ := hit_exists hx (show R ω x < 0 by omega)
    have hT := T_hit (h.hit 0)
    simp only [Function.iterate_zero, id] at hT
    have e := hit_uniq hn hT
    have h1 := R_U1 hn (show 0 ≤ x - n by omega)
    rw [sub_add_cancel, ← S_eq hn] at h1
    have := ih h.S (x - n) (by omega) (by omega)
    rw [pos]; omega

/-! measurability -/

lemma meas_arc (W : Om → ℤ → ℤ) (hW : ∀ x, Measurable (fun ω => W ω x)) (x y : ℤ) :
    MeasurableSet {ω | Arc (W ω) x y} := by
  by_cases hxy : x < y
  · have : {ω | Arc (W ω) x y} = {ω | W ω (x - 1) = W ω y} ∩
        ⋂ z : ℤ, ⋂ (_ : x ≤ z ∧ z < y), {ω | W ω y < W ω z} := by
      ext ω
      simp only [Arc, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨h2, fun m hm => h3 m hm.1 hm.2⟩
      · rintro ⟨h2, h3⟩; exact ⟨hxy, h2, fun m h4 h5 => h3 m ⟨h4, h5⟩⟩
    rw [this]
    exact (measurableSet_eq_fun (hW _) (hW _)).inter (MeasurableSet.iInter fun z =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hW _) (hW _))
  · have : {ω | Arc (W ω) x y} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hxy h.1
    rw [this]; exact MeasurableSet.empty

lemma meas_pt (Q : Om → ℤ → ℤ → Prop) (hQ : ∀ x y, MeasurableSet {ω | Q ω x y})
    (hu : ∀ ω x y y', Q ω x y → Q ω x y' → y = y') (hne : ∀ ω x y, Q ω x y → y ≠ x) (x : ℤ) :
    Measurable (fun ω => pt (Q ω) x) := by
  refine measurable_to_countable' fun y => ?_
  have : (fun ω => pt (Q ω) x) ⁻¹' {y} = {ω | Q ω x y} ∪ ({ω | y = x} ∩ ⋂ z, {ω | Q ω x z}ᶜ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pt_iff (hu ω) (hne ω), Set.mem_union,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [this]
  exact (hQ _ _).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun z => (hQ _ _).compl))

lemma meas_uu (x : ℤ) : Measurable (fun ω => uu ω x) :=
  meas_pt UQ (fun x y => (meas_arc L meas_Lall x y).union (meas_arc L meas_Lall y x)) UQ_uniq UQ_ne x

lemma meas_dd (x : ℤ) : Measurable (fun ω => dd ω x) :=
  meas_pt DQ (fun x y => ((meas_arc R meas_Rall x y).union (meas_arc R meas_Rall y x)).inter
    (MeasurableSet.const _)) DQ_uniq DQ_ne x

lemma meas_comp (f : Om → ℤ → ℤ) (hf : ∀ x, Measurable (fun ω => f ω x)) (g : Om → ℤ) (hg : Measurable g) :
    Measurable (fun ω => f ω (g ω)) := by
  refine measurable_to_countable' fun y => ?_
  have : (fun ω => f ω (g ω)) ⁻¹' {y} = ⋃ z, (g ⁻¹' {z} ∩ (fun ω => f ω z) ⁻¹' {y}) := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun z => (hg (measurableSet_singleton _)).inter (hf z (measurableSet_singleton _))

lemma meas_tt (m : ℕ) (x : ℤ) : Measurable (fun ω => (tt ω)^[m] x) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact meas_comp tt (fun x => meas_comp dd meas_dd _ (meas_uu x)) _ ih

def A0 : Set Om := {ω | (0 : ℤ) ∉ Function.periodicPts (tt ω)}
def X0 : Set Om := {ω | ∀ x < (0 : ℤ), ∀ y ≥ (0 : ℤ), dd ω x = x → dd ω y = y → ∀ m : ℕ, (tt ω)^[m] x ≠ y}

lemma meas_A0 : MeasurableSet A0 := by
  have : A0 = ⋂ m : ℕ, {ω | 0 < m → (tt ω)^[m] 0 ≠ 0} := by
    ext ω
    simp only [A0, Function.periodicPts, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_and]
    rfl
  rw [this]
  refine MeasurableSet.iInter fun m => ?_
  by_cases hm : 0 < m
  · simp only [hm, true_imp_iff]
    exact (meas_tt m 0 (measurableSet_singleton 0)).compl
  · simp only [hm, false_imp_iff]; exact MeasurableSet.univ

lemma meas_X0 : MeasurableSet X0 := by
  have : X0 = ⋂ x : ℤ, ⋂ y : ℤ, ⋂ m : ℕ, ({ω | ¬ (x < 0 ∧ 0 ≤ y)} ∪ {ω | dd ω x = x}ᶜ ∪ {ω | dd ω y = y}ᶜ ∪
      {ω | (tt ω)^[m] x = y}ᶜ) := by
    ext ω
    simp only [X0, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro h x y m
      by_cases h1 : x < 0 ∧ 0 ≤ y
      · by_cases h2 : dd ω x = x
        · by_cases h3 : dd ω y = y
          · exact Or.inr (h x h1.1 y h1.2 h2 h3 m)
          · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl h1))
    · intro h x hx y hy h2 h3 m
      rcases h x y m with ((h4 | h4) | h4) | h4
      · exact absurd ⟨hx, hy⟩ h4
      · exact absurd h2 h4
      · exact absurd h3 h4
      · exact h4
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter fun m => ?_
  exact (((MeasurableSet.const _).union (meas_dd x (measurableSet_singleton x)).compl).union
    (meas_dd y (measurableSet_singleton y)).compl).union (meas_tt m x (measurableSet_singleton y)).compl

/-! no exposed cut -/

lemma X0_odd {ω : Om} (h : Pl ω) (hA : ∀ k : ℕ, S^[k] ω ∉ A0) (j : ℕ) (hj : j % 2 = 1) (h1 : ω ∈ X0)
    (h2 : S^[j] ω ∈ X0) : False := by
  classical
  have hs := sys (h.good 0)
  simp only [Function.iterate_zero, id] at hs
  have hper : ∀ k, pos k ω ∈ Function.periodicPts (tt ω) := by
    intro k
    rw [← per_pos h]; by_contra hc; exact hA k hc
  have hfin : ∀ k, (Det.Orb (uu ω) (dd ω) (pos k ω)).Finite := fun k => Det.orb_fin (hper k)
  set O : Finset ℤ := (Finset.range j).biUnion fun k => (hfin k).toFinset with hO
  have hmem : ∀ x, x ∈ O ↔ ∃ k < j, x ∈ Det.Orb (uu ω) (dd ω) (pos k ω) := by
    intro x; simp [hO]
  have e1 : O.card % 2 = 0 := by
    apply Det.even_nofix _ (uu ω) hs.uu _ (fun x _ => hs.une x)
    intro x hx
    obtain ⟨k, hk, hx⟩ := (hmem x).mp hx
    exact (hmem _).mpr ⟨k, hk, Det.orb_u hs hx⟩
  rw [Det.card_fix _ (dd ω) hs.dd (by
    intro x hx
    obtain ⟨k, hk, hx⟩ := (hmem x).mp hx
    exact (hmem _).mpr ⟨k, hk, Det.orb_d hs (pos_fix h k) hx⟩)] at e1
  have e2 : O.filter (fun x => dd ω x = x) = (Finset.range j).image (fun k => pos k ω) := by
    ext f
    rw [Finset.mem_filter, Finset.mem_image, hmem]
    constructor
    · rintro ⟨⟨k, hk, hf⟩, hdf⟩
      have hk0 : 0 ≤ pos k ω := by have := pos_ge h k; omega
      have hkj : pos k ω < pos j ω := pos_mono h hk
      have hf0 : 0 ≤ f := by
        by_contra hc
        have h3 := Det.orb_sym hs hdf (pos_fix h k) (Det.orb_self f) hf
        obtain ⟨m, hm⟩ := Det.orb_fix hs h3 (pos_fix h k)
        exact h1 f (by omega) (pos k ω) hk0 hdf (pos_fix h k) m hm.symm
      have hfj : f < pos j ω := by
        by_contra hc
        obtain ⟨m, hm⟩ := Det.orb_fix hs hf hdf
        refine h2 (pos k ω - pos j ω) (by omega) (f - pos j ω) (by omega) ?_ ?_ m ?_
        · rw [dd_pos h, sub_add_cancel, pos_fix h]
        · rw [dd_pos h, sub_add_cancel, hdf]
        · rw [tt_pos h, sub_add_cancel, hm]; rfl
      obtain ⟨i, rfl⟩ := pos_all' h hf0 hdf
      exact ⟨i, Finset.mem_range.mpr ((pos_mono h).lt_iff_lt.mp hfj), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Finset.mem_range.mp hk, Det.orb_self _⟩, pos_fix h k⟩
  rw [e2, Finset.card_image_of_injective _ (pos_mono h).injective, Finset.card_range] at e1
  omega

lemma X0_null (hA : nu A0 = 0) : nu X0 = 0 := by
  have hA' : ∀ᵐ ω ∂nu, ω ∉ A0 := measure_eq_zero_iff_ae_notMem.mp hA
  have h1 := mix ae_hit meas_X0
  have h2 : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have h3 := h1.comp h2
  have h4 : ∀ j : ℕ, nu.real (X0 ∩ S^[2 * j + 1] ⁻¹' X0) = 0 := by
    intro j
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_Pl, ae_nu_it hA'] with ω h5 h6 h7
    exact X0_odd h5 h6 (2 * j + 1) (by omega) h7.1 h7.2
  simp only [Function.comp_def, h4] at h3
  have h5 := tendsto_nhds_unique tendsto_const_nhds h3
  have h6 : nu.real X0 = 0 := by
    have := h5.symm; exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  rwa [measureReal_eq_zero_iff] at h6

/-! final assembly from `nu A0 = 0` -/

theorem final (hA : nu A0 = 0) :
    ∀ᵐ ω ∂P, ¬ ∃ γ : ℕ → ℤ, Function.Injective γ ∧ ∀ n, (UIHPMS ω).Adj (γ n) (γ (n + 1)) := by
  have hA' : ∀ᵐ ω ∂nu, ω ∉ A0 := measure_eq_zero_iff_ae_notMem.mp hA
  have hX' : ∀ᵐ ω ∂nu, ω ∉ X0 := measure_eq_zero_iff_ae_notMem.mp (X0_null hA)
  have hN : ∀ᵐ ω ∂nu, Pl ω ∧ (∀ k : ℕ, S^[k] ω ∉ A0) ∧ (∀ k : ℕ, S^[k] ω ∉ X0) := by
    filter_upwards [ae_Pl, ae_nu_it hA', ae_nu_it hX'] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hNS : ∀ᵐ ω ∂P, Pl (S ω) ∧ (∀ k : ℕ, S^[k] (S ω) ∉ A0) ∧ (∀ k : ℕ, S^[k] (S ω) ∉ X0) := by
    rw [ae_iff] at hN
    set N := {ω | ¬ (Pl ω ∧ (∀ k : ℕ, S^[k] ω ∉ A0) ∧ (∀ k : ℕ, S^[k] ω ∉ X0))} with hNdef
    have ht := measure_toMeasurable (μ := nu) N
    rw [hN, nu_apply (measurableSet_toMeasurable _ _)] at ht
    have ht0 : P (Op ∩ toMeasurable nu N) = 0 := by simpa using ht
    have h1 : ∀ᵐ ω ∂P, ∀ n : ℤ, ω ∉ U n ⁻¹' (Op ∩ toMeasurable nu N) := by
      rw [ae_all_iff]; intro n
      rw [← measure_eq_zero_iff_ae_notMem, P_U n (Op_meas.inter (measurableSet_toMeasurable _ _)), ht0]
    filter_upwards [h1, ae_hit] with ω h2 ⟨n, hn⟩
    by_contra hc
    apply h2 n
    rw [S_eq hn] at hc
    refine ⟨?_, subset_toMeasurable _ _ hc⟩
    change U n ω (0, true) = true
    have h4 := R_step ω n
    rw [hit_prev hn, hn.2.1] at h4
    simp only [U, if_true]
    cases h5 : ω (n, true)
    · rfl
    · rw [h5] at h4; simp [sgn] at h4
  filter_upwards [hNS, ae_hit, ae_good] with ω ⟨h1, h2, h3⟩ ⟨n, hn⟩ hg
  have e := S_eq hn
  have hdd : ∀ x, dd (S ω) x = dd ω (x + n) - n := fun x => by rw [e]; exact dd_U hn x
  have htt : ∀ (k : ℕ) x, (tt (S ω))^[k] x = (tt ω)^[k] (x + n) - n := fun k x => by rw [e]; exact tt_U hn k x
  have hfix : ∀ f, n ≤ f → dd ω f = f → ∃ k, f = pos k (S ω) + n := by
    intro f h4 h5
    obtain ⟨k, hk⟩ := pos_all' h1 (show 0 ≤ f - n by omega) (by rw [hdd, sub_add_cancel, h5])
    exact ⟨k, by omega⟩
  apply no_path hg n
  · intro N
    refine ⟨pos ((N - n).toNat + 1) (S ω) + n, ?_, ?_⟩
    · have := pos_ge h1 ((N - n).toNat + 1)
      push_cast at this; omega
    · have := pos_fix h1 ((N - n).toNat + 1)
      rw [hdd] at this; omega
  · intro f h4 h5
    obtain ⟨k, rfl⟩ := hfix f h4 h5
    have h6 : (0 : ℤ) ∈ Function.periodicPts (tt (S^[k] (S ω))) := by
      by_contra hc; exact h2 k hc
    rw [per_pos h1, e, per_U hn] at h6
    rw [e]; exact h6
  · intro f h4 h5
    obtain ⟨k, rfl⟩ := hfix f h4 h5
    have h6 := h3 k
    simp only [X0, Set.mem_setOf_eq] at h6
    push Not at h6
    obtain ⟨x, hx, y, hy, hdx, hdy, m, hm⟩ := h6
    rw [dd_pos h1, hdd] at hdx hdy
    rw [tt_pos h1, htt] at hm
    refine ⟨x + pos k (S ω) + n, by omega, y + pos k (S ω) + n, by omega, by omega, by omega, m, ?_⟩
    change (tt ω)^[m] _ = _
    omega

end Fin'

namespace Fin'
open Arcs Prob Filter Topology
open scoped ENNReal symmDiff NNReal

lemma tau_inj {u d : ℤ → ℤ} (h : Det.Sys u d) : Function.Injective (Det.tau u d) := by
  intro x y hxy
  simp only [Det.tau] at hxy
  have := congrArg d hxy
  rw [h.dd, h.dd] at this
  have := congrArg u this
  rwa [h.uu, h.uu] at this

lemma count {u d : ℤ → ℤ} (h : Det.Sys u d) (W J : Finset ℤ) (hW : ∀ x ∈ W, d x ∈ W) (hJW : J ⊆ W)
    (hJ : ∀ x ∈ J, d x = x ∧ x ∉ Function.periodicPts (Det.tau u d)) :
    J.card ≤ (W.filter (fun x => u x ∉ W)).card := by
  classical
  have hinj := tau_inj h
  have hex : ∀ x ∈ J, ∃ n : ℕ, u ((Det.tau u d)^[n] x) ∉ W := by
    intro x hx
    by_contra hc
    push Not at hc
    have hall : ∀ n : ℕ, (Det.tau u d)^[n] x ∈ W := by
      intro n
      cases n with
      | zero => exact hJW hx
      | succ n => rw [Function.iterate_succ_apply']; exact hW _ (hc n)
    obtain ⟨n, m, hnm, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨(Det.tau u d)^[n] x, hall n⟩ : {y // y ∈ W}))
    simp only [Subtype.mk.injEq] at he
    have key : ∀ n m : ℕ, n < m → (Det.tau u d)^[n] x = (Det.tau u d)^[m] x → False := by
      intro n m hlt he
      apply (hJ x hx).2
      refine ⟨m - n, by omega, ?_⟩
      have : (Det.tau u d)^[n] ((Det.tau u d)^[m - n] x) = (Det.tau u d)^[n] x := by
        rw [← Function.iterate_add_apply, show n + (m - n) = m by omega, he]
      exact hinj.iterate n this
    rcases lt_or_gt_of_ne hnm with h1 | h1
    · exact key n m h1 he
    · exact key m n h1 he.symm
  let nn : ℤ → ℕ := fun x => if hx : ∃ n : ℕ, u ((Det.tau u d)^[n] x) ∉ W then Nat.find hx else 0
  have hnn1 : ∀ x ∈ J, u ((Det.tau u d)^[nn x] x) ∉ W := by
    intro x hx
    simp only [nn, dif_pos (hex x hx)]
    exact Nat.find_spec (hex x hx)
  have hnn2 : ∀ x ∈ J, ∀ m < nn x, u ((Det.tau u d)^[m] x) ∈ W := by
    intro x hx m hm
    simp only [nn, dif_pos (hex x hx)] at hm
    have := Nat.find_min (hex x hx) hm
    simpa using this
  apply Finset.card_le_card_of_injOn (fun x => (Det.tau u d)^[nn x] x)
  · intro x hx
    have hx : x ∈ J := hx
    have : (Det.tau u d)^[nn x] x ∈ W := by
      cases hn : nn x with
      | zero => exact hJW hx
      | succ m => rw [Function.iterate_succ_apply']; exact hW _ (hnn2 x hx m (by omega))
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨this, hnn1 x hx⟩)
  · have key : ∀ x ∈ J, ∀ y ∈ J, nn x ≤ nn y → (Det.tau u d)^[nn x] x = (Det.tau u d)^[nn y] y → x = y := by
      intro x hx y hy hle he
      have h1 : x = (Det.tau u d)^[nn y - nn x] y := by
        apply hinj.iterate (nn x)
        rw [← Function.iterate_add_apply, show nn x + (nn y - nn x) = nn y by omega, he]
      rcases Nat.eq_zero_or_pos (nn y - nn x) with h2 | h2
      · rw [h2] at h1; exact h1
      · exfalso
        apply (hJ y hy).2
        have h3 := Det.tau_two h (hJ y hy).1 (n := nn y - nn x) (by rw [← h1]; exact (hJ x hx).1)
        exact ⟨_, by omega, h3⟩
    intro x hx y hy he
    rcases le_total (nn x) (nn y) with h1 | h1
    · exact key x hx y hy h1 he
    · exact (key y hy x hx h1 he.symm).symm

/-- number of upper arcs leaving `[0, N)` -/
lemma exits {ω : Om} (hg : Good ω) (N a : ℤ) (ha : 1 ≤ a) (hN : 0 ≤ N)
    (hL : ∀ x, 0 ≤ x → x ≤ N → |L ω x| ≤ a) :
    (((Finset.Ico 0 N).filter (fun x => uu ω x ∉ Finset.Ico 0 N)).card : ℤ) ≤ 3 * a + 2 := by
  classical
  have hspec : ∀ x, Nb (L ω) x (uu ω x) := fun x =>
    pt_spec (nb_exists (stp_walk _) hg.lf hg.lb x : ∃ y, UQ ω x y)
  set E1 := (Finset.Ico 0 N).filter (fun x => uu ω x < 0)
  set E2 := (Finset.Ico 0 N).filter (fun x => N ≤ uu ω x)
  have h1 : (Finset.Ico 0 N).filter (fun x => uu ω x ∉ Finset.Ico 0 N) ⊆ E1 ∪ E2 := by
    intro x hx
    simp only [E1, E2, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico] at hx ⊢
    omega
  have hL0 := L_zero ω
  have c1 : E1.card ≤ (Finset.Icc (-a) 0).card := by
    have harc : ∀ x ∈ E1, 0 ≤ x ∧ x < N ∧ uu ω x < 0 ∧ Arc (L ω) (uu ω x) x := by
      intro x hx
      simp only [E1, Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨hx.1.1, hx.1.2, hx.2, ?_⟩
      rcases hspec x with h | h
      · have := h.1; omega
      · exact h
    apply Finset.card_le_card_of_injOn (fun x => L ω x)
    · intro x hx
      obtain ⟨k1, k2, k3, k4⟩ := harc x hx
      have h2 := abs_le.mp (hL x k1 k2.le)
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h2.1, ?_⟩)
      change L ω x ≤ 0
      rcases lt_or_eq_of_le k1 with h3 | h3
      · have := k4.2.2 0 k3.le h3; omega
      · rw [← h3, hL0]
    · have key : ∀ x ∈ E1, ∀ y ∈ E1, x < y → L ω x ≠ L ω y := by
        intro x hx y hy hxy
        obtain ⟨k1, k2, k3, k4⟩ := harc x hx
        obtain ⟨l1, l2, l3, l4⟩ := harc y hy
        have := l4.2.2 x (by omega) hxy
        omega
      intro x hx y hy he
      rcases lt_trichotomy x y with h | h | h
      · exact absurd he (key x hx y hy h)
      · exact h
      · exact absurd he.symm (key y hy x hx h)
  have c2 : E2.card ≤ (Finset.Icc (-a) a).card := by
    have harc : ∀ x ∈ E2, 0 ≤ x ∧ x < N ∧ N ≤ uu ω x ∧ Arc (L ω) x (uu ω x) := by
      intro x hx
      simp only [E2, Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨hx.1.1, hx.1.2, hx.2, ?_⟩
      rcases hspec x with h | h
      · exact h
      · have := h.1; omega
    apply Finset.card_le_card_of_injOn (fun x => L ω (x - 1))
    · intro x hx
      obtain ⟨k1, k2, k3, k4⟩ := harc x hx
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_)
      change -a ≤ L ω (x - 1) ∧ L ω (x - 1) ≤ a
      rcases lt_or_eq_of_le k1 with h3 | h3
      · exact abs_le.mp (hL (x - 1) (by omega) (by omega))
      · have h4 := L_step ω x
        rw [← h3] at h4 ⊢
        rw [hL0] at h4
        rcases sgn_cases (ω (0, false)) with h5 | h5 <;> omega
    · have key : ∀ x ∈ E2, ∀ y ∈ E2, x < y → L ω (x - 1) ≠ L ω (y - 1) := by
        intro x hx y hy hxy
        obtain ⟨k1, k2, k3, k4⟩ := harc x hx
        obtain ⟨l1, l2, l3, l4⟩ := harc y hy
        have := k4.2.2 (y - 1) (by omega) (by omega)
        have := k4.2.1
        omega
      intro x hx y hy he
      rcases lt_trichotomy x y with h | h | h
      · exact absurd he (key x hx y hy h)
      · exact h
      · exact absurd he.symm (key y hy x hx h)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Int.card_Icc] at c1 c2
  omega

open Classical in
noncomputable def I (k : ℕ) (ω : Om) : ℕ := ((Finset.range k).filter (fun i => S^[i] ω ∈ A0)).card

lemma I_le {ω : Om} (h : Pl ω) (k : ℕ) (a m : ℤ) (ha : 1 ≤ a) (hm : 0 ≤ m) (hR : R ω m ≤ -k)
    (hL : ∀ x, 0 ≤ x → x ≤ m → |L ω x| ≤ a) : (I k ω : ℤ) ≤ 3 * a + 2 := by
  classical
  have hg : Good ω := h.good 0
  have hs := sys hg
  have hp := pos_le h k m hm hR
  have hk0 : 0 ≤ pos k ω := by have := pos_ge h k; omega
  refine le_trans ?_ (exits hg (pos k ω) a ha hk0 (fun x h1 h2 => hL x h1 (by omega)))
  have hI : I k ω = (((Finset.range k).filter (fun i => S^[i] ω ∈ A0)).image (fun i => pos i ω)).card :=
    (Finset.card_image_of_injective _ (pos_mono h).injective).symm
  rw [hI]
  have h00 : dd ω 0 = 0 := by have := pos_fix h 0; simpa [pos] using this
  exact_mod_cast count hs (Finset.Ico 0 (pos k ω)) _ (by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    by_contra hc
    have hkk := pos_fix h k
    rcases lt_or_ge (dd ω x) 0 with h1 | h1
    · have hx0 : x ≠ 0 := by rintro rfl; omega
      have := (hs.dnc (dd ω x) 0 h1 (by rw [hs.dd]; omega)).2.2
      exact this h00
    · have h2 : pos k ω ≤ dd ω x := by omega
      rcases lt_or_eq_of_le h2 with h3 | h3
      · exact (hs.dnc x (pos k ω) hx.2 h3).2.2 hkk
      · have := congrArg (dd ω) h3
        rw [hs.dd, hkk] at this; omega) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    exact ⟨by have := pos_ge h i; omega, pos_mono h hi.1⟩) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hi
    refine ⟨pos_fix h i, ?_⟩
    have h1 := hi.2
    simp only [A0, Set.mem_setOf_eq, per_pos h] at h1
    exact h1)

/-! second moment -/

noncomputable def g (i : ℕ) (ω : Om) : ℝ := (S^[i] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω - nu.real A0

lemma meas_it (i : ℕ) : MeasurableSet (S^[i] ⁻¹' A0) := (meas_S.iterate i) meas_A0

lemma real_it (i : ℕ) {A : Set Om} (hA : MeasurableSet A) : nu.real (S^[i] ⁻¹' A) = nu.real A := by
  rw [Measure.real, ((nu_S ae_hit).iterate i).measure_preimage hA.nullMeasurableSet]; rfl

noncomputable def bb (m : ℕ) : ℝ := nu.real (A0 ∩ S^[m] ⁻¹' A0) - nu.real A0 ^ 2

lemma g_int (i : ℕ) : Integrable (g i) nu :=
  ((integrable_const _).indicator (meas_it i)).sub (integrable_const _)

lemma g_bd (i : ℕ) (ω : Om) : |g i ω| ≤ 1 := by
  have h0 : 0 ≤ nu.real A0 := measureReal_nonneg
  have h1 : nu.real A0 ≤ 1 := measureReal_le_one
  unfold g
  by_cases h : ω ∈ S^[i] ⁻¹' A0
  · rw [Set.indicator_of_mem h, abs_le]; constructor <;> linarith
  · rw [Set.indicator_of_notMem h, abs_le]; constructor <;> linarith

lemma gg_int (i j : ℕ) : Integrable (fun ω => g i ω * g j ω) nu :=
  (g_int i).mul_bdd (c := 1) (g_int j).aestronglyMeasurable (ae_of_all _ fun ω => g_bd j ω)

lemma gg_le (i j : ℕ) (hij : i ≤ j) : ∫ ω, g i ω * g j ω ∂nu = bb (j - i) := by
  have e1 : ∀ ω, g i ω * g j ω = (S^[i] ⁻¹' A0 ∩ S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω
      - nu.real A0 * (S^[i] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω
      - nu.real A0 * (S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω + nu.real A0 ^ 2 := by
    intro ω
    unfold g
    by_cases h1 : ω ∈ S^[i] ⁻¹' A0 <;> by_cases h2 : ω ∈ S^[j] ⁻¹' A0 <;>
      simp only [Set.indicator, Set.mem_inter_iff, h1, h2, if_true, if_false, and_self, and_true, true_and,
        and_false, false_and] <;> ring
  have i1 : Integrable (fun ω => (S^[i] ⁻¹' A0 ∩ S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω) nu :=
    (integrable_const _).indicator ((meas_it i).inter (meas_it j))
  have i2 : ∀ i, Integrable (fun ω => nu.real A0 * (S^[i] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω) nu :=
    fun i => ((integrable_const _).indicator (meas_it i)).const_mul _
  have i3 : ∀ A, MeasurableSet A → ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂nu = nu.real A := by
    intro A hA; rw [integral_indicator_const _ hA]; simp
  have j1 : Integrable (fun ω => (S^[i] ⁻¹' A0 ∩ S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω
      - nu.real A0 * (S^[i] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω) nu := i1.sub (i2 i)
  have j2 : Integrable (fun ω => (S^[i] ⁻¹' A0 ∩ S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω
      - nu.real A0 * (S^[i] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω
      - nu.real A0 * (S^[j] ⁻¹' A0).indicator (fun _ => (1 : ℝ)) ω) nu := j1.sub (i2 j)
  simp_rw [e1]
  rw [integral_add j2 (integrable_const _), integral_sub j1 (i2 j),
    integral_sub i1 (i2 i), integral_const_mul, integral_const_mul, i3 _ ((meas_it i).inter (meas_it j)),
    i3 _ (meas_it i), i3 _ (meas_it j), real_it i meas_A0, real_it j meas_A0]
  have e2 : S^[i] ⁻¹' A0 ∩ S^[j] ⁻¹' A0 = S^[i] ⁻¹' (A0 ∩ S^[j - i] ⁻¹' A0) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    rw [← Function.iterate_add_apply, show j - i + i = j by omega]
  rw [e2, real_it i (meas_A0.inter (meas_it _))]
  simp [bb]; ring

lemma gg_eq (i j : ℕ) : ∫ ω, g i ω * g j ω ∂nu ≤ if i ≤ j then |bb (j - i)| else |bb (i - j)| := by
  split_ifs with h
  · rw [gg_le i j h]; exact le_abs_self _
  · have : ∫ ω, g i ω * g j ω ∂nu = ∫ ω, g j ω * g i ω ∂nu := by simp_rw [mul_comm]
    rw [this, gg_le j i (by omega)]; exact le_abs_self _

lemma sum_bb (k i : ℕ) (hi : i < k) :
    ∑ j ∈ Finset.range k, (if i ≤ j then |bb (j - i)| else |bb (i - j)|) ≤ 2 * ∑ m ∈ Finset.range k, |bb m| := by
  rw [Finset.sum_ite, two_mul]
  apply add_le_add
  · rw [← Finset.sum_image (f := fun m => |bb m|) (g := fun j => j - i)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_range]; omega
      · intro _ _ _; exact abs_nonneg _
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy hxy
      omega
  · rw [← Finset.sum_image (f := fun m => |bb m|) (g := fun j => i - j)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_range]; omega
      · intro _ _ _; exact abs_nonneg _
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy hxy
      omega

lemma second (k : ℕ) : ∫ ω, (∑ i ∈ Finset.range k, g i ω) ^ 2 ∂nu ≤ 2 * k * ∑ m ∈ Finset.range k, |bb m| := by
  have e : ∀ ω, (∑ i ∈ Finset.range k, g i ω) ^ 2 = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, g i ω * g j ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => gg_int i j]
  calc ∑ i ∈ Finset.range k, ∫ ω, ∑ j ∈ Finset.range k, g i ω * g j ω ∂nu
      ≤ ∑ i ∈ Finset.range k, 2 * ∑ m ∈ Finset.range k, |bb m| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [integral_finset_sum _ fun j _ => gg_int i j]
        exact (Finset.sum_le_sum fun j _ => gg_eq i j).trans (sum_bb k i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma bb_tendsto : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ m ∈ Finset.range k, |bb m|) atTop (𝓝 0) := by
  have h1 := (mix ae_hit meas_A0).sub_const (nu.real A0 ^ 2)
  rw [sub_self] at h1
  have h2 := h1.abs
  rw [abs_zero] at h2
  exact h2.cesaro

lemma sum_g (k : ℕ) (ω : Om) : ∑ i ∈ Finset.range k, g i ω = I k ω - k * nu.real A0 := by
  classical
  unfold g I
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : S^[i] ω ∈ A0
  · rw [Set.indicator_of_mem (show ω ∈ S^[i] ⁻¹' A0 from h), if_pos h]
  · rw [Set.indicator_of_notMem (show ω ∉ S^[i] ⁻¹' A0 from h), if_neg h]

/-! the good scales -/

def HL (b : ℕ) : Set Om := {ω | ∀ x : ℤ, 0 ≤ x → x ≤ (b : ℤ) ^ 2 → |L ω x| ≤ 2 * b}
def HR (K b : ℕ) : Set Om := {ω | R ω ((b : ℤ) ^ 2) ≤ -((K * b : ℕ) : ℤ)}

lemma meas_W (c : Bool) {m : ℤ} (hm : 0 ≤ m) :
    Measurable[F {p | 0 < p.1 ∧ p.2 = c}] (fun ω : Om => walk (fun x => ω (x, c)) m) := by
  unfold walk
  rw [Finset.Ioc_eq_empty (show ¬ m < 0 by omega)]
  simp only [Finset.sum_empty, sub_zero]
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  exact meas_sgn _ (F_eval (i := (i, c)) ⟨hi.1, rfl⟩)

lemma meas_HL (b : ℕ) : MeasurableSet[F {p | 0 < p.1 ∧ p.2 = false}] (HL b) := by
  have : HL b = ⋂ x : ℤ, ⋂ (_ : 0 ≤ x ∧ x ≤ (b : ℤ) ^ 2), {ω | |L ω x| ≤ 2 * b} := by
    ext ω
    simp only [HL, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h x hx => h x hx.1 hx.2, fun h x h1 h2 => h x ⟨h1, h2⟩⟩
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx => ?_
  exact (meas_W false hx.1) (MeasurableSet.of_discrete (s := {y : ℤ | |y| ≤ 2 * b}))

lemma meas_HR (K b : ℕ) : MeasurableSet[F {p | 0 < p.1 ∧ p.2 = true}] (HR K b) :=
  (meas_W true (show (0 : ℤ) ≤ (b : ℤ) ^ 2 by positivity))
    (MeasurableSet.of_discrete (s := {y : ℤ | y ≤ -((K * b : ℕ) : ℤ)}))

lemma P_HL (b : ℕ) (hb : 0 < b) : 2⁻¹ ≤ P (HL b) := by
  have h1 := Y_max (c := 1) (ip_inj false) (Or.inl rfl) b hb
  have h2 : (HL b)ᶜ ⊆ {ω | ∃ k ≤ b ^ 2 - 1, (2 * b : ℝ) ≤ |Y (ip false) 1 k ω|} := by
    intro ω hω
    simp only [HL, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hω
    obtain ⟨x, hx0, hx1, hx2⟩ := hω
    have hx3 : x ≠ 0 := by
      rintro rfl; rw [L_zero] at hx2; simp at hx2; omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - 1 by omega)
    obtain rfl : x = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    refine ⟨n, ?_, ?_⟩
    · have : n + 1 ≤ b ^ 2 := by exact_mod_cast hx1
      omega
    · rw [Y_ip, one_mul]
      have h3 : ((2 * b : ℤ) : ℝ) < ((|L ω ((n + 1 : ℕ) : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hx2
      rw [Int.cast_abs] at h3
      push_cast at h3 ⊢
      exact h3.le
  have h3 : P (HL b)ᶜ ≤ 2⁻¹ := (measure_mono h2).trans h1
  rw [prob_compl_eq_one_sub (F_le _ _ (meas_HL b))] at h3
  have h4 := tsub_le_iff_left.mp h3
  rw [← ENNReal.inv_two_add_inv_two] at h4
  exact (ENNReal.add_le_add_iff_right (by simp)).mp h4

lemma P_HR (K : ℕ) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ b : ℕ in atTop, δ ≤ P (HR K b) := by
  obtain ⟨δ, h1, h2⟩ := Y_low (c := -1) (ip_inj true) (Or.inr rfl) (K : ℝ)
  refine ⟨δ, h1, ?_⟩
  have h3 : Tendsto (fun b : ℕ => b ^ 2) atTop atTop := tendsto_pow_atTop (two_ne_zero)
  filter_upwards [h3.eventually h2] with b hb
  refine hb.trans (measure_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  have h4 : ∑ k ∈ Finset.range (b ^ 2), X (ip true) (-1) k ω = -(R ω ((b : ℤ) ^ 2) : ℝ) := by
    have := walk_nat (fun x => ω (x, true)) (b ^ 2)
    push_cast at this
    unfold R; rw [this]; push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [X, ip]
  rw [h4] at hω
  push_cast at hω
  rw [Real.sqrt_sq (by positivity)] at hω
  have h5 : ((K * b : ℕ) : ℤ) < -R ω ((b : ℤ) ^ 2) := by
    have : (((K * b : ℕ) : ℤ) : ℝ) < ((-R ω ((b : ℤ) ^ 2) : ℤ) : ℝ) := by push_cast; exact hω
    exact_mod_cast this
  simp only [HR, Set.mem_setOf_eq]; omega

lemma nu_H (K b : ℕ) : nu (HL b ∩ HR K b) = P (HL b) * P (HR K b) := by
  have m1 := F_le _ _ (meas_HL b)
  have m2 := F_le _ _ (meas_HR K b)
  rw [nu_apply (m1.inter m2)]
  have h1 : P (HL b ∩ HR K b) = P (HL b) * P (HR K b) := by
    apply indepF _ (meas_HL b) (meas_HR K b)
    rw [Set.disjoint_left]; rintro p ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2
  have h2 : P (Op ∩ (HL b ∩ HR K b)) = P Op * P (HL b ∩ HR K b) := by
    apply indepF (I := {p | p.1 ≤ 0}) (J := {p | 0 < p.1}) _ Op_meas0
    · refine MeasurableSet.inter ?_ ?_
      · exact F_mono (by rintro p ⟨h1, _⟩; exact h1) _ (meas_HL b)
      · exact F_mono (by rintro p ⟨h1, _⟩; exact h1) _ (meas_HR K b)
    · rw [Set.disjoint_left]; intro p h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; omega
  rw [h2, h1, P_Op, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem A0_null : nu A0 = 0 := by
  by_contra hne
  set p := nu.real A0 with hp
  have hp0 : 0 < p := by
    rw [hp, Measure.real]; exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨K, hK⟩ := exists_nat_ge (16 / p)
  have hKp : 16 ≤ K * p := by rwa [div_le_iff₀ hp0] at hK
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hKp; norm_num at hKp
    · exact h
  obtain ⟨δ, hδ, hev⟩ := P_HR K
  set δ' : ℝ := (min δ 1 * 2⁻¹).toReal with hδ'
  have hδ'0 : 0 < δ' := by
    apply ENNReal.toReal_pos
    · exact mul_ne_zero (ne_of_gt (lt_min hδ one_pos)) (by simp)
    · exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (by simp)
  have hlim := (bb_tendsto).comp (tendsto_id.const_mul_atTop' hK0 : Tendsto (fun b : ℕ => K * b) atTop atTop)
  have hlim2 := hlim.eventually_lt_const (show (0 : ℝ) < p ^ 2 * δ' / 8 by positivity)
  obtain ⟨b, hb1, hb2, hb3⟩ := (hev.and (hlim2.and (eventually_gt_atTop 0))).exists
  set k := K * b with hk
  have hk0 : 0 < k := Nat.mul_pos hK0 hb3
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb3
  have hH : δ' ≤ nu.real (HL b ∩ HR K b) := by
    rw [Measure.real]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [nu_H, mul_comm]
    exact mul_le_mul' (P_HL b hb3) ((min_le_left _ _).trans hb1)
  have hkp : 16 * (b : ℝ) ≤ k * p := by
    have : (k : ℝ) * p = (K * p) * b := by rw [hk]; push_cast; ring
    rw [this]; nlinarith
  have hsub : ∀ᵐ ω ∂nu, ω ∈ HL b ∩ HR K b → ω ∈ {ω | (k * p / 2) ^ 2 ≤ (∑ i ∈ Finset.range k, g i ω) ^ 2} := by
    filter_upwards [ae_Pl] with ω hω h
    have h1 := I_le hω k (2 * b) ((b : ℤ) ^ 2) (by omega) (by positivity) h.2 h.1
    have h2 : (I k ω : ℝ) ≤ 3 * (2 * b) + 2 := by exact_mod_cast h1
    change (k * p / 2) ^ 2 ≤ (∑ i ∈ Finset.range k, g i ω) ^ 2
    rw [sum_g, ← hp]
    have h7 : (I k ω : ℝ) - k * p ≤ -(k * p / 2) := by linarith
    have h8 : 0 ≤ (k : ℝ) * p / 2 := by positivity
    nlinarith
  have hle : nu.real (HL b ∩ HR K b) ≤ nu.real {ω | (k * p / 2) ^ 2 ≤ (∑ i ∈ Finset.range k, g i ω) ^ 2} := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hint : Integrable (fun ω => (∑ i ∈ Finset.range k, g i ω) ^ 2) nu := by
    have e : (fun ω => (∑ i ∈ Finset.range k, g i ω) ^ 2) =
        fun ω => ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, g i ω * g j ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [e]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => gg_int i j
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint ((k * p / 2) ^ 2)
  have h5 := hmk.trans (second k)
  have h6 : (k * p / 2) ^ 2 * δ' ≤ 2 * k * ∑ m ∈ Finset.range k, |bb m| :=
    (mul_le_mul_of_nonneg_left (hH.trans hle) (sq_nonneg _)).trans h5
  simp only [Function.comp_def, ← hk] at hb2
  rw [inv_mul_eq_div, div_lt_iff₀ hkR] at hb2
  have h7 := mul_lt_mul_of_pos_left hb2 (show (0 : ℝ) < 2 * k by positivity)
  nlinarith

end Fin'

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534_c2.main := by
  exact Fin'.final Fin'.A0_null
