import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

/-!
Proof of Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R2.H2.R1.H3.

Any linear space on Fin 13 with at least 55 blocks, 7 <= |B| <= 11 large blocks (size 3..5),
and non-6-colorable large-block intersection graph contains 7 pairwise intersecting large blocks.
Method: pair-budget size bounds (<= 1 block of size 4 for |B| >= 9; all triples for |B| = 11),
minimal 7-critical subgraph G, Gallai 1963 disconnected-complement decomposition, and three
linear-space obstruction lemmas (K2 on 11 triples, K3 star/triangle on 10 blocks forcing a Fano
7-clique, and C5 double-count on degree-2 intersection points).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2283367d901d895e4afc5c6b50e031e44f43fe0a/proofs/Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L2167-L4465 (via LTS Wiki)
-- Credit: @bigdegenenergy (Apache-2.0) for E19GallaiS0Wave11 (Matchings, Gallai-Edmonds, and Gallai 1963 disconnected-complement theorem)

open Finset
open scoped Classical

namespace E19GallaiS0Wave11

def IsMatch {α : Type*} (G : Finset α) (adj : α → α → Prop) (m : α → α) : Prop :=
  (∀ x, m (m x) = x) ∧
  (∀ x, m x ≠ x → x ∈ G ∧ m x ∈ G ∧ adj x (m x))

def cov {α : Type*} [DecidableEq α] (G : Finset α) (m : α → α) : Finset α := G.filter fun x => m x ≠ x

lemma isMatch_id {α : Type*} (G : Finset α) (adj : α → α → Prop) : IsMatch G adj id :=
  ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩

lemma isMatch_inj {α : Type*} {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Function.Injective m := fun _ _ h => by
  have := congrArg m h; rwa [hm.1, hm.1] at this

section Matchings

variable {α : Type*} [DecidableEq α]

lemma isMatch_mem_cov_iff {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) {x : α} :
    x ∈ cov G m ↔ m x ≠ x := by
  simp only [cov, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (hm.2 x h).1

lemma isMatch_swap_pair {G : Finset α} {adj : α → α → Prop} (hadj_symm : ∀ x y, adj x y → adj y x)
    {m : α → α} (hm : IsMatch G adj m) {u v : α} (hu : u ∈ G) (hv : v ∈ G) (huv : u ≠ v)
    (hmu : m u = u) (hmv : m v = v) (hadj : adj u v) :
    let m' := fun x => if x = u then v else if x = v then u else m x
    IsMatch G adj m' ∧ cov G m' = insert u (insert v (cov G m)) := by
  intro m'
  have hne : ∀ x, m x = u → x = u := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmu] at this; exact this
  have hnev : ∀ x, m x = v → x = v := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmv] at this; exact this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; dsimp only [m']
    by_cases hxu : x = u
    · subst hxu; simp [huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [if_neg hxu, if_neg hxv]
        have h1 : m x ≠ u := fun h => hxu (hne x h)
        have h2 : m x ≠ v := fun h => hxv (hnev x h)
        rw [if_neg h1, if_neg h2, hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl]; exact ⟨hu, hv, hadj⟩
    · by_cases hxv : x = v
      · subst hxv; rw [if_neg huv.symm, if_pos rfl]; exact ⟨hv, hu, hadj_symm _ _ hadj⟩
      · rw [if_neg hxu, if_neg hxv] at hx ⊢; exact hm.2 x hx
  · ext x; simp only [cov, Finset.mem_filter, Finset.mem_insert, m']
    by_cases hxu : x = u
    · subst hxu; simp [hu, huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [hv, huv, hxu]
      · simp [hxu, hxv]

lemma isMatch_erase_edge {G : Finset α} {adj : α → α → Prop}
    {m : α → α} (hm : IsMatch G adj m) {a : α} :
    let m' := fun x => if x = a ∨ x = m a then x else m x
    IsMatch (G.erase a) adj m' ∧
      (m a ≠ a → cov (G.erase a) m' = ((cov G m).erase a).erase (m a)) ∧
      (m a = a → cov (G.erase a) m' = cov G m) := by
  intro m'
  have hne : ∀ x, m x = a ↔ x = m a := fun x =>
    ⟨fun h => by rw [← h, hm.1], fun h => by rw [h, hm.1]⟩
  have hne2 : ∀ x, m x = m a ↔ x = a := fun x =>
    ⟨fun h => isMatch_inj hm h, fun h => by rw [h]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x; dsimp only [m']
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h]
      have h' : ¬(m x = a ∨ m x = m a) := by
        rintro (h1 | h2)
        · exact h (Or.inr ((hne x).mp h1))
        · exact h (Or.inl ((hne2 x).mp h2))
      rw [if_neg h', hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h] at hx; exact (hx rfl).elim
    · rw [if_neg h] at hx ⊢
      push Not at h
      have hmx : m x ≠ a := fun he => h.2 ((hne x).mp he)
      obtain ⟨hxG, hmxG, hadj⟩ := hm.2 x hx
      exact ⟨Finset.mem_erase.mpr ⟨h.1, hxG⟩, Finset.mem_erase.mpr ⟨hmx, hmxG⟩, hadj⟩
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxma : x = m a
      · subst hxma; simp
      · simp [hxa, hxma]
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · simp [hxa, hma]

lemma cov_card_even {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Even (cov G m).card := by
  have hind : ∀ k : ℕ, ∀ S : Finset α, S.card ≤ k →
      (∀ x ∈ S, m x ∈ S ∧ m x ≠ x) → Even S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS _
      have h0 : S.card = 0 := Nat.eq_zero_of_le_zero hS
      rw [h0]; exact ⟨0, rfl⟩
    | succ k ih =>
      intro S hS hcl
      by_cases hSe : S = ∅
      · subst hSe; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        have hma : m a ∈ S := (hcl a ha).1
        have hne : m a ≠ a := (hcl a ha).2
        let S' := (S.erase a).erase (m a)
        have hS'card : S'.card + 2 = S.card := by
          have h1 : m a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hma⟩
          have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          have h3 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          omega
        have hcl' : ∀ x ∈ S', m x ∈ S' ∧ m x ≠ x := by
          intro x hx
          obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp h2
          refine ⟨Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hm he),
            Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hm.1]), (hcl x hxS).1⟩⟩, (hcl x hxS).2⟩
        have hev := ih S' (by omega) hcl'
        rw [← hS'card]
        exact hev.add ⟨1, rfl⟩
  refine hind (cov G m).card (cov G m) le_rfl fun x hx => ?_
  have hne : m x ≠ x := (Finset.mem_filter.mp hx).2
  have hmxne : m (m x) ≠ m x := by rw [hm.1]; exact hne.symm
  exact ⟨Finset.mem_filter.mpr ⟨(hm.2 x hne).2.1, hmxne⟩, hne⟩

def altSeq (m1 m2 : α → α) (y : α) : ℕ → α
  | 0 => y
  | k + 1 => if k % 2 = 0 then m1 (altSeq m1 m2 y k) else m2 (altSeq m1 m2 y k)

/-- Alternating-path swap lemma between two matchings `m1, m2` on `G` starting from `y ∈ G` with `m2 y = y`. -/
lemma alt_path_swap {G : Finset α} {adj : α → α → Prop}
    {m1 m2 : α → α} (hm1 : IsMatch G adj m1) (hm2 : IsMatch G adj m2)
    {y : α} (hyG : y ∈ G) (hm2y : m2 y = y) :
    ∃ (P : Finset α) (z : α),
      P ⊆ G ∧ y ∈ P ∧ z ∈ P ∧
      (∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P) ∧
      (let m1' := fun x => if x ∈ P then m2 x else m1 x
       let m2' := fun x => if x ∈ P then m1 x else m2 x
       IsMatch G adj m1' ∧ IsMatch G adj m2' ∧
       ((m1 z = z ∧ (∀ x ∈ P, m1 x = x → x = z) ∧ (cov G m1').card = (cov G m1).card ∧ m1' y = y ∧
         (cov G m2').card = (cov G m2).card ∧ m2' z = z ∧
         (∀ w ∈ G, w ∉ P → m1' w = m1 w ∧ m2' w = m2 w)) ∨
        (m2 z = z ∧ z ≠ y ∧ (cov G m2').card = (cov G m2).card + 2 ∧
         (cov G m1').card + 2 = (cov G m1).card))) := by
  classical
  let s := altSeq m1 m2 y
  have hs_step_even : ∀ k, k % 2 = 0 → s (k + 1) = m1 (s k) := fun k hk => by
    simp only [s, altSeq, if_pos hk]
  have hs_step_odd : ∀ k, k % 2 = 1 → s (k + 1) = m2 (s k) := fun k hk => by
    have hne : k % 2 ≠ 0 := by omega
    simp only [s, altSeq, if_neg hne]
  have hs_mem : ∀ k, s k ∈ G := by
    intro k
    induction k with
    | zero => exact hyG
    | succ k ih =>
      by_cases hk : k % 2 = 0
      · rw [hs_step_even k hk]
        by_cases h : m1 (s k) = s k
        · rw [h]; exact ih
        · exact (hm1.2 (s k) h).2.1
      · have hk1 : k % 2 = 1 := by omega
        rw [hs_step_odd k hk1]
        by_cases h : m2 (s k) = s k
        · rw [h]; exact ih
        · exact (hm2.2 (s k) h).2.1
  have hs_inj : ∀ t, (∀ k < t, s (k + 1) ≠ s k) →
      ∀ i ≤ t, ∀ j ≤ t, i < j → s i ≠ s j := by
    intro t hne
    have hbyj : ∀ j ≤ t, ∀ i < j, s i ≠ s j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjt i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : 1 ≤ j := by omega
          by_cases hjp : (j - 1) % 2 = 0
          · have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = m1 y := by
              have := congrArg m1 heq; rw [hm1.1] at this; exact this.symm
            have hs1 : s 1 = m1 y := hs_step_even 0 (by omega)
            rw [← hs1] at hjm
            by_cases hj1eq : j - 1 = 0
            · have : j = 1 := by omega
              subst this; exact hne 0 (by omega) heq.symm
            · have hjgt : 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (by omega) 1 hjgt hjm.symm
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = y := by
              have := congrArg m2 heq; rw [hm2.1, hm2y] at this; exact this.symm
            have hjm_eq : s j = s (j - 1) := by rw [hsj, ← heq, hjm]
            exact hne (j - 1) (by omega) (by
              have h1 : (j - 1) + 1 = j := by omega
              rwa [h1])
        · have hi1 : 1 ≤ i := by omega
          have hj1 : 1 ≤ j := by omega
          by_cases hip : (i - 1) % 2 = 0 <;> by_cases hjp : (j - 1) % 2 = 0
          · have hsi : s i = m1 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (i - 1) hip
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm1 heq)
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m2 (s i) := hs_step_odd i (by omega)
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm2.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m1 (s i) := hs_step_even i (by omega)
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm1.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi : s i = m2 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (i - 1) hip1
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm2 heq)
    exact fun i _ j hj hij => hbyj j hj i hij
  have hex_stop : ∃ t, s (t + 1) = s t := by
    by_contra hall; push Not at hall
    have hinj : Set.InjOn s (Finset.range (G.card + 1) : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs_inj G.card (fun k _ => hall k) i hi' j hj' hlt heq
      · exact hs_inj G.card (fun k _ => hall k) j hj' i hi' hgt heq.symm
    have hcard : ((Finset.range (G.card + 1)).image s).card = G.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : (Finset.range (G.card + 1)).image s ⊆ G := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
    have := Finset.card_le_card hsub; omega
  let t := Nat.find hex_stop
  have ht_eq : s (t + 1) = s t := Nat.find_spec hex_stop
  have ht_min : ∀ k < t, s (k + 1) ≠ s k := fun k hk => Nat.find_min hex_stop hk
  let P := (Finset.range (t + 1)).image s
  have hPsub : P ⊆ G := fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
  have hyP : y ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hzP : s t ∈ P := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hPcl : ∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    constructor
    · by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · rw [hkeq]
          have : m1 (s t) = s t := by rw [← hs_step_even t (hkeq ▸ hkp), ht_eq]
          rw [this]; exact hzP
        · rw [← hs_step_even k hkp]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hkm : (k - 1) % 2 = 0 := by omega
        have h1 : s k = m1 (s (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1]; exact hs_step_even (k - 1) hkm
        rw [h1, hm1.1]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hk0 : k = 0
      · rw [hk0]; change m2 y ∈ P; rw [hm2y]; exact hyP
      · by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · rw [hkeq]
            have : m2 (s t) = s t := by rw [← hs_step_odd t (hkeq ▸ hkp), ht_eq]
            rw [this]; exact hzP
          · rw [← hs_step_odd k hkp]
            exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hkm : (k - 1) % 2 = 1 := by omega
          have h1 : s k = m2 (s (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1]; exact hs_step_odd (k - 1) hkm
          rw [h1, hm2.1]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  let m1' := fun x => if x ∈ P then m2 x else m1 x
  let m2' := fun x => if x ∈ P then m1 x else m2 x
  have hcl_out : ∀ x, x ∉ P → m1 x ∉ P ∧ m2 x ∉ P := fun x hx =>
    ⟨fun h => hx (by have := (hPcl _ h).1; rwa [hm1.1] at this),
     fun h => hx (by have := (hPcl _ h).2; rwa [hm2.1] at this)⟩
  have hm1' : IsMatch G adj m1' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m1']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).2, hm2.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).1, hm1.1]
    · dsimp only [m1'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm2.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm1.2 x hx
  have hm2' : IsMatch G adj m2' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m2']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).1, hm1.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).2, hm2.1]
    · dsimp only [m2'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm1.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm2.2 x hx
  have hinjP : Set.InjOn s (Finset.range (t + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_inj t ht_min i hi' j hj' hlt heq
    · exact hs_inj t ht_min j hj' i hi' hgt heq.symm
  have hPcard : P.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinjP, Finset.card_range]
  have hm1_on_P : ∀ k ≤ t, m1 (s k) = s k ↔ (k = t ∧ t % 2 = 0) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · exact ⟨hkeq, hkeq ▸ hkp⟩
        · exfalso; exact ht_min k (by omega) (by rw [hs_step_even k hkp, heq])
      · exfalso
        have hkm : (k - 1) % 2 = 0 := by omega
        have hk1 : s k = m1 (s (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          rw [this]; exact hs_step_even (k - 1) hkm
        have hprev : s (k - 1) = s k := by
          have := congrArg m1 hk1; rw [hm1.1, heq] at this; exact this.symm
        exact ht_min (k - 1) (by omega) (by
          have : (k - 1) + 1 = k := by omega
          rw [this]; exact hprev.symm)
    · rintro ⟨hkt, hte⟩; rw [hkt, ← hs_step_even t hte, ht_eq]
  have hm2_on_P : ∀ k ≤ t, m2 (s k) = s k ↔ (k = 0 ∨ (k = t ∧ t % 2 = 1)) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · exact ⟨hkeq, hkeq ▸ hkp⟩
          · exfalso; exact ht_min k (by omega) (by rw [hs_step_odd k hkp, heq])
        · exfalso
          have hkm : (k - 1) % 2 = 1 := by omega
          have hk1 : s k = m2 (s (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            rw [this]; exact hs_step_odd (k - 1) hkm
          have hprev : s (k - 1) = s k := by
            have := congrArg m2 hk1; rw [hm2.1, heq] at this; exact this.symm
          exact ht_min (k - 1) (by omega) (by
            have : (k - 1) + 1 = k := by omega
            rw [this]; exact hprev.symm)
    · rintro (rfl | ⟨hkt, hto⟩)
      · exact hm2y
      · rw [hkt, ← hs_step_odd t hto, ht_eq]
  have hcov_split : ∀ m : α → α, (cov G m).card = (P.filter fun x => m x ≠ x).card + ((G \ P).filter fun x => m x ≠ x).card := by
    intro m
    have hdisj : Disjoint (P.filter fun x => m x ≠ x) ((G \ P).filter fun x => m x ≠ x) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxG, hne⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxP, hne⟩
      · exact Or.inr ⟨⟨hxG, hxP⟩, hne⟩
    · rintro (⟨hxP, hne⟩ | ⟨⟨hxG, _⟩, hne⟩)
      · exact ⟨hPsub hxP, hne⟩
      · exact ⟨hxG, hne⟩
  have hout_m1' : ((G \ P).filter fun x => m1' x ≠ x) = ((G \ P).filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m1']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hout_m2' : ((G \ P).filter fun x => m2' x ≠ x) = ((G \ P).filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m2']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hin_m1' : (P.filter fun x => m1' x ≠ x) = (P.filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m1']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  have hin_m2' : (P.filter fun x => m2' x ≠ x) = (P.filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m2']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  refine ⟨P, s t, hPsub, hyP, hzP, hPcl, hm1', hm2', ?_⟩
  by_cases hte : t % 2 = 0
  · left
    have hm1z : m1 (s t) = s t := (hm1_on_P t le_rfl).mpr ⟨rfl, hte⟩
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P.erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm1z), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
        exact hxne (by rw [hkt])
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = P.erase y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨_, hto⟩
        · exact hxne rfl
        · omega
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t := by
      rw [hm1P_eq, Finset.card_erase_of_mem hzP, hPcard]; omega
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t := by
      rw [hm2P_eq, Finset.card_erase_of_mem hyP, hPcard]; omega
    refine ⟨hm1z, ?_, ?_, ?_, ?_, ?_, fun w _ hwNP => ⟨by simp [hwNP], by simp [hwNP]⟩⟩
    · intro x hxP hmx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp hmx
      rw [hkt]
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]
    · dsimp only [m1']; rw [if_pos hyP]; exact hm2y
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]
    · dsimp only [m2']; rw [if_pos hzP]; exact hm1z
  · right
    have hto : t % 2 = 1 := by omega
    have hm2z : m2 (s t) = s t := (hm2_on_P t le_rfl).mpr (Or.inr ⟨rfl, hto⟩)
    have hzy : s t ≠ y := (hs_inj t ht_min 0 (by omega) t le_rfl (by omega)).symm
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxP he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨_, hte⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
      omega
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = (P.erase y).erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        exact ⟨fun he => hne (he ▸ hm2z), fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxz, hxy, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨rfl, _⟩
        · exact hxy rfl
        · exact hxz rfl
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t + 1 := by rw [hm1P_eq, hPcard]
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t - 1 := by
      have hz' : s t ∈ P.erase y := Finset.mem_erase.mpr ⟨hzy, hzP⟩
      rw [hm2P_eq, Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hyP, hPcard]; omega
    have ht1 : 1 ≤ t := by omega
    refine ⟨hm2z, hzy, ?_, ?_⟩
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]; omega
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]; omega

/-- Maximum covered-vertex count (`2 * ν(G)`) of a matching on `(G, adj)`. -/
noncomputable def maxCov (G : Finset α) (adj : α → α → Prop) : ℕ :=
  sSup {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}

lemma maxCov_le_card (G : Finset α) (adj : α → α → Prop) : maxCov G adj ≤ G.card := by
  apply csSup_le
  · exact ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  · rintro k ⟨m, _, rfl⟩; exact Finset.card_filter_le _ _

lemma le_maxCov {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    (cov G m).card ≤ maxCov G adj := by
  apply le_csSup
  · exact ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  · exact ⟨m, hm, rfl⟩

lemma exists_maxMatch (G : Finset α) (adj : α → α → Prop) :
    ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj := by
  have hne : {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}.Nonempty :=
    ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  have hbdd : BddAbove {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k} :=
    ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  exact Nat.sSup_mem hne hbdd

/-- The Gallai-Edmonds sets `D(G)`, `A(G)`, `C(G)`. -/
noncomputable def geD (G : Finset α) (adj : α → α → Prop) : Finset α :=
  G.filter fun v => ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj ∧ m v = v

noncomputable def geA (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj).filter fun a => ∃ y ∈ geD G adj, adj a y

noncomputable def geC (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj) \ geA G adj

lemma maxCov_erase_of_not_mem_geD {G : Finset α} {adj : α → α → Prop}
    {a : α} (haG : a ∈ G) (haND : a ∉ geD G adj) :
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨m, hm, hmcard⟩ := exists_maxMatch G adj
  have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmcard, h⟩)
  obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
  have hle1 : maxCov G adj - 2 ≤ maxCov (G.erase a) adj := by
    have h1 := le_maxCov hm'
    rw [hcov' hma] at h1
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  have hle2 : maxCov (G.erase a) adj + 2 ≤ maxCov G adj := by
    obtain ⟨m0, hm0, hm0card⟩ := exists_maxMatch (G.erase a) adj
    have hm0G : IsMatch G adj m0 :=
      ⟨hm0.1, fun x hx => let ⟨h1, h2, h3⟩ := hm0.2 x hx; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
    have hm0a : m0 a = a := by
      by_contra hne
      exact (Finset.mem_erase.mp (hm0.2 a hne).1).1 rfl
    have hcov_eq : cov G m0 = cov (G.erase a) m0 := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxG, hne⟩
        exact ⟨⟨fun he => hne (he ▸ hm0a), hxG⟩, hne⟩
      · rintro ⟨⟨_, hxG⟩, hne⟩; exact ⟨hxG, hne⟩
    have hlt : (cov G m0).card < maxCov G adj := by
      have hle := le_maxCov hm0G
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso; exact haND (Finset.mem_filter.mpr ⟨haG, m0, hm0G, heq, hm0a⟩)
    have hev1 := cov_card_even hm0G
    have hev2 := cov_card_even hm
    rw [hcov_eq, hm0card] at hlt hev1
    rw [hmcard] at hev2
    rcases hev1 with ⟨r1, hr1⟩; rcases hev2 with ⟨r2, hr2⟩; omega
  have hge2 : 2 ≤ maxCov G adj := by
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  omega

/-- **Lovász's 1975 Stability Lemma**: deleting any vertex `a ∈ A(G)` preserves `D(G)`! -/
lemma lovasz_stability {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {a : α} (haA : a ∈ geA G adj) :
    geD (G.erase a) adj = geD G adj ∧
    geA (G.erase a) adj = (geA G adj).erase a ∧
    geC (G.erase a) adj = geC G adj ∧
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨haG_ND, y, hyD, hay⟩ := Finset.mem_filter.mp haA
  obtain ⟨haG, haND⟩ := Finset.mem_sdiff.mp haG_ND
  have hmc : maxCov (G.erase a) adj + 2 = maxCov G adj := maxCov_erase_of_not_mem_geD haG haND
  have hDeq : geD (G.erase a) adj = geD G adj := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxG', m1, hm1, hm1c, hm1x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxa, hxG⟩ := Finset.mem_erase.mp hxG'
      by_contra hxND
      have hm1G : IsMatch G adj m1 :=
        ⟨hm1.1, fun u hu => let ⟨h1, h2, h3⟩ := hm1.2 u hu; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
      have hm1a : m1 a = a := by
        by_contra hne; exact (Finset.mem_erase.mp (hm1.2 a hne).1).1 rfl
      have hcov1 : cov G m1 = cov (G.erase a) m1 := by
        ext u; simp only [cov, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huG, hne⟩; exact ⟨⟨fun he => hne (he ▸ hm1a), huG⟩, hne⟩
        · rintro ⟨⟨_, huG⟩, hne⟩; exact ⟨huG, hne⟩
      have hm1G_card : (cov G m1).card + 2 = maxCov G adj := by rw [hcov1, hm1c]; exact hmc
      obtain ⟨hyG, m2, hm2, hm2c, hm2y⟩ := Finset.mem_filter.mp hyD
      obtain ⟨P, z, hPG, hyP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm1G hm2 hyG hm2y
      rcases hres with ⟨hm1z, _, hm1'c, hm1'y, hm2'c, hm2'z, hout⟩ | ⟨_, _, hm2'c, _⟩
      · by_cases hzx : z = x
        · subst hzx
          exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
        · by_cases hza : z = a
          · subst hza
            exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
          · have haNP : a ∉ P := by
              intro haP
              have hm2a : m2 a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m2, hm2, hm2c, h⟩)
              -- If a ∈ P, then m1' a = m2 a ≠ a, yet m1 a = a so a must be the unique m1-fixed point z of P!
              --Wait: let's prove `∀ u ∈ P, m1 u = u → u = z` directly from `hm2'z`!
              -- Even simpler: if a ∈ P, m2' a = m1 a = a, contradicting a ∉ D(G) since m2' is a max matching!
              have hm2'a : (if a ∈ P then m1 a else m2 a) = a := by rw [if_pos haP, hm1a]
              exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'a⟩)
            have hxNP : x ∉ P := by
              intro hxP
              have hm2'x : (if x ∈ P then m1 x else m2 x) = x := by rw [if_pos hxP, hm1x]
              exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'x⟩)
            have hm1'a : (if a ∈ P then m2 a else m1 a) = a := by rw [if_neg haNP, hm1a]
            have hm1'x : (if x ∈ P then m2 x else m1 x) = x := by rw [if_neg hxNP, hm1x]
            have hya : a ≠ y := fun h => haND (h ▸ hyD)
            obtain ⟨hm1'', hcov''⟩ := isMatch_swap_pair hadj_symm hm1' haG hyG hya hm1'a hm1'y hay
            have haNC : a ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'a
            have hyNC : y ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'y
            have hcard'' : (cov G (fun u => if u = a then y else if u = y then a else
                if u ∈ P then m2 u else m1 u)).card = maxCov G adj := by
              rw [hcov'', Finset.card_insert_of_notMem (by simp [hya, haNC]),
                  Finset.card_insert_of_notMem hyNC, hm1'c]
              exact hm1G_card
            have hxy : x ≠ y := fun h => hxND (h ▸ hyD)
            have hm1''x : (if x = a then y else if x = y then a else
                if x ∈ P then m2 x else m1 x) = x := by
              rw [if_neg hxa, if_neg hxy]; exact hm1'x
            exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm1'', hcard'', hm1''x⟩)
      · have hle := le_maxCov hm2'
        omega
    · intro hx
      obtain ⟨hxG, m, hm, hmc, hmx⟩ := Finset.mem_filter.mp hx
      have hxa : x ≠ a := fun h => haND (h ▸ hx)
      have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmc, h⟩)
      obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
      have hm'c : (cov (G.erase a) (fun x => if x = a ∨ x = m a then x else m x)).card = maxCov (G.erase a) adj := by
        rw [hcov' hma]
        have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
        have hma_in : m a ∈ (cov G m).erase a :=
          Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
        have h2 := Finset.card_erase_add_one hma_in
        have h3 := Finset.card_erase_add_one ha_in
        omega
      have hm'x : (if x = a ∨ x = m a then x else m x) = x := by
        by_cases h : x = a ∨ x = m a
        · rw [if_pos h]
        · rw [if_neg h, hmx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxG⟩, _, hm', hm'c, hm'x⟩
  have hAeq : geA (G.erase a) adj = (geA G adj).erase a := by
    ext x; simp only [geA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hDeq]
    tauto
  have hCeq : geC (G.erase a) adj = geC G adj := by
    ext x; simp only [geC, Finset.mem_sdiff, Finset.mem_erase, hDeq, hAeq]
    constructor
    · rintro ⟨⟨⟨hxa, hxG⟩, hxND⟩, hxNA⟩
      exact ⟨⟨hxG, hxND⟩, fun h => hxNA ⟨hxa, h⟩⟩
    · rintro ⟨⟨hxG, hxND⟩, hxNA⟩
      refine ⟨⟨⟨fun he => hxNA (he ▸ haA), hxG⟩, hxND⟩, fun ⟨_, h⟩ => hxNA h⟩
  exact ⟨hDeq, hAeq, hCeq, hmc⟩

end Matchings

section GallaiEdmonds

variable {α : Type*} [DecidableEq α]

noncomputable def reachAdj (G : Finset α) (adj : α → α → Prop) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | k + 1 =>
    let R := reachAdj G adj S k
    R ∪ G.filter fun u => ∃ v ∈ R, adj u v

lemma reachAdj_mono (G : Finset α) (adj : α → α → Prop) (S : Finset α) {i j : ℕ} (h : i ≤ j) :
    reachAdj G adj S i ⊆ reachAdj G adj S j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma reachAdj_subset {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    ∀ k, reachAdj G adj S k ⊆ G
  | 0 => hSG
  | k + 1 => Finset.union_subset (reachAdj_subset hSG k) (Finset.filter_subset _ _)

lemma reachAdj_step_mem {G S : Finset α} {adj : α → α → Prop} {k : ℕ} {u v : α}
    (hu : u ∈ G) (hv : v ∈ reachAdj G adj S k) (huv : adj u v) :
    u ∈ reachAdj G adj S (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩)

lemma reachAdj_fixpoint {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    reachAdj G adj S (G.card + 1) = reachAdj G adj S G.card := by
  have hex : ∃ k ≤ G.card, reachAdj G adj S (k + 1) = reachAdj G adj S k := by
    by_contra hall; push Not at hall
    have hlt : ∀ k ≤ G.card + 1, k ≤ (reachAdj G adj S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hsub : reachAdj G adj S k ⊆ reachAdj G adj S (k + 1) := Finset.subset_union_left
        have hne : reachAdj G adj S k ≠ reachAdj G adj S (k + 1) := (hall k (by omega)).symm
        have hss : reachAdj G adj S k ⊂ reachAdj G adj S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hcard := Finset.card_lt_card hss
        have hih := ih (by omega); omega
    have h1 := hlt (G.card + 1) le_rfl
    have h2 := Finset.card_le_card (reachAdj_subset (adj := adj) hSG (G.card + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hconst : ∀ t, reachAdj G adj S (k + t) = reachAdj G adj S k := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj S (k + (t + 1)) =
          reachAdj G adj S (k + t) ∪ G.filter fun u => ∃ v ∈ reachAdj G adj S (k + t), adj u v := rfl
      rw [h1, ih]; exact hfix
  have h1 : G.card + 1 = k + (G.card + 1 - k) := by omega
  have h2 : G.card = k + (G.card - k) := by omega
  rw [h1, h2, hconst, hconst]

noncomputable def compOf (G : Finset α) (adj : α → α → Prop) (r : α) : Finset α :=
  reachAdj G adj {r} G.card

noncomputable def comps (G : Finset α) (adj : α → α → Prop) : Finset (Finset α) :=
  G.image (compOf G adj)

lemma mem_compOf_self {G : Finset α} {adj : α → α → Prop} {r : α} :
    r ∈ compOf G adj r :=
  reachAdj_mono G adj {r} (Nat.zero_le _) (Finset.mem_singleton_self r)

lemma compOf_subset {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G) :
    compOf G adj r ⊆ G :=
  reachAdj_subset (Finset.singleton_subset_iff.mpr hr) G.card

lemma compOf_closed {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G)
    {u v : α} (hu : u ∈ compOf G adj r) (hv : v ∈ G) (hvu : adj v u) :
    v ∈ compOf G adj r := by
  have h1 : v ∈ reachAdj G adj {r} (G.card + 1) := reachAdj_step_mem hv hu hvu
  rwa [reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hr)] at h1

lemma reachAdj_trans {G : Finset α} {adj : α → α → Prop}
    {r u v : α} (hu : u ∈ reachAdj G adj {r} k) (hv : v ∈ reachAdj G adj {u} j) :
    v ∈ reachAdj G adj {r} (k + j) := by
  induction j generalizing v with
  | zero =>
    have hvu : v = u := Finset.mem_singleton.mp hv
    subst hvu; simpa using hu
  | succ j ih =>
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact reachAdj_mono G adj {r} (by omega) (ih h1)
    · obtain ⟨hvG, w, hw, hvw⟩ := Finset.mem_filter.mp h2
      have hw' : w ∈ reachAdj G adj {r} (k + j) := ih hw
      have : k + (j + 1) = (k + j) + 1 := by omega
      rw [this]; exact reachAdj_step_mem hvG hw' hvw

lemma reachAdj_symm {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ reachAdj G adj {r} k) :
    r ∈ reachAdj G adj {u} k := by
  induction k generalizing u with
  | zero =>
    have h : u = r := Finset.mem_singleton.mp hu
    subst h; exact Finset.mem_singleton_self _
  | succ k ih =>
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact reachAdj_mono G adj {u} (by omega) (ih h1)
    · obtain ⟨huG, w, hw, huw⟩ := Finset.mem_filter.mp h2
      have h1 : w ∈ reachAdj G adj {u} 1 :=
        reachAdj_step_mem (reachAdj_subset (Finset.singleton_subset_iff.mpr hr) k hw)
          (Finset.mem_singleton_self u) (hadj_symm u w huw)
      have h2 := ih hw
      have h3 := reachAdj_trans h1 h2
      have heq : 1 + k = k + 1 := by omega
      rwa [heq] at h3

lemma compOf_eq_of_mem {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ compOf G adj r) :
    compOf G adj u = compOf G adj r := by
  have huG : u ∈ G := compOf_subset hr hu
  have hfix : ∀ a ∈ G, ∀ t, reachAdj G adj {a} (G.card + t) = compOf G adj a := by
    intro a ha t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj {a} (G.card + (t + 1)) =
          reachAdj G adj {a} (G.card + t) ∪ G.filter fun x => ∃ y ∈ reachAdj G adj {a} (G.card + t), adj x y := rfl
      rw [h1, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr ha)
  ext x
  constructor
  · intro hx
    have h1 := reachAdj_trans hu hx
    rwa [hfix r hr G.card] at h1
  · intro hx
    have hr_in : r ∈ compOf G adj u := reachAdj_symm hadj_symm hr hu
    have h1 := reachAdj_trans hr_in hx
    rwa [hfix u huG G.card] at h1

lemma comps_partition {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    (∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y) ∧
    (∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2) ∧
    (comps G adj).biUnion id = G ∧
    ∑ K ∈ comps G adj, K.card = G.card := by
  have h1 : ∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y := by
    intro K hK
    obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨compOf_subset hrG, ⟨r, mem_compOf_self⟩, fun x hx y hy hxy => ?_⟩
    obtain ⟨hyG, hyNK⟩ := Finset.mem_sdiff.mp hy
    exact hyNK (compOf_closed hrG hx hyG (hadj_symm x y hxy))
  have h2 : ∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2 := by
    intro K1 hK1 K2 hK2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hK1
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hK2
    exact hne ((compOf_eq_of_mem hadj_symm hr1 hx1).symm.trans (compOf_eq_of_mem hadj_symm hr2 hx2))
  have h3 : (comps G adj).biUnion id = G := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hxK⟩; exact (h1 K hK).1 hxK
    · intro hxG; exact ⟨compOf G adj x, Finset.mem_image.mpr ⟨x, hxG, rfl⟩, mem_compOf_self⟩
  have h4 : ∑ K ∈ comps G adj, K.card = G.card := by
    conv_rhs => rw [← h3]
    rw [Finset.card_biUnion (t := id) (fun K1 hK1 K2 hK2 hne => h2 K1 hK1 K2 hK2 hne)]
    rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Matching on a disjoint union `G = G1 ∪ G2` with no cross edges splits cleanly. -/
lemma maxCov_union_sep {G G1 G2 : Finset α} {adj : α → α → Prop}
    (hsub1 : G1 ⊆ G) (hsub2 : G2 ⊆ G) (hdisj : Disjoint G1 G2) (hun : G1 ∪ G2 = G)
    (hsep : ∀ x ∈ G1, ∀ y ∈ G2, ¬ adj x y) :
    maxCov G adj = maxCov G1 adj + maxCov G2 adj ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∃ m1, IsMatch G1 adj m1 ∧ (cov G1 m1).card = maxCov G1 adj ∧ ∀ x ∈ G1, m1 x = m x) ∧
      (∃ m2, IsMatch G2 adj m2 ∧ (cov G2 m2).card = maxCov G2 adj ∧ ∀ x ∈ G2, m2 x = m x)) := by
  have hcl : ∀ m, IsMatch G adj m → ∀ x ∈ G1, m x ≠ x → m x ∈ G1 := by
    intro m hm x hx1 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h | h2
    · exact h
    · exfalso; exact hsep x hx1 (m x) h2 (hm.2 x hne).2.2
  have hcl2 : ∀ m, IsMatch G adj m → ∀ x ∈ G2, m x ≠ x → m x ∈ G2 := by
    intro m hm x hx2 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h1 | h
    · exfalso
      have hm_back : m (m x) = x := hm.1 x
      have hmxne : m (m x) ≠ m x := by rw [hm_back]; exact hne.symm
      exact hsep (m x) h1 x hx2 (by have h := (hm.2 (m x) hmxne).2.2; rwa [hm_back] at h)
    · exact h
  have hrestrict : ∀ m, IsMatch G adj m →
      let m1 := fun x => if x ∈ G1 then m x else x
      let m2 := fun x => if x ∈ G2 then m x else x
      IsMatch G1 adj m1 ∧ IsMatch G2 adj m2 ∧
      (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
    intro m hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x; dsimp only
      by_cases hx : x ∈ G1
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx1 : x ∈ G1
      · rw [if_pos hx1] at hx ⊢; exact ⟨hx1, hcl m hm x hx1 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx1] at hx; exact (hx rfl).elim
    · intro x; dsimp only
      by_cases hx : x ∈ G2
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl2 m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx2 : x ∈ G2
      · rw [if_pos hx2] at hx ⊢; exact ⟨hx2, hcl2 m hm x hx2 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx2] at hx; exact (hx rfl).elim
    · have hc1 : cov G1 (fun x => if x ∈ G1 then m x else x) = G1.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      have hc2 : cov G2 (fun x => if x ∈ G2 then m x else x) = G2.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [hc1, hc2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, ← hun]
      tauto
  have hle1 : maxCov G adj ≤ maxCov G1 adj + maxCov G2 adj := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch G adj
    obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
    rw [← hmc, hadd]; exact Nat.add_le_add (le_maxCov hm1) (le_maxCov hm2)
  have hle2 : maxCov G1 adj + maxCov G2 adj ≤ maxCov G adj := by
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch G1 adj
    obtain ⟨m2, hm2, hm2c⟩ := exists_maxMatch G2 adj
    let m := fun x => if x ∈ G1 then m1 x else if x ∈ G2 then m2 x else x
    have hm : IsMatch G adj m := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only [m]
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1]
          by_cases hne : m1 x = x
          · rw [hne, if_pos hx1, hne]
          · rw [if_pos (hm1.2 x hne).2.1, hm1.1]
        · rw [if_neg hx1]
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2]
            by_cases hne : m2 x = x
            · rw [hne, if_neg hx1, if_pos hx2, hne]
            · have hm2G2 : m2 x ∈ G2 := (hm2.2 x hne).2.1
              have hm2N1 : m2 x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hm2G2
              rw [if_neg hm2N1, if_pos hm2G2, hm2.1]
          · rw [if_neg hx2, if_neg hx1, if_neg hx2]
      · dsimp only [m] at hx ⊢
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1] at hx ⊢
          obtain ⟨h1, h2, h3⟩ := hm1.2 x hx; exact ⟨hsub1 h1, hsub1 h2, h3⟩
        · rw [if_neg hx1] at hx ⊢
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2] at hx ⊢
            obtain ⟨h1, h2, h3⟩ := hm2.2 x hx; exact ⟨hsub2 h1, hsub2 h2, h3⟩
          · rw [if_neg hx2] at hx; exact (hx rfl).elim
    have hcov_eq : (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
      have h1 : cov G m = cov G1 m1 ∪ cov G2 m2 := by
        ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun, m]
        constructor
        · rintro ⟨hx1 | hx2, hne⟩
          · rw [if_pos hx1] at hne; exact Or.inl ⟨hx1, hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            rw [if_neg hxN1, if_pos hx2] at hne; exact Or.inr ⟨hx2, hne⟩
        · rintro (⟨hx1, hne⟩ | ⟨hx2, hne⟩)
          · exact ⟨Or.inl hx1, by rw [if_pos hx1]; exact hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            exact ⟨Or.inr hx2, by rw [if_neg hxN1, if_pos hx2]; exact hne⟩
      rw [h1]; exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
    have := le_maxCov hm; omega
  have heq : maxCov G adj = maxCov G1 adj + maxCov G2 adj := by omega
  refine ⟨heq, fun m hm hmc => ?_⟩
  obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
  have h1 := le_maxCov hm1
  have h2 := le_maxCov hm2
  refine ⟨⟨_, hm1, by omega, fun x hx => by simp [hx]⟩, ⟨_, hm2, by omega, fun x hx => by simp [hx]⟩⟩

/-- In a connected graph `K` where EVERY vertex lies in `D(K)`, every max matching misses EXACTLY 1 vertex
(`maxCov K adj + 1 = K.card`, so `K.card` is odd!). -/
lemma factor_critical_of_all_geD {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (hKne : K.Nonempty) (hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u)
    (hallD : ∀ v ∈ K, v ∈ geD K adj) :
    maxCov K adj + 1 = K.card := by
  obtain ⟨r, hrK⟩ := hKne
  have hle1 : maxCov K adj + 1 ≤ K.card := by
    obtain ⟨_, m, hm, hmc, hmr⟩ := Finset.mem_filter.mp (hallD r hrK)
    have hrNC : r ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmr
    have hsub : cov K m ⊆ K.erase r := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => hrNC (he ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hrK
    omega
  by_contra hne
  have hlt : maxCov K adj + 2 ≤ K.card := by omega
  -- If maxCov + 2 <= K.card, every max matching misses >= 2 distinct vertices u, v in K.
  -- Choose (d, m, u, v) minimizing the BFS distance d with v ∈ reachAdj K adj {u} d!
  have hex_pair : ∃ d : ℕ, ∃ m u v, IsMatch K adj m ∧ (cov K m).card = maxCov K adj ∧
      u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ m u = u ∧ m v = v ∧ v ∈ reachAdj K adj {u} d := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch K adj
    have hunc : 2 ≤ (K \ cov K m).card := by
      have hsub : cov K m ⊆ K := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ cov K m).card)
    obtain ⟨huK, huNC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvK, hvNC⟩ := Finset.mem_sdiff.mp hv
    have hmu : m u = u := by by_contra h; exact huNC ((isMatch_mem_cov_iff hm).mpr h)
    have hmv : m v = v := by by_contra h; exact hvNC ((isMatch_mem_cov_iff hm).mpr h)
    exact ⟨K.card, m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hKconn u huK v hvK⟩
  let d := Nat.find hex_pair
  obtain ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hv_reach⟩ := Nat.find_spec hex_pair
  have hd_min : ∀ d' < d, ¬ ∃ m' u' v', IsMatch K adj m' ∧ (cov K m').card = maxCov K adj ∧
      u' ∈ K ∧ v' ∈ K ∧ u' ≠ v' ∧ m' u' = u' ∧ m' v' = v' ∧ v' ∈ reachAdj K adj {u'} d' :=
    fun d' hd' => Nat.find_min hex_pair hd'
  have hv_reach' : v ∈ reachAdj K adj {u} d := hv_reach
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0] at hv_reach'
    exact huv (Finset.mem_singleton.mp hv_reach').symm
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hd_eq] at hv_reach'
  rcases Finset.mem_union.mp hv_reach' with hprev | hstep
  · exact hd_min (d - 1) (by omega) ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hprev⟩
  · obtain ⟨_, w, hw_reach, hvw⟩ := Finset.mem_filter.mp hstep
    have hwK : w ∈ K := reachAdj_subset (Finset.singleton_subset_iff.mpr huK) (d - 1) hw_reach
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨hm', hcov'⟩ := isMatch_swap_pair hadj_symm hm huK hvK huv hmu hmv (hadj_symm v w hvw)
      have huNC : w ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmu
      have hvNC : v ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmv
      have hle := le_maxCov hm'
      rw [hcov', Finset.card_insert_of_notMem (by simp [huv, huNC]),
          Finset.card_insert_of_notMem hvNC, hmc] at hle
      omega
    · by_cases hwv : w = v
      · subst hwv
        exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hvK, huv, hmu, hmv, hw_reach⟩
      · have hmw : m w ≠ w := by
          intro hmw0
          exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hwK, Ne.symm hwu, hmu, hmw0, hw_reach⟩
        obtain ⟨_, m2, hm2, hm2c, hm2w⟩ := Finset.mem_filter.mp (hallD w hwK)
        obtain ⟨P, z, hPK, hwP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm hm2 hwK hm2w
        rcases hres with ⟨hmz, hm1_uniq, hm1'c, hm1'w, _, _, _⟩ | ⟨_, _, hm2'c, _⟩
        · have hv_reach_w : v ∈ reachAdj K adj {w} 1 :=
            reachAdj_step_mem hvK (Finset.mem_singleton_self w) hvw
          by_cases huP : u ∈ P
          · by_cases hvP : v ∈ P
            · exact huv ((hm1_uniq u huP hmu).trans (hm1_uniq v hvP hmv).symm)
            · have hd2 : 2 ≤ d := by
                by_contra hlt2
                have h0 : d - 1 = 0 := by omega
                rw [h0] at hw_reach; exact hwu (Finset.mem_singleton.mp hw_reach)
              have hm1'v : (if v ∈ P then m2 v else m v) = v := by rw [if_neg hvP, hmv]
              exact hd_min 1 (by omega) ⟨_, w, v, hm1', hm1'c.trans hmc, hwK, hvK, hwv, hm1'w, hm1'v, hv_reach_w⟩
          · have hm1'u : (if u ∈ P then m2 u else m u) = u := by rw [if_neg huP, hmu]
            exact hd_min (d - 1) (by omega) ⟨_, u, w, hm1', hm1'c.trans hmc, huK, hwK, Ne.symm hwu, hm1'u, hm1'w, hw_reach⟩
        · have hle := le_maxCov hm2'; omega

/-- **Gallai-Edmonds Structure Theorem** (proved via Lovász's 1975 Stability Lemma):
For any finite graph `(G, adj)` (with symmetric `adj`), letting `D = geD G adj`, `A = geA G adj`, `C = geC G adj`:
(1) `D, A, C` partition `G` and there are NO edges between `D` and `C`.
(2) Every component `K ∈ comps D adj` has odd cardinality (`maxCov K adj + 1 = K.card`, `Odd K.card`).
(3) `C` has even cardinality (`maxCov C adj = C.card`).
(4) `maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card`
    (equivalently, `G.card - maxCov G adj = (comps D adj).card - A.card`).
(5) Tightness: in EVERY maximum matching `m` of `G`:
    - `∀ x ∈ C, m x ∈ C ∧ m x ≠ x`,
    - `∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K`. -/
theorem gallai_edmonds {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    let D := geD G adj
    let A := geA G adj
    let C := geC G adj
    (D ⊆ G ∧ A ⊆ G ∧ C ⊆ G ∧ Disjoint D A ∧ Disjoint D C ∧ Disjoint A C ∧ D ∪ A ∪ C = G) ∧
    (∀ x ∈ D, ∀ y ∈ C, ¬ adj x y) ∧
    (∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
    (maxCov C adj = C.card ∧ Even C.card) ∧
    (maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card) ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∀ x ∈ C, m x ∈ C ∧ m x ≠ x) ∧
      (∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K)) := by
  have hbase : ∀ H : Finset α, geA H adj = ∅ →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card) := by
    intro H hA0
    let D := geD H adj
    let C := geC H adj
    have hDH : D ⊆ H := Finset.filter_subset _ _
    have hCH : C ⊆ H := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hDC_disj : Disjoint D C := by
      rw [Finset.disjoint_left]; intro x hxD hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
    have hDC_un : D ∪ C = H := by
      ext x; simp only [Finset.mem_union, D, C, geC, hA0, Finset.sdiff_empty, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩); exact hDH h; exact h
      · intro hx; by_cases h : x ∈ geD H adj; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
      intro x hxD y hyC hxy
      have hyH : y ∈ H := hCH hyC
      have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hyC
      have hyA : y ∈ geA H adj :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyH, hyND⟩, x, hxD, hadj_symm x y hxy⟩
      rw [hA0] at hyA; exact Finset.notMem_empty y hyA
    obtain ⟨hsplit, hrest⟩ := maxCov_union_sep hDH hCH hDC_disj hDC_un hDC_sep
    have hC_perf : maxCov C adj = C.card ∧ Even C.card := by
      have hle := maxCov_le_card C adj
      obtain ⟨mC, hmC, hmCc⟩ := exists_maxMatch C adj
      have hallC : ∀ v ∈ C, mC v ≠ v := by
        intro v hvC hmv
        obtain ⟨mD, hmD, hmDc⟩ := exists_maxMatch D adj
        let mH := fun x => if x ∈ D then mD x else if x ∈ C then mC x else x
        have hmH : IsMatch H adj mH := by
          refine ⟨fun x => ?_, fun x hx => ?_⟩
          · dsimp only [mH]
            by_cases hxD : x ∈ D
            · rw [if_pos hxD]
              by_cases hne : mD x = x
              · rw [hne, if_pos hxD, hne]
              · rw [if_pos (hmD.2 x hne).2.1, hmD.1]
            · rw [if_neg hxD]
              by_cases hxC : x ∈ C
              · rw [if_pos hxC]
                by_cases hne : mC x = x
                · rw [hne, if_neg hxD, if_pos hxC, hne]
                · have h1 : mC x ∈ C := (hmC.2 x hne).2.1
                  have h2 : mC x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h h1
                  rw [if_neg h2, if_pos h1, hmC.1]
              · rw [if_neg hxC, if_neg hxD, if_neg hxC]
          · dsimp only [mH] at hx ⊢
            by_cases hxD : x ∈ D
            · rw [if_pos hxD] at hx ⊢
              obtain ⟨h1, h2, h3⟩ := hmD.2 x hx; exact ⟨hDH h1, hDH h2, h3⟩
            · rw [if_neg hxD] at hx ⊢
              by_cases hxC : x ∈ C
              · rw [if_pos hxC] at hx ⊢
                obtain ⟨h1, h2, h3⟩ := hmC.2 x hx; exact ⟨hCH h1, hCH h2, h3⟩
              · rw [if_neg hxC] at hx; exact (hx rfl).elim
        have hcovH : (cov H mH).card = maxCov H adj := by
          have h1 : cov H mH = cov D mD ∪ cov C mC := by
            ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hDC_un, mH]
            constructor
            · rintro ⟨hxD | hxC, hne⟩
              · rw [if_pos hxD] at hne; exact Or.inl ⟨hxD, hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                rw [if_neg hxND, if_pos hxC] at hne; exact Or.inr ⟨hxC, hne⟩
            · rintro (⟨hxD, hne⟩ | ⟨hxC, hne⟩)
              · exact ⟨Or.inl hxD, by rw [if_pos hxD]; exact hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                exact ⟨Or.inr hxC, by rw [if_neg hxND, if_pos hxC]; exact hne⟩
          have hdisj_cov : Disjoint (cov D mD) (cov C mC) := Finset.disjoint_filter_filter hDC_disj
          rw [h1, Finset.card_union_of_disjoint hdisj_cov, hmDc, hmCc, hsplit]
        have hvND : v ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hvC
        have hmHv : mH v = v := by simp [mH, hvND, hvC, hmv]
        exact hvND (Finset.mem_filter.mpr ⟨hCH hvC, mH, hmH, hcovH, hmHv⟩)
      have hcov_eq : cov C mC = C := by
        ext x; simp only [cov, Finset.mem_filter, and_iff_left_iff_imp]; exact hallC x
      have heq : maxCov C adj = C.card := by rw [← hmCc, hcov_eq]
      exact ⟨heq, by rw [← heq, ← hmCc]; exact cov_card_even hmC⟩
    have hD_allD : ∀ v ∈ D, v ∈ geD D adj := by
      intro v hvD
      obtain ⟨_, mH, hmH, hmHc, hmHv⟩ := Finset.mem_filter.mp hvD
      obtain ⟨⟨mD, hmD, hmDc, hmDeq⟩, _⟩ := hrest mH hmH hmHc
      exact Finset.mem_filter.mpr ⟨hvD, mD, hmD, hmDc, by rw [hmDeq v hvD, hmHv]⟩
    obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
    have hK_fc : ∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card := by
      intro K hK
      obtain ⟨hKD, hKne, hKsep⟩ := hcp1 K hK
      have hKdisj : Disjoint K (D \ K) := Finset.disjoint_sdiff
      have hKun : K ∪ (D \ K) = D := Finset.union_sdiff_of_subset hKD
      obtain ⟨_, hKrest⟩ := maxCov_union_sep hKD Finset.sdiff_subset hKdisj hKun hKsep
      have hallK : ∀ v ∈ K, v ∈ geD K adj := by
        intro v hvK
        obtain ⟨_, mD, hmD, hmDc, hmDv⟩ := Finset.mem_filter.mp (hD_allD v (hKD hvK))
        obtain ⟨⟨mK, hmK, hmKc, hmKeq⟩, _⟩ := hKrest mD hmD hmDc
        exact Finset.mem_filter.mpr ⟨hvK, mK, hmK, hmKc, by rw [hmKeq v hvK, hmDv]⟩
      have hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u := by
        obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
        intro u hu v hv
        have heq_u : compOf D adj u = compOf D adj r := compOf_eq_of_mem hadj_symm hrD hu
        have hv_in : v ∈ compOf D adj u := by rw [heq_u]; exact hv
        have hstep : ∀ k, reachAdj D adj {u} k ⊆ reachAdj (compOf D adj r) adj {u} k := by
          intro k
          induction k with
          | zero => exact Subset.rfl
          | succ k ih =>
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_union_left _ (ih h1)
            · obtain ⟨hxD, w, hw, hxw⟩ := Finset.mem_filter.mp h2
              have hwK : w ∈ compOf D adj r :=
                reachAdj_subset (Finset.singleton_subset_iff.mpr hu) k (ih hw)
              have hxK : x ∈ compOf D adj r := compOf_closed hrD hwK hxD hxw
              exact reachAdj_step_mem hxK (ih hw) hxw
        have h1 : v ∈ reachAdj (compOf D adj r) adj {u} D.card := hstep D.card hv_in
        have hfix : ∀ t, reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) =
            compOf (compOf D adj r) adj u := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have h0 : reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + (t + 1)) =
                reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) ∪
                (compOf D adj r).filter fun x => ∃ y ∈ reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t), adj x y := rfl
            rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
        have hle_c : (compOf D adj r).card ≤ D.card := Finset.card_le_card (compOf_subset hrD)
        have h2 : D.card = (compOf D adj r).card + (D.card - (compOf D adj r).card) := by omega
        rw [h2, hfix] at h1; exact h1
      have hfc := factor_critical_of_all_geD hadj_symm hKne hKconn hallK
      obtain ⟨mK, hmK, hmKc⟩ := exists_maxMatch K adj
      obtain ⟨t, ht⟩ := cov_card_even hmK
      exact ⟨hfc, ⟨t, by omega⟩⟩
    -- Sum maxCov over components of D:
    have hD_sum : ∀ S : Finset (Finset α), S ⊆ comps D adj →
        maxCov (S.biUnion id) adj = ∑ K ∈ S, maxCov K adj := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _; simp only [Finset.biUnion_empty, Finset.sum_empty]
        exact Nat.eq_zero_of_le_zero (maxCov_le_card ∅ adj)
      | @insert K S hKNS ih =>
        intro hsub
        have hK_in : K ∈ comps D adj := hsub (Finset.mem_insert_self K S)
        have hS_sub : S ⊆ comps D adj := fun X hX => hsub (Finset.mem_insert_of_mem hX)
        have hun : K ∪ S.biUnion id = (insert K S).biUnion id := by simp
        have hdisj : Disjoint K (S.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro X hX; exact hcp2 K hK_in X (hS_sub hX) (fun h => hKNS (h ▸ hX))
        have hsep : ∀ x ∈ K, ∀ y ∈ S.biUnion id, ¬ adj x y := by
          intro x hx y hy
          obtain ⟨X, hXS, hyX⟩ := Finset.mem_biUnion.mp hy
          have hyNK : y ∉ K := fun h => Finset.disjoint_left.mp hdisj h hy
          exact (hcp1 K hK_in).2.2 x hx y (Finset.mem_sdiff.mpr ⟨(hcp1 X (hS_sub hXS)).1 hyX, hyNK⟩)
        obtain ⟨hm_eq, _⟩ := maxCov_union_sep (hun ▸ Finset.subset_union_left)
          (hun ▸ Finset.subset_union_right) hdisj hun hsep
        rw [hm_eq, ih hS_sub, Finset.sum_insert hKNS]
    have hmaxD : maxCov D adj + (comps D adj).card = D.card := by
      have h1 := hD_sum (comps D adj) Subset.rfl
      rw [hcp3] at h1
      have h2 : ∑ K ∈ comps D adj, (maxCov K adj + 1) = ∑ K ∈ comps D adj, K.card :=
        Finset.sum_congr rfl fun K hK => (hK_fc K hK).1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4, ← h1] at h2
      exact h2
    exact ⟨hK_fc, hC_perf, by dsimp only [D, C] at hsplit hC_perf hmaxD ⊢; omega⟩
  -- Induction on (geA G adj).card using Lovász Stability Lemma!
  have hind : ∀ k : ℕ, ∀ H : Finset α, (geA H adj).card = k →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card + 2 * (geA H adj).card) := by
    intro k
    induction k with
    | zero =>
      intro H hk
      have hA0 : geA H adj = ∅ := Finset.card_eq_zero.mp hk
      obtain ⟨h1, h2, h3⟩ := hbase H hA0
      exact ⟨h1, h2, by rw [hk]; omega⟩
    | succ k ih =>
      intro H hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (geA H adj).card)
      obtain ⟨hDeq, hAeq, hCeq, hmc⟩ := lovasz_stability hadj_symm haA
      have hAcard : (geA (H.erase a) adj).card = k := by
        rw [hAeq]; have := Finset.card_erase_add_one haA; omega
      obtain ⟨h1, h2, h3⟩ := ih (H.erase a) hAcard
      rw [hDeq] at h1 h3
      rw [hCeq] at h2 h3
      rw [hAcard] at h3
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hK_fc, hC_perf, hmc_eq⟩ := hind (geA G adj).card G rfl
  let D := geD G adj; let A := geA G adj; let C := geC G adj
  have hDG : D ⊆ G := Finset.filter_subset _ _
  have hAG : A ⊆ G := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCG : C ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hDA : Disjoint D A := by
    rw [Finset.disjoint_left]; intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2 hxD
  have hDC : Disjoint D C := by
    rw [Finset.disjoint_left]; intro x hxD hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).2 hxA
  have hun : D ∪ A ∪ C = G := by
    ext x; simp only [Finset.mem_union, C, geC, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨⟨h, _⟩, _⟩); exact hDG h; exact hAG h; exact h
    · intro hxG
      by_cases hxD : x ∈ D; exact Or.inl (Or.inl hxD)
      by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA)
      exact Or.inr ⟨⟨hxG, hxD⟩, hxA⟩
  have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
    intro x hxD y hyC hxy
    have hyG : y ∈ G := hCG hyC
    have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC h hyC
    have hyNA : y ∉ A := fun h => Finset.disjoint_left.mp hAC h hyC
    exact hyNA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyND⟩, x, hxD, hadj_symm x y hxy⟩)
  -- Prove tightness (5) for any maximum matching m of G!
  refine ⟨⟨hDG, hAG, hCG, hDA, hDC, hAC, hun⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, ?_⟩
  intro m hm hmc
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Partition cov G m into A, C, and each K ∈ comps D adj!
  let toA (S : Finset α) := S.filter fun x => m x ∈ A ∧ m x ≠ x
  let inSelf (S : Finset α) := S.filter fun x => m x ∈ S ∧ m x ≠ x
  have htoA_inj : (toA (D ∪ C)).card ≤ A.card := by
    have hsub : (toA (D ∪ C)).image m ⊆ A := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2.1
    rw [← Finset.card_image_of_injective (toA (D ∪ C)) (isMatch_inj hm)]
    exact Finset.card_le_card hsub
  have htoA_split : (toA (D ∪ C)).card = (toA D).card + (toA C).card := by
    have h1 : toA (D ∪ C) = toA D ∪ toA C := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_union]; tauto
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDC)]
  -- For any x ∈ K ∈ comps D adj with m x ≠ x, either m x ∈ K or m x ∈ A!
  have hK_cov_bound : ∀ K ∈ comps D adj,
      (K.filter fun x => m x ≠ x).card ≤ (inSelf K).card + (toA K).card ∧
      (inSelf K).card + 1 ≤ K.card := by
    intro K hK
    refine ⟨?_, ?_⟩
    · have hsub : (K.filter fun x => m x ≠ x) ⊆ inSelf K ∪ toA K := by
        intro x hx
        obtain ⟨hxK, hne⟩ := Finset.mem_filter.mp hx
        have hmxG : m x ∈ G := (hm.2 x hne).2.1
        rw [← hun] at hmxG
        rcases Finset.mem_union.mp hmxG with hDA' | hC'
        · rcases Finset.mem_union.mp hDA' with hD' | hA'
          · by_cases hmxK : m x ∈ K
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, hmxK, hne⟩)
            · exfalso
              exact (hcp1 K hK).2.2 x hxK (m x) (Finset.mem_sdiff.mpr ⟨hD', hmxK⟩) (hm.2 x hne).2.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, hA', hne⟩)
        · exfalso; exact hDC_sep x ((hcp1 K hK).1 hxK) (m x) hC' (hm.2 x hne).2.2
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    · -- inSelf K is an involution-closed subset of K without fixed points -> EVEN card, and Odd K.card!
      have hmK : IsMatch K adj (fun x => if x ∈ inSelf K then m x else x) := by
        refine ⟨fun x => ?_, fun x hx => ?_⟩
        · dsimp only
          by_cases h : x ∈ inSelf K
          · rw [if_pos h]
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            have hmx_in : m x ∈ inSelf K :=
              Finset.mem_filter.mpr ⟨hmxK, by rw [hm.1]; exact hxK, by rw [hm.1]; exact hne.symm⟩
            rw [if_pos hmx_in, hm.1]
          · rw [if_neg h, if_neg h]
        · dsimp only at hx ⊢
          by_cases h : x ∈ inSelf K
          · rw [if_pos h] at hx ⊢
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            exact ⟨hxK, hmxK, (hm.2 x hne).2.2⟩
          · rw [if_neg h] at hx; exact (hx rfl).elim
      have hcov_eq : cov K (fun x => if x ∈ inSelf K then m x else x) = inSelf K := by
        ext x; simp only [cov, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hxN; rw [if_neg hxN] at hne; exact hne rfl
        · intro hx
          obtain ⟨hxK, _, hne⟩ := Finset.mem_filter.mp hx
          exact ⟨hxK, by rw [if_pos hx]; exact hne⟩
      have hev := cov_card_even hmK; rw [hcov_eq] at hev
      have hodd := (hK_fc K hK).2
      have hle := Finset.card_le_card (Finset.filter_subset _ K : inSelf K ⊆ K)
      rcases hev with ⟨r, hr⟩; rcases hodd with ⟨s, hs⟩
      dsimp only [inSelf] at hle hr ⊢; omega
  have hcov_parts : (cov G m).card =
      (A.filter fun x => m x ≠ x).card + (C.filter fun x => m x ≠ x).card +
      ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
    have hD_eq : (D.filter fun x => m x ≠ x).card = ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
      have h1 : (D.filter fun x => m x ≠ x) = (comps D adj).biUnion fun K => K.filter fun x => m x ≠ x := by
        ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxD, hne⟩
          have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨K, hK, hxK, hne⟩
        · rintro ⟨K, hK, hxK, hne⟩
          exact ⟨(hcp1 K hK).1 hxK, hne⟩
      rw [h1, Finset.card_biUnion]
      intro K1 hK1 K2 hK2 hne
      exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
    rw [← hD_eq]
    have h1 : cov G m = (A.filter fun x => m x ≠ x) ∪ (C.filter fun x => m x ≠ x) ∪ (D.filter fun x => m x ≠ x) := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun]; tauto
    rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter_filter hAC
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter_filter hDA.symm, Finset.disjoint_filter_filter hDC.symm⟩
  have htoA_D : ∑ K ∈ comps D adj, (toA K).card = (toA D).card := by
    have h1 : toA D = (comps D adj).biUnion toA := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxD, h⟩
        have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
        exact ⟨K, hK, hxK, h⟩
      · rintro ⟨K, hK, hxK, h⟩
        exact ⟨(hcp1 K hK).1 hxK, h⟩
    rw [h1, Finset.card_biUnion]
    intro K1 hK1 K2 hK2 hne
    exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
  have hsum_le : ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card ≤
      (∑ K ∈ comps D adj, (inSelf K).card) + (toA D).card := by
    rw [← htoA_D, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).1
  have hinSelf_sum : (∑ K ∈ comps D adj, (inSelf K).card) + (comps D adj).card ≤ D.card := by
    have h1 : ∑ K ∈ comps D adj, ((inSelf K).card + 1) ≤ ∑ K ∈ comps D adj, K.card :=
      Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).2
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at h1
  have hA_le : (A.filter fun x => m x ≠ x).card ≤ A.card := Finset.card_filter_le _ _
  have hC_le : (C.filter fun x => m x ≠ x).card ≤ C.card := Finset.card_filter_le _ _
  have hmc_eq' : (cov G m).card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [hmc]; exact hmc_eq
  -- Exact tightness!
  have htoA_C_zero : (toA C).card = 0 := by omega
  have hC_full : (C.filter fun x => m x ≠ x).card = C.card := by omega
  have hinSelf_eq : ∑ K ∈ comps D adj, (inSelf K).card + (comps D adj).card = D.card := by omega
  constructor
  · intro x hxC
    have hC_eq : C.filter (fun u => m u ≠ u) = C :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hxC' : x ∈ C := hxC
    have hx_in : x ∈ C.filter (fun u => m u ≠ u) := hC_eq.symm ▸ hxC'
    have hx_ne : m x ≠ x := (Finset.mem_filter.mp hx_in).2
    have hmxG : m x ∈ G := (hm.2 x hx_ne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with hDA' | hC'
    · rcases Finset.mem_union.mp hDA' with hD' | hA'
      · exfalso; exact hDC_sep (m x) hD' x hxC (hadj_symm x (m x) (hm.2 x hx_ne).2.2)
      · exfalso
        have : x ∈ toA C := Finset.mem_filter.mpr ⟨hxC, hA', hx_ne⟩
        have := Finset.card_pos.mpr ⟨x, this⟩; omega
    · exact ⟨hC', hx_ne⟩
  · intro K hK z hzK hmz x hxK
    have hK_tight : (inSelf K).card + 1 = K.card := by
      by_contra hne
      have hlt : (inSelf K).card + 1 < K.card := lt_of_le_of_ne (hK_cov_bound K hK).2 hne
      have hstrict : ∑ X ∈ comps D adj, ((inSelf X).card + 1) < ∑ X ∈ comps D adj, X.card :=
        Finset.sum_lt_sum (fun X hX => (hK_cov_bound X hX).2) ⟨K, hK, hlt⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at hstrict
      omega
    have hzN : z ∉ inSelf K := fun h => (Finset.mem_filter.mp h).2.2 hmz
    have hsub : inSelf K ⊆ K.erase z := fun u hu =>
      Finset.mem_erase.mpr ⟨fun he => hzN (he ▸ hu), (Finset.mem_filter.mp hu).1⟩
    have hcard_er : (K.erase z).card = (inSelf K).card := by
      have := Finset.card_erase_add_one hzK; omega
    have heq : inSelf K = K.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hxz : x = z
    · rw [hxz, hmz]; exact hzK
    · have hx_in : x ∈ inSelf K := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxz, hxK⟩
      exact (Finset.mem_filter.mp hx_in).2.1

/-- Every connected component `compOf G adj r` of `(G, adj)` has exactly 1 connected component inside itself. -/
lemma comps_compOf_card_one {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) {r : α} (hrG : r ∈ G) :
    (comps (compOf G adj r) adj).card = 1 := by
  have hcomp_eq : ∀ u ∈ compOf G adj r, compOf (compOf G adj r) adj u = compOf G adj r := by
    intro u hu
    have heq_u : compOf G adj u = compOf G adj r := compOf_eq_of_mem hadj_symm hrG hu
    have hstep : ∀ s, reachAdj G adj {u} s ⊆ reachAdj (compOf G adj r) adj {u} s := by
      intro s
      induction s with
      | zero => exact Subset.rfl
      | succ s ih =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (ih h1)
        · obtain ⟨hxG, w, hw, hxw⟩ := Finset.mem_filter.mp h2
          have hwK : w ∈ compOf G adj r :=
            reachAdj_subset (Finset.singleton_subset_iff.mpr hu) s (ih hw)
          exact reachAdj_step_mem (compOf_closed hrG hwK hxG hxw) (ih hw) hxw
    have hle_c : (compOf G adj r).card ≤ G.card := Finset.card_le_card (compOf_subset hrG)
    have hfix : ∀ t, reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) =
        compOf (compOf G adj r) adj u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h0 : reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + (t + 1)) =
            reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) ∪
            (compOf G adj r).filter fun x => ∃ y ∈ reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t), adj x y := rfl
        rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
    apply Finset.Subset.antisymm (compOf_subset hu)
    intro x hx
    have hx' : x ∈ compOf G adj u := by rw [heq_u]; exact hx
    have h1 := hstep G.card hx'
    have h2 : G.card = (compOf G adj r).card + (G.card - (compOf G adj r).card) := by omega
    rwa [h2, hfix] at h1
  have himg : comps (compOf G adj r) adj = {compOf G adj r} := by
    ext X; simp only [comps, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hcomp_eq u hu
    · rintro rfl; exact ⟨r, mem_compOf_self, hcomp_eq r mem_compOf_self⟩
  rw [himg, Finset.card_singleton]

lemma exists_adj_neighbor_of_comps_card_one {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (h1 : (comps K adj).card = 1) (h2 : 2 ≤ K.card) {u : α} (huK : u ∈ K) :
    ∃ v ∈ K, adj u v := by
  by_contra hno; push Not at hno
  have hstep : ∀ s, reachAdj K adj {u} s = {u} := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h0 : reachAdj K adj {u} (s + 1) =
          reachAdj K adj {u} s ∪ K.filter fun x => ∃ y ∈ reachAdj K adj {u} s, adj x y := rfl
      rw [h0, ih]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hxK, y, rfl, hxu⟩); rfl; exact (hno x hxK (hadj_symm x y hxu)).elim
      · intro h; exact Or.inl h
  have hcomp_u : compOf K adj u = {u} := hstep K.card
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one huK; omega : 0 < (K.erase u).card)
  obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
  have hm1 : compOf K adj u ∈ comps K adj := Finset.mem_image_of_mem _ huK
  have hm2 : compOf K adj v ∈ comps K adj := Finset.mem_image_of_mem _ hvK
  have hne : compOf K adj u ≠ compOf K adj v := fun he => by
    have hv_in : v ∈ compOf K adj u := he.symm ▸ mem_compOf_self
    rw [hcomp_u] at hv_in; exact hvu (Finset.mem_singleton.mp hv_in)
  have hge2 := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  omega

end GallaiEdmonds

section GallaiTheorem

/-- `Colorable adj G t` means `G` can be partitioned into `t` cliques of `(G, adj)`
(i.e. a proper `t`-coloring of the complement graph `¬ adj`). -/
def Colorable {α : Type*} (adj : α → α → Prop) (G : Finset α) (t : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ x ∈ G, c x < t) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y

lemma colorable_mono {α : Type*} {adj : α → α → Prop} {G H : Finset α} {t : ℕ}
    (hGH : G ⊆ H) (hc : Colorable adj H t) : Colorable adj G t := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => hlt x (hGH hx), fun x hx y hy => hc x (hGH hx) y (hGH hy)⟩

lemma colorable_of_le {α : Type*} {adj : α → α → Prop} {G : Finset α} {t1 t2 : ℕ}
    (hle : t1 ≤ t2) (hc : Colorable adj G t1) : Colorable adj G t2 := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => lt_of_lt_of_le (hlt x hx) hle, hc⟩

lemma colorable_union {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G1 G2 : Finset α} {t1 t2 : ℕ}
    (h1 : Colorable adj G1 t1) (h2 : Colorable adj G2 t2) :
    Colorable adj (G1 ∪ G2) (t1 + t2) := by
  obtain ⟨c1, hlt1, hc1⟩ := h1
  obtain ⟨c2, hlt2, hc2⟩ := h2
  refine ⟨fun x => if x ∈ G1 then c1 x else t1 + c2 x, ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hx1 : x ∈ G1
    · rw [if_pos hx1]; have := hlt1 x hx1; omega
    · rw [if_neg hx1]; have := hlt2 x ((Finset.mem_union.mp hx).resolve_left hx1); omega
  · intro x hx y hy hxy hna heq; dsimp only at heq
    by_cases hx1 : x ∈ G1 <;> by_cases hy1 : y ∈ G1
    · rw [if_pos hx1, if_pos hy1] at heq; exact hc1 x hx1 y hy1 hxy hna heq
    · rw [if_pos hx1, if_neg hy1] at heq; have := hlt1 x hx1; omega
    · rw [if_neg hx1, if_pos hy1] at heq; have := hlt1 y hy1; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      have hx2 : x ∈ G2 := (Finset.mem_union.mp hx).resolve_left hx1
      have hy2 : y ∈ G2 := (Finset.mem_union.mp hy).resolve_left hy1
      exact hc2 x hx2 y hy2 hxy hna (by omega)

lemma colorable_card_classes {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α}
    {c : α → ℕ} (hc : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) :
    Colorable adj G (G.image c).card := by
  let S := G.image c
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => if h : c x ∈ S then (e ⟨c x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    rw [dif_pos hxS]; exact (e ⟨c x, hxS⟩).2
  · intro x hx y hy hxy hna heq; dsimp only at heq
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    have hyS : c y ∈ S := Finset.mem_image_of_mem c hy
    rw [dif_pos hxS, dif_pos hyS] at heq
    exact hc x hx y hy hxy hna (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-- Build a coloring from a matching `m` on `U` using `U.card - (cov U m).card / 2` colors,
with at most `U.card - (cov U m).card` singleton color classes! -/
lemma match_coloring_with_singletons {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {U : Finset α} {m : α → α} (hmU : IsMatch U adj m) :
    ∃ f : α → ℕ,
      (∀ x ∈ U, f x < U.card - (cov U m).card / 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
      ((Finset.range (U.card - (cov U m).card / 2)).filter fun j =>
        (U.filter fun x => f x = j).card = 1).card ≤ U.card - (cov U m).card := by
  have hind : ∀ n_step : ℕ, ∀ X : Finset α, X.card ≤ n_step → (∀ x ∈ X, m x ∈ X) →
      ∃ f : α → ℕ,
        (∀ x ∈ X, f x < X.card - (X.filter fun x => m x ≠ x).card / 2) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
        ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
          (X.filter fun x => f x = j).card = 1).card ≤ X.card - (X.filter fun x => m x ≠ x).card := by
    intro n_step
    induction n_step with
    | zero =>
      intro X hX _
      have h0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      subst h0
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    | succ n_step ih =>
      intro X hX hclX
      by_cases hXe : X = ∅
      · subst hXe
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      · obtain ⟨a, haX⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
        by_cases hma : m a = a
        · let X' := X.erase a
          have hcl' : ∀ x ∈ X', m x ∈ X' := fun x hx =>
            Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1 (by
              have := congrArg m he; rwa [hmU.1, hma] at this),
              hclX x (Finset.mem_of_mem_erase hx)⟩
          have hcov_eq : X'.filter (fun x => m x ≠ x) = X.filter (fun x => m x ≠ x) := by
            ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun he => h (he ▸ hma), hx⟩, h⟩⟩
          have hcard' : X'.card + 1 = X.card := Finset.card_erase_add_one haX
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X.filter fun x => m x ≠ x).card ≤ X'.card := by
            rw [← hcov_eq]; exact Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; rw [hcov_eq]; omega
          let f : α → ℕ := fun x => if x = a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxa : x = a
            · rw [if_pos hxa]; omega
            · rw [if_neg hxa]; have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxa : x = a <;> by_cases hya : y = a
            · exact hxy (hxa.trans hya.symm)
            · rw [if_pos hxa, if_neg hya] at heq
              have := hlt' y (Finset.mem_erase.mpr ⟨hya, hy⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_pos hya] at heq
              have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_neg hya] at heq
              exact hf' x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hna heq
          · have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                insert t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1) := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              by_cases hjt : j = t'
              · rw [hjt]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
                have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                  ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                  constructor
                  · rintro ⟨⟨hxa, hxX⟩, hfx⟩; exact ⟨hxX, by rw [if_neg hxa]; exact hfx⟩
                  · rintro ⟨hxX, hfx⟩
                    have hxa : x ≠ a := fun h => by subst h; rw [if_pos rfl] at hfx; exact hjt hfx.symm
                    rw [if_neg hxa] at hfx; exact ⟨⟨hxa, hxX⟩, hfx⟩
                rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.card_insert_le t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1)
            dsimp only [t'] at hle1 hle2
            rw [hcov_eq] at hle1 hle2 hs'
            omega
        · let X' := (X.erase a).erase (m a)
          have hmaX : m a ∈ X := hclX a haX
          have hcl' : ∀ x ∈ X', m x ∈ X' := by
            intro x hx
            obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
            obtain ⟨hxa, hxX⟩ := Finset.mem_erase.mp h2
            exact Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hmU he),
              Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hmU.1]), hclX x hxX⟩⟩
          have hcard' : X'.card + 2 = X.card := by
            have h1 : m a ∈ X.erase a := Finset.mem_erase.mpr ⟨hma, hmaX⟩
            have h2 : X'.card + 1 = (X.erase a).card := Finset.card_erase_add_one h1
            have h3 : (X.erase a).card + 1 = X.card := Finset.card_erase_add_one haX
            omega
          have hcov_eq : (X'.filter fun x => m x ≠ x).card + 2 = (X.filter fun x => m x ≠ x).card := by
            have h1 : X'.filter (fun x => m x ≠ x) = ((X.filter fun x => m x ≠ x).erase a).erase (m a) := by
              ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]; tauto
            have ha_in : a ∈ X.filter fun x => m x ≠ x := Finset.mem_filter.mpr ⟨haX, hma⟩
            have hma_in : m a ∈ (X.filter fun x => m x ≠ x).erase a :=
              Finset.mem_erase.mpr ⟨hma, Finset.mem_filter.mpr ⟨hmaX, by rw [hmU.1]; exact Ne.symm hma⟩⟩
            have h2 := Finset.card_erase_add_one hma_in
            have h3 := Finset.card_erase_add_one ha_in
            rw [h1]; omega
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X'.filter fun x => m x ≠ x).card ≤ X'.card := Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; omega
          let f : α → ℕ := fun x => if x = a ∨ x = m a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxp : x = a ∨ x = m a
            · rw [if_pos hxp]; omega
            · rw [if_neg hxp]; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxp : x = a ∨ x = m a <;> by_cases hyp : y = a ∨ y = m a
            · rcases hxp with rfl | rfl <;> rcases hyp with rfl | rfl
              · exact hxy rfl
              · exact hna (hmU.2 x hma).2.2
              · have hne : m (m y) ≠ m y := by rw [hmU.1]; exact Ne.symm hma
                have hadj := (hmU.2 (m y) hne).2.2; rw [hmU.1] at hadj; exact hna hadj
              · exact hxy rfl
            · rw [if_pos hxp, if_neg hyp] at heq; push Not at hyp
              have := hlt' y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_pos hyp] at heq; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_neg hyp] at heq; push Not at hxp hyp
              exact hf' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
                y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩) hxy hna heq
          · have ht'_ge2 : 2 ≤ (X.filter fun x => f x = t').card := by
              have ha_in : a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨haX, by simp [f]⟩
              have hma_in : m a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨hmaX, by simp [f]⟩
              exact Finset.one_lt_card.mpr ⟨a, ha_in, m a, hma_in, Ne.symm hma⟩
            have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                (Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1 := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              have hjt : j ≠ t' := fun h => by rw [h] at hj1; omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                constructor
                · rintro ⟨⟨hxma, hxa, hxX⟩, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := by tauto
                  exact ⟨hxX, by rw [if_neg hnot]; exact hfx⟩
                · rintro ⟨hxX, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := fun h => by rw [if_pos h] at hfx; exact hjt hfx.symm
                  rw [if_neg hnot] at hfx; push Not at hnot
                  exact ⟨⟨hnot.2, hnot.1, hxX⟩, hfx⟩
              rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            dsimp only [t'] at hle1
            omega
  exact hind U.card U le_rfl (fun x hx => by by_cases h : m x = x; rw [h]; exact hx; exact (hmU.2 x h).2.1)

lemma colorable_of_match {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α} {m : α → α}
    (hm : IsMatch G adj m) :
    Colorable adj G (G.card - (cov G m).card / 2) := by
  obtain ⟨f, hlt, hf, _⟩ := match_coloring_with_singletons hm
  exact ⟨f, hlt, hf⟩

/-- **Gallai's 1963 Theorem**: If `G` is `k`-color-critical (`¬ Colorable adj G (k - 1)`,
`∀ v ∈ G, Colorable adj (G.erase v) (k - 1)`) and `G.card ≤ 2 * k - 2`, then `(G, adj)` is DISCONNECTED
(`2 ≤ (comps G adj).card`)! -/
theorem gallai_disconnected_complement {α : Type*} [DecidableEq α] {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {k : ℕ} (hk : 1 ≤ k) (hcard : G.card ≤ 2 * k - 2)
    (hbad : ¬ Colorable adj G (k - 1))
    (hcrit : ∀ v ∈ G, Colorable adj (G.erase v) (k - 1)) :
    2 ≤ (comps G adj).card := by
  have hGne : G.Nonempty := by
    by_contra h
    have h0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst h0; exact hbad ⟨fun _ => 0, fun _ hx => (Finset.notMem_empty _ hx).elim,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  have hcol_k : Colorable adj G k := by
    obtain ⟨v0, hv0⟩ := hGne
    have h1 := hcrit v0 hv0
    have h2 : Colorable adj ({v0} : Finset α) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : G.erase v0 ∪ {v0} = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v0 <;> simp [h, hv0]
    have h3 := colorable_union h1 h2
    rw [hun] at h3
    exact colorable_of_le (by omega) h3
  let sCard (c : α → ℕ) : ℕ :=
    ((Finset.range k).filter fun j => (G.filter fun x => c x = j).card = 1).card
  have hex_s : ∃ s : ℕ, ∃ c : α → ℕ,
      (∀ x ∈ G, c x < k) ∧ (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) ∧ sCard c = s := by
    obtain ⟨c, hlt, hc⟩ := hcol_k; exact ⟨sCard c, c, hlt, hc, rfl⟩
  let sMin := Nat.find hex_s
  obtain ⟨c, hclt, hc, hs_eq⟩ := Nat.find_spec hex_s
  have hs_min : ∀ c' : α → ℕ, (∀ x ∈ G, c' x < k) →
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y) → sMin ≤ sCard c' :=
    fun c' h1 h2 => Nat.find_min' hex_s ⟨c', h1, h2, rfl⟩
  let Cl (j : ℕ) : Finset α := G.filter fun x => c x = j
  have hCl_pos : ∀ j < k, 1 ≤ (Cl j).card := by
    intro j hjk
    by_contra h0
    have hnot : j ∉ G.image c := by
      intro hj; obtain ⟨x, hxG, hcx⟩ := Finset.mem_image.mp hj
      have hpos : 0 < (Cl j).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxG, hcx⟩⟩; omega
    have hsub : G.image c ⊆ (Finset.range k).erase j := fun i hi => by
      obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_range.mpr (hclt x hxG)⟩
    have hle : (G.image c).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at h1
      exact h1
    exact hbad (colorable_of_le hle (colorable_card_classes hc))
  let J1 := (Finset.range k).filter fun j => (Cl j).card = 1
  let J2 := (Finset.range k).filter fun j => (Cl j).card = 2
  let J3 := (Finset.range k).filter fun j => 3 ≤ (Cl j).card
  let S := G.filter fun x => (Cl (c x)).card = 1
  let T := G.filter fun x => (Cl (c x)).card = 2
  let R := G.filter fun x => 3 ≤ (Cl (c x)).card
  have hJ_card : J1.card + J2.card + J3.card = k := by
    have hdisj12 : Disjoint J1 J2 := by rw [Finset.disjoint_left]; intro j h1 h2; simp [J1, J2] at h1 h2; omega
    have hdisj13 : Disjoint J1 J3 := by rw [Finset.disjoint_left]; intro j h1 h3; simp [J1, J3] at h1 h3; omega
    have hdisj23 : Disjoint J2 J3 := by rw [Finset.disjoint_left]; intro j h2 h3; simp [J2, J3] at h2 h3; omega
    have hun : J1 ∪ J2 ∪ J3 = Finset.range k := by
      ext j; simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hjk
        have hpos := hCl_pos j hjk
        by_cases h1 : (Cl j).card = 1; · exact Or.inl (Or.inl ⟨hjk, h1⟩)
        by_cases h2 : (Cl j).card = 2; · exact Or.inl (Or.inr ⟨hjk, h2⟩)
        exact Or.inr ⟨hjk, by omega⟩
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, Finset.card_range] at this
    exact this
  have hCl_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Cl j1) (Cl j2) := fun j1 j2 hne => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS_card : S.card = J1.card := by
    have h1 : S = J1.biUnion Cl := by
      ext x; simp only [S, J1, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h1⟩; exact ⟨c x, ⟨hclt x hxG, h1⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J1, (Cl j).card = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = J1.card := by simp
  have hT_card : T.card = 2 * J2.card := by
    have h1 : T = J2.biUnion Cl := by
      ext x; simp only [T, J2, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h2⟩; exact ⟨c x, ⟨hclt x hxG, h2⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J2, (Cl j).card = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * J2.card := by simp [mul_comm]
  have hR_ge : 3 * J3.card ≤ R.card := by
    have h1 : R = J3.biUnion Cl := by
      ext x; simp only [R, J3, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h3⟩; exact ⟨c x, ⟨hclt x hxG, h3⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc 3 * J3.card = ∑ _j ∈ J3, 3 := by simp [mul_comm]
      _ ≤ ∑ j ∈ J3, (Cl j).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  have hST_disj : Disjoint S T := by rw [Finset.disjoint_left]; intro x h1 h2; simp [S, T] at h1 h2; omega
  have hSR_disj : Disjoint S R := by rw [Finset.disjoint_left]; intro x h1 h3; simp [S, R] at h1 h3; omega
  have hTR_disj : Disjoint T R := by rw [Finset.disjoint_left]; intro x h2 h3; simp [T, R] at h2 h3; omega
  have hSTR_un : S ∪ T ∪ R = G := by
    ext x; simp only [S, T, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxG
      have hpos := hCl_pos (c x) (hclt x hxG)
      by_cases h1 : (Cl (c x)).card = 1; · exact Or.inl (Or.inl ⟨hxG, h1⟩)
      by_cases h2 : (Cl (c x)).card = 2; · exact Or.inl (Or.inr ⟨hxG, h2⟩)
      exact Or.inr ⟨hxG, by omega⟩
  have hG_sum : S.card + T.card + R.card = G.card := by
    rw [← hSTR_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩),
        Finset.card_union_of_disjoint hST_disj]
  have hS_ge2 : 2 ≤ S.card := by omega
  let H0 := S ∪ T
  have hH0_card : H0.card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
  have hH0R_disj : Disjoint H0 R := Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩
  have hH0R_un : H0 ∪ R = G := hSTR_un
  have hR_col : Colorable adj R J3.card := by
    have hsub : R.image c ⊆ J3 := by
      intro j hj; obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp hxR).1), (Finset.mem_filter.mp hxR).2⟩
    exact colorable_of_le (Finset.card_le_card hsub)
      (colorable_card_classes fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  have hT_partner : ∀ x ∈ T, ∃ y ∈ T, y ≠ x ∧ c y = c x ∧ adj x y := by
    intro x hxT
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have her : ((Cl (c x)).erase x).card = 1 := by
      have := Finset.card_erase_add_one hxC; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((Cl (c x)).erase x).card)
    obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyG, hcy⟩ := Finset.mem_filter.mp hyC
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyG, by rw [hcy]; exact hc2⟩
    have hadj : adj x y := by
      by_contra hna; exact hc x hxG y hyG hyx.symm hna hcy.symm
    exact ⟨y, hyT, hyx, hcy, hadj⟩
  have hT_uniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, y ≠ x → c y = c x → z ≠ x → c z = c x → y = z := by
    intro x hxT y hyT z hzT hyx hcy hzx hcz
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have hy_in : y ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).1, hcy⟩⟩
    have hz_in : z ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, hcz⟩⟩
    have hcard_er : ((Cl (c x)).erase x).card + 1 = (Cl (c x)).card := Finset.card_erase_add_one hxC
    exact Finset.card_le_one.mp (by omega : ((Cl (c x)).erase x).card ≤ 1) y hy_in z hz_in
  let m0 : α → α := fun x => if h : x ∈ T then (hT_partner x h).choose else x
  have hm0 : IsMatch H0 adj m0 ∧ cov H0 m0 = T := by
    have hm0_spec : ∀ x (hx : x ∈ T), m0 x ∈ T ∧ m0 x ≠ x ∧ c (m0 x) = c x ∧ adj x (m0 x) := by
      intro x hx; dsimp only [m0]; rw [dif_pos hx]; exact (hT_partner x hx).choose_spec
    refine ⟨⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, hyx, hcy, _⟩ := hm0_spec x hxT
        obtain ⟨hzT, hzy, hcz, _⟩ := hm0_spec (m0 x) hyT
        exact hT_uniq (m0 x) hyT (m0 (m0 x)) hzT x hxT hzy hcz hyx.symm hcy.symm
      · simp [m0, hxT]
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, _, _, hadj⟩ := hm0_spec x hxT
        exact ⟨Finset.mem_union_right _ hxT, Finset.mem_union_right _ hyT, hadj⟩
      · simp [m0, hxT] at hx
    · ext x; simp only [cov, Finset.mem_filter, H0, Finset.mem_union]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hxNT; simp [m0, hxNT] at hne
      · intro hxT; exact ⟨Or.inr hxT, (hm0_spec x hxT).2.1⟩
  have hm0_max : (cov H0 m0).card = maxCov H0 adj := by
    apply le_antisymm (le_maxCov hm0.1)
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch H0 adj
    rw [← hm1c]
    by_contra hlt
    have hev0 := cov_card_even hm0.1
    have hev1 := cov_card_even hm1
    have hge2 : (cov H0 m0).card + 2 ≤ (cov H0 m1).card := by
      rcases hev0 with ⟨r0, hr0⟩; rcases hev1 with ⟨r1, hr1⟩; omega
    have hcol_G := colorable_union (colorable_of_match hm1) hR_col
    rw [hH0R_un] at hcol_G
    have hcov_le : (cov H0 m1).card ≤ H0.card := Finset.card_filter_le _ _
    rw [hm0.2] at hge2
    exact hbad (colorable_of_le (by omega) hcol_G)
  obtain ⟨⟨hDH0, hAH0, hCH0, hDA, hDC, hAC, hDAC_un⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, htight⟩ :=
    gallai_edmonds (G := H0) hadj_symm
  let D := geD H0 adj; let A := geA H0 adj; let C := geC H0 adj
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Key Step 1: NO adj-edges between D and R!
  have hDR_sep : ∀ z ∈ D, ∀ w ∈ R, ¬ adj z w := by
    intro z hzD w hwR hzw
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmz' : IsMatch (H0.erase z) adj mz :=
      ⟨hmz.1, fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hmz.2 x hx
        have hxz : x ≠ z := fun h => hx (h ▸ hmzz)
        have hmxz : mz x ≠ z := fun h => hxz (by have := congrArg mz h; rwa [hmz.1, hmzz] at this)
        exact ⟨Finset.mem_erase.mpr ⟨hxz, h1⟩, Finset.mem_erase.mpr ⟨hmxz, h2⟩, h3⟩⟩
    have hcov_er : cov (H0.erase z) mz = cov H0 mz := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun he => h2 (he ▸ hmzz), h1⟩, h2⟩⟩
    obtain ⟨fH, hfH_lt, hfH, hsH⟩ := match_coloring_with_singletons hmz'
    have hH0_er_card : (H0.erase z).card + 1 = H0.card := Finset.card_erase_add_one hzH0
    let tH := (H0.erase z).card - (cov (H0.erase z) mz).card / 2
    have htH_eq : tH + J3.card + 1 = k := by
      dsimp only [tH]; rw [hcov_er, hmz_cov_eq]; omega
    let eJ3 : J3 ≃ Fin J3.card := Fintype.equivFinOfCardEq (Fintype.card_coe J3)
    let c' : α → ℕ := fun x =>
      if x ∈ H0.erase z then fH x
      else if hxR : x ∈ R.erase w then
        tH + (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).1
      else tH + J3.card
    have hc'_lt : ∀ x ∈ G, c' x < k := by
      intro x _; dsimp only [c']
      by_cases hxH : x ∈ H0.erase z
      · rw [if_pos hxH]; have := hfH_lt x hxH; dsimp only [tH] at htH_eq; omega
      · rw [if_neg hxH]
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR]; exact Nat.add_lt_of_lt_sub' (by
            have := (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).2; omega)
        · rw [dif_neg hxR]; omega
    have hc'_prop : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y := by
      intro x hxG y hyG hxy hna heq; dsimp only [c'] at heq
      by_cases hxH : x ∈ H0.erase z <;> by_cases hyH : y ∈ H0.erase z
      · rw [if_pos hxH, if_pos hyH] at heq; exact hfH x hxH y hyH hxy hna heq
      · rw [if_pos hxH, if_neg hyH] at heq
        have hlt_x := hfH_lt x hxH; dsimp only [tH] at heq
        by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hyR] at heq; omega
        · rw [dif_neg hyR] at heq; omega
      · rw [if_neg hxH, if_pos hyH] at heq
        have hlt_y := hfH_lt y hyH; dsimp only [tH] at heq
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR] at heq; omega
        · rw [dif_neg hxR] at heq; omega
      · rw [if_neg hxH, if_neg hyH] at heq
        by_cases hxR : x ∈ R.erase w <;> by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hxR, dif_pos hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have hval : (eJ3 ⟨c x, hcx3⟩).1 = (eJ3 ⟨c y, hcy3⟩).1 := by omega
          exact hc x hxG y hyG hxy hna (congrArg Subtype.val (eJ3.injective (Fin.ext hval)))
        · rw [dif_pos hxR, dif_neg hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have := (eJ3 ⟨c x, hcx3⟩).2; omega
        · rw [dif_neg hxR, dif_pos hyR] at heq
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have := (eJ3 ⟨c y, hcy3⟩).2; omega
        · have hxz_or_w : x = z ∨ x = w := by
            rw [← hH0R_un] at hxG
            rcases Finset.mem_union.mp hxG with hx0 | hx1
            · left; by_contra hne; exact hxH (Finset.mem_erase.mpr ⟨hne, hx0⟩)
            · right; by_contra hne; exact hxR (Finset.mem_erase.mpr ⟨hne, hx1⟩)
          have hyz_or_w : y = z ∨ y = w := by
            rw [← hH0R_un] at hyG
            rcases Finset.mem_union.mp hyG with hy0 | hy1
            · left; by_contra hne; exact hyH (Finset.mem_erase.mpr ⟨hne, hy0⟩)
            · right; by_contra hne; exact hyR (Finset.mem_erase.mpr ⟨hne, hy1⟩)
          rcases hxz_or_w with hxz | hxw <;> rcases hyz_or_w with hyz | hyw
          · exact hxy (hxz.trans hyz.symm)
          · rw [hxz, hyw] at hna; exact hna hzw
          · rw [hxw, hyz] at hna; exact hna (hadj_symm z w hzw)
          · exact hxy (hxw.trans hyw.symm)
    have hs_c' : sCard c' ≤ S.card - 1 := by
      have hsub : ((Finset.range k).filter fun j => (G.filter fun x => c' x = j).card = 1) ⊆
          (Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1 := by
        intro j hj
        obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
        have hjk : j < k := Finset.mem_range.mp hjR
        by_cases hjlt : j < tH
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, ?_⟩
          have hfeq : (H0.erase z).filter (fun x => fH x = j) = G.filter (fun x => c' x = j) := by
            ext x; simp only [Finset.mem_filter, c']
            constructor
            · rintro ⟨hxH, hfx⟩
              exact ⟨hH0R_un ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hxH), by rw [if_pos hxH]; exact hfx⟩
            · rintro ⟨_, hcx⟩
              have hxH : x ∈ H0.erase z := by
                by_contra hnot; rw [if_neg hnot] at hcx
                by_cases hxR : x ∈ R.erase w
                · rw [dif_pos hxR] at hcx; omega
                · rw [dif_neg hxR] at hcx; omega
              rw [if_pos hxH] at hcx; exact ⟨hxH, hcx⟩
          rw [hfeq]; exact hj1
        · exfalso
          by_cases hjmid : j < tH + J3.card
          · let idx : Fin J3.card := ⟨j - tH, by omega⟩
            let j3 : ℕ := (eJ3.symm idx).1
            have hj3_mem : j3 ∈ J3 := (eJ3.symm idx).2
            have hj3_ge3 : 3 ≤ (Cl j3).card := (Finset.mem_filter.mp hj3_mem).2
            have hsub_cl : (Cl j3).erase w ⊆ G.filter fun x => c' x = j := by
              intro x hx
              obtain ⟨hxw, hxC⟩ := Finset.mem_erase.mp hx
              obtain ⟨hxG, hcx⟩ := Finset.mem_filter.mp hxC
              have hxR : x ∈ R.erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_filter.mpr ⟨hxG, by rw [hcx]; exact hj3_ge3⟩⟩
              have hxNH : x ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hxR)
              refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
              dsimp only [c']; rw [if_neg hxNH, dif_pos hxR]
              have heq_sub : (⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩ : J3) = eJ3.symm idx := Subtype.ext hcx
              have hval : (eJ3 ⟨c x, _⟩).1 = idx.1 := congrArg Fin.val (by rw [heq_sub, Equiv.apply_symm_apply])
              rw [hval]; dsimp only [idx]; omega
            have hge2 : 2 ≤ ((Cl j3).erase w).card := by
              by_cases hwC : w ∈ Cl j3
              · have := Finset.card_erase_add_one hwC; omega
              · rw [Finset.erase_eq_of_notMem hwC]; omega
            have := Finset.card_le_card hsub_cl; omega
          · have hzw_ne : z ≠ w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (h ▸ hwR)
            have hjtop : j = tH + J3.card := by omega
            have hz_in : z ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ hzH0, ?_⟩
              have hzNH : z ∉ H0.erase z := Finset.notMem_erase z H0
              have hzNR : z ∉ R.erase w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (Finset.mem_of_mem_erase h)
              dsimp only [c']; rw [if_neg hzNH, dif_neg hzNR, hjtop]
            have hw_in : w ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hwR, ?_⟩
              have hwNH : w ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) hwR
              have hwNR : w ∉ R.erase w := Finset.notMem_erase w R
              dsimp only [c']; rw [if_neg hwNH, dif_neg hwNR, hjtop]
            have := Finset.one_lt_card.mpr ⟨z, hz_in, w, hw_in, hzw_ne⟩; omega
      have h1 := Finset.card_le_card hsub
      have hsH' : ((Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1).card ≤
          (H0.erase z).card - T.card := by
        dsimp only [tH]; rw [← hmz_cov_eq, ← hcov_er]; exact hsH
      dsimp only [sCard]
      omega
    have hmin_le := hs_min c' hc'_lt hc'_prop
    have hsMin_eq : sMin = S.card := by
      dsimp only [sMin]; rw [← hs_eq, hS_card]
    omega
  -- Key Step 2: Chromatic lower bound on every K ∈ comps D adj!
  have hK_chi : ∀ K ∈ comps D adj, ∀ t, Colorable adj K t → K.card / 2 + 1 ≤ t := by
    intro K hK t hcolK
    obtain ⟨hKD, ⟨z, hzK⟩, _⟩ := hcp1 K hK
    have hzD : z ∈ D := hKD hzK
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmzK : ∀ x ∈ K, mz x ∈ K := (htight mz hmz hmzc).2 K hK z hzK hmzz
    have hmz_out : IsMatch (H0 \ K) adj (fun x => if x ∈ H0 \ K then mz x else x) := by
      have hout_cl : ∀ x ∈ H0 \ K, mz x ∈ H0 \ K := by
        intro x hx
        obtain ⟨hxH0, hxNK⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxK => hxNK (by rw [← hmz.1 x]; exact hmzK (mz x) hmxK)⟩
        by_cases h : mz x = x
        · rw [h]; exact hxH0
        · exact (hmz.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h, if_pos (hout_cl x h), hmz.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hmz.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 mz).card = (K.filter fun x => mz x ≠ x).card +
        (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card := by
      have h1 : cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x) = (H0 \ K).filter fun x => mz x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      have hKH0 : K ⊆ H0 := hKD.trans hDH0
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxK : x ∈ K; exact Or.inl ⟨hxK, hne⟩; exact Or.inr ⟨⟨hxH0, hxK⟩, hne⟩
      · rintro (⟨hxK, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hKH0 hxK, hne⟩; exact ⟨hxH0, hne⟩
    have hK_cov_le : (K.filter fun x => mz x ≠ x).card ≤ K.card - 1 := by
      have hsub : K.filter (fun x => mz x ≠ x) ⊆ K.erase z := fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hx).2 (he ▸ hmzz), (Finset.mem_filter.mp hx).1⟩
      have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hzK; omega
    have hcol_all := colorable_union hcolK (colorable_union (colorable_of_match hmz_out) hR_col)
    have hun_all : K ∪ ((H0 \ K) ∪ R) = G := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (hKD.trans hDH0), hH0R_un]
    rw [hun_all] at hcol_all
    by_contra hlt
    have hKH0_card : (H0 \ K).card + K.card = H0.card := Finset.card_sdiff_add_card_eq_card (hKD.trans hDH0)
    have hoddK := (hK_fc K hK).2
    have hcov_out_le : (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card ≤ (H0 \ K).card :=
      Finset.card_filter_le _ _
    have hcov_out_ev := cov_card_even hmz_out
    rcases hoddK with ⟨s, hs⟩; rcases hcov_out_ev with ⟨r0, hr0⟩
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 3: Chromatic lower bound on `C ∪ R`!
  have hCR_chi : ∀ t, Colorable adj (C ∪ R) t → C.card / 2 + J3.card ≤ t := by
    intro t hcolCR
    have hm0C : ∀ x ∈ C, m0 x ∈ C ∧ m0 x ≠ x := (htight m0 hm0.1 hm0_max).1
    have hm0_out : IsMatch (H0 \ C) adj (fun x => if x ∈ H0 \ C then m0 x else x) := by
      have hout_cl : ∀ x ∈ H0 \ C, m0 x ∈ H0 \ C := by
        intro x hx
        obtain ⟨hxH0, hxNC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxC => hxNC (by rw [← hm0.1.1 x]; exact (hm0C (m0 x) hmxC).1)⟩
        by_cases h : m0 x = x
        · rw [h]; exact hxH0
        · exact (hm0.1.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h, if_pos (hout_cl x h), hm0.1.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hm0.1.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 m0).card = C.card + (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card := by
      have h1 : cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x) = (H0 \ C).filter fun x => m0 x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      have h2 : (C.filter fun x => m0 x ≠ x).card = C.card := by
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hx => (hm0C x hx).2
      rw [h1, ← h2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxC : x ∈ C; exact Or.inl ⟨hxC, hne⟩; exact Or.inr ⟨⟨hxH0, hxC⟩, hne⟩
      · rintro (⟨hxC, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hCH0 hxC, hne⟩; exact ⟨hxH0, hne⟩
    have hcol_all := colorable_union hcolCR (colorable_of_match hm0_out)
    have hun_all : (C ∪ R) ∪ (H0 \ C) = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, ← hH0R_un]
      by_cases hxC : x ∈ C
      · simp [hxC, hCH0 hxC]
      · simp [hxC]; tauto
    rw [hun_all] at hcol_all
    by_contra hlt
    have hCH0_card : (H0 \ C).card + C.card = H0.card := Finset.card_sdiff_add_card_eq_card hCH0
    have hevC := hC_perf.2
    have hcov_out_le : (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card ≤ (H0 \ C).card :=
      Finset.card_filter_le _ _
    rcases hevC with ⟨rC, hrC⟩
    rw [hm0.2] at hcov_split
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 4: Join chromatic lower bound on `G \ A` gives `∀ t, Colorable adj (G \ A) t → k ≤ t`!
  have hGA_chi : ∀ t, Colorable adj (G \ A) t → k ≤ t := by
    intro t ⟨f, hflt, hf⟩
    have hK_sub : ∀ K ∈ comps D adj, K ⊆ G \ A := fun K hK x hx =>
      Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hDH0 ((hcp1 K hK).1 hx)),
        fun hxA => Finset.disjoint_left.mp hDA ((hcp1 K hK).1 hx) hxA⟩
    have hCR_sub : C ∪ R ⊆ G \ A := fun x hx => by
      rcases Finset.mem_union.mp hx with hxC | hxR
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hCH0 hxC),
          fun hxA => Finset.disjoint_left.mp hAC hxA hxC⟩
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hxR,
          fun hxA => Finset.disjoint_left.mp hH0R_disj (hAH0 hxA) hxR⟩
    have himg_K_disj : ∀ K1 ∈ comps D adj, ∀ K2 ∈ comps D adj, K1 ≠ K2 → Disjoint (K1.image f) (K2.image f) := by
      intro K1 hK1 K2 hK2 hne
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y :=
        (hcp1 K1 hK1).2.2 x hx1 y (Finset.mem_sdiff.mpr ⟨(hcp1 K2 hK2).1 hy2,
          fun hy1 => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hy1 hy2⟩)
      exact hf x (hK_sub K1 hK1 hx1) y (hK_sub K2 hK2 hy2) hxy hna hfy.symm
    have himg_K_CR_disj : ∀ K ∈ comps D adj, Disjoint (K.image f) ((C ∪ R).image f) := by
      intro K hK
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hyCR, hfy⟩ := Finset.mem_image.mp hc2
      have hxD : x ∈ D := (hcp1 K hK).1 hxK
      rcases Finset.mem_union.mp hyCR with hyC | hyR
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hDC hxD (h ▸ hyC)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDC_sep x hxD y hyC) hfy.symm
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hH0R_disj (hDH0 hxD) (h ▸ hyR)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDR_sep x hxD y hyR) hfy.symm
    have hdisj_union : Disjoint ((comps D adj).biUnion fun K => K.image f) ((C ∪ R).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact himg_K_CR_disj
    have hall_sub : ((comps D adj).biUnion fun K => K.image f) ∪ (C ∪ R).image f ⊆ Finset.range t := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨K, hK, hcolK⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hcolK
        exact Finset.mem_range.mpr (hflt x (hK_sub K hK hxK))
      · obtain ⟨x, hxCR, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hCR_sub hxCR))
    have hcard_le : (∑ K ∈ comps D adj, (K.image f).card) + ((C ∪ R).image f).card ≤ t := by
      rw [← Finset.card_biUnion himg_K_disj, ← Finset.card_union_of_disjoint hdisj_union]
      exact (Finset.card_le_card hall_sub).trans (by simp)
    have hK_ge : ∀ K ∈ comps D adj, K.card / 2 + 1 ≤ (K.image f).card := fun K hK =>
      hK_chi K hK _ (colorable_card_classes fun x hx y hy => hf x (hK_sub K hK hx) y (hK_sub K hK hy))
    have hCR_ge : C.card / 2 + J3.card ≤ ((C ∪ R).image f).card :=
      hCR_chi _ (colorable_card_classes fun x hx y hy => hf x (hCR_sub hx) y (hCR_sub hy))
    have hsum_K : 2 * (∑ K ∈ comps D adj, (K.card / 2 + 1)) = D.card + (comps D adj).card := by
      rw [Finset.mul_sum]
      have hterm : ∀ K ∈ comps D adj, 2 * (K.card / 2 + 1) = K.card + 1 := fun K hK => by
        obtain ⟨s, hs⟩ := (hK_fc K hK).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hcp4, Finset.sum_const, smul_eq_mul, mul_one]
    have hDAC_card : D.card + A.card + C.card = H0.card := by
      rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          Finset.card_union_of_disjoint hDA]
    have hsum_le := Finset.sum_le_sum hK_ge
    have hevC := hC_perf.2; rcases hevC with ⟨rC, hrC⟩
    have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
      rw [← hm0.2, hm0_max]; exact hmc_eq
    omega
  -- Key Step 5: A MUST be empty!
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
    have haG : a ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hAH0 haA)
    have hsub : G \ A ⊆ G.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hx).2 (he ▸ haA), (Finset.mem_sdiff.mp hx).1⟩
    have hle := hGA_chi (k - 1) (colorable_mono hsub (hcrit a haG))
    omega
  have hDAC_card : D.card + A.card + C.card = H0.card := by
    rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
        Finset.card_union_of_disjoint hDA]
  have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [← hm0.2, hm0_max]; exact hmc_eq
  have hcomps_ge2 : 2 ≤ (comps D adj).card := by rw [hA_empty, Finset.card_empty] at hDAC_card hmc_T; omega
  have hD_sep_G : ∀ x ∈ D, ∀ y ∈ G \ D, ¬ adj x y := by
    intro x hxD y hy
    obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
    rw [← hH0R_un] at hyG
    rcases Finset.mem_union.mp hyG with hyH0 | hyR
    · have hDC_un : D ∪ C = H0 := by
        have h1 : D ∪ A ∪ C = H0 := hDAC_un
        rw [hA_empty, Finset.union_empty] at h1
        exact h1
      rw [← hDC_un] at hyH0
      exact hDC_sep x hxD y ((Finset.mem_union.mp hyH0).resolve_left hyND)
    · exact hDR_sep x hxD y hyR
  have hsub_comps : comps D adj ⊆ comps G adj := by
    intro K hK
    obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
    have hrG : r ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hDH0 hrD)
    have heq : compOf G adj r = compOf D adj r := by
      have hreach_eq : ∀ s, reachAdj G adj {r} s ⊆ D := by
        intro s
        induction s with
        | zero => exact Finset.singleton_subset_iff.mpr hrD
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            exact hD_sep_G v (ih hv) u (Finset.mem_sdiff.mpr ⟨huG, huND⟩) (hadj_symm u v huv)
      have hstep_DG : ∀ s, reachAdj D adj {r} s ⊆ reachAdj G adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huD, v, hv, huv⟩ := Finset.mem_filter.mp h2
            exact reachAdj_step_mem (hH0R_un ▸ Finset.mem_union_left _ (hDH0 huD)) (ih hv) huv
      have hstep_GD : ∀ s, reachAdj G adj {r} s ⊆ reachAdj D adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            have huD : u ∈ D := hreach_eq (s + 1) (reachAdj_step_mem huG hv huv)
            exact reachAdj_step_mem huD (ih hv) huv
      have hDG_card : D.card ≤ G.card := Finset.card_le_card (hDH0.trans (hH0R_un ▸ Finset.subset_union_left))
      have hfixD : ∀ t, reachAdj D adj {r} (D.card + t) = compOf D adj r := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have h0 : reachAdj D adj {r} (D.card + (t + 1)) =
              reachAdj D adj {r} (D.card + t) ∪ D.filter fun u => ∃ v ∈ reachAdj D adj {r} (D.card + t), adj u v := rfl
          rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hrD)
      have hGeq : G.card = D.card + (G.card - D.card) := by omega
      apply Finset.Subset.antisymm
      · intro u hu; have := hstep_GD G.card hu; rwa [hGeq, hfixD] at this
      · intro u hu; exact reachAdj_mono G adj {r} hDG_card (hstep_DG D.card hu)
    rw [← heq]; exact Finset.mem_image_of_mem (compOf G adj) hrG
  exact hcomps_ge2.trans (Finset.card_le_card hsub_comps)

end GallaiTheorem

end E19GallaiS0Wave11


namespace E19Fin13H3

open Finset E19GallaiS0Wave11
open scoped Classical

private def disjAdj (a b : Finset (Fin 13)) : Prop := ¬ (a ∩ b).Nonempty

private lemma disjAdj_symm : ∀ a b, disjAdj a b → disjAdj b a := fun a b h hne =>
  h (by rwa [Finset.inter_comm])

private lemma not_disjAdj_iff (a b : Finset (Fin 13)) : ¬ disjAdj a b ↔ (a ∩ b).Nonempty := by
  unfold disjAdj; exact Classical.not_not

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

/- ### Section 1: Pair-budget and block-size bounds -/

private lemma pair_sum_eq_156 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card * (a.card - 1) = 156 := by
  have hdisj : (L : Set (Finset (Fin 13))).PairwiseDisjoint Finset.offDiag := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hp1a, hp2a, hpne⟩ := Finset.mem_offDiag.mp hpa
    obtain ⟨hp1b, hp2b, _⟩ := Finset.mem_offDiag.mp hpb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p.1, Finset.mem_inter.mpr ⟨hp1a, hp1b⟩,
        p.2, Finset.mem_inter.mpr ⟨hp2a, hp2b⟩, hpne⟩
    have := hlin a ha b hb hab; omega
  have heq : L.biUnion Finset.offDiag = (Finset.univ : Finset (Fin 13)).offDiag := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, _, hne⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hp1, hp2⟩ := hcov p.1 p.2 hne
      exact ⟨e, heL, hp1, hp2, hne⟩
  have hcard1 : (L.biUnion Finset.offDiag).card = ∑ a ∈ L, a.card * (a.card - 1) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcard2 : ((Finset.univ : Finset (Fin 13)).offDiag).card = 156 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [← hcard1, heq, hcard2]

private lemma excess_le_46 (L : Finset (Finset (Fin 13)))
    (h2 : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card * (b.card - 1) - 2) ≤ 46 := by
  set B := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => ¬ 3 ≤ b.card)
  have hsum := pair_sum_eq_156 L hlin hcov
  have hsplit : ∑ a ∈ B, a.card * (a.card - 1) + ∑ a ∈ L2, a.card * (a.card - 1) = 156 := by
    rw [Finset.sum_filter_add_sum_filter_not]; exact hsum
  have hL2_sum : ∑ a ∈ L2, a.card * (a.card - 1) = 2 * L2.card := by
    have hpt : ∀ a ∈ L2, a.card * (a.card - 1) = 2 := by
      intro a ha
      have haL := (Finset.mem_filter.mp ha).1
      have hlt : a.card < 3 := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
      have hge := h2 a haL
      have : a.card = 2 := by omega
      rw [this]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_split : B.card + L2.card = L.card := card_filter_add_not L (fun b => 3 ≤ b.card)
  have hB_add : ∑ b ∈ B, (b.card * (b.card - 1) - 2) + 2 * B.card = ∑ b ∈ B, b.card * (b.card - 1) := by
    have h2B : 2 * B.card = ∑ _b ∈ B, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    have h6 : 6 ≤ b.card * (b.card - 1) := Nat.mul_le_mul h3 (show 2 ≤ b.card - 1 by omega)
    omega
  omega

private lemma size_bounds_ge9 (B : Finset (Finset (Fin 13)))
    (hge3 : ∀ b ∈ B, 3 ≤ b.card)
    (hle5 : ∀ b ∈ B, b.card ≤ 5)
    (hex : ∑ b ∈ B, (b.card * (b.card - 1) - 2) ≤ 46)
    (h9 : 9 ≤ B.card) :
    (∀ b ∈ B, b.card ≤ 4) ∧ (B.filter (fun b => b.card = 4)).card ≤ 1 := by
  have hterm : ∀ b ∈ B, 4 ≤ b.card * (b.card - 1) - 2 := fun b hb => by
    have h3 := hge3 b hb
    have : 6 ≤ b.card * (b.card - 1) := Nat.mul_le_mul h3 (show 2 ≤ b.card - 1 by omega)
    omega
  constructor
  · intro b0 hb0
    by_contra hgt
    have h5 : b0.card = 5 := by have := hle5 b0 hb0; omega
    have hsum_er : 4 * (B.erase b0).card ≤ ∑ b ∈ B.erase b0, (b.card * (b.card - 1) - 2) := by
      calc 4 * (B.erase b0).card = ∑ _b ∈ B.erase b0, (4 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ B.erase b0, (b.card * (b.card - 1) - 2) :=
          Finset.sum_le_sum fun b hb => hterm b (Finset.mem_of_mem_erase hb)
    have hadd := Finset.add_sum_erase B (fun b => b.card * (b.card - 1) - 2) hb0
    have her := Finset.card_erase_add_one hb0
    rw [h5] at hadd
    omega
  · set F4 := B.filter (fun b => b.card = 4)
    set F3 := B.filter (fun b => ¬ b.card = 4)
    have hsplit : ∑ b ∈ F4, (b.card * (b.card - 1) - 2) + ∑ b ∈ F3, (b.card * (b.card - 1) - 2) =
        ∑ b ∈ B, (b.card * (b.card - 1) - 2) := Finset.sum_filter_add_sum_filter_not _ _ _
    have hF4_sum : 10 * F4.card ≤ ∑ b ∈ F4, (b.card * (b.card - 1) - 2) := by
      calc 10 * F4.card = ∑ _b ∈ F4, (10 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ F4, (b.card * (b.card - 1) - 2) := Finset.sum_le_sum fun b hb => by
          rw [(Finset.mem_filter.mp hb).2]
    have hF3_sum : 4 * F3.card ≤ ∑ b ∈ F3, (b.card * (b.card - 1) - 2) := by
      calc 4 * F3.card = ∑ _b ∈ F3, (4 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ F3, (b.card * (b.card - 1) - 2) := Finset.sum_le_sum fun b hb => hterm b (Finset.mem_filter.mp hb).1
    have hc : F4.card + F3.card = B.card := card_filter_add_not B (fun b => b.card = 4)
    omega

private lemma all_card3_of_card11 (B : Finset (Finset (Fin 13)))
    (hge3 : ∀ b ∈ B, 3 ≤ b.card)
    (hex : ∑ b ∈ B, (b.card * (b.card - 1) - 2) ≤ 46)
    (h11 : 11 ≤ B.card) :
    ∀ b ∈ B, b.card = 3 := by
  intro b0 hb0
  by_contra hne
  have hge4 : 4 ≤ b0.card := by have := hge3 b0 hb0; omega
  have hb0_val : 10 ≤ b0.card * (b0.card - 1) - 2 := by
    have : 12 ≤ b0.card * (b0.card - 1) := Nat.mul_le_mul hge4 (show 3 ≤ b0.card - 1 by omega)
    omega
  have hsum_er : 4 * (B.erase b0).card ≤ ∑ b ∈ B.erase b0, (b.card * (b.card - 1) - 2) := by
    calc 4 * (B.erase b0).card = ∑ _b ∈ B.erase b0, (4 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B.erase b0, (b.card * (b.card - 1) - 2) := Finset.sum_le_sum fun b hb => by
        have h3 := hge3 b (Finset.mem_of_mem_erase hb)
        have : 6 ≤ b.card * (b.card - 1) := Nat.mul_le_mul h3 (show 2 ≤ b.card - 1 by omega)
        omega
  have hadd := Finset.add_sum_erase B (fun b => b.card * (b.card - 1) - 2) hb0
  have her := Finset.card_erase_add_one hb0
  omega

/- ### Section 2: Critical subgraph and component chromatic decomposition -/

private lemma colorable_self_card {α : Type*} [DecidableEq α] (adj : α → α → Prop) (S : Finset α) :
    Colorable adj S S.card := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => if h : x ∈ S then (e ⟨x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2
  · intro x hx y hy hxy _ heq
    dsimp only at heq
    rw [dif_pos hx, dif_pos hy] at heq
    exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))

private lemma colorable_of_fin6 {B : Finset (Finset (Fin 13))}
    (hno6 : ¬ ∃ c3 : ↑B → Fin 6, ∀ A C : ↑B, A ≠ C → (A.1 ∩ C.1).Nonempty → c3 A ≠ c3 C) :
    ¬ Colorable disjAdj B 6 := by
  rintro ⟨c, hlt, hc⟩
  apply hno6
  refine ⟨fun A => ⟨c A.1, hlt A.1 A.2⟩, fun A C hne hmeet heq => ?_⟩
  have hval : c A.1 = c C.1 := congrArg Fin.val heq
  exact hc A.1 A.2 C.1 C.2 (fun h => hne (Subtype.ext h)) ((not_disjAdj_iff _ _).mpr hmeet) hval

private lemma exists_critical_sub {B : Finset (Finset (Fin 13))}
    (hbad : ¬ Colorable disjAdj B 6) :
    ∃ G ⊆ B, ¬ Colorable disjAdj G 6 ∧ ∀ v ∈ G, Colorable disjAdj (G.erase v) 6 := by
  have hex : ∃ m : ℕ, ∃ G ⊆ B, G.card = m ∧ ¬ Colorable disjAdj G 6 := ⟨B.card, B, Subset.rfl, rfl, hbad⟩
  let m0 := Nat.find hex
  obtain ⟨G, hGB, hGm, hGbad⟩ := Nat.find_spec hex
  refine ⟨G, hGB, hGbad, fun v hv => ?_⟩
  by_contra hnb
  have hcard : (G.erase v).card < m0 := by
    have := Finset.card_erase_add_one hv; omega
  exact Nat.find_min hex hcard ⟨G.erase v, (Finset.erase_subset v G).trans hGB, rfl, hnb⟩

private noncomputable def chi (K : Finset (Finset (Fin 13))) : ℕ :=
  Nat.find (⟨K.card, colorable_self_card disjAdj K⟩ : ∃ t, Colorable disjAdj K t)

private lemma chi_colorable (K : Finset (Finset (Fin 13))) : Colorable disjAdj K (chi K) :=
  Nat.find_spec (⟨K.card, colorable_self_card disjAdj K⟩ : ∃ t, Colorable disjAdj K t)

private lemma chi_le_of_colorable {K : Finset (Finset (Fin 13))} {t : ℕ}
    (hc : Colorable disjAdj K t) : chi K ≤ t :=
  Nat.find_min' (⟨K.card, colorable_self_card disjAdj K⟩ : ∃ t, Colorable disjAdj K t) hc

private lemma chi_pos_of_nonempty {K : Finset (Finset (Fin 13))} (hne : K.Nonempty) : 1 ≤ chi K := by
  by_contra h0
  have hz : chi K = 0 := by omega
  obtain ⟨c, hlt, _⟩ := chi_colorable K
  obtain ⟨x, hx⟩ := hne
  have := hlt x hx; omega

private lemma colorable_biUnion_sum {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (𝒞 : Finset (Finset α)) (f : Finset α → ℕ)
    (hcol : ∀ K ∈ 𝒞, Colorable adj K (f K)) :
    Colorable adj (𝒞.biUnion id) (∑ K ∈ 𝒞, f K) := by
  induction 𝒞 using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ hx => by simp at hx, fun _ hx => by simp at hx⟩
  | @insert K 𝒞' hK ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hK]
    exact colorable_union (hcol K (Finset.mem_insert_self K 𝒞'))
      (ih (fun K' hK' => hcol K' (Finset.mem_insert_of_mem hK')))

private lemma sum_chi_le_of_colorable_sep {G : Finset (Finset (Fin 13))} {t : ℕ}
    (𝒞 : Finset (Finset (Finset (Fin 13))))
    (hsub : ∀ K ∈ 𝒞, K ⊆ G)
    (hdisj : ∀ K1 ∈ 𝒞, ∀ K2 ∈ 𝒞, K1 ≠ K2 → Disjoint K1 K2)
    (hsep : ∀ K1 ∈ 𝒞, ∀ K2 ∈ 𝒞, K1 ≠ K2 → ∀ x ∈ K1, ∀ y ∈ K2, ¬ disjAdj x y)
    (hcol : Colorable disjAdj G t) :
    ∑ K ∈ 𝒞, chi K ≤ t := by
  obtain ⟨c, hlt, hc⟩ := hcol
  have himg_disj : (𝒞 : Set (Finset (Finset (Fin 13)))).PairwiseDisjoint (fun K => K.image c) := by
    intro K1 hK1 K2 hK2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro col h1 h2
    obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy2, hcy⟩ := Finset.mem_image.mp h2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hdisj K1 hK1 K2 hK2 hne) hx1 (h ▸ hy2)
    exact hc x (hsub K1 hK1 hx1) y (hsub K2 hK2 hy2) hxy (hsep K1 hK1 K2 hK2 hne x hx1 y hy2) hcy.symm
  have hall_sub : 𝒞.biUnion (fun K => K.image c) ⊆ Finset.range t := by
    intro col hcol
    obtain ⟨K, hK, hKc⟩ := Finset.mem_biUnion.mp hcol
    obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hKc
    exact Finset.mem_range.mpr (hlt x (hsub K hK hxK))
  have hsum_le : ∑ K ∈ 𝒞, (K.image c).card ≤ t := by
    rw [← Finset.card_biUnion himg_disj]
    exact (Finset.card_le_card hall_sub).trans (by simp)
  have hchi_le : ∀ K ∈ 𝒞, chi K ≤ (K.image c).card := fun K hK =>
    chi_le_of_colorable (colorable_card_classes fun x hx y hy =>
      hc x (hsub K hK hx) y (hsub K hK hy))
  exact (Finset.sum_le_sum hchi_le).trans hsum_le

private lemma critical_comps_structure {G : Finset (Finset (Fin 13))}
    (hbad : ¬ Colorable disjAdj G 6)
    (hcrit : ∀ v ∈ G, Colorable disjAdj (G.erase v) 6) :
    let 𝒞 := comps G disjAdj
    (∑ K ∈ 𝒞, chi K = 7) ∧
    (∑ K ∈ 𝒞, K.card = G.card) ∧
    (∀ K ∈ 𝒞,
      K ⊆ G ∧ K.Nonempty ∧
      (∀ v ∈ K, Colorable disjAdj (K.erase v) (chi K - 1)) ∧
      ((chi K = 1 ∧ K.card = 1) ∨ (3 ≤ chi K ∧ 2 * chi K - 1 ≤ K.card))) := by
  intro 𝒞
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := G) disjAdj_symm
  have hsep : ∀ K1 ∈ 𝒞, ∀ K2 ∈ 𝒞, K1 ≠ K2 → ∀ x ∈ K1, ∀ y ∈ K2, ¬ disjAdj x y := by
    intro K1 hK1 K2 hK2 hne x hx1 y hy2
    exact (hcp1 K1 hK1).2.2 x hx1 y (Finset.mem_sdiff.mpr ⟨(hcp1 K2 hK2).1 hy2,
      fun hy1 => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hy1 hy2⟩)
  have hsum_ge7 : 7 ≤ ∑ K ∈ 𝒞, chi K := by
    by_contra hlt
    have hcol : Colorable disjAdj G (∑ K ∈ 𝒞, chi K) := by
      have := colorable_biUnion_sum 𝒞 chi (fun K _ => chi_colorable K)
      rwa [hcp3] at this
    exact hbad (colorable_of_le (by omega) hcol)
  have hdel_le6 : ∀ K0 ∈ 𝒞, ∀ v ∈ K0, chi (K0.erase v) + ∑ K ∈ 𝒞.erase K0, chi K ≤ 6 := by
    intro K0 hK0 v hv
    have hvG : v ∈ G := (hcp1 K0 hK0).1 hv
    have hcolv := hcrit v hvG
    by_cases hKe : (K0.erase v).Nonempty
    · let 𝒞' := insert (K0.erase v) (𝒞.erase K0)
      have hnot_in : K0.erase v ∉ 𝒞.erase K0 := by
        intro hm
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
        obtain ⟨u, hu⟩ := hKe
        exact Finset.disjoint_left.mp (hcp2 K0 hK0 (K0.erase v) hmem hne.symm)
          (Finset.mem_of_mem_erase hu) hu
      have hsub' : ∀ K ∈ 𝒞', K ⊆ G.erase v := by
        intro K hK x hx
        rcases Finset.mem_insert.mp hK with rfl | hK
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            (hcp1 K0 hK0).1 (Finset.mem_of_mem_erase hx)⟩
        · obtain ⟨hne, hKc⟩ := Finset.mem_erase.mp hK
          exact Finset.mem_erase.mpr ⟨fun hxv => Finset.disjoint_left.mp (hcp2 K0 hK0 K hKc hne.symm) hv (by rw [← hxv]; exact hx),
            (hcp1 K hKc).1 hx⟩
      have hdisj' : ∀ K1 ∈ 𝒞', ∀ K2 ∈ 𝒞', K1 ≠ K2 → Disjoint K1 K2 := by
        intro K1 hK1 K2 hK2 hne
        rcases Finset.mem_insert.mp hK1 with rfl | hK1 <;> rcases Finset.mem_insert.mp hK2 with rfl | hK2
        · exact (hne rfl).elim
        · obtain ⟨hne0, hKc2⟩ := Finset.mem_erase.mp hK2
          exact Finset.disjoint_of_subset_left (Finset.erase_subset v K0) (hcp2 K0 hK0 K2 hKc2 hne0.symm)
        · obtain ⟨hne0, hKc1⟩ := Finset.mem_erase.mp hK1
          exact Finset.disjoint_of_subset_right (Finset.erase_subset v K0) (hcp2 K1 hKc1 K0 hK0 hne0)
        · exact hcp2 K1 (Finset.mem_erase.mp hK1).2 K2 (Finset.mem_erase.mp hK2).2 hne
      have hsep' : ∀ K1 ∈ 𝒞', ∀ K2 ∈ 𝒞', K1 ≠ K2 → ∀ x ∈ K1, ∀ y ∈ K2, ¬ disjAdj x y := by
        intro K1 hK1 K2 hK2 hne x hx1 y hy2
        rcases Finset.mem_insert.mp hK1 with rfl | hK1 <;> rcases Finset.mem_insert.mp hK2 with rfl | hK2
        · exact (hne rfl).elim
        · obtain ⟨hne0, hKc2⟩ := Finset.mem_erase.mp hK2
          exact hsep K0 hK0 K2 hKc2 hne0.symm x (Finset.mem_of_mem_erase hx1) y hy2
        · obtain ⟨hne0, hKc1⟩ := Finset.mem_erase.mp hK1
          exact hsep K1 hKc1 K0 hK0 hne0 x hx1 y (Finset.mem_of_mem_erase hy2)
        · exact hsep K1 (Finset.mem_erase.mp hK1).2 K2 (Finset.mem_erase.mp hK2).2 hne x hx1 y hy2
      have hle := sum_chi_le_of_colorable_sep 𝒞' hsub' hdisj' hsep' hcolv
      rwa [Finset.sum_insert hnot_in] at hle
    · have hemp : K0.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKe
      have hchi0 : chi (K0.erase v) = 0 := by
        rw [hemp]; exact Nat.eq_zero_of_le_zero (chi_le_of_colorable ⟨fun _ => 0, by simp, by simp⟩)
      have hle := sum_chi_le_of_colorable_sep (𝒞.erase K0)
        (fun K hK x hx => Finset.mem_erase.mpr
          ⟨fun hxv => Finset.disjoint_left.mp (hcp2 K0 hK0 K (Finset.mem_erase.mp hK).2 (Finset.mem_erase.mp hK).1.symm) hv (by rw [← hxv]; exact hx),
           (hcp1 K (Finset.mem_erase.mp hK).2).1 hx⟩)
        (fun K1 hK1 K2 hK2 hne => hcp2 K1 (Finset.mem_erase.mp hK1).2 K2 (Finset.mem_erase.mp hK2).2 hne)
        (fun K1 hK1 K2 hK2 hne => hsep K1 (Finset.mem_erase.mp hK1).2 K2 (Finset.mem_erase.mp hK2).2 hne)
        hcolv
      omega
  have hsum_le7 : ∑ K ∈ 𝒞, chi K ≤ 7 := by
    have h𝒞ne : 𝒞.Nonempty := by
      by_contra h
      have h0 : 𝒞 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [h0, Finset.sum_empty] at hsum_ge7; omega
    obtain ⟨K0, hK0⟩ := h𝒞ne
    obtain ⟨v, hv⟩ := (hcp1 K0 hK0).2.1
    have hdel := hdel_le6 K0 hK0 v hv
    have hchi_step : chi K0 ≤ chi (K0.erase v) + 1 := by
      have hun : K0.erase v ∪ {v} = K0 := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases h : x = v <;> simp [h, hv]
      have h1 : Colorable disjAdj ({v} : Finset (Finset (Fin 13))) 1 :=
        ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
          fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
      have hcol := colorable_union (chi_colorable (K0.erase v)) h1
      rw [hun] at hcol
      exact chi_le_of_colorable hcol
    have hadd := Finset.add_sum_erase 𝒞 chi hK0
    omega
  have hsum_eq7 : ∑ K ∈ 𝒞, chi K = 7 := by omega
  refine ⟨hsum_eq7, hcp4, fun K hK => ?_⟩
  have hKsub : K ⊆ G := (hcp1 K hK).1
  have hKne : K.Nonempty := (hcp1 K hK).2.1
  have hKchi_pos : 1 ≤ chi K := chi_pos_of_nonempty hKne
  have hKcrit : ∀ v ∈ K, Colorable disjAdj (K.erase v) (chi K - 1) := fun v hv => by
    have hdel := hdel_le6 K hK v hv
    have hadd := Finset.add_sum_erase 𝒞 chi hK
    have hle : chi (K.erase v) ≤ chi K - 1 := by omega
    exact colorable_of_le hle (chi_colorable (K.erase v))
  refine ⟨hKsub, hKne, hKcrit, ?_⟩
  by_cases h1 : chi K = 1
  · left
    refine ⟨h1, ?_⟩
    obtain ⟨v, hv⟩ := hKne
    have h0 := hKcrit v hv
    rw [h1] at h0
    obtain ⟨c, hlt, _⟩ := h0
    have hemp : K.erase v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu; have := hlt u hu; omega
    have := Finset.card_erase_add_one hv
    rw [hemp, Finset.card_empty] at this
    omega
  · right
    have hge2 : 2 ≤ chi K := by omega
    have hKconn : (comps K disjAdj).card = 1 := by
      obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hK
      exact comps_compOf_card_one disjAdj_symm hrG
    have hKbad : ¬ Colorable disjAdj K (chi K - 1) := fun hc => by
      have := chi_le_of_colorable hc; omega
    have hKge : 2 * chi K - 1 ≤ K.card := by
      by_contra hlt
      have h2 := gallai_disconnected_complement disjAdj_symm hKchi_pos (by omega) hKbad hKcrit
      omega
    have hne2 : chi K ≠ 2 := by
      intro h2
      have hcard3 : 3 ≤ K.card := by omega
      have hall_adj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → disjAdj a b := by
        intro a ha b hb hab
        have her2 : 1 ≤ ((K.erase a).erase b).card := by
          have h1' := Finset.card_erase_add_one ha
          have hb' : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          have h2' := Finset.card_erase_add_one hb'
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((K.erase a).erase b).card)
        obtain ⟨hvb, hv'⟩ := Finset.mem_erase.mp hv
        obtain ⟨hva, hvK⟩ := Finset.mem_erase.mp hv'
        have hcol1 := hKcrit v hvK
        rw [h2] at hcol1
        obtain ⟨c, hlt, hc⟩ := hcol1
        by_contra hna
        have hca := hlt a (Finset.mem_erase.mpr ⟨hva.symm, ha⟩)
        have hcb := hlt b (Finset.mem_erase.mpr ⟨hvb.symm, hb⟩)
        exact hc a (Finset.mem_erase.mpr ⟨hva.symm, ha⟩) b (Finset.mem_erase.mpr ⟨hvb.symm, hb⟩) hab hna (by omega)
      have hcol1 : Colorable disjAdj K 1 :=
        ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun a ha b hb hab hna => (hna (hall_adj a ha b hb hab)).elim⟩
      have := chi_le_of_colorable hcol1; omega
    exact ⟨by omega, hKge⟩

/- ### Section 3: Linear-space obstruction lemmas (L1, L2, L3) -/

private lemma pt_star_sum_le_12 {S : Finset (Finset (Fin 13))} (x0 : Fin 13)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hmem : ∀ a ∈ S, x0 ∈ a) :
    ∑ a ∈ S, (a.card - 1) ≤ 12 := by
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase x0) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro y hya hyb
    obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
    have hyb' := Finset.mem_of_mem_erase hyb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨x0, Finset.mem_inter.mpr ⟨hmem a ha, hmem b hb⟩,
        y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
    have := hlin a ha b hb hab; omega
  have hsub : S.biUnion (fun a => a.erase x0) ⊆ (Finset.univ : Finset (Fin 13)).erase x0 := by
    intro y hy
    obtain ⟨a, _, hya⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hya).1, Finset.mem_univ y⟩
  have hc1 : (S.biUnion (fun a => a.erase x0)).card = ∑ a ∈ S, (a.card - 1) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem (hmem a ha)
  have hc2 : ((Finset.univ : Finset (Fin 13)).erase x0).card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin]
  rw [← hc1, ← hc2]
  exact Finset.card_le_card hsub

private lemma avoid_pt_card_le_prod {S : Finset (Finset (Fin 13))} {L1 L2 : Finset (Fin 13)} (x0 : Fin 13)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hL12_inter : ∀ y, y ∈ L1 → y ∈ L2 → y = x0)
    (hno : ∀ b ∈ S, x0 ∉ b)
    (h1 : ∀ b ∈ S, (b ∩ L1).Nonempty)
    (h2 : ∀ b ∈ S, (b ∩ L2).Nonempty) :
    S.card ≤ (L1.erase x0).card * (L2.erase x0).card := by
  have hex : ∀ b ∈ S, ∃ p : Fin 13 × Fin 13, p ∈ (L1.erase x0) ×ˢ (L2.erase x0) ∧ p.1 ∈ b ∧ p.2 ∈ b := by
    intro b hb
    obtain ⟨u, hu⟩ := h1 b hb
    obtain ⟨v, hv⟩ := h2 b hb
    obtain ⟨hub, hu1⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvb, hv2⟩ := Finset.mem_inter.mp hv
    have hux : u ≠ x0 := fun h => hno b hb (h ▸ hub)
    have hvx : v ≠ x0 := fun h => hno b hb (h ▸ hvb)
    exact ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hux, hu1⟩, Finset.mem_erase.mpr ⟨hvx, hv2⟩⟩, hub, hvb⟩
  choose! f hf using hex
  have hinj : Set.InjOn f S := by
    intro a ha b hb heq
    by_contra hab
    obtain ⟨hfa_mem, hfa1, hfa2⟩ := hf a ha
    obtain ⟨_, hfb1, hfb2⟩ := hf b hb
    rw [← heq] at hfb1 hfb2
    obtain ⟨hf1, hf2⟩ := Finset.mem_product.mp hfa_mem
    have hne : (f a).1 ≠ (f a).2 := fun h =>
      (Finset.mem_erase.mp hf1).1 (hL12_inter (f a).1 (Finset.mem_of_mem_erase hf1) (h ▸ Finset.mem_of_mem_erase hf2))
    have h2' : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨(f a).1, Finset.mem_inter.mpr ⟨hfa1, hfb1⟩,
        (f a).2, Finset.mem_inter.mpr ⟨hfa2, hfb2⟩, hne⟩
    have := hlin a ha b hb hab; omega
  have hsub : S.image f ⊆ (L1.erase x0) ×ˢ (L2.erase x0) := fun p hp => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp; exact (hf b hb).1
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  exact Finset.card_le_card hsub

/-- Lemma L1: Two intersecting 3-blocks in Fin 13 have at most 8 common 3-block neighbors. -/
private lemma no_two_universal_of_eleven_triples {G : Finset (Finset (Fin 13))}
    (h11 : G.card = 11)
    (h3 : ∀ b ∈ G, b.card = 3)
    (hlin : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1)
    {L1 L2 : Finset (Fin 13)} (hL1 : L1 ∈ G) (hL2 : L2 ∈ G) (h12 : L1 ≠ L2)
    (hmeet12 : (L1 ∩ L2).Nonempty)
    (hu1 : ∀ b ∈ G, b ≠ L1 → (b ∩ L1).Nonempty)
    (hu2 : ∀ b ∈ G, b ≠ L2 → (b ∩ L2).Nonempty) : False := by
  obtain ⟨x0, hx0⟩ := hmeet12
  obtain ⟨hx01, hx02⟩ := Finset.mem_inter.mp hx0
  have hL12_inter : ∀ y, y ∈ L1 → y ∈ L2 → y = x0 := fun y hy1 hy2 => by
    by_contra hne
    have h2 : 2 ≤ (L1 ∩ L2).card :=
      Finset.one_lt_card.mpr ⟨x0, hx0, y, Finset.mem_inter.mpr ⟨hy1, hy2⟩, Ne.symm hne⟩
    have := hlin L1 hL1 L2 hL2 h12; omega
  let S := (G.erase L1).erase L2
  have hS_card : S.card = 9 := by
    dsimp only [S]
    have hL2' : L2 ∈ G.erase L1 := Finset.mem_erase.mpr ⟨h12.symm, hL2⟩
    have h1 := Finset.card_erase_add_one hL1
    have h2 := Finset.card_erase_add_one hL2'
    omega
  let S0 := S.filter (fun b => x0 ∈ b)
  let S1 := S.filter (fun b => x0 ∉ b)
  have hS_split : S0.card + S1.card = 9 := by
    rw [← hS_card]; exact card_filter_add_not S (fun b => x0 ∈ b)
  have hS0_le4 : S0.card ≤ 4 := by
    let T := insert L1 (insert L2 S0)
    have hL1_not : L1 ∉ insert L2 S0 := by
      simp only [Finset.mem_insert, S0, S, Finset.mem_filter, Finset.mem_erase]
      rintro (h | ⟨⟨_, h, _⟩, _⟩)
      · exact h12 h
      · exact h rfl
    have hL2_not : L2 ∉ S0 := by
      simp only [S0, S, Finset.mem_filter, Finset.mem_erase]
      rintro ⟨⟨h, _⟩, _⟩; exact h rfl
    have hT_sub : T ⊆ G := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hL1
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hL2
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)
    have hT_mem : ∀ b ∈ T, x0 ∈ b := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hx01
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hx02
        · exact (Finset.mem_filter.mp hb).2
    have hsum := pt_star_sum_le_12 x0 (fun a ha b hb => hlin a (hT_sub ha) b (hT_sub hb)) hT_mem
    have hT_sum : ∑ b ∈ T, (b.card - 1) = 2 * T.card := by
      have hpt : ∀ b ∈ T, b.card - 1 = 2 := fun b hb => by rw [h3 b (hT_sub hb)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hT_card : T.card = S0.card + 2 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem hL1_not, Finset.card_insert_of_notMem hL2_not]
    omega
  have hS1_le4 : S1.card ≤ 4 := by
    have hS1_sub : S1 ⊆ G := fun b hb =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)
    have hle := avoid_pt_card_le_prod (S := S1) (L1 := L1) (L2 := L2) x0
      (fun a ha b hb => hlin a (hS1_sub ha) b (hS1_sub hb))
      hL12_inter
      (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun b hb => hu1 b (hS1_sub hb) (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).1)
      (fun b hb => hu2 b (hS1_sub hb) (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1)
    rw [Finset.card_erase_of_mem hx01, Finset.card_erase_of_mem hx02, h3 L1 hL1, h3 L2 hL2] at hle
    exact hle
  omega

/-- Helper for Lemma L2 (star case): if three 3-blocks share `x0` and >= 3 blocks miss `x0` while
hitting all three, then those blocks are pairwise intersecting (Fano core). -/
private lemma star3_S1_clique {S1 : Finset (Finset (Fin 13))} {L1 L2 L3 : Finset (Fin 13)} (x0 : Fin 13)
    (hL1c : L1.card = 3) (hL2c : L2.card = 3) (hL3c : L3.card = 3)
    (hx1 : x0 ∈ L1) (hx2 : x0 ∈ L2) (hx3 : x0 ∈ L3)
    (hlinS : ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → (a ∩ b).card ≤ 1)
    (hdisj12 : Disjoint (L1.erase x0) (L2.erase x0))
    (hdisj13 : Disjoint (L1.erase x0) (L3.erase x0))
    (hdisj23 : Disjoint (L2.erase x0) (L3.erase x0))
    (hno : ∀ b ∈ S1, x0 ∉ b)
    (hm1 : ∀ b ∈ S1, (b ∩ L1).Nonempty)
    (hm2 : ∀ b ∈ S1, (b ∩ L2).Nonempty)
    (hm3 : ∀ b ∈ S1, (b ∩ L3).Nonempty)
    (hcard : 3 ≤ S1.card) :
    ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → (a ∩ b).Nonempty := by
  intro a ha b hb hab
  by_contra hdisj_ab
  have h1 : (a ∩ L1.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm1 a ha; obtain ⟨hua, hu1⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hua, Finset.mem_erase.mpr ⟨fun h => hno a ha (h ▸ hua), hu1⟩⟩⟩
  have h2 : (a ∩ L2.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm2 a ha; obtain ⟨hua, hu2⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hua, Finset.mem_erase.mpr ⟨fun h => hno a ha (h ▸ hua), hu2⟩⟩⟩
  have h3 : (a ∩ L3.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm3 a ha; obtain ⟨hua, hu3⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hua, Finset.mem_erase.mpr ⟨fun h => hno a ha (h ▸ hua), hu3⟩⟩⟩
  have hb1 : (b ∩ L1.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm1 b hb; obtain ⟨hub, hu1⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hub, Finset.mem_erase.mpr ⟨fun h => hno b hb (h ▸ hub), hu1⟩⟩⟩
  have hb2 : (b ∩ L2.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm2 b hb; obtain ⟨hub, hu2⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hub, Finset.mem_erase.mpr ⟨fun h => hno b hb (h ▸ hub), hu2⟩⟩⟩
  have hb3 : (b ∩ L3.erase x0).Nonempty := by
    obtain ⟨u, hu⟩ := hm3 b hb; obtain ⟨hub, hu3⟩ := Finset.mem_inter.mp hu
    exact ⟨u, Finset.mem_inter.mpr ⟨hub, Finset.mem_erase.mpr ⟨fun h => hno b hb (h ▸ hub), hu3⟩⟩⟩
  obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2; obtain ⟨a3, ha3⟩ := h3
  obtain ⟨b1, hb1'⟩ := hb1; obtain ⟨b2, hb2'⟩ := hb2; obtain ⟨b3, hb3'⟩ := hb3
  obtain ⟨ha1_in, ha1_L⟩ := Finset.mem_inter.mp ha1
  obtain ⟨ha2_in, ha2_L⟩ := Finset.mem_inter.mp ha2
  obtain ⟨ha3_in, ha3_L⟩ := Finset.mem_inter.mp ha3
  obtain ⟨hb1_in, hb1_L⟩ := Finset.mem_inter.mp hb1'
  obtain ⟨hb2_in, hb2_L⟩ := Finset.mem_inter.mp hb2'
  obtain ⟨hb3_in, hb3_L⟩ := Finset.mem_inter.mp hb3'
  have hdisj_pt : ∀ x ∈ a, x ∉ b := fun x hxa hxb => hdisj_ab ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
  have h1ne : a1 ≠ b1 := fun h => hdisj_pt a1 ha1_in (h ▸ hb1_in)
  have h2ne : a2 ≠ b2 := fun h => hdisj_pt a2 ha2_in (h ▸ hb2_in)
  have h3ne : a3 ≠ b3 := fun h => hdisj_pt a3 ha3_in (h ▸ hb3_in)
  have hL1_eq : L1.erase x0 = {a1, b1} := by
    have hsub : ({a1, b1} : Finset (Fin 13)) ⊆ L1.erase x0 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha1_L
      · rw [Finset.mem_singleton.mp hx]; exact hb1_L
    have hc : (L1.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx1, hL1c]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair h1ne])).symm
  have hL2_eq : L2.erase x0 = {a2, b2} := by
    have hsub : ({a2, b2} : Finset (Fin 13)) ⊆ L2.erase x0 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha2_L
      · rw [Finset.mem_singleton.mp hx]; exact hb2_L
    have hc : (L2.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx2, hL2c]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair h2ne])).symm
  have hL3_eq : L3.erase x0 = {a3, b3} := by
    have hsub : ({a3, b3} : Finset (Fin 13)) ⊆ L3.erase x0 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha3_L
      · rw [Finset.mem_singleton.mp hx]; exact hb3_L
    have hc : (L3.erase x0).card = 2 := by rw [Finset.card_erase_of_mem hx3, hL3c]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair h3ne])).symm
  have hc_pos : 0 < ((S1.erase a).erase b).card := by
    have h1' := Finset.card_erase_add_one ha
    have hb_in : b ∈ S1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have h2' := Finset.card_erase_add_one hb_in
    omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hc_pos
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc_mem
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.mp hc'
  obtain ⟨u1, hu1⟩ := hm1 c hcS; obtain ⟨hu1c, hu1L⟩ := Finset.mem_inter.mp hu1
  obtain ⟨u2, hu2⟩ := hm2 c hcS; obtain ⟨hu2c, hu2L⟩ := Finset.mem_inter.mp hu2
  obtain ⟨u3, hu3⟩ := hm3 c hcS; obtain ⟨hu3c, hu3L⟩ := Finset.mem_inter.mp hu3
  have hu1E : u1 ∈ L1.erase x0 := Finset.mem_erase.mpr ⟨fun h => hno c hcS (h ▸ hu1c), hu1L⟩
  have hu2E : u2 ∈ L2.erase x0 := Finset.mem_erase.mpr ⟨fun h => hno c hcS (h ▸ hu2c), hu2L⟩
  have hu3E : u3 ∈ L3.erase x0 := Finset.mem_erase.mpr ⟨fun h => hno c hcS (h ▸ hu3c), hu3L⟩
  have hu12 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj12 hu1E (h ▸ hu2E)
  have hu13 : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hdisj13 hu1E (h ▸ hu3E)
  have hu23 : u2 ≠ u3 := fun h => Finset.disjoint_left.mp hdisj23 hu2E (h ▸ hu3E)
  rw [hL1_eq] at hu1E; rw [hL2_eq] at hu2E; rw [hL3_eq] at hu3E
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1E hu2E hu3E
  have hca_le := hlinS c hcS a ha hca
  have hcb_le := hlinS c hcS b hb hcb
  have htwo_a : ∀ x y, x ∈ c → y ∈ c → x ∈ a → y ∈ a → x ≠ y → False := fun x y hxc hyc hxa hya hxy => by
    have := Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxc, hxa⟩, y, Finset.mem_inter.mpr ⟨hyc, hya⟩, hxy⟩
    omega
  have htwo_b : ∀ x y, x ∈ c → y ∈ c → x ∈ b → y ∈ b → x ≠ y → False := fun x y hxc hyc hxb hyb hxy => by
    have := Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxc, hxb⟩, y, Finset.mem_inter.mpr ⟨hyc, hyb⟩, hxy⟩
    omega
  rcases hu1E with rfl | rfl <;> rcases hu2E with rfl | rfl <;> rcases hu3E with rfl | rfl
  · exact htwo_a _ _ hu1c hu2c ha1_in ha2_in hu12
  · exact htwo_a _ _ hu1c hu2c ha1_in ha2_in hu12
  · exact htwo_a _ _ hu1c hu3c ha1_in ha3_in hu13
  · exact htwo_b _ _ hu2c hu3c hb2_in hb3_in hu23
  · exact htwo_a _ _ hu2c hu3c ha2_in ha3_in hu23
  · exact htwo_b _ _ hu1c hu3c hb1_in hb3_in hu13
  · exact htwo_b _ _ hu1c hu2c hb1_in hb2_in hu12
  · exact htwo_b _ _ hu1c hu2c hb1_in hb2_in hu12

/-- Lemma L2: In 10 blocks of sizes in {3, 4} (at most one of size 4) on Fin 13,
3 pairwise-intersecting universal blocks force a 7-clique. -/
private lemma clique7_of_three_universal_ten {G : Finset (Finset (Fin 13))}
    (h10 : G.card = 10)
    (hge3 : ∀ b ∈ G, 3 ≤ b.card) (hle4 : ∀ b ∈ G, b.card ≤ 4)
    (hn4 : (G.filter (fun b => b.card = 4)).card ≤ 1)
    (hlin : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1)
    {L1 L2 L3 : Finset (Fin 13)}
    (hL1 : L1 ∈ G) (hL2 : L2 ∈ G) (hL3 : L3 ∈ G)
    (h12 : L1 ≠ L2) (h13 : L1 ≠ L3) (h23 : L2 ≠ L3)
    (hu1 : ∀ b ∈ G, b ≠ L1 → (b ∩ L1).Nonempty)
    (hu2 : ∀ b ∈ G, b ≠ L2 → (b ∩ L2).Nonempty)
    (hu3 : ∀ b ∈ G, b ≠ L3 → (b ∩ L3).Nonempty) :
    ∃ F ⊆ G, F.card = 7 ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  let S := ((G.erase L1).erase L2).erase L3
  have hS_sub : S ⊆ G := fun b hb =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  have hS_card : S.card = 7 := by
    dsimp only [S]
    have h2' : L2 ∈ G.erase L1 := Finset.mem_erase.mpr ⟨h12.symm, hL2⟩
    have h3' : L3 ∈ (G.erase L1).erase L2 := Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, hL3⟩⟩
    have c1 := Finset.card_erase_add_one hL1
    have c2 := Finset.card_erase_add_one h2'
    have c3 := Finset.card_erase_add_one h3'
    omega
  have hL_sum : L1.card + L2.card + L3.card ≤ 10 := by
    by_contra hgt
    have htwo : ∃ a ∈ ({L1, L2, L3} : Finset (Finset (Fin 13))), ∃ b ∈ ({L1, L2, L3} : Finset (Finset (Fin 13))),
        a ≠ b ∧ a.card = 4 ∧ b.card = 4 := by
      have c1 := hge3 L1 hL1; have c2 := hge3 L2 hL2; have c3 := hge3 L3 hL3
      have d1 := hle4 L1 hL1; have d2 := hle4 L2 hL2; have d3 := hle4 L3 hL3
      by_cases h1 : L1.card = 4 <;> by_cases h2 : L2.card = 4 <;> by_cases h3 : L3.card = 4
      · exact ⟨L1, by simp, L2, by simp, h12, h1, h2⟩
      · exact ⟨L1, by simp, L2, by simp, h12, h1, h2⟩
      · exact ⟨L1, by simp, L3, by simp, h13, h1, h3⟩
      · omega
      · exact ⟨L2, by simp, L3, by simp, h23, h2, h3⟩
      · omega
      · omega
      · omega
    obtain ⟨a, ha, b, hb, hab, ha4, hb4⟩ := htwo
    have haG : a ∈ G := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
    have hbG : b ∈ G := by simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl | rfl <;> assumption
    have h2 : 2 ≤ (G.filter (fun x => x.card = 4)).card :=
      Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨haG, ha4⟩, b, Finset.mem_filter.mpr ⟨hbG, hb4⟩, hab⟩
    omega
  by_cases hstar : ∃ x0 : Fin 13, x0 ∈ L1 ∧ x0 ∈ L2 ∧ x0 ∈ L3
  · obtain ⟨x0, hx1, hx2, hx3⟩ := hstar
    let S0 := S.filter (fun b => x0 ∈ b)
    let S1 := S.filter (fun b => x0 ∉ b)
    have hS_split : S0.card + S1.card = 7 := by
      rw [← hS_card]; exact card_filter_add_not S (fun b => x0 ∈ b)
    have hS0_bound : (L1.card - 1) + (L2.card - 1) + (L3.card - 1) + 2 * S0.card ≤ 12 := by
      let T := insert L1 (insert L2 (insert L3 S0))
      have h3not : L3 ∉ S0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have h2not : L2 ∉ insert L3 S0 := by
        simp only [Finset.mem_insert, S0, S, Finset.mem_filter, Finset.mem_erase]
        rintro (h | ⟨⟨_, h, _⟩, _⟩); exact h23 h; exact h rfl
      have h1not : L1 ∉ insert L2 (insert L3 S0) := by
        simp only [Finset.mem_insert, S0, S, Finset.mem_filter, Finset.mem_erase]
        rintro (h | h | ⟨⟨_, _, h, _⟩, _⟩); exact h12 h; exact h13 h; exact h rfl
      have hT_sub : T ⊆ G := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hL1
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hL2
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hL3
        exact hS_sub (Finset.mem_filter.mp hb).1
      have hT_mem : ∀ b ∈ T, x0 ∈ b := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hx1
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hx2
        rcases Finset.mem_insert.mp hb with rfl | hb; exact hx3
        exact (Finset.mem_filter.mp hb).2
      have hsum := pt_star_sum_le_12 x0 (fun a ha b hb => hlin a (hT_sub ha) b (hT_sub hb)) hT_mem
      rw [Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_insert h3not] at hsum
      have hS0_sum : 2 * S0.card ≤ ∑ b ∈ S0, (b.card - 1) := by
        calc 2 * S0.card = ∑ _b ∈ S0, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ S0, (b.card - 1) := Finset.sum_le_sum fun b hb => by
            have := hge3 b (hS_sub (Finset.mem_filter.mp hb).1); omega
      omega
    have hS1_sub : S1 ⊆ G := fun b hb => hS_sub (Finset.mem_filter.mp hb).1
    have hS1_le : ∀ {A C : Finset (Fin 13)}, A ∈ G → C ∈ G → A ≠ C → x0 ∈ A → x0 ∈ C →
        (∀ b ∈ S1, (b ∩ A).Nonempty) → (∀ b ∈ S1, (b ∩ C).Nonempty) →
        S1.card ≤ (A.card - 1) * (C.card - 1) := by
      intro A C hA hC hAC hxA hxC hmA hmC
      have hAC_inter : ∀ y, y ∈ A → y ∈ C → y = x0 := fun y hyA hyC => by
        by_contra hne
        have h2 := Finset.one_lt_card.mpr ⟨x0, Finset.mem_inter.mpr ⟨hxA, hxC⟩,
          y, Finset.mem_inter.mpr ⟨hyA, hyC⟩, Ne.symm hne⟩
        have := hlin A hA C hC hAC; omega
      have hle := avoid_pt_card_le_prod (S := S1) (L1 := A) (L2 := C) x0
        (fun a ha b hb => hlin a (hS1_sub ha) b (hS1_sub hb))
        hAC_inter (fun b hb => (Finset.mem_filter.mp hb).2) hmA hmC
      rwa [Finset.card_erase_of_mem hxA, Finset.card_erase_of_mem hxC] at hle
    have hS1_m1 : ∀ b ∈ S1, (b ∩ L1).Nonempty := fun b hb =>
      hu1 b (hS1_sub hb) (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).2).1
    have hS1_m2 : ∀ b ∈ S1, (b ∩ L2).Nonempty := fun b hb =>
      hu2 b (hS1_sub hb) (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).1
    have hS1_m3 : ∀ b ∈ S1, (b ∩ L3).Nonempty := fun b hb =>
      hu3 b (hS1_sub hb) (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
    have hS1_le4 : S1.card ≤ 4 := by
      have c1 := hge3 L1 hL1; have c2 := hge3 L2 hL2; have c3 := hge3 L3 hL3
      by_cases h1 : L1.card = 3
      · by_cases h2 : L2.card = 3
        · have := hS1_le hL1 hL2 h12 hx1 hx2 hS1_m1 hS1_m2; rw [h1, h2] at this; exact this
        · have h3 : L3.card = 3 := by omega
          have := hS1_le hL1 hL3 h13 hx1 hx3 hS1_m1 hS1_m3; rw [h1, h3] at this; exact this
      · have h2 : L2.card = 3 := by omega
        have h3 : L3.card = 3 := by omega
        have := hS1_le hL2 hL3 h23 hx2 hx3 hS1_m2 hS1_m3; rw [h2, h3] at this; exact this
    have hL1c : L1.card = 3 := by have := hge3 L1 hL1; have := hge3 L2 hL2; have := hge3 L3 hL3; omega
    have hL2c : L2.card = 3 := by have := hge3 L1 hL1; have := hge3 L2 hL2; have := hge3 L3 hL3; omega
    have hL3c : L3.card = 3 := by have := hge3 L1 hL1; have := hge3 L2 hL2; have := hge3 L3 hL3; omega
    have hS1_eq4 : S1.card = 4 := by omega
    have hdisj_er : ∀ {A C : Finset (Fin 13)}, A ∈ G → C ∈ G → A ≠ C → x0 ∈ A → x0 ∈ C →
        Disjoint (A.erase x0) (C.erase x0) := by
      intro A C hA hC hAC hxA hxC
      rw [Finset.disjoint_left]; intro y hyA hyC
      have h2 := Finset.one_lt_card.mpr ⟨x0, Finset.mem_inter.mpr ⟨hxA, hxC⟩,
        y, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hyA, Finset.mem_of_mem_erase hyC⟩,
        (Finset.mem_erase.mp hyA).1.symm⟩
      have := hlin A hA C hC hAC; omega
    have hS1_clq := star3_S1_clique x0 hL1c hL2c hL3c hx1 hx2 hx3
      (fun a ha b hb => hlin a (hS1_sub ha) b (hS1_sub hb))
      (hdisj_er hL1 hL2 h12 hx1 hx2) (hdisj_er hL1 hL3 h13 hx1 hx3) (hdisj_er hL2 hL3 h23 hx2 hx3)
      (fun b hb => (Finset.mem_filter.mp hb).2) hS1_m1 hS1_m2 hS1_m3 (by omega)
    let F := insert L1 (insert L2 (insert L3 S1))
    have h3not : L3 ∉ S1 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have h2not : L2 ∉ insert L3 S1 := by
      simp only [Finset.mem_insert, S1, S, Finset.mem_filter, Finset.mem_erase]
      rintro (h | ⟨⟨_, h, _⟩, _⟩); exact h23 h; exact h rfl
    have h1not : L1 ∉ insert L2 (insert L3 S1) := by
      simp only [Finset.mem_insert, S1, S, Finset.mem_filter, Finset.mem_erase]
      rintro (h | h | ⟨⟨_, _, h, _⟩, _⟩); exact h12 h; exact h13 h; exact h rfl
    have hF_sub : F ⊆ G := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb; exact hL1
      rcases Finset.mem_insert.mp hb with rfl | hb; exact hL2
      rcases Finset.mem_insert.mp hb with rfl | hb; exact hL3
      exact hS1_sub hb
    refine ⟨F, hF_sub, ?_, ?_⟩
    · dsimp only [F]
      rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not,
          Finset.card_insert_of_notMem h3not, hS1_eq4]
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact by rw [Finset.inter_comm]; exact hu1 b (hF_sub hb) hab.symm
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact by rw [Finset.inter_comm]; exact hu2 b (hF_sub hb) hab.symm
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact by rw [Finset.inter_comm]; exact hu3 b (hF_sub hb) hab.symm
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hu1 a (hF_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))) hab
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hu2 a (hF_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))) hab
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hu3 a (hF_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))) hab
      exact hS1_clq a ha b hb hab
  · exfalso
    push Not at hstar
    obtain ⟨p12, hp12⟩ := hu1 L2 hL2 h12.symm
    obtain ⟨p23, hp23⟩ := hu2 L3 hL3 h23.symm
    obtain ⟨p31, hp31⟩ := hu3 L1 hL1 h13
    obtain ⟨hp12_2, hp12_1⟩ := Finset.mem_inter.mp hp12
    obtain ⟨hp23_3, hp23_2⟩ := Finset.mem_inter.mp hp23
    obtain ⟨hp31_1, hp31_3⟩ := Finset.mem_inter.mp hp31
    have hp12_n3 : p12 ∉ L3 := hstar p12 hp12_1 hp12_2
    have hp23_n1 : p23 ∉ L1 := fun h => hstar p23 h hp23_2 hp23_3
    have hp31_n2 : p31 ∉ L2 := fun h => hstar p31 hp31_1 h hp31_3
    have h_p12_p23 : p12 ≠ p23 := fun h => hp12_n3 (h ▸ hp23_3)
    have h_p12_p31 : p12 ≠ p31 := fun h => hp12_n3 (h ▸ hp31_3)
    have h_p23_p31 : p23 ≠ p31 := fun h => hp23_n1 (h ▸ hp31_1)
    let S12 := S.filter (fun b => p12 ∈ b)
    let S23 := S.filter (fun b => p23 ∈ b)
    let S31 := S.filter (fun b => p31 ∈ b)
    let S0 := S.filter (fun b => p12 ∉ b ∧ p23 ∉ b ∧ p31 ∉ b)
    have hcov_S : S ⊆ S12 ∪ S23 ∪ S31 ∪ S0 := by
      intro b hb
      by_cases h1 : p12 ∈ b; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1⟩)))
      by_cases h2 : p23 ∈ b; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h2⟩)))
      by_cases h3 : p31 ∈ b; · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h3⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h1, h2, h3⟩)
    have hbound_corner : ∀ {A C D : Finset (Fin 13)} {p q r : Fin 13},
        A ∈ G → C ∈ G → D ∈ G →
        p ∈ A → p ∈ C → p ∉ D → q ∈ C → q ∈ D → r ∈ D → r ∈ A → q ≠ r →
        (∀ b ∈ S, b ≠ A ∧ b ≠ C ∧ (b ∩ D).Nonempty) →
        (S.filter (fun b => p ∈ b)).card ≤ D.card - 2 := by
      intro A C D p q r hA hC _ hpA hpC hpD hqC hqD hrD hrA hqr hSprop
      let Sp := S.filter (fun b => p ∈ b)
      have hex : ∀ b ∈ Sp, ∃ y ∈ (D.erase q).erase r, y ∈ b := by
        intro b hb
        obtain ⟨hbS, hpb⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbA, hbC, y, hy⟩ := hSprop b hbS
        obtain ⟨hyb, hyD⟩ := Finset.mem_inter.mp hy
        have hyq : y ≠ q := fun h => by
          have h2 := Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpb, hpC⟩,
            q, Finset.mem_inter.mpr ⟨h ▸ hyb, hqC⟩, fun he => hpD (he ▸ hqD)⟩
          have := hlin b (hS_sub hbS) C hC hbC; omega
        have hyr : y ≠ r := fun h => by
          have h2 := Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpb, hpA⟩,
            r, Finset.mem_inter.mpr ⟨h ▸ hyb, hrA⟩, fun he => hpD (he ▸ hrD)⟩
          have := hlin b (hS_sub hbS) A hA hbA; omega
        exact ⟨y, Finset.mem_erase.mpr ⟨hyr, Finset.mem_erase.mpr ⟨hyq, hyD⟩⟩, hyb⟩
      choose! f hf using hex
      have hinj : Set.InjOn f Sp := by
        intro a ha b hb heq
        by_contra hab
        obtain ⟨hfaD, hfa⟩ := hf a ha
        obtain ⟨_, hfb⟩ := hf b hb
        rw [← heq] at hfb
        have hfp : f a ≠ p := fun h => hpD (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hfaD))
        have h2 := Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
          f a, Finset.mem_inter.mpr ⟨hfa, hfb⟩, hfp.symm⟩
        have := hlin a (hS_sub (Finset.mem_filter.mp ha).1) b (hS_sub (Finset.mem_filter.mp hb).1) hab; omega
      have hsub : Sp.image f ⊆ (D.erase q).erase r := fun y hy => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy; exact (hf b hb).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj] at hc
      have hr_in : r ∈ D.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hrD⟩
      rw [Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem hqD] at hc
      exact hc
    have hS12_le : S12.card ≤ L3.card - 2 :=
      hbound_corner hL1 hL2 hL3 hp12_1 hp12_2 hp12_n3 hp23_2 hp23_3 hp31_3 hp31_1 h_p23_p31 (fun b hb =>
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
         hu3 b (hS_sub hb) (Finset.mem_erase.mp hb).1⟩)
    have hS23_le : S23.card ≤ L1.card - 2 :=
      hbound_corner hL2 hL3 hL1 hp23_2 hp23_3 hp23_n1 hp31_3 hp31_1 hp12_1 hp12_2 h_p12_p31.symm (fun b hb =>
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
         (Finset.mem_erase.mp hb).1,
         hu1 b (hS_sub hb) (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1⟩)
    have hS31_le : S31.card ≤ L2.card - 2 :=
      hbound_corner hL3 hL1 hL2 hp31_3 hp31_1 hp31_n2 hp12_1 hp12_2 hp23_2 hp23_3 h_p12_p23 (fun b hb =>
        ⟨(Finset.mem_erase.mp hb).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1,
         hu2 b (hS_sub hb) (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1⟩)
    have hS0_le1 : S0.card ≤ 1 := by
      have hpair_le1 : ∀ {A C : Finset (Fin 13)} {p q r : Fin 13},
          A ∈ G → C ∈ G → A ≠ C → A.card = 3 → C.card = 3 →
          p ∈ A → p ∈ C → q ∈ A → q ∉ C → r ∈ C → r ∉ A →
          (∀ b ∈ S0, (b ∩ A).Nonempty ∧ (b ∩ C).Nonempty ∧ p ∉ b ∧ q ∉ b ∧ r ∉ b) →
          S0.card ≤ 1 := by
        intro A C p q r hA hC hAC hAc hCc hpA hpC hqA hqC hrC hrA hprop
        have hpq : p ≠ q := fun h => hqC (h ▸ hpC)
        have hpr : p ≠ r := fun h => hrA (h ▸ hpA)
        have hA1 : ((A.erase p).erase q).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqA⟩), Finset.card_erase_of_mem hpA, hAc]
        have hC1 : ((C.erase p).erase r).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpr.symm, hrC⟩), Finset.card_erase_of_mem hpC, hCc]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA1
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hC1
        have huA : u ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hu ▸ Finset.mem_singleton_self u))
        have hvC : v ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hv ▸ Finset.mem_singleton_self v))
        have hup : u ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu ▸ Finset.mem_singleton_self u))).1
        have huv : u ≠ v := fun h => by
          have h2 := Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpA, hpC⟩,
            u, Finset.mem_inter.mpr ⟨huA, h ▸ hvC⟩, hup.symm⟩
          have := hlin A hA C hC hAC; omega
        have hall_uv : ∀ b ∈ S0, u ∈ b ∧ v ∈ b := by
          intro b hb
          obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hpb, hqb, hrb⟩ := hprop b hb
          obtain ⟨hxb, hxA⟩ := Finset.mem_inter.mp hx
          obtain ⟨hyb, hyC⟩ := Finset.mem_inter.mp hy
          have hxu : x = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_erase.mpr
            ⟨fun h => hqb (h ▸ hxb), Finset.mem_erase.mpr ⟨fun h => hpb (h ▸ hxb), hxA⟩⟩)
          have hyv : y = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_erase.mpr
            ⟨fun h => hrb (h ▸ hyb), Finset.mem_erase.mpr ⟨fun h => hpb (h ▸ hyb), hyC⟩⟩)
          exact ⟨hxu ▸ hxb, hyv ▸ hyb⟩
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        have h2 := Finset.one_lt_card.mpr ⟨u, Finset.mem_inter.mpr ⟨(hall_uv a ha).1, (hall_uv b hb).1⟩,
          v, Finset.mem_inter.mpr ⟨(hall_uv a ha).2, (hall_uv b hb).2⟩, huv⟩
        have := hlin a (hS_sub (Finset.mem_filter.mp ha).1) b (hS_sub (Finset.mem_filter.mp hb).1) hab; omega
      have c1 := hge3 L1 hL1; have c2 := hge3 L2 hL2; have c3 := hge3 L3 hL3
      have hm1 : ∀ b ∈ S0, (b ∩ L1).Nonempty := fun b hb =>
        hu1 b (hS_sub (Finset.mem_filter.mp hb).1)
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).2).1
      have hm2 : ∀ b ∈ S0, (b ∩ L2).Nonempty := fun b hb =>
        hu2 b (hS_sub (Finset.mem_filter.mp hb).1)
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).1
      have hm3 : ∀ b ∈ S0, (b ∩ L3).Nonempty := fun b hb =>
        hu3 b (hS_sub (Finset.mem_filter.mp hb).1)
          (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
      by_cases h1 : L1.card = 3
      · by_cases h2 : L2.card = 3
        · exact hpair_le1 hL1 hL2 h12 h1 h2 hp12_1 hp12_2 hp31_1 hp31_n2 hp23_2 hp23_n1
            (fun b hb => ⟨hm1 b hb, hm2 b hb, (Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).2.2.2, (Finset.mem_filter.mp hb).2.2.1⟩)
        · have h3 : L3.card = 3 := by omega
          exact hpair_le1 hL1 hL3 h13 h1 h3 hp31_1 hp31_3 hp12_1 hp12_n3 hp23_3 hp23_n1
            (fun b hb => ⟨hm1 b hb, hm3 b hb, (Finset.mem_filter.mp hb).2.2.2, (Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).2.2.1⟩)
      · have h2 : L2.card = 3 := by omega
        have h3 : L3.card = 3 := by omega
        exact hpair_le1 hL2 hL3 h23 h2 h3 hp23_2 hp23_3 hp12_2 hp12_n3 hp31_3 hp31_n2
          (fun b hb => ⟨hm2 b hb, hm3 b hb, (Finset.mem_filter.mp hb).2.2.1, (Finset.mem_filter.mp hb).2.1, (Finset.mem_filter.mp hb).2.2.2⟩)
    have hcard_le : S.card ≤ S12.card + S23.card + S31.card + S0.card := by
      have h1 := Finset.card_le_card hcov_S
      have h2 := Finset.card_union_le (S12 ∪ S23 ∪ S31) S0
      have h3 := Finset.card_union_le (S12 ∪ S23) S31
      have h4 := Finset.card_union_le S12 S23
      omega
    have c1 := hge3 L1 hL1; have c2 := hge3 L2 hL2; have c3 := hge3 L3 hL3
    omega

/-- Helper for Lemma L3: a 3-critical 5-vertex graph in the intersection relation is triangle-free and 2-regular. -/
private lemma crit3_five_tri_free_2reg {K0 : Finset (Finset (Fin 13))}
    (h5 : K0.card = 5)
    (hbad2 : ¬ Colorable disjAdj K0 2)
    (hcrit2 : ∀ v ∈ K0, Colorable disjAdj (K0.erase v) 2) :
    (∀ a ∈ K0, ∀ b ∈ K0, ∀ c ∈ K0, a ≠ b → a ≠ c → b ≠ c →
      (a ∩ b).Nonempty → (a ∩ c).Nonempty → ¬ (b ∩ c).Nonempty) ∧
    (∀ v ∈ K0, ((K0.erase v).filter fun u => (v ∩ u).Nonempty).card = 2) := by
  have htf : ∀ a ∈ K0, ∀ b ∈ K0, ∀ c ∈ K0, a ≠ b → a ≠ c → b ≠ c →
      (a ∩ b).Nonempty → (a ∩ c).Nonempty → ¬ (b ∩ c).Nonempty := by
    intro a ha b hb c hc hab hac hbc mab mac mbc
    have hex : ∃ v ∈ K0, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
      have h3 : ({a, b, c} : Finset (Finset (Fin 13))).card ≤ 3 := by
        calc ({a, b, c} : Finset _).card ≤ ({b, c} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _ |>.trans (by simp)) 1
      have hsub : ({a, b, c} : Finset (Finset (Fin 13))) ⊆ K0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hsdiff : 0 < (K0 \ {a, b, c}).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hsdiff
      obtain ⟨hvK, hvnot⟩ := Finset.mem_sdiff.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnot
      exact ⟨v, hvK, hvnot.1, hvnot.2.1, hvnot.2.2⟩
    obtain ⟨v, hvK, hva, hvb, hvc⟩ := hex
    obtain ⟨col, hlt, hcol⟩ := hcrit2 v hvK
    have ha' : a ∈ K0.erase v := Finset.mem_erase.mpr ⟨hva.symm, ha⟩
    have hb' : b ∈ K0.erase v := Finset.mem_erase.mpr ⟨hvb.symm, hb⟩
    have hc' : c ∈ K0.erase v := Finset.mem_erase.mpr ⟨hvc.symm, hc⟩
    have h1 := hlt a ha'; have h2 := hlt b hb'; have h3 := hlt c hc'
    have hne1 := hcol a ha' b hb' hab ((not_disjAdj_iff _ _).mpr mab)
    have hne2 := hcol a ha' c hc' hac ((not_disjAdj_iff _ _).mpr mac)
    have hne3 := hcol b hb' c hc' hbc ((not_disjAdj_iff _ _).mpr mbc)
    omega
  refine ⟨htf, fun v hv => ?_⟩
  let Nv := (K0.erase v).filter fun u => (v ∩ u).Nonempty
  have hge2 : 2 ≤ Nv.card := by
    by_contra hlt
    obtain ⟨col, hltc, hcol⟩ := hcrit2 v hv
    by_cases h0 : Nv.card = 0
    · apply hbad2
      refine ⟨fun x => if x = v then 0 else col x, fun x hx => ?_, fun x hx y hy hxy hna heq => ?_⟩
      · dsimp only
        by_cases hxv : x = v
        · simp [hxv]
        · rw [if_neg hxv]; exact hltc x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      · dsimp only at heq
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact hxy (hxv.trans hyv.symm)
        · subst hxv
          have hyN : y ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, (not_disjAdj_iff _ _).mp hna⟩
          have := Finset.card_pos.mpr ⟨y, hyN⟩; omega
        · subst hyv
          have hxN : x ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, by rw [Finset.inter_comm]; exact (not_disjAdj_iff _ _).mp hna⟩
          have := Finset.card_pos.mpr ⟨x, hxN⟩; omega
        · rw [if_neg hxv, if_neg hyv] at heq
          exact hcol x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy hna heq
    · have h1 : Nv.card = 1 := by omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hwN : w ∈ Nv := hw ▸ Finset.mem_singleton_self w
      have hwK : w ∈ K0.erase v := (Finset.mem_filter.mp hwN).1
      let cv : ℕ := 1 - col w
      apply hbad2
      refine ⟨fun x => if x = v then cv else col x, fun x hx => ?_, fun x hx y hy hxy hna heq => ?_⟩
      · dsimp only
        by_cases hxv : x = v
        · rw [if_pos hxv]; dsimp only [cv]; omega
        · rw [if_neg hxv]; exact hltc x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      · dsimp only at heq
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact hxy (hxv.trans hyv.symm)
        · subst hxv
          have hyw : y = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, (not_disjAdj_iff _ _).mp hna⟩)
          rw [if_pos rfl, if_neg hyv, hyw] at heq
          have := hltc w hwK; dsimp only [cv] at heq; omega
        · subst hyv
          have hxw : x = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, by rw [Finset.inter_comm]; exact (not_disjAdj_iff _ _).mp hna⟩)
          rw [if_neg hxv, if_pos rfl, hxw] at heq
          have := hltc w hwK; dsimp only [cv] at heq; omega
        · rw [if_neg hxv, if_neg hyv] at heq
          exact hcol x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy hna heq
  have hle2 : Nv.card ≤ 2 := by
    by_contra hgt
    apply hbad2
    refine ⟨fun x => if x ∈ Nv then 0 else 1, fun x _ => by dsimp only; split_ifs <;> omega, ?_⟩
    intro x hx y hy hxy hna heq
    dsimp only at heq
    have hmeet : (x ∩ y).Nonempty := (not_disjAdj_iff _ _).mp hna
    by_cases hxN : x ∈ Nv <;> by_cases hyN : y ∈ Nv
    · exact htf v hv x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hxN).1)
        y (Finset.mem_of_mem_erase (Finset.mem_filter.mp hyN).1)
        (Finset.mem_erase.mp (Finset.mem_filter.mp hxN).1).1.symm
        (Finset.mem_erase.mp (Finset.mem_filter.mp hyN).1).1.symm hxy
        (Finset.mem_filter.mp hxN).2 (Finset.mem_filter.mp hyN).2 hmeet
    · rw [if_pos hxN, if_neg hyN] at heq; omega
    · rw [if_neg hxN, if_pos hyN] at heq; omega
    · have hv_notN : v ∉ Nv := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hNv_sub : Nv ⊆ K0 := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
      have hdiff_le : (K0 \ Nv).card ≤ 2 := by
        have := Finset.card_sdiff_add_card_eq_card hNv_sub; omega
      have hxD : x ∈ K0 \ Nv := Finset.mem_sdiff.mpr ⟨hx, hxN⟩
      have hyD : y ∈ K0 \ Nv := Finset.mem_sdiff.mpr ⟨hy, hyN⟩
      have hvD : v ∈ K0 \ Nv := Finset.mem_sdiff.mpr ⟨hv, hv_notN⟩
      have hor : x = v ∨ y = v := by
        by_contra h
        push Not at h
        have h3 : ({x, y, v} : Finset (Finset (Fin 13))) ⊆ K0 \ Nv := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({x, y, v} : Finset (Finset (Fin 13))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, h.1]), Finset.card_pair h.2]
        have := Finset.card_le_card h3; omega
      rcases hor with rfl | rfl
      · exact hyN (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hmeet⟩)
      · exact hxN (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, by rwa [Finset.inter_comm]⟩)
  dsimp only [Nv] at hge2 hle2
  omega

/-- Lemma L3: For a 3-critical 5-block C5 core `K0` and a family `T` of external 3-blocks
each meeting all 5 blocks of `K0`:
(a) `T.card ≤ 5`, and
(b) if `T` is pairwise intersecting, then `T.card ≤ 2`. -/
private lemma c5_triple_bounds {K0 T : Finset (Finset (Fin 13))}
    (h5 : K0.card = 5)
    (hbad2 : ¬ Colorable disjAdj K0 2)
    (hcrit2 : ∀ v ∈ K0, Colorable disjAdj (K0.erase v) 2)
    (hdisj : Disjoint T K0)
    (hT3 : ∀ b ∈ T, b.card = 3)
    (hlin : ∀ a ∈ T ∪ K0, ∀ b ∈ T ∪ K0, a ≠ b → (a ∩ b).card ≤ 1)
    (hmeet : ∀ b ∈ T, ∀ c ∈ K0, (b ∩ c).Nonempty) :
    T.card ≤ 5 ∧
    ((∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty) → T.card ≤ 2) := by
  obtain ⟨htf, h2reg⟩ := crit3_five_tri_free_2reg h5 hbad2 hcrit2
  let degK (p : Fin 13) : ℕ := (K0.filter (fun c => p ∈ c)).card
  have hdeg_le2 : ∀ p : Fin 13, degK p ≤ 2 := by
    intro p
    by_contra hgt
    have hgt' : 2 < (K0.filter (fun c => p ∈ c)).card := by dsimp only [degK] at hgt; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (K0.filter (fun c => p ∈ c)).card)
    have her : 0 < (((K0.filter (fun c => p ∈ c)).erase a).erase b).card := by
      have c1 := Finset.card_erase_add_one ha
      have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp her
    obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
    obtain ⟨hca, hcF⟩ := Finset.mem_erase.mp hc'
    obtain ⟨haK, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbK, hpb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcK, hpc⟩ := Finset.mem_filter.mp hcF
    exact htf a haK b hbK c hcK hab hca.symm hcb.symm
      ⟨p, Finset.mem_inter.mpr ⟨hpa, hpb⟩⟩
      ⟨p, Finset.mem_inter.mpr ⟨hpa, hpc⟩⟩
      ⟨p, Finset.mem_inter.mpr ⟨hpb, hpc⟩⟩
  let P : Finset (Fin 13) := Finset.univ.filter (fun p => degK p = 2)
  have hcP_card : ∀ c ∈ K0, (c ∩ P).card = 2 := by
    intro c hc
    let Nc := (K0.erase c).filter fun u => (c ∩ u).Nonempty
    have hNc2 : Nc.card = 2 := h2reg c hc
    have h1 : ∀ u ∈ Nc, ∃ p ∈ c ∩ P, p ∈ u := by
      intro u hu
      obtain ⟨hu_er, p, hp⟩ := Finset.mem_filter.mp hu
      obtain ⟨huc, huK⟩ := Finset.mem_erase.mp hu_er
      obtain ⟨hpc, hpu⟩ := Finset.mem_inter.mp hp
      have hge2 : 2 ≤ degK p := Finset.one_lt_card.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hc, hpc⟩, u, Finset.mem_filter.mpr ⟨huK, hpu⟩, huc.symm⟩
      have heq2 : degK p = 2 := le_antisymm (hdeg_le2 p) hge2
      exact ⟨p, Finset.mem_inter.mpr ⟨hpc, Finset.mem_filter.mpr ⟨Finset.mem_univ p, heq2⟩⟩, hpu⟩
    have h2 : ∀ p ∈ c ∩ P, ∃ u ∈ Nc, p ∈ u := by
      intro p hp
      obtain ⟨hpc, hpP⟩ := Finset.mem_inter.mp hp
      have hdeg2 : (K0.filter (fun d => p ∈ d)).card = 2 := (Finset.mem_filter.mp hpP).2
      have hcp : c ∈ K0.filter (fun d => p ∈ d) := Finset.mem_filter.mpr ⟨hc, hpc⟩
      have her : 0 < ((K0.filter (fun d => p ∈ d)).erase c).card := by
        have := Finset.card_erase_add_one hcp; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp her
      obtain ⟨huc, huF⟩ := Finset.mem_erase.mp hu
      obtain ⟨huK, hpu⟩ := Finset.mem_filter.mp huF
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huc, huK⟩, ⟨p, Finset.mem_inter.mpr ⟨hpc, hpu⟩⟩⟩, hpu⟩
    choose! f hf using h1
    choose! g hg using h2
    have hfinj : Set.InjOn f (Nc : Set (Finset (Fin 13))) := by
      intro u1 hu1 u2 hu2 heq
      by_contra hne
      obtain ⟨hf1P, hfu1⟩ := hf u1 hu1
      obtain ⟨_, hfu2⟩ := hf u2 hu2
      rw [← heq] at hfu2
      have hfc : f u1 ∈ c := (Finset.mem_inter.mp hf1P).1
      have hge3 : 3 ≤ degK (f u1) := by
        have hsub : ({c, u1, u2} : Finset (Finset (Fin 13))) ⊆ K0.filter (fun d => f u1 ∈ d) := by
          intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hc, hfc⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hu1).1, hfu1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hu2).1, hfu2⟩
        have hcu1 : c ≠ u1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hu1).1).1.symm
        have hcu2 : c ≠ u2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hu2).1).1.symm
        have hc3 : ({c, u1, u2} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hcu1, hcu2]), Finset.card_pair hne]
        exact hc3 ▸ Finset.card_le_card hsub
      have := hdeg_le2 (f u1); omega
    have hginj : Set.InjOn g ((c ∩ P : Finset (Fin 13)) : Set (Fin 13)) := by
      intro p1 hp1 p2 hp2 heq
      by_contra hne
      have hp1' : p1 ∈ c ∩ P := hp1
      have hp2' : p2 ∈ c ∩ P := hp2
      obtain ⟨hg1N, hgp1⟩ := hg p1 hp1'
      obtain ⟨_, hgp2⟩ := hg p2 hp2'
      rw [← heq] at hgp2
      have h2' := Finset.one_lt_card.mpr
        ⟨p1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1').1, hgp1⟩,
         p2, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp2').1, hgp2⟩, hne⟩
      have := hlin c (Finset.mem_union_right _ hc) (g p1)
        (Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg1N).1))
        (Finset.mem_erase.mp (Finset.mem_filter.mp hg1N).1).1.symm
      omega
    have hle1 : Nc.card ≤ (c ∩ P).card := by
      rw [← Finset.card_image_of_injOn hfinj]
      exact Finset.card_le_card fun p hp => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; exact (hf u hu).1
    have hle2 : (c ∩ P).card ≤ Nc.card := by
      rw [← Finset.card_image_of_injOn hginj]
      exact Finset.card_le_card fun u hu => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu; exact (hg p hp).1
    omega
  have hP_card : P.card = 5 := by
    have h1 : ∑ p ∈ P, degK p = 2 * P.card := by
      rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ p ∈ P, degK p = ∑ c ∈ K0, (c ∩ P).card := by
      simp only [degK, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt : c ∩ P = P.filter (fun p => p ∈ c) := by ext p; simp [and_comm]
      rw [hfilt, Finset.card_filter]
    have h3 : ∑ c ∈ K0, (c ∩ P).card = 10 := by
      rw [Finset.sum_congr rfl hcP_card, Finset.sum_const, h5]; rfl
    omega
  have hb_sum_deg : ∀ b ∈ T, ∑ p ∈ b, degK p = 5 := by
    intro b hb
    have h1 : ∑ p ∈ b, degK p = ∑ c ∈ K0, (b ∩ c).card := by
      simp only [degK, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt : b ∩ c = b.filter (fun p => p ∈ c) := by ext p; simp
      rw [hfilt, Finset.card_filter]
    have h2 : ∀ c ∈ K0, (b ∩ c).card = 1 := fun c hc => by
      have hpos : 1 ≤ (b ∩ c).card := Finset.card_pos.mpr (hmeet b hb c hc)
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj hb (h ▸ hc)
      have hle := hlin b (Finset.mem_union_left _ hb) c (Finset.mem_union_right _ hc) hbc
      omega
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, h5]; rfl
  have hbP_card : ∀ b ∈ T, (b ∩ P).card = 2 ∧ ∃ q ∈ b, q ∉ P ∧ degK q = 1 := by
    intro b hb
    have hsum := hb_sum_deg b hb
    have hsplit : ∑ p ∈ b.filter (fun p => p ∈ P), degK p + ∑ p ∈ b.filter (fun p => p ∉ P), degK p = 5 := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact hsum
    have h1 : ∑ p ∈ b.filter (fun p => p ∈ P), degK p = 2 * (b ∩ P).card := by
      have heq : b.filter (fun p => p ∈ P) = b ∩ P := by ext p; simp
      rw [heq, Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ p ∈ b.filter (fun p => p ∉ P), degK p ≤ (b.filter (fun p => p ∉ P)).card := by
      calc ∑ p ∈ b.filter (fun p => p ∉ P), degK p
          ≤ ∑ _p ∈ b.filter (fun p => p ∉ P), (1 : ℕ) := Finset.sum_le_sum fun p hp => by
            have hnotP := (Finset.mem_filter.mp hp).2
            have hne2 : degK p ≠ 2 := fun h => hnotP (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
            have hle2 := hdeg_le2 p; omega
        _ = (b.filter (fun p => p ∉ P)).card := by simp
    have hcs : (b ∩ P).card + (b.filter (fun p => p ∉ P)).card = 3 := by
      have heq : b.filter (fun p => p ∈ P) = b ∩ P := by ext p; simp
      rw [← heq, card_filter_add_not b (fun p => p ∈ P), hT3 b hb]
    have hc2 : (b ∩ P).card = 2 := by omega
    have hrem1 : (b.filter (fun p => p ∉ P)).card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hrem1
    have hq_in : q ∈ b.filter (fun p => p ∉ P) := hq ▸ Finset.mem_singleton_self q
    have hq_deg : degK q = 1 := by
      rw [hq, Finset.sum_singleton] at hsplit; omega
    exact ⟨hc2, q, (Finset.mem_filter.mp hq_in).1, (Finset.mem_filter.mp hq_in).2, hq_deg⟩
  let PairSet : Finset (Finset (Fin 13)) := P.powersetCard 2
  have hPair_card : PairSet.card = 10 := by
    dsimp only [PairSet]
    rw [Finset.card_powersetCard, hP_card]; decide
  let Kpairs := K0.image (fun c => c ∩ P)
  let Tpairs := T.image (fun b => b ∩ P)
  have hK_inj : Set.InjOn (fun c => c ∩ P) K0 := by
    intro c1 hc1 c2 hc2 heq
    dsimp only at heq
    by_contra hne
    have hsub : c1 ∩ P ⊆ c1 ∩ c2 := fun p hp =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp (heq ▸ hp)).1⟩
    have := Finset.card_le_card hsub
    rw [hcP_card c1 hc1] at this
    have := hlin c1 (Finset.mem_union_right _ hc1) c2 (Finset.mem_union_right _ hc2) hne; omega
  have hT_inj : Set.InjOn (fun b => b ∩ P) T := by
    intro b1 hb1 b2 hb2 heq
    dsimp only at heq
    by_contra hne
    have hsub : b1 ∩ P ⊆ b1 ∩ b2 := fun p hp =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp (heq ▸ hp)).1⟩
    have := Finset.card_le_card hsub
    rw [(hbP_card b1 hb1).1] at this
    have := hlin b1 (Finset.mem_union_left _ hb1) b2 (Finset.mem_union_left _ hb2) hne; omega
  have hKT_disj : Disjoint Kpairs Tpairs := by
    rw [Finset.disjoint_left]
    intro s hsK hsT
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hsK
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hsT
    have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj hb (h ▸ hc)
    have hsub : b ∩ P ⊆ b ∩ c := fun p hp =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp (heq ▸ hp)).1⟩
    have := Finset.card_le_card hsub
    rw [(hbP_card b hb).1] at this
    have := hlin b (Finset.mem_union_left _ hb) c (Finset.mem_union_right _ hc) hbc; omega
  have hKT_sub : Kpairs ∪ Tpairs ⊆ PairSet := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcP_card c hc⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (hbP_card b hb).1⟩
  have hT_le5 : T.card ≤ 5 := by
    have hle := Finset.card_le_card hKT_sub
    rw [Finset.card_union_of_disjoint hKT_disj, Finset.card_image_of_injOn hK_inj,
        Finset.card_image_of_injOn hT_inj, h5, hPair_card] at hle
    omega
  refine ⟨hT_le5, fun hTclq => ?_⟩
  have hT_inter_P : ∀ b1 ∈ T, ∀ b2 ∈ T, b1 ≠ b2 → ((b1 ∩ P) ∩ (b2 ∩ P)).Nonempty := by
    intro b1 hb1 b2 hb2 hne
    obtain ⟨x, hx⟩ := hTclq b1 hb1 b2 hb2 hne
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    by_cases hxP : x ∈ P
    · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hxP⟩, Finset.mem_inter.mpr ⟨hx2, hxP⟩⟩⟩
    · exfalso
      obtain ⟨_, q1, hq1b, hq1nP, hq1d⟩ := hbP_card b1 hb1
      have hxq1 : x = q1 := by
        have h1 : (b1.filter (fun p => p ∉ P)).card = 1 := by
          have heq : b1.filter (fun p => p ∈ P) = b1 ∩ P := by ext p; simp
          have hcs := card_filter_add_not b1 (fun p => p ∈ P)
          rw [heq, (hbP_card b1 hb1).1, hT3 b1 hb1] at hcs; omega
        exact Finset.card_le_one.mp (le_of_eq h1) x (Finset.mem_filter.mpr ⟨hx1, hxP⟩) q1 (Finset.mem_filter.mpr ⟨hq1b, hq1nP⟩)
      have hxdeg1 : (K0.filter (fun c => x ∈ c)).card = 1 := hxq1 ▸ hq1d
      obtain ⟨c, hcF⟩ := Finset.card_eq_one.mp hxdeg1
      have hc_mem : c ∈ K0.filter (fun d => x ∈ d) := by rw [hcF]; exact Finset.mem_singleton_self c
      have hcK : c ∈ K0 := (Finset.mem_filter.mp hc_mem).1
      have hxc : x ∈ c := (Finset.mem_filter.mp hc_mem).2
      let R := P \ c
      have hR_card : R.card = 3 := by
        dsimp only [R]
        have hsub : c ∩ P ⊆ P := Finset.inter_subset_right
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have heq : P \ (c ∩ P) = P \ c := by ext p; simp
        rw [heq, hcP_card c hcK, hP_card] at h1; omega
      have hb_in_R : ∀ b ∈ T, x ∈ b → b ∩ P ∈ R.powersetCard 2 := by
        intro b hb hxb
        refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, (hbP_card b hb).1⟩
        obtain ⟨hpb, hpP⟩ := Finset.mem_inter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpP, fun hpc => ?_⟩
        have hpx : p ≠ x := fun h => hxP (h ▸ hpP)
        have h2 := Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxb, hxc⟩,
          p, Finset.mem_inter.mpr ⟨hpb, hpc⟩, hpx.symm⟩
        have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj hb (h ▸ hcK)
        have := hlin b (Finset.mem_union_left _ hb) c (Finset.mem_union_right _ hcK) hbc; omega
      let NonNc := (K0.erase c).filter fun u => ¬ (c ∩ u).Nonempty
      have hNonNc_card : NonNc.card = 2 := by
        dsimp only [NonNc]
        have hcs := card_filter_add_not (K0.erase c) (fun u => (c ∩ u).Nonempty)
        have h2r := h2reg c hcK
        have her := Finset.card_erase_add_one hcK
        omega
      have hNonN_sub : NonNc.image (fun u => u ∩ P) ⊆ R.powersetCard 2 := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hu_er, hdisj_cu⟩ := Finset.mem_filter.mp hu
        have huK := Finset.mem_of_mem_erase hu_er
        refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, hcP_card u huK⟩
        obtain ⟨hpu, hpP⟩ := Finset.mem_inter.mp hp
        exact Finset.mem_sdiff.mpr ⟨hpP, fun hpc => hdisj_cu ⟨p, Finset.mem_inter.mpr ⟨hpc, hpu⟩⟩⟩
      have hpair_ne : b1 ∩ P ≠ b2 ∩ P := fun h => hne (hT_inj hb1 hb2 h)
      have hdisj_2 : Disjoint ({b1 ∩ P, b2 ∩ P} : Finset (Finset (Fin 13))) (NonNc.image (fun u => u ∩ P)) := by
        refine Disjoint.mono ?_ ?_ hKT_disj.symm
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.mem_image_of_mem _ hb1
          · exact Finset.mem_image_of_mem _ hb2
        · intro s hs; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
          exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1)
      have hun_sub : ({b1 ∩ P, b2 ∩ P} : Finset (Finset (Fin 13))) ∪ NonNc.image (fun u => u ∩ P) ⊆ R.powersetCard 2 := by
        refine Finset.union_subset ?_ hNonN_sub
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hb_in_R b1 hb1 hx1
        · exact hb_in_R b2 hb2 hx2
      have hc := Finset.card_le_card hun_sub
      rw [Finset.card_union_of_disjoint hdisj_2, Finset.card_pair hpair_ne,
          Finset.card_image_of_injOn (fun u1 hu1 u2 hu2 => hK_inj (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu1).1)
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu2).1)),
          hNonNc_card, Finset.card_powersetCard, hR_card] at hc
      have hc32 : Nat.choose 3 2 = 3 := by decide
      omega
  by_contra hgt2
  obtain ⟨b1, hb1, b2, hb2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hpos3 : 0 < ((T.erase b1).erase b2).card := by
    have c1 := Finset.card_erase_add_one hb1
    have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hb2⟩)
    omega
  obtain ⟨b3, hb3_er⟩ := Finset.card_pos.mp hpos3
  obtain ⟨h32, hb3'⟩ := Finset.mem_erase.mp hb3_er
  obtain ⟨h31, hb3⟩ := Finset.mem_erase.mp hb3'
  have hdegP_T : ∀ p ∈ P, (T.filter (fun b => p ∈ b)).card ≤ 2 := by
    intro p hp
    have hK_p : (K0.filter (fun c => p ∈ c)).card = 2 := (Finset.mem_filter.mp hp).2
    let pPairs := (P.erase p).image (fun q => ({p, q} : Finset (Fin 13)))
    have hpP_card : pPairs.card ≤ 4 := by
      calc pPairs.card ≤ (P.erase p).card := Finset.card_image_le
        _ = 4 := by rw [Finset.card_erase_of_mem hp, hP_card]
    have hpair_eq : ∀ {s : Finset (Fin 13)}, s ⊆ P → s.card = 2 → p ∈ s → s ∈ pPairs := by
      intro s hsP hsc hps
      have h1 : (s.erase p).card = 1 := by rw [Finset.card_erase_of_mem hps, hsc]
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      have hqs : q ∈ s.erase p := hq ▸ Finset.mem_singleton_self q
      refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hqs).1, hsP (Finset.mem_of_mem_erase hqs)⟩, ?_⟩
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl); exact hps; exact Finset.mem_of_mem_erase hqs
      · intro hu
        by_cases hup : u = p
        · exact Or.inl hup
        · exact Or.inr (Finset.mem_singleton.mp (hq ▸ Finset.mem_erase.mpr ⟨hup, hu⟩))
    have hsub1 : (K0.filter (fun c => p ∈ c)).image (fun c => c ∩ P) ⊆ pPairs := fun s hs => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      exact hpair_eq Finset.inter_subset_right (hcP_card c (Finset.mem_filter.mp hc).1)
        (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, hp⟩)
    have hsub2 : (T.filter (fun b => p ∈ b)).image (fun b => b ∩ P) ⊆ pPairs := fun s hs => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hpair_eq Finset.inter_subset_right (hbP_card b (Finset.mem_filter.mp hb).1).1
        (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hp⟩)
    have hd : Disjoint ((K0.filter (fun c => p ∈ c)).image (fun c => c ∩ P))
        ((T.filter (fun b => p ∈ b)).image (fun b => b ∩ P)) :=
      Disjoint.mono
        (Finset.image_subset_image (Finset.filter_subset _ _))
        (Finset.image_subset_image (Finset.filter_subset _ _)) hKT_disj
    have hc := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injOn (fun a ha b hb => hK_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1),
        Finset.card_image_of_injOn (fun a ha b hb => hT_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1),
        hK_p] at hc
    omega
  obtain ⟨x, hx⟩ := hT_inter_P b1 hb1 b2 hb2 h12
  obtain ⟨y, hy⟩ := hT_inter_P b2 hb2 b3 hb3 h32.symm
  obtain ⟨z, hz⟩ := hT_inter_P b3 hb3 b1 hb1 h31
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy2, hy3⟩ := Finset.mem_inter.mp hy
  obtain ⟨hz3, hz1⟩ := Finset.mem_inter.mp hz
  have hxP : x ∈ P := (Finset.mem_inter.mp hx1).2
  have hyP : y ∈ P := (Finset.mem_inter.mp hy2).2
  have hzP : z ∈ P := (Finset.mem_inter.mp hz3).2
  have hxy : x ≠ y := fun h => by
    have h3 : 3 ≤ (T.filter (fun b => x ∈ b)).card := by
      have hsub : ({b1, b2, b3} : Finset (Finset (Fin 13))) ⊆ T.filter (fun b => x ∈ b) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb1, (Finset.mem_inter.mp hx1).1⟩
        · exact Finset.mem_filter.mpr ⟨hb2, (Finset.mem_inter.mp hx2).1⟩
        · exact Finset.mem_filter.mpr ⟨hb3, h ▸ (Finset.mem_inter.mp hy3).1⟩
      have hc3 : ({b1, b2, b3} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
      exact hc3 ▸ Finset.card_le_card hsub
    have := hdegP_T x hxP; omega
  have hxz : x ≠ z := fun h => by
    have h3 : 3 ≤ (T.filter (fun b => x ∈ b)).card := by
      have hsub : ({b1, b2, b3} : Finset (Finset (Fin 13))) ⊆ T.filter (fun b => x ∈ b) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb1, (Finset.mem_inter.mp hx1).1⟩
        · exact Finset.mem_filter.mpr ⟨hb2, (Finset.mem_inter.mp hx2).1⟩
        · exact Finset.mem_filter.mpr ⟨hb3, h ▸ (Finset.mem_inter.mp hz3).1⟩
      have hc3 : ({b1, b2, b3} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
      exact hc3 ▸ Finset.card_le_card hsub
    have := hdegP_T x hxP; omega
  have hyz : y ≠ z := fun h => by
    have h3 : 3 ≤ (T.filter (fun b => y ∈ b)).card := by
      have hsub : ({b1, b2, b3} : Finset (Finset (Fin 13))) ⊆ T.filter (fun b => y ∈ b) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb1, h ▸ (Finset.mem_inter.mp hz1).1⟩
        · exact Finset.mem_filter.mpr ⟨hb2, (Finset.mem_inter.mp hy2).1⟩
        · exact Finset.mem_filter.mpr ⟨hb3, (Finset.mem_inter.mp hy3).1⟩
      have hc3 : ({b1, b2, b3} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
      exact hc3 ▸ Finset.card_le_card hsub
    have := hdegP_T y hyP; omega
  let Kx := K0.filter (fun c => x ∈ c)
  let Ky := K0.filter (fun c => y ∈ c)
  let Kz := K0.filter (fun c => z ∈ c)
  have hKx : Kx.card = 2 := (Finset.mem_filter.mp hxP).2
  have hKy : Ky.card = 2 := (Finset.mem_filter.mp hyP).2
  have hKz : Kz.card = 2 := (Finset.mem_filter.mp hzP).2
  have hd_xy : Disjoint Kx Ky := by
    rw [Finset.disjoint_left]; intro c hcx hcy
    have hcK := (Finset.mem_filter.mp hcx).1
    have h2 := Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1, (Finset.mem_filter.mp hcx).2⟩,
       y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy2).1, (Finset.mem_filter.mp hcy).2⟩, hxy⟩
    have hne := fun h : b2 = c => Finset.disjoint_left.mp hdisj hb2 (h ▸ hcK)
    have := hlin b2 (Finset.mem_union_left _ hb2) c (Finset.mem_union_right _ hcK) hne; omega
  have hd_xz : Disjoint Kx Kz := by
    rw [Finset.disjoint_left]; intro c hcx hcz
    have hcK := (Finset.mem_filter.mp hcx).1
    have h2 := Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_filter.mp hcx).2⟩,
       z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (Finset.mem_filter.mp hcz).2⟩, hxz⟩
    have hne := fun h : b1 = c => Finset.disjoint_left.mp hdisj hb1 (h ▸ hcK)
    have := hlin b1 (Finset.mem_union_left _ hb1) c (Finset.mem_union_right _ hcK) hne; omega
  have hd_yz : Disjoint Ky Kz := by
    rw [Finset.disjoint_left]; intro c hcy hcz
    have hcK := (Finset.mem_filter.mp hcy).1
    have h2 := Finset.one_lt_card.mpr
      ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy3).1, (Finset.mem_filter.mp hcy).2⟩,
       z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz3).1, (Finset.mem_filter.mp hcz).2⟩, hyz⟩
    have hne := fun h : b3 = c => Finset.disjoint_left.mp hdisj hb3 (h ▸ hcK)
    have := hlin b3 (Finset.mem_union_left _ hb3) c (Finset.mem_union_right _ hcK) hne; omega
  have hsub : Kx ∪ Ky ∪ Kz ⊆ K0 :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_xz, hd_yz⟩),
      Finset.card_union_of_disjoint hd_xy, hKx, hKy, hKz, h5] at hc
  omega

/- ### Section 4: Main theorem assembly -/

theorem fin13_large_lines_clique7 (L : Finset (Finset (Fin 13)))
    (h2 : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (_h7 : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (h11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (_hsupp : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    (hno6 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ F ⊆ L.filter (fun b => 3 ≤ b.card), F.card = 7 ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty := by
  set B := L.filter (fun b => 3 ≤ b.card)
  have hB_ge3 : ∀ b ∈ B, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hB_le5 : ∀ b ∈ B, b.card ≤ 5 := fun b hb => hle5 b (Finset.mem_filter.mp hb).1
  have hB_lin : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hex : ∑ b ∈ B, (b.card * (b.card - 1) - 2) ≤ 46 := excess_le_46 L h2 hlin hcov h55
  have hbadB : ¬ Colorable disjAdj B 6 := colorable_of_fin6 hno6
  obtain ⟨G, hGB, hGbad, hGcrit⟩ := exists_critical_sub hbadB
  have hG_le11 : G.card ≤ 11 := (Finset.card_le_card hGB).trans h11
  have hG_lin : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => hB_lin a (hGB ha) b (hGB hb)
  have hG_ge3 : ∀ b ∈ G, 3 ≤ b.card := fun b hb => hB_ge3 b (hGB hb)
  obtain ⟨hsum_chi, hsum_card, hcomp⟩ := critical_comps_structure hGbad hGcrit
  obtain ⟨hcp1, hcp2, hcp3, _⟩ := comps_partition (G := G) disjAdj_symm
  let 𝒞 := comps G disjAdj
  let 𝒞1 := 𝒞.filter (fun K => K.card = 1)
  let 𝒞big := 𝒞.filter (fun K => 2 ≤ K.card)
  have h𝒞_disj : Disjoint 𝒞1 𝒞big := by
    rw [Finset.disjoint_left]; intro K h1 h2; simp only [𝒞1, 𝒞big, Finset.mem_filter] at h1 h2; omega
  have h𝒞_un : 𝒞1 ∪ 𝒞big = 𝒞 := by
    ext K; simp only [𝒞1, 𝒞big, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr (hcomp K hK).2.1
      by_cases h1 : K.card = 1; · exact Or.inl ⟨hK, h1⟩
      · exact Or.inr ⟨hK, by omega⟩
  have hchi1 : ∀ K ∈ 𝒞1, chi K = 1 := fun K hK => by
    have hK' := (Finset.mem_filter.mp hK).1
    have hc1 := (Finset.mem_filter.mp hK).2
    rcases (hcomp K hK').2.2.2 with ⟨h, _⟩ | ⟨h3, hge⟩
    · exact h
    · omega
  have hbig_prop : ∀ K ∈ 𝒞big, 3 ≤ chi K ∧ 2 * chi K - 1 ≤ K.card := fun K hK => by
    have hK' := (Finset.mem_filter.mp hK).1
    have hc2 := (Finset.mem_filter.mp hK).2
    rcases (hcomp K hK').2.2.2 with ⟨_, h1⟩ | h
    · omega
    · exact h
  have hchi_split : 𝒞1.card + ∑ K ∈ 𝒞big, chi K = 7 := by
    have h1 : ∑ K ∈ 𝒞1, chi K + ∑ K ∈ 𝒞big, chi K = 7 := by
      rw [← Finset.sum_union h𝒞_disj, h𝒞_un]; exact hsum_chi
    have h2 : ∑ K ∈ 𝒞1, chi K = 𝒞1.card := by
      rw [Finset.sum_congr rfl hchi1, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hcard_split : 𝒞1.card + ∑ K ∈ 𝒞big, K.card = G.card := by
    have h1 : ∑ K ∈ 𝒞1, K.card + ∑ K ∈ 𝒞big, K.card = G.card := by
      rw [← Finset.sum_union h𝒞_disj, h𝒞_un]; exact hsum_card
    have h2 : ∑ K ∈ 𝒞1, K.card = 𝒞1.card := by
      rw [Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  let U : Finset (Finset (Fin 13)) := 𝒞1.biUnion id
  have hU_sub : U ⊆ G := by
    intro b hb
    obtain ⟨K, hK1, hbK⟩ := Finset.mem_biUnion.mp hb
    exact (hcomp K (Finset.mem_filter.mp hK1).1).1 hbK
  have hU_card : U.card = 𝒞1.card := by
    dsimp only [U]
    have hdisj1 : (𝒞1 : Set (Finset (Finset (Fin 13)))).PairwiseDisjoint id := fun K1 hK1 K2 hK2 hne =>
      hcp2 K1 (Finset.mem_filter.mp hK1).1 K2 (Finset.mem_filter.mp hK2).1 hne
    rw [Finset.card_biUnion hdisj1]
    rw [Finset.sum_congr rfl fun K hK => show (id K).card = 1 from (Finset.mem_filter.mp hK).2,
        Finset.sum_const, smul_eq_mul, mul_one]
  have hU_univ : ∀ u ∈ U, ∀ b ∈ G, b ≠ u → (b ∩ u).Nonempty := by
    intro u hu b hb hbu
    obtain ⟨K, hK1, huK⟩ := Finset.mem_biUnion.mp hu
    have hK := (Finset.mem_filter.mp hK1).1
    have hKc1 := (Finset.mem_filter.mp hK1).2
    have hbNK : b ∉ K := fun hbK => hbu (Finset.card_le_one.mp (by omega) b hbK u huK)
    have hnd := (hcp1 K hK).2.2 u huK b (Finset.mem_sdiff.mpr ⟨hb, hbNK⟩)
    rw [Finset.inter_comm]
    exact (not_disjAdj_iff _ _).mp hnd
  rcases Nat.eq_zero_or_pos 𝒞big.card with hbig0 | hbig_pos
  · have hbe : 𝒞big = ∅ := Finset.card_eq_zero.mp hbig0
    rw [hbe, Finset.sum_empty, add_zero] at hchi_split hcard_split
    refine ⟨U, hU_sub.trans hGB, by omega, fun a ha b hb hab => ?_⟩
    rw [Finset.inter_comm]
    exact hU_univ a ha b (hU_sub hb) hab.symm
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hbig_pos) with hbig1 | hbig_ge2
    · obtain ⟨K0, hK0_eq⟩ := Finset.card_eq_one.mp hbig1.symm
      have hK0_mem : K0 ∈ 𝒞big := hK0_eq ▸ Finset.mem_singleton_self K0
      have hK0_𝒞 : K0 ∈ 𝒞 := (Finset.mem_filter.mp hK0_mem).1
      obtain ⟨hK0_chi3, hK0_ge⟩ := hbig_prop K0 hK0_mem
      rw [hK0_eq, Finset.sum_singleton] at hchi_split hcard_split
      have hG_ge9 : 9 ≤ G.card := by omega
      have hB_ge9 : 9 ≤ B.card := hG_ge9.trans (Finset.card_le_card hGB)
      obtain ⟨hB_le4, hB_n4⟩ := size_bounds_ge9 B hB_ge3 hB_le5 hex hB_ge9
      have hG_cases : G.card = 9 ∨ G.card = 10 ∨ G.card = 11 := by omega
      rcases hG_cases with hG9 | hG10 | hG11
      · have hK0_chi : chi K0 = 3 := by omega
        have hK0_card5 : K0.card = 5 := by omega
        have hU4 : U.card = 4 := by omega
        have hU_disj_K0 : Disjoint U K0 := by
          rw [Finset.disjoint_left]; intro b hbU hbK0
          obtain ⟨K, hK1, hbK⟩ := Finset.mem_biUnion.mp hbU
          have hne : K ≠ K0 := fun h => by
            have := (Finset.mem_filter.mp hK1).2; rw [h, hK0_card5] at this; omega
          exact Finset.disjoint_left.mp (hcp2 K (Finset.mem_filter.mp hK1).1 K0 hK0_𝒞 hne) hbK hbK0
        let T := U.filter (fun b => b.card = 3)
        have hT_ge3 : 3 ≤ T.card := by
          dsimp only [T]
          have hcs := card_filter_add_not U (fun b => b.card = 3)
          have hsub4 : U.filter (fun b => ¬ b.card = 3) ⊆ B.filter (fun b => b.card = 4) := fun b hb => by
            obtain ⟨hbU, hne3⟩ := Finset.mem_filter.mp hb
            have hbB := hGB (hU_sub hbU)
            have h3 := hB_ge3 b hbB; have h4 := hB_le4 b hbB
            exact Finset.mem_filter.mpr ⟨hbB, by omega⟩
          have hle1 := (Finset.card_le_card hsub4).trans hB_n4
          omega
        have hK0_bad2 : ¬ Colorable disjAdj K0 2 := fun hc => by have := chi_le_of_colorable hc; omega
        have hK0_crit2 : ∀ v ∈ K0, Colorable disjAdj (K0.erase v) 2 := fun v hv => by
          have := (hcomp K0 hK0_𝒞).2.2.1 v hv; rwa [hK0_chi] at this
        have hT_sub_G : T ∪ K0 ⊆ G := Finset.union_subset ((Finset.filter_subset _ _).trans hU_sub) (hcomp K0 hK0_𝒞).1
        have hL3 : T.card ≤ 2 := (c5_triple_bounds hK0_card5 hK0_bad2 hK0_crit2
          (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hU_disj_K0)
          (fun b hb => (Finset.mem_filter.mp hb).2)
          (fun a ha b hb => hG_lin a (hT_sub_G ha) b (hT_sub_G hb))
          (fun b hb c hc => by
            have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hU_disj_K0 (Finset.mem_filter.mp hb).1 (h ▸ hc)
            rw [Finset.inter_comm]
            exact hU_univ b (Finset.mem_filter.mp hb).1 c ((hcomp K0 hK0_𝒞).1 hc) hbc.symm)).2
          (fun a ha b hb hab => by
            rw [Finset.inter_comm]
            exact hU_univ a (Finset.mem_filter.mp ha).1 b (hU_sub (Finset.mem_filter.mp hb).1) hab.symm)
        omega
      · have hU_ge3 : 3 ≤ U.card := by omega
        obtain ⟨L1, hL1, L2, hL2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
        have hpos3 : 0 < ((U.erase L1).erase L2).card := by
          have c1 := Finset.card_erase_add_one hL1
          have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hL2⟩)
          omega
        obtain ⟨L3, hL3_er⟩ := Finset.card_pos.mp hpos3
        obtain ⟨h32, hL3'⟩ := Finset.mem_erase.mp hL3_er
        obtain ⟨h31, hL3⟩ := Finset.mem_erase.mp hL3'
        have hG_n4 : (G.filter (fun b => b.card = 4)).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ hGB)).trans hB_n4
        obtain ⟨F, hFG, hF7, hFclq⟩ := clique7_of_three_universal_ten hG10 hG_ge3
          (fun b hb => hB_le4 b (hGB hb)) hG_n4 hG_lin
          (hU_sub hL1) (hU_sub hL2) (hU_sub hL3) h12 h31.symm h32.symm
          (hU_univ L1 hL1) (hU_univ L2 hL2) (hU_univ L3 hL3)
        exact ⟨F, hFG.trans hGB, hF7, hFclq⟩
      · have hB11 : 11 ≤ B.card := by have := Finset.card_le_card hGB; omega
        have hG3 : ∀ b ∈ G, b.card = 3 := fun b hb => all_card3_of_card11 B hB_ge3 hex hB11 b (hGB hb)
        have hU_ge2 : 2 ≤ U.card := by omega
        obtain ⟨L1, hL1, L2, hL2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
        exact (no_two_universal_of_eleven_triples hG11 hG3 hG_lin (hU_sub hL1) (hU_sub hL2) h12
          (hU_univ L2 hL2 L1 (hU_sub hL1) h12) (hU_univ L1 hL1) (hU_univ L2 hL2)).elim
    · obtain ⟨K1, hK1, K2, hK2, h12⟩ := Finset.one_lt_card.mp hbig_ge2
      have hK1_𝒞 := (Finset.mem_filter.mp hK1).1
      have hK2_𝒞 := (Finset.mem_filter.mp hK2).1
      obtain ⟨hK1_chi3, hK1_ge⟩ := hbig_prop K1 hK1
      obtain ⟨hK2_chi3, hK2_ge⟩ := hbig_prop K2 hK2
      have hpair_sub : ({K1, K2} : Finset (Finset (Finset (Fin 13)))) ⊆ 𝒞big := by
        intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl <;> assumption
      have h𝒞big_eq : 𝒞big = {K1, K2} := by
        by_contra hne
        have hlt : ({K1, K2} : Finset _).card < 𝒞big.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hpair_sub, Ne.symm hne⟩)
        have hpos : 0 < (𝒞big \ {K1, K2}).card := by
          have := Finset.card_sdiff_add_card_eq_card hpair_sub; omega
        obtain ⟨K3, hK3⟩ := Finset.card_pos.mp hpos
        obtain ⟨hK3b, hK3not⟩ := Finset.mem_sdiff.mp hK3
        have hsub3 : insert K3 {K1, K2} ⊆ 𝒞big := Finset.insert_subset hK3b hpair_sub
        have hle3 := Finset.sum_le_sum_of_subset (f := chi) hsub3
        rw [Finset.sum_insert hK3not, Finset.sum_pair h12] at hle3
        have hK3_chi3 := (hbig_prop K3 hK3b).1
        omega
      rw [h𝒞big_eq, Finset.sum_pair h12] at hchi_split hcard_split
      have hK1_chi : chi K1 = 3 := by omega
      have hK1_card5 : K1.card = 5 := by omega
      have hG11 : G.card = 11 := by omega
      have hB11 : 11 ≤ B.card := by have := Finset.card_le_card hGB; omega
      have hG3 : ∀ b ∈ G, b.card = 3 := fun b hb => all_card3_of_card11 B hB_ge3 hex hB11 b (hGB hb)
      let T := G \ K1
      have hT_card6 : T.card = 6 := by
        dsimp only [T]
        have := Finset.card_sdiff_add_card_eq_card (hcomp K1 hK1_𝒞).1; omega
      have hK1_bad2 : ¬ Colorable disjAdj K1 2 := fun hc => by have := chi_le_of_colorable hc; omega
      have hK1_crit2 : ∀ v ∈ K1, Colorable disjAdj (K1.erase v) 2 := fun v hv => by
        have := (hcomp K1 hK1_𝒞).2.2.1 v hv; rwa [hK1_chi] at this
      have hT_sub_G : T ∪ K1 ⊆ G := Finset.union_subset Finset.sdiff_subset (hcomp K1 hK1_𝒞).1
      have hL3 : T.card ≤ 5 := (c5_triple_bounds hK1_card5 hK1_bad2 hK1_crit2 Finset.sdiff_disjoint
        (fun b hb => hG3 b (Finset.mem_sdiff.mp hb).1)
        (fun a ha b hb => hG_lin a (hT_sub_G ha) b (hT_sub_G hb))
        (fun b hb c hc => by
          have hnd := (hcp1 K1 hK1_𝒞).2.2 c hc b hb
          rw [Finset.inter_comm]
          exact (not_disjAdj_iff _ _).mp hnd)).1
      omega

end E19Fin13H3

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1.H3 :=
  E19Fin13H3.fin13_large_lines_clique7
