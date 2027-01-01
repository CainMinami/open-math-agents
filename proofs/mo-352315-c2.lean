import OMAStatements.S_mo_352315_c2

open OMA.S_mo_352315_c2
open Finset

namespace Hurwitz
variable {d : ℕ} {a b c : Multiset ℕ}

@[simp] lemma act_one (x : T d) : conjT 1 x = x := by simp [conjT]

lemma act_mul (s t : P d) (x : T d) : conjT (s * t) x = conjT s (conjT t x) := by
  simp [conjT, mul_assoc]

lemma reverse {x y : T d} (h : related x y) : related y x := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s⁻¹, by rw [← act_mul, inv_mul_cancel, act_one]⟩

lemma chain {x y z : T d} (h : related x y) (k : related y z) : related x z := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := k
  exact ⟨t * s, act_mul _ _ _⟩

lemma conn_conj (s : P d) (x : T d) (h : connected x) : connected (conjT s x) := by
  intro U hu
  let V := univ.filter fun i => s i ∈ U
  have hv (i : Fin d) : i ∈ V ↔ s i ∈ U := by simp [V]
  have stable : ∀ i ∈ V, x.1 i ∈ V ∧ x.2.1 i ∈ V ∧ x.2.2 i ∈ V := by
    intro i hi
    simp only [hv]
    simpa [conjT] using hu (s i) ((hv i).mp hi)
  have back (i : Fin d) : i ∈ U ↔ s⁻¹ i ∈ V := by simp [hv]
  rcases h V stable with he | he
  · left
    ext i
    rw [back, he]
    simp
  · right
    ext i
    rw [back, he]
    simp

lemma transport {x y : T d} (hx : valid a b c x) (h : related x y) : valid a b c y := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨ha, hb, hc, hm, ht⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, conn_conj s x ht⟩
  · simpa only [conjT, profile, Equiv.Perm.cycleType_conj] using ha
  · simpa only [conjT, profile, Equiv.Perm.cycleType_conj] using hb
  · simpa only [conjT, profile, Equiv.Perm.cycleType_conj] using hc
  · change s * x.1 * s⁻¹ * (s * x.2.1 * s⁻¹) * (s * x.2.2 * s⁻¹) = 1
    calc
      _ = s * (x.1 * x.2.1 * x.2.2) * s⁻¹ := by group
      _ = 1 := by simp [hm]

def orb (x : T d) := univ.image fun s : P d => conjT s x

lemma mem_orb {x y : T d} : y ∈ orb x ↔ related x y := by
  simp [orb, related]

lemma orb_ne (x : T d) : (orb x).Nonempty :=
  ⟨x, mem_orb.mpr ⟨1, act_one x⟩⟩

noncomputable def pick (S : Finset (T d)) (h : S.Nonempty) := Classical.choose h

lemma exists_rep (S : Finset (T d)) (hs : ∀ x ∈ S, valid a b c x)
    (ht : ∀ x, valid a b c x → x ∈ S) : ∃ R : Finset (T d), transversal a b c R := by
  let f := fun x : T d => pick (orb x) (orb_ne x)
  have hf (x : T d) : related x (f x) := mem_orb.mp (Classical.choose_spec (orb_ne x))
  have same (x y : T d) (h : related x y) : f x = f y := by
    have e : orb x = orb y := by
      ext z
      rw [mem_orb, mem_orb]
      exact ⟨chain (reverse h), chain h⟩
    unfold f
    exact congrArg (fun u : {S : Finset (T d) // S.Nonempty} => pick u.1 u.2)
      (show (⟨orb x, orb_ne x⟩ : {S : Finset (T d) // S.Nonempty}) =
        ⟨orb y, orb_ne y⟩ from Subtype.ext e)
  refine ⟨S.image f, ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    exact transport (hs x hx) (hf x)
  · intro t h
    refine ⟨f t, ⟨mem_image_of_mem f (ht t h), reverse (hf t)⟩, ?_⟩
    rintro r ⟨hr, hrt⟩
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact same x t (chain (hf x) hrt)

/-- Translation identifies each fibre of the orbit map with the stabilizer. -/
lemma fibre (x y : T d) (hy : y ∈ orb x) :
    (univ.filter fun s : P d => conjT s x = y).card = aut x := by
  obtain ⟨t, rfl⟩ := mem_orb.mp hy
  unfold aut
  refine card_bij' (fun s _ => t⁻¹ * s) (fun s _ => t * s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_filter] at hs ⊢
    exact ⟨mem_univ _, by rw [act_mul, hs.2, ← act_mul, inv_mul_cancel, act_one]⟩
  · intro s hs
    rw [mem_filter] at hs ⊢
    exact ⟨mem_univ _, by rw [act_mul, hs.2]⟩
  · intros; simp
  · intros; simp

lemma mass (x : T d) : ((orb x).card : ℚ) / d.factorial = (aut x : ℚ)⁻¹ := by
  have h : d.factorial = (orb x).card * aut x := by
    calc
      _ = (univ : Finset (P d)).card := by simp [P, Fintype.card_perm]
      _ = ∑ y ∈ orb x, (univ.filter fun s : P d => conjT s x = y).card :=
        card_eq_sum_card_fiberwise (f := fun s => conjT s x)
          (fun s _ => mem_orb.mpr ⟨s, rfl⟩)
      _ = ∑ _y ∈ orb x, aut x := sum_congr rfl (fibre x)
      _ = _ := by simp
  have hn : ((orb x).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (orb_ne x)).ne'
  rw [h, Nat.cast_mul, ← one_div, ← mul_div_mul_left (1 : ℚ) (aut x : ℚ) hn, mul_one]

lemma pair_count (S : Finset (T d)) (hs : ∀ x, x ∈ S ↔ valid a b c x) :
    (univ.filter (passes (d := d) a b c)).card = S.card := by
  refine card_bij' (fun p _ => completePair p) (fun x _ => (x.1, x.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb, hc, ht⟩ := (mem_filter.mp hp).2
    exact (hs _).mpr ⟨ha, hb, hc, mul_inv_cancel _, ht⟩
  · rintro ⟨p, q, r⟩ hx
    obtain ⟨ha, hb, hc, hm, ht⟩ := (hs _).mp hx
    have he : r = (p * q)⁻¹ := eq_inv_of_mul_eq_one_right hm
    subst r
    exact mem_filter.mpr ⟨mem_univ _, ha, hb, hc, ht⟩
  · intros; rfl
  · rintro ⟨p, q, r⟩ hx
    have he : r = (p * q)⁻¹ := eq_inv_of_mul_eq_one_right ((hs _).mp hx).2.2.2.1
    subst r
    rfl

lemma orbit_count (S : Finset (T d)) (hs : ∀ x, x ∈ S ↔ valid a b c x)
    (R : Finset (T d)) (hr : transversal a b c R) :
    S.card = ∑ r ∈ R, (orb r).card := by
  have cover : S = R.biUnion orb := by
    ext x
    rw [hs, mem_biUnion]
    constructor
    · intro hx
      obtain ⟨r, ⟨hR, hrel⟩, _⟩ := hr.2 x hx
      exact ⟨r, hR, mem_orb.mpr hrel⟩
    · rintro ⟨r, hR, hrel⟩
      exact transport (hr.1 r hR) (mem_orb.mp hrel)
  rw [cover]
  apply card_biUnion
  intro r hR t hT hne
  apply disjoint_left.mpr
  intro x hx hy
  have hv := transport (hr.1 r hR) (mem_orb.mp hx)
  exact hne ((hr.2 x hv).unique ⟨hR, mem_orb.mp hx⟩ ⟨hT, mem_orb.mp hy⟩)

end Hurwitz

open Hurwitz in
theorem OMA.solution : type_of% @OMA.S_mo_352315_c2.main := by
  intro d g a b c
  constructor
  · simp [compute]
  intro h
  classical
  let S := univ.filter (fun x : T d => valid a b c x)
  have hs (x) : x ∈ S ↔ valid a b c x := by simp [S]
  refine ⟨exists_rep S (fun x => (hs x).mp) (fun x => (hs x).mpr), ?_⟩
  intro R hr
  rw [compute, if_pos h, pair_count S hs, orbit_count S hs R hr, Nat.cast_sum, sum_div]
  exact congrArg some (sum_congr rfl fun r _ => mass r)
