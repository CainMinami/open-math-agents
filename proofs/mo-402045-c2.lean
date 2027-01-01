import OMAStatements.S_mo_402045_c2

namespace OMA.S_mo_402045_c2
open Finset
variable {G : Type} [Group G] [Fintype G] {n : ℕ}

private lemma generators (h : Fintype.card G < 2 ^ n) :
    ∃ g : Fin n → G, 1 ∈ Set.range g ∧ Submonoid.closure (Set.range g) = ⊤ := by
  classical
  let P := fun s : Finset G => 2 ^ s.card ≤ Nat.card (Subgroup.closure (s : Set G))
  have he : P ∅ := by
    simpa [P] using (Nat.card_pos (α := Subgroup.closure (∅ : Set G)))
  obtain ⟨s, hs, hm⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hp : P s := (mem_filter.mp hs).2
  let H := Subgroup.closure (s : Set G)
  have ht : H = ⊤ := by
    by_contra hn
    obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
      by_contra! hall
      exact hn (top_unique fun x _ => hall x)
    have hxs : x ∉ s := fun hx' => hx (Subgroup.subset_closure hx')
    let K := Subgroup.closure (↑(insert x s : Finset G) : Set G)
    have hle : H ≤ K := Subgroup.closure_mono (by simp)
    have hxK : x ∈ K := Subgroup.subset_closure (by simp)
    have hlt : Nat.card H < Nat.card K := by
      have hsub : (H : Set G) ⊂ (K : Set G) := ⟨hle, fun hh => hx (hh hxK)⟩
      exact Set.ncard_lt_ncard hsub
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
    have hk2 : 2 ≤ k := by
      by_contra! hsmall
      rw [hk] at hlt
      interval_cases k <;> simp at hlt
    have hi : P (insert x s) := by
      unfold P
      rw [card_insert_of_notMem hxs, pow_succ]
      change _ ≤ Nat.card K
      rw [hk]
      exact Nat.mul_le_mul hp hk2
    have := hm _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    simp [hxs] at this
  have hslt : s.card < n := by
    change 2 ^ s.card ≤ Nat.card H at hp
    rw [ht] at hp
    have hb : 2 ^ s.card ≤ Fintype.card G := by simpa [Nat.card_eq_fintype_card] using hp
    exact lt_of_not_ge fun hn => (not_le_of_gt h)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hb)
  let t := insert (1 : G) s
  have h1 : (1 : G) ∈ t := by simp [t]
  let : Nonempty ↥t := ⟨⟨1, h1⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥t) (β := Fin n)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact (card_insert_le _ _).trans hslt)
  let g := fun i => (Function.invFun e i : ↥t).val
  have hin : (t : Set G) ⊆ Set.range g := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.invFun_surjective e.injective (⟨x, hx⟩ : ↥t)
    exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨g, hin h1, ?_⟩
  rw [← Subgroup.closure_toSubmonoid_of_finite]
  have ht' : Subgroup.closure (Set.range g) = ⊤ :=
    top_unique (ht ▸ (show H ≤ Subgroup.closure (Set.range g) from
      Subgroup.closure_mono (fun x hx => hin (mem_insert_of_mem hx))))
  rw [ht']
  rfl

private lemma expand {g : Fin n → G} (hg : Submonoid.closure (Set.range g) = ⊤)
    {s : Finset G} (hs : s.Nonempty) (hlt : s.card < Fintype.card G) :
    ∃ x ∈ s, ∃ i, x * g i ∉ s := by
  classical
  by_contra! hc
  have stable (a : G) (ha : a ∈ Submonoid.closure (Set.range g)) :
      ∀ x ∈ s, x * a ∈ s := by
    induction ha using Submonoid.closure_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun x hx => hc x hx i
    | one => simp
    | mul a b _ _ ia ib => intro x hx; rw [← mul_assoc]; exact ib _ (ia x hx)
  obtain ⟨x, hx⟩ := hs
  have hall : s = univ := eq_univ_of_forall fun y => by
    simpa using stable (x⁻¹ * y) (by rw [hg]; trivial) x hx
  simp [hall] at hlt

private lemma eigenBound {g : Fin n → G} (hn : 0 < n) (hid : 1 ∈ Set.range g)
    (hg : Submonoid.closure (Set.range g) = ⊤)
    (z : ℂ) (f : G → ℂ) (hf : f ≠ 0) (hsum : ∑ x, f x = 0)
    (hev : ∀ x, ∑ i, ((n : ℝ)⁻¹ : ℝ) * f (x * g i) = z * f x) :
    ‖z‖ ≤ 1 - 1 / (2 * (n : ℝ)) ^ Fintype.card G := by
  classical
  let N := Fintype.card G
  let b := 2 * (n : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ b := by unfold b; linarith
  have hb0 : 0 < b := by linarith
  let δ := 1 / b ^ N
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := (div_le_self (by norm_num) (one_le_pow₀ hb))
  by_contra! hz
  change 1 - δ < ‖z‖ at hz
  have hz0 : 0 < ‖z‖ := by linarith
  have hne := norm_pos_iff.mp hz0
  have he (x : G) : ∑ i, f (x * g i) = (n : ℂ) * (z * f x) := by
    have h := hev x
    rw [← mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast] at h
    rw [← h, mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun x => ‖f x‖) univ_nonempty
  have hfa : f a ≠ 0 := by
    intro h
    apply hf
    ext x : 1
    exact norm_le_zero_iff.mp (by simpa [h] using ha x (mem_univ _))
  have grow (k : ℕ) (hk : k < N) :
      ∃ (s : Finset G) (c : ℂ), s.card = k + 1 ∧ (∀ x, ‖c * f x‖ ≤ 1) ∧
        ∀ x ∈ s, 1 - (c * f x).re < b ^ k * δ := by
    induction k with
    | zero =>
      refine ⟨{a}, (f a)⁻¹, by simp, ?_, ?_⟩
      · intro x
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hfa), mul_one]
        exact ha x (mem_univ _)
      · intro x hx
        rw [mem_singleton.mp hx, inv_mul_cancel₀ hfa, Complex.one_re, sub_self, pow_zero, one_mul]
        exact hd
    | succ k ih =>
      obtain ⟨s, c, hs, hnorm, hclose⟩ := ih (by omega)
      obtain ⟨y, hy, j, hj⟩ := expand hg (s := s) (card_pos.mp (by omega))
        (by rw [hs]; exact hk)
      let u := c * (‖z‖ : ℂ) / z
      have hu (x : G) : ‖u * f x‖ ≤ 1 := by
        have hu' : ‖u‖ = ‖c‖ := by
          simp [u, hz0.ne']
        rw [norm_mul, hu', ← norm_mul]
        exact hnorm x
      have step (x : G) (hx : x ∈ s) (i : Fin n) :
          1 - (u * f (x * g i)).re < b ^ (k+1) * δ := by
        have heq : ∑ l, u * f (x * g l) =
            ((n : ℝ) : ℂ) * ((‖z‖ : ℂ) * (c * f x)) := by
          rw [← mul_sum, he, Complex.ofReal_natCast]
          unfold u
          field_simp
        have hr := congrArg Complex.re heq
        have hreal (r : ℝ) (v : ℂ) : ((r : ℂ) * v).re = r * v.re := by simp
        rw [Complex.re_sum, hreal, hreal] at hr
        have ha' : 1 - ‖z‖ * (c * f x).re < 2 * (b ^ k * δ) := by
          have hd' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := k) hb) hd.le
          have hr' := (Complex.re_le_norm _).trans (hnorm x)
          by_cases hpos : 0 ≤ (c * f x).re
          · nlinarith [hclose x hx, mul_le_mul_of_nonneg_left hr' hd.le,
              mul_le_mul_of_nonneg_right hz.le hpos]
          · have hdk : b ^ k * δ ≤ 1 := by
              rw [show δ = 1 / b ^ N from rfl, ← mul_div_assoc, mul_one]
              exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb (by omega))
            linarith [hclose x hx]
        calc
          _ ≤ ∑ l, (1 - (u * f (x * g l)).re) :=
            single_le_sum (f := fun l => 1 - (u * f (x * g l)).re)
              (fun l _ => sub_nonneg.mpr ((Complex.re_le_norm _).trans (hu _))) (mem_univ i)
          _ = (n : ℝ) * (1 - ‖z‖ * (c * f x).re) := by
            rw [sum_sub_distrib, hr]
            simp [mul_sub]
          _ < (n : ℝ) * (2 * (b ^ k * δ)) := by gcongr
          _ = b ^ (k+1) * δ := by rw [pow_succ]; unfold b; ring
      refine ⟨insert (y * g j) s, u, by rw [card_insert_of_notMem hj, hs], hu, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact step y hy j
      · obtain ⟨i, hi⟩ := hid
        simpa [hi] using step x hx i
  have hN : 0 < N := Fintype.card_pos
  obtain ⟨s, c, hs, _, hc⟩ := grow (N-1) (by omega)
  have hall : s = univ := eq_univ_of_card s (by change s.card = N; omega)
  have hd' : b ^ (N-1) * δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb (by omega))
  have hpos : 0 < ∑ x, (c * f x).re := sum_pos (fun x hx => by
    linarith [hc x (hall.symm ▸ hx)]) univ_nonempty
  rw [← Complex.re_sum, ← mul_sum, hsum, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

private lemma radius_nonneg (g : Fin n → G) (w : Fin n → ℝ) : 0 ≤ radius g w := by
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨z, f, _, _, _, rfl⟩)
  · exact le_rfl
  · exact norm_nonneg _

private lemma estimate_all (H : Type) [Group H] [Fintype H] : Estimate H := by
  intro n h
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, pow_zero] at h
    exact (not_lt_of_ge (Fintype.card_pos (α := H))) h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hw1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn.ne']
  obtain ⟨g, hid, hg⟩ := generators h
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨a, rfl⟩
    unfold weighted
    refine csInf_le ?_ ⟨a, fun _ => (n : ℝ)⁻¹, fun _ => hw, hw1, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨a, w, _, _, rfl⟩
    exact radius_nonneg a w
  · unfold equalWt
    refine le_trans (csInf_le ?_ (Set.mem_range_self g)) ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact radius_nonneg _ _
    · apply csSup_le ⟨0, Set.mem_insert _ _⟩
      rintro _ (rfl | ⟨z, f, hf, hsum, hev, rfl⟩)
      · exact sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by linarith)))
      · exact eigenBound hn hid hg z f hf hsum hev

end OMA.S_mo_402045_c2

theorem OMA.solution : type_of% @OMA.S_mo_402045_c2.main := by
  exact ⟨fun _ => ⟨OMA.S_mo_402045_c2.estimate_all _, OMA.S_mo_402045_c2.estimate_all _⟩,
    fun H _ _ => OMA.S_mo_402045_c2.estimate_all H⟩
