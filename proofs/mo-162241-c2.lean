import OMAStatements.S_mo_162241_c2

open OMA.S_mo_162241_c2
namespace Cert
variable {m k : ℕ}

def spans (R : Finset (Vec m k)) (x : Vec m k) :=
  ∀ f : Form m k, (∀ u ∈ R, f u ≤ 0) → f x ≤ 0

lemma step {R : Finset (Vec m k)} {x : Vec m k} (hx : spans R x)
    (g : Form m k) (hg : g x ≤ 0) : spans (cut g R) x := by
  classical
  intro f hf
  have keep : ∀ v ∈ R, g v ≤ 0 → f v ≤ 0 := by
    intro v hv h
    exact hf v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩))
  by_cases h : ∃ u ∈ R, 0 < f u
  · let S := R.filter fun v => 0 < f v
    obtain ⟨w,hw,hw'⟩ := h
    obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S (fun v => f v / g v)
      ⟨w, Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨hur,huf⟩ := Finset.mem_filter.mp hu
    have hug : 0 < g u := lt_of_not_ge fun h => huf.not_ge (keep u hur h)
    have aux : (g u • f - f u • g) x ≤ 0 := by
      apply hx
      intro v hv
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases lt_or_ge (g v) 0 with hvn | hvp
      · have t := hf ((-g v) • u + g u • v) (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hur,hug⟩, Finset.mem_filter.mpr ⟨hv,hvn⟩⟩, rfl⟩))
        simp only [map_add, map_smul, smul_eq_mul] at t
        linarith
      · by_cases hp : 0 < f v
        · have gp : 0 < g v := lt_of_not_ge fun h => hp.not_ge (keep v hv h)
          have t := (div_le_div_iff₀ gp hug).mp (hm v (Finset.mem_filter.mpr ⟨hv,hp⟩))
          linarith
        · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hug.le (le_of_not_gt hp)).trans
            (mul_nonneg huf.le hvp))
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at aux
    exact nonpos_of_mul_nonpos_right ((sub_nonpos.mp aux).trans
      (mul_nonpos_of_nonneg_of_nonpos huf.le hg)) hug
  · exact hx f fun v hv => le_of_not_gt fun h' => h ⟨v,hv,h'⟩

lemma preserve {R : Finset (Vec m k)} (g f : Form m k)
    (h : ∀ u ∈ R, f u ≤ 0) : ∀ u ∈ cut g R, f u ≤ 0 := by
  classical
  intro u hu
  rcases Finset.mem_union.mp hu with a | a
  · exact h u (Finset.mem_filter.mp a).1
  obtain ⟨⟨v,w⟩,hw,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨hv,hw⟩ := Finset.mem_product.mp hw
  obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := Finset.mem_filter.mp hw
  simp only [map_add, map_smul, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hw'.le) (h v hv))
    (mul_nonpos_of_nonneg_of_nonpos hv'.le (h w hw))

lemma impose (R : Finset (Vec m k)) (g : Form m k) : ∀ u ∈ cut g R, g u ≤ 0 := by
  classical
  intro u hu
  rcases Finset.mem_union.mp hu with a | a
  · exact (Finset.mem_filter.mp a).2
  obtain ⟨⟨v,w⟩,_,rfl⟩ := Finset.mem_image.mp a
  simp only [map_add, map_smul, smul_eq_mul]
  exact le_of_eq (by ring)

lemma fold (B : Fin k → Finset (Fin m)) (l : List (Fin m))
    (R : Finset (Vec m k)) (x : Vec m k) :
    spans (l.foldl (fun S i => cut (-row B i) (cut (row B i) S)) R) x ↔
      spans R x ∧ ∀ i ∈ l, row B i x = 0 := by
  induction l generalizing R with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨h,hl⟩
      refine ⟨fun f hf => h f (preserve _ f (preserve _ f hf)), ?_, hl⟩
      have a := h (row B i) (preserve _ _ (impose R _))
      have b := h (-row B i) (impose _ _)
      rw [LinearMap.neg_apply] at b
      exact le_antisymm a (neg_nonpos.mp b)
    · rintro ⟨h,hi,hl⟩
      exact ⟨step (step h _ hi.le) (-row B i) (by simp [hi]), hl⟩

lemma characterization (B : Fin k → Finset (Fin m)) (x : Vec m k) :
    spans (rays B) x ↔ (∀ j, 0 ≤ x j) ∧
      ∀ i, cover B (fun j => x (some j)) i = x none := by
  classical
  unfold rays
  rw [fold]
  apply and_congr
  · constructor
    · intro h j
      have t := h (-(LinearMap.proj j : Form m k)) (by
        intro u hu
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
        simp [Pi.single_apply]
        split <;> norm_num)
      simpa using t
    · intro h f hf
      have e : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Vec m k) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e, map_sum]
      apply Finset.sum_nonpos
      intro i hi
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (h i) (hf _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  · simp [row, cover, LinearMap.sum_apply, sub_eq_zero]

noncomputable def gain (c : Col m k → ℕ) (a : ℝ) : Form m k :=
  (∑ j, (c j : ℝ) • (LinearMap.proj (some j) : Form m k)) -
    a • (LinearMap.proj none : Form m k)

lemma gain_eq (c : Col m k → ℕ) (a : ℝ) (v : Vec m k) :
    gain c a v = value c (fun j => v (some j)) - a * v none := by
  simp [gain, value, LinearMap.sum_apply]

lemma optimal (B : Fin k → Finset (Fin m)) (c : Col m k → ℕ)
    (x : Col m k → ℝ) (hx : feasible B x) :
    (∀ y, feasible B y → value c y ≤ value c x) ↔
    ∀ v ∈ rays B, value c (fun j => v (some j)) ≤ value c x * v none := by
  constructor
  · intro h v hv
    obtain ⟨hn,he⟩ := (characterization B v).mp (fun f hf => hf v hv)
    let d := 1 + v none
    have hd : 0 < d := add_pos_of_pos_of_nonneg one_pos (hn none)
    let y := fun j => (x j + v (some j)) / d
    have hy : feasible B y := by
      refine ⟨fun j => div_nonneg (add_nonneg (hx.1 j) (hn _)) hd.le, fun i => ?_⟩
      have e := hx.2 i
      have e' := he i
      unfold cover at e e' ⊢
      simp only [y, ← Finset.sum_div, ← add_div, Finset.sum_add_distrib]
      apply (div_eq_iff hd.ne').mpr
      unfold d
      linarith
    have ey : value c y = (value c x + value c (fun j => v (some j))) / d := by
      simp only [value, y, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    have t := h y hy
    rw [ey, div_le_iff₀ hd] at t
    unfold d at t
    linarith
  · intro h y hy
    let v : Vec m k := fun j => Option.elim j 1 y
    have hv : spans (rays B) v := by
      apply (characterization B v).mpr
      exact ⟨by rintro (_|j); exact zero_le_one; exact hy.1 j, hy.2⟩
    have t := hv (gain c (value c x)) (by
      intro u hu
      rw [gain_eq]
      exact sub_nonpos.mpr (h u hu))
    rw [gain_eq, sub_nonpos] at t
    change value c y ≤ value c x * 1 at t
    simpa using t

end Cert

theorem OMA.solution : type_of% @OMA.S_mo_162241_c2.main := by
  intro m k B c _ _
  constructor
  · rintro ⟨x,hx,hb,ho⟩
    classical
    let b := fun j => decide (x j = 1)
    have e : binary b = x := by
      funext j
      rcases hb j with hj | hj <;> simp [binary,b,hj]
    refine ⟨b, ?_⟩
    rw [e]
    exact ⟨hx.2, (Cert.optimal B c x hx).mp ho⟩
  · rintro ⟨b,hb,h⟩
    have hx : feasible B (binary b) := by
      refine ⟨fun j => ?_,hb⟩
      unfold binary
      split <;> norm_num
    refine ⟨binary b,hx,fun j => ?_,(Cert.optimal B c _ hx).mpr h⟩
    unfold binary
    split <;> simp
