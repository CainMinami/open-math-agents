import OMAStatements.S_mo_420111_c2

open OMA.S_mo_420111_c2 Real Finset
noncomputable section
namespace InverseCircle

def wave (w : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (p.1 * cos (w*t) + p.2 * sin (w*t), p.2 * cos (w*t) - p.1 * sin (w*t))

def Flow (w : ℝ) (f : ℝ → ℝ × ℝ) : Prop := ∀ t,
    HasDerivAt (fun s => (f s).1) (w * (f t).2) t ∧
    HasDerivAt (fun s => (f s).2) (-w * (f t).1) t

lemma wave_flow (w : ℝ) (p : ℝ × ℝ) : Flow w (wave w p) := by
  intro t
  have h : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  have c := h.cos
  have s := h.sin
  constructor
  · convert (c.const_mul p.1).fun_add (s.const_mul p.2) using 1
    all_goals first | rfl | (simp [wave]; ring)
  · convert (c.const_mul p.2).fun_sub (s.const_mul p.1) using 1
    all_goals first | rfl | (simp [wave]; ring)

lemma formula {w : ℝ} {f : ℝ → ℝ × ℝ} (h : Flow w f) (t : ℝ) :
    f t = wave w (f 0) t := by
  let g := wave w (f 0)
  let a := fun x => (f x).1 - (g x).1
  let b := fun x => (f x).2 - (g x).2
  let E := fun x => a x * a x + b x * b x
  have D (x : ℝ) : HasDerivAt E 0 x := by
    have hg : Flow w g := wave_flow _ _
    have da := ((h x).1.fun_sub (hg x).1)
    have db := ((h x).2.fun_sub (hg x).2)
    convert (da.fun_mul da).fun_add (db.fun_mul db) using 1
    all_goals first | rfl | ring
  have eq := is_const_of_deriv_eq_zero (fun x => (D x).differentiableAt)
    (fun x => (D x).deriv) t 0
  have z : E 0 = 0 := by simp [E, a, b, g, wave]
  rw [z] at eq
  change a t * a t + b t * b t = 0 at eq
  apply Prod.ext
  · exact sub_eq_zero.mp (show a t = 0 by nlinarith [sq_nonneg (b t)])
  · exact sub_eq_zero.mp (show b t = 0 by nlinarith [sq_nonneg (a t)])

lemma off {w l : ℝ} {f : ℝ → ℝ × ℝ} (h : Flow w f)
    (hp : Function.Periodic f l) (hc : cos (w*l) ≠ 1) : f 0 = 0 := by
  have he := formula h l
  rw [show f l = f 0 by simpa using hp 0] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [wave] at h₁ h₂
  have hz : (cos (w*l) - 1) * ((f 0).1 ^ 2 + (f 0).2 ^ 2) = 0 := by
    linear_combination -(f 0).1 * h₁ - (f 0).2 * h₂
  have e := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)
  ext <;> simp <;> nlinarith [sq_nonneg (f 0).1, sq_nonneg (f 0).2]

lemma onWave {w l : ℝ} (p : ℝ × ℝ) (hc : cos (w*l) = 1) :
    Function.Periodic (wave w p) l := by
  have hs : sin (w*l) = 0 := by nlinarith [sin_sq_add_cos_sq (w*l)]
  intro t
  simp [wave, mul_add, cos_add, sin_add, hc, hs]

variable {I : Type} [Fintype I]

lemma dimension (L : I → ℝ) (w : ℝ) :
    Module.finrank ℝ (modes L w) =
      (∑ i, if cos (w * L i) = 1 then 2 else 0 : ℕ) := by
  classical
  let R := fun i => cos (w * L i) = 1
  let A : modes L w →ₗ[ℝ] (Subtype R → ℝ × ℝ) :=
    { toFun := fun f i => f.val i.val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    apply Subtype.ext
    funext i t
    have z : f.val i 0 = 0 := by
      by_cases h : R i
      · exact congrFun hf ⟨i,h⟩
      · exact off (f.property i).2 (f.property i).1 h
    change f.val i t = 0
    rw [formula (f := f.val i) (w := w) (f.property i).2 t, z]
    simp [wave]
  have surj : Function.Surjective A := by
    intro p
    let q := fun i => if h : R i then p ⟨i,h⟩ else 0
    have hm : (fun i => wave w (q i)) ∈ modes L w := by
      intro i
      refine ⟨?_, wave_flow _ _⟩
      by_cases h : R i
      · exact onWave _ h
      · intro t
        simp [q, h, wave]
    refine ⟨⟨_, hm⟩, ?_⟩
    funext i
    change wave w (q i.val) 0 = p i
    simp [wave, q, i.property]
  rw [(LinearEquiv.ofBijective A ⟨inj, surj⟩).finrank_eq,
    Module.finrank_pi_fintype, ← Finset.sum_filter]
  simp [Module.finrank_prod, Fintype.card_subtype, R]

def copies (L : I → ℝ) (x : ℝ) : ℕ := #{i | L i = x}

lemma grouped (L : I → ℝ) (w : ℝ) (s : Finset ℝ) (hs : ∀ i, L i ∈ s) :
    Module.finrank ℝ (modes L w) =
      ∑ x ∈ s, if cos (w*x) = 1 then copies L x * 2 else 0 := by
  rw [dimension, ← sum_fiberwise_of_maps_to (s := univ) (g := L)
    (fun i _ => hs i)]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => L i = x),
        (if cos (w*x) = 1 then 2 else 0 : ℕ) := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
    _ = _ := by split_ifs <;> simp [copies]

lemma below {x y : ℝ} (hy : 0 < y) (hlt : y < x) :
    cos (2 * π / x * y) ≠ 1 := by
  have hx := hy.trans hlt
  have hp : 0 < 2 * π := by positivity
  intro h
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp h
  have hnpos : (0 : ℝ) < n := pos_of_mul_pos_left
    (hn.symm ▸ (show 0 < 2 * π / x * y by positivity) : 0 < (n : ℝ) * (2 * π)) hp.le
  have hi : (0 : ℤ) < n := by exact_mod_cast hnpos
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have ht := mul_lt_mul_of_pos_left hlt (div_pos hp hx)
  rw [div_mul_cancel₀ _ hx.ne', ← hn] at ht
  exact (not_le.mpr ht) (le_mul_of_one_le_left hp.le h1)

lemma recover {J : Type} [Fintype J] (L : I → ℝ) (M : J → ℝ)
    (hl : ∀ i, 0 < L i) (hm : ∀ j, 0 < M j)
    (he : ∀ w : ℝ, 0 < w → Module.finrank ℝ (modes L w) =
      Module.finrank ℝ (modes M w)) (z : ℝ) : copies L z = copies M z := by
  classical
  let s := univ.image L ∪ univ.image M
  have sl (i : I) : L i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have sm (j : J) : M j ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have pos (y : ℝ) (hy : y ∈ s) : 0 < y := by
    rcases mem_union.mp hy with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hl i
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hm j
  by_contra diff
  have hz : z ∈ s := by
    by_contra hn
    have a (i : I) : L i ≠ z := fun h => hn (h ▸ sl i)
    have b (j : J) : M j ≠ z := fun h => hn (h ▸ sm j)
    exact diff (by simp [copies, a, b])
  obtain ⟨x, hx, hmax⟩ := exists_max_image
    (s.filter fun y => copies L y ≠ copies M y) id ⟨z, mem_filter.mpr ⟨hz,diff⟩⟩
  obtain ⟨xs, xd⟩ := mem_filter.mp hx
  have xp := pos x xs
  let w := 2 * π / x
  have hw : 0 < w := by unfold w; positivity
  have hwx : cos (w*x) = 1 := by rw [show w*x = 2*π from div_mul_cancel₀ _ xp.ne', cos_two_pi]
  have eq := he w hw
  rw [grouped L w s sl, grouped M w s sm, ← add_sum_erase _ _ xs,
    ← add_sum_erase s (fun y => if cos (w*y) = 1 then copies M y * 2 else 0) xs,
    if_pos hwx, if_pos hwx] at eq
  have rest : (∑ y ∈ s.erase x, if cos (w*y) = 1 then copies L y * 2 else 0) =
      ∑ y ∈ s.erase x, if cos (w*y) = 1 then copies M y * 2 else 0 := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hne, ys⟩ := mem_erase.mp hy
    by_cases h : copies L y = copies M y
    · rw [h]
    have yx : y ≤ x := hmax y (mem_filter.mpr ⟨ys,h⟩)
    have hc : cos (w*y) ≠ 1 := below (pos y ys) (lt_of_le_of_ne yx hne)
    simp [hc]
  rw [rest] at eq
  exact xd (by omega)

end InverseCircle

open InverseCircle

theorem OMA.solution : type_of% @OMA.S_mo_420111_c2.main := by
  intro I J _ _ L M hl hm he
  let e := fun x : ℝ => Fintype.equivOfCardEq
    (show Fintype.card {i // L i = x} = Fintype.card {j // M j = x} by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact recover L M hl hm he x)
  exact ⟨⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩,
    Fintype.card_congr (Equiv.ofFiberEquiv e)⟩
