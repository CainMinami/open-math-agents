import OMAStatements.S_mo_368270_c2

open OMA.S_mo_368270_c2

namespace PriceComparison
variable {ι κ : Type} [Fintype ι] [Fintype κ] {T B t : ℝ}

lemma bounds (P : LP ι) (ht : 0 ≤ t) :
    0 ≤ curve P t ∧ curve P t ≤ ∑ i, P.c i := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  · exact Finset.sum_le_sum fun i _ =>
      max_le (sub_le_self _ (mul_nonneg (P.ha i) ht)) (P.hc i)

lemma point (P : LP ι) (Q : LP κ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |curve P t - curve Q t| ≤ gap T P Q := by
  unfold gap
  refine le_ciSup (f := fun u : Set.Icc (0 : ℝ) T => |curve P u - curve Q u|)
    ?_ ⟨t, ht⟩
  refine ⟨(∑ i, P.c i) + ∑ j, Q.c j, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨a,b⟩ := bounds P u.property.1
  obtain ⟨c,d⟩ := bounds Q u.property.1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma perturb (P P' : LP ι) (R : LP κ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |curve P t - curve (extend P' R) t| ≤ noise T P P' R := by
  have e : curve (extend P' R) t = curve P' t + curve R t := by
    unfold curve
    rw [Fintype.sum_sum_type]
    rfl
  rw [e, ← sub_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold curve
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show P.c i - P.a i * t - (P'.c i - P'.a i * t) =
      P.c i - P'.c i - t * (P.a i - P'.a i) by ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  · rw [abs_of_nonneg (bounds R ht.1).1]
    exact (bounds R ht.1).2

lemma column (x r : ℝ) :
    min x (1-x) * |r| ≤ max r 0 - r*x := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right x (1-x)) h]
  · rw [abs_of_nonpos h, max_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left x (1-x)) (neg_nonneg.mpr h)]

variable {P : LP ι} {x : ι → ℝ}

lemma weak (hx : feasible P B x) (ht : 0 ≤ t) :
    (∑ i, min (x i) (1-x i) * |P.c i - P.a i*t|) ≤
      B*t + curve P t - profit P x := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    column (x i) (P.c i - P.a i*t))).trans ?_
  simp only [Finset.sum_sub_distrib, sub_mul, mul_right_comm (P.a _) t,
    ← Finset.sum_mul, curve, profit]
  linarith [mul_le_mul_of_nonneg_right hx.2 ht]

lemma margin (hx : feasible P B x) (ht : 0 ≤ t) (i : ι) :
    min (x i) (1-x i) * |P.c i - P.a i*t| ≤ B*t + curve P t - profit P x := by
  apply le_trans _ (weak hx ht)
  exact Finset.single_le_sum (f := fun j => min (x j) (1-x j) * |P.c j - P.a j*t|)
    (fun j _ => mul_nonneg (le_min (hx.1 j).1 (sub_nonneg.mpr (hx.1 j).2))
      (abs_nonneg _)) (Finset.mem_univ i)

lemma upper (hx : feasible P B x) (ht : 0 ≤ t) :
    profit P x ≤ B*t + curve P t := by
  apply sub_nonneg.mp
  exact le_trans (Finset.sum_nonneg fun j _ =>
    mul_nonneg (le_min (hx.1 j).1 (sub_nonneg.mpr (hx.1 j).2)) (abs_nonneg _))
    (weak hx ht)

lemma cert (hx : optimal P B x t) (hb : 0 < B) (hc : (∑ i, P.c i) ≤ B*T) :
    t ∈ Set.Icc (0 : ℝ) T ∧ B*t + curve P t ≤ profit P x := by
  obtain ⟨hf, α, ⟨ht, ha⟩, he⟩ := hx
  have hd : B*t + curve P t ≤ profit P x := by
    rw [he]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      max_le (by linarith [(ha i).2]) (ha i).1)
  refine ⟨⟨ht, (mul_le_mul_iff_right₀ hb).mp ?_⟩, hd⟩
  linarith [(bounds P ht).1, upper hf (le_refl (0 : ℝ)), (bounds P (le_refl (0 : ℝ))).2]

end PriceComparison

open PriceComparison

theorem OMA.solution : type_of% @OMA.S_mo_368270_c2.main := by
  intro ι κ ν _ _ _ P Q R T hT
  letI : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm (ciSup_le fun u => by simp)
      (Real.iSup_nonneg fun _ => abs_nonneg _)
  · exact Real.iSup_nonneg fun _ => abs_nonneg _
  · unfold gap
    exact iSup_congr fun _ => abs_sub_comm _ _
  · refine ciSup_le fun u => ?_
    exact (abs_sub_le _ (curve Q u) _).trans
      (add_le_add (point P Q u.property) (point Q R u.property))
  · intro P'
    exact ciSup_le fun u => perturb P P' R u.property
  intro B hb hp hq x y s t hx hy
  obtain ⟨hs, ds⟩ := cert hx hb hp
  obtain ⟨ht, dt⟩ := cert hy hb hq
  have hd : B*t + curve P t - profit P x ≤ 2 * gap T P Q := by
    linarith [(abs_le.mp (point P Q ht)).2, (abs_le.mp (point P Q hs)).1,
      upper hy.1 hs.1]
  have hm : ∀ i, P.a i * min (x i) (1 - x i) * |t - s| ≤ 2 * gap T P Q := by
    intro i
    have hn := le_min (hx.1.1 i).1 (sub_nonneg.mpr (hx.1.1 i).2)
    calc
      _ = min (x i) (1-x i) * |(P.c i - P.a i*s) - (P.c i - P.a i*t)| := by
        rw [show P.c i - P.a i*s - (P.c i - P.a i*t) = P.a i*(t-s) by ring,
          abs_mul, abs_of_nonneg (P.ha i)]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (abs_sub (P.c i - P.a i*s) (P.c i - P.a i*t)) hn
        rw [mul_add] at h
        linarith [margin hx.1 hs.1 i, margin hx.1 ht.1 i]
  refine ⟨fun z hz => (upper hz hs.1).trans ds, hm, ?_⟩
  intro i ha h0 h1
  apply (le_div_iff₀ (mul_pos ha (lt_min h0 (sub_pos.mpr h1)))).mpr
  rw [mul_comm]
  exact hm i
