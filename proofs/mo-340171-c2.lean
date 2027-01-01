import OMAStatements.S_mo_340171_c2

/-!
The standard representation and its analytic estimates adapt @evnsnclr's
proof of mo-340171. In signature (3,2), the negative of a reflection in
the all-ones vector mixes every pair of axes. Together with diagonal sign
changes this gives irreducibility. The plane W is spanned by the two w i.
A product of two negative reflections witnesses nontriviality of its radical.
Pairing with the w i yields the two independent invariant functionals.
-/

open OMA.S_mo_340171_c2
open scoped Matrix.Norms.Elementwise ContDiff NNReal

namespace OMA.P_mo_340171_c2

open Matrix BigOperators

abbrev J := Index 3 2
abbrev V := J → ℂ

lemma cardJ : Fintype.card J = 5 := by simp

def rep : Representation ℂ (SO 3 2) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (Matrix.SpecialLinearGroup.toLin'.comp
      ((Matrix.SpecialLinearGroup.map Complex.ofRealHom).comp (SO 3 2).subtype))

lemma rep_apply (g : SO 3 2) (v : V) (i : J) :
    rep g v i = ∑ j, (matrix g i j : ℂ) * v j := rfl


noncomputable section
abbrev R := RealVectors 3 2
def signVec : J → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

def reflM (v : R) := -(1 + replicateCol Unit v *
  replicateRow Unit (fun i => -2 * signVec i * v i))

lemma refl_apply (v x : R) (i : J) :
    (reflM v *ᵥ x) i = 2 * form 3 2 v x * v i - x i := by
  rw [reflM, neg_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec]
  simp [mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_two, form, signVec]
  ring

def reflect (v : R) (hv : form 3 2 v v = 1) : SO 3 2 := by
  refine ⟨⟨reflM v, ?_⟩, ?_⟩
  · rw [reflM, det_neg, cardJ, det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, signVec]
    simp [form, Fin.sum_univ_three, Fin.sum_univ_two] at hv
    linarith
  · intro x y
    change form 3 2 (reflM v *ᵥ x) (reflM v *ᵥ y) = _
    have aux (a b : ℝ) :
        form 3 2 (fun i => a * v i - x i) (fun i => b * v i - y i) =
        a*b*form 3 2 v v - a*form 3 2 v y - b*form 3 2 v x + form 3 2 x y := by
      simp [form, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    rw [funext (refl_apply v x), funext (refl_apply v y), aux, hv]
    ring

def d (i j : J) : ℝ := if j = i then 1 else -1

def flip (i : J) : SO 3 2 := by
  refine ⟨⟨diagonal (d i), ?_⟩, ?_⟩
  · rw [det_diagonal]
    cases i with
    | inl i => fin_cases i <;> norm_num [d, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two] <;> split_ifs <;> first | contradiction | norm_num
    | inr i => fin_cases i <;> norm_num [d, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two] <;> split_ifs <;> first | contradiction | norm_num
  · intro x y
    change form 3 2 (diagonal (d i) *ᵥ x) (diagonal (d i) *ᵥ y) = form 3 2 x y
    have eq (j : J) : (diagonal (d i) *ᵥ x) j * (diagonal (d i) *ᵥ y) j = x j * y j := by
      by_cases h : j = i <;> simp [Matrix.mulVec_diagonal, d, h]
    simp only [form, eq]

lemma flip_apply (i : J) (x : V) (j : J) :
    rep (flip i) x j = (if j = i then 1 else -1) * x j := by
  change (((diagonal (d i)).map Complex.ofReal) *ᵥ x) j = _
  rw [diagonal_map Complex.ofReal_zero]
  by_cases h : j = i <;> simp [d, h, Matrix.mulVec_diagonal]

lemma irred : TopologicallyIrreducible rep := by
  refine ⟨inferInstance, ?_⟩
  intro W _ hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hxn⟩ := W.ne_bot_iff.mp h
  obtain ⟨i, hi⟩ : ∃ i : J, x i ≠ 0 := by
    by_contra! hh
    exact hxn (funext hh)
  have proj (x : V) (hx : x ∈ W) (i : J) (hi : x i ≠ 0) :
      Pi.single i (1 : ℂ) ∈ W := by
    have H := W.smul_mem ((2 * x i)⁻¹) (W.add_mem hx (hW (flip i) x hx))
    convert H using 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [flip_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp [flip_apply, hj, Pi.smul_apply, smul_eq_mul]
  have e := proj x hx i hi
  let g := reflect (fun _ => 1) (by norm_num [form, Fin.sum_univ_three, Fin.sum_univ_two])
  have all : ∀ j : J, Pi.single j (1 : ℂ) ∈ W := by
    intro j
    by_cases hji : j = i
    · exact hji.symm ▸ e
    apply proj _ (hW g _ e)
    rw [rep_apply, Finset.sum_eq_single i]
    · change (↑(reflM (fun _ => 1) j i) : ℂ) * _ ≠ 0
      cases i <;> norm_num [reflM, Matrix.mul_apply, Matrix.one_apply, hji, signVec]
    · intro k _ hk
      simp [hk]
    · simp
  apply top_unique
  intro v _
  rw [← Finset.univ_sum_single v]
  apply W.sum_mem
  intro j _
  convert W.smul_mem (v j) (all j) using 1
  ext l
  by_cases h : l = j <;> simp [Pi.smul_apply, smul_eq_mul, h]

lemma rep_cont : Continuous (fun z : SO 3 2 × V => rep z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [rep_apply]
  unfold matrix
  fun_prop

lemma rep_smooth : Smooth rep := by
  intro v l g
  refine ⟨fun A => l (fun i => ∑ j, (A i j : ℂ) * v j), ?_, ?_⟩
  · apply (l.restrictScalars ℝ).contDiff.comp
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul _ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp (contDiff_pi.mp contDiff_id i)) j)
  · exact Filter.Eventually.of_forall (fun h => congrArg l (funext fun i => (rep_apply h v i).symm))

lemma rep_growth : ModerateGrowth rep := by
  intro s hs
  obtain ⟨C, hC, hbound⟩ := s.bound_of_continuous_normedSpace hs
  let c : ℝ≥0 := ⟨5 * C, by positivity⟩
  refine ⟨c • normSeminorm ℂ V, 1, ?_, ?_⟩
  · change Continuous (fun x : V => (5 * C) * ‖x‖)
    fun_prop
  · intro g x
    have hnorm : ‖rep g x‖ ≤ 5 * ‖matrix g‖ * ‖x‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      rw [rep_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : J, ‖matrix g‖ * ‖x‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (le_trans (norm_le_pi_norm (matrix g i) j) (norm_le_pi_norm (matrix g) i))
            (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp; ring
    change s (rep g x) ≤ (1 + ‖matrix g‖ + ‖matrix g⁻¹‖) ^ 1 * ((5 * C) * ‖x‖)
    calc
      _ ≤ C * ‖rep g x‖ := hbound _
      _ ≤ C * (5 * ‖matrix g‖ * ‖x‖) := mul_le_mul_of_nonneg_left hnorm hC.le
      _ ≤ _ := by
        rw [pow_one]
        have H : ‖matrix g‖ ≤ 1 + ‖matrix g‖ + ‖matrix g⁻¹‖ := by linarith [norm_nonneg (matrix g⁻¹)]
        nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ 5 * C * ‖x‖ by positivity)]



def W : Submodule ℝ R where
  carrier := {x | x (.inl 0) = x (.inr 0) ∧ x (.inl 1) = x (.inr 1) ∧ x (.inl 2) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
    simp [a,b,c,d,e,f]
  smul_mem' := by
    rintro s x ⟨a,b,c⟩
    simp [a,b,c]

def F : Set (Submodule ℝ R) := {W}
def H := orthogonalComplement W
def w (i : Fin 2) : R := Sum.elim
  (fun j => if j = i.castSucc then 1 else 0) (fun j => if j = i then 1 else 0)

lemma win (i : Fin 2) : w i ∈ W := by
  fin_cases i <;> norm_num [w, W] <;> decide

lemma wn : w 0 ≠ 0 := by
  intro he
  have := congrFun he (.inr 0)
  simp [w] at this

lemma hiff (x : R) : x ∈ H ↔ x (.inl 0) = x (.inr 0) ∧ x (.inl 1) = x (.inr 1) := by
  constructor
  · intro h
    have a := h _ (win 0)
    have b := h _ (win 1)
    norm_num [form, Fin.sum_univ_three, Fin.sum_univ_two, w] at a b
    exact ⟨sub_eq_zero.mp a, sub_eq_zero.mp b⟩
  · rintro ⟨a,b⟩ y ⟨c,d,e⟩
    simp [form, Fin.sum_univ_three, Fin.sum_univ_two, a,b,c,d,e]

lemma wh : (W : Set R) ⊆ H := fun x hx => (hiff x).mpr ⟨hx.1,hx.2.1⟩
lemma flag (B : Set R) : B ∈ completedFlag F ↔
    B = {0} ∨ B = Set.univ ∨ B = (W : Set R) ∨ B = H := by
  simp [completedFlag, F, H]
  tauto

def z : R := Sum.elim (![0, 0, 1]) (fun _ => 0)
lemma z2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl

def u : SO 3 2 := reflect (fun _ => 1) (by norm_num [form, Fin.sum_univ_three, Fin.sum_univ_two]) *
  reflect z (by norm_num [form, Fin.sum_univ_three, Fin.sum_univ_two,z,z2])

lemma ua (x : R) (i : J) :
    act u x i = x i + 2 * (x (.inl 2) - x (.inl 0) - x (.inl 1) +
      x (.inr 0) + x (.inr 1)) - 2*x (.inl 2)*z i := by
  change ((reflM (fun _ => 1) * reflM z) *ᵥ x) i = _
  rw [← mulVec_mulVec, refl_apply]
  simp only [form, Fin.sum_univ_three, Fin.sum_univ_two, refl_apply]
  simp [z]
  ring

lemma proper : ProperFlag F := by
  have hw : ∀ x ∈ W, act u x = x := by
    rintro x ⟨a,b,c⟩
    ext i
    rw [ua, a,b,c]
    ring
  refine ⟨⟨W,rfl⟩, by simp [F], by simp [F], ?_, ?_, u, ⟨?_, ?_⟩, ?_⟩
  · simp only [F, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h => wn ((Submodule.mem_bot ℝ).mp (h ▸ win 0)), fun _ hx => wh hx⟩
  · intro h
    have hg : flip (.inl 0) ∈ parabolic F := h.symm ▸ Set.mem_univ _
    have a := (hg W rfl _ (win 0)).1
    change (diagonal (d (.inl 0)) *ᵥ w 0) (.inl 0) =
      (diagonal (d (.inl 0)) *ᵥ w 0) (.inr 0) at a
    norm_num [Matrix.mulVec_diagonal, d, w] at a
    cases a
  · rintro Y (rfl : Y = W) x hx
    rwa [hw x hx]
  · intro B hb hn
    rcases (flag B).mp hb with rfl|rfl|rfl|rfl
    · exact (hn rfl).elim
    · refine ⟨H, (flag _).mpr (by simp), Set.ssubset_univ_iff.mpr ?_, ?_⟩
      · intro he
        have h := (hiff (Sum.elim (fun _ => 1) (fun _ => 0))).mp (he.symm ▸ Set.mem_univ _)
        norm_num at h
      · intro x _
        rw [hiff]
        simp [ua, z]
    · refine ⟨{0}, (flag _).mpr (by simp), ⟨Set.singleton_subset_iff.mpr W.zero_mem, ?_⟩, ?_⟩
      · exact fun h => wn (h (win 0))
      · intro x hx
        simp [hw x hx]
    · refine ⟨W, (flag _).mpr (by simp), ⟨wh, ?_⟩, ?_⟩
      · intro h
        have hz : z ∈ H := (hiff _).mpr (by norm_num [z])
        have a := (show z ∈ W from h hz).2.2
        simp [z] at a
      · intro x hx
        obtain ⟨a,b⟩ := (hiff x).mp hx
        simp [W, ua, z, a, b]
        ring
  · intro he
    have h := ua z (.inl 0)
    rw [he] at h
    norm_num [act,z,z2] at h

lemma fixed (g : SO 3 2) (hg : g ∈ radical F) (x : R) (hx : x ∈ W) : act g x = x := by
  have hn : (W : Set R) ≠ {0} := by
    intro he
    have h : w 0 ∈ (W : Set R) := win 0
    rw [he] at h
    exact wn h
  obtain ⟨A,ha,hs,hd⟩ := hg.2 W ((flag _).mpr (by simp)) hn
  rcases (flag A).mp ha with rfl|rfl|rfl|rfl
  · exact sub_eq_zero.mp (hd x hx)
  · exact (hs.2 (Set.subset_univ _)).elim
  · exact (hs.2 (Set.Subset.refl _)).elim
  · exact (hs.2 wh).elim

def ell (i : Fin 2) : V →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (Sum.inl i.castSucc : J) : V →L[ℂ] ℂ) -
    (ContinuousLinearMap.proj (Sum.inr i : J) : V →L[ℂ] ℂ)

lemma coeff (g : SO 3 2) (hg : g ∈ radical F) (i : Fin 2) (j : J) :
    matrix g (.inl i.castSucc) j - matrix g (.inr i) j =
    (Pi.single j (1 : ℝ) : R) (.inl i.castSucc) - (Pi.single j (1 : ℝ) : R) (.inr i) := by
  have h : form 3 2 (act g (w i)) (act g (Pi.single j 1)) =
      form 3 2 (w i) (Pi.single j 1) := g.property _ _
  rw [fixed g hg _ (win i)] at h
  change form 3 2 (w i) (matrix g *ᵥ Pi.single j 1) = _ at h
  rw [Matrix.mulVec_single_one] at h
  fin_cases i <;> simpa [form, Fin.sum_univ_three, Fin.sum_univ_two, w, Matrix.col] using h

def inv (i : Fin 2) : invariantFunctionals (radical F) rep := by
  refine ⟨ell i, ?_⟩
  intro g hg x
  change rep g x (.inl i.castSucc) - rep g x (.inr i) = x (.inl i.castSucc) - x (.inr i)
  rw [rep_apply, rep_apply, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, ← Complex.ofReal_sub, coeff g hg i]
  have eval (k : J) :
      (∑ j : J, (↑((Pi.single j (1 : ℝ) : R) k) : ℂ) * x j) = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, eval]

lemma independent : LinearIndependent ℂ ![inv 0, inv 1] := by
  apply (LinearIndependent.pair_iff (R := ℂ) (x := inv 0) (y := inv 1)).mpr
  intro s t h
  have he (x : V) := congrArg (fun f : invariantFunctionals (radical F) rep => f.val x) h
  have a := he (Sum.elim (fun _ => 0) (fun j => if j = 0 then 1 else 0))
  have b := he (Sum.elim (fun _ => 0) (fun j => if j = 1 then 1 else 0))
  simp [inv,ell] at a b
  exact ⟨a,b⟩

end
end OMA.P_mo_340171_c2

open OMA.P_mo_340171_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340171_c2.main) := by
  intro h
  have hg := h 3 2 (by decide) (by decide) F proper
  have hr := hg V (by
    refine ⟨fun _ => normSeminorm ℂ V, ?_⟩
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
      comap_norm_nhds_zero]) rep rep_cont rep_smooth rep_growth (by intro k σ _ _; infer_instance) irred
  have hd := Module.finrank_le_of_rank_le hr
  have hl := independent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hl
  omega
