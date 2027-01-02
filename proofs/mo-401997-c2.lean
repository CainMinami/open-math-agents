import OMAStatements.S_mo_401997_c2

noncomputable section
open MvPolynomial Module
namespace ElementaryBezout

abbrev Pt := Fin 2 → ℝ
abbrev P := MvPolynomial (Fin 2) ℝ
abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

-- Group the monomials by total degree, then by the exponent of X₀.
lemma count (n : ℕ) : 2 * finrank ℝ (V n) = (n+1)*(n+2) := by
  classical
  let S : Set (Fin 2 →₀ ℕ) := {d | d.sum (fun _ e => e) ≤ n}
  have hs (d : Fin 2 →₀ ℕ) : d ∈ S ↔ d 0 + d 1 ≤ n := by
    simp [S, Finsupp.sum_fintype, Fin.sum_univ_two]
  let e : S ≃ Σ i : Fin (n+1), Fin (i.val+1) :=
    { toFun := fun d => ⟨⟨d.val 0 + d.val 1, Nat.lt_succ_of_le ((hs _).mp d.property)⟩,
        ⟨d.val 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun ⟨i,j⟩ => ⟨Finsupp.equivFunOnFinite.symm ![j.val,i.val-j.val], by
        rw [hs]
        simp
        omega⟩
      left_inv := by
        intro d
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      right_inv := by
        rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
        change j < i+1 at hj
        have h : j + (i-j) = i := by omega
        simp [h]
        exact (Fin.heq_ext_iff (congrArg Nat.succ h)).mpr rfl }
  let := Fintype.ofEquiv _ e.symm
  change 2 * finrank ℝ (restrictSupport ℝ S) = _
  rw [finrank_eq_card_basis (basisRestrictSupport ℝ S), Fintype.card_congr e,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  suffices h : ∀ k : ℕ, 2 * (∑ i : Fin k, (i.val+1)) = k*(k+1) from h (n+1)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih]
    ring

open scoped Classical
-- Separate each pair by one coordinate and multiply the resulting linear factors.
lemma interpolation (s : Finset Pt) :
    ∃ q : s → P, ∀ i j : s, eval j.val (q i) = if i = j then 1 else 0 := by
  classical
  have sep (i j : s) : ∃ p : P, eval i.val p = 1 ∧ (i ≠ j → eval j.val p = 0) := by
    by_cases h : i = j
    · exact ⟨1, map_one _, fun hn => (hn h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (mt Subtype.ext h)
    refine ⟨(X k - C (j.val k)) * C (i.val k - j.val k)⁻¹, ?_, ?_⟩
    · simp [sub_ne_zero.mpr hk]
    · simp
  choose l hl using sep
  refine ⟨fun i => ∏ j : s, l i j, ?_⟩
  intro i j
  rw [map_prod]
  split
  · subst j
    exact Finset.prod_eq_one fun k _ => (hl i k).1
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hl i j).2 h)

def values (s : Finset Pt) (n : ℕ) : V n →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun i => (aeval i.val).toLinearMap.comp (V n).subtype

lemma atPoint {s : Finset Pt} {n : ℕ} (p : V n) (i : s) :
    values s n p i = eval i.val p.val := by
  change aeval i.val p.val = _
  rw [aeval_eq_eval]

lemma onto (s : Finset Pt) :
    ∃ b : ℕ, ∀ n ≥ b, Function.Surjective (values s n) := by
  classical
  obtain ⟨q,hq⟩ := interpolation s
  refine ⟨Finset.univ.sup (fun i => (q i).totalDegree), ?_⟩
  intro n hn y
  let t (i : s) : V n := ⟨q i, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun j => (q j).totalDegree) (Finset.mem_univ i)).trans hn)⟩
  refine ⟨∑ i : s, y i • t i, ?_⟩
  ext j
  simp [map_sum, atPoint, t, hq]

abbrev D (f g : P) (b : ℕ) := V (g.totalDegree+b) × V (f.totalDegree+b)

def combine (f g : P) (b : ℕ) : D f g b →ₗ[ℝ] V (f.totalDegree+g.totalDegree+b) :=
  let L : D f g b →ₗ[ℝ] P :=
    ((LinearMap.mulLeft ℝ f).comp (V _).subtype).coprod
      ((LinearMap.mulLeft ℝ g).comp (V _).subtype)
  L.codRestrict _ fun x => by
    apply (mem_restrictTotalDegree _ _ _).mpr
    change (f * x.1.val + g * x.2.val).totalDegree ≤ _
    have ha := (mem_restrictTotalDegree _ _ _).mp x.1.property
    have hb := (mem_restrictTotalDegree _ _ _).mp x.2.property
    apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega))

def timesPoly (f : P) (b : ℕ) : V b →ₗ[ℝ] V (f.totalDegree+b) :=
  ((LinearMap.mulLeft ℝ f).comp (V b).subtype).codRestrict _ fun x =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul f x.val).trans
      (Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp x.property) _))

-- Every relation f A + g B = 0 comes from (A,B) = (g H,-f H).
lemma relations (f g : P) (hg : g ≠ 0) (h : IsRelPrime f g) (b : ℕ) :
    finrank ℝ (LinearMap.ker (combine f g b)) ≤ finrank ℝ (V b) := by
  let T := (timesPoly g b).prod (-(timesPoly f b))
  suffices hk : LinearMap.ker (combine f g b) ≤ LinearMap.range T from
    (Submodule.finrank_mono hk).trans (LinearMap.finrank_range_le T)
  rintro ⟨a,c⟩ hx
  have he := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  change f * a.val + g * c.val = 0 at he
  have hd : g ∣ f * a.val := ⟨-c.val, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩
  obtain ⟨u,hu⟩ := h.symm.dvd_of_dvd_mul_left hd
  have du : u.totalDegree ≤ b := by
    by_cases hz : u = 0
    · simp [hz]
    have ha := (mem_restrictTotalDegree _ _ _).mp a.property
    rw [hu, totalDegree_mul_of_isDomain hg hz] at ha
    exact Nat.le_of_add_le_add_left ha
  refine ⟨⟨u,(mem_restrictTotalDegree _ _ _).mpr du⟩, Prod.ext
    (Subtype.ext hu.symm) (Subtype.ext ?_)⟩
  change -(f * u) = c.val
  apply mul_left_cancel₀ hg
  rw [hu] at he
  linear_combination -he

lemma difference (m n b : ℕ) :
    finrank ℝ (V (m+n+b)) + finrank ℝ (V b) =
    m*n + (finrank ℝ (V (n+b)) + finrank ℝ (V (m+b))) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  simp only [Nat.mul_add, count]
  ring

end ElementaryBezout

open ElementaryBezout

theorem OMA.solution : type_of% @OMA.S_mo_401997_c2.main := by
  intro f g _hf hg h s hs
  obtain ⟨b,hb⟩ := onto s
  let n := f.totalDegree + g.totalDegree + b
  have hi : LinearMap.range (combine f g b) ≤ LinearMap.ker (values s n) := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    rw [atPoint]
    change eval i.val (f * x.1.val + g * x.2.val) = 0
    simp [(hs _ i.property).1, (hs _ i.property).2]
  have he := (values s n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hb n (Nat.le_add_left _ _)), finrank_top,
    finrank_pi, Fintype.card_coe] at he
  have hc := (combine f g b).finrank_range_add_finrank_ker
  unfold D at hc
  rw [finrank_prod] at hc
  have hr := relations f g hg h b
  unfold D at hr
  have hi' := Submodule.finrank_mono hi
  have hd := difference f.totalDegree g.totalDegree b
  dsimp [n] at he hi'
  omega
