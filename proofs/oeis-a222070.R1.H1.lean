import OMAReductions.R_oeis_a222070_R1
import Mathlib

open OMA.S_oeis_a222070 MeasureTheory Filter Metric Set
open scoped Topology ENNReal
noncomputable section
namespace ESix

abbrev E := EuclideanSpace ℝ (Fin 6)

abbrev Z := Fin 5 → ℤ

def lattice : Set E := {x | ∃ (k : ℤ) (u : Z), Even (∑ i, u i) ∧
  x 0 = Real.sqrt (3/2) * k ∧
  ∀ i : Fin 5, x i.succ = Real.sqrt 2 * ((u i : ℝ) + k/2)}

lemma sqsum (d : ℤ) (w : Z) (he : Even (∑ i, w i)) (ne : d ≠ 0 ∨ ∃ i, w i ≠ 0) :
    8 ≤ 3*d^2 + ∑ i, (2*w i + d)^2 := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨i,hi⟩ := ne.resolve_left (by simp)
    have pos : 0 < ∑ j, w j ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    have aux (m : ℤ) : 2 ∣ m^2-m := by
      rcases Int.even_or_odd m with ⟨k,rfl⟩|⟨k,rfl⟩
      · exact ⟨2*k^2-k,by ring⟩
      · exact ⟨2*k^2+k,by ring⟩
    have ht : 2 ∣ ∑ i, (w i^2-w i) := Finset.dvd_sum (fun i _ => aux _)
    rw [Finset.sum_sub_distrib] at ht
    rw [even_iff_two_dvd] at he
    simp only [add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,
      mul_pow,← Finset.mul_sum]
    omega
  have dpos : 0 < d^2 := sq_pos_of_ne_zero hd
  by_cases small : -1 ≤ d ∧ d ≤ 1
  · have hs : ∑ _ : Fin 5, (1:ℤ) ≤ ∑ i, (2*w i+d)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := sq_pos_of_ne_zero (show 2*w i+d ≠ 0 by omega)
      omega
    simp at hs
    omega
  · have hs : 0 ≤ ∑ i, (2*w i+d)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have : d ≤ -2 ∨ 2 ≤ d := by omega
    rcases this with h|h <;> nlinarith

lemma separation : IsSpherePacking 6 lattice := by
  rintro x ⟨k,u,eu,x0,hx⟩ y ⟨l,v,ev,y0,hy⟩ hxy
  have eve : Even (∑ i, (u-v) i) := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    exact eu.sub ev
  have ne : k-l ≠ 0 ∨ ∃ i, (u-v) i ≠ 0 := by
    by_contra! e
    apply hxy
    have ke := sub_eq_zero.mp e.1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [x0,y0,ke]
    · rw [hx,hy,ke,show u j = v j from sub_eq_zero.mp (e.2 j)]
  have hr : 8 ≤ 3*((k:ℝ)-l)^2 + ∑ i, (2*((u i:ℝ)-v i) + ((k:ℝ)-l))^2 := by
    have a := sqsum _ _ eve ne
    simp only [Pi.sub_apply] at a
    exact_mod_cast a
  rw [EuclideanSpace.dist_eq]
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  rw [Fin.sum_univ_succ]
  have hh (i : Fin 5) :
      dist (x i.succ) (y i.succ)^2 =
      (2*((u i:ℝ)-v i) + ((k:ℝ)-l))^2/2 := by
    rw [hx,hy,Real.dist_eq,sq_abs,← mul_sub,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  simp only [hh,← Finset.sum_div]
  rw [x0,y0,Real.dist_eq,sq_abs,← mul_sub,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

def width : Fin 6 → ℝ :=
  Fin.cons (Real.sqrt (3/2)) (fun j : Fin 5 => if j = 0 then 2 * Real.sqrt 2 else Real.sqrt 2)

lemma w0 : width 0 = Real.sqrt (3/2) := rfl
lemma ws (i : Fin 5) : width i.succ = if i = 0 then 2 * Real.sqrt 2 else Real.sqrt 2 := rfl

def tile (x : E) : Set E := WithLp.ofLp ⁻¹'
  (Set.univ.pi fun i => Ico (x i) (x i + width i))

lemma tileVol (x : E) : volume (tile x) = ENNReal.ofReal (Real.sqrt 192) := by
  unfold tile
  rw [(PiLp.volume_preserving_ofLp (Fin 6)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet,Real.volume_pi_Ico]
  simp only [add_sub_cancel_left]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => show 0 ≤ width i by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [w0]; positivity
    · rw [ws]; split <;> positivity)]
  congr 1
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp only [w0,ws,Fin.succ_ne_zero,↓reduceIte]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 192)]
  norm_num

lemma cover (x : E) : ∃ y ∈ lattice, x ∈ tile y ∧ dist x y < 5 := by
  let k : ℤ := ⌊x 0 / Real.sqrt (3/2)⌋
  let z : Z := fun i => ⌊x i.succ / Real.sqrt 2 - (k:ℝ)/2⌋
  let r : ℤ := (∑ i, z i) % 2
  let w : Z := fun i => z i - if i = 0 then r else 0
  let y : E := WithLp.toLp 2 (Fin.cons (Real.sqrt (3/2) * (k:ℝ))
    (fun i => Real.sqrt 2 * ((w i : ℝ) + k/2)))
  have he : Even (∑ i, w i) := by
    simp only [w, Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ, if_true]
    rw [even_iff_two_dvd]
    unfold r
    omega
  have y0 : y 0 = Real.sqrt (3/2) * (k:ℝ) := rfl
  have hy : ∀ i : Fin 5, y i.succ = Real.sqrt 2 * ((w i : ℝ) + k/2) := fun _ => rfl
  have h0 : (0:ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg (∑ i,z i) (by decide : (2:ℤ)≠0)
  have h1 : (r:ℝ) ≤ 1 := by
    have : r ≤ (1:ℤ) := by unfold r; omega
    exact_mod_cast this
  have mem (j : Fin 6) : x j ∈ Ico (y j) (y j + width j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · have sq : (0:ℝ) < Real.sqrt (3/2) := by positivity
      have lo : (k:ℝ)*Real.sqrt (3/2) ≤ x 0 := (le_div_iff₀ sq).mp (Int.floor_le _)
      have up : x 0 < ((k:ℝ)+1)*Real.sqrt (3/2) := (div_lt_iff₀ sq).mp (Int.lt_floor_add_one _)
      rw [y0,mem_Ico,w0]
      constructor <;> linarith
    · have sq : (0:ℝ) < Real.sqrt 2 := by positivity
      have lo : ((z i : ℝ)+(k:ℝ)/2)*Real.sqrt 2 ≤ x i.succ :=
        (le_div_iff₀ sq).mp (le_sub_iff_add_le.mp (Int.floor_le _))
      have up : x i.succ < ((z i : ℝ)+1+(k:ℝ)/2)*Real.sqrt 2 :=
        (div_lt_iff₀ sq).mp (sub_lt_iff_lt_add.mp (Int.lt_floor_add_one _))
      rw [hy,ws]
      simp only [w,mem_Ico]
      split <;> push_cast <;> constructor <;> nlinarith
  refine ⟨y,⟨k,w,he,y0,hy⟩,fun i _ => mem i,?_⟩
  rw [EuclideanSpace.dist_eq,Real.sqrt_lt' (by norm_num)]
  calc
    _ ≤ ∑ i, width i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hu⟩ := mem i
      rw [Real.dist_eq,sq_abs]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith) _
    _ < _ := by
      simp only [Fin.sum_univ_succ,w0,ws,Fin.succ_ne_zero,↓reduceIte,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
      norm_num

end ESix

end

theorem OMA.solution : OMA.R_oeis_a222070_R1.H1 :=
  ⟨ESix.lattice,ESix.separation,ESix.tile,ESix.tileVol,ESix.cover⟩

