import OMAStatements.S_mo_490949_c2

open OMA.S_mo_490949_c2
namespace Quad490949
noncomputable section
open scoped Classical

def A : Point := (0, 0)
def B : Point := (3, 0)
def D : Point := (0, 3)
def E : Point := (2, 2)
def V : Finset Point := {A, B, D, E}
def C := convexHull ℝ (V : Set Point)

lemma corners (x : Point) : x ∈ V ↔ x = A ∨ x = B ∨ x = D ∨ x = E := by
  simp [V]

lemma size : V.card = 4 := by
  norm_num [V, A, B, D, E, Finset.card_insert_of_notMem]

lemma exposed (x : Point) (a b : ℝ)
    (h : ∀ y ∈ V, y ≠ x → a*y.1 + b*y.2 < a*x.1 + b*x.2) :
    x ∉ convexHull ℝ ((V : Set Point) \ {x}) := by
  have lin : IsLinearMap ℝ (fun y : Point => a*y.1 + b*y.2) := by
    constructor <;> intros <;> simp <;> ring
  intro hx
  exact (lt_irrefl (a*x.1 + b*x.2)) (convexHull_min (fun y hy => h y hy.1 hy.2)
    (convex_halfSpace_lt lin (a*x.1 + b*x.2)) hx)

lemma extreme : ∀ x ∈ V, x ∉ convexHull ℝ ((V : Set Point) \ {x}) := by
  intro x hx
  rcases (corners x).mp hx with rfl | rfl | rfl | rfl
  · apply exposed A (-1) (-1)
    norm_num [corners, A, B, D, E, or_imp, forall_and]
  · apply exposed B 1 0
    norm_num [corners, A, B, D, E, or_imp, forall_and]
  · apply exposed D 0 1
    norm_num [corners, A, B, D, E, or_imp, forall_and]
  · apply exposed E 1 1
    norm_num [corners, A, B, D, E, or_imp, forall_and]

lemma inside {x : Point} (h : x ∈ V) : x ∈ C := subset_convexHull ℝ (V : Set Point) h

lemma full : (interior C).Nonempty := by
  have hA : A ∈ C := inside (by simp [V])
  have hB : B ∈ C := inside (by simp [V])
  have hD : D ∈ C := inside (by simp [V])
  have cv : Convex ℝ C := convex_convexHull ℝ _
  have sub : Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1 ⊆ C := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    have u := cv hA hB (a := 1-2*x/3) (b := 2*x/3) (by linarith) (by linarith) (by ring)
    have v := cv hA hD (a := 1-2*y/3) (b := 2*y/3) (by linarith) (by linarith) (by ring)
    convert cv u v (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) using 1
    ext <;> simp [A,B,D]
  exact ⟨(1/2,1/2), interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)
    (by norm_num [Set.mem_prod])⟩

lemma boundary {x : Point} (h : x ∈ V) (hz : x.1 = 0 ∨ x.2 = 0) :
    x ∈ frontier C := by
  have sub : C ⊆ Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ) := by
    apply convexHull_min _ ((convex_Ici _).prod (convex_Ici _))
    intro y hy
    rcases (corners y).mp hy with rfl | rfl | rfl | rfl <;> norm_num [A,B,D,E,Set.mem_prod]
  refine ⟨subset_closure (inside h), fun hi => ?_⟩
  have hh := interior_mono sub hi
  rw [interior_prod_eq, interior_Ici] at hh
  exact hz.elim (fun e => (ne_of_gt hh.1) e) (fun e => (ne_of_gt hh.2) e)

def area (x y z : Point) : ℝ :=
  x.1*y.2 - x.2*y.1 + (y.1*z.2 - y.2*z.1) + (z.1*x.2 - z.2*x.1)

def good (x y z : Point) : Prop :=
  area x y z ≤ 9 ∧ (area x y z = 9 →
    x+y+z = A+B+D ∧ ({x,y,z} : Set Point) = {A,B,D})

lemma rotate {x y z : Point} (h : good x y z) : good y z x := by
  unfold good
  rw [show area y z x = area x y z by unfold area; ring,
      show y+z+x = x+y+z by abel,
      show ({y,z,x} : Set Point) = {x,y,z} by ext; simp [or_left_comm, or_comm]]
  exact h

-- Equality fixes the sum, so at most one first coordinate can attain the bound.
lemma extend (y z : Point) (h : ∀ x ∈ V, good x y z) :
    ∀ x ∈ C, good x y z := by
  suffices cv : Convex ℝ {x | good x y z} from fun _ hx => convexHull_min h cv hx
  rw [convex_iff_openSegment_subset]
  rintro x (hx : good x y z) w (hw : good w y z) _ ⟨a,b,ha,hb,hab,rfl⟩
  change good (a • x + b • w) y z
  have af : area (a • x + b • w) y z = a * area x y z + b * area w y z := by
    simp [area]
    linear_combination -(y.1*z.2-y.2*z.1) * hab
  have u := mul_le_mul_of_nonneg_left hx.1 ha.le
  have v := mul_le_mul_of_nonneg_left hw.1 hb.le
  refine ⟨by rw [af]; linarith, fun he => ?_⟩
  rw [af] at he
  have ex : area x y z = 9 := hx.1.eq_or_lt.resolve_right fun hl => by
    linarith [mul_lt_mul_of_pos_left hl ha]
  have ew : area w y z = 9 := hw.1.eq_or_lt.resolve_right fun hl => by
    linarith [mul_lt_mul_of_pos_left hl hb]
  have eq : x = w := add_right_cancel (add_right_cancel
    ((hx.2 ex).1.trans (hw.2 ew).1.symm))
  rw [eq, Convex.combo_self hab]
  exact hw.2 ew

set_option maxHeartbeats 1500000 in
lemma base : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, good x y z := by
  intro x hx y hy z hz
  rcases (corners x).mp hx with rfl | rfl | rfl | rfl <;>
    rcases (corners y).mp hy with rfl | rfl | rfl | rfl <;>
    rcases (corners z).mp hz with rfl | rfl | rfl | rfl <;>
    norm_num [good,area,A,B,D,E]
  all_goals
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma bound (x y z : Point) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    good x y z := by
  apply extend y z _ x hx
  intro u hu
  apply rotate
  apply extend u y _ z hz
  intro w hw
  apply rotate
  apply extend w u _ y hy
  intro v hv
  exact rotate (base u hu v hv w hw)

def tri : Fin 3 → Point := ![A,B,D]

lemma valid : inscribed C tri := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [tri,A,B,D]
  · intro i
    apply boundary
    · fin_cases i <;> simp [tri,V]
    · fin_cases i <;> simp [tri,A,B,D]
  · rw [twiceArea, Fin.sum_univ_three]
    change 0 < area A B D
    norm_num [area,A,B,D]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [tri,following,A,B,D]

lemma range3 (p : Fin 3 → Point) : Set.range p = {p 0,p 1,p 2} := by
  ext t
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

lemma unique3 : uniqueOptimum C 3 := by
  refine ⟨tri, valid, ?_⟩
  intro q hq
  have cl : IsClosed C := ((Finset.finite_toSet V).isCompact_convexHull ℝ).isClosed
  have mem (i : Fin 3) : q i ∈ C := cl.closure_subset (hq.2.1 i).1
  have h := bound _ _ _ (mem 0) (mem 1) (mem 2)
  have eq (p : Fin 3 → Point) : twiceArea p = area (p 0) (p 1) (p 2) := by
    rw [twiceArea, Fin.sum_univ_three]
    rfl
  have ht : twiceArea tri = 9 := by
    rw [eq]
    change area A B D = 9
    norm_num [area,A,B,D]
  rw [ht, eq q, range3 q, range3 tri]
  exact ⟨h.1, fun he => (h.2 he).2⟩

end
end Quad490949

open Quad490949 in
theorem OMA.solution : type_of% @OMA.S_mo_490949_c2.main := by
  refine ⟨C, convex_convexHull ℝ _, full, Or.inr ⟨V, size.ge, rfl, extreme, ?_⟩⟩
  intro n hn hn'
  rw [size] at hn'
  have : n = 3 := by omega
  subst n
  exact unique3
