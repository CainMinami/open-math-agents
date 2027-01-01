import OMAStatements.S_mo_203065_c2

open OMA.S_mo_203065_c2
namespace OddLine

variable {A : Type} [Ring A] [Algebra ℂ A]

lemma obstruction (G : Grading A) (x y : G.odd)
    (hne : x.val * y.val ≠ y.val * x.val) : ¬ lifts G := by
  rintro ⟨s, hs, h⟩
  have entry (u v : G.odd) :
      s u * s v * (1 + u.val * v.val) = s (u + v) := by
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) A => m 0 0) (h u v)
    simp [Matrix.mul_apply, Fin.sum_univ_two, R, smul_eq_mul] at e
    rw [mul_add, mul_one, mul_assoc (s u) (s v), ← mul_assoc (s v),
      G.commEO _ (hs v).1 _ u.property, mul_assoc u.val, ← mul_assoc (s u) u.val]
    exact e
  have e := entry y x
  rw [add_comm y x, G.commEE _ (hs y).1 _ (hs x).1, ← entry x y] at e
  have hu (z : G.odd) : IsUnit (s z) := by
    obtain ⟨_, d, _, hd, hd'⟩ := hs z
    exact ⟨⟨s z, d, hd, hd'⟩, rfl⟩
  exact hne (add_left_cancel (((hu x).mul (hu y)).mul_left_cancel e.symm))

lemma projective (G : Grading A) (x y : A) (hx : x ∈ G.odd) (hy : y ∈ G.odd) :
    evenUnit G (1 + x * y) ∧ R x * R y = (1 + x * y) • R (x + y) := by
  have a : x * y * x = 0 := by
    rw [mul_assoc, G.anti y hy x hx, mul_neg, ← mul_assoc, G.sq x hx, zero_mul, neg_zero]
  have b : x * y * y = 0 := by rw [mul_assoc, G.sq y hy, mul_zero]
  have c : x * y * (x * y) = 0 := by rw [← mul_assoc, a, zero_mul]
  have d := G.oo x hx y hy
  constructor
  · refine ⟨G.even.add_mem G.unit_mem d, 1 - x * y, G.even.sub_mem G.unit_mem d, ?_, ?_⟩
    · rw [add_mul, one_mul, mul_sub, mul_one, c, sub_zero, sub_add_cancel]
    · rw [sub_mul, one_mul, mul_add, mul_one, c, add_zero, add_sub_cancel_right]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, add_mul, mul_add, a, b, add_comm]

/- Left multiplication in the exterior algebra on two generators,
   in the ordered basis 1, e₁, e₂, e₁e₂. -/
abbrev T := Matrix (Fin 4) (Fin 4) ℂ
def E (a b : ℂ) : T := !![a,0,0,0; 0,a,0,0; 0,0,a,0; b,0,0,a]
def O (a b : ℂ) : T := !![0,0,0,0; a,0,0,0; b,0,0,0; 0,-b,a,0]


def ev : Submodule ℂ T where
  carrier := {m | ∃ a b, m = E a b}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c, b+d, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  smul_mem' := by
    rintro t _ ⟨a,b,rfl⟩
    refine ⟨t*a, t*b, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]

def od : Submodule ℂ T where
  carrier := {m | ∃ a b, m = O a b}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [O]
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a+c, b+d, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [O, add_comm]
  smul_mem' := by
    rintro t _ ⟨a,b,rfl⟩
    refine ⟨t*a, t*b, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [O]

lemma ee (a b c d : ℂ) : E a b * E c d = E (a*c) (a*d+b*c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E, Matrix.mul_apply, Fin.sum_univ_succ]; ring

lemma eo (a b c d : ℂ) : E a b * O c d = O (a*c) (a*d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E, O, Matrix.mul_apply, Fin.sum_univ_succ]

lemma oe (a b c d : ℂ) : O c d * E a b = O (a*c) (a*d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E, O, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma oo (a b c d : ℂ) : O a b * O c d = E 0 (a*d-b*c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E, O, Matrix.mul_apply, Fin.sum_univ_succ]; ring

lemma eZero : E 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E]

def exterior : Grading T where
  even := ev
  odd := od
  separate := by
    rintro _ ⟨a,b,rfl⟩ ⟨c,d,h⟩
    have ha : a = 0 := congrArg (fun m : T => m 0 0) h
    have hb : b = 0 := congrArg (fun m : T => m 3 0) h
    rw [ha,hb,eZero]
  unit_mem := by
    refine ⟨1,0,?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  ee := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    exact ⟨_,_,ee a b c d⟩
  eo := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    exact ⟨_,_,eo a b c d⟩
  oo := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    exact ⟨_,_,oo a b c d⟩
  commEE := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    rw [ee,ee]; congr 1 <;> ring
  commEO := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    rw [eo,oe]
  anti := by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    rw [oo,oo]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]; ring
  sq := by
    rintro _ ⟨a,b,rfl⟩
    rw [oo, mul_comm a b, sub_self, eZero]

lemma witness : ¬ lifts exterior := by
  apply obstruction exterior ⟨O 1 0, 1, 0, rfl⟩ ⟨O 0 1, 0, 1, rfl⟩
  change O 1 0 * O 0 1 ≠ O 0 1 * O 1 0
  rw [oo,oo]
  intro h
  have e := congrArg (fun m : T => m 3 0) h
  change (1 : ℂ) * 1 - 0 * 0 = 0 * 0 - 1 * 1 at e
  norm_num at e

end OddLine

theorem OMA.solution : type_of% @OMA.S_mo_203065_c2.main := by
  intro A _ _
  refine ⟨?_, ?_, OddLine.exterior, OddLine.witness⟩
  · intro B _ _ f x
    ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · intro G
    have h0 : R (0 : A) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R]
    refine ⟨h0, ?_, fun x y => OddLine.projective G _ _ x.property y.property⟩
    intro x
    constructor
    · rw [(OddLine.projective G _ _ x.property (G.odd.neg_mem x.property)).2,
        mul_neg, G.sq _ x.property, neg_zero, add_zero, one_smul, add_neg_cancel, h0]
    · rw [(OddLine.projective G _ _ (G.odd.neg_mem x.property) x.property).2,
        neg_mul, G.sq _ x.property, neg_zero, add_zero, one_smul, neg_add_cancel, h0]
