import OMAStatements.S_mo_391823_c2

namespace OMA.S_mo_391823_c2
open Finset
variable {n : ℕ}

private theorem atPoint (f : Profile n) (t : P n) : eval f (point t) = f t := by
  simp [eval, point]

private theorem evaluateZ (a : P n) (w : Profile n) :
    eval (zonal a) w = border a w / scale a := by
  have h : (fun j => eval (row a j) w) =
      ∑ t, w t • (fun j => eval (row a j) (point t)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atPoint]
    unfold eval
    exact sum_congr rfl fun t _ => mul_comm _ _
  unfold eval zonal border
  rw [h]
  simp only [← Matrix.cramer_transpose_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sum_div]
  exact sum_congr rfl fun t _ => by ring

private theorem symmetryPair (f g : Profile n) :
    eval f (dual g) = eval g (dual f) := by
  unfold eval dual
  exact sum_congr rfl fun t _ => by ring

private theorem higher (a b : P n) (h : shape a < shape b) :
    eval (zonal a) (dual (zonal b)) = 0 := by
  rw [symmetryPair, evaluateZ]
  have hz : (fun j => eval (row b j) (dual (zonal a))) = (0 : Ix b → ℚ) := by
    funext j
    rw [symmetryPair, evaluateZ]
    let c := j.elim b Subtype.val
    have hc : shape a < shape c := by
      cases j with
      | none => exact h
      | some k => exact lt_trans h k.property
    have hd : border a (dual (row b j)) = 0 := by
      change ((gram a).updateRow none (gram a (some ⟨c, hc⟩))).det = 0
      exact Matrix.det_updateRow_eq_zero (by simp)
    rw [hd, zero_div]
    rfl
  unfold border
  rw [hz, ← Matrix.cramer_transpose_apply, map_zero]
  simp

private theorem orthogonal (a b : P n) (h : a ≠ b) :
    eval (zonal a) (dual (zonal b)) = 0 := by
  rcases lt_trichotomy (shape a) (shape b) with hl | he | hg
  · exact higher a b hl
  · apply False.elim
    apply h
    apply Nat.Partition.ext
    simpa [shape] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) he
  · rw [symmetryPair]
    exact higher b a hg

private theorem massPos (t : P n) : 0 < mass t := by
  unfold mass
  refine mul_pos (by positivity) (prod_pos fun i hi => ?_)
  have hi' := t.parts_pos (Multiset.mem_toFinset.mp hi)
  exact mul_pos (pow_pos (by exact_mod_cast hi') _) (by exact_mod_cast Nat.factorial_pos _)

private theorem normPos (f : Profile n) (hf : f ≠ 0) : 0 < eval f (dual f) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hf
  change f t ≠ 0 at ht
  unfold eval dual
  refine sum_pos' (fun i _ => ?_) ⟨t, mem_univ _, ?_⟩
  · rw [← mul_assoc, mul_comm (f i), mul_assoc, ← sq]
    exact mul_nonneg (massPos i).le (sq_nonneg _)
  · rw [← mul_assoc, mul_comm (f t), mul_assoc, ← sq]
    exact mul_pos (massPos t) (sq_pos_of_ne_zero ht)

private theorem evalSum {ι : Type} [Fintype ι] (c : ι → ℚ) (f : ι → Profile n)
    (w : Profile n) :
    eval (∑ i, c i • f i) w = ∑ i, c i * eval (f i) w := by
  simp only [eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem projection (B : Module.Basis (P n) ℚ (Profile n))
    (hb : ∀ a, B a = zonal a) (a : P n) (f : Profile n) :
    eval f (dual (zonal a)) = B.repr f a * eval (zonal a) (dual (zonal a)) := by
  conv_lhs => rw [← B.sum_repr f]
  rw [evalSum, sum_eq_single a]
  · rw [hb]
  · intro b _ h
    rw [hb, orthogonal b a h, mul_zero]
  · simp

end OMA.S_mo_391823_c2
open OMA.S_mo_391823_c2

theorem OMA.solution : type_of% @OMA.S_mo_391823_c2.main := by
  intro m d B hb l u
  have hn := normPos (zonal l) (hb l ▸ B.ne_zero l)
  have hp := hn.ne'
  rw [evaluateZ] at hp
  have hd : border l (dual (zonal l)) ≠ 0 := fun h => hp (by rw [h, zero_div])
  have hs : scale l ≠ 0 := fun h => hp (by rw [h, div_zero])
  have general (w : Profile d) : eval (skew B l u) w = formula l u w := by
    have he : eval (kernelProduct u w) (dual (zonal l)) =
        eval (skew B l u) w * eval (zonal l) (dual (zonal l)) := by
      unfold kernelProduct skew
      rw [evalSum, evalSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [projection B hb l]
      ring
    rw [symmetryPair, evaluateZ, evaluateZ] at he
    unfold formula
    apply (eq_div_iff hd).mpr
    field_simp at he
    exact he.symm
  refine ⟨hd, general, fun t => ?_, fun N => general (ones N)⟩
  rw [← general, atPoint]
