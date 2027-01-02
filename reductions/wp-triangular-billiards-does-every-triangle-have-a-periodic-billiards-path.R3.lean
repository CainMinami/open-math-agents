import OMAStatements.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

/-!
# Four endpoint tests per bounce

Source: https://en.wikipedia.org/wiki/Triangular_billiards
-- Credit: @winsid96

Use one closed interval strictly inside each visited side. Test the four
pairs of neighboring endpoints. Affine interpolation keeps the reflected
contact inside its interval for all neighboring points. Minimize perimeter
on the compact product, allowing ties and boundary contacts.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R3

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
open Set

/-- On two adjacent legs, the unconstrained contact belongs to the chosen
closed interval. Even an endpoint minimizer must then reflect. -/
def H1 : Prop :=
  ∀ (u U N p q : Plane) (x a y b t : ℝ), u ≠ 0 → N ≠ 0 → inner ℝ N u = 0 →
    (∃ c : ℝ, U = c • u) → p = x • U + a • N → q = y • U + b • N →
    0 < a → 0 < b → 0 ≤ b*x+a*y → b*x+a*y ≤ a+b →
    (∀ z ∈ Icc (0:ℝ) 1, ‖t • U - p‖ + ‖q - t • U‖ ≤ ‖z • U - p‖ + ‖q - z • U‖) →
    ∃ r : ℝ, 0 < r ∧ q - t • U = r • reflectDir u (t • U - p)

/-- Finite conditions for a cyclic word. Each visit has a nondegenerate
interval A + [0,1] U. Write its neighbors in the local basis (U,N).
The affine identities can be checked at zero and one. The four inequalities
test the two endpoints of each neighboring interval independently. -/
def H2 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    ∃ (k : ℕ) (_hk : NeZero k) (s : Fin k → Fin 3) (A U : Fin k → Plane),
      (∀ i, s (i+1) ≠ s i) ∧
      (∀ i, U i ≠ 0 ∧ A i ∈ openSegment ℝ (v (s i+1)) (v (s i+2)) ∧
        A i + U i ∈ openSegment ℝ (v (s i+1)) (v (s i+2))) ∧
      ∀ i, let j := i+1
           let u := v (s j+2) - v (s j+1)
           (∃ c : ℝ, U j = c • u) ∧
           ∃ (N : Plane) (x a y b : ℝ →ᵃ[ℝ] ℝ), N ≠ 0 ∧ inner ℝ N u = 0 ∧
             (∀ t : ℝ, A i + t • U i - A j = x t • U j + a t • N) ∧
             (∀ t : ℝ, A (j+1) + t • U (j+1) - A j = y t • U j + b t • N) ∧
             ∀ m n : ℝ, (m = 0 ∨ m = 1) → (n = 0 ∨ n = 1) →
               0 < a m ∧ 0 < b n ∧ 0 ≤ b n*x m + a m*y n ∧
               b n*x m + a m*y n ≤ a m + b n

section

/-- Interpolate one neighbor with the other held fixed. -/
lemma interpolate (x a : ℝ →ᵃ[ℝ] ℝ) (y b : ℝ)
    (h : ∀ m : ℝ, (m = 0 ∨ m = 1) →
      0 < a m ∧ 0 ≤ b*x m + a m*y ∧ b*x m + a m*y ≤ a m + b)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < a t ∧ 0 ≤ b*x t + a t*y ∧ b*x t + a t*y ≤ a t + b := by
  have eval (f : ℝ →ᵃ[ℝ] ℝ) : f t = (1-t)*f 0 + t*f 1 := by
    simpa [AffineMap.lineMap_apply_module, smul_eq_mul] using f.apply_lineMap 0 1 t
  obtain ⟨ha,hb,hc⟩ := h 0 (Or.inl rfl)
  obtain ⟨hd,he,hf⟩ := h 1 (Or.inr rfl)
  have p := sub_nonneg.mpr ht.2
  rw [eval x, eval a]
  refine ⟨?_,?_,?_⟩
  · rcases ht.1.eq_or_lt with rfl|hp
    · simpa using ha
    exact add_pos_of_nonneg_of_pos (mul_nonneg p ha.le) (mul_pos hp hd)
  · linarith only [mul_nonneg p hb, mul_nonneg ht.1 he]
  · linarith only [mul_le_mul_of_nonneg_left hc p, mul_le_mul_of_nonneg_left hf ht.1]

lemma four_corners (x a y b : ℝ →ᵃ[ℝ] ℝ)
    (h : ∀ m n : ℝ, (m = 0 ∨ m = 1) → (n = 0 ∨ n = 1) →
      0 < a m ∧ 0 < b n ∧ 0 ≤ b n*x m + a m*y n ∧ b n*x m + a m*y n ≤ a m + b n)
    (t r : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    0 < a t ∧ 0 < b r ∧ 0 ≤ b r*x t + a t*y r ∧ b r*x t + a t*y r ≤ a t + b r := by
  have left (n : ℝ) (hn : n = 0 ∨ n = 1) :=
    interpolate x a (y n) (b n) (fun m hm =>
      ⟨(h m n hm hn).1,(h m n hm hn).2.2⟩) t ht
  have right := interpolate y b (x t) (a t) (fun n hn => by
    obtain ⟨_,h₁,h₂⟩ := left n hn
    exact ⟨(h 0 n (Or.inl rfl) hn).2.1, by linarith only [h₁], by linarith only [h₂]⟩) r hr
  exact ⟨(left 0 (Or.inl rfl)).1,right.1,by linarith only [right.2.1],
    by linarith only [right.2.2]⟩

-- Source: reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2.H2.R1.lean
-- Credit: @connoranderson
open Finset in
lemma improve_two {k : ℕ} [NeZero k] (q q' : Fin k → Plane) (i : Fin k)
    (hi : i ≠ i+1) (h : ∀ j, j ≠ i+1 → q' j = q j)
    (hp : ∑ j, ‖q (j+1) - q j‖ ≤ ∑ j, ‖q' (j+1) - q' j‖) :
    ‖q (i+1) - q i‖ + ‖q (i+1+1) - q (i+1)‖ ≤
      ‖q' (i+1) - q i‖ + ‖q (i+1+1) - q' (i+1)‖ := by
  let cost := fun (p : Fin k → Plane) j => ‖p (j+1) - p j‖
  let S := (Finset.univ.erase i).erase (i+1)
  have split (p : Fin k → Plane) : ∑ j, cost p j =
      (∑ j ∈ S, cost p j) + cost p (i+1) + cost p i := by
    rw [← sum_erase_add _ _ (Finset.mem_univ i),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hi.symm, Finset.mem_univ (i+1)⟩)]
  have eq : ∑ j ∈ S, cost q' j = ∑ j ∈ S, cost q j := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_erase.mp hj
    have hji := (mem_erase.mp hj₂).1
    unfold cost
    rw [h j hj₁, h (j+1) (fun he => hji (add_right_cancel he))]
  change ∑ j, cost q j ≤ ∑ j, cost q' j at hp
  rw [split q, split q', eq] at hp
  have hi' : i+1+1 ≠ i+1 := fun he => hi (add_right_cancel he).symm
  have ht : cost q (i+1) + cost q i ≤ cost q' (i+1) + cost q' i := by linarith
  unfold cost at ht
  rw [h _ hi, h _ hi'] at ht
  linarith


lemma minimize_box {k : ℕ} [NeZero k] (A U : Fin k → Plane) :
    ∃ x : Fin k → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧
      ∀ i, i ≠ i+1 → ∀ t ∈ Icc (0:ℝ) 1,
        let p := A i + x i • U i
        let q := A (i+1+1) + x (i+1+1) • U (i+1+1)
        let z := fun r : ℝ => A (i+1) + r • U (i+1)
        ‖z (x (i+1)) - p‖ + ‖q - z (x (i+1))‖ ≤ ‖z t - p‖ + ‖q - z t‖ := by
  let pt := fun (x : Fin k → ℝ) i => A i + x i • U i
  let cost := fun x => ∑ i, ‖pt x (i+1) - pt x i‖
  have hc : Continuous cost := by unfold cost pt; fun_prop
  have hn : (Icc (0 : Fin k → ℝ) 1).Nonempty := ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have hx' (i) : x i ∈ Icc (0:ℝ) 1 := ⟨hx.1 i,hx.2 i⟩
  refine ⟨x,hx',?_⟩
  intro i hi t ht
  let y := Function.update x (i+1) t
  have hy (j) : y j ∈ Icc (0:ℝ) 1 := by
    by_cases h : j = i+1
    · simpa [y,h] using ht
    simpa [y,h] using hx' j
  have hyy : y ∈ Icc (0 : Fin k → ℝ) 1 := ⟨fun j => (hy j).1,fun j => (hy j).2⟩
  have hg : ∀ j, j ≠ i+1 → pt y j = pt x j := by
    intro j hj
    simp only [pt, y, Function.update_of_ne hj]
  have h := improve_two (pt x) (pt y) i hi hg (hm hyy)
  simpa only [pt, y, Function.update_self] using h

/-- Every point of the closed interval avoids the vertices. -/
lemma inside (A U B C : Plane) (h₀ : A ∈ openSegment ℝ B C) (h₁ : A + U ∈ openSegment ℝ B C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    A + t • U ∈ openSegment ℝ B C := by
  have h := (convex_openSegment (𝕜 := ℝ) B C) h₀ h₁ (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t = 1 by ring)
  rwa [show (1-t) • A + t • (A+U) = A + t • U by module] at h

open scoped Fin.NatCast in
theorem criterion (contact : H1) (boxes : H2) (v : Fin 3 → Plane)
    (hv : AffineIndependent ℝ v) : HasPeriodicBilliardPath v := by
  obtain ⟨k,hk,s,A,U,hs,hin,hbox⟩ := boxes v hv
  obtain ⟨w,hw,hmin⟩ := minimize_box A U
  let q := fun i => A i + w i • U i
  have side (i) : q i ∈ openSegment ℝ (v (s i+1)) (v (s i+2)) :=
    inside _ _ _ _ (hin i).2.1 (hin i).2.2 _ (hw i)
  refine ⟨k, fun n => q (Nat.cast n), fun n => s (Nat.cast n), NeZero.pos k,
    ?_, fun i => side (Nat.cast i), ?_, ?_⟩
  · intro i
    simp only [Nat.cast_add, Fin.natCast_self, add_zero, and_self, eq_self]
  · intro i
    simpa only [Nat.cast_add, Nat.cast_one] using hs (Nat.cast i)
  intro n
  rw [show n + 2 = n+1+1 by rfl]
  simp only [Nat.cast_add, Nat.cast_one]
  let i := (Nat.cast n : Fin k)
  let j := i+1
  let u := v (s j+2) - v (s j+1)
  have hu : u ≠ 0 := sub_ne_zero.mpr <| hv.injective.ne
    ((by decide : ∀ z : Fin 3, z+2 ≠ z+1) (s j))
  obtain ⟨hpar,N,x,a,y,b,hN,horth,hp,hr,hc⟩ := hbox i
  obtain ⟨ha,hb,hl,hh⟩ := four_corners x a y b hc _ _ (hw i) (hw (j+1))
  have hi : i ≠ j := fun he => hs i (congrArg s he.symm)
  have e₁ (z : ℝ) : z • U j - (q i - A j) = A j + z • U j - q i := by abel
  have e₂ (z : ℝ) : q (j+1) - A j - z • U j = q (j+1) - (A j + z • U j) := by abel
  have h := contact u (U j) N (q i - A j) (q (j+1) - A j)
    _ _ _ _ (w j) hu hN horth hpar (hp (w i)) (hr (w (j+1))) ha hb hl hh (by
      intro z hz
      rw [e₁, e₂, e₁, e₂]
      exact hmin i hi z hz)
  rw [e₁, e₂] at h
  exact h

end

theorem main : H1 → H2 → type_of% @OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path.main := criterion

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R3
