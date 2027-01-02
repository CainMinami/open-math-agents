import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1

-- Reduction knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1 of step knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1

open Filter Topology Real Finset OMA.S_knotted_polygon_growth_rate_equals_unknot
open OMA.R_knotted_polygon_growth_rate_equals_unknot_R2 (poly_finite direction_injective)
open OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1 (log_penalty)

-- Generation by individual switches. The intermediate representatives x,y
-- can have arbitrary common length m. This induction principle concerns
-- knot types only, with no asymptotics or counting hypotheses.
def H1 : Prop :=
  ∀ P : (d : ℕ) → (Fin d → Fin 3 → ℤ) → Prop, P 4 square →
    (∀ (d e m : ℕ) (q : Fin d → Fin 3 → ℤ) (r : Fin e → Fin 3 → ℤ)
       (x y : Fin m → Fin 3 → ℤ) (i j : Fin m),
       q ∈ polygons d → r ∈ polygons e → x ∈ polygons m → y ∈ polygons m →
       AmbientIsotopic (curve x) (curve q) → AmbientIsotopic (curve y) (curve r) →
       (∀ l, x (finRotate m l) - x l =
         y (finRotate m (Equiv.swap i j l)) - y (Equiv.swap i j l)) →
       P e r → P d q) →
    ∀ d q, q ∈ polygons d → P d q

-- Frequency for just one switch. Count sources, never the number of
-- witnesses. The pair of positions and the target can vary with the source.
def H2 : Prop :=
  ∀ (d e m : ℕ) (q : Fin d → Fin 3 → ℤ) (r : Fin e → Fin 3 → ℤ)
    (x y : Fin m → Fin 3 → ℤ) (i j : Fin m),
    q ∈ polygons d → r ∈ polygons e → x ∈ polygons m → y ∈ polygons m →
    AmbientIsotopic (curve x) (curve q) → AmbientIsotopic (curve y) (curve r) →
    (∀ l, x (finRotate m l) - x l =
      y (finRotate m (Equiv.swap i j l)) - y (Equiv.swap i j l)) →
    ∀ a : ℝ, 0 < a → ∀ᶠ k : ℕ in atTop,
      let n := 4*k
      (knotCount n q : ℝ) ≤ exp (a*k) *
        ({w ∈ polygons n | AmbientIsotopic (curve w) (curve q) ∧
          ∃ v ∈ polygons n, AmbientIsotopic (curve v) (curve r) ∧
          ∃ u t : Fin n, ∀ l, w (finRotate n l) - w l =
            v (finRotate n (Equiv.swap u t l)) - v (Equiv.swap u t l)}.ncard : ℝ)

-- A target and two positions recover the entire source direction word.
-- Rooting then recovers all the vertices, by direction_injective.
theorem recovery (n d e : ℕ) (q : Fin d → Fin 3 → ℤ) (r : Fin e → Fin 3 → ℤ) :
    {w ∈ polygons n | AmbientIsotopic (curve w) (curve q) ∧
      ∃ v ∈ polygons n, AmbientIsotopic (curve v) (curve r) ∧
      ∃ u t : Fin n, ∀ l, w (finRotate n l) - w l =
        v (finRotate n (Equiv.swap u t l)) - v (Equiv.swap u t l)}.ncard
      ≤ knotCount n r * (n*n) := by
  classical
  let T := {v ∈ polygons n | AmbientIsotopic (curve v) (curve r)}
  let S := {w ∈ polygons n | AmbientIsotopic (curve w) (curve q) ∧
      ∃ v ∈ polygons n, AmbientIsotopic (curve v) (curve r) ∧
      ∃ u t : Fin n, ∀ l, w (finRotate n l) - w l =
        v (finRotate n (Equiv.swap u t l)) - v (Equiv.swap u t l)}
  have ht : T.Finite := (poly_finite n).subset (fun _ h => h.1)
  let : Finite T := ht.to_subtype
  let decode (z : T × Fin n × Fin n) (l : Fin n) :=
    let a := Equiv.swap z.2.1 z.2.2 l
    z.1.val (finRotate n a) - z.1.val a
  have enc (w : S) : ∃ z : T × Fin n × Fin n,
      ∀ l, w.val (finRotate n l) - w.val l = decode z l := by
    obtain ⟨v,hv,hrt,u,t,h⟩ := w.property.2.2
    exact ⟨(⟨v,hv,hrt⟩,u,t),h⟩
  choose f hf using enc
  have inj : Function.Injective f := by
    intro w w' he
    apply Subtype.ext
    apply direction_injective w.property.1 w'.property.1
    funext l
    exact (hf w l).trans ((congrArg (fun z => decode z l) he).trans (hf w' l).symm)
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at hc
  exact hc

-- The counting loss is polynomial even for edges arbitrarily far apart.
theorem pay (a : ℝ) (ha : 0 < a) : ∀ᶠ k : ℕ in atTop,
    ∀ P R : ℕ, (P : ℝ) ≤ exp (a/4*k) * ((R : ℝ) * ((4*(k:ℝ))*(4*k))) →
      log (P:ℝ) - log (R:ℝ) ≤ a/2*k := by
  filter_upwards [eventually_gt_atTop 0,
    log_penalty.eventually (gt_mem_nhds (show (0:ℝ) < a/8 by positivity))] with k hk he
  intro P R h
  have hk' : (0:ℝ) < k := by positivity
  by_cases hz : P = 0
  · rw [hz, Nat.cast_zero, log_zero]
    have hr := Real.log_natCast_nonneg R
    have ht : 0 ≤ a/2*(k:ℝ) := by positivity
    linarith
  have hpos : (0:ℝ) < P := by positivity
  have hr : R ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have v : log (4*(k:ℝ)) ≤ a/8*k := by
    apply le_trans (log_le_log (by positivity) (show 4*(k:ℝ) ≤ 32*k by linarith))
    exact ((div_lt_iff₀ hk').mp he).le
  have t := log_le_log hpos h
  rw [log_mul (by positivity) (by positivity), log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at t
  linarith

theorem main : H1 → H2 → OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1.H2 := by
  intro gen freq
  let P := fun (d : ℕ) (q : Fin d → Fin 3 → ℤ) =>
    ∀ a : ℝ, 0 < a → ∀ᶠ k : ℕ in atTop,
      log (knotCount (4*k) q : ℝ) - log (knotCount (4*k) square : ℝ) ≤ a*k
  have init : P 4 square := by
    intro a ha
    filter_upwards with k
    rw [sub_self]
    positivity
  have all : ∀ d q, q ∈ polygons d → P d q := by
    apply gen P init
    intro d e m q r x y i j hq hr hx hy hxq hyr he ih a ha
    filter_upwards [freq d e m q r x y i j hq hr hx hy hxq hyr he (a/4) (by positivity),
      pay a ha, ih (a/2) (by positivity)] with k h hp ht
    have hc := Nat.cast_le (α := ℝ) |>.mpr (recovery (4*k) d e q r)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hc
    have v := hp (knotCount (4*k) q) (knotCount (4*k) r)
      (h.trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le))
    linarith
  intro d q hq a ha
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [all d q hq a ha] with k hk
  refine ⟨1,le_rfl,?_⟩
  have eq : 2*((0+2)*k) = 4*k := by omega
  simp [Finset.range_one]
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
  rw [eq]
  exact sub_le_iff_le_add.mp hk

end OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1
