import OMAStatements.S_mo_452952
import Mathlib
-- Credit: @pankajarm
-- Disproof: no closed necklace of nicely intersecting prisms exists for any n.
-- Normalising frames by the gluing faces, each step multiplies the linear frame by
-- R_c * G0 * D with c in {1,2}; tracking one row of the relative frame over Z[sqrt 3]
-- shows its 2-adic denominator grows by exactly one per step, so the frame never closes.
open OMA.S_mo_452952
open scoped RealInnerProductSpace

namespace X220N

noncomputable def vv (a b c : ℝ) : E3 := !₂[a, b, c]

@[simp] lemma vv0 (a b c : ℝ) : vv a b c 0 = a := by simp [vv]
@[simp] lemma vv1 (a b c : ℝ) : vv a b c 1 = b := by simp [vv]
@[simp] lemma vv2 (a b c : ℝ) : vv a b c 2 = c := by simp [vv]

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

lemma nsq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma inn (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma s3p : 0 < √3 := by positivity

noncomputable def mkL (f : E3 → E3) (hl : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (c : ℝ) x, f (c • x) = c • f x) (hn : ∀ x, ‖f x‖ ^ 2 = ‖x‖ ^ 2) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨⟨⟨f, hl⟩, hs⟩, fun x => by
      have := hn x
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this⟩ rfl

lemma mkL_apply (f : E3 → E3) hl hs hn x : mkL f hl hs hn x = f x := rfl

noncomputable def mkA (L : E3 ≃ₗᵢ[ℝ] E3) (b : E3) : E3 ≃ᵃⁱ[ℝ] E3 :=
  L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E3 b)

lemma mkA_apply (L : E3 ≃ₗᵢ[ℝ] E3) (b x : E3) : mkA L b x = b + L x := rfl

noncomputable def R1f (x : E3) : E3 := vv (-x 0 / 2 - √3 / 2 * x 1) (√3 / 2 * x 0 - x 1 / 2) (x 2)
noncomputable def R2f (x : E3) : E3 := vv (-x 0 / 2 + √3 / 2 * x 1) (-(√3 / 2) * x 0 - x 1 / 2) (x 2)
noncomputable def Gf (x : E3) : E3 := vv (x 2) (-x 1) (x 0)
noncomputable def sgn (b : Bool) : ℝ := if b then -1 else 1
noncomputable def Df (s t : Bool) (x : E3) : E3 := vv (sgn s * x 0) (x 1) (sgn t * x 2)

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

noncomputable def R1 : E3 ≃ₗᵢ[ℝ] E3 := mkL R1f
  (fun x y => ext3 (by simp [R1f]; ring) (by simp [R1f]; ring) (by simp [R1f]))
  (fun c x => ext3 (by simp [R1f]; ring) (by simp [R1f]; ring) (by simp [R1f]))
  (fun x => by rw [nsq, nsq]; simp [R1f]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
noncomputable def R2 : E3 ≃ₗᵢ[ℝ] E3 := mkL R2f
  (fun x y => ext3 (by simp [R2f]; ring) (by simp [R2f]; ring) (by simp [R2f]))
  (fun c x => ext3 (by simp [R2f]; ring) (by simp [R2f]; ring) (by simp [R2f]))
  (fun x => by rw [nsq, nsq]; simp [R2f]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
noncomputable def Gl : E3 ≃ₗᵢ[ℝ] E3 := mkL Gf
  (fun x y => ext3 (by simp [Gf]) (by simp [Gf]; ring) (by simp [Gf]))
  (fun c x => ext3 (by simp [Gf]) (by simp [Gf]) (by simp [Gf]))
  (fun x => by rw [nsq, nsq]; simp [Gf]; ring)
noncomputable def Dl (s t : Bool) : E3 ≃ₗᵢ[ℝ] E3 := mkL (Df s t)
  (fun x y => ext3 (by simp [Df]; ring) (by simp [Df]) (by simp [Df]; ring))
  (fun c x => ext3 (by simp [Df]; ring) (by simp [Df]) (by simp [Df]; ring))
  (fun x => by
    rw [nsq, nsq]; simp [Df]
    have h1 := sgn_sq s; have h2 := sgn_sq t
    linear_combination (x 0 ^ 2) * h1 + (x 2 ^ 2) * h2)

noncomputable def Rl : Fin 3 → E3 ≃ₗᵢ[ℝ] E3
  | 0 => LinearIsometryEquiv.refl ℝ E3
  | 1 => R1
  | 2 => R2

noncomputable def tr : Fin 3 → E3
  | 0 => vv 0 0 0
  | 1 => vv 1 0 0
  | 2 => vv (1 / 2) (√3 / 2) 0

noncomputable def rho (k : Fin 3) : E3 ≃ᵃⁱ[ℝ] E3 := mkA (Rl k) (tr k)
noncomputable def dlt (s t : Bool) : E3 ≃ᵃⁱ[ℝ] E3 :=
  mkA (Dl s t) (vv (if s then 1 else 0) 0 (if t then 1 else 0))


lemma img_eq (e : E3 ≃ᵃⁱ[ℝ] E3) (S T : Set E3) (h : ∀ x, e x ∈ T ↔ x ∈ S) : e '' S = T := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx
  · intro hy; exact ⟨e.symm y, (h _).1 (by simpa using hy), by simp⟩

lemma rho1_c (x : E3) : rho 1 x = vv (1 - x 0 / 2 - √3 / 2 * x 1) (√3 / 2 * x 0 - x 1 / 2) (x 2) := by
  apply ext3 <;> simp [rho, mkA_apply, Rl, R1, mkL_apply, R1f, tr] <;> ring
lemma rho2_c (x : E3) : rho 2 x = vv (1/2 - x 0 / 2 + √3 / 2 * x 1) (√3/2 - √3 / 2 * x 0 - x 1 / 2) (x 2) := by
  apply ext3 <;> simp [rho, mkA_apply, Rl, R2, mkL_apply, R2f, tr] <;> ring
lemma rho0_c (x : E3) : rho 0 x = x := by
  apply ext3 <;> simp [rho, mkA_apply, Rl, tr]

lemma mem_prism (x : E3) : x ∈ prism ↔
    0 ≤ x 1 ∧ x 1 ≤ √3 * x 0 ∧ x 1 ≤ √3 * (1 - x 0) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := Iff.rfl

lemma k3 (y : ℝ) : √3 * (√3 * y) = 3 * y := by rw [← mul_assoc, s3]

lemma rho1_prism (x : E3) : rho 1 x ∈ prism ↔ x ∈ prism := by
  rw [rho1_c, mem_prism, mem_prism]; simp only [vv0, vv1, vv2]
  have := k3 (x 0); have := k3 (x 1); have := s3p
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, d, e⟩

lemma rho2_prism (x : E3) : rho 2 x ∈ prism ↔ x ∈ prism := by
  rw [rho2_c, mem_prism, mem_prism]; simp only [vv0, vv1, vv2]
  have := k3 (x 0); have := k3 (x 1); have := s3p
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, d, e⟩

lemma rho_prism (k : Fin 3) (x : E3) : rho k x ∈ prism ↔ x ∈ prism := by
  fin_cases k
  · simp [rho0_c]
  · exact rho1_prism x
  · exact rho2_prism x

lemma mem_F0 (x : E3) : x ∈ squareFace 0 ↔ x ∈ prism ∧ x 1 = 0 := Iff.rfl
lemma mem_F1 (x : E3) : x ∈ squareFace 1 ↔ x ∈ prism ∧ x 1 = √3 * (1 - x 0) := Iff.rfl
lemma mem_F2 (x : E3) : x ∈ squareFace 2 ↔ x ∈ prism ∧ x 1 = √3 * x 0 := Iff.rfl

lemma rho_face (k : Fin 3) (x : E3) : rho k x ∈ squareFace k ↔ x ∈ squareFace 0 := by
  have := k3 (x 0); have := k3 (x 1); have := s3p
  fin_cases k
  · simp [rho0_c]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [mem_F1, mem_F0, rho1_prism, rho1_c]; simp only [vv0, vv1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by nlinarith⟩
    · rintro ⟨a, b⟩; exact ⟨a, by nlinarith⟩
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [mem_F2, mem_F0, rho2_prism, rho2_c]; simp only [vv0, vv1]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by nlinarith⟩
    · rintro ⟨a, b⟩; exact ⟨a, by nlinarith⟩

lemma dlt_c (s t : Bool) (x : E3) : dlt s t x =
    vv ((if s then 1 else 0) + sgn s * x 0) (x 1) ((if t then 1 else 0) + sgn t * x 2) := by
  apply ext3 <;> simp [dlt, mkA_apply, Dl, mkL_apply, Df]

lemma dlt_prism (s t : Bool) (x : E3) : dlt s t x ∈ prism ↔ x ∈ prism := by
  rw [dlt_c, mem_prism, mem_prism]; simp only [vv0, vv1, vv2]
  cases s <;> cases t <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma Gl_c (x : E3) : Gl x = vv (x 2) (-x 1) (x 0) := rfl

lemma aff (Y : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : Y x = Y.linearIsometryEquiv x + Y 0 := by
  have := Y.map_vadd 0 x
  simpa using this

lemma lin3 (L : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    L x = x 0 • L (vv 1 0 0) + x 1 • L (vv 0 1 0) + x 2 • L (vv 0 0 1) := by
  have : x = x 0 • vv 1 0 0 + x 1 • vv 0 1 0 + x 2 • vv 0 0 1 := by
    apply ext3 <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul]

lemma F0_bd (x : E3) (h : x ∈ squareFace 0) : x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  obtain ⟨⟨a, b, c, d, e⟩, f⟩ := h
  have := s3p
  refine ⟨f, ?_, ?_, d, e⟩
  · rw [f] at b; by_contra h; push Not at h; nlinarith
  · rw [f] at c; by_contra h; push Not at h; nlinarith

lemma core0 (Y : E3 ≃ᵃⁱ[ℝ] E3) (ha : ∀ x ∈ squareFace 0, Y x ∈ squareFace 0)
    (hb : ∀ x ∈ prism, Y x ∈ prism → Y x ∈ squareFace 0)
    (hc : ⟪vv 0 0 1, Y.linearIsometryEquiv (vv 0 0 1)⟫ = 0) :
    ∃ s t : Bool, ∀ x, Y x = Gl (dlt s t x) := by
  set L := Y.linearIsometryEquiv with hL
  have hY : ∀ x, Y x = x 0 • L (vv 1 0 0) + x 1 • L (vv 0 1 0) + x 2 • L (vv 0 0 1) + Y 0 := by
    intro x; rw [aff Y x, lin3]
  set u := L (vv 1 0 0) with hu
  set w := L (vv 0 1 0) with hw
  set z := L (vv 0 0 1) with hz
  set o := Y 0 with ho
  have ip : ∀ a b : E3, ⟪L a, L b⟫ = ⟪a, b⟫ := fun a b => L.inner_map_map a b
  have uu := ip (vv 1 0 0) (vv 1 0 0); have ww := ip (vv 0 1 0) (vv 0 1 0)
  have zz := ip (vv 0 0 1) (vv 0 0 1); have uw := ip (vv 1 0 0) (vv 0 1 0)
  have uz := ip (vv 1 0 0) (vv 0 0 1); have wz := ip (vv 0 1 0) (vv 0 0 1)
  rw [← hu, ← hw, ← hz] at *
  simp only [inn, vv0, vv1, vv2] at uu ww zz uw uz wz hc
  have mem0 : ∀ x : E3, x ∈ squareFace 0 → x ∈ squareFace 0 := fun x h => h
  have pO := F0_bd _ (ha (vv 0 0 0) ⟨by rw [mem_prism]; simp, by simp⟩)
  have pA := F0_bd _ (ha (vv 1 0 0) ⟨by rw [mem_prism]; simp, by simp⟩)
  have pB := F0_bd _ (ha (vv 0 0 1) ⟨by rw [mem_prism]; simp, by simp⟩)
  have pC := F0_bd _ (ha (vv 1 0 1) ⟨by rw [mem_prism]; simp, by simp⟩)
  rw [hY] at pO pA pB pC
  simp only [vv0, vv1, vv2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at pO pA pB pC
  norm_num at pO pA pB pC uu ww zz uw uz wz hc
  clear_value u w z o
  clear ip hu hw hz ho hL
  obtain ⟨o1, o0a, o0b, o2a, o2b⟩ := pO
  obtain ⟨u1, -, -, u2a, u2b⟩ := pA
  obtain ⟨z1, z0a, z0b, -, -⟩ := pB
  have u1' : u 1 = 0 := by linarith
  have z1' : z 1 = 0 := by linarith
  have zsq : z 0 * z 0 = 1 := by rw [z1', hc] at zz; linarith
  have u0 : u 0 = 0 := by
    have h' : u 0 * z 0 = 0 := by rw [u1', z1', hc] at uz; linarith
    calc u 0 = u 0 * (z 0 * z 0) := by rw [zsq, mul_one]
      _ = (u 0 * z 0) * z 0 := by ring
      _ = 0 := by rw [h', zero_mul]
  have w0 : w 0 = 0 := by
    have h' : w 0 * z 0 = 0 := by rw [z1', hc] at wz; linarith
    calc w 0 = w 0 * (z 0 * z 0) := by rw [zsq, mul_one]
      _ = (w 0 * z 0) * z 0 := by ring
      _ = 0 := by rw [h', zero_mul]
  have usq : u 2 * u 2 = 1 := by rw [u0, u1'] at uu; linarith
  have w2 : w 2 = 0 := by
    have : w 2 * u 2 = 0 := by rw [u0, u1'] at uw; linarith
    calc w 2 = w 2 * (u 2 * u 2) := by rw [usq, mul_one]
      _ = (w 2 * u 2) * u 2 := by ring
      _ = 0 := by rw [this, zero_mul]
  have wsq : w 1 * w 1 = 1 := by rw [w0, w2] at ww; linarith
  have hz0 : (z 0 = 1 ∧ o 0 = 0) ∨ (z 0 = -1 ∧ o 0 = 1) := by
    have : (z 0 - 1) * (z 0 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hu2 : (u 2 = 1 ∧ o 2 = 0) ∨ (u 2 = -1 ∧ o 2 = 1) := by
    have : (u 2 - 1) * (u 2 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hw1 : w 1 = -1 := by
    have : (w 1 - 1) * (w 1 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      have hp : vv (1/2) (1/4) (1/2) ∈ prism := by
        rw [mem_prism]; simp only [vv0, vv1, vv2]
        have : (1:ℝ) < √3 := by
          rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        refine ⟨by norm_num, by linarith, by linarith, by norm_num, by norm_num⟩
      have hYp : Y (vv (1/2) (1/4) (1/2)) = vv (1/2) (1/4) (1/2) := by
        have hw1 : w 1 = 1 := by linarith
        rw [hY]
        rcases hz0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          apply ext3 <;> simp [h1, h2, h3, h4, hw1, u0, w0, w2, u1', z1', hc, o1] <;> norm_num
      have := hb _ hp (by rw [hYp]; exact hp)
      rw [hYp] at this
      have := this.2; simp at this
    · linarith
  refine ⟨decide (o 2 = 1), decide (o 0 = 1), fun x => ?_⟩
  rw [hY, Gl_c, dlt_c]
  rcases hz0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    apply ext3 <;> simp [h1, h2, h3, h4, hw1, u0, w0, w2, u1', z1', hc, o1, sgn] <;> ring

lemma rho_2 (k : Fin 3) (x : E3) : rho k x 2 = x 2 := by
  fin_cases k
  · simp [rho0_c]
  · simp [rho1_c]
  · simp [rho2_c]

lemma rho_e2 (k : Fin 3) : rho k (vv 0 0 1) - rho k 0 = vv 0 0 1 := by
  fin_cases k
  · simp [rho0_c]
  · apply ext3 <;> simp [rho1_c]
  · apply ext3 <;> simp [rho2_c]

lemma axis_eq : axisDir = vv 0 0 1 := by
  apply ext3 <;> simp [axisDir]

lemma coreG (g h : E3 ≃ᵃⁱ[ℝ] E3) (i i' : Fin 3)
    (H1 : g '' prism ∩ h '' prism ⊆ g '' squareFace i)
    (H2 : h '' squareFace i' ⊆ g '' squareFace i)
    (H3 : ⟪g.linearIsometryEquiv axisDir, h.linearIsometryEquiv axisDir⟫ = 0) :
    ∃ s t : Bool, ∀ x, h (rho i' x) = g (rho i (Gl (dlt s t x))) := by
  set Y : E3 ≃ᵃⁱ[ℝ] E3 := ((rho i').trans h).trans (g.symm.trans (rho i).symm) with hYd
  have hYx : ∀ x, Y x = (rho i).symm (g.symm (h (rho i' x))) := fun x => rfl
  have back : ∀ y, y ∈ squareFace i → (rho i).symm y ∈ squareFace 0 := by
    intro y hy; rw [← rho_face i]; simpa using hy
  have ha : ∀ x ∈ squareFace 0, Y x ∈ squareFace 0 := by
    intro x hx
    rw [hYx]; apply back
    have h1 : h (rho i' x) ∈ g '' squareFace i := H2 ⟨_, (rho_face i' x).2 hx, rfl⟩
    obtain ⟨z, hz, hz'⟩ := h1
    rw [← hz']; simpa using hz
  have hb : ∀ x ∈ prism, Y x ∈ prism → Y x ∈ squareFace 0 := by
    intro x hx hYp
    rw [hYx] at hYp ⊢; apply back
    have hy : g.symm (h (rho i' x)) ∈ prism := by
      have := (rho_prism i ((rho i).symm (g.symm (h (rho i' x))))).2 hYp
      simpa using this
    have h1 : h (rho i' x) ∈ g '' squareFace i :=
      H1 ⟨⟨_, hy, by simp⟩, ⟨_, (rho_prism i' x).2 hx, rfl⟩⟩
    obtain ⟨z, hz, hz'⟩ := h1
    rw [← hz']; simpa using hz
  have hc : ⟪vv 0 0 1, Y.linearIsometryEquiv (vv 0 0 1)⟫ = 0 := by
    have e1 : Y.linearIsometryEquiv (vv 0 0 1) = Y (vv 0 0 1) - Y 0 := by
      have := Y.map_vsub (vv 0 0 1) 0; simpa using this
    have e2 : h (rho i' (vv 0 0 1)) - h (rho i' 0) = h.linearIsometryEquiv (vv 0 0 1) := by
      have := h.map_vsub (rho i' (vv 0 0 1)) (rho i' 0)
      rw [vsub_eq_sub, rho_e2] at this; simpa using this.symm
    set a := h (rho i' (vv 0 0 1))
    set b := h (rho i' 0)
    have e3 : g.linearIsometryEquiv (g.symm a - g.symm b) = a - b := by
      have := g.map_vsub (g.symm a) (g.symm b); simpa using this
    have e4 : ⟪g.linearIsometryEquiv (vv 0 0 1), g.linearIsometryEquiv (g.symm a - g.symm b)⟫ = 0 := by
      rw [e3, e2, ← axis_eq]; exact H3
    rw [LinearIsometryEquiv.inner_map_map] at e4
    rw [e1, hYx, hYx, inn]; rw [inn] at e4
    have r1 : ∀ y, ((rho i).symm y) 2 = y 2 := by
      intro y; have := rho_2 i ((rho i).symm y); simp at this; exact this.symm
    simp only [vv0, vv1, vv2, PiLp.sub_apply] at e4 ⊢
    rw [r1, r1]; linarith
  obtain ⟨s, t, hst⟩ := core0 Y ha hb hc
  refine ⟨s, t, fun x => ?_⟩
  have := hst x
  rw [hYx] at this
  have := congrArg (fun y => g (rho i y)) this
  simpa using this

lemma Rl_comp (a c : Fin 3) (w : E3) : Rl a (Rl c w) = Rl (a + c) w := by
  have := k3 (w 0); have := k3 (w 1)
  fin_cases a <;> fin_cases c <;>
    apply ext3 <;> simp [Rl, R1, R2, mkL_apply, R1f, R2f] <;> linarith

lemma rho_sub (k : Fin 3) (a b : E3) : rho k a - rho k b = Rl k (a - b) := by
  simp only [rho, mkA_apply, map_sub]; abel

lemma dlt_sub (s t : Bool) (a b : E3) : dlt s t a - dlt s t b = Dl s t (a - b) := by
  simp only [dlt, mkA_apply, map_sub]; abel

lemma aff_sub (g : E3 ≃ᵃⁱ[ℝ] E3) (a b : E3) : g a - g b = g.linearIsometryEquiv (a - b) := by
  have := g.map_vsub a b; simpa using this.symm

lemma linrel (g h : E3 ≃ᵃⁱ[ℝ] E3) (i i' : Fin 3) (s t : Bool)
    (H : ∀ x, h (rho i' x) = g (rho i (Gl (dlt s t x)))) (v : E3) :
    h.linearIsometryEquiv (Rl i' v) = g.linearIsometryEquiv (Rl i (Gl (Dl s t v))) := by
  have e1 : Rl i' v = rho i' v - rho i' 0 := by rw [rho_sub, sub_zero]
  have e2 : Rl i (Gl (Dl s t v)) = rho i (Gl (dlt s t v)) - rho i (Gl (dlt s t 0)) := by
    rw [rho_sub, ← map_sub, dlt_sub, sub_zero]
  rw [e1, e2, ← aff_sub, ← aff_sub, H, H]

lemma img_form (g h : E3 ≃ᵃⁱ[ℝ] E3) (i i' : Fin 3) (s t : Bool)
    (H : ∀ x, h (rho i' x) = g (rho i (Gl (dlt s t x)))) :
    h '' prism = g '' (rho i '' (Gl '' prism)) := by
  have e1 : rho i' '' prism = prism := img_eq _ _ _ (rho_prism i')
  have e2 : dlt s t '' prism = prism := img_eq _ _ _ (dlt_prism s t)
  calc h '' prism = h '' (rho i' '' prism) := by rw [e1]
    _ = (fun x => h (rho i' x)) '' prism := Set.image_image _ _ _
    _ = (fun x => g (rho i (Gl (dlt s t x)))) '' prism := by simp_rw [H]
    _ = g '' (rho i '' (Gl '' (dlt s t '' prism))) := by simp only [Set.image_image]
    _ = g '' (rho i '' (Gl '' prism)) := by rw [e2]

def Good (k : ℕ) (A B C : ℝ) : Prop :=
  ∃ p0 q0 p1 q1 p2 q2 : ℤ, 2 ^ k * A = p0 + q0 * √3 ∧ 2 ^ k * B = p1 + q1 * √3 ∧
    2 ^ k * C = p2 + q2 * √3 ∧ Odd (p0 + q0 + p1 + q1)

lemma good_step (k : ℕ) (A B C A' B' C' : ℝ) (e0 e2 σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hg : Good k A B C) (hA : A' = e0 * C) (hB : B' = σ * √3 / 2 * A + B / 2)
    (hC : C' = e2 * (-A / 2 + σ * √3 / 2 * B)) : Good (k + 1) A' B' C' := by
  obtain ⟨p0, q0, p1, q1, p2, q2, h0, h1, h2, ho⟩ := hg
  refine ⟨2 * e0 * p2, 2 * e0 * q2, p1 + 3 * σ * q0, σ * p0 + q1, e2 * (-p0 + 3 * σ * q1),
    e2 * (-q0 + σ * p1), ?_, ?_, ?_, ?_⟩
  · rw [hA, pow_succ]; push_cast
    linear_combination (2 * (e0 : ℝ)) * h2
  · rw [hB, pow_succ]; push_cast
    linear_combination (σ * √3 : ℝ) * h0 + h1 + (σ * q0 : ℝ) * s3
  · rw [hC, pow_succ]; push_cast
    linear_combination (-(e2 : ℝ)) * h0 + (e2 * σ * √3 : ℝ) * h1 + (e2 * σ * q1 : ℝ) * s3
  · rcases hσ with rfl | rfl
    · have : p0 + q0 + p1 + q1 + 2 * (e0 * p2 + e0 * q2 + q0) =
          2 * e0 * p2 + 2 * e0 * q2 + (p1 + 3 * 1 * q0) + (1 * p0 + q1) := by ring
      rw [← this]; exact ho.add_even (even_two_mul _)
    · have : p0 + q0 + p1 + q1 + 2 * (e0 * p2 + e0 * q2 - 2 * q0 - p0) =
          2 * e0 * p2 + 2 * e0 * q2 + (p1 + 3 * -1 * q0) + (-1 * p0 + q1) := by ring
      rw [← this]; exact ho.add_even (even_two_mul _)

lemma irr3 (a b : ℤ) (h : (a : ℝ) + b * √3 = 0) : Even (a + b) := by
  have h2 : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by
    have : (a : ℝ) = -(b * √3) := by linarith
    rw [this]; ring_nf; rw [Real.sq_sqrt (by norm_num)]
  have h3 : a ^ 2 = 3 * b ^ 2 := by exact_mod_cast h2
  have h4 : (Even a ↔ Even b) := by
    have := congrArg Even h3
    simp only [Int.even_pow, Int.even_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      and_true, eq_iff_iff] at this
    rw [this]; constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · exact h
    · intro h; exact Or.inr h
  rw [Int.even_add]; exact h4

lemma good_final (n : ℕ) (hn : 0 < n) (hg : Good n 1 0 0) : False := by
  obtain ⟨p0, q0, p1, q1, p2, q2, h0, h1, -, ho⟩ := hg
  have e1 := irr3 p1 q1 (by linarith)
  have e0 := irr3 (p0 - 2 ^ n) q0 (by push_cast; linarith)
  have e2 : Even ((2 : ℤ) ^ n) := (Int.even_pow.2 ⟨even_two, hn.ne'⟩)
  have : p0 + q0 + p1 + q1 = (p0 - 2 ^ n + q0) + (p1 + q1) + 2 ^ n := by ring
  rw [this] at ho
  exact (Int.not_odd_iff_even.2 ((e0.add e1).add e2)) ho

lemma rowexp (φ : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (w : E3) : ⟪φ, L w⟫ =
    w 0 * ⟪φ, L (vv 1 0 0)⟫ + w 1 * ⟪φ, L (vv 0 1 0)⟫ + w 2 * ⟪φ, L (vv 0 0 1)⟫ := by
  rw [lin3 L w]; simp only [inner_add_right, real_inner_smul_right]

lemma nolace (n : ℕ) (hn : 0 < n) (g : ZMod n → E3 ≃ᵃⁱ[ℝ] E3)
    (hN : ∀ j, IntersectNicely (g j) (g (j + 1)))
    (hNe : ∀ j, g (j - 1) '' prism ≠ g (j + 1) '' prism) : False := by
  choose ii ii' hA hB using fun j => (hN j).1
  have hC : ∀ j, ⟪(g j).linearIsometryEquiv axisDir, (g (j + 1)).linearIsometryEquiv axisDir⟫ = 0 :=
    fun j => (hN j).2
  have fw : ∀ j, ∃ s t : Bool, ∀ x,
      g (j + 1) (rho (ii' j) x) = g j (rho (ii j) (Gl (dlt s t x))) :=
    fun j => coreG _ _ _ _ (by rw [hA j]) (by rw [hB j]) (hC j)
  choose ss tt hF using fw
  have bw : ∀ j, ∃ s t : Bool, ∀ x,
      g (j - 1) (rho (ii (j - 1)) x) = g j (rho (ii' (j - 1)) (Gl (dlt s t x))) := by
    intro j
    have hA' := hA (j - 1); have hB' := hB (j - 1); have hC' := hC (j - 1)
    rw [sub_add_cancel] at hA' hB' hC'
    apply coreG
    · intro x hx; rw [Set.inter_comm, hA'] at hx; rw [hB']; exact hx
    · rw [hB']
    · rw [real_inner_comm]; exact hC'
  have neq : ∀ j, ii j ≠ ii' (j - 1) := by
    intro j heq
    obtain ⟨s, t, hb⟩ := bw j
    apply hNe j
    rw [img_form _ _ _ _ _ _ hb, img_form _ _ _ _ _ _ (hF j), heq]
  set u : ZMod n → E3 ≃ₗᵢ[ℝ] E3 := fun j => (Rl (ii' (j - 1))).trans (g j).linearIsometryEquiv
    with hu_def
  have hu : ∀ j v, u (j + 1) v = u j (Rl (ii j - ii' (j - 1)) (Gl (Dl (ss j) (tt j) v))) := by
    intro j v
    simp only [hu_def, LinearIsometryEquiv.trans_apply, add_sub_cancel_right]
    rw [linrel _ _ _ _ _ _ (hF j), Rl_comp, add_sub_cancel]
  set φ := u 1 (vv 1 0 0) with hφ
  have key : ∀ m : ℕ, Good m (⟪φ, u (1 + m) (vv 1 0 0)⟫) (⟪φ, u (1 + m) (vv 0 1 0)⟫)
      (⟪φ, u (1 + m) (vv 0 0 1)⟫) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      refine ⟨1, 0, 0, 0, 0, 0, ?_, ?_, ?_, by decide⟩ <;>
        rw [hφ, LinearIsometryEquiv.inner_map_map, inn] <;> simp
    | succ m ih =>
      have hj : (1 : ZMod n) + ((m + 1 : ℕ) : ZMod n) = (1 + m) + 1 := by push_cast; ring
      rw [hj]; simp only [hu]
      generalize (1 : ZMod n) + m = j at ih ⊢
      have hc : ii j - ii' (j - 1) = 1 ∨ ii j - ii' (j - 1) = 2 := by
        have := sub_ne_zero.2 (neq j); revert this
        generalize ii j - ii' (j - 1) = c; fin_cases c <;> simp
      generalize ss j = s; generalize tt j = t
      rcases hc with hc | hc <;> rw [hc] <;>
        rw [rowexp φ (u j) (Rl _ (Gl (Dl s t (vv 1 0 0)))), rowexp φ (u j) (Rl _ (Gl (Dl s t (vv 0 1 0)))),
          rowexp φ (u j) (Rl _ (Gl (Dl s t (vv 0 0 1))))]
      · apply good_step m _ _ _ _ _ _ (if s then -1 else 1) (if t then -1 else 1) 1 (Or.inl rfl) ih <;>
          cases s <;> cases t <;> simp [Rl, R1, mkL_apply, R1f, Gl_c, Dl, Df, sgn] <;> ring
      · apply good_step m _ _ _ _ _ _ (if s then -1 else 1) (if t then -1 else 1) (-1) (Or.inr rfl)
          ih <;> cases s <;> cases t <;> simp [Rl, R2, mkL_apply, R2f, Gl_c, Dl, Df, sgn] <;> ring
  have hk := key n
  have h1 : (1 : ZMod n) + ((n : ℕ) : ZMod n) = 1 := by simp
  rw [h1] at hk
  apply good_final n hn
  have a1 : ⟪φ, u 1 (vv 1 0 0)⟫ = 1 := by
    rw [hφ, LinearIsometryEquiv.inner_map_map, inn]; simp
  have a2 : ⟪φ, u 1 (vv 0 1 0)⟫ = 0 := by
    rw [hφ, LinearIsometryEquiv.inner_map_map, inn]; simp
  have a3 : ⟪φ, u 1 (vv 0 0 1)⟫ = 0 := by
    rw [hφ, LinearIsometryEquiv.inner_map_map, inn]; simp
  rw [a1, a2, a3] at hk; exact hk

end X220N

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452952.main) := by
  rintro ⟨n, hn, g, hN, -, hNe⟩
  exact X220N.nolace n hn g hN hNe
