import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1

-- Step knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1.R1
-- Credit: @csjune

namespace OMA.Sol_knotted_polygon_H1

open OMA.S_knotted_polygon_growth_rate_equals_unknot
open Set Filter Topology BigOperators

/-! ### Section 1: Hoisted Definitions -/

private def mk3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

private def tent (r : ℝ) : ℝ := max 0 (1 - 4 * |r|)

private def tentFwd (α u : ℝ) : ℝ := u + α * tent u

private noncomputable def tentInv (α v : ℝ) : ℝ :=
  if v ≤ -1 / 4 then v
  else if v ≤ α then (v - α) / (1 + 4 * α)
  else if v ≤ 1 / 4 then (v - α) / (1 - 4 * α)
  else v

private def triHat (u : ℝ) : ℝ := max 0 (min u (1 - u))

private def stairDisp (startUp endDown : Bool) (τ : ℝ) : ℝ :=
  (if startUp then (-1 : ℝ) else 1) * triHat (3 * τ) +
  triHat (3 * τ - 1) +
  (if endDown then (1 : ℝ) else -1) * triHat (3 * τ - 2)

private noncomputable def chiBox (ξ : ℝ) : ℝ := max 0 (min 1 (2 - |ξ - 3| / 3))

private def stairPt (startUp endDown : Bool) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => if startUp then (0, 1) else (1, 0)
  | 2 => (1, 1)
  | 3 => (2, 1)
  | 4 => (2, 2)
  | 5 => if endDown then (3, 2) else (2, 3)
  | _ => (3, 3)

private noncomputable def diagStairMap (a₀ b₀ z₀ : ℝ) (startUp endDown : Bool) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let δ := stairDisp startUp endDown (p 2 - z₀) * chiBox ((p 0 - a₀) + (p 1 - b₀)) *
    tent (((p 0 - a₀) - (p 1 - b₀)) / 16)
  mk3 (p 0 + δ) (p 1 - δ) (p 2)

private def toR2 (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

private def interp2 (a b : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ), (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ))

private def yR {m : ℕ} (y : Fin m → Fin 3 → ℤ) (i : Fin m) : Fin 3 → ℝ :=
  fun k => (y i k : ℝ)

private def edgeSet {m : ℕ} (y : Fin m → Fin 3 → ℤ) (U : Finset (Fin m)) (i : Fin m) :
    Set (Fin 3 → ℝ) :=
  if i ∈ U then
    let w := finRotate m i
    let q0 : ℝ := (y i 0 : ℝ)
    let q1 : ℝ := (y i 1 : ℝ)
    let dx : ℝ := (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ)
    let dy : ℝ := (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ)
    segment ℝ (yR y i) (mk3 (q0 + dx / 8) (q1 + dy / 8) (y w 2 : ℝ))
  else if (finRotate m).symm i ∈ U then
    let q0 : ℝ := (y i 0 : ℝ)
    let q1 : ℝ := (y i 1 : ℝ)
    let dx : ℝ := (y (finRotate m i) 0 : ℝ) - (y i 0 : ℝ)
    let dy : ℝ := (y (finRotate m i) 1 : ℝ) - (y i 1 : ℝ)
    segment ℝ (mk3 (q0 + dx / 8) (q1 + dy / 8) (y i 2 : ℝ)) (yR y (finRotate m i))
  else
    segment ℝ (yR y i) (yR y (finRotate m i))

private def curveTilt {m : ℕ} (y : Fin m → Fin 3 → ℤ) (U : Finset (Fin m)) : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin m, edgeSet y U i

private noncomputable def pwGlue {α : Type*} {M : ℕ} (hM : 0 < M)
    (seg : ∀ k, k < M → ℝ → α) (s : ℝ) : α :=
  if s ≤ 0 then seg 0 hM 0
  else if (M : ℝ) ≤ s then seg 0 hM 0
  else
    let k := min (M - 1) ⌊s⌋₊
    seg k (by omega) (s - (k : ℝ))

private def psum (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => psum len k + len k

private def psumIdxAux (len : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => if k < psum len n then psumIdxAux len n k else n

private def scaleL (n : ℕ) : ℕ := 3 * (2 * n + 10)

private def uX (n : ℕ) (p : Fin 3 → ℤ) : ℤ := (scaleL n : ℤ) * p 0 + 3 * p 2
private def uY (n : ℕ) (p : Fin 3 → ℤ) : ℤ := (scaleL n : ℤ) * p 1 + 3 * p 2
private def uXY (n : ℕ) (p : Fin 3 → ℤ) : ℤ × ℤ := (uX n p, uY n p)

private def zEdgeLo {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Fin n :=
  if q i 2 < q (finRotate n i) 2 then i else finRotate n i

private def zEdgeHi {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Fin n :=
  if q i 2 < q (finRotate n i) 2 then finRotate n i else i

private def zNbrLo {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Fin n :=
  if q i 2 < q (finRotate n i) 2 then (finRotate n).symm i else finRotate n (finRotate n i)

private def zNbrHi {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Fin n :=
  if q i 2 < q (finRotate n i) 2 then finRotate n (finRotate n i) else (finRotate n).symm i

private def startUpFlag {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Bool :=
  decide (q (zNbrLo q i) 0 = q (zEdgeLo q i) 0 + 1)

private def endDownFlag {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) : Bool :=
  decide (q (zNbrHi q i) 0 = q (zEdgeHi q i) 0 - 1)

private def edgeLen {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : ℕ) : ℕ :=
  if h : i < n then
    if q ⟨i, h⟩ 2 ≠ q (finRotate n ⟨i, h⟩) 2 then 6 else scaleL n
  else 0

private def walkLen {n : ℕ} (q : Fin n → Fin 3 → ℤ) : ℕ := psum (edgeLen q) n

private def walkEdge {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℕ :=
  psumIdxAux (edgeLen q) n k

private def walkOff {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℕ :=
  k - psum (edgeLen q) (walkEdge q k)

private def walkXYAt {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) (r : ℕ) : ℤ × ℤ :=
  let i' := finRotate n i
  if q i 2 ≠ q i' 2 then
    let lo := zEdgeLo q i
    let sp := stairPt (startUpFlag q i) (endDownFlag q i) (if q i 2 < q i' 2 then r else 6 - r)
    (uX n (q lo) + sp.1, uY n (q lo) + sp.2)
  else if q i 0 ≠ q i' 0 then
    (uX n (q i) + (r : ℤ) * (q i' 0 - q i 0), uY n (q i))
  else
    (uX n (q i), uY n (q i) + (r : ℤ) * (q i' 1 - q i 1))

private noncomputable def walkZAt {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) (r : ℕ) : ℝ :=
  let i' := finRotate n i
  if q i 2 ≠ q i' 2 then
    if q i 2 < q i' 2 then (q i 2 : ℝ) + (r : ℝ) / 6
    else (q i 2 : ℝ) - (r : ℝ) / 6
  else (q i 2 : ℝ)

private def walkXY {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℤ × ℤ :=
  if h : walkEdge q k < n then walkXYAt q ⟨walkEdge q k, h⟩ (walkOff q k) else (0, 0)

private noncomputable def walkZ {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℝ :=
  if h : walkEdge q k < n then walkZAt q ⟨walkEdge q k, h⟩ (walkOff q k) else 0

private def isOnXEdge {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : Bool :=
  if h : walkEdge q k < n then
    decide (q ⟨walkEdge q k, h⟩ 0 ≠ q (finRotate n ⟨walkEdge q k, h⟩) 0)
  else false

private def isHCross {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : Bool :=
  decide (k < walkLen q) && isOnXEdge q k &&
    decide (∃ k' ∈ Finset.range (walkLen q), k' ≠ k ∧ walkXY q k' = walkXY q k)

private def partnerIdx {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℕ :=
  ((List.range (walkLen q)).find? (fun k' => decide (k' ≠ k ∧ walkXY q k' = walkXY q k))).getD 0

private def bSign {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℤ :=
  if h1 : walkEdge q (partnerIdx q k) < n then
    if h2 : walkEdge q k < n then
      if q ⟨walkEdge q (partnerIdx q k), h1⟩ 2 < q ⟨walkEdge q k, h2⟩ 2 then 1 else -1
    else 1
  else 1

private def vertCount {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℕ :=
  if isHCross q (k + 1) || (decide (0 < k) && isHCross q (k - 1)) then 2 else 1

private def zStartInt {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℤ :=
  if isHCross q k then bSign q k
  else if decide (0 < k) && isHCross q (k - 1) then bSign q (k - 1)
  else 0

private def zEndInt {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) : ℤ :=
  if isHCross q k then bSign q k
  else if isHCross q (k + 1) then bSign q (k + 1)
  else 0

private def liftLen {n : ℕ} (q : Fin n → Fin 3 → ℤ) : ℕ :=
  psum (vertCount q) (walkLen q)

private def liftSite {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : ℕ) : ℕ :=
  psumIdxAux (vertCount q) (walkLen q) i

private def liftOff {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : ℕ) : ℕ :=
  i - psum (vertCount q) (liftSite q i)

private def liftX {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin (liftLen q)) : Fin 3 → ℤ :=
  let k := liftSite q i.val
  let xy := walkXY q k
  let z := if liftOff q i.val = 0 then zStartInt q k else zEndInt q k
  ![xy.1, xy.2, z]

private def bridgeSet {n : ℕ} (q : Fin n → Fin 3 → ℤ) : Finset ℕ :=
  ((Finset.range (walkLen q)).filter (fun k => isHCross q k = true)).image
    (fun k => psum (vertCount q) (k - 1))

private def bridgeV {n : ℕ} (q : Fin n → Fin 3 → ℤ) (s : ℕ) : ℤ :=
  bSign q (liftSite q s + 1)

private def bridgeC {n : ℕ} (q : Fin n → Fin 3 → ℤ) (s : ℕ) : ℕ :=
  psum (vertCount q) (partnerIdx q (liftSite q s + 1))

private noncomputable def shearScaleMap (n : ℕ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mk3 ((scaleL n : ℝ) * p 0 + 3 * p 2) ((scaleL n : ℝ) * p 1 + 3 * p 2) (p 2)

private def edgeΓ {n : ℕ} (q : Fin n → Fin 3 → ℤ) (U : Finset (Fin n)) (i : Fin n) :
    Set (Fin 3 → ℝ) :=
  if i ∈ U then
    ⋃ j : Fin 6, segment ℝ
      (mk3 ((walkXYAt q i j.val).1 : ℝ) ((walkXYAt q i j.val).2 : ℝ) (walkZAt q i j.val))
      (mk3 ((walkXYAt q i (j.val + 1)).1 : ℝ) ((walkXYAt q i (j.val + 1)).2 : ℝ) (walkZAt q i (j.val + 1)))
  else
    segment ℝ (shearScaleMap n (yR q i)) (shearScaleMap n (yR q (finRotate n i)))

private def Γcurve {n : ℕ} (q : Fin n → Fin 3 → ℤ) (U : Finset (Fin n)) : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin n, edgeΓ q U i

private def piSeg {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) (hk : k < walkLen q) (t : ℝ) : ℝ × ℝ :=
  interp2 (walkXY q k) (walkXY q (finRotate (walkLen q) ⟨k, hk⟩).val) t

private noncomputable def zOrigSeg {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) (hk : k < walkLen q) (t : ℝ) : ℝ :=
  (1 - t) * walkZ q k + t * walkZ q (finRotate (walkLen q) ⟨k, hk⟩).val

private noncomputable def zBridgeSeg {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) (_hk : k < walkLen q) (t : ℝ) : ℝ :=
  if t ≤ 1 / 8 then (1 - 8 * t) * (zStartInt q k : ℝ) + 8 * t * (zEndInt q k : ℝ)
  else (zEndInt q k : ℝ)

/-! ### Section 2: 3D Helpers & Explicit Global Isotopies -/

private lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
private lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
private lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma mk3_eta (p : Fin 3 → ℝ) : mk3 (p 0) (p 1) (p 2) = p := by
  funext k; fin_cases k <;> rfl

private lemma mk3_ext {p q : Fin 3 → ℝ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma continuous_mk3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mk3 (f a) (g a) (h a)) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact hf
  · exact hg
  · exact hh

private lemma ambient_refl (A : Set (Fin 3 → ℝ)) : AmbientIsotopic A A :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, Set.image_id _⟩

private lemma ambient_trans {A B C : Set (Fin 3 → ℝ)}
    (h₁ : AmbientIsotopic A B) (h₂ : AmbientIsotopic B C) : AmbientIsotopic A C := by
  rcases h₁ with ⟨f, hf, hf0, hf1⟩
  rcases h₂ with ⟨g, hg, hg0, hg1⟩
  refine ⟨fun t => (f t).trans (g t), ?_, ?_, ?_⟩
  · exact hg.comp (continuous_fst.prodMk hf)
  · ext x k; simp [hf0, hg0]
  · change ((g 1) ∘ (f 1)) '' A = C
    rw [Set.image_comp, hf1, hg1]

private lemma ambient_symm {A B : Set (Fin 3 → ℝ)} (h : AmbientIsotopic A B) :
    AmbientIsotopic B A := by
  rcases h with ⟨f, hf, hf0, hf1⟩
  refine ⟨fun t => (f 1).symm.trans (f (unitInterval.symm t)), ?_, ?_, ?_⟩
  · exact hf.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((f 1).symm.continuous.comp continuous_snd))
  · ext x k; simp [unitInterval.symm_zero]
  · change ((f (unitInterval.symm 1)) ∘ (f 1).symm) '' B = A
    rw [unitInterval.symm_one, hf0, Set.image_comp, ← hf1]
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; simpa using ha
    · intro hx; exact ⟨x, ⟨f 1 x, ⟨x, hx, rfl⟩, (f 1).symm_apply_apply x⟩, rfl⟩

private lemma ambient_of_family (A : Set (Fin 3 → ℝ))
    (F G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hFG : ∀ t x, F t (G t x) = x)
    (hGF : ∀ t x, G t (F t x) = x)
    (hF : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => F p.1 p.2))
    (hG : ∀ t, Continuous (G t))
    (h0 : ∀ x, F 0 x = x) :
    AmbientIsotopic A (F 1 '' A) := by
  refine ⟨fun t =>
    { toFun := F t
      invFun := G t
      left_inv := hGF t
      right_inv := hFG t
      continuous_toFun := hF.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hG t }, hF, ?_, rfl⟩
  ext x k; exact congrFun (h0 x) k

/-- Global linear shear-scale `(x, y, z) ↦ (L*x + 3*z, L*y + 3*z, z)` for `L > 0`. -/
private lemma iso_shearScale (A : Set (Fin 3 → ℝ)) {L : ℝ} (hL : 0 < L) :
    AmbientIsotopic A ((fun p => mk3 (L * p 0 + 3 * p 2) (L * p 1 + 3 * p 2) (p 2)) '' A) := by
  let sc : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * L
  have hsc_pos : ∀ t, 0 < sc t := fun t => by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases ht0.eq_or_lt with h | h
    · simp [sc, ← h]
    · nlinarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (sc t * p 0 + 3 * (t : ℝ) * p 2) (sc t * p 1 + 3 * (t : ℝ) * p 2) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 ((p 0 - 3 * (t : ℝ) * p 2) / sc t) ((p 1 - 3 * (t : ℝ) * p 2) / sc t) (p 2)
  have hsc_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => sc q.1) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hp := (hsc_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_two]; rw [mul_div_cancel₀ _ hp]; ring
      · simp only [F, G, mk3_one, mk3_two]; rw [mul_div_cancel₀ _ hp]; ring
      · rfl)
    (fun t p => by
      have hp := (hsc_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_two]; rw [add_sub_cancel_right]; exact mul_div_cancel_left₀ _ hp
      · simp only [F, G, mk3_one, mk3_two]; rw [add_sub_cancel_right]; exact mul_div_cancel_left₀ _ hp
      · rfl)
    (continuous_mk3
      ((hsc_c.mul ((continuous_apply 0).comp continuous_snd)).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 2).comp continuous_snd)))
      ((hsc_c.mul ((continuous_apply 1).comp continuous_snd)).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 2).comp continuous_snd)))
      ((continuous_apply 2).comp continuous_snd))
    (fun t => continuous_mk3
      (((continuous_apply 0).sub (continuous_const.mul (continuous_apply 2))).div_const _)
      (((continuous_apply 1).sub (continuous_const.mul (continuous_apply 2))).div_const _)
      (continuous_apply 2))
    (fun p => by simp [F, sc, mk3_eta])
  have heq : F 1 = fun p => mk3 (L * p 0 + 3 * p 2) (L * p 1 + 3 * p 2) (p 2) := by
    funext p; apply mk3_ext <;> simp [F, sc, mk3_zero, mk3_one, mk3_two]
  rwa [heq] at h1

private lemma iso_zShift (A : Set (Fin 3 → ℝ)) (Δ : (Fin 2 → ℝ) → ℝ) (hΔ : Continuous Δ) :
    AmbientIsotopic A ((fun p => mk3 (p 0) (p 1) (p 2 + Δ ![p 0, p 1])) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0) (p 1) (p 2 + (t : ℝ) * Δ ![p 0, p 1])
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0) (p 1) (p 2 - (t : ℝ) * Δ ![p 0, p 1])
  have hpi : Continuous (fun p : Fin 3 → ℝ => (![p 0, p 1] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have h1 := ambient_of_family A F G
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      ((continuous_apply 1).comp continuous_snd)
      (((continuous_apply 2).comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).mul (hΔ.comp (hpi.comp continuous_snd)))))
    (fun t => continuous_mk3
      (continuous_apply 0) (continuous_apply 1)
      ((continuous_apply 2).sub (continuous_const.mul (hΔ.comp hpi))))
    (fun p => by simp [F, mk3_eta])
  simpa [F] using h1

private lemma continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

private lemma tent_nonneg (r : ℝ) : 0 ≤ tent r := le_max_left _ _

private lemma tent_le_one (r : ℝ) : tent r ≤ 1 := by
  unfold tent; exact max_le (by norm_num) (by linarith [abs_nonneg r])

private lemma tent_zero : tent 0 = 1 := by simp [tent]

private lemma tent_eq_zero_of_abs_ge {r : ℝ} (h : 1 / 4 ≤ |r|) : tent r = 0 := by
  unfold tent; exact max_eq_left (by linarith)

private lemma iso_crossAffine (A : Set (Fin 3 → ℝ)) (q0 q1 z_lo z_hi w_lo w_hi : ℝ)
    (hz : z_lo < z_hi) (hw : w_lo < w_hi) :
    let k := (w_hi - w_lo) / (z_hi - z_lo)
    let φ : (Fin 3 → ℝ) → ℝ := fun p => tent (p 0 - q0) * tent (p 1 - q1)
    let ψ : ℝ → ℝ := fun z => w_lo + k * (z - z_lo)
    AmbientIsotopic A ((fun p => mk3 (p 0) (p 1) ((1 - φ p) * p 2 + φ p * ψ (p 2))) '' A) := by
  intro k φ ψ
  have hk : 0 < k := div_pos (sub_pos.mpr hw) (sub_pos.mpr hz)
  have hφ_c : Continuous φ :=
    (continuous_tent.comp ((continuous_apply 0).sub continuous_const)).mul
      (continuous_tent.comp ((continuous_apply 1).sub continuous_const))
  have hφ_bounds : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1 := fun p =>
    ⟨mul_nonneg (tent_nonneg _) (tent_nonneg _),
      mul_le_one₀ (tent_le_one _) (tent_nonneg _) (tent_le_one _)⟩
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * φ p
  let sl : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (1 - α t p) + α t p * k
  have hsl_pos : ∀ t p, 0 < sl t p := fun t p => by
    have hα0 : 0 ≤ α t p := mul_nonneg t.2.1 (hφ_bounds p).1
    have hα1 : α t p ≤ 1 := mul_le_one₀ t.2.2 (hφ_bounds p).1 (hφ_bounds p).2
    rcases hα0.eq_or_lt with h | h
    · simp [sl, ← h]
    · have : 0 < α t p * k := mul_pos h hk; linarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (p 1) ((1 - α t p) * p 2 + α t p * ψ (p 2))
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (p 1) ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (hφ_c.comp continuous_snd)
  have hψ_c : Continuous ψ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hα_mk : ∀ t p z, α t (mk3 (p 0) (p 1) z) = α t p := fun t p z => by
    simp [α, φ, mk3_zero, mk3_one]
  have hsl_mk : ∀ t p z, sl t (mk3 (p 0) (p 1) z) = sl t p := fun t p z => by
    simp [sl, hα_mk]
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hsp := (hsl_pos t p).ne'
      apply mk3_ext
      · rfl
      · rfl
      · simp only [F, G, mk3_two, hα_mk, ψ]
        have hlin : (1 - α t p) * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p) +
            α t p * (w_lo + k * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p - z_lo)) =
            sl t p * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p) + α t p * (w_lo - k * z_lo) := by
          simp only [sl]; ring
        rw [hlin, mul_div_cancel₀ _ hsp]; ring)
    (fun t p => by
      have hsp := (hsl_pos t p).ne'
      apply mk3_ext
      · rfl
      · rfl
      · simp only [F, G, mk3_two, hα_mk, hsl_mk, ψ]
        have hlin : (1 - α t p) * p 2 + α t p * (w_lo + k * (p 2 - z_lo)) -
            α t p * (w_lo - k * z_lo) = sl t p * p 2 := by
          simp only [sl]; ring
        rw [hlin]; exact mul_div_cancel_left₀ _ hsp)
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      ((continuous_apply 1).comp continuous_snd)
      (((continuous_const.sub hα_c).mul ((continuous_apply 2).comp continuous_snd)).add
        (hα_c.mul (hψ_c.comp ((continuous_apply 2).comp continuous_snd)))))
    (fun t =>
      have hαt : Continuous (α t) := continuous_const.mul hφ_c
      have hslt : Continuous (sl t) := (continuous_const.sub hαt).add (hαt.mul continuous_const)
      continuous_mk3
        (continuous_apply 0) (continuous_apply 1)
        (((continuous_apply 2).sub (hαt.mul continuous_const)).div hslt (fun p => (hsl_pos t p).ne')))
    (fun p => by simp [F, α, mk3_eta])
  simpa [F, α] using h1

private lemma tentInv_tentFwd {α u : ℝ} (hα : |α| ≤ 1 / 8) : tentInv α (tentFwd α u) = u := by
  have h1 : 0 < 1 + 4 * α := by linarith [(abs_le.mp hα).1]
  have h2 : 0 < 1 - 4 * α := by linarith [(abs_le.mp hα).2]
  have hα1 : -1 / 4 < α := by linarith [(abs_le.mp hα).1]
  have hα2 : α < 1 / 4 := by linarith [(abs_le.mp hα).2]
  unfold tentFwd tentInv tent
  rcases le_or_gt u (-1 / 4) with hu1 | hu1
  · have habs : |u| = -u := abs_of_nonpos (by linarith)
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero, if_pos hu1]
  rcases le_or_gt u 0 with hu2 | hu2
  · have habs : |u| = -u := abs_of_nonpos hu2
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 1 + 4 * u := by
      rw [habs, max_eq_right (by linarith)]; ring
    rw [hm]
    have hv1 : ¬ (u + α * (1 + 4 * u) ≤ -1 / 4) := by nlinarith
    have hv2 : u + α * (1 + 4 * u) ≤ α := by nlinarith
    rw [if_neg hv1, if_pos hv2]
    exact (div_eq_iff h1.ne').mpr (by ring)
  rcases le_or_gt u (1 / 4) with hu3 | hu3
  · have habs : |u| = u := abs_of_pos hu2
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 1 - 4 * u := by
      rw [habs, max_eq_right (by linarith)]
    rw [hm]
    have hv1 : ¬ (u + α * (1 - 4 * u) ≤ -1 / 4) := by nlinarith
    have hv2 : ¬ (u + α * (1 - 4 * u) ≤ α) := by nlinarith
    have hv3 : u + α * (1 - 4 * u) ≤ 1 / 4 := by nlinarith
    rw [if_neg hv1, if_neg hv2, if_pos hv3]
    exact (div_eq_iff h2.ne').mpr (by ring)
  · have habs : |u| = u := abs_of_pos (by linarith)
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

private lemma tentFwd_tentInv {α v : ℝ} (hα : |α| ≤ 1 / 8) : tentFwd α (tentInv α v) = v := by
  have h1 : 0 < 1 + 4 * α := by linarith [(abs_le.mp hα).1]
  have h2 : 0 < 1 - 4 * α := by linarith [(abs_le.mp hα).2]
  have hα1 : -1 / 4 < α := by linarith [(abs_le.mp hα).1]
  have hα2 : α < 1 / 4 := by linarith [(abs_le.mp hα).2]
  unfold tentFwd tentInv tent
  split_ifs with hv1 hv2 hv3
  · have habs : |v| = -v := abs_of_nonpos (by linarith)
    rw [habs, max_eq_left (by linarith), mul_zero, add_zero]
  · set u := (v - α) / (1 + 4 * α)
    have hu_lo : -1 / 4 < u := by rw [lt_div_iff₀ h1]; linarith
    have hu_hi : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    have habs : |u| = -u := abs_of_nonpos hu_hi
    rw [habs, max_eq_right (by linarith)]
    have hmul : (1 + 4 * α) * u = v - α := mul_div_cancel₀ _ h1.ne'
    linarith
  · set u := (v - α) / (1 - 4 * α)
    have hu_lo : 0 < u := div_pos (by linarith) h2
    have hu_hi : u ≤ 1 / 4 := by rw [div_le_iff₀ h2]; linarith
    have habs : |u| = u := abs_of_pos hu_lo
    rw [habs, max_eq_right (by linarith)]
    have hmul : (1 - 4 * α) * u = v - α := mul_div_cancel₀ _ h2.ne'
    linarith
  · have habs : |v| = v := abs_of_pos (by linarith)
    rw [habs, max_eq_left (by linarith), mul_zero, add_zero]

private lemma continuous_tentInv_of_bound {α : (Fin 3 → ℝ) → ℝ} (hα_c : Continuous α)
    (hα : ∀ p, |α p| ≤ 1 / 8) (v : (Fin 3 → ℝ) → ℝ) (hv_c : Continuous v) :
    Continuous (fun p => tentInv (α p) (v p)) := by
  have h1 : ∀ p, 1 + 4 * α p ≠ 0 := fun p => by linarith [(abs_le.mp (hα p)).1]
  have h2 : ∀ p, 1 - 4 * α p ≠ 0 := fun p => by linarith [(abs_le.mp (hα p)).2]
  have hc1 : Continuous (fun p => (v p - α p) / (1 + 4 * α p)) :=
    (hv_c.sub hα_c).div (continuous_const.add (continuous_const.mul hα_c)) h1
  have hc2 : Continuous (fun p => (v p - α p) / (1 - 4 * α p)) :=
    (hv_c.sub hα_c).div (continuous_const.sub (continuous_const.mul hα_c)) h2
  have hb3 : Continuous (fun p => if v p ≤ 1 / 4 then (v p - α p) / (1 - 4 * α p) else v p) := by
    refine Continuous.if_le hc2 hv_c hv_c continuous_const fun p hp => ?_
    rw [hp]; exact (div_eq_iff (h2 p)).mpr (by ring)
  have hb2 : Continuous (fun p => if v p ≤ α p then (v p - α p) / (1 + 4 * α p)
      else if v p ≤ 1 / 4 then (v p - α p) / (1 - 4 * α p) else v p) := by
    refine Continuous.if_le hc1 hb3 hv_c hα_c fun p hp => ?_
    have hα2 : α p ≤ 1 / 4 := by linarith [(abs_le.mp (hα p)).2]
    rw [hp, if_pos hα2]; simp
  refine Continuous.if_le hv_c hb2 hv_c continuous_const fun p hp => ?_
  have hα1 : -1 / 4 < α p := by linarith [(abs_le.mp (hα p)).1]
  rw [hp, if_pos hα1.le]; exact (eq_div_iff (h1 p)).mpr (by ring)

private lemma iso_tentTiltX (A : Set (Fin 3 → ℝ)) (q0 q1 : ℝ) (c : ℝ → ℝ)
    (hc : Continuous c) (hcb : ∀ z, |c z| ≤ 1 / 8) :
    AmbientIsotopic A ((fun p =>
      mk3 (p 0 + c (p 2) * tent (p 1 - q1) * tent (p 0 - q0)) (p 1) (p 2)) '' A) := by
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * c (p 2) * tent (p 1 - q1)
  have hα_b : ∀ t p, |α t p| ≤ 1 / 8 := fun t p => by
    have h1 : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    have h2 : |c (p 2)| ≤ 1 / 8 := hcb (p 2)
    have h3 : |tent (p 1 - q1)| ≤ 1 := by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _
    calc |α t p| = |(t : ℝ)| * |c (p 2)| * |tent (p 1 - q1)| := by simp [α, abs_mul]
      _ ≤ 1 * (1 / 8) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hα_mk : ∀ t p x, α t (mk3 x (p 1) (p 2)) = α t p := fun t p x => by
    simp [α, mk3_one, mk3_two]
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (q0 + tentFwd (α t p) (p 0 - q0)) (p 1) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (q0 + tentInv (α t p) (p 0 - q0)) (p 1) (p 2)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul (hc.comp ((continuous_apply 2).comp continuous_snd))).mul
      (continuous_tent.comp (((continuous_apply 1).comp continuous_snd).sub continuous_const))
  have h1 := ambient_of_family A F G
    (fun t p => by
      apply mk3_ext
      · simp only [F, G, mk3_zero, hα_mk, add_sub_cancel_left]
        rw [tentFwd_tentInv (hα_b t p)]; ring
      · rfl
      · rfl)
    (fun t p => by
      apply mk3_ext
      · simp only [F, G, mk3_zero, hα_mk, add_sub_cancel_left]
        rw [tentInv_tentFwd (hα_b t p)]; ring
      · rfl
      · rfl)
    (continuous_mk3
      (continuous_const.add
        ((((continuous_apply 0).comp continuous_snd).sub continuous_const).add
          (hα_c.mul (continuous_tent.comp (((continuous_apply 0).comp continuous_snd).sub continuous_const)))))
      ((continuous_apply 1).comp continuous_snd)
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hαt : Continuous (α t) := hα_c.comp (continuous_const.prodMk continuous_id)
      continuous_mk3
        (continuous_const.add
          (continuous_tentInv_of_bound hαt (hα_b t) (fun p => p 0 - q0)
            ((continuous_apply 0).sub continuous_const)))
        (continuous_apply 1) (continuous_apply 2))
    (fun p => by simp [F, tentFwd, α, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0 + c (p 2) * tent (p 1 - q1) * tent (p 0 - q0)) (p 1) (p 2) := by
    funext p; apply mk3_ext
    · simp only [F, tentFwd, α, mk3_zero, Set.Icc.coe_one, one_mul]; ring
    · rfl
    · rfl
  rwa [heq] at h1

private lemma iso_tentTiltY (A : Set (Fin 3 → ℝ)) (q0 q1 : ℝ) (c : ℝ → ℝ)
    (hc : Continuous c) (hcb : ∀ z, |c z| ≤ 1 / 8) :
    AmbientIsotopic A ((fun p =>
      mk3 (p 0) (p 1 + c (p 2) * tent (p 0 - q0) * tent (p 1 - q1)) (p 2)) '' A) := by
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * c (p 2) * tent (p 0 - q0)
  have hα_b : ∀ t p, |α t p| ≤ 1 / 8 := fun t p => by
    have h1 : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    have h2 : |c (p 2)| ≤ 1 / 8 := hcb (p 2)
    have h3 : |tent (p 0 - q0)| ≤ 1 := by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _
    calc |α t p| = |(t : ℝ)| * |c (p 2)| * |tent (p 0 - q0)| := by simp [α, abs_mul]
      _ ≤ 1 * (1 / 8) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hα_mk : ∀ t p y, α t (mk3 (p 0) y (p 2)) = α t p := fun t p y => by
    simp [α, mk3_zero, mk3_two]
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (q1 + tentFwd (α t p) (p 1 - q1)) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (q1 + tentInv (α t p) (p 1 - q1)) (p 2)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul (hc.comp ((continuous_apply 2).comp continuous_snd))).mul
      (continuous_tent.comp (((continuous_apply 0).comp continuous_snd).sub continuous_const))
  have h1 := ambient_of_family A F G
    (fun t p => by
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, hα_mk, add_sub_cancel_left]
        rw [tentFwd_tentInv (hα_b t p)]; ring
      · rfl)
    (fun t p => by
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, hα_mk, add_sub_cancel_left]
        rw [tentInv_tentFwd (hα_b t p)]; ring
      · rfl)
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      (continuous_const.add
        ((((continuous_apply 1).comp continuous_snd).sub continuous_const).add
          (hα_c.mul (continuous_tent.comp (((continuous_apply 1).comp continuous_snd).sub continuous_const)))))
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hαt : Continuous (α t) := hα_c.comp (continuous_const.prodMk continuous_id)
      continuous_mk3
        (continuous_apply 0)
        (continuous_const.add
          (continuous_tentInv_of_bound hαt (hα_b t) (fun p => p 1 - q1)
            ((continuous_apply 1).sub continuous_const)))
        (continuous_apply 2))
    (fun p => by simp [F, tentFwd, α, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0) (p 1 + c (p 2) * tent (p 0 - q0) * tent (p 1 - q1)) (p 2) := by
    funext p; apply mk3_ext
    · rfl
    · simp only [F, tentFwd, α, mk3_one, Set.Icc.coe_one, one_mul]; ring
    · rfl
  rwa [heq] at h1

/-! #### Diagonal-to-staircase isotopy for a single `z`-edge -/

private lemma continuous_triHat : Continuous triHat :=
  continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))

private lemma triHat_nonneg (u : ℝ) : 0 ≤ triHat u := le_max_left _ _

private lemma triHat_le_half (u : ℝ) : triHat u ≤ 1 / 2 := by
  unfold triHat
  refine max_le (by norm_num) ?_
  rcases le_or_gt u (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma triHat_eq_zero_of_le_zero {u : ℝ} (h : u ≤ 0) : triHat u = 0 := by
  unfold triHat
  exact max_eq_left ((min_le_left _ _).trans h)

private lemma triHat_eq_zero_of_ge_one {u : ℝ} (h : 1 ≤ u) : triHat u = 0 := by
  unfold triHat
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma continuous_stairDisp (startUp endDown : Bool) :
    Continuous (stairDisp startUp endDown) :=
  ((continuous_const.mul (continuous_triHat.comp (continuous_const.mul continuous_id))).add
    (continuous_triHat.comp ((continuous_const.mul continuous_id).sub continuous_const))).add
    (continuous_const.mul (continuous_triHat.comp ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma stairDisp_abs_le_half (startUp endDown : Bool) (τ : ℝ) :
    |stairDisp startUp endDown τ| ≤ 1 / 2 := by
  unfold stairDisp
  have hpm : ∀ b : Bool, |(if b then (-1 : ℝ) else 1)| = 1 := fun b => by cases b <;> norm_num
  have hpm' : ∀ b : Bool, |(if b then (1 : ℝ) else -1)| = 1 := fun b => by cases b <;> norm_num
  rcases le_or_gt (3 * τ) 1 with h1 | h1
  · rw [triHat_eq_zero_of_le_zero (by linarith : 3 * τ - 1 ≤ 0),
        triHat_eq_zero_of_le_zero (by linarith : 3 * τ - 2 ≤ 0)]
    simp only [add_zero, mul_zero, abs_mul, hpm, one_mul, abs_of_nonneg (triHat_nonneg _)]
    exact triHat_le_half _
  rcases le_or_gt (3 * τ) 2 with h2 | h2
  · rw [triHat_eq_zero_of_ge_one h1.le, triHat_eq_zero_of_le_zero (by linarith : 3 * τ - 2 ≤ 0)]
    simp only [mul_zero, zero_add, add_zero, abs_of_nonneg (triHat_nonneg _)]
    exact triHat_le_half _
  · rw [triHat_eq_zero_of_ge_one (by linarith : 1 ≤ 3 * τ),
        triHat_eq_zero_of_ge_one (by linarith : 1 ≤ 3 * τ - 1)]
    simp only [mul_zero, zero_add, abs_mul, hpm', one_mul, abs_of_nonneg (triHat_nonneg _)]
    exact triHat_le_half _

private lemma stairDisp_eq_zero_of_le_zero (startUp endDown : Bool) {τ : ℝ} (h : τ ≤ 0) :
    stairDisp startUp endDown τ = 0 := by
  unfold stairDisp
  rw [triHat_eq_zero_of_le_zero (by linarith),
      triHat_eq_zero_of_le_zero (by linarith),
      triHat_eq_zero_of_le_zero (by linarith)]
  ring

private lemma stairDisp_eq_zero_of_ge_one (startUp endDown : Bool) {τ : ℝ} (h : 1 ≤ τ) :
    stairDisp startUp endDown τ = 0 := by
  unfold stairDisp
  rw [triHat_eq_zero_of_ge_one (by linarith),
      triHat_eq_zero_of_ge_one (by linarith),
      triHat_eq_zero_of_ge_one (by linarith)]
  ring

private lemma continuous_chiBox : Continuous chiBox :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const 3)))

private lemma chiBox_bounds (ξ : ℝ) : 0 ≤ chiBox ξ ∧ chiBox ξ ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma chiBox_eq_one {ξ : ℝ} (h0 : 0 ≤ ξ) (h6 : ξ ≤ 6) : chiBox ξ = 1 := by
  unfold chiBox
  have habs : |ξ - 3| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma chiBox_eq_zero {ξ : ℝ} (h : 6 ≤ |ξ - 3|) : chiBox ξ = 0 := by
  unfold chiBox
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma iso_diagToStaircase (A : Set (Fin 3 → ℝ)) (a₀ b₀ z₀ : ℝ) (startUp endDown : Bool) :
    AmbientIsotopic A (diagStairMap a₀ b₀ z₀ startUp endDown '' A) := by
  let ξ : (Fin 3 → ℝ) → ℝ := fun p => (p 0 - a₀) + (p 1 - b₀)
  let η : (Fin 3 → ℝ) → ℝ := fun p => (p 0 - a₀) - (p 1 - b₀)
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p =>
    (t : ℝ) * stairDisp startUp endDown (p 2 - z₀) * chiBox (ξ p) / 8
  have hα_b : ∀ t p, |α t p| ≤ 1 / 8 := fun t p => by
    have ht : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    have hs : |stairDisp startUp endDown (p 2 - z₀)| ≤ 1 / 2 := stairDisp_abs_le_half _ _ _
    have hc : |chiBox (ξ p)| ≤ 1 := by
      rw [abs_of_nonneg (chiBox_bounds _).1]; exact (chiBox_bounds _).2
    have hmul : |(t : ℝ)| * |stairDisp startUp endDown (p 2 - z₀)| * |chiBox (ξ p)| ≤ 1 * (1 / 2) * 1 :=
      mul_le_mul (mul_le_mul ht hs (abs_nonneg _) zero_le_one) hc (abs_nonneg _) (by norm_num)
    simp only [α, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    linarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0 + 8 * α t p * tent (η p / 16)) (p 1 - 8 * α t p * tent (η p / 16)) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t q =>
    let u := tentInv (α t q) (η q / 16)
    mk3 (a₀ + (ξ q + 16 * u) / 2) (b₀ + (ξ q - 16 * u) / 2) (q 2)
  have hξ_c : Continuous ξ :=
    ((continuous_apply 0).sub continuous_const).add ((continuous_apply 1).sub continuous_const)
  have hη_c : Continuous η :=
    ((continuous_apply 0).sub continuous_const).sub ((continuous_apply 1).sub continuous_const)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    (((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_stairDisp startUp endDown).comp
        (((continuous_apply 2).comp continuous_snd).sub continuous_const))).mul
      (continuous_chiBox.comp (hξ_c.comp continuous_snd))).div_const 8
  have hξ_F : ∀ t p, ξ (F t p) = ξ p := fun t p => by
    simp only [ξ, F, mk3_zero, mk3_one]; ring
  have hα_F : ∀ t p, α t (F t p) = α t p := fun t p => by
    simp only [α, hξ_F, F, mk3_two]
  have hη_F : ∀ t p, η (F t p) / 16 = tentFwd (α t p) (η p / 16) := fun t p => by
    simp only [η, F, mk3_zero, mk3_one, tentFwd]; ring
  have hξ_G : ∀ t q, ξ (G t q) = ξ q := fun t q => by
    simp only [ξ, G, mk3_zero, mk3_one]; ring
  have hα_G : ∀ t q, α t (G t q) = α t q := fun t q => by
    simp only [α, hξ_G, G, mk3_two]
  have hη_G : ∀ t q, η (G t q) / 16 = tentInv (α t q) (η q / 16) := fun t q => by
    simp only [η, G, mk3_zero, mk3_one]; ring
  have h1 := ambient_of_family A F G
    (fun t q => by
      have htf := tentFwd_tentInv (hα_b t q) (v := η q / 16)
      have hηeq : η (F t (G t q)) = η q := by
        have := hη_F t (G t q)
        rw [hα_G, hη_G, htf] at this; linarith
      have hξeq : ξ (F t (G t q)) = ξ q := by rw [hξ_F, hξ_G]
      apply mk3_ext
      · simp only [ξ, η] at hξeq hηeq; linarith
      · simp only [ξ, η] at hξeq hηeq; linarith
      · rfl)
    (fun t p => by
      have hti := tentInv_tentFwd (hα_b t p) (u := η p / 16)
      apply mk3_ext
      · simp only [G, mk3_zero, hξ_F, hα_F, hη_F, hti, ξ, η]; ring
      · simp only [G, mk3_one, hξ_F, hα_F, hη_F, hti, ξ, η]; ring
      · rfl)
    (continuous_mk3
      (((continuous_apply 0).comp continuous_snd).add
        ((continuous_const.mul hα_c).mul
          (continuous_tent.comp ((hη_c.comp continuous_snd).div_const 16))))
      (((continuous_apply 1).comp continuous_snd).sub
        ((continuous_const.mul hα_c).mul
          (continuous_tent.comp ((hη_c.comp continuous_snd).div_const 16))))
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hαt : Continuous (α t) := hα_c.comp (continuous_const.prodMk continuous_id)
      have hu : Continuous (fun q => tentInv (α t q) (η q / 16)) :=
        continuous_tentInv_of_bound hαt (hα_b t) (fun q => η q / 16) (hη_c.div_const 16)
      continuous_mk3
        (continuous_const.add ((hξ_c.add (continuous_const.mul hu)).div_const 2))
        (continuous_const.add ((hξ_c.sub (continuous_const.mul hu)).div_const 2))
        (continuous_apply 2))
    (fun p => by simp [F, α, mk3_eta])
  have heq : F 1 = diagStairMap a₀ b₀ z₀ startUp endDown := by
    funext p; apply mk3_ext
    · simp only [F, α, ξ, η, diagStairMap, mk3_zero, Set.Icc.coe_one, one_mul]; ring
    · simp only [F, α, ξ, η, diagStairMap, mk3_one, Set.Icc.coe_one, one_mul]; ring
    · rfl
  rwa [heq] at h1

private lemma diagStairMap_fix {a₀ b₀ z₀ : ℝ} {startUp endDown : Bool} {p : Fin 3 → ℝ}
    (h : p 2 ≤ z₀ ∨ z₀ + 1 ≤ p 2 ∨ 45 ≤ |p 0 - a₀| ∨ 45 ≤ |p 1 - b₀|) :
    diagStairMap a₀ b₀ z₀ startUp endDown p = p := by
  have hδ : stairDisp startUp endDown (p 2 - z₀) * chiBox ((p 0 - a₀) + (p 1 - b₀)) *
      tent (((p 0 - a₀) - (p 1 - b₀)) / 16) = 0 := by
    rcases h with hz1 | hz2 | hx | hy
    · rw [stairDisp_eq_zero_of_le_zero _ _ (by linarith), zero_mul, zero_mul]
    · rw [stairDisp_eq_zero_of_ge_one _ _ (by linarith), zero_mul, zero_mul]
    · set u := p 0 - a₀
      set v := p 1 - b₀
      have htri : 2 * |u| ≤ |u + v| + |u - v| := by
        have h1 := abs_add_le (u + v) (u - v)
        have h2 : (u + v) + (u - v) = 2 * u := by ring
        rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1; exact h1
      rcases le_or_gt 45 |u + v| with hxi | hxi
      · have h6 : 6 ≤ |(u + v) - 3| := by
          have := abs_sub_abs_le_abs_sub (u + v) 3
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at this; linarith
        rw [chiBox_eq_zero h6, mul_zero, zero_mul]
      · have heta : 45 ≤ |u - v| := by linarith
        have hq : 1 / 4 ≤ |(u - v) / 16| := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; linarith
        rw [tent_eq_zero_of_abs_ge hq, mul_zero]
    · set u := p 0 - a₀
      set v := p 1 - b₀
      have htri : 2 * |v| ≤ |u + v| + |u - v| := by
        have h1 := abs_sub_le (u + v) 0 (u - v)
        have h2 := abs_add_le (u + v) (-(u - v))
        rw [abs_neg] at h2
        have h3 : (u + v) + -(u - v) = 2 * v := by ring
        rw [h3, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2; exact h2
      rcases le_or_gt 45 |u + v| with hxi | hxi
      · have h6 : 6 ≤ |(u + v) - 3| := by
          have := abs_sub_abs_le_abs_sub (u + v) 3
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at this; linarith
        rw [chiBox_eq_zero h6, mul_zero, zero_mul]
      · have heta : 45 ≤ |u - v| := by linarith
        have hq : 1 / 4 ≤ |(u - v) / 16| := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]; linarith
        rw [tent_eq_zero_of_abs_ge hq, mul_zero]
  apply mk3_ext
  · simp [diagStairMap, mk3_zero, hδ]
  · simp [diagStairMap, mk3_one, hδ]
  · rfl

private lemma diagStairMap_image_diag (a₀ b₀ z₀ : ℝ) (startUp endDown : Bool) :
    diagStairMap a₀ b₀ z₀ startUp endDown ''
      segment ℝ (mk3 a₀ b₀ z₀) (mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) =
    ⋃ j : Fin 6, segment ℝ
      (mk3 (a₀ + ((stairPt startUp endDown j.val).1 : ℝ))
           (b₀ + ((stairPt startUp endDown j.val).2 : ℝ))
           (z₀ + (j.val : ℝ) / 6))
      (mk3 (a₀ + ((stairPt startUp endDown (j.val + 1)).1 : ℝ))
           (b₀ + ((stairPt startUp endDown (j.val + 1)).2 : ℝ))
           (z₀ + ((j.val + 1 : ℕ) : ℝ) / 6)) := by
  have heval : ∀ (j : Fin 6) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      diagStairMap a₀ b₀ z₀ startUp endDown
        ((1 - ((j.val : ℝ) + t) / 6) • mk3 a₀ b₀ z₀ + (((j.val : ℝ) + t) / 6) • mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) =
      (1 - t) • mk3 (a₀ + ((stairPt startUp endDown j.val).1 : ℝ))
                    (b₀ + ((stairPt startUp endDown j.val).2 : ℝ))
                    (z₀ + (j.val : ℝ) / 6) +
      t • mk3 (a₀ + ((stairPt startUp endDown (j.val + 1)).1 : ℝ))
              (b₀ + ((stairPt startUp endDown (j.val + 1)).2 : ℝ))
              (z₀ + ((j.val + 1 : ℕ) : ℝ) / 6) := by
    intro j t ht
    set τ := ((j.val : ℝ) + t) / 6
    have hτ0 : 0 ≤ τ := by
      dsimp only [τ]; have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith [ht.1]
    have hτ1 : τ ≤ 1 := by
      dsimp only [τ]; have : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
      linarith [ht.2]
    have hp0 : ((1 - τ) • mk3 a₀ b₀ z₀ + τ • mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) 0 = a₀ + 3 * τ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_zero]; ring
    have hp1 : ((1 - τ) • mk3 a₀ b₀ z₀ + τ • mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) 1 = b₀ + 3 * τ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_one]; ring
    have hp2 : ((1 - τ) • mk3 a₀ b₀ z₀ + τ • mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) 2 = z₀ + τ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_two]; ring
    have hchi : chiBox (3 * τ + 3 * τ) = 1 := chiBox_eq_one (by linarith) (by linarith)
    have htent0 : tent ((3 * τ - 3 * τ) / 16) = 1 := by
      rw [sub_self, zero_div, tent_zero]
    have hdisp : stairDisp startUp endDown τ =
        ((1 - t) * (((stairPt startUp endDown j.val).1 : ℝ) - ((stairPt startUp endDown j.val).2 : ℝ)) +
         t * (((stairPt startUp endDown (j.val + 1)).1 : ℝ) - ((stairPt startUp endDown (j.val + 1)).2 : ℝ))) / 2 := by
      fin_cases j
      · have hτe : τ = t / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * (t / 6)) = t / 2 := by
          unfold triHat; rw [min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]; ring
        have hth2 : triHat (3 * (t / 6) - 1) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        have hth3 : triHat (3 * (t / 6) - 2) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        rw [hth1, hth2, hth3]; rcases startUp with _ | _ <;> (simp [stairPt]; try ring)
      · have hτe : τ = (1 + t) / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * ((1 + t) / 6)) = (1 - t) / 2 := by
          unfold triHat; rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]; ring
        have hth2 : triHat (3 * ((1 + t) / 6) - 1) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        have hth3 : triHat (3 * ((1 + t) / 6) - 2) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        rw [hth1, hth2, hth3]; rcases startUp with _ | _ <;> (simp [stairPt]; try ring)
      · have hτe : τ = (2 + t) / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * ((2 + t) / 6)) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth2 : triHat (3 * ((2 + t) / 6) - 1) = t / 2 := by
          unfold triHat; rw [min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]; ring
        have hth3 : triHat (3 * ((2 + t) / 6) - 2) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        rw [hth1, hth2, hth3]; simp [stairPt]; ring
      · have hτe : τ = (3 + t) / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * ((3 + t) / 6)) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth2 : triHat (3 * ((3 + t) / 6) - 1) = (1 - t) / 2 := by
          unfold triHat; rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]; ring
        have hth3 : triHat (3 * ((3 + t) / 6) - 2) = 0 := triHat_eq_zero_of_le_zero (by linarith [ht.2])
        rw [hth1, hth2, hth3]; simp [stairPt]; ring
      · have hτe : τ = (4 + t) / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * ((4 + t) / 6)) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth2 : triHat (3 * ((4 + t) / 6) - 1) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth3 : triHat (3 * ((4 + t) / 6) - 2) = t / 2 := by
          unfold triHat; rw [min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]; ring
        rw [hth1, hth2, hth3]; cases endDown <;> simp [stairPt] <;> ring
      · have hτe : τ = (5 + t) / 6 := by simp [τ]
        rw [hτe]; unfold stairDisp
        have hth1 : triHat (3 * ((5 + t) / 6)) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth2 : triHat (3 * ((5 + t) / 6) - 1) = 0 := triHat_eq_zero_of_ge_one (by linarith [ht.1])
        have hth3 : triHat (3 * ((5 + t) / 6) - 2) = (1 - t) / 2 := by
          unfold triHat; rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]; ring
        rw [hth1, hth2, hth3]; cases endDown <;> simp [stairPt] <;> ring
    have hsum : ∀ k : ℕ, k ≤ 6 →
        ((stairPt startUp endDown k).1 : ℝ) + ((stairPt startUp endDown k).2 : ℝ) = (k : ℝ) := by
      intro k hk
      interval_cases k <;> cases startUp <;> cases endDown <;> norm_num [stairPt]
    have hs1 := hsum j.val (by omega)
    have hs2 := hsum (j.val + 1) (by omega)
    have hs2' : ((stairPt startUp endDown (j.val + 1)).1 : ℝ) +
        ((stairPt startUp endDown (j.val + 1)).2 : ℝ) = (j.val : ℝ) + 1 := by
      push_cast at hs2; exact hs2
    apply mk3_ext
    · simp only [diagStairMap, mk3_zero, hp0, hp1, hp2, add_sub_cancel_left, hchi, htent0, mul_one,
        hdisp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [τ]
      linear_combination -((1 - t) / 2) * hs1 - (t / 2) * hs2'
    · simp only [diagStairMap, mk3_one, hp0, hp1, hp2, add_sub_cancel_left, hchi, htent0, mul_one,
        hdisp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [τ]
      linear_combination -((1 - t) / 2) * hs1 - (t / 2) * hs2'
    · simp only [diagStairMap, mk3_two, hp2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [τ]; push_cast; ring
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    have hex : ∃ j : Fin 6, ∃ t ∈ Icc (0 : ℝ) 1, τ = ((j.val : ℝ) + t) / 6 := by
      rcases hτ.2.eq_or_lt with rfl | hlt
      · exact ⟨⟨5, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
      · have hfl : ⌊6 * τ⌋₊ < 6 :=
          (Nat.floor_lt (by linarith [hτ.1])).mpr (show 6 * τ < (6 : ℕ) by push_cast; linarith)
        refine ⟨⟨⌊6 * τ⌋₊, hfl⟩, 6 * τ - (⌊6 * τ⌋₊ : ℝ),
          ⟨by linarith [Nat.floor_le (by linarith [hτ.1] : 0 ≤ 6 * τ)],
           by linarith [Nat.lt_floor_add_one (6 * τ)]⟩, ?_⟩
        dsimp only; ring
    rcases hex with ⟨j, t, ht, rfl⟩
    exact ⟨j, t, ht, (heval j t ht).symm⟩
  · rintro ⟨j, t, ht, rfl⟩
    set τ := ((j.val : ℝ) + t) / 6
    have hτ : τ ∈ Icc (0 : ℝ) 1 := by
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have hj5 : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
      exact ⟨by dsimp only [τ]; linarith [ht.1], by dsimp only [τ]; linarith [ht.2]⟩
    exact ⟨(1 - τ) • mk3 a₀ b₀ z₀ + τ • mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1), ⟨τ, hτ, rfl⟩, heval j t ht⟩

/-! ### Section 3: Piecewise Gluing, Lattice Segments, Stage 1 Tilt, & Height Matching -/

private lemma pwGlue_seg {α : Type*} {M : ℕ} (hM : 0 < M)
    (seg : ∀ k, k < M → ℝ → α)
    (hglue : ∀ k (hk : k < M),
      seg k hk 1 = seg (finRotate M ⟨k, hk⟩).val (finRotate M ⟨k, hk⟩).isLt 0)
    (k : ℕ) (hk : k < M) (s : ℝ) (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    pwGlue hM seg s = seg k hk (s - (k : ℝ)) := by
  have hseg_eq : ∀ k₁ hk₁ k₂ hk₂ t₁ t₂, k₁ = k₂ → t₁ = t₂ → seg k₁ hk₁ t₁ = seg k₂ hk₂ t₂ := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  by_cases hs0 : s ≤ 0
  · have hk0 : k = 0 := by
      have : (k : ℝ) ≤ 0 := hs.1.trans hs0
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg k))
    have hsz : s = 0 := le_antisymm hs0 (by rw [hk0, Nat.cast_zero] at hs; exact hs.1)
    subst hk0; rw [hsz]; simp only [pwGlue, if_pos le_rfl, Nat.cast_zero, sub_self]
  by_cases hsM : (M : ℝ) ≤ s
  · have hkM : k = M - 1 := by
      have : (M : ℝ) ≤ (k : ℝ) + 1 := hsM.trans hs.2
      have : M ≤ k + 1 := by exact_mod_cast this
      omega
    have hs_eq : s = (M : ℝ) := le_antisymm (by
      have : (k : ℝ) + 1 = (M : ℝ) := by rw [hkM]; push_cast [show 1 ≤ M by omega]; ring
      linarith [hs.2]) hsM
    have hrotM : finRotate M ⟨k, hk⟩ = ⟨0, hM⟩ := by
      apply Fin.ext
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
        (⟨k, hk⟩ : Fin M) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
    have hsub : s - (k : ℝ) = 1 := by
      rw [hs_eq, hkM]; push_cast [show 1 ≤ M by omega]; ring
    simp only [pwGlue, if_neg hs0, if_pos hsM, hsub]
    rw [hglue k hk]
    exact hseg_eq _ _ _ _ _ _ (by simp [hrotM]) rfl
  · simp only [pwGlue, if_neg hs0, if_neg hsM]
    have hs_nn : 0 ≤ s := le_of_not_ge hs0
    rcases hs.2.eq_or_lt with htop | hlt
    · have hk1 : k + 1 < M := by
        have : ((k + 1 : ℕ) : ℝ) < (M : ℝ) := by push_cast; linarith [lt_of_not_ge hsM]
        exact_mod_cast this
      have hfl : ⌊s⌋₊ = k + 1 := by
        rw [htop, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hmin : min (M - 1) ⌊s⌋₊ = k + 1 := by rw [hfl]; omega
      have hrot_k : finRotate M ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
        apply Fin.ext
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
          (⟨k, hk⟩ : Fin M) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
      rw [hseg_eq _ _ (k + 1) hk1 _ 0 hmin (by rw [hmin, htop]; push_cast; ring)]
      rw [show s - (k : ℝ) = 1 by linarith, hglue k hk]
      exact hseg_eq _ _ _ _ _ _ (by simp [hrot_k]) rfl
    · have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff hs_nn).mpr ⟨hs.1, hlt⟩
      have hmin : min (M - 1) ⌊s⌋₊ = k := by rw [hfl]; omega
      exact hseg_eq _ _ k hk _ _ hmin (by rw [hmin])

private lemma pwGlue_continuous {α : Type*} [TopologicalSpace α] {M : ℕ} (hM : 0 < M)
    (seg : ∀ k, k < M → ℝ → α)
    (hcont : ∀ k (hk : k < M), ContinuousOn (seg k hk) (Icc 0 1))
    (hglue : ∀ k (hk : k < M),
      seg k hk 1 = seg (finRotate M ⟨k, hk⟩).val (finRotate M ⟨k, hk⟩).isLt 0) :
    Continuous (pwGlue hM seg) := by
  have hOn_seg : ∀ k (hk : k < M), ContinuousOn (pwGlue hM seg) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k hk
    have hc : ContinuousOn (fun s : ℝ => seg k hk (s - (k : ℝ)))
        (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (hcont k hk).comp (continuous_id.sub continuous_const).continuousOn
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact hc.congr fun s hs => pwGlue_seg hM seg hglue k hk s hs
  have hOn_pref : ∀ k : ℕ, k ≤ M → ContinuousOn (pwGlue hM seg) (Icc (0 : ℝ) (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (continuousOn_const (c := seg 0 hM 0)).congr fun s hs => by
        have hs' : s ≤ 0 := by simpa using hs.2
        simp only [pwGlue, if_pos hs']
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hOn_seg k (by omega)
      have hu : Icc (0 : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1) = Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)
      rw [← hu]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hOn_Icc : ContinuousOn (pwGlue hM seg) (Icc (0 : ℝ) (M : ℝ)) := hOn_pref M le_rfl
  have hOn_le0 : ContinuousOn (pwGlue hM seg) (Iic (0 : ℝ)) :=
    (continuousOn_const (c := seg 0 hM 0)).congr fun s hs => by
      have hs' : s ≤ 0 := hs
      simp only [pwGlue, if_pos hs']
  have hOn_geM : ContinuousOn (pwGlue hM seg) (Ici (M : ℝ)) :=
    (continuousOn_const (c := seg 0 hM 0)).congr fun s hs => by
      have hs' : (M : ℝ) ≤ s := hs
      have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      simp only [pwGlue, if_neg (by linarith : ¬ s ≤ 0), if_pos hs']
  have hOn_nonneg : ContinuousOn (pwGlue hM seg) (Ici (0 : ℝ)) := by
    have hu : Icc (0 : ℝ) (M : ℝ) ∪ Ici (M : ℝ) = Ici (0 : ℝ) :=
      Icc_union_Ici_eq_Ici (Nat.cast_nonneg M)
    rw [← hu]
    exact hOn_Icc.union_of_isClosed hOn_geM isClosed_Icc isClosed_Ici
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hOn_le0.union_of_isClosed hOn_nonneg isClosed_Iic isClosed_Ici

private lemma unit_step_cases {a b : ℤ × ℤ} (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)) ∨
    (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) := by
  rcases abs_cases (a.1 - b.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a.2 - b.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

private lemma unit_seg_disjoint {a b c d : ℤ × ℤ}
    (hab : |a.1 - b.1| + |a.2 - b.2| = 1) (hcd : |c.1 - d.1| + |c.2 - d.2| = 1)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (heq : interp2 a b t = interp2 c d s) :
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) := by
  have h0 : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ) :=
    congrArg Prod.fst heq
  have h1 : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) :=
    congrArg Prod.snd heq
  have hit_int : ∀ (u v k : ℤ) (r : ℝ), (v = u + 1 ∨ v = u - 1) → r ∈ Icc 0 1 →
      (1 - r) * (u : ℝ) + r * (v : ℝ) = (k : ℝ) → r = 0 ∨ r = 1 := by
    intro u v k r huv hr hk
    rcases huv with rfl | rfl
    · have hkr : (u : ℝ) + r = (k : ℝ) := by push_cast at hk; linarith
      have hk_lo : u ≤ k := by exact_mod_cast (show (u : ℝ) ≤ (k : ℝ) by linarith [hr.1])
      have hk_hi : k ≤ u + 1 := by
        exact_mod_cast (show (k : ℝ) ≤ ((u + 1 : ℤ) : ℝ) by push_cast; linarith [hr.2])
      rcases (show k = u ∨ k = u + 1 by omega) with rfl | rfl
      · left; linarith
      · right; push_cast at hkr; linarith
    · have hkr : (u : ℝ) - r = (k : ℝ) := by push_cast at hk; linarith
      have hk_hi : k ≤ u := by exact_mod_cast (show (k : ℝ) ≤ (u : ℝ) by linarith [hr.1])
      have hk_lo : u - 1 ≤ k := by
        exact_mod_cast (show ((u - 1 : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith [hr.2])
      rcases (show k = u ∨ k = u - 1 by omega) with rfl | rfl
      · left; linarith
      · right; push_cast at hkr; linarith
  have par_case : ∀ (u v w z : ℤ) (r q : ℝ), (v = u + 1 ∨ v = u - 1) → (z = w + 1 ∨ z = w - 1) →
      ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → r ∈ Icc 0 1 → q ∈ Icc 0 1 →
      (1 - r) * (u : ℝ) + r * (v : ℝ) = (1 - q) * (w : ℝ) + q * (z : ℝ) →
      (r = 0 ∨ r = 1) ∧ (q = 0 ∨ q = 1) := by
    intro u v w z r q huv hwz hne' hr hq hlin
    have hdisj : max u v ≤ min w z ∨ max w z ≤ min u v := by omega
    have hru : (min u v : ℝ) ≤ (1 - r) * (u : ℝ) + r * (v : ℝ) ∧
        (1 - r) * (u : ℝ) + r * (v : ℝ) ≤ (max u v : ℝ) := by
      have h1' : (min u v : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u v
      have h2' : (min u v : ℝ) ≤ (v : ℝ) := by exact_mod_cast min_le_right u v
      have h3' : (u : ℝ) ≤ (max u v : ℝ) := by exact_mod_cast le_max_left u v
      have h4' : (v : ℝ) ≤ (max u v : ℝ) := by exact_mod_cast le_max_right u v
      constructor <;> nlinarith [hr.1, hr.2]
    have hqw : (min w z : ℝ) ≤ (1 - q) * (w : ℝ) + q * (z : ℝ) ∧
        (1 - q) * (w : ℝ) + q * (z : ℝ) ≤ (max w z : ℝ) := by
      have h1' : (min w z : ℝ) ≤ (w : ℝ) := by exact_mod_cast min_le_left w z
      have h2' : (min w z : ℝ) ≤ (z : ℝ) := by exact_mod_cast min_le_right w z
      have h3' : (w : ℝ) ≤ (max w z : ℝ) := by exact_mod_cast le_max_left w z
      have h4' : (z : ℝ) ≤ (max w z : ℝ) := by exact_mod_cast le_max_right w z
      constructor <;> nlinarith [hq.1, hq.2]
    rcases hdisj with hd | hd
    · have hle : (max u v : ℝ) ≤ (min w z : ℝ) := by exact_mod_cast hd
      have hval : (1 - r) * (u : ℝ) + r * (v : ℝ) = ((max u v : ℤ) : ℝ) := by rw [Int.cast_max]; linarith
      have hval' : (1 - q) * (w : ℝ) + q * (z : ℝ) = ((max u v : ℤ) : ℝ) := by rw [Int.cast_max]; linarith
      exact ⟨hit_int u v (max u v) r huv hr hval, hit_int w z (max u v) q hwz hq hval'⟩
    · have hle : (max w z : ℝ) ≤ (min u v : ℝ) := by exact_mod_cast hd
      have hval : (1 - r) * (u : ℝ) + r * (v : ℝ) = ((min u v : ℤ) : ℝ) := by rw [Int.cast_min]; linarith
      have hval' : (1 - q) * (w : ℝ) + q * (z : ℝ) = ((min u v : ℤ) : ℝ) := by rw [Int.cast_min]; linarith
      exact ⟨hit_int u v (min u v) r huv hr hval, hit_int w z (min u v) q hwz hq hval'⟩
  rcases unit_step_cases hab with ⟨hab2, hab1⟩ | ⟨hab1, hab2⟩ <;>
  rcases unit_step_cases hcd with ⟨hcd2, hcd1⟩ | ⟨hcd1, hcd2⟩
  · have ha2c2 : a.2 = c.2 := by
      have : (a.2 : ℝ) = (c.2 : ℝ) := by rw [← hab2, ← hcd2] at h1; linarith
      exact_mod_cast this
    have hne1 : ¬ ((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1)) := by
      intro h; apply hne
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨Prod.ext h1' ha2c2, Prod.ext h2' (by omega)⟩
      · right; exact ⟨Prod.ext h1' (by omega), Prod.ext h2' (by omega)⟩
    exact par_case a.1 b.1 c.1 d.1 t s hab1 hcd1 hne1 ht hs h0
  · have h0' : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (c.1 : ℝ) := by rw [← hcd1] at h0; linarith
    have h1' : (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) = (a.2 : ℝ) := by rw [← hab2] at h1; linarith
    exact ⟨hit_int a.1 b.1 c.1 t hab1 ht h0', hit_int c.2 d.2 a.2 s hcd2 hs h1'⟩
  · have h0' : (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ) = (a.1 : ℝ) := by rw [← hab1] at h0; linarith
    have h1' : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (c.2 : ℝ) := by rw [← hcd2] at h1; linarith
    exact ⟨hit_int a.2 b.2 c.2 t hab2 ht h1', hit_int c.1 d.1 a.1 s hcd1 hs h0'⟩
  · have ha1c1 : a.1 = c.1 := by
      have : (a.1 : ℝ) = (c.1 : ℝ) := by rw [← hab1, ← hcd1] at h0; linarith
      exact_mod_cast this
    have hne2 : ¬ ((a.2 = c.2 ∧ b.2 = d.2) ∨ (a.2 = d.2 ∧ b.2 = c.2)) := by
      intro h; apply hne
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨Prod.ext ha1c1 h1', Prod.ext (by omega) h2'⟩
      · right; exact ⟨Prod.ext (by omega) h1', Prod.ext (by omega) h2'⟩
    exact par_case a.2 b.2 c.2 d.2 t s hab2 hcd2 hne2 ht hs h1

private lemma seg_away_from_int {a b q : ℤ × ℤ}
    (hab : |a.1 - b.1| + |a.2 - b.2| = 1) (ha : a ≠ q) (hb : b ≠ q)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    tent ((interp2 a b t).1 - (q.1 : ℝ)) * tent ((interp2 a b t).2 - (q.2 : ℝ)) = 0 := by
  rcases unit_step_cases hab with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · by_cases hq2 : a.2 = q.2
    · have ha1 : a.1 ≠ q.1 := fun h => ha (Prod.ext h hq2)
      have hb1 : b.1 ≠ q.1 := fun h => hb (Prod.ext h (by omega))
      have hsep : 1 / 4 ≤ |(interp2 a b t).1 - (q.1 : ℝ)| := by
        simp only [interp2]
        have hcases : (q.1 + 1 ≤ a.1 ∧ q.1 + 1 ≤ b.1) ∨ (a.1 ≤ q.1 - 1 ∧ b.1 ≤ q.1 - 1) := by omega
        rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : (q.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast hA
          have hB' : (q.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hB
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
        · have hA' : (a.1 : ℝ) ≤ (q.1 : ℝ) - 1 := by exact_mod_cast hA
          have hB' : (b.1 : ℝ) ≤ (q.1 : ℝ) - 1 := by exact_mod_cast hB
          rw [abs_of_nonpos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      rw [tent_eq_zero_of_abs_ge hsep, zero_mul]
    · have hsep : 1 / 4 ≤ |(interp2 a b t).2 - (q.2 : ℝ)| := by
        simp only [interp2, ← h2]
        have hne : (a.2 : ℝ) - (q.2 : ℝ) = ((a.2 - q.2 : ℤ) : ℝ) := by push_cast; ring
        have h1' : (1 : ℤ) ≤ |a.2 - q.2| := by
          rcases abs_cases (a.2 - q.2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have h1r : (1 : ℝ) ≤ |(a.2 : ℝ) - (q.2 : ℝ)| := by rw [hne]; exact_mod_cast h1'
        have : (1 - t) * (a.2 : ℝ) + t * (a.2 : ℝ) - (q.2 : ℝ) = (a.2 : ℝ) - (q.2 : ℝ) := by ring
        rw [this]; linarith
      rw [tent_eq_zero_of_abs_ge hsep, mul_zero]
  · by_cases hq1 : a.1 = q.1
    · have ha2 : a.2 ≠ q.2 := fun h => ha (Prod.ext hq1 h)
      have hb2 : b.2 ≠ q.2 := fun h => hb (Prod.ext (by omega) h)
      have hsep : 1 / 4 ≤ |(interp2 a b t).2 - (q.2 : ℝ)| := by
        simp only [interp2]
        have hcases : (q.2 + 1 ≤ a.2 ∧ q.2 + 1 ≤ b.2) ∨ (a.2 ≤ q.2 - 1 ∧ b.2 ≤ q.2 - 1) := by omega
        rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : (q.2 : ℝ) + 1 ≤ (a.2 : ℝ) := by exact_mod_cast hA
          have hB' : (q.2 : ℝ) + 1 ≤ (b.2 : ℝ) := by exact_mod_cast hB
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
        · have hA' : (a.2 : ℝ) ≤ (q.2 : ℝ) - 1 := by exact_mod_cast hA
          have hB' : (b.2 : ℝ) ≤ (q.2 : ℝ) - 1 := by exact_mod_cast hB
          rw [abs_of_nonpos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      rw [tent_eq_zero_of_abs_ge hsep, mul_zero]
    · have hsep : 1 / 4 ≤ |(interp2 a b t).1 - (q.1 : ℝ)| := by
        simp only [interp2, ← h1]
        have hne : (a.1 : ℝ) - (q.1 : ℝ) = ((a.1 - q.1 : ℤ) : ℝ) := by push_cast; ring
        have h1' : (1 : ℤ) ≤ |a.1 - q.1| := by
          rcases abs_cases (a.1 - q.1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have h1r : (1 : ℝ) ≤ |(a.1 : ℝ) - (q.1 : ℝ)| := by rw [hne]; exact_mod_cast h1'
        have : (1 - t) * (a.1 : ℝ) + t * (a.1 : ℝ) - (q.1 : ℝ) = (a.1 : ℝ) - (q.1 : ℝ) := by ring
        rw [this]; linarith
      rw [tent_eq_zero_of_abs_ge hsep, zero_mul]

private lemma int_away_from_int {a q : ℤ × ℤ} (h : a ≠ q) :
    tent ((a.1 : ℝ) - (q.1 : ℝ)) * tent ((a.2 : ℝ) - (q.2 : ℝ)) = 0 := by
  by_cases h1 : a.1 = q.1
  · have h2 : a.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
    have hge : (1 : ℤ) ≤ |a.2 - q.2| := by
      rcases abs_cases (a.2 - q.2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    have hr : (1 : ℝ) ≤ |(a.2 : ℝ) - (q.2 : ℝ)| := by
      rw [show (a.2 : ℝ) - (q.2 : ℝ) = ((a.2 - q.2 : ℤ) : ℝ) by push_cast; ring]; exact_mod_cast hge
    have ht0 : tent ((a.2 : ℝ) - (q.2 : ℝ)) = 0 := tent_eq_zero_of_abs_ge (by linarith)
    rw [ht0, mul_zero]
  · have hge : (1 : ℤ) ≤ |a.1 - q.1| := by
      rcases abs_cases (a.1 - q.1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    have hr : (1 : ℝ) ≤ |(a.1 : ℝ) - (q.1 : ℝ)| := by
      rw [show (a.1 : ℝ) - (q.1 : ℝ) = ((a.1 - q.1 : ℤ) : ℝ) by push_cast; ring]; exact_mod_cast hge
    have ht0 : tent ((a.1 : ℝ) - (q.1 : ℝ)) = 0 := tent_eq_zero_of_abs_ge (by linarith)
    rw [ht0, zero_mul]

private lemma stage1_tilt_step_x {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    {U : Finset (Fin m)} {v : Fin m} (hvU : v ∉ U)
    (w : Fin m) (hw_def : w = finRotate m v) (hvw : v ≠ w)
    (hw_not_U : w ∉ U) (hsymm_v_not : (finRotate m).symm v ∉ U)
    (hsymm_w : (finRotate m).symm w = v)
    (hw_z : y w 2 = y (finRotate m w) 2)
    (z0 z1 q0 q1 : ℝ) (hz0 : z0 = (y v 2 : ℝ)) (hz1 : z1 = (y w 2 : ℝ))
    (hq0 : q0 = (y v 0 : ℝ)) (hq1 : q1 = (y v 1 : ℝ))
    (hq0w : (y w 0 : ℝ) = q0) (hq1w : (y w 1 : ℝ) = q1)
    (ramp : ℝ → ℝ) (hramp_c : Continuous ramp)
    (hramp_0 : ramp z0 = 0) (hramp_1 : ramp z1 = 1)
    (hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1)
    (hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t)
    (haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0)
    (hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0)
    (htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s)
    (htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1)
    (hdy0 : y w 1 = y (finRotate m w) 1)
    (hdx1 : y (finRotate m w) 0 = y w 0 + 1 ∨ y (finRotate m w) 0 = y w 0 - 1) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let dx : ℝ := (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ)
  have hdx_pm : dx = 1 ∨ dx = -1 := by
    rcases hdx1 with h | h
    · left; simp only [dx, h]; push_cast; ring
    · right; simp only [dx, h]; push_cast; ring
  have hdy_eq : (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ) = 0 := by
    have : (y (finRotate m w) 1 : ℝ) = (y w 1 : ℝ) := by exact_mod_cast hdy0.symm
    linarith
  let c : ℝ → ℝ := fun z => (dx / 8) * ramp z
  have hc_c : Continuous c := continuous_const.mul hramp_c
  have hc_b : ∀ z, |c z| ≤ 1 / 8 := fun z => by
    have hdx_abs : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
    simp only [c, abs_mul, abs_div, hdx_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      abs_of_nonneg (hramp_b z).1]
    linarith [(hramp_b z).2]
  have hiso := iso_tentTiltX (curveTilt y U) q0 q1 c hc_c hc_b
  convert hiso using 1
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x =>
    mk3 (x 0 + c (x 2) * tent (x 1 - q1) * tent (x 0 - q0)) (x 1) (x 2)
  change (⋃ i, edgeSet y (insert v U) i) = Φ '' (⋃ i, edgeSet y U i)
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  by_cases hiv : i = v
  · subst i
    simp only [edgeSet, Finset.mem_insert_self, if_true, if_neg hvU, if_neg hsymm_v_not, ← hw_def]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(1 - t) • yR y v + t • yR y w, ⟨t, ht, rfl⟩, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hdy_eq, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hdy_eq, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
  by_cases hiw : i = w
  · subst i
    have hw_not_ins : w ∉ insert v U := by simp [Finset.mem_insert, hvw.symm, hw_not_U]
    simp only [edgeSet, if_neg hw_not_ins, if_neg hw_not_U, hsymm_w, Finset.mem_insert_self, if_true, if_neg hvU]
    have hwn1 : (y (finRotate m w) 1 : ℝ) = q1 := by
      have : (y (finRotate m w) 1 : ℝ) = (y w 1 : ℝ) := by exact_mod_cast hdy0.symm
      rw [this, hq1w]
    have hwn2 : (y (finRotate m w) 2 : ℝ) = z1 := by simp only [hz1, hw_z.symm]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      set s := (1 + 7 * t) / 8
      have hs : s ∈ Icc (1 / 8 : ℝ) 1 := ⟨by dsimp only [s]; linarith [ht.1], by dsimp only [s]; linarith [ht.2]⟩
      obtain ⟨μ, hμ, hμs⟩ := htent_img s hs
      refine ⟨(1 - μ) • yR y w + μ • yR y (finRotate m w), ⟨μ, hμ, rfl⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 + μ * dx := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0w]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dx : tent (μ * dx) = tent μ := by
        unfold tent; have hda : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dx, c, hramp_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w]
        have hcomb : q0 + μ * dx + dx / 8 * tent μ = q0 + (μ + 1 / 8 * tent μ) * dx := by ring
        rw [hcomb, hμs]; simp only [s, dx, hq0w]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      set s := μ + (1 / 8) * tent μ
      have hs : 1 / 8 ≤ s ∧ s ≤ 1 := htent_mem μ hμ
      refine ⟨(8 * s - 1) / 7, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 + μ * dx := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0w]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dx : tent (μ * dx) = tent μ := by
        unfold tent; have hda : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dx, c, hramp_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, s]
        simp only [dx, hq0w]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
  · have hsymm_ne : (finRotate m).symm i ≠ v := fun h => hiw (by rw [hw_def, ← h, Equiv.apply_symm_apply])
    have heq_set : edgeSet y (insert v U) i = edgeSet y U i := by
      simp only [edgeSet, Finset.mem_insert, hiv, hsymm_ne, false_or]
    rw [heq_set]
    have hfix : ∀ x ∈ edgeSet y U i, Φ x = x := by
      intro x hx
      by_cases hniv : finRotate m i = v
      · have hz0 : x 2 = z0 := hincoming_z i hniv x hx
        apply mk3_ext
        · simp [Φ, mk3_zero, c, hz0, hramp_0]
        · rfl
        · rfl
      · have hzero := haway_edge i hiv hiw hniv x hx
        apply mk3_ext
        · simp only [Φ, mk3_zero]
          have : c (x 2) * tent (x 1 - q1) * tent (x 0 - q0) =
              c (x 2) * (tent (x 0 - q0) * tent (x 1 - q1)) := by ring
          rw [this, hzero, mul_zero, add_zero]
        · rfl
        · rfl
    exact ((Set.image_congr hfix).trans (Set.image_id' _)).symm

private lemma stage1_tilt_step_y {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    {U : Finset (Fin m)} {v : Fin m} (hvU : v ∉ U)
    (w : Fin m) (hw_def : w = finRotate m v) (hvw : v ≠ w)
    (hw_not_U : w ∉ U) (hsymm_v_not : (finRotate m).symm v ∉ U)
    (hsymm_w : (finRotate m).symm w = v)
    (hw_z : y w 2 = y (finRotate m w) 2)
    (z0 z1 q0 q1 : ℝ) (hz0 : z0 = (y v 2 : ℝ)) (hz1 : z1 = (y w 2 : ℝ))
    (hq0 : q0 = (y v 0 : ℝ)) (hq1 : q1 = (y v 1 : ℝ))
    (hq0w : (y w 0 : ℝ) = q0) (hq1w : (y w 1 : ℝ) = q1)
    (ramp : ℝ → ℝ) (hramp_c : Continuous ramp)
    (hramp_0 : ramp z0 = 0) (hramp_1 : ramp z1 = 1)
    (hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1)
    (hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t)
    (haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0)
    (hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0)
    (htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s)
    (htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1)
    (hdx0 : y w 0 = y (finRotate m w) 0)
    (hdy1 : y (finRotate m w) 1 = y w 1 + 1 ∨ y (finRotate m w) 1 = y w 1 - 1) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let dy : ℝ := (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ)
  have hdy_pm : dy = 1 ∨ dy = -1 := by
    rcases hdy1 with h | h
    · left; simp only [dy, h]; push_cast; ring
    · right; simp only [dy, h]; push_cast; ring
  have hdx_eq : (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ) = 0 := by
    have : (y (finRotate m w) 0 : ℝ) = (y w 0 : ℝ) := by exact_mod_cast hdx0.symm
    linarith
  let c : ℝ → ℝ := fun z => (dy / 8) * ramp z
  have hc_c : Continuous c := continuous_const.mul hramp_c
  have hc_b : ∀ z, |c z| ≤ 1 / 8 := fun z => by
    have hdy_abs : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
    simp only [c, abs_mul, abs_div, hdy_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      abs_of_nonneg (hramp_b z).1]
    linarith [(hramp_b z).2]
  have hiso := iso_tentTiltY (curveTilt y U) q0 q1 c hc_c hc_b
  convert hiso using 1
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x =>
    mk3 (x 0) (x 1 + c (x 2) * tent (x 0 - q0) * tent (x 1 - q1)) (x 2)
  change (⋃ i, edgeSet y (insert v U) i) = Φ '' (⋃ i, edgeSet y U i)
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  by_cases hiv : i = v
  · subst i
    simp only [edgeSet, Finset.mem_insert_self, if_true, if_neg hvU, if_neg hsymm_v_not, ← hw_def]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(1 - t) • yR y v + t • yR y w, ⟨t, ht, rfl⟩, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hdx_eq, hq0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hdx_eq, hq0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
  by_cases hiw : i = w
  · subst i
    have hw_not_ins : w ∉ insert v U := by simp [Finset.mem_insert, hvw.symm, hw_not_U]
    simp only [edgeSet, if_neg hw_not_ins, if_neg hw_not_U, hsymm_w, Finset.mem_insert_self, if_true, if_neg hvU]
    have hwn0 : (y (finRotate m w) 0 : ℝ) = q0 := by
      have : (y (finRotate m w) 0 : ℝ) = (y w 0 : ℝ) := by exact_mod_cast hdx0.symm
      rw [this, hq0w]
    have hwn2 : (y (finRotate m w) 2 : ℝ) = z1 := by simp only [hz1, hw_z.symm]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      set s := (1 + 7 * t) / 8
      have hs : s ∈ Icc (1 / 8 : ℝ) 1 := ⟨by dsimp only [s]; linarith [ht.1], by dsimp only [s]; linarith [ht.2]⟩
      obtain ⟨μ, hμ, hμs⟩ := htent_img s hs
      refine ⟨(1 - μ) • yR y w + μ • yR y (finRotate m w), ⟨μ, hμ, rfl⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 + μ * dy := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1w]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dy : tent (μ * dy) = tent μ := by
        unfold tent; have hda : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dy, c, hramp_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w]
        have hcomb : q1 + μ * dy + dy / 8 * tent μ = q1 + (μ + 1 / 8 * tent μ) * dy := by ring
        rw [hcomb, hμs]; simp only [s, dy, hq1w]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      set s := μ + (1 / 8) * tent μ
      have hs : 1 / 8 ≤ s ∧ s ≤ 1 := htent_mem μ hμ
      refine ⟨(8 * s - 1) / 7, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 + μ * dy := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1w]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dy : tent (μ * dy) = tent μ := by
        unfold tent; have hda : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dy, c, hramp_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, s]
        simp only [dy, hq1w]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
  · have hsymm_ne : (finRotate m).symm i ≠ v := fun h => hiw (by rw [hw_def, ← h, Equiv.apply_symm_apply])
    have heq_set : edgeSet y (insert v U) i = edgeSet y U i := by
      simp only [edgeSet, Finset.mem_insert, hiv, hsymm_ne, false_or]
    rw [heq_set]
    have hfix : ∀ x ∈ edgeSet y U i, Φ x = x := by
      intro x hx
      by_cases hniv : finRotate m i = v
      · have hz0 : x 2 = z0 := hincoming_z i hniv x hx
        apply mk3_ext
        · rfl
        · simp [Φ, mk3_one, c, hz0, hramp_0]
        · rfl
      · have hzero := haway_edge i hiv hiw hniv x hx
        apply mk3_ext
        · rfl
        · simp only [Φ, mk3_one]
          have : c (x 2) * tent (x 0 - q0) * tent (x 1 - q1) =
              c (x 2) * (tent (x 0 - q0) * tent (x 1 - q1)) := by ring
          rw [this, hzero, mul_zero, add_zero]
        · rfl
    exact ((Set.image_congr hfix).trans (Set.image_id' _)).symm

private lemma stage1_tilt_step {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    (hadj_dec : ∀ i : Fin m,
      (y i 2 = y (finRotate m i) 2 ∧
        |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 ∧
        (y i 0, y i 1) ≠ (y (finRotate m i) 0, y (finRotate m i) 1)) ∨
      ((y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1) ∧
        |y i 2 - y (finRotate m i) 2| = 1))
    (hvert_props : ∀ v : Fin m, (y v 0, y v 1) = (y (finRotate m v) 0, y (finRotate m v) 1) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, (y k 0, y k 1) = (y v 0, y v 1) → k = v ∨ k = finRotate m v) ∧
      (y (finRotate m v) 0, y (finRotate m v) 1) ≠
        (y (finRotate m (finRotate m v)) 0, y (finRotate m (finRotate m v)) 1) ∧
      (y ⟨v.val - 1, by omega⟩ 0, y ⟨v.val - 1, by omega⟩ 1) ≠ (y v 0, y v 1))
    {U : Finset (Fin m)} {v : Fin m}
    (hUsub : U ⊆ Finset.univ.filter fun i =>
      (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))
    (hvV : v ∈ Finset.univ.filter fun i =>
      (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))
    (hvU : v ∉ U) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let p : Fin m → ℤ × ℤ := fun i => (y i 0, y i 1)
  let V_all : Finset (Fin m) := Finset.univ.filter fun i => p i = p (finRotate m i)
  have hcyc := OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next (m := m)
  have hv_eq : p v = p (finRotate m v) := (Finset.mem_filter.mp hvV).2
  obtain ⟨hv0, hvm, hnv, hv_only, hw_horiz, hpred_horiz⟩ := hvert_props v hv_eq
  set w := finRotate m v
  have hvw : v ≠ w := fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega
  have hv_z : |y v 2 - y w 2| = 1 := by
    rcases hadj_dec v with ⟨_, _, hne⟩ | ⟨_, hz⟩
    · exact (hne hv_eq).elim
    · exact hz
  have hw_dec : y w 2 = y (finRotate m w) 2 ∧ |y w 0 - y (finRotate m w) 0| + |y w 1 - y (finRotate m w) 1| = 1 := by
    rcases hadj_dec w with ⟨hz, h01, _⟩ | ⟨heq, _⟩
    · exact ⟨hz, h01⟩
    · exact (hw_horiz heq).elim
  let z0 : ℝ := (y v 2 : ℝ)
  let z1 : ℝ := (y w 2 : ℝ)
  have hz_diff_sq : (z1 - z0) * (z1 - z0) = 1 := by
    have : y w 2 - y v 2 = 1 ∨ y w 2 - y v 2 = -1 := by
      rcases abs_cases (y v 2 - y w 2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    rcases this with h | h <;>
      · have hr : z1 - z0 = ((y w 2 - y v 2 : ℤ) : ℝ) := by simp only [z0, z1]; push_cast; ring
        rw [hr, h]; norm_num
  let q0 : ℝ := (y v 0 : ℝ)
  let q1 : ℝ := (y v 1 : ℝ)
  have hq0w : (y w 0 : ℝ) = q0 := by
    have h0 : y w 0 = y v 0 := (congrArg Prod.fst hv_eq).symm
    simp only [q0, h0]
  have hq1w : (y w 1 : ℝ) = q1 := by
    have h1 : y w 1 = y v 1 := (congrArg Prod.snd hv_eq).symm
    simp only [q1, h1]
  let ramp : ℝ → ℝ := fun z => min 1 (max 0 ((z1 - z0) * (z - z0)))
  have hramp_c : Continuous ramp :=
    continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))
  have hramp_0 : ramp z0 = 0 := by simp [ramp]
  have hramp_1 : ramp z1 = 1 := by simp [ramp, hz_diff_sq]
  have hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1 := fun z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t := fun t ht => by
    have harg : (z1 - z0) * ((1 - t) * z0 + t * z1 - z0) = t := by
      have : (z1 - z0) * ((1 - t) * z0 + t * z1 - z0) = t * ((z1 - z0) * (z1 - z0)) := by ring
      rw [this, hz_diff_sq, mul_one]
    simp only [ramp, harg, max_eq_right ht.1, min_eq_right ht.2]
  have haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0 := by
    intro i hiv hiw hniv x hx
    have hpi : p i ≠ p v := fun h => by
      rcases hv_only i h with rfl | rfl
      · exact hiv rfl
      · exact hiw rfl
    have hpni : p (finRotate m i) ≠ p v := fun h => by
      rcases hv_only (finRotate m i) h with h' | h'
      · exact hniv h'
      · exact hiv ((finRotate m).injective h')
    by_cases hiU : i ∈ U
    · have hiV : i ∈ V_all := hUsub hiU
      have hi_eq : p i = p (finRotate m i) := (Finset.mem_filter.mp hiV).2
      obtain ⟨_, _, _, _, hni_horiz, _⟩ := hvert_props i hi_eq
      have hni_step : |y (finRotate m i) 0 - y (finRotate m (finRotate m i)) 0| + |y (finRotate m i) 1 - y (finRotate m (finRotate m i)) 1| = 1 := by
        rcases hadj_dec (finRotate m i) with ⟨_, h01, _⟩ | ⟨heq, _⟩
        · exact h01
        · exact (hni_horiz heq).elim
      simp only [edgeSet, if_pos hiU, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, ht, rfl⟩
      have hx0 : ((1 - t) • yR y i + t • mk3 ((y i 0 : ℝ) + ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) / 8)
          ((y i 1 : ℝ) + ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) / 8) (y (finRotate m i) 2 : ℝ)) 0 =
          (y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero]; ring
      have hx1 : ((1 - t) • yR y i + t • mk3 ((y i 0 : ℝ) + ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) / 8)
          ((y i 1 : ℝ) + ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) / 8) (y (finRotate m i) 2 : ℝ)) 1 =
          (y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one]; ring
      rw [hx0, hx1]
      have hstep_b0 : |(y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)| ≤ 1 := by
        have : |y (finRotate m (finRotate m i)) 0 - y (finRotate m i) 0| ≤ 1 := by
          rw [abs_sub_comm]; linarith [abs_nonneg (y (finRotate m i) 1 - y (finRotate m (finRotate m i)) 1)]
        rw [show (y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ) = ((y (finRotate m (finRotate m i)) 0 - y (finRotate m i) 0 : ℤ) : ℝ) by push_cast; ring]
        exact_mod_cast this
      have hstep_b1 : |(y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)| ≤ 1 := by
        have : |y (finRotate m (finRotate m i)) 1 - y (finRotate m i) 1| ≤ 1 := by
          rw [abs_sub_comm]; linarith [abs_nonneg (y (finRotate m i) 0 - y (finRotate m (finRotate m i)) 0)]
        rw [show (y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ) = ((y (finRotate m (finRotate m i)) 1 - y (finRotate m i) 1 : ℤ) : ℝ) by push_cast; ring]
        exact_mod_cast this
      by_cases hc0 : y i 0 = y v 0
      · have hc1 : y i 1 ≠ y v 1 := fun h => hpi (Prod.ext hc0 h)
        have hge : (1 : ℤ) ≤ |y i 1 - y v 1| := by
          rcases abs_cases (y i 1 - y v 1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have hger : (1 : ℝ) ≤ |(y i 1 : ℝ) - q1| := by
          simp only [q1]; rw [show (y i 1 : ℝ) - (y v 1 : ℝ) = ((y i 1 - y v 1 : ℤ) : ℝ) by push_cast; ring]
          exact_mod_cast hge
        have hsmall : |(t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
          nlinarith [ht.2, abs_nonneg ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))]
        have htri : 1 / 4 ≤ |(y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) - q1| := by
          have h1' := abs_sub_abs_le_abs_sub ((y i 1 : ℝ) - q1)
            (-((t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))))
          rw [abs_neg, sub_neg_eq_add] at h1'
          have : (y i 1 : ℝ) - q1 + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) =
              (y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) - q1 := by ring
          rw [this] at h1'; linarith
        rw [tent_eq_zero_of_abs_ge htri, mul_zero]
      · have hge : (1 : ℤ) ≤ |y i 0 - y v 0| := by
          rcases abs_cases (y i 0 - y v 0) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have hger : (1 : ℝ) ≤ |(y i 0 : ℝ) - q0| := by
          simp only [q0]; rw [show (y i 0 : ℝ) - (y v 0 : ℝ) = ((y i 0 - y v 0 : ℤ) : ℝ) by push_cast; ring]
          exact_mod_cast hge
        have hsmall : |(t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
          nlinarith [ht.2, abs_nonneg ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))]
        have htri : 1 / 4 ≤ |(y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) - q0| := by
          have h1' := abs_sub_abs_le_abs_sub ((y i 0 : ℝ) - q0)
            (-((t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))))
          rw [abs_neg, sub_neg_eq_add] at h1'
          have : (y i 0 : ℝ) - q0 + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) =
              (y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) - q0 := by ring
          rw [this] at h1'; linarith
        rw [tent_eq_zero_of_abs_ge htri, zero_mul]
    · rcases hadj_dec i with ⟨_, h01, _⟩ | ⟨heq, _⟩
      · have hseg : ∃ s ∈ Icc (0 : ℝ) 1, (x 0, x 1) = interp2 (p i) (p (finRotate m i)) s := by
          by_cases hpre : (finRotate m).symm i ∈ U
          · simp only [edgeSet, if_neg hiU, if_pos hpre, segment_eq_image, Set.mem_image] at hx
            rcases hx with ⟨t, ht, rfl⟩
            refine ⟨(1 + 7 * t) / 8, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
            ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, mk3_one, interp2, p] <;> ring
          · simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
            rcases hx with ⟨t, ht, rfl⟩
            refine ⟨t, ht, ?_⟩
            ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, interp2, p]
        rcases hseg with ⟨s, hs, hxy⟩
        have hx0 : x 0 = (interp2 (p i) (p (finRotate m i)) s).1 := congrArg Prod.fst hxy
        have hx1 : x 1 = (interp2 (p i) (p (finRotate m i)) s).2 := congrArg Prod.snd hxy
        rw [hx0, hx1]
        exact seg_away_from_int h01 hpi hpni hs
      · have hpre : (finRotate m).symm i ∉ U := fun hmem => by
          have hpeq := (Finset.mem_filter.mp (hUsub hmem)).2
          have hprev_v := (hvert_props _ hpeq).2.2.2.2.1
          simp only [Equiv.apply_symm_apply] at hprev_v
          exact hprev_v heq
        simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
        rcases hx with ⟨t, _, rfl⟩
        have hx0 : ((1 - t) • yR y i + t • yR y (finRotate m i)) 0 = (y i 0 : ℝ) := by
          have h0 : (y (finRotate m i) 0 : ℝ) = (y i 0 : ℝ) := by exact_mod_cast (congrArg Prod.fst heq).symm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, h0]; ring
        have hx1 : ((1 - t) • yR y i + t • yR y (finRotate m i)) 1 = (y i 1 : ℝ) := by
          have h1' : (y (finRotate m i) 1 : ℝ) = (y i 1 : ℝ) := by exact_mod_cast (congrArg Prod.snd heq).symm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, h1']; ring
        rw [hx0, hx1]; exact int_away_from_int hpi
  have hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0 := by
    intro i hniv x hx
    have hi_horiz : p i ≠ p (finRotate m i) := by
      rw [hniv]
      have hiv_eq : i = ⟨v.val - 1, by omega⟩ := by
        apply Fin.ext; dsimp only
        rcases hcyc i with h | ⟨h, _⟩ <;> (rw [hniv] at h; omega)
      rw [hiv_eq]; exact hpred_horiz
    have hiU : i ∉ U := fun h => hi_horiz (Finset.mem_filter.mp (hUsub h)).2
    have hiz : y i 2 = y v 2 := by
      rcases hadj_dec i with ⟨hz, _, _⟩ | ⟨heq, _⟩
      · rwa [hniv] at hz
      · exact (hi_horiz heq).elim
    by_cases hpre : (finRotate m).symm i ∈ U
    · simp only [edgeSet, if_neg hiU, if_pos hpre, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_two, yR, hniv, hiz, z0]; ring
    · simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hniv, hiz, z0]; ring
  have hsymm_v_not : (finRotate m).symm v ∉ U := fun h => by
    have hpeq := (Finset.mem_filter.mp (hUsub h)).2
    have hnh := (hvert_props _ hpeq).2.2.2.2.1
    simp only [Equiv.apply_symm_apply] at hnh; exact hnh hv_eq
  have hw_not_U : w ∉ U := fun h => hw_horiz (Finset.mem_filter.mp (hUsub h)).2
  have hsymm_w : (finRotate m).symm w = v := Equiv.symm_apply_apply (finRotate m) v
  have htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s := by
    intro s hs
    rcases le_or_gt s (1 / 4) with hle | hgt
    · refine ⟨2 * s - 1 / 4, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
      unfold tent; rw [abs_of_nonneg (by linarith [hs.1]), max_eq_right (by linarith)]; ring
    · refine ⟨s, ⟨by linarith, hs.2⟩, ?_⟩
      rw [tent_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  have htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1 := by
    intro μ hμ; unfold tent; rw [abs_of_nonneg hμ.1]
    rcases le_or_gt μ (1 / 4) with hle | hgt
    · rw [max_eq_right (by linarith)]; constructor <;> linarith [hμ.1]
    · rw [max_eq_left (by linarith)]; constructor <;> linarith [hμ.2]
  rcases unit_step_cases (a := p w) (b := p (finRotate m w)) hw_dec.2 with ⟨hdy0, hdx1⟩ | ⟨hdx0, hdy1⟩
  · exact stage1_tilt_step_x y hvU w rfl hvw hw_not_U hsymm_v_not hsymm_w hw_dec.1
      z0 z1 q0 q1 rfl rfl rfl rfl hq0w hq1w ramp hramp_c hramp_0 hramp_1 hramp_b hramp_lin
      haway_edge hincoming_z htent_img htent_mem hdy0 hdx1
  · exact stage1_tilt_step_y y hvU w rfl hvw hw_not_U hsymm_v_not hsymm_w hw_dec.1
      z0 z1 q0 q1 rfl rfl rfl rfl hq0w hq1w ramp hramp_c hramp_0 hramp_1 hramp_b hramp_lin
      haway_edge hincoming_z htent_img htent_mem hdx0 hdy1

private lemma stage1_tilt_all {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    (hadj_dec : ∀ i : Fin m,
      (y i 2 = y (finRotate m i) 2 ∧
        |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 ∧
        (y i 0, y i 1) ≠ (y (finRotate m i) 0, y (finRotate m i) 1)) ∨
      ((y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1) ∧
        |y i 2 - y (finRotate m i) 2| = 1))
    (hvert_props : ∀ v : Fin m, (y v 0, y v 1) = (y (finRotate m v) 0, y (finRotate m v) 1) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, (y k 0, y k 1) = (y v 0, y v 1) → k = v ∨ k = finRotate m v) ∧
      (y (finRotate m v) 0, y (finRotate m v) 1) ≠
        (y (finRotate m (finRotate m v)) 0, y (finRotate m (finRotate m v)) 1) ∧
      (y ⟨v.val - 1, by omega⟩ 0, y ⟨v.val - 1, by omega⟩ 1) ≠ (y v 0, y v 1)) :
    AmbientIsotopic (curve y)
      (curveTilt y (Finset.univ.filter fun i =>
        (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))) := by
  let V_all : Finset (Fin m) := Finset.univ.filter fun i =>
    (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1)
  have hcurveTilt_empty : curveTilt y ∅ = curve y := by
    ext x
    simp only [curveTilt, edgeSet, curve, Set.mem_iUnion, Finset.notMem_empty, if_false]
    rfl
  have hrec : ∀ U : Finset (Fin m), U ⊆ V_all → AmbientIsotopic (curve y) (curveTilt y U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; rw [hcurveTilt_empty]; exact ambient_refl _
    | @insert v U hvU ih =>
      intro hsub
      have hvV : v ∈ V_all := hsub (Finset.mem_insert_self v U)
      have hUsub : U ⊆ V_all := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      exact ambient_trans (ih hUsub) (stage1_tilt_step y hadj_dec hvert_props hUsub hvV hvU)
  exact hrec V_all Subset.rfl

/-- General crossing-order-preserving height matching over a simple-edged planar lattice walk. -/
private lemma stage2_match_heights {L : ℕ} (hL_pos : 0 < L) (q : Fin L → ℤ × ℤ)
    (hq_step : ∀ k : Fin L,
      |(q k).1 - (q (finRotate L k)).1| + |(q k).2 - (q (finRotate L k)).2| = 1)
    (hq_unique : ∀ a b : Fin L,
      ((q a = q b ∧ q (finRotate L a) = q (finRotate L b)) ∨
       (q a = q (finRotate L b) ∧ q (finRotate L a) = q b)) → a = b)
    (hq_double : ∀ a b : Fin L, a.val < b.val → q a = q b →
      ∀ k : Fin L, q k = q a → k = a ∨ k = b)
    (hq0_uniq : ∀ j : Fin L, q j = q ⟨0, hL_pos⟩ → j.val = 0)
    (piFn : ℝ → ℝ × ℝ) (hpi_cont : Continuous piFn)
    (hpi_seg : ∀ (k : ℕ) (hk : k < L) (s : ℝ), s ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      piFn s = interp2 (q ⟨k, hk⟩) (q (finRotate L ⟨k, hk⟩)) (s - (k : ℝ)))
    (hpi_nat : ∀ k : Fin L, piFn (k.val : ℝ) = toR2 (q k))
    (hpi_L : piFn (L : ℝ) = toR2 (q ⟨0, hL_pos⟩))
    (zA zB : ℝ → ℝ)
    (hzA_c : ContinuousOn zA (Icc 0 (L : ℝ))) (hzB_c : ContinuousOn zB (Icc 0 (L : ℝ)))
    (hzA_0L : zA 0 = zA (L : ℝ)) (hzB_0L : zB 0 = zB (L : ℝ))
    (horder : ∀ a b : Fin L, a.val < b.val → q a = q b →
      (zA (a.val : ℝ) < zA (b.val : ℝ) ∧ zB (a.val : ℝ) < zB (b.val : ℝ)) ∨
      (zA (b.val : ℝ) < zA (a.val : ℝ) ∧ zB (b.val : ℝ) < zB (a.val : ℝ))) :
    AmbientIsotopic
      ((fun s => mk3 (piFn s).1 (piFn s).2 (zA s)) '' Icc 0 (L : ℝ))
      ((fun s => mk3 (piFn s).1 (piFn s).2 (zB s)) '' Icc 0 (L : ℝ)) := by
  let ΓA : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (zA s)) '' Icc 0 (L : ℝ)
  let Cross : Finset (Fin L × Fin L) := Finset.univ.filter fun e => e.1.val < e.2.val ∧ q e.1 = q e.2
  have hrec : ∀ U : Finset (Fin L × Fin L), U ⊆ Cross →
      ∃ zU : ℝ → ℝ, ContinuousOn zU (Icc 0 (L : ℝ)) ∧
        AmbientIsotopic ΓA ((fun s => mk3 (piFn s).1 (piFn s).2 (zU s)) '' Icc 0 (L : ℝ)) ∧
        zU 0 = zU (L : ℝ) ∧
        (∀ e ∈ U, zU (e.1.val : ℝ) = zB (e.1.val : ℝ) ∧ zU (e.2.val : ℝ) = zB (e.2.val : ℝ)) ∧
        (∀ e ∈ Cross \ U, zU (e.1.val : ℝ) = zA (e.1.val : ℝ) ∧
          zU (e.2.val : ℝ) = zA (e.2.val : ℝ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨zA, hzA_c, ambient_refl _, hzA_0L, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ => ⟨rfl, rfl⟩⟩
    | @insert e U heU ih =>
      intro hsub
      have heC : e ∈ Cross := hsub (Finset.mem_insert_self e U)
      have hUsub : U ⊆ Cross := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨zU, hzU_c, hisoU, h0L, hdone, htodo⟩ := ih hUsub
      obtain ⟨hlt, hqe⟩ := (Finset.mem_filter.mp heC).2
      have hall_e := hq_double e.1 e.2 hlt hqe
      have hcur := htodo e (Finset.mem_sdiff.mpr ⟨heC, heU⟩)
      -- Choose ordered endpoints `(z_lo < z_hi)` and `(w_lo < w_hi)` matching `zA` and `zB`
      have hstep_aux : ∀ (z_lo z_hi w_lo w_hi : ℝ), z_lo < z_hi → w_lo < w_hi →
          ((zA (e.1.val : ℝ) = z_lo ∧ zA (e.2.val : ℝ) = z_hi ∧
            zB (e.1.val : ℝ) = w_lo ∧ zB (e.2.val : ℝ) = w_hi) ∨
           (zA (e.2.val : ℝ) = z_lo ∧ zA (e.1.val : ℝ) = z_hi ∧
            zB (e.2.val : ℝ) = w_lo ∧ zB (e.1.val : ℝ) = w_hi)) →
          ∃ zU' : ℝ → ℝ, ContinuousOn zU' (Icc 0 (L : ℝ)) ∧
            AmbientIsotopic ΓA ((fun s => mk3 (piFn s).1 (piFn s).2 (zU' s)) '' Icc 0 (L : ℝ)) ∧
            zU' 0 = zU' (L : ℝ) ∧
            (∀ e' ∈ insert e U, zU' (e'.1.val : ℝ) = zB (e'.1.val : ℝ) ∧
              zU' (e'.2.val : ℝ) = zB (e'.2.val : ℝ)) ∧
            (∀ e' ∈ Cross \ insert e U, zU' (e'.1.val : ℝ) = zA (e'.1.val : ℝ) ∧
              zU' (e'.2.val : ℝ) = zA (e'.2.val : ℝ)) := by
        intro z_lo z_hi w_lo w_hi hz_lt hw_lt hmatch
        let q0 : ℝ := ((q e.1).1 : ℝ)
        let q1 : ℝ := ((q e.1).2 : ℝ)
        let ΓU := (fun s => mk3 (piFn s).1 (piFn s).2 (zU s)) '' Icc 0 (L : ℝ)
        have hstep := iso_crossAffine ΓU q0 q1 z_lo z_hi w_lo w_hi hz_lt hw_lt
        let kslope := (w_hi - w_lo) / (z_hi - z_lo)
        let φ : (Fin 3 → ℝ) → ℝ := fun x => tent (x 0 - q0) * tent (x 1 - q1)
        let ψ : ℝ → ℝ := fun z => w_lo + kslope * (z - z_lo)
        let zU' : ℝ → ℝ := fun s =>
          let x := mk3 (piFn s).1 (piFn s).2 (zU s)
          (1 - φ x) * zU s + φ x * ψ (zU s)
        have hφ_pi : ContinuousOn (fun s => φ (mk3 (piFn s).1 (piFn s).2 (zU s))) (Icc 0 (L : ℝ)) :=
          ((continuous_tent.comp ((continuous_fst.comp hpi_cont).sub continuous_const)).mul
            (continuous_tent.comp ((continuous_snd.comp hpi_cont).sub continuous_const))).continuousOn
        have hψ_c : Continuous ψ :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        have hzU'_c : ContinuousOn zU' (Icc 0 (L : ℝ)) :=
          ((continuousOn_const.sub hφ_pi).mul hzU_c).add (hφ_pi.mul (hψ_c.comp_continuousOn hzU_c))
        have himg_eq : ((fun x => mk3 (x 0) (x 1) ((1 - φ x) * x 2 + φ x * ψ (x 2))) '' ΓU) =
            (fun s => mk3 (piFn s).1 (piFn s).2 (zU' s)) '' Icc 0 (L : ℝ) := by
          ext x; simp only [ΓU, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
            exact ⟨s, hs, by simp [zU', mk3_zero, mk3_one, mk3_two]⟩
          · rintro ⟨s, hs, rfl⟩
            exact ⟨mk3 (piFn s).1 (piFn s).2 (zU s), ⟨s, hs, rfl⟩, by simp [zU', mk3_zero, mk3_one, mk3_two]⟩
        have hφ_at_e : φ (mk3 (piFn (e.1.val : ℝ)).1 (piFn (e.1.val : ℝ)).2 (zU (e.1.val : ℝ))) = 1 ∧
            φ (mk3 (piFn (e.2.val : ℝ)).1 (piFn (e.2.val : ℝ)).2 (zU (e.2.val : ℝ))) = 1 := by
          simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe, toR2, q0, q1, sub_self, tent_zero, mul_one,
            and_self]
        have hφ_other : ∀ e' ∈ Cross, e' ≠ e → q e'.1 ≠ q e.1 := by
          intro e' he' hne hsame
          obtain ⟨hlt', hqe'⟩ := (Finset.mem_filter.mp he').2
          rcases hall_e e'.1 hsame with h1' | h1' <;>
          rcases hall_e e'.2 (hqe'.symm.trans hsame) with h2' | h2'
          · rw [h1', h2'] at hlt'; omega
          · exact hne (Prod.ext h1' h2')
          · rw [h1', h2'] at hlt'; omega
          · rw [h1', h2'] at hlt'; omega
        have hψ_lo : ψ z_lo = w_lo := by simp [ψ]
        have hψ_hi : ψ z_hi = w_hi := by
          simp only [ψ, kslope]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz_lt.ne')]; ring
        refine ⟨zU', hzU'_c, ambient_trans hisoU (himg_eq ▸ hstep), ?_, ?_, ?_⟩
        · have hpi0 : piFn 0 = toR2 (q ⟨0, hL_pos⟩) := by simpa using hpi_nat ⟨0, hL_pos⟩
          simp only [zU', hpi0, hpi_L, h0L]
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'U
          · rcases hmatch with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · constructor <;> dsimp only [zU']
              · rw [hφ_at_e.1, hcur.1, h1, hψ_lo, h3]; ring
              · rw [hφ_at_e.2, hcur.2, h2, hψ_hi, h4]; ring
            · constructor <;> dsimp only [zU']
              · rw [hφ_at_e.1, hcur.1, h2, hψ_hi, h4]; ring
              · rw [hφ_at_e.2, hcur.2, h1, hψ_lo, h3]; ring
          · have hne : e' ≠ e := fun h => heU (h ▸ he'U)
            have hqne := hφ_other e' (hUsub he'U) hne
            have hqe' := (Finset.mem_filter.mp (hUsub he'U)).2.2
            have hφ0 : φ (mk3 (piFn (e'.1.val : ℝ)).1 (piFn (e'.1.val : ℝ)).2 (zU (e'.1.val : ℝ))) = 0 := by
              simp only [φ, mk3_zero, mk3_one, hpi_nat, toR2, q0, q1]; exact int_away_from_int hqne
            have hφ0' : φ (mk3 (piFn (e'.2.val : ℝ)).1 (piFn (e'.2.val : ℝ)).2 (zU (e'.2.val : ℝ))) = 0 := by
              simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe', toR2, q0, q1]; exact int_away_from_int hqne
            have hd := hdone e' he'U
            constructor <;> dsimp only [zU']
            · rw [hφ0, hd.1]; ring
            · rw [hφ0', hd.2]; ring
        · intro e' he'
          obtain ⟨he'C, he'not⟩ := Finset.mem_sdiff.mp he'
          have hne : e' ≠ e := fun h => he'not (Finset.mem_insert.mpr (.inl h))
          have hnotU : e' ∉ U := fun h => he'not (Finset.mem_insert.mpr (.inr h))
          have hqne := hφ_other e' he'C hne
          have hqe' := (Finset.mem_filter.mp he'C).2.2
          have hφ0 : φ (mk3 (piFn (e'.1.val : ℝ)).1 (piFn (e'.1.val : ℝ)).2 (zU (e'.1.val : ℝ))) = 0 := by
            simp only [φ, mk3_zero, mk3_one, hpi_nat, toR2, q0, q1]; exact int_away_from_int hqne
          have hφ0' : φ (mk3 (piFn (e'.2.val : ℝ)).1 (piFn (e'.2.val : ℝ)).2 (zU (e'.2.val : ℝ))) = 0 := by
            simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe', toR2, q0, q1]; exact int_away_from_int hqne
          have ht' := htodo e' (Finset.mem_sdiff.mpr ⟨he'C, hnotU⟩)
          constructor <;> dsimp only [zU']
          · rw [hφ0, ht'.1]; ring
          · rw [hφ0', ht'.2]; ring
      rcases horder e.1 e.2 hlt hqe with ⟨hz_lt, hw_lt⟩ | ⟨hz_lt, hw_lt⟩
      · exact hstep_aux _ _ _ _ hz_lt hw_lt (.inl ⟨rfl, rfl, rfl, rfl⟩)
      · exact hstep_aux _ _ _ _ hz_lt hw_lt (.inr ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨zMid, hzMid_c, hiso1, hzMid_0L, hcross, _⟩ := hrec Cross Subset.rfl
  let δ : ℝ → ℝ := fun s => zB s - zMid s
  have hδ_c : ContinuousOn δ (Icc 0 (L : ℝ)) := hzB_c.sub hzMid_c
  have hδ_well : ∀ s₁ ∈ Icc (0 : ℝ) (L : ℝ), ∀ s₂ ∈ Icc (0 : ℝ) (L : ℝ),
      piFn s₁ = piFn s₂ → δ s₁ = δ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hpeq
    have hex : ∀ s ∈ Icc (0 : ℝ) (L : ℝ), ∃ k : Fin L, s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨⟨L - 1, by omega⟩, ?_, ?_⟩ <;>
          · push_cast [show 1 ≤ L by omega]; linarith
      · exact ⟨⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hlt⟩, Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
    obtain ⟨k₁, hk₁⟩ := hex s₁ hs₁
    obtain ⟨k₂, hk₂⟩ := hex s₂ hs₂
    rw [hpi_seg k₁.val k₁.isLt s₁ hk₁, hpi_seg k₂.val k₂.isLt s₂ hk₂] at hpeq
    by_cases hk : k₁ = k₂
    · subst hk
      have hne_end : q k₁ ≠ q (finRotate L k₁) := fun h => by
        have hst := hq_step k₁
        rw [h, sub_self, sub_self, abs_zero, add_zero] at hst; omega
      have hs_eq : s₁ = s₂ := by
        have h0 := congrArg Prod.fst hpeq
        have h1' := congrArg Prod.snd hpeq
        simp only [interp2] at h0 h1'
        by_cases hx : (q k₁).1 = (q (finRotate L k₁)).1
        · have hy' : (q k₁).2 ≠ (q (finRotate L k₁)).2 := fun hy' => hne_end (Prod.ext hx hy')
          have hd : ((q (finRotate L k₁)).2 : ℝ) - ((q k₁).2 : ℝ) ≠ 0 := by
            intro h; apply hy'; exact_mod_cast (sub_eq_zero.mp h).symm
          have hmul : (s₁ - s₂) * (((q (finRotate L k₁)).2 : ℝ) - ((q k₁).2 : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h
          · linarith
          · exact (hd h).elim
        · have hd : ((q (finRotate L k₁)).1 : ℝ) - ((q k₁).1 : ℝ) ≠ 0 := by
            intro h; apply hx; exact_mod_cast (sub_eq_zero.mp h).symm
          have hmul : (s₁ - s₂) * (((q (finRotate L k₁)).1 : ℝ) - ((q k₁).1 : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h
          · linarith
          · exact (hd h).elim
      rw [hs_eq]
    · have hne_seg : ¬ ((q k₁ = q k₂ ∧ q (finRotate L k₁) = q (finRotate L k₂)) ∨
          (q k₁ = q (finRotate L k₂) ∧ q (finRotate L k₁) = q k₂)) := fun h => hk (hq_unique k₁ k₂ h)
      obtain ⟨ht₁, ht₂⟩ := unit_seg_disjoint (hq_step k₁) (hq_step k₂) hne_seg
        ⟨by linarith [hk₁.1], by linarith [hk₁.2]⟩ ⟨by linarith [hk₂.1], by linarith [hk₂.2]⟩ hpeq
      have hisInt : ∀ (k : Fin L) (s : ℝ), (s - (k.val : ℝ) = 0 ∨ s - (k.val : ℝ) = 1) →
          ∃ n : ℕ, n ≤ L ∧ s = (n : ℝ) ∧
            ((hn : n < L) → piFn s = toR2 (q ⟨n, hn⟩)) ∧
            (n = L → piFn s = toR2 (q ⟨0, hL_pos⟩)) := by
        intro k s h01
        rcases h01 with h0 | h1'
        · refine ⟨k.val, k.isLt.le, by linarith, fun _ => by rw [show s = (k.val : ℝ) by linarith]; exact hpi_nat k,
            fun h => by omega⟩
        · refine ⟨k.val + 1, k.isLt, by push_cast; linarith, fun hlt => ?_, fun heq => ?_⟩
          · rw [show s = ((k.val + 1 : ℕ) : ℝ) by push_cast; linarith]; exact hpi_nat ⟨k.val + 1, hlt⟩
          · rw [show s = (L : ℝ) by rw [← heq]; push_cast; linarith]; exact hpi_L
      obtain ⟨n₁, hn₁le, rfl, hpi₁_lt, hpi₁_L⟩ := hisInt k₁ s₁ ht₁
      obtain ⟨n₂, hn₂le, rfl, hpi₂_lt, hpi₂_L⟩ := hisInt k₂ s₂ ht₂
      have hpeq' : piFn (n₁ : ℝ) = piFn (n₂ : ℝ) := by
        rw [hpi_seg k₁.val k₁.isLt _ hk₁, hpi_seg k₂.val k₂.isLt _ hk₂]; exact hpeq
      have htoR2_inj : Function.Injective toR2 := fun a b h => by
        have h1' : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
        have h2' : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
        exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')
      have hδ0L : δ 0 = δ (L : ℝ) := by simp only [δ, hzB_0L, hzMid_0L]
      by_cases h1L : n₁ = L
      · subst n₁
        by_cases h2L : n₂ = L
        · subst n₂; rfl
        · have h2lt : n₂ < L := by omega
          have hn20 : n₂ = 0 := hq0_uniq ⟨n₂, h2lt⟩ (htoR2_inj ((hpi₁_L rfl).symm.trans (hpeq'.trans (hpi₂_lt h2lt)))).symm
          subst n₂; simpa using hδ0L.symm
      by_cases h2L : n₂ = L
      · subst n₂
        have h1lt : n₁ < L := by omega
        have hn10 : n₁ = 0 := hq0_uniq ⟨n₁, h1lt⟩ (htoR2_inj ((hpi₁_lt h1lt).symm.trans (hpeq'.trans (hpi₂_L rfl))))
        subst n₁; simpa using hδ0L
      · have h1lt : n₁ < L := by omega
        have h2lt : n₂ < L := by omega
        have hq12 := htoR2_inj ((hpi₁_lt h1lt).symm.trans (hpeq'.trans (hpi₂_lt h2lt)))
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · have hc := hcross (⟨n₁, h1lt⟩, ⟨n₂, h2lt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hq12⟩)
          simp only [δ, hc.1, hc.2, sub_self]
        · rfl
        · have hc := hcross (⟨n₂, h2lt⟩, ⟨n₁, h1lt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hq12.symm⟩)
          simp only [δ, hc.1, hc.2, sub_self]
  let pi2 : ℝ → Fin 2 → ℝ := fun s => ![(piFn s).1, (piFn s).2]
  have hpi2_c : Continuous pi2 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst.comp hpi_cont
    · exact continuous_snd.comp hpi_cont
  let K : Set (Fin 2 → ℝ) := pi2 '' Icc 0 (L : ℝ)
  have hK_closed : IsClosed K := (isCompact_Icc.image hpi2_c).isClosed
  let fK : K → ℝ := fun x => δ (Classical.choose x.2)
  have hfK_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) (L : ℝ)), fK ⟨pi2 s, ⟨s, hs, rfl⟩⟩ = δ s := by
    intro s hs
    have hch := Classical.choose_spec (show pi2 s ∈ K from ⟨s, hs, rfl⟩)
    exact hδ_well _ hch.1 _ hs (Prod.ext (congrFun hch.2 0) (congrFun hch.2 1))
  have hfK_c : Continuous fK := by
    let g : Icc (0 : ℝ) (L : ℝ) → K := fun s => ⟨pi2 s.1, ⟨s.1, s.2, rfl⟩⟩
    have hg_c : Continuous g := (hpi2_c.comp continuous_subtype_val).subtype_mk _
    have hg_surj : Function.Surjective g := fun x => by
      rcases x.2 with ⟨s, hs, hse⟩; exact ⟨⟨s, hs⟩, Subtype.ext hse⟩
    have : CompactSpace (Icc (0 : ℝ) (L : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [(hg_c.isClosedMap.isQuotientMap hg_c hg_surj).continuous_iff]
    have hcomp : fK ∘ g = fun s : Icc (0 : ℝ) (L : ℝ) => δ s.1 := by funext s; exact hfK_eq s.1 s.2
    rw [hcomp]
    exact hδ_c.comp_continuous continuous_subtype_val fun s => s.2
  obtain ⟨Δ, _, hΔ_eq⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨fK, hfK_c⟩ (t := univ) (fun _ => mem_univ _) univ_nonempty hK_closed
  have hΔ_on : ∀ s ∈ Icc (0 : ℝ) (L : ℝ), Δ ![(piFn s).1, (piFn s).2] = zB s - zMid s := by
    intro s hs
    exact (congrFun (congrArg DFunLike.coe hΔ_eq) ⟨pi2 s, ⟨s, hs, rfl⟩⟩).trans (hfK_eq s hs)
  let ΓMid : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (zMid s)) '' Icc 0 (L : ℝ)
  let ΓB : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (zB s)) '' Icc 0 (L : ℝ)
  have hiso2 : AmbientIsotopic ΓMid ΓB := by
    have h := iso_zShift ΓMid Δ Δ.continuous
    convert h using 1
    ext x; simp only [ΓMid, ΓB, Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨mk3 (piFn s).1 (piFn s).2 (zMid s), ⟨s, hs, rfl⟩, ?_⟩
      apply mk3_ext
      · rfl
      · rfl
      · simp only [mk3_zero, mk3_one, mk3_two, hΔ_on s hs]; ring
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      apply mk3_ext
      · rfl
      · rfl
      · simp only [mk3_zero, mk3_one, mk3_two, hΔ_on s hs]; ring
  exact ambient_trans hiso1 hiso2

/-! ### Section 4: Prefix-Sum & Planar Walk Combinatorics -/

private lemma mul_eq_zero_of_abs_lt {L k r : ℤ} (h : L * k = r)
    (hL : 0 < L) (hr1 : -L < r) (hr2 : r < L) : k = 0 := by
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have : L * k ≤ -L := by nlinarith
    omega
  · rfl
  · have : L ≤ L * k := by nlinarith
    omega

private lemma fin3_eq {a b : Fin 3 → ℤ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma psum_mono (len : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : psum len a ≤ psum len b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

private lemma psum_lower_bound (len : ℕ → ℕ) (c N : ℕ) (hc : ∀ i < N, c ≤ len i) :
    c * N ≤ psum len N := by
  induction N with
  | zero => simp [psum]
  | succ n ih =>
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 := hc n (by omega)
    simp only [psum]; nlinarith

private lemma psumIdxAux_spec (len : ℕ → ℕ) {N k : ℕ} (hk : k < psum len N) :
    psumIdxAux len N k < N ∧
    psum len (psumIdxAux len N k) ≤ k ∧
    k < psum len (psumIdxAux len N k + 1) := by
  induction N with
  | zero => simp [psum] at hk
  | succ n ih =>
    simp only [psumIdxAux]
    by_cases h : k < psum len n
    · rw [if_pos h]
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, h2, h3⟩
    · rw [if_neg h]
      exact ⟨by omega, by omega, hk⟩

private lemma psumIdxAux_eq (len : ℕ → ℕ) {N i r : ℕ} (hi : i < N) (hr : r < len i) :
    psumIdxAux len N (psum len i + r) = i := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [psumIdxAux]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · rw [if_neg (by omega)]
    · have hlt' : psum len i + r < psum len n := by
        have h1 : psum len i + r < psum len (i + 1) := by simp only [psum]; omega
        exact lt_of_lt_of_le h1 (psum_mono len (by omega))
      rw [if_pos hlt']
      exact ih hlt

private lemma walkEdge_spec {n : ℕ} {q : Fin n → Fin 3 → ℤ} {k : ℕ} (hk : k < walkLen q) :
    walkEdge q k < n ∧
    psum (edgeLen q) (walkEdge q k) + walkOff q k = k ∧
    walkOff q k < edgeLen q (walkEdge q k) := by
  obtain ⟨h1, h2, h3⟩ := psumIdxAux_spec (edgeLen q) hk
  simp only [psum] at h3
  exact ⟨h1, by unfold walkOff walkEdge; omega, by unfold walkOff walkEdge; omega⟩

private lemma adj_cases {u v : Fin 3 → ℤ} (h : Adjacent u v) :
    (|u 0 - v 0| = 1 ∧ u 1 = v 1 ∧ u 2 = v 2) ∨
    (u 0 = v 0 ∧ |u 1 - v 1| = 1 ∧ u 2 = v 2) ∨
    (u 0 = v 0 ∧ u 1 = v 1 ∧ |u 2 - v 2| = 1) := by
  unfold Adjacent at h
  rw [Fin.sum_univ_three] at h
  rcases abs_cases (u 0 - v 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
  rcases abs_cases (u 1 - v 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (u 2 - v 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

private lemma polygon_coord_bound {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (i : Fin n) : |q i 0| + |q i 1| + |q i 2| ≤ (i.val : ℤ) := by
  obtain ⟨_, _, hroot, hadj⟩ := hq
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have h0 := hroot ⟨0, hk⟩ rfl
    simp [h0]
  | succ k ih =>
    have hprev := ih (by omega)
    have hrot : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
        (⟨k, by omega⟩ : Fin n) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
    have ha := hadj ⟨k, by omega⟩
    rw [hrot] at ha
    unfold Adjacent at ha
    rw [Fin.sum_univ_three] at ha
    have h0 : |q ⟨k + 1, hk⟩ 0| ≤ |q ⟨k, by omega⟩ 0| + |q ⟨k, by omega⟩ 0 - q ⟨k + 1, hk⟩ 0| := by
      have := abs_sub_abs_le_abs_sub (q ⟨k + 1, hk⟩ 0) (q ⟨k, by omega⟩ 0)
      rw [abs_sub_comm] at this; linarith
    have h1 : |q ⟨k + 1, hk⟩ 1| ≤ |q ⟨k, by omega⟩ 1| + |q ⟨k, by omega⟩ 1 - q ⟨k + 1, hk⟩ 1| := by
      have := abs_sub_abs_le_abs_sub (q ⟨k + 1, hk⟩ 1) (q ⟨k, by omega⟩ 1)
      rw [abs_sub_comm] at this; linarith
    have h2 : |q ⟨k + 1, hk⟩ 2| ≤ |q ⟨k, by omega⟩ 2| + |q ⟨k, by omega⟩ 2 - q ⟨k + 1, hk⟩ 2| := by
      have := abs_sub_abs_le_abs_sub (q ⟨k + 1, hk⟩ 2) (q ⟨k, by omega⟩ 2)
      rw [abs_sub_comm] at this; linarith
    push_cast; linarith

private lemma abs_z_le_n {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) (i : Fin n) :
    |q i 2| ≤ (n : ℤ) := by
  have hb := polygon_coord_bound hq i
  have h0 := abs_nonneg (q i 0)
  have h1 := abs_nonneg (q i 1)
  have hi : (i.val : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  linarith

private lemma layer_eq {n : ℕ} {a₁ a₂ z₁ z₂ δ₁ δ₂ : ℤ}
    (hz₁ : |z₁| ≤ (n : ℤ)) (hz₂ : |z₂| ≤ (n : ℤ)) (hδ : |δ₁ - δ₂| ≤ 12)
    (heq : (scaleL n : ℤ) * a₁ + 3 * z₁ + δ₁ = (scaleL n : ℤ) * a₂ + 3 * z₂ + δ₂) :
    a₁ = a₂ ∧ 3 * (z₁ - z₂) = δ₂ - δ₁ := by
  have hL : (scaleL n : ℤ) = 6 * (n : ℤ) + 30 := by unfold scaleL; push_cast; ring
  have h1 : (scaleL n : ℤ) * (a₁ - a₂) = 3 * (z₂ - z₁) + (δ₂ - δ₁) := by linarith
  have hrz : |3 * (z₂ - z₁) + (δ₂ - δ₁)| < (scaleL n : ℤ) := by
    have htri := abs_add_le (3 * (z₂ - z₁)) (δ₂ - δ₁)
    have hz : |3 * (z₂ - z₁)| ≤ 6 * (n : ℤ) := by
      have hsub := abs_sub z₂ z₁
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]; linarith
    have hd : |δ₂ - δ₁| ≤ 12 := by rw [abs_sub_comm]; exact hδ
    linarith
  have hba := abs_lt.mp hrz
  have ha0 : a₁ - a₂ = 0 := mul_eq_zero_of_abs_lt h1 (by omega) hba.1 hba.2
  have ha : a₁ = a₂ := by omega
  exact ⟨ha, by subst ha; linarith⟩

private lemma uX_eq_uX {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) {i j : Fin n}
    (h : uX n (q i) = uX n (q j)) : q i 0 = q j 0 ∧ q i 2 = q j 2 := by
  have h' : (scaleL n : ℤ) * q i 0 + 3 * q i 2 + 0 = (scaleL n : ℤ) * q j 0 + 3 * q j 2 + 0 := by
    simpa [uX] using h
  obtain ⟨h0, h2⟩ := layer_eq (abs_z_le_n hq i) (abs_z_le_n hq j) (by norm_num) h'
  exact ⟨h0, by omega⟩

private lemma uY_eq_uY {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) {i j : Fin n}
    (h : uY n (q i) = uY n (q j)) : q i 1 = q j 1 ∧ q i 2 = q j 2 := by
  have h' : (scaleL n : ℤ) * q i 1 + 3 * q i 2 + 0 = (scaleL n : ℤ) * q j 1 + 3 * q j 2 + 0 := by
    simpa [uY] using h
  obtain ⟨h1, h2⟩ := layer_eq (abs_z_le_n hq i) (abs_z_le_n hq j) (by norm_num) h'
  exact ⟨h1, by omega⟩

private lemma uXY_inj {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) {i j : Fin n}
    (h : uXY n (q i) = uXY n (q j)) : i = j := by
  obtain ⟨h0, h2⟩ := uX_eq_uX hq (congrArg Prod.fst h)
  obtain ⟨h1, _⟩ := uY_eq_uY hq (congrArg Prod.snd h)
  apply hq.2.1; funext k; fin_cases k <;> assumption

private lemma same_undir_edge {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {i j : Fin n}
    (h : (q i = q j ∧ q (finRotate n i) = q (finRotate n j)) ∨
         (q i = q (finRotate n j) ∧ q (finRotate n i) = q j)) : i = j := by
  obtain ⟨hn3, hinj, _, _⟩ := hq
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have h1' : i = finRotate n j := hinj h1
    have h2' : finRotate n i = j := hinj h2
    rw [h1'] at h2'
    have hcyc := OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next (m := n)
    have hv := congrArg Fin.val h2'
    rcases hcyc j with hj | ⟨hj, hjm⟩ <;>
    rcases hcyc (finRotate n j) with hnj | ⟨hnj, hnjm⟩ <;> omega

private lemma zEdge_props {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) {i : Fin n}
    (hz : q i 2 ≠ q (finRotate n i) 2) :
    q (zEdgeHi q i) 0 = q (zEdgeLo q i) 0 ∧
    q (zEdgeHi q i) 1 = q (zEdgeLo q i) 1 ∧
    q (zEdgeHi q i) 2 = q (zEdgeLo q i) 2 + 1 ∧
    (∀ e : Fin n, e ≠ i →
      (e = zEdgeLo q i → finRotate n e = zNbrLo q i) ∧
      (finRotate n e = zEdgeLo q i → e = zNbrLo q i) ∧
      (e = zEdgeHi q i → finRotate n e = zNbrHi q i) ∧
      (finRotate n e = zEdgeHi q i → e = zNbrHi q i)) := by
  have hc := adj_cases (hq.2.2.2 i)
  have hdiff : q (finRotate n i) 0 = q i 0 ∧ q (finRotate n i) 1 = q i 1 ∧
      |q i 2 - q (finRotate n i) 2| = 1 := by
    rcases hc with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h0, h1, h2⟩
    · exact (hz h2).elim
    · exact (hz h2).elim
    · exact ⟨h0.symm, h1.symm, h2⟩
  have hpm : q (finRotate n i) 2 = q i 2 + 1 ∨ q (finRotate n i) 2 = q i 2 - 1 := by
    rcases abs_cases (q i 2 - q (finRotate n i) 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  unfold zEdgeLo zEdgeHi zNbrLo zNbrHi
  rcases hpm with hup | hdn
  · have hlt : q i 2 < q (finRotate n i) 2 := by omega
    simp only [if_pos hlt]
    refine ⟨hdiff.1, hdiff.2.1, hup, fun e hei =>
      ⟨fun h => (hei h).elim, fun h => by rw [← h, Equiv.symm_apply_apply],
       fun h => by rw [h], fun h => (hei ((finRotate n).injective h)).elim⟩⟩
  · have hlt : ¬ q i 2 < q (finRotate n i) 2 := by omega
    simp only [if_neg hlt]
    refine ⟨hdiff.1.symm, hdiff.2.1.symm, by omega, fun e hei =>
      ⟨fun h => by rw [h], fun h => (hei ((finRotate n).injective h)).elim,
       fun h => (hei h).elim, fun h => by rw [← h, Equiv.symm_apply_apply]⟩⟩

private lemma edgeLen_ge_6 {n : ℕ} {q : Fin n → Fin 3 → ℤ} {i : ℕ} (hi : i < n) :
    6 ≤ edgeLen q i := by
  unfold edgeLen scaleL; rw [dif_pos hi]; split_ifs <;> omega

private lemma walkLen_ge_18 {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    18 ≤ walkLen q := by
  have h1 := psum_lower_bound (edgeLen q) 6 n (fun i hi => edgeLen_ge_6 hi)
  have hn3 := hq.1; unfold walkLen; omega

private lemma walkXYAt_zero {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) (i : Fin n) :
    walkXYAt q i 0 = uXY n (q i) := by
  unfold walkXYAt
  by_cases hz : q i 2 ≠ q (finRotate n i) 2
  · rw [if_pos hz]
    have hzp := zEdge_props hq hz
    by_cases hlt : q i 2 < q (finRotate n i) 2
    · simp only [if_pos hlt, stairPt, zEdgeLo, add_zero, uXY]
    · simp only [if_neg hlt, Nat.sub_zero, stairPt, zEdgeLo, zEdgeHi] at hzp ⊢
      have h0 : q i 0 = q (finRotate n i) 0 := hzp.1
      have h1 : q i 1 = q (finRotate n i) 1 := hzp.2.1
      have h2 : q i 2 = q (finRotate n i) 2 + 1 := hzp.2.2.1
      apply Prod.ext <;> simp only [uX, uY, uXY, h0, h1, h2] <;> ring
  · rw [if_neg hz]; split_ifs <;> simp [uXY]

private lemma walkXYAt_end {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) (i : Fin n) :
    walkXYAt q i (edgeLen q i.val) = uXY n (q (finRotate n i)) := by
  unfold walkXYAt edgeLen; rw [dif_pos i.isLt]
  by_cases hz : q i 2 ≠ q (finRotate n i) 2
  · rw [if_pos hz, if_pos hz]
    have hzp := zEdge_props hq hz
    by_cases hlt : q i 2 < q (finRotate n i) 2
    · simp only [if_pos hlt, stairPt, zEdgeLo, zEdgeHi] at hzp ⊢
      have h0 : q (finRotate n i) 0 = q i 0 := hzp.1
      have h1 : q (finRotate n i) 1 = q i 1 := hzp.2.1
      have h2 : q (finRotate n i) 2 = q i 2 + 1 := hzp.2.2.1
      apply Prod.ext <;> simp only [uX, uY, uXY, h0, h1, h2] <;> ring
    · simp only [if_neg hlt, Nat.sub_self, stairPt, zEdgeLo, add_zero, uXY]
  · rw [if_neg hz, if_neg hz]
    have hz_eq : q i 2 = q (finRotate n i) 2 := not_not.mp hz
    rcases adj_cases (hq.2.2.2 i) with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨_, _, hz1⟩
    · have hne0 : q i 0 ≠ q (finRotate n i) 0 := by
        rcases abs_cases (q i 0 - q (finRotate n i) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rw [if_pos hne0]; apply Prod.ext
      · simp only [uX, uXY, hz_eq]; ring
      · simp only [uY, uXY, hy, hz_eq]
    · rw [if_neg (not_not.mpr hx)]; apply Prod.ext
      · simp only [uX, uXY, hx, hz_eq]
      · simp only [uY, uXY, hz_eq]; ring
    · rw [hz_eq, sub_self, abs_zero] at hz1; omega

private lemma walkZAt_zero {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) :
    walkZAt q i 0 = (q i 2 : ℝ) := by
  dsimp only [walkZAt]; split_ifs <;> simp

private lemma walkZAt_end {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) (i : Fin n) :
    walkZAt q i (edgeLen q i.val) = (q (finRotate n i) 2 : ℝ) := by
  dsimp only [walkZAt, edgeLen]; rw [dif_pos i.isLt]
  by_cases hz : q i 2 ≠ q (finRotate n i) 2
  · rw [if_pos hz, if_pos hz]
    have hzp := zEdge_props hq hz
    by_cases hlt : q i 2 < q (finRotate n i) 2
    · rw [if_pos hlt]
      simp only [zEdgeLo, zEdgeHi, if_pos hlt] at hzp
      rw [hzp.2.2.1]; push_cast; ring
    · rw [if_neg hlt]
      simp only [zEdgeLo, zEdgeHi, if_neg hlt] at hzp
      rw [hzp.2.2.1]; push_cast; ring
  · rw [if_neg hz, not_not.mp hz]

private lemma walk_at_psum {n : ℕ} (q : Fin n → Fin 3 → ℤ) (i : Fin n) {r : ℕ}
    (hr : r < edgeLen q i.val) :
    walkEdge q (psum (edgeLen q) i.val + r) = i.val ∧
    walkOff q (psum (edgeLen q) i.val + r) = r ∧
    walkXY q (psum (edgeLen q) i.val + r) = walkXYAt q i r ∧
    walkZ q (psum (edgeLen q) i.val + r) = walkZAt q i r := by
  have he : walkEdge q (psum (edgeLen q) i.val + r) = i.val :=
    psumIdxAux_eq (edgeLen q) i.isLt hr
  have ho : walkOff q (psum (edgeLen q) i.val + r) = r := by
    unfold walkOff; rw [he]; omega
  refine ⟨he, ho, ?_, ?_⟩
  · unfold walkXY; rw [dif_pos (he.symm ▸ i.isLt)]; simp only [he, ho, Fin.eta]
  · unfold walkZ; rw [dif_pos (he.symm ▸ i.isLt)]; simp only [he, ho, Fin.eta]

private lemma walk_next {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (k : Fin (walkLen q)) :
    let e : Fin n := ⟨walkEdge q k.val, (walkEdge_spec k.isLt).1⟩
    walkXY q (finRotate (walkLen q) k).val = walkXYAt q e (walkOff q k.val + 1) ∧
    walkZ q (finRotate (walkLen q) k).val = walkZAt q e (walkOff q k.val + 1) := by
  obtain ⟨he_lt, hk_eq, hr_lt⟩ := walkEdge_spec k.isLt
  set e : Fin n := ⟨walkEdge q k.val, he_lt⟩
  set r : ℕ := walkOff q k.val
  have hk_eq' : psum (edgeLen q) e.val + r = k.val := hk_eq
  have hr_lt' : r < edgeLen q e.val := hr_lt
  by_cases hlast : r + 1 < edgeLen q e.val
  · have hkn : k.val + 1 < walkLen q := by
      have h1 : k.val + 1 < psum (edgeLen q) (e.val + 1) := by simp only [psum]; omega
      exact lt_of_lt_of_le h1 (psum_mono (edgeLen q) (by omega))
    have hrot : (finRotate (walkLen q) k).val = psum (edgeLen q) e.val + (r + 1) := by
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨_, h⟩
      · omega
      · omega
    rw [hrot]
    have ha := walk_at_psum q e hlast
    exact ⟨ha.2.2.1, ha.2.2.2⟩
  · have hreq : r + 1 = edgeLen q e.val := by omega
    change walkXY q (finRotate (walkLen q) k).val = walkXYAt q e (r + 1) ∧
      walkZ q (finRotate (walkLen q) k).val = walkZAt q e (r + 1)
    rw [hreq, walkXYAt_end hq e, walkZAt_end hq e]
    have hkeq1 : k.val + 1 = psum (edgeLen q) (e.val + 1) := by simp only [psum]; omega
    by_cases helast : e.val + 1 = n
    · have hn0 : 0 < n := by have := hq.1; omega
      have hrot_e : finRotate n e = ⟨0, hn0⟩ := by
        apply Fin.ext; dsimp only
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next e with h | ⟨h, _⟩ <;> omega
      have hrot_k : (finRotate (walkLen q) k).val = 0 := by
        have hkm : k.val + 1 = walkLen q := by
          calc k.val + 1 = psum (edgeLen q) (e.val + 1) := hkeq1
            _ = psum (edgeLen q) n := by rw [helast]
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨h, _⟩
        · have := (finRotate (walkLen q) k).isLt; omega
        · exact h
      have h0_lt : 0 < edgeLen q (⟨0, hn0⟩ : Fin n).val := by
        have := edgeLen_ge_6 (q := q) hn0; dsimp only; omega
      have ha0 := walk_at_psum q ⟨0, hn0⟩ h0_lt
      simp only [psum, zero_add] at ha0
      rw [hrot_k, hrot_e, ha0.2.2.1, ha0.2.2.2, walkXYAt_zero hq, walkZAt_zero]
      exact ⟨rfl, rfl⟩
    · have he1 : e.val + 1 < n := by omega
      have hrot_e : finRotate n e = ⟨e.val + 1, he1⟩ := by
        apply Fin.ext; dsimp only
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next e with h | ⟨_, h⟩ <;> omega
      have hkm : k.val + 1 < walkLen q := by
        have h1 : psum (edgeLen q) (e.val + 1) < psum (edgeLen q) (e.val + 1 + 1) := by
          simp only [psum]; have := edgeLen_ge_6 (q := q) he1; omega
        exact lt_of_lt_of_le (hkeq1 ▸ h1) (psum_mono (edgeLen q) (by omega))
      have hrot_k : (finRotate (walkLen q) k).val = psum (edgeLen q) (e.val + 1) + 0 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨_, h⟩ <;> omega
      have h1_lt : 0 < edgeLen q (⟨e.val + 1, he1⟩ : Fin n).val := by
        have := edgeLen_ge_6 (q := q) he1; dsimp only; omega
      have ha1 := walk_at_psum q ⟨e.val + 1, he1⟩ h1_lt
      rw [hrot_k, hrot_e, ha1.2.2.1, ha1.2.2.2, walkXYAt_zero hq, walkZAt_zero]
      exact ⟨rfl, rfl⟩

private lemma stairPt_step (su ed : Bool) {j : ℕ} (hj : j < 6) :
    |(stairPt su ed j).1 - (stairPt su ed (j + 1)).1| +
    |(stairPt su ed j).2 - (stairPt su ed (j + 1)).2| = 1 := by
  interval_cases j <;> cases su <;> cases ed <;> decide

private lemma walkXY_step {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (k : Fin (walkLen q)) :
    |(walkXY q k.val).1 - (walkXY q (finRotate (walkLen q) k).val).1| +
    |(walkXY q k.val).2 - (walkXY q (finRotate (walkLen q) k).val).2| = 1 := by
  obtain ⟨he_lt, _, hr_lt⟩ := walkEdge_spec k.isLt
  set e : Fin n := ⟨walkEdge q k.val, he_lt⟩
  set r : ℕ := walkOff q k.val
  have hcur : walkXY q k.val = walkXYAt q e r := by unfold walkXY; rw [dif_pos he_lt]
  have hnxt : walkXY q (finRotate (walkLen q) k).val = walkXYAt q e (r + 1) := (walk_next hq k).1
  rw [hcur, hnxt]
  by_cases hz : q e 2 ≠ q (finRotate n e) 2
  · have hr6 : r < 6 := by
      have h1 : r < edgeLen q e.val := hr_lt
      unfold edgeLen at h1; rw [dif_pos he_lt, if_pos hz] at h1; exact h1
    simp only [walkXYAt, if_pos hz]
    by_cases hltz : q e 2 < q (finRotate n e) 2
    · simp only [if_pos hltz, add_sub_add_left_eq_sub]
      exact stairPt_step (startUpFlag q e) (endDownFlag q e) hr6
    · simp only [if_neg hltz, add_sub_add_left_eq_sub]
      have hsub : 6 - r = (6 - (r + 1)) + 1 := by omega
      rw [hsub, abs_sub_comm (stairPt _ _ (_ + 1)).1, abs_sub_comm (stairPt _ _ (_ + 1)).2]
      exact stairPt_step (startUpFlag q e) (endDownFlag q e) (by omega)
  · have hz_eq : q e 2 = q (finRotate n e) 2 := not_not.mp hz
    rcases adj_cases (hq.2.2.2 e) with ⟨hx, _, _⟩ | ⟨hx, hy, _⟩ | ⟨_, _, hz1⟩
    · have hne0 : q e 0 ≠ q (finRotate n e) 0 := by
        rcases abs_cases (q e 0 - q (finRotate n e) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      simp only [walkXYAt, if_neg hz, if_pos hne0, sub_self, abs_zero, add_zero]
      have hdiff : uX n (q e) + (r : ℤ) * (q (finRotate n e) 0 - q e 0) -
          (uX n (q e) + ((r + 1 : ℕ) : ℤ) * (q (finRotate n e) 0 - q e 0)) =
          q e 0 - q (finRotate n e) 0 := by push_cast; ring
      rw [hdiff]; exact hx
    · simp only [walkXYAt, if_neg hz, if_neg (not_not.mpr hx), sub_self, abs_zero, zero_add]
      have hdiff : uY n (q e) + (r : ℤ) * (q (finRotate n e) 1 - q e 1) -
          (uY n (q e) + ((r + 1 : ℕ) : ℤ) * (q (finRotate n e) 1 - q e 1)) =
          q e 1 - q (finRotate n e) 1 := by push_cast; ring
      rw [hdiff]; exact hy
    · rw [hz_eq, sub_self, abs_zero] at hz1; omega

private lemma stair_interior_unique {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {e e' : Fin n} {r r' : ℕ}
    (hz : q e 2 ≠ q (finRotate n e) 2) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hr' : r' < edgeLen q e'.val)
    (heq : walkXYAt q e r = walkXYAt q e' r') : e = e' ∧ r = r' := by
  set lo := zEdgeLo q e
  set hi := zEdgeHi q e
  set su := startUpFlag q e
  set ed := endDownFlag q e
  set j := if q e 2 < q (finRotate n e) 2 then r else 6 - r
  have hj1 : 1 ≤ j := by dsimp only [j]; split_ifs <;> omega
  have hj5 : j ≤ 5 := by dsimp only [j]; split_ifs <;> omega
  have hzp := zEdge_props hq hz
  have hlhs : walkXYAt q e r = (uX n (q lo) + (stairPt su ed j).1, uY n (q lo) + (stairPt su ed j).2) := by
    unfold walkXYAt; rw [if_pos hz]
  rw [hlhs] at heq
  have hsp_b : 0 ≤ (stairPt su ed j).1 ∧ (stairPt su ed j).1 ≤ 3 ∧
      0 ≤ (stairPt su ed j).2 ∧ (stairPt su ed j).2 ≤ 3 := by
    interval_cases j <;> cases su <;> cases ed <;> decide
  have hL3 : (3 : ℤ) ∣ (scaleL n : ℤ) := by unfold scaleL; push_cast; exact ⟨2 * (n : ℤ) + 10, by ring⟩
  have hLge : (48 : ℤ) ≤ (scaleL n : ℤ) := by have := hq.1; unfold scaleL; omega
  have huX3 : ∀ p, (3 : ℤ) ∣ uX n p := fun p => by
    unfold uX; exact dvd_add (dvd_mul_of_dvd_left hL3 _) (dvd_mul_right 3 _)
  have huY3 : ∀ p, (3 : ℤ) ∣ uY n p := fun p => by
    unfold uY; exact dvd_add (dvd_mul_of_dvd_left hL3 _) (dvd_mul_right 3 _)
  by_cases hz' : q e' 2 ≠ q (finRotate n e') 2
  · set lo' := zEdgeLo q e'
    set hi' := zEdgeHi q e'
    set j' := if q e' 2 < q (finRotate n e') 2 then r' else 6 - r'
    have hr'6 : r' < 6 := by unfold edgeLen at hr'; rw [dif_pos e'.isLt, if_pos hz'] at hr'; exact hr'
    have hj'6 : j' ≤ 6 := by dsimp only [j']; split_ifs <;> omega
    have hsp'_b : 0 ≤ (stairPt (startUpFlag q e') (endDownFlag q e') j').1 ∧
        (stairPt (startUpFlag q e') (endDownFlag q e') j').1 ≤ 3 ∧
        0 ≤ (stairPt (startUpFlag q e') (endDownFlag q e') j').2 ∧
        (stairPt (startUpFlag q e') (endDownFlag q e') j').2 ≤ 3 := by
      interval_cases j' <;> cases startUpFlag q e' <;> cases endDownFlag q e' <;> decide
    have hrhs : walkXYAt q e' r' =
        (uX n (q lo') + (stairPt (startUpFlag q e') (endDownFlag q e') j').1,
         uY n (q lo') + (stairPt (startUpFlag q e') (endDownFlag q e') j').2) := by
      unfold walkXYAt; rw [if_pos hz']
    rw [hrhs] at heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp only [uX, uY] at hx hy
    obtain ⟨ha0, hdz0⟩ := layer_eq (abs_z_le_n hq lo) (abs_z_le_n hq lo')
      (by rcases abs_cases ((stairPt su ed j).1 - (stairPt (startUpFlag q e') (endDownFlag q e') j').1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega) hx
    obtain ⟨ha1, hdz1⟩ := layer_eq (abs_z_le_n hq lo) (abs_z_le_n hq lo')
      (by rcases abs_cases ((stairPt su ed j).2 - (stairPt (startUpFlag q e') (endDownFlag q e') j').2) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega) hy
    have hzeq : q lo 2 = q lo' 2 := by
      by_contra hne
      rcases (show q lo 2 - q lo' 2 ≥ 1 ∨ q lo 2 - q lo' 2 ≤ -1 by omega) with hge | hle
      · have hsp0 : (stairPt su ed j).1 = 0 ∧ (stairPt su ed j).2 = 0 := by omega
        rcases Bool.eq_false_or_eq_true su with hsu | hsu <;>
        rcases Bool.eq_false_or_eq_true ed with hed | hed <;>
        interval_cases j <;> simp [stairPt, hsu, hed] at hsp0
      · have hsp3 : (stairPt su ed j).1 = 3 ∧ (stairPt su ed j).2 = 3 := by omega
        rcases Bool.eq_false_or_eq_true su with hsu | hsu <;>
        rcases Bool.eq_false_or_eq_true ed with hed | hed <;>
        interval_cases j <;> simp [stairPt, hsu, hed] at hsp3
    have hlo_eq : q lo = q lo' := by funext k; fin_cases k <;> assumption
    have hzp' := zEdge_props hq hz'
    have hhi_eq : q hi = q hi' := by
      funext k; fin_cases k
      · change q (zEdgeHi q e) 0 = q (zEdgeHi q e') 0; rw [hzp.1, hzp'.1]; exact ha0
      · change q (zEdgeHi q e) 1 = q (zEdgeHi q e') 1; rw [hzp.2.1, hzp'.2.1]; exact ha1
      · change q (zEdgeHi q e) 2 = q (zEdgeHi q e') 2; rw [hzp.2.2.1, hzp'.2.2.1]; exact congrArg (· + 1) hzeq
    have hee' : e = e' := by
      apply same_undir_edge hq
      have h1 : q (zEdgeLo q e) = q (zEdgeLo q e') := hlo_eq
      have h2 : q (zEdgeHi q e) = q (zEdgeHi q e') := hhi_eq
      unfold zEdgeLo at h1; unfold zEdgeHi at h2
      split_ifs at h1 h2 <;>
        first | exact .inl ⟨h1, h2⟩ | exact .inr ⟨h1, h2⟩ | exact .inr ⟨h2, h1⟩ | exact .inl ⟨h2, h1⟩
    subst hee'
    rw [hzeq, sub_self, mul_zero] at hdz0 hdz1
    change 0 = (stairPt su ed j').1 - (stairPt su ed j).1 at hdz0
    change 0 = (stairPt su ed j').2 - (stairPt su ed j).2 at hdz1
    have hsp_eq : stairPt su ed j = stairPt su ed j' := Prod.ext (by omega) (by omega)
    have hjj' : j = j' := by
      rcases Bool.eq_false_or_eq_true su with hsu | hsu <;>
      rcases Bool.eq_false_or_eq_true ed with hed | hed <;>
      interval_cases j <;> interval_cases j' <;> simp [stairPt, hsu, hed] at hsp_eq ⊢
    refine ⟨rfl, ?_⟩
    dsimp only [j, j'] at hjj'; split_ifs at hjj' <;> omega
  · have hzeq' : q e' 2 = q (finRotate n e') 2 := not_not.mp hz'
    have hr'L : r' < scaleL n := by unfold edgeLen at hr'; rw [dif_pos e'.isLt, if_neg hz'] at hr'; exact hr'
    have hr'z0 : (0 : ℤ) ≤ (r' : ℤ) := Nat.cast_nonneg _
    have hr'zL : (r' : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr'L
    have hee' : e' ≠ e := fun h => hz (h ▸ hzeq')
    rcases adj_cases (hq.2.2.2 e') with ⟨hx', hy', _⟩ | ⟨hx', hy', _⟩ | ⟨_, _, hz1⟩
    · have hne0 : q e' 0 ≠ q (finRotate n e') 0 := by
        rcases abs_cases (q e' 0 - q (finRotate n e') 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hrhs : walkXYAt q e' r' = (uX n (q e') + (r' : ℤ) * (q (finRotate n e') 0 - q e' 0), uY n (q e')) := by
        unfold walkXYAt; rw [if_neg hz', if_pos hne0]
      rw [hrhs] at heq
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      have hdy3 : (3 : ℤ) ∣ (stairPt su ed j).2 := by
        have : (stairPt su ed j).2 = uY n (q e') - uY n (q lo) := by linarith
        rw [this]; exact dvd_sub (huY3 _) (huY3 _)
      have hcases : (j = 1 ∧ su = false ∧ stairPt su ed j = (1, 0)) ∨
          (j = 5 ∧ ed = false ∧ stairPt su ed j = (2, 3)) := by
        rcases Bool.eq_false_or_eq_true su with hsu | hsu <;>
        rcases Bool.eq_false_or_eq_true ed with hed | hed <;>
        interval_cases j <;> simp [stairPt, hsu, hed] at hdy3 ⊢
      have hstep : q (finRotate n e') 0 - q e' 0 = 1 ∨ q (finRotate n e') 0 - q e' 0 = -1 := by
        rcases abs_cases (q e' 0 - q (finRotate n e') 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rcases hcases with ⟨_, hsu, hsp⟩ | ⟨_, hed, hsp⟩
      · rw [hsp] at hx hy; dsimp only at hx hy
        obtain ⟨hlo1, hlo2⟩ := uY_eq_uY hq (show uY n (q lo) = uY n (q e') by linarith)
        have hx'eq : (scaleL n : ℤ) * (q lo 0 - q e' 0) = (r' : ℤ) * (q (finRotate n e') 0 - q e' 0) - 1 := by
          unfold uX at hx; rw [hlo2] at hx; linear_combination hx
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hx'eq
          have hq0 : q lo 0 - q e' 0 = 0 := mul_eq_zero_of_abs_lt hx'eq (by omega) (by omega) (by omega)
          have he'lo : e' = lo := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').1 he'lo
          have hsu_t : su = true := by
            dsimp only [su, startUpFlag]
            rw [decide_eq_true_eq, ← hnbr, show zEdgeLo q e = e' from he'lo.symm]; omega
          rw [hsu] at hsu_t; exact Bool.noConfusion hsu_t
        · rw [hs] at hx'eq
          have h1 : (scaleL n : ℤ) * (q lo 0 - q e' 0 + 1) = (scaleL n : ℤ) - (r' : ℤ) - 1 := by linarith
          have hq0 : q lo 0 - q e' 0 + 1 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have hne'lo : finRotate n e' = lo := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.1 hne'lo
          have hsu_t : su = true := by
            dsimp only [su, startUpFlag]
            rw [decide_eq_true_eq, ← hnbr, show zEdgeLo q e = finRotate n e' from hne'lo.symm]; omega
          rw [hsu] at hsu_t; exact Bool.noConfusion hsu_t
      · rw [hsp] at hx hy; dsimp only at hx hy
        have huy_hi : uY n (q lo) + 3 = uY n (q hi) := by unfold uY; rw [hzp.2.1, hzp.2.2.1]; ring
        obtain ⟨hhi1, hhi2⟩ := uY_eq_uY hq (show uY n (q hi) = uY n (q e') by linarith)
        have hux_hi : uX n (q lo) + 2 = uX n (q hi) - 1 := by unfold uX; rw [hzp.1, hzp.2.2.1]; ring
        have hx'eq : (scaleL n : ℤ) * (q hi 0 - q e' 0) = (r' : ℤ) * (q (finRotate n e') 0 - q e' 0) + 1 := by
          rw [hux_hi] at hx; unfold uX at hx; rw [hhi2] at hx; linear_combination hx
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hx'eq
          have h1 : (scaleL n : ℤ) * (q hi 0 - q e' 0 - 1) = (r' : ℤ) + 1 - (scaleL n : ℤ) := by linarith
          have hq0 : q hi 0 - q e' 0 - 1 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have hne'hi : finRotate n e' = hi := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.2.2 hne'hi
          have hed_t : ed = true := by
            dsimp only [ed, endDownFlag]
            rw [decide_eq_true_eq, ← hnbr, show zEdgeHi q e = finRotate n e' from hne'hi.symm]; omega
          rw [hed] at hed_t; exact Bool.noConfusion hed_t
        · rw [hs] at hx'eq
          have h1 : (scaleL n : ℤ) * (q hi 0 - q e' 0) = 1 - (r' : ℤ) := by linarith
          have hq0 : q hi 0 - q e' 0 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have he'hi : e' = hi := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.2.1 he'hi
          have hed_t : ed = true := by
            dsimp only [ed, endDownFlag]
            rw [decide_eq_true_eq, ← hnbr, show zEdgeHi q e = e' from he'hi.symm]; omega
          rw [hed] at hed_t; exact Bool.noConfusion hed_t
    · have hrhs : walkXYAt q e' r' = (uX n (q e'), uY n (q e') + (r' : ℤ) * (q (finRotate n e') 1 - q e' 1)) := by
        unfold walkXYAt; rw [if_neg hz', if_neg (not_not.mpr hx')]
      rw [hrhs] at heq
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      have hdx3 : (3 : ℤ) ∣ (stairPt su ed j).1 := by
        have : (stairPt su ed j).1 = uX n (q e') - uX n (q lo) := by linarith
        rw [this]; exact dvd_sub (huX3 _) (huX3 _)
      have hcases : (j = 1 ∧ su = true ∧ stairPt su ed j = (0, 1)) ∨
          (j = 5 ∧ ed = true ∧ stairPt su ed j = (3, 2)) := by
        rcases Bool.eq_false_or_eq_true su with hsu | hsu <;>
        rcases Bool.eq_false_or_eq_true ed with hed | hed <;>
        interval_cases j <;> simp [stairPt, hsu, hed] at hdx3 ⊢
      have hstep : q (finRotate n e') 1 - q e' 1 = 1 ∨ q (finRotate n e') 1 - q e' 1 = -1 := by
        rcases abs_cases (q e' 1 - q (finRotate n e') 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      rcases hcases with ⟨_, hsu, hsp⟩ | ⟨_, hed, hsp⟩
      · rw [hsp] at hx hy; dsimp only at hx hy
        obtain ⟨hlo0, hlo2⟩ := uX_eq_uX hq (show uX n (q lo) = uX n (q e') by linarith)
        have hy'eq : (scaleL n : ℤ) * (q lo 1 - q e' 1) = (r' : ℤ) * (q (finRotate n e') 1 - q e' 1) - 1 := by
          unfold uY at hy; rw [hlo2] at hy; linear_combination hy
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hy'eq
          have hq1 : q lo 1 - q e' 1 = 0 := mul_eq_zero_of_abs_lt hy'eq (by omega) (by omega) (by omega)
          have he'lo : e' = lo := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').1 he'lo
          have hsu_eq : q (zNbrLo q e) 0 = q lo 0 + 1 := of_decide_eq_true hsu
          rw [← hnbr, ← he'lo, hx'] at hsu_eq; omega
        · rw [hs] at hy'eq
          have h1 : (scaleL n : ℤ) * (q lo 1 - q e' 1 + 1) = (scaleL n : ℤ) - (r' : ℤ) - 1 := by linarith
          have hq1 : q lo 1 - q e' 1 + 1 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have hne'lo : finRotate n e' = lo := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.1 hne'lo
          have hsu_eq : q (zNbrLo q e) 0 = q lo 0 + 1 := of_decide_eq_true hsu
          rw [← hnbr, ← hne'lo, hx'] at hsu_eq; omega
      · rw [hsp] at hx hy; dsimp only at hx hy
        have hux_hi : uX n (q lo) + 3 = uX n (q hi) := by unfold uX; rw [hzp.1, hzp.2.2.1]; ring
        obtain ⟨hhi0, hhi2⟩ := uX_eq_uX hq (show uX n (q hi) = uX n (q e') by linarith)
        have huy_hi : uY n (q lo) + 2 = uY n (q hi) - 1 := by unfold uY; rw [hzp.2.1, hzp.2.2.1]; ring
        have hy'eq : (scaleL n : ℤ) * (q hi 1 - q e' 1) = (r' : ℤ) * (q (finRotate n e') 1 - q e' 1) + 1 := by
          rw [huy_hi] at hy; unfold uY at hy; rw [hhi2] at hy; linear_combination hy
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hy'eq
          have h1 : (scaleL n : ℤ) * (q hi 1 - q e' 1 - 1) = (r' : ℤ) + 1 - (scaleL n : ℤ) := by linarith
          have hq1 : q hi 1 - q e' 1 - 1 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have hne'hi : finRotate n e' = hi := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.2.2 hne'hi
          have hed_eq : q (zNbrHi q e) 0 = q hi 0 - 1 := of_decide_eq_true hed
          rw [← hnbr, ← hne'hi, hx'] at hed_eq; omega
        · rw [hs] at hy'eq
          have h1 : (scaleL n : ℤ) * (q hi 1 - q e' 1) = 1 - (r' : ℤ) := by linarith
          have hq1 : q hi 1 - q e' 1 = 0 := mul_eq_zero_of_abs_lt h1 (by omega) (by omega) (by omega)
          have he'hi : e' = hi := hq.2.1 (fin3_eq (by omega) (by omega) (by omega))
          have hnbr := (hzp.2.2.2 e' hee').2.2.1 he'hi
          have hed_eq : q (zNbrHi q e) 0 = q hi 0 - 1 := of_decide_eq_true hed
          rw [← hnbr, ← he'hi, hx'] at hed_eq; omega
    · rw [hzeq', sub_self, abs_zero] at hz1; omega

private lemma orig_vert_unique {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {e e' : Fin n} {r' : ℕ} (hr' : r' < edgeLen q e'.val)
    (heq : walkXYAt q e 0 = walkXYAt q e' r') : e = e' ∧ r' = 0 := by
  by_cases hr'0 : r' = 0
  · subst hr'0
    rw [walkXYAt_zero hq, walkXYAt_zero hq] at heq
    exact ⟨uXY_inj hq heq, rfl⟩
  · by_cases hz' : q e' 2 ≠ q (finRotate n e') 2
    · have hr'6 : r' < 6 := by unfold edgeLen at hr'; rw [dif_pos e'.isLt, if_pos hz'] at hr'; exact hr'
      have ⟨h1, h2⟩ := stair_interior_unique hq hz' (by omega) (by omega)
        (by have := edgeLen_ge_6 (q := q) e.isLt; omega) heq.symm
      omega
    · rw [walkXYAt_zero hq] at heq
      have hzeq' := not_not.mp hz'
      have hr'L : r' < scaleL n := by unfold edgeLen at hr'; rw [dif_pos e'.isLt, if_neg hz'] at hr'; exact hr'
      have hLpos : (0 : ℤ) < (scaleL n : ℤ) := by unfold scaleL; omega
      have hr'z0 : (0 : ℤ) < (r' : ℤ) := Nat.cast_pos.mpr (by omega)
      have hr'zL : (r' : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr'L
      rcases adj_cases (hq.2.2.2 e') with ⟨hx', hy', _⟩ | ⟨hx', hy', _⟩ | ⟨_, _, hz1⟩
      · have hne0 : q e' 0 ≠ q (finRotate n e') 0 := by
          rcases abs_cases (q e' 0 - q (finRotate n e') 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        unfold walkXYAt at heq; rw [if_neg hz', if_pos hne0] at heq
        obtain ⟨_, hz_eq⟩ := uY_eq_uY hq (congrArg Prod.snd heq)
        have hx := congrArg Prod.fst heq; unfold uXY uX at hx; rw [hz_eq] at hx
        have hstep : q (finRotate n e') 0 - q e' 0 = 1 ∨ q (finRotate n e') 0 - q e' 0 = -1 := by
          rcases abs_cases (q e' 0 - q (finRotate n e') 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hx
          have h1 : (scaleL n : ℤ) * (q e 0 - q e' 0) = (r' : ℤ) := by linarith
          have h0 : q e 0 - q e' 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
          rw [h0, mul_zero] at h1; omega
        · rw [hs] at hx
          have h1 : (scaleL n : ℤ) * (q e 0 - q e' 0) = -(r' : ℤ) := by linarith
          have h0 : q e 0 - q e' 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
          rw [h0, mul_zero] at h1; omega
      · unfold walkXYAt at heq; rw [if_neg hz', if_neg (not_not.mpr hx')] at heq
        obtain ⟨_, hz_eq⟩ := uX_eq_uX hq (congrArg Prod.fst heq)
        have hy := congrArg Prod.snd heq; unfold uXY uY at hy; rw [hz_eq] at hy
        have hstep : q (finRotate n e') 1 - q e' 1 = 1 ∨ q (finRotate n e') 1 - q e' 1 = -1 := by
          rcases abs_cases (q e' 1 - q (finRotate n e') 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        rcases hstep with hs | hs
        · rw [hs, mul_one] at hy
          have h1 : (scaleL n : ℤ) * (q e 1 - q e' 1) = (r' : ℤ) := by linarith
          have h0 : q e 1 - q e' 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
          rw [h0, mul_zero] at h1; omega
        · rw [hs] at hy
          have h1 : (scaleL n : ℤ) * (q e 1 - q e' 1) = -(r' : ℤ) := by linarith
          have h0 : q e 1 - q e' 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
          rw [h0, mul_zero] at h1; omega
      · rw [hzeq', sub_self, abs_zero] at hz1; omega

private lemma bound1D_crossing {L : ℕ} (hL : 48 ≤ L) {r : ℕ} {a₁ a₂ s d : ℤ}
    (hr0 : 0 < r) (hrL : r < L) (hs : s = 1 ∨ s = -1)
    (hd3 : 3 ≤ |d|) (hdhi : |d| ≤ (L : ℤ) - 30)
    (heq : (L : ℤ) * a₁ + (r : ℤ) * s = (L : ℤ) * a₂ + d) :
    3 ≤ r ∧ r + 3 ≤ L := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by omega
  have hrz0 : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr0
  have hrzL : (r : ℤ) < (L : ℤ) := Nat.cast_lt.mpr hrL
  have hd_cases : (3 ≤ d ∧ d ≤ (L : ℤ) - 30) ∨ (-(L : ℤ) + 30 ≤ d ∧ d ≤ -3) := by
    rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases hs with rfl | rfl <;> rcases hd_cases with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have h1 : (L : ℤ) * (a₂ - a₁) = (r : ℤ) - d := by linarith
    have hda : a₂ - a₁ = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
    rw [hda, mul_zero] at h1; omega
  · have h1 : (L : ℤ) * (a₂ - a₁ - 1) = (r : ℤ) - d - (L : ℤ) := by linarith
    have hda : a₂ - a₁ - 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
    rw [hda, mul_zero] at h1; omega
  · have h1 : (L : ℤ) * (a₂ - a₁ + 1) = -(r : ℤ) - d + (L : ℤ) := by linarith
    have hda : a₂ - a₁ + 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
    rw [hda, mul_zero] at h1; omega
  · have h1 : (L : ℤ) * (a₂ - a₁) = -(r : ℤ) - d := by linarith
    have hda : a₂ - a₁ = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
    rw [hda, mul_zero] at h1; omega

private lemma xy_collision_bounds {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {eh ev : Fin n} {rh rv : ℕ}
    (hzh : q eh 2 = q (finRotate n eh) 2) (hzv : q ev 2 = q (finRotate n ev) 2)
    (hxh : q eh 0 ≠ q (finRotate n eh) 0) (hyv : q ev 1 ≠ q (finRotate n ev) 1)
    (hrh0 : 0 < rh) (hrhL : rh < scaleL n) (hrv0 : 0 < rv) (hrvL : rv < scaleL n)
    (hhv : walkXYAt q eh rh = walkXYAt q ev rv) :
    3 ≤ rh ∧ rh + 3 ≤ scaleL n ∧ 3 ≤ rv ∧ rv + 3 ≤ scaleL n ∧
    q eh 2 ≠ q ev 2 ∧ (3 : ℤ) ∣ (walkXYAt q eh rh).1 ∧ (3 : ℤ) ∣ (walkXYAt q eh rh).2 := by
  have hL3 : (3 : ℤ) ∣ (scaleL n : ℤ) := by unfold scaleL; push_cast; exact ⟨2 * (n : ℤ) + 10, by ring⟩
  have hL48 : 48 ≤ scaleL n := by have := hq.1; unfold scaleL; omega
  have hcv_x : q ev 0 = q (finRotate n ev) 0 := by
    rcases adj_cases (hq.2.2.2 ev) with ⟨_, hy, _⟩ | ⟨hx, _, _⟩ | ⟨_, hy, _⟩
    · exact (hyv hy).elim
    · exact hx
    · exact (hyv hy).elim
  have hch_s : q (finRotate n eh) 0 - q eh 0 = 1 ∨ q (finRotate n eh) 0 - q eh 0 = -1 := by
    rcases adj_cases (hq.2.2.2 eh) with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩
    · rcases abs_cases (q eh 0 - q (finRotate n eh) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · exact (hxh hx).elim
    · exact (hxh hx).elim
  have hcv_s : q (finRotate n ev) 1 - q ev 1 = 1 ∨ q (finRotate n ev) 1 - q ev 1 = -1 := by
    rcases adj_cases (hq.2.2.2 ev) with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩
    · exact (hyv hy).elim
    · rcases abs_cases (q ev 1 - q (finRotate n ev) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · exact (hyv hy).elim
  have hl : walkXYAt q eh rh = (uX n (q eh) + (rh : ℤ) * (q (finRotate n eh) 0 - q eh 0), uY n (q eh)) := by
    unfold walkXYAt; rw [if_neg (not_not.mpr hzh), if_pos hxh]
  have hr : walkXYAt q ev rv = (uX n (q ev), uY n (q ev) + (rv : ℤ) * (q (finRotate n ev) 1 - q ev 1)) := by
    unfold walkXYAt; rw [if_neg (not_not.mpr hzv), if_neg (not_not.mpr hcv_x)]
  rw [hl, hr] at hhv
  have hx := congrArg Prod.fst hhv; have hy := congrArg Prod.snd hhv
  have hzne : q eh 2 ≠ q ev 2 := by
    intro hzsame
    have hx' : (scaleL n : ℤ) * q eh 0 + 3 * q eh 2 + (rh : ℤ) * (q (finRotate n eh) 0 - q eh 0) =
        (scaleL n : ℤ) * q ev 0 + 3 * q eh 2 := by
      simpa [uX, hzsame] using hx
    have hLpos : (0 : ℤ) < (scaleL n : ℤ) := by omega
    have hrhz0 : (0 : ℤ) < (rh : ℤ) := Nat.cast_pos.mpr hrh0
    have hrhzL : (rh : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hrhL
    rcases hch_s with hs | hs
    · rw [hs, mul_one] at hx'
      have h1 : (scaleL n : ℤ) * (q ev 0 - q eh 0) = (rh : ℤ) := by linarith
      have h0 : q ev 0 - q eh 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      rw [h0, mul_zero] at h1; omega
    · rw [hs] at hx'
      have h1 : (scaleL n : ℤ) * (q ev 0 - q eh 0) = -(rh : ℤ) := by linarith
      have h0 : q ev 0 - q eh 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      rw [h0, mul_zero] at h1; omega
  have h3z : 3 ≤ |3 * (q ev 2 - q eh 2)| ∧ |3 * (q ev 2 - q eh 2)| ≤ (scaleL n : ℤ) - 30 := by
    have h1 := abs_z_le_n hq eh; have h2 := abs_z_le_n hq ev
    have hLdef : (scaleL n : ℤ) = 6 * (n : ℤ) + 30 := by unfold scaleL; push_cast; ring
    rcases abs_cases (q ev 2 - q eh 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases (3 * (q ev 2 - q eh 2)) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases (q eh 2) with ⟨h1', _⟩ | ⟨h1', _⟩ <;>
    rcases abs_cases (q ev 2) with ⟨h2', _⟩ | ⟨h2', _⟩ <;> omega
  have hrh_b : 3 ≤ rh ∧ rh + 3 ≤ scaleL n := by
    have hx' : (scaleL n : ℤ) * q eh 0 + (rh : ℤ) * (q (finRotate n eh) 0 - q eh 0) =
        (scaleL n : ℤ) * q ev 0 + 3 * (q ev 2 - q eh 2) := by
      dsimp only [uX] at hx; linarith
    exact bound1D_crossing hL48 hrh0 hrhL hch_s h3z.1 h3z.2 hx'
  have hrv_b : 3 ≤ rv ∧ rv + 3 ≤ scaleL n := by
    have hy' : (scaleL n : ℤ) * q ev 1 + (rv : ℤ) * (q (finRotate n ev) 1 - q ev 1) =
        (scaleL n : ℤ) * q eh 1 + 3 * (q eh 2 - q ev 2) := by
      dsimp only [uY] at hy; linarith
    have hneg : 3 * (q eh 2 - q ev 2) = -(3 * (q ev 2 - q eh 2)) := by ring
    exact bound1D_crossing hL48 hrv0 hrvL hcv_s
      (by rw [hneg, abs_neg]; exact h3z.1) (by rw [hneg, abs_neg]; exact h3z.2) hy'
  refine ⟨hrh_b.1, hrh_b.2, hrv_b.1, hrv_b.2, hzne, ?_, ?_⟩
  · dsimp only at hx; rw [hl]; dsimp only; rw [hx]; unfold uX; exact dvd_add (dvd_mul_of_dvd_left hL3 _) (dvd_mul_right 3 _)
  · rw [hl]; dsimp only; unfold uY; exact dvd_add (dvd_mul_of_dvd_left hL3 _) (dvd_mul_right 3 _)

private lemma same_x_collision {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {e₁ e₂ : Fin n} {r₁ r₂ : ℕ}
    (hz₁ : q e₁ 2 = q (finRotate n e₁) 2) (hz₂ : q e₂ 2 = q (finRotate n e₂) 2)
    (hx₁ : |q e₁ 0 - q (finRotate n e₁) 0| = 1) (hy₁ : q e₁ 1 = q (finRotate n e₁) 1)
    (hx₂ : |q e₂ 0 - q (finRotate n e₂) 0| = 1) (hy₂ : q e₂ 1 = q (finRotate n e₂) 1)
    (hr₁0 : 0 < r₁) (hr₁L : r₁ < scaleL n) (hr₂0 : 0 < r₂) (hr₂L : r₂ < scaleL n)
    (hat : walkXYAt q e₁ r₁ = walkXYAt q e₂ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  have hne1 : q e₁ 0 ≠ q (finRotate n e₁) 0 := by rcases abs_cases (q e₁ 0 - q (finRotate n e₁) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hne2 : q e₂ 0 ≠ q (finRotate n e₂) 0 := by rcases abs_cases (q e₂ 0 - q (finRotate n e₂) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  unfold walkXYAt at hat
  rw [if_neg (not_not.mpr hz₁), if_pos hne1, if_neg (not_not.mpr hz₂), if_pos hne2] at hat
  obtain ⟨hb_eq, hz_eq⟩ := uY_eq_uY hq (congrArg Prod.snd hat)
  have hx := congrArg Prod.fst hat; unfold uX at hx; rw [hz_eq] at hx
  have hLpos : (0 : ℤ) < (scaleL n : ℤ) := by unfold scaleL; omega
  have hr1z0 : (0 : ℤ) < (r₁ : ℤ) := Nat.cast_pos.mpr hr₁0
  have hr1zL : (r₁ : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr₁L
  have hr2z0 : (0 : ℤ) < (r₂ : ℤ) := Nat.cast_pos.mpr hr₂0
  have hr2zL : (r₂ : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr₂L
  have hs1 : q (finRotate n e₁) 0 - q e₁ 0 = 1 ∨ q (finRotate n e₁) 0 - q e₁ 0 = -1 := by
    rcases abs_cases (q e₁ 0 - q (finRotate n e₁) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hs2 : q (finRotate n e₂) 0 - q e₂ 0 = 1 ∨ q (finRotate n e₂) 0 - q e₂ 0 = -1 := by
    rcases abs_cases (q e₂ 0 - q (finRotate n e₂) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have he12 : e₁ = e₂ := by
    apply same_undir_edge hq
    rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2
    · have h1 : (scaleL n : ℤ) * (q e₁ 0 - q e₂ 0) = (r₂ : ℤ) - (r₁ : ℤ) := by rw [hs1, hs2] at hx; linarith
      have h0 : q e₁ 0 - q e₂ 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inl ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 0 - q e₂ 0 + 1) = (scaleL n : ℤ) - (r₁ : ℤ) - (r₂ : ℤ) := by rw [hs1, hs2] at hx; linarith
      have h0 : q e₁ 0 - q e₂ 0 + 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inr ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 0 - q e₂ 0 - 1) = (r₁ : ℤ) + (r₂ : ℤ) - (scaleL n : ℤ) := by rw [hs1, hs2] at hx; linarith
      have h0 : q e₁ 0 - q e₂ 0 - 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inr ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 0 - q e₂ 0) = (r₁ : ℤ) - (r₂ : ℤ) := by rw [hs1, hs2] at hx; linarith
      have h0 : q e₁ 0 - q e₂ 0 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inl ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
  subst he12
  exact ⟨rfl, by rcases hs1 with hs1 | hs1 <;> (rw [hs1] at hx; omega)⟩

private lemma same_y_collision {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {e₁ e₂ : Fin n} {r₁ r₂ : ℕ}
    (hz₁ : q e₁ 2 = q (finRotate n e₁) 2) (hz₂ : q e₂ 2 = q (finRotate n e₂) 2)
    (hx₁ : q e₁ 0 = q (finRotate n e₁) 0) (hy₁ : |q e₁ 1 - q (finRotate n e₁) 1| = 1)
    (hx₂ : q e₂ 0 = q (finRotate n e₂) 0) (hy₂ : |q e₂ 1 - q (finRotate n e₂) 1| = 1)
    (hr₁0 : 0 < r₁) (hr₁L : r₁ < scaleL n) (hr₂0 : 0 < r₂) (hr₂L : r₂ < scaleL n)
    (hat : walkXYAt q e₁ r₁ = walkXYAt q e₂ r₂) : e₁ = e₂ ∧ r₁ = r₂ := by
  unfold walkXYAt at hat
  rw [if_neg (not_not.mpr hz₁), if_neg (not_not.mpr hx₁),
      if_neg (not_not.mpr hz₂), if_neg (not_not.mpr hx₂)] at hat
  obtain ⟨ha_eq, hz_eq⟩ := uX_eq_uX hq (congrArg Prod.fst hat)
  have hy := congrArg Prod.snd hat; unfold uY at hy; rw [hz_eq] at hy
  have hLpos : (0 : ℤ) < (scaleL n : ℤ) := by unfold scaleL; omega
  have hr1z0 : (0 : ℤ) < (r₁ : ℤ) := Nat.cast_pos.mpr hr₁0
  have hr1zL : (r₁ : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr₁L
  have hr2z0 : (0 : ℤ) < (r₂ : ℤ) := Nat.cast_pos.mpr hr₂0
  have hr2zL : (r₂ : ℤ) < (scaleL n : ℤ) := Nat.cast_lt.mpr hr₂L
  have hs1 : q (finRotate n e₁) 1 - q e₁ 1 = 1 ∨ q (finRotate n e₁) 1 - q e₁ 1 = -1 := by
    rcases abs_cases (q e₁ 1 - q (finRotate n e₁) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hs2 : q (finRotate n e₂) 1 - q e₂ 1 = 1 ∨ q (finRotate n e₂) 1 - q e₂ 1 = -1 := by
    rcases abs_cases (q e₂ 1 - q (finRotate n e₂) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have he12 : e₁ = e₂ := by
    apply same_undir_edge hq
    rcases hs1 with hs1 | hs1 <;> rcases hs2 with hs2 | hs2
    · have h1 : (scaleL n : ℤ) * (q e₁ 1 - q e₂ 1) = (r₂ : ℤ) - (r₁ : ℤ) := by rw [hs1, hs2] at hy; linarith
      have h0 : q e₁ 1 - q e₂ 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inl ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 1 - q e₂ 1 + 1) = (scaleL n : ℤ) - (r₁ : ℤ) - (r₂ : ℤ) := by rw [hs1, hs2] at hy; linarith
      have h0 : q e₁ 1 - q e₂ 1 + 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inr ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 1 - q e₂ 1 - 1) = (r₁ : ℤ) + (r₂ : ℤ) - (scaleL n : ℤ) := by rw [hs1, hs2] at hy; linarith
      have h0 : q e₁ 1 - q e₂ 1 - 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inr ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
    · have h1 : (scaleL n : ℤ) * (q e₁ 1 - q e₂ 1) = (r₁ : ℤ) - (r₂ : ℤ) := by rw [hs1, hs2] at hy; linarith
      have h0 : q e₁ 1 - q e₂ 1 = 0 := mul_eq_zero_of_abs_lt h1 hLpos (by omega) (by omega)
      exact .inl ⟨fin3_eq (by omega) (by omega) (by omega), fin3_eq (by omega) (by omega) (by omega)⟩
  subst he12
  exact ⟨rfl, by rcases hs1 with hs1 | hs1 <;> (rw [hs1] at hy; omega)⟩

private lemma walk_collision_class {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k₁ k₂ : Fin (walkLen q)} (hne : k₁ ≠ k₂) (heq : walkXY q k₁.val = walkXY q k₂.val) :
    let e₁ : Fin n := ⟨walkEdge q k₁.val, (walkEdge_spec k₁.isLt).1⟩
    let e₂ : Fin n := ⟨walkEdge q k₂.val, (walkEdge_spec k₂.isLt).1⟩
    ((q e₁ 0 ≠ q (finRotate n e₁) 0 ∧ q e₂ 1 ≠ q (finRotate n e₂) 1) ∨
     (q e₁ 1 ≠ q (finRotate n e₁) 1 ∧ q e₂ 0 ≠ q (finRotate n e₂) 0)) ∧
    3 ≤ walkOff q k₁.val ∧ walkOff q k₁.val + 3 ≤ scaleL n ∧
    3 ≤ walkOff q k₂.val ∧ walkOff q k₂.val + 3 ≤ scaleL n ∧
    q e₁ 2 ≠ q e₂ 2 ∧
    (3 : ℤ) ∣ (walkXY q k₁.val).1 ∧ (3 : ℤ) ∣ (walkXY q k₁.val).2 := by
  obtain ⟨he₁_lt, hk₁_eq, hr₁_lt⟩ := walkEdge_spec k₁.isLt
  obtain ⟨he₂_lt, hk₂_eq, hr₂_lt⟩ := walkEdge_spec k₂.isLt
  set e₁ : Fin n := ⟨walkEdge q k₁.val, he₁_lt⟩
  set e₂ : Fin n := ⟨walkEdge q k₂.val, he₂_lt⟩
  set r₁ := walkOff q k₁.val
  set r₂ := walkOff q k₂.val
  have hxy₁ : walkXY q k₁.val = walkXYAt q e₁ r₁ := by unfold walkXY; rw [dif_pos he₁_lt]
  have hxy₂ : walkXY q k₂.val = walkXYAt q e₂ r₂ := by unfold walkXY; rw [dif_pos he₂_lt]
  have hat : walkXYAt q e₁ r₁ = walkXYAt q e₂ r₂ := hxy₁.symm.trans (heq.trans hxy₂)
  have hne_pair : ¬ (e₁ = e₂ ∧ r₁ = r₂) := by
    rintro ⟨he, hr⟩; apply hne; apply Fin.ext
    have hev : walkEdge q k₁.val = walkEdge q k₂.val := congrArg Fin.val he
    rw [← hk₁_eq, ← hk₂_eq, hev, hr]
  have hr₁_pos : 0 < r₁ := by
    by_contra h0; have hr0 : r₁ = 0 := by omega
    rw [hr0] at hat; exact hne_pair (by obtain ⟨a, b⟩ := orig_vert_unique hq hr₂_lt hat; exact ⟨a, by omega⟩)
  have hr₂_pos : 0 < r₂ := by
    by_contra h0; have hr0 : r₂ = 0 := by omega
    rw [hr0] at hat; exact hne_pair (by obtain ⟨a, b⟩ := orig_vert_unique hq hr₁_lt hat.symm; exact ⟨a.symm, by omega⟩)
  have hz₁_eq : q e₁ 2 = q (finRotate n e₁) 2 := by
    by_contra hz
    have hr6 : r₁ < 6 := by have h := hr₁_lt; unfold edgeLen at h; rw [dif_pos he₁_lt, if_pos hz] at h; exact h
    exact hne_pair (stair_interior_unique hq hz (by omega) (by omega) hr₂_lt hat)
  have hz₂_eq : q e₂ 2 = q (finRotate n e₂) 2 := by
    by_contra hz
    have hr6 : r₂ < 6 := by have h := hr₂_lt; unfold edgeLen at h; rw [dif_pos he₂_lt, if_pos hz] at h; exact h
    have ⟨a, b⟩ := stair_interior_unique hq hz (by omega) (by omega) hr₁_lt hat.symm
    exact hne_pair ⟨a.symm, b.symm⟩
  have hr₁_L : r₁ < scaleL n := by
    have h := hr₁_lt; unfold edgeLen at h; rw [dif_pos he₁_lt, if_neg (not_not.mpr hz₁_eq)] at h; exact h
  have hr₂_L : r₂ < scaleL n := by
    have h := hr₂_lt; unfold edgeLen at h; rw [dif_pos he₂_lt, if_neg (not_not.mpr hz₂_eq)] at h; exact h
  rcases adj_cases (hq.2.2.2 e₁) with ⟨hx₁, hy₁, _⟩ | ⟨hx₁, hy₁, _⟩ | ⟨_, _, hz1⟩ <;>
  rcases adj_cases (hq.2.2.2 e₂) with ⟨hx₂, hy₂, _⟩ | ⟨hx₂, hy₂, _⟩ | ⟨_, _, hz2⟩
  · exact (hne_pair (same_x_collision hq hz₁_eq hz₂_eq hx₁ hy₁ hx₂ hy₂ hr₁_pos hr₁_L hr₂_pos hr₂_L hat)).elim
  · have hne1 : q e₁ 0 ≠ q (finRotate n e₁) 0 := by rcases abs_cases (q e₁ 0 - q (finRotate n e₁) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hne2 : q e₂ 1 ≠ q (finRotate n e₂) 1 := by rcases abs_cases (q e₂ 1 - q (finRotate n e₂) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := xy_collision_bounds hq hz₁_eq hz₂_eq hne1 hne2 hr₁_pos hr₁_L hr₂_pos hr₂_L hat
    exact ⟨.inl ⟨hne1, hne2⟩, h1, h2, h3, h4, h5, hxy₁ ▸ h6, hxy₁ ▸ h7⟩
  · rw [hz₂_eq, sub_self, abs_zero] at hz2; omega
  · have hne1 : q e₁ 1 ≠ q (finRotate n e₁) 1 := by rcases abs_cases (q e₁ 1 - q (finRotate n e₁) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hne2 : q e₂ 0 ≠ q (finRotate n e₂) 0 := by rcases abs_cases (q e₂ 0 - q (finRotate n e₂) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := xy_collision_bounds hq hz₂_eq hz₁_eq hne2 hne1 hr₂_pos hr₂_L hr₁_pos hr₁_L hat.symm
    exact ⟨.inr ⟨hne1, hne2⟩, h3, h4, h1, h2, h5.symm, (hxy₁.trans hat) ▸ h6, (hxy₁.trans hat) ▸ h7⟩
  · exact (hne_pair (same_y_collision hq hz₁_eq hz₂_eq hx₁ hy₁ hx₂ hy₂ hr₁_pos hr₁_L hr₂_pos hr₂_L hat)).elim
  · rw [hz₂_eq, sub_self, abs_zero] at hz2; omega
  · rw [hz₁_eq, sub_self, abs_zero] at hz1; omega
  · rw [hz₁_eq, sub_self, abs_zero] at hz1; omega
  · rw [hz₁_eq, sub_self, abs_zero] at hz1; omega

private lemma walk_no_triple {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {a b c : Fin (walkLen q)} (hab : a ≠ b) (heq1 : walkXY q a.val = walkXY q b.val)
    (heq2 : walkXY q c.val = walkXY q a.val) : c = a ∨ c = b := by
  by_contra h; push Not at h
  have h1 := (walk_collision_class hq hab heq1).1
  have h2 := (walk_collision_class hq h.1 heq2).1
  have h3 := (walk_collision_class hq h.2 (heq2.trans heq1)).1
  have hnot_both : ∀ i : Fin n, ¬ (q i 0 ≠ q (finRotate n i) 0 ∧ q i 1 ≠ q (finRotate n i) 1) := by
    intro i ⟨h0, h1'⟩
    rcases adj_cases (hq.2.2.2 i) with ⟨_, hy, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩
    · exact h1' hy
    · exact h0 hx
    · exact h0 hx
  rcases h1 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
  · rcases h2 with ⟨hc0, ha1⟩ | ⟨hc1, _⟩
    · exact hnot_both _ ⟨ha0, ha1⟩
    · rcases h3 with ⟨hc0, _⟩ | ⟨_, hb0⟩
      · exact hnot_both _ ⟨hc0, hc1⟩
      · exact hnot_both _ ⟨hb0, hb1⟩
  · rcases h2 with ⟨hc0, _⟩ | ⟨hc1, ha0⟩
    · rcases h3 with ⟨_, hb1⟩ | ⟨hc1, _⟩
      · exact hnot_both _ ⟨hb0, hb1⟩
      · exact hnot_both _ ⟨hc0, hc1⟩
    · exact hnot_both _ ⟨ha0, ha1⟩

private lemma walk_double_bounds {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k₁ k₂ : Fin (walkLen q)} (hne : k₁ ≠ k₂) (heq : walkXY q k₁.val = walkXY q k₂.val) :
    3 ≤ k₁.val ∧ k₁.val + 3 ≤ walkLen q := by
  have hc := walk_collision_class hq hne heq
  obtain ⟨he_lt, hk_eq, _⟩ := walkEdge_spec k₁.isLt
  have hr1 : 3 ≤ walkOff q k₁.val := hc.2.1
  have hr2 : walkOff q k₁.val + 3 ≤ scaleL n := hc.2.2.1
  have hzeq : q ⟨walkEdge q k₁.val, he_lt⟩ 2 = q (finRotate n ⟨walkEdge q k₁.val, he_lt⟩) 2 := by
    rcases hc.1 with ⟨hx, _⟩ | ⟨hy, _⟩ <;>
    rcases adj_cases (hq.2.2.2 ⟨walkEdge q k₁.val, he_lt⟩) with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨hx0, hy0, _⟩
    · exact hz
    · exact hz
    · exact (hx hx0).elim
    · exact hz
    · exact hz
    · exact (hy hy0).elim
  have hlen : edgeLen q (walkEdge q k₁.val) = scaleL n := by
    unfold edgeLen; rw [dif_pos he_lt, if_neg (not_not.mpr hzeq)]
  have htop : psum (edgeLen q) (walkEdge q k₁.val + 1) ≤ walkLen q :=
    psum_mono (edgeLen q) (by omega)
  simp only [psum, hlen] at htop; omega

private lemma isHCross_iff {n : ℕ} {q : Fin n → Fin 3 → ℤ} {k : ℕ} :
    isHCross q k = true ↔
      k < walkLen q ∧
      ∃ hk : walkEdge q k < n,
        q ⟨walkEdge q k, hk⟩ 0 ≠ q (finRotate n ⟨walkEdge q k, hk⟩) 0 ∧
        ∃ k' < walkLen q, k' ≠ k ∧ walkXY q k' = walkXY q k := by
  unfold isHCross isOnXEdge
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range]
  constructor
  · rintro ⟨⟨hkL, hxe⟩, k', hk'L, hne, heq⟩
    by_cases he : walkEdge q k < n
    · rw [dif_pos he, decide_eq_true_eq] at hxe
      exact ⟨hkL, he, hxe, k', hk'L, hne, heq⟩
    · rw [dif_neg he] at hxe; exact Bool.noConfusion hxe
  · rintro ⟨hkL, he, hx, k', hk'L, hne, heq⟩
    refine ⟨⟨hkL, ?_⟩, k', hk'L, hne, heq⟩
    rw [dif_pos he, decide_eq_true_eq]; exact hx

private lemma hCross_sep {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k₁ k₂ : ℕ} (h1 : isHCross q k₁ = true) (h2 : isHCross q k₂ = true) (hlt : k₁ < k₂) :
    k₁ + 3 ≤ k₂ := by
  obtain ⟨hk₁L, he₁, hx₁, k₁', hk₁'L, hne₁, heq₁⟩ := isHCross_iff.mp h1
  obtain ⟨hk₂L, he₂, hx₂, k₂', hk₂'L, hne₂, heq₂⟩ := isHCross_iff.mp h2
  have hc₁ := walk_collision_class hq (k₁ := ⟨k₁, hk₁L⟩) (k₂ := ⟨k₁', hk₁'L⟩)
    (fun h => hne₁ (congrArg Fin.val h).symm) heq₁.symm
  have hc₂ := walk_collision_class hq (k₁ := ⟨k₂, hk₂L⟩) (k₂ := ⟨k₂', hk₂'L⟩)
    (fun h => hne₂ (congrArg Fin.val h).symm) heq₂.symm
  obtain ⟨_, hk₁_eq, _⟩ := walkEdge_spec hk₁L
  obtain ⟨_, hk₂_eq, _⟩ := walkEdge_spec hk₂L
  have hz₁ : q ⟨walkEdge q k₁, he₁⟩ 2 = q (finRotate n ⟨walkEdge q k₁, he₁⟩) 2 := by
    rcases adj_cases (hq.2.2.2 ⟨walkEdge q k₁, he₁⟩) with ⟨_, _, hz⟩ | ⟨hx0, _, _⟩ | ⟨hx0, _, _⟩
    · exact hz
    · exact (hx₁ hx0).elim
    · exact (hx₁ hx0).elim
  have hlen₁ : edgeLen q (walkEdge q k₁) = scaleL n := by
    unfold edgeLen; rw [dif_pos he₁, if_neg (not_not.mpr hz₁)]
  rcases lt_trichotomy (walkEdge q k₁) (walkEdge q k₂) with he_lt | he_eq | he_gt
  · have hmono := psum_mono (edgeLen q) (show walkEdge q k₁ + 1 ≤ walkEdge q k₂ by omega)
    simp only [psum, hlen₁] at hmono
    have hr₁ := hc₁.2.2.1; have hr₂ := hc₂.2.1; dsimp only at hr₁ hr₂; omega
  · have h3_1 : (3 : ℤ) ∣ (walkXY q k₁).1 := hc₁.2.2.2.2.2.2.1
    have h3_2 : (3 : ℤ) ∣ (walkXY q k₂).1 := hc₂.2.2.2.2.2.2.1
    have hxy₁ : (walkXY q k₁).1 = uX n (q ⟨walkEdge q k₁, he₁⟩) +
        (walkOff q k₁ : ℤ) * (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0) := by
      unfold walkXY; rw [dif_pos he₁]; unfold walkXYAt; rw [if_neg (not_not.mpr hz₁), if_pos hx₁]
    have hxy₂ : (walkXY q k₂).1 = uX n (q ⟨walkEdge q k₁, he₁⟩) +
        (walkOff q k₂ : ℤ) * (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0) := by
      unfold walkXY; rw [dif_pos he₂]
      simp only [show (⟨walkEdge q k₂, he₂⟩ : Fin n) = ⟨walkEdge q k₁, he₁⟩ from Fin.ext he_eq.symm]
      unfold walkXYAt; rw [if_neg (not_not.mpr hz₁), if_pos hx₁]
    have hdiff_dvd : (3 : ℤ) ∣ ((walkOff q k₂ : ℤ) - (walkOff q k₁ : ℤ)) *
        (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0) := by
      have hsub := dvd_sub h3_2 h3_1
      rw [hxy₁, hxy₂] at hsub
      rwa [show (uX n (q ⟨walkEdge q k₁, he₁⟩) + (walkOff q k₂ : ℤ) * (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0)) -
                (uX n (q ⟨walkEdge q k₁, he₁⟩) + (walkOff q k₁ : ℤ) * (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0)) =
                ((walkOff q k₂ : ℤ) - (walkOff q k₁ : ℤ)) * (q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0) by ring] at hsub
    have hs : q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0 = 1 ∨
        q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0 - q ⟨walkEdge q k₁, he₁⟩ 0 = -1 := by
      rcases adj_cases (hq.2.2.2 ⟨walkEdge q k₁, he₁⟩) with ⟨hx, _, _⟩ | ⟨hx0, _, _⟩ | ⟨hx0, _, _⟩
      · rcases abs_cases (q ⟨walkEdge q k₁, he₁⟩ 0 - q (finRotate n ⟨walkEdge q k₁, he₁⟩) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · exact (hx₁ hx0).elim
      · exact (hx₁ hx0).elim
    rw [he_eq] at hk₁_eq
    rcases hs with hs | hs <;> (rw [hs] at hdiff_dvd; rcases hdiff_dvd with ⟨t, ht⟩; omega)
  · have hmono := psum_mono (edgeLen q) (show walkEdge q k₂ + 1 ≤ walkEdge q k₁ by omega)
    have hlt2 := (walkEdge_spec hk₂L).2.2
    simp only [psum] at hmono; omega

private lemma walk_edge_unique {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (a b : Fin (walkLen q))
    (h : (walkXY q a.val = walkXY q b.val ∧
          walkXY q (finRotate (walkLen q) a).val = walkXY q (finRotate (walkLen q) b).val) ∨
         (walkXY q a.val = walkXY q (finRotate (walkLen q) b).val ∧
          walkXY q (finRotate (walkLen q) a).val = walkXY q b.val)) : a = b := by
  have hnot_both3 : ∀ u : Fin (walkLen q),
      ¬ ((3 : ℤ) ∣ (walkXY q u.val).1 ∧ (3 : ℤ) ∣ (walkXY q u.val).2 ∧
         (3 : ℤ) ∣ (walkXY q (finRotate (walkLen q) u).val).1 ∧
         (3 : ℤ) ∣ (walkXY q (finRotate (walkLen q) u).val).2) := by
    intro u ⟨h1, h2, h3, h4⟩
    have hst := walkXY_step hq u
    rcases dvd_sub h1 h3 with ⟨t1, ht1⟩; rcases dvd_sub h2 h4 with ⟨t2, ht2⟩
    rw [ht1, ht2] at hst
    rcases abs_cases (3 * t1) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;>
    rcases abs_cases (3 * t2) with ⟨ha2, _⟩ | ⟨ha2, _⟩ <;> omega
  have hno_backtrack : ∀ u : Fin (walkLen q),
      walkXY q (finRotate (walkLen q) (finRotate (walkLen q) u)).val ≠ walkXY q u.val := by
    intro u heq
    have hM18 := walkLen_ge_18 hq
    have hne2 : finRotate (walkLen q) (finRotate (walkLen q) u) ≠ u := by
      intro h; have hv := congrArg Fin.val h
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next u with h1 | ⟨h1, _⟩ <;>
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next (finRotate (walkLen q) u) with h2 | ⟨h2, _⟩ <;> omega
    have hc := walk_collision_class hq hne2 heq
    have hdb := walk_double_bounds hq hne2.symm heq.symm
    obtain ⟨he_lt, hu_eq, _⟩ := walkEdge_spec u.isLt
    set e : Fin n := ⟨walkEdge q u.val, he_lt⟩
    set r := walkOff q u.val
    have hzeq : q e 2 = q (finRotate n e) 2 := by
      rcases hc.1 with ⟨_, hy⟩ | ⟨_, hx⟩ <;>
      rcases adj_cases (hq.2.2.2 e) with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨hx0, hy0, _⟩
      · exact hz
      · exact hz
      · exact (hy hy0).elim
      · exact hz
      · exact hz
      · exact (hx hx0).elim
    have hlen : edgeLen q e.val = scaleL n := by
      unfold edgeLen; rw [dif_pos he_lt, if_neg (not_not.mpr hzeq)]
    have hr2 : r + 2 < edgeLen q e.val := by have := hc.2.2.2.2.1; rw [hlen]; omega
    have hrot2 : (finRotate (walkLen q) (finRotate (walkLen q) u)).val = psum (edgeLen q) e.val + (r + 2) := by
      have h1 : (finRotate (walkLen q) u).val = u.val + 1 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next u with h | ⟨_, h⟩
        · exact h
        · omega
      have h2 : (finRotate (walkLen q) (finRotate (walkLen q) u)).val = (finRotate (walkLen q) u).val + 1 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next (finRotate (walkLen q) u) with h | ⟨_, h⟩
        · exact h
        · omega
      dsimp only [e, r]; omega
    have hxy_u : walkXY q u.val = walkXYAt q e r := by unfold walkXY; rw [dif_pos he_lt]
    have hxy_u2 : walkXY q (finRotate (walkLen q) (finRotate (walkLen q) u)).val = walkXYAt q e (r + 2) := by
      rw [hrot2]; exact (walk_at_psum q e hr2).2.2.1
    rw [hxy_u, hxy_u2] at heq
    simp only [walkXYAt, if_neg (not_not.mpr hzeq)] at heq
    split_ifs at heq with hx0
    · have h0 := congrArg Prod.fst heq; dsimp only at h0
      have : (2 : ℤ) * (q (finRotate n e) 0 - q e 0) = 0 := by push_cast at h0; linarith
      omega
    · have h1 := congrArg Prod.snd heq; dsimp only at h1
      have hy0 : q e 1 ≠ q (finRotate n e) 1 := by
        rcases adj_cases (hq.2.2.2 e) with ⟨hx', _, _⟩ | ⟨_, hy', _⟩ | ⟨_, _, hz'⟩
        · exact (hx0 (by rcases abs_cases (q e 0 - q (finRotate n e) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)).elim
        · rcases abs_cases (q e 1 - q (finRotate n e) 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · rw [hzeq, sub_self, abs_zero] at hz'; omega
      have : (2 : ℤ) * (q (finRotate n e) 1 - q e 1) = 0 := by push_cast at h1; linarith
      omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_contra hne
    have hne' : finRotate (walkLen q) a ≠ finRotate (walkLen q) b := fun he => hne ((finRotate (walkLen q)).injective he)
    have hc1 := walk_collision_class hq hne h1
    have hc2 := walk_collision_class hq hne' h2
    exact hnot_both3 a ⟨hc1.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2, hc2.2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.2⟩
  · by_cases h1eq : a = finRotate (walkLen q) b
    · rw [h1eq] at h2; exact (hno_backtrack b h2).elim
    · by_cases h2eq : finRotate (walkLen q) a = b
      · rw [← h2eq] at h1; exact (hno_backtrack a h1.symm).elim
      · have hc1 := walk_collision_class hq h1eq h1
        have hc2 := walk_collision_class hq h2eq h2
        exact (hnot_both3 a ⟨hc1.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2, hc2.2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.2⟩).elim

/-! ### Section 5: Bridge Structure, Lifted Polygon `liftX`, and `(P1)-(P6)` -/

private lemma partnerIdx_spec {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k k' : ℕ} (hk : k < walkLen q) (hk' : k' < walkLen q)
    (hne : k' ≠ k) (heq : walkXY q k' = walkXY q k) :
    partnerIdx q k = k' := by
  unfold partnerIdx
  cases hf : (List.range (walkLen q)).find? (fun k' => decide (k' ≠ k ∧ walkXY q k' = walkXY q k)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf k' (List.mem_range.mpr hk')
    simp [hne, heq] at hnone
  | some p =>
    simp only [Option.getD_some]
    have hp_lt : p < walkLen q := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp_pr_b := List.find?_some hf
    have hp_pr : p ≠ k ∧ walkXY q p = walkXY q k := of_decide_eq_true hp_pr_b
    rcases walk_no_triple hq (a := ⟨k, hk⟩) (b := ⟨k', hk'⟩) (c := ⟨p, hp_lt⟩)
      (fun h => hne (congrArg Fin.val h).symm) heq.symm hp_pr.2 with h | h
    · exact (hp_pr.1 (congrArg Fin.val h)).elim
    · exact congrArg Fin.val h

private lemma bSign_pm {n : ℕ} (q : Fin n → Fin 3 → ℤ) (k : ℕ) :
    bSign q k = 1 ∨ bSign q k = -1 := by
  unfold bSign; split_ifs <;> simp

private lemma isHCross_bounds {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k : ℕ} (hk : isHCross q k = true) :
    3 ≤ k ∧ k + 3 ≤ walkLen q ∧
    isHCross q (k - 1) = false ∧ isHCross q (k + 1) = false ∧
    (k ≥ 2 → isHCross q (k - 2) = false) ∧ isHCross q (k + 2) = false ∧
    partnerIdx q k < walkLen q ∧ partnerIdx q k ≠ k ∧
    walkXY q (partnerIdx q k) = walkXY q k ∧
    isHCross q (partnerIdx q k) = false ∧
    isHCross q (partnerIdx q k - 1) = false ∧
    isHCross q (partnerIdx q k + 1) = false := by
  obtain ⟨hkL, he, hx, k', hk'L, hne, heq⟩ := isHCross_iff.mp hk
  have hp : partnerIdx q k = k' := partnerIdx_spec hq hkL hk'L hne heq
  have hdb := walk_double_bounds hq (k₁ := ⟨k, hkL⟩) (k₂ := ⟨k', hk'L⟩)
    (fun h => hne (congrArg Fin.val h).symm) heq.symm
  have hdb' := walk_double_bounds hq (k₁ := ⟨k', hk'L⟩) (k₂ := ⟨k, hkL⟩)
    (fun h => hne (congrArg Fin.val h)) heq
  have hc := walk_collision_class hq (k₁ := ⟨k, hkL⟩) (k₂ := ⟨k', hk'L⟩)
    (fun h => hne (congrArg Fin.val h).symm) heq.symm
  dsimp only at hdb hdb' hc
  have hm1 : isHCross q (k - 1) = false := by
    by_contra h; have h' := Bool.eq_true_of_not_eq_false h
    have := hCross_sep hq h' hk (by omega); omega
  have hp1 : isHCross q (k + 1) = false := by
    by_contra h; have h' := Bool.eq_true_of_not_eq_false h
    have := hCross_sep hq hk h' (by omega); omega
  have hm2 : k ≥ 2 → isHCross q (k - 2) = false := fun _ => by
    by_contra h; have h' := Bool.eq_true_of_not_eq_false h
    have := hCross_sep hq h' hk (by omega); omega
  have hp2 : isHCross q (k + 2) = false := by
    by_contra h; have h' := Bool.eq_true_of_not_eq_false h
    have := hCross_sep hq hk h' (by omega); omega
  -- `k'` is on a `y`-edge with `3 ≤ r' ≤ L - 3`, so `k' - 1`, `k'`, `k' + 1` are all on that `y`-edge!
  obtain ⟨he'_lt, hk'_eq, _⟩ := walkEdge_spec hk'L
  have hy' : q ⟨walkEdge q k', he'_lt⟩ 1 ≠ q (finRotate n ⟨walkEdge q k', he'_lt⟩) 1 := by
    rcases hc.1 with ⟨_, hy⟩ | ⟨hy1, _⟩
    · exact hy
    · exfalso
      rcases adj_cases (hq.2.2.2 ⟨walkEdge q k, he⟩) with ⟨_, hy0, _⟩ | ⟨hx0, _, _⟩ | ⟨hx0, _, _⟩
      · exact hy1 hy0
      · exact hx hx0
      · exact hx hx0
  have hx'_eq : q ⟨walkEdge q k', he'_lt⟩ 0 = q (finRotate n ⟨walkEdge q k', he'_lt⟩) 0 := by
    rcases adj_cases (hq.2.2.2 ⟨walkEdge q k', he'_lt⟩) with ⟨_, hy0, _⟩ | ⟨hx0, _, _⟩ | ⟨_, hy0, _⟩
    · exact (hy' hy0).elim
    · exact hx0
    · exact (hy' hy0).elim
  have hz'_eq : q ⟨walkEdge q k', he'_lt⟩ 2 = q (finRotate n ⟨walkEdge q k', he'_lt⟩) 2 := by
    rcases adj_cases (hq.2.2.2 ⟨walkEdge q k', he'_lt⟩) with ⟨_, hy0, _⟩ | ⟨_, _, hz0⟩ | ⟨_, hy0, _⟩
    · exact (hy' hy0).elim
    · exact hz0
    · exact (hy' hy0).elim
  have hlen' : edgeLen q (walkEdge q k') = scaleL n := by
    unfold edgeLen; rw [dif_pos he'_lt, if_neg (not_not.mpr hz'_eq)]
  have hnot_onX : ∀ j, walkEdge q j = walkEdge q k' → isHCross q j = false := fun j hj => by
    by_contra h
    obtain ⟨_, hje, hjx, _⟩ := isHCross_iff.mp (Bool.eq_true_of_not_eq_false h)
    have hfin : (⟨walkEdge q j, hje⟩ : Fin n) = ⟨walkEdge q k', he'_lt⟩ := Fin.ext hj
    rw [hfin] at hjx; exact hjx hx'_eq
  have he_m1 : walkEdge q (k' - 1) = walkEdge q k' := by
    have hsub : k' - 1 = psum (edgeLen q) (walkEdge q k') + (walkOff q k' - 1) := by
      have := hc.2.2.2.1; omega
    rw [hsub]; exact psumIdxAux_eq (edgeLen q) he'_lt (by have := hc.2.2.2.2.1; rw [hlen']; omega)
  have he_p1 : walkEdge q (k' + 1) = walkEdge q k' := by
    have hsub : k' + 1 = psum (edgeLen q) (walkEdge q k') + (walkOff q k' + 1) := by omega
    rw [hsub]; exact psumIdxAux_eq (edgeLen q) he'_lt (by have := hc.2.2.2.2.1; rw [hlen']; omega)
  rw [hp]
  exact ⟨hdb.1, hdb.2, hm1, hp1, hm2, hp2, hk'L, hne, heq,
    hnot_onX k' rfl, hnot_onX (k' - 1) he_m1, hnot_onX (k' + 1) he_p1⟩

private lemma vertCount_cases {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) (k : ℕ) :
    (vertCount q k = 1 ∨ vertCount q k = 2) ∧
    (vertCount q k = 1 → zStartInt q k = zEndInt q k) ∧
    (vertCount q k = 2 → (zStartInt q k = 0 ∧ |zEndInt q k| = 1) ∨
                         (|zStartInt q k| = 1 ∧ zEndInt q k = 0)) := by
  have habs_bs : ∀ j, |bSign q j| = 1 := fun j => by rcases bSign_pm q j with h | h <;> simp [h]
  by_cases h1 : isHCross q (k + 1) = true
  · have hb := isHCross_bounds hq h1
    have h0 : isHCross q k = false := by simpa [Nat.add_sub_cancel] using hb.2.2.1
    have hm : (decide (0 < k) && isHCross q (k - 1)) = false := by
      by_cases hk0 : 0 < k
      · have hkm : isHCross q (k - 1) = false := by
          have := hb.2.2.2.2.1 (by omega)
          rwa [show k + 1 - 2 = k - 1 by omega] at this
        simp [hk0, hkm]
      · simp [hk0]
    have hvc : vertCount q k = 2 := by simp [vertCount, h1]
    have hzs : zStartInt q k = 0 := by simp [zStartInt, h0, hm]
    have hze : zEndInt q k = bSign q (k + 1) := by simp [zEndInt, h0, h1]
    rw [hvc, hzs, hze]
    exact ⟨.inr rfl, by omega, fun _ => .inl ⟨rfl, habs_bs _⟩⟩
  · have h1f : isHCross q (k + 1) = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : 0 < k ∧ isHCross q (k - 1) = true
    · have hb := isHCross_bounds hq h2.2
      have h0 : isHCross q k = false := by
        have := hb.2.2.2.1; rwa [show k - 1 + 1 = k by omega] at this
      have hcond : (decide (0 < k) && isHCross q (k - 1)) = true := by simp [h2.1, h2.2]
      have hvc : vertCount q k = 2 := by simp [vertCount, h1f, hcond]
      have hzs : zStartInt q k = bSign q (k - 1) := by simp [zStartInt, h0, hcond]
      have hze : zEndInt q k = 0 := by simp [zEndInt, h0, h1f]
      rw [hvc, hzs, hze]
      exact ⟨.inr rfl, by omega, fun _ => .inr ⟨habs_bs _, rfl⟩⟩
    · have hcond : (decide (0 < k) && isHCross q (k - 1)) = false := by
        by_cases hk0 : 0 < k
        · have hkm : isHCross q (k - 1) = false := Bool.eq_false_iff.mpr (fun h => h2 ⟨hk0, h⟩)
          simp [hk0, hkm]
        · simp [hk0]
      have hvc : vertCount q k = 1 := by simp [vertCount, h1f, hcond]
      have hzse : zStartInt q k = zEndInt q k := by simp [zStartInt, zEndInt, h1f, hcond]
      rw [hvc]
      exact ⟨.inl rfl, fun _ => hzse, by omega⟩

private lemma zEnd_eq_zStart_next {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (k : Fin (walkLen q)) :
    zEndInt q k.val = zStartInt q (finRotate (walkLen q) k).val := by
  rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨h0, hlast⟩
  · rw [h]
    unfold zEndInt zStartInt
    by_cases hk : isHCross q k.val = true
    · have hb := isHCross_bounds hq hk
      simp only [hk, ↓reduceIte, hb.2.2.2.1, Bool.false_eq_true, Nat.add_sub_cancel,
        show decide (0 < k.val + 1) = true by simp, Bool.true_and]
    · have hkf : isHCross q k.val = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
        show decide (0 < k.val + 1) = true by simp, Bool.true_and]
  · rw [h0]
    have h0f : isHCross q 0 = false := by
      by_contra h; have := (isHCross_bounds hq (Bool.eq_true_of_not_eq_false h)).1; omega
    have hkf : isHCross q k.val = false := by
      by_contra h; have := (isHCross_bounds hq (Bool.eq_true_of_not_eq_false h)).2.1; omega
    have hk1f : isHCross q (k.val + 1) = false := by
      by_contra h; have := (isHCross_bounds hq (Bool.eq_true_of_not_eq_false h)).2.1; omega
    simp [zEndInt, zStartInt, h0f, hkf, hk1f]

private lemma vertCount_two_unique {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    {k : Fin (walkLen q)} (h2 : vertCount q k.val = 2) :
    ∀ k' : Fin (walkLen q), walkXY q k'.val = walkXY q k.val → k' = k := by
  intro k' hk'
  by_contra hne
  have hc := walk_collision_class hq hne hk'
  have hd1 : (3 : ℤ) ∣ (walkXY q k.val).1 := hk' ▸ hc.2.2.2.2.2.2.1
  have hd2 : (3 : ℤ) ∣ (walkXY q k.val).2 := hk' ▸ hc.2.2.2.2.2.2.2
  have hnb : ∀ u : Fin (walkLen q),
      ¬ ((3 : ℤ) ∣ (walkXY q u.val).1 ∧ (3 : ℤ) ∣ (walkXY q u.val).2 ∧
         (3 : ℤ) ∣ (walkXY q (finRotate (walkLen q) u).val).1 ∧
         (3 : ℤ) ∣ (walkXY q (finRotate (walkLen q) u).val).2) := by
    intro u ⟨a1, a2, a3, a4⟩
    have hst := walkXY_step hq u
    rcases dvd_sub a1 a3 with ⟨t1, ht1⟩; rcases dvd_sub a2 a4 with ⟨t2, ht2⟩
    rw [ht1, ht2] at hst
    rcases abs_cases (3 * t1) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;>
    rcases abs_cases (3 * t2) with ⟨ha2, _⟩ | ⟨ha2, _⟩ <;> omega
  unfold vertCount at h2
  split_ifs at h2 with hcond
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with hp1 | ⟨hk0, hm1⟩
    · obtain ⟨hk1L, _, _, kp, hkpL, hne', heq'⟩ := isHCross_iff.mp hp1
      have hc' := walk_collision_class hq (k₁ := ⟨k.val + 1, hk1L⟩) (k₂ := ⟨kp, hkpL⟩)
        (fun h => hne' (congrArg Fin.val h).symm) heq'.symm
      have hrot : (finRotate (walkLen q) k).val = k.val + 1 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨_, h⟩
        · exact h
        · omega
      exact hnb k ⟨hd1, hd2, by rw [hrot]; exact hc'.2.2.2.2.2.2.1, by rw [hrot]; exact hc'.2.2.2.2.2.2.2⟩
    · obtain ⟨hkmL, _, _, kp, hkpL, hne', heq'⟩ := isHCross_iff.mp hm1
      have hc' := walk_collision_class hq (k₁ := ⟨k.val - 1, hkmL⟩) (k₂ := ⟨kp, hkpL⟩)
        (fun h => hne' (congrArg Fin.val h).symm) heq'.symm
      have hrot : (finRotate (walkLen q) ⟨k.val - 1, hkmL⟩).val = k.val := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
          (⟨k.val - 1, hkmL⟩ : Fin (walkLen q)) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
      exact hnb ⟨k.val - 1, hkmL⟩ ⟨hc'.2.2.2.2.2.2.1, hc'.2.2.2.2.2.2.2, by rw [hrot]; exact hd1, by rw [hrot]; exact hd2⟩
  · omega

private lemma liftSite_spec {n : ℕ} {q : Fin n → Fin 3 → ℤ} {i : ℕ} (hi : i < liftLen q) :
    liftSite q i < walkLen q ∧
    psum (vertCount q) (liftSite q i) + liftOff q i = i ∧
    liftOff q i < vertCount q (liftSite q i) := by
  obtain ⟨h1, h2, h3⟩ := psumIdxAux_spec (vertCount q) hi
  simp only [psum] at h3
  exact ⟨h1, by unfold liftOff liftSite; omega, by unfold liftOff liftSite; omega⟩

private lemma liftX_at_psum {n : ℕ} (q : Fin n → Fin 3 → ℤ) {k r : ℕ}
    (hk : k < walkLen q) (hr : r < vertCount q k)
    (hidx : psum (vertCount q) k + r < liftLen q) :
    liftSite q (psum (vertCount q) k + r) = k ∧
    liftOff q (psum (vertCount q) k + r) = r ∧
    liftX q ⟨psum (vertCount q) k + r, hidx⟩ =
      ![(walkXY q k).1, (walkXY q k).2, if r = 0 then zStartInt q k else zEndInt q k] := by
  have hs : liftSite q (psum (vertCount q) k + r) = k := psumIdxAux_eq (vertCount q) hk hr
  have ho : liftOff q (psum (vertCount q) k + r) = r := by unfold liftOff; rw [hs]; omega
  refine ⟨hs, ho, ?_⟩
  unfold liftX; dsimp only; rw [hs, ho]

private lemma liftLen_ge_18 {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    18 ≤ liftLen q := by
  have h1 := psum_lower_bound (vertCount q) 1 (walkLen q) (fun k _ => by
    rcases (vertCount_cases hq k).1 with h | h <;> omega)
  have h2 := walkLen_ge_18 hq
  unfold liftLen; omega

private lemma liftX_next_site {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (i : Fin (liftLen q)) :
    let k : Fin (walkLen q) := ⟨liftSite q i.val, (liftSite_spec i.isLt).1⟩
    (liftOff q i.val + 1 < vertCount q k.val →
      (finRotate (liftLen q) i).val = i.val + 1 ∧
      liftSite q (finRotate (liftLen q) i).val = k.val ∧
      liftOff q (finRotate (liftLen q) i).val = 1) ∧
    (liftOff q i.val + 1 = vertCount q k.val →
      liftSite q (finRotate (liftLen q) i).val = (finRotate (walkLen q) k).val ∧
      liftOff q (finRotate (liftLen q) i).val = 0) := by
  dsimp only
  obtain ⟨hk_lt, hi_eq, hr_lt⟩ := liftSite_spec i.isLt
  set k : Fin (walkLen q) := ⟨liftSite q i.val, hk_lt⟩
  set r := liftOff q i.val
  have hvc := (vertCount_cases hq k.val).1
  constructor
  · intro hlt
    dsimp only [k, r] at hvc
    have hr0 : r = 0 := by dsimp only [r]; rcases hvc with h | h <;> omega
    have hi1 : i.val + 1 < liftLen q := by
      have h1 : i.val + 1 < psum (vertCount q) (k.val + 1) := by simp only [psum]; dsimp only [k, r] at *; omega
      exact lt_of_lt_of_le h1 (psum_mono (vertCount q) (by omega))
    have hi_rot : (finRotate (liftLen q) i).val = i.val + 1 := by
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next i with h | ⟨_, h⟩
      · exact h
      · omega
    have hrot : (finRotate (liftLen q) i).val = psum (vertCount q) k.val + 1 := by
      dsimp only [k, r] at *; omega
    have ha := liftX_at_psum q hk_lt (show 1 < vertCount q k.val by dsimp only [k]; omega) (hrot ▸ (finRotate (liftLen q) i).isLt)
    exact ⟨hi_rot, by rw [hrot]; exact ha.1, by rw [hrot]; exact ha.2.1⟩
  · intro heq
    have hi1 : i.val + 1 = psum (vertCount q) (k.val + 1) := by simp only [psum]; dsimp only [k, r] at *; omega
    by_cases hklast : k.val + 1 = walkLen q
    · have hrot_k : (finRotate (walkLen q) k).val = 0 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨h, _⟩
        · have := (finRotate (walkLen q) k).isLt; omega
        · exact h
      have hrot_i : (finRotate (liftLen q) i).val = 0 := by
        have him : i.val + 1 = liftLen q := hi1.trans (congrArg (psum (vertCount q)) hklast)
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next i with h | ⟨h, _⟩
        · have := (finRotate (liftLen q) i).isLt; omega
        · exact h
      have h0pos : 0 < vertCount q 0 := by rcases (vertCount_cases hq 0).1 with h | h <;> omega
      have hMpos : 0 < walkLen q := by have := walkLen_ge_18 hq; omega
      have ha := liftX_at_psum q hMpos h0pos (by simp only [psum, zero_add]; have := liftLen_ge_18 hq; omega)
      simp only [psum, zero_add] at ha
      rw [hrot_i, hrot_k]; exact ⟨ha.1, ha.2.1⟩
    · have hk1 : k.val + 1 < walkLen q := by omega
      have hrot_k : (finRotate (walkLen q) k).val = k.val + 1 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k with h | ⟨_, h⟩
        · exact h
        · omega
      have hvc1 : 0 < vertCount q (k.val + 1) := by rcases (vertCount_cases hq (k.val + 1)).1 with h | h <;> omega
      have him : i.val + 1 < liftLen q := by
        have h1 : psum (vertCount q) (k.val + 1) < psum (vertCount q) (k.val + 1 + 1) := by simp only [psum]; omega
        exact lt_of_lt_of_le (hi1 ▸ h1) (psum_mono (vertCount q) (by omega))
      have hrot_i : (finRotate (liftLen q) i).val = psum (vertCount q) (k.val + 1) + 0 := by
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next i with h | ⟨_, h⟩ <;> omega
      have ha := liftX_at_psum q hk1 hvc1 (hrot_i ▸ (finRotate (liftLen q) i).isLt)
      rw [hrot_i, hrot_k]; exact ⟨ha.1, ha.2.1⟩

private lemma liftX_polygon_and_props {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    let m := liftLen q
    let x := liftX q
    let S := bridgeSet q
    let v := bridgeV q
    let c := bridgeC q
    let p : Fin m → ℤ × ℤ := fun i => (x i 0, x i 1)
    x ∈ polygons m ∧
    (∀ i j : Fin m, i.val < j.val → p i = p j →
      0 < i.val ∧ ∀ k, p k = p i → k = i ∨ k = j) ∧
    (∀ i j, p i ≠ p (finRotate m i) →
      ((p i = p j ∧ p (finRotate m i) = p (finRotate m j)) ∨
        (p i = p (finRotate m j) ∧ p (finRotate m i) = p j)) → i = j) ∧
    (∀ i j, p i = p j → x i 2 ≠ 0 → x j 2 ≠ 0 → i = j) ∧
    (∀ s ∈ S, ∀ t ∈ S, s < t → s + 4 ≤ t) ∧
    (∀ s ∈ S, s + 4 < m ∧ v s ≠ 0 ∧
      (∀ i : Fin m, i.val = s ∨ i.val = s + 4 ∨ i.val = c s → x i 2 = 0) ∧
      ∀ i : Fin m, s < i.val → i.val ≤ s + 3 → x i 2 = v s) ∧
    (∀ i j : Fin m, i.val + 1 < j.val → p i = p j →
      ∃ s ∈ S, (i.val = s + 2 ∧ j.val = c s) ∨ (j.val = s + 2 ∧ i.val = c s)) := by
  dsimp only
  set m := liftLen q
  set x := liftX q
  set S := bridgeSet q
  set v := bridgeV q
  set c := bridgeC q
  set p : Fin m → ℤ × ℤ := fun i => (x i 0, x i 1)
  have hm18 : 18 ≤ m := liftLen_ge_18 hq
  have hp_eq : ∀ i : Fin m, p i = walkXY q (liftSite q i.val) := fun i => rfl
  have hz_eq : ∀ i : Fin m, x i 2 =
      if liftOff q i.val = 0 then zStartInt q (liftSite q i.val) else zEndInt q (liftSite q i.val) := fun i => rfl
  -- Helper: crossing pair classification
  have hcross_pair : ∀ (k₁ k₂ : Fin (walkLen q)), k₁ ≠ k₂ → walkXY q k₁.val = walkXY q k₂.val →
      (isHCross q k₁.val = true ∧ partnerIdx q k₁.val = k₂.val) ∨
      (isHCross q k₂.val = true ∧ partnerIdx q k₂.val = k₁.val) := by
    intro k₁ k₂ hne heq
    have hc := walk_collision_class hq hne heq
    rcases hc.1 with ⟨hx1, _⟩ | ⟨_, hx2⟩
    · left
      refine ⟨isHCross_iff.mpr ⟨k₁.isLt, (walkEdge_spec k₁.isLt).1, hx1, k₂.val, k₂.isLt,
        fun h => hne (Fin.ext h.symm), heq.symm⟩,
        partnerIdx_spec hq k₁.isLt k₂.isLt (fun h => hne (Fin.ext h.symm)) heq.symm⟩
    · right
      refine ⟨isHCross_iff.mpr ⟨k₂.isLt, (walkEdge_spec k₂.isLt).1, hx2, k₁.val, k₁.isLt,
        fun h => hne (Fin.ext h), heq⟩,
        partnerIdx_spec hq k₂.isLt k₁.isLt (fun h => hne (Fin.ext h)) heq⟩
  -- Helper: `vertCount` at any crossing site is 1
  have hvc_cross : ∀ (k₁ k₂ : Fin (walkLen q)), k₁ ≠ k₂ → walkXY q k₁.val = walkXY q k₂.val →
      vertCount q k₁.val = 1 := by
    intro k₁ k₂ hne heq
    rcases (vertCount_cases hq k₁.val).1 with h | h
    · exact h
    · exact (hne (vertCount_two_unique hq h k₂ heq.symm).symm).elim
  -- Helper: `(P3)` (at most one nonzero height at any `(x, y)`)
  have hP3 : ∀ i j : Fin m, p i = p j → x i 2 ≠ 0 → x j 2 ≠ 0 → i = j := by
    intro i j hpij hzi hzj
    obtain ⟨hki, hii, hri⟩ := liftSite_spec i.isLt
    obtain ⟨hkj, hij, hrj⟩ := liftSite_spec j.isLt
    by_cases hsite : liftSite q i.val = liftSite q j.val
    · rw [← hsite] at hij hrj
      rcases (vertCount_cases hq (liftSite q i.val)).1 with h1 | h2
      · apply Fin.ext; omega
      · rcases (vertCount_cases hq (liftSite q i.val)).2.2 h2 with ⟨hs0, _⟩ | ⟨_, he0⟩
        · have hri1 : liftOff q i.val ≠ 0 := fun h0 => hzi (by rw [hz_eq, if_pos h0]; exact hs0)
          have hrj1 : liftOff q j.val ≠ 0 := fun h0 => hzj (by rw [hz_eq, if_pos h0, ← hsite]; exact hs0)
          apply Fin.ext; omega
        · have hri0 : liftOff q i.val = 0 := by by_contra h0; exact hzi (by rw [hz_eq, if_neg h0]; exact he0)
          have hrj0 : liftOff q j.val = 0 := by by_contra h0; exact hzj (by rw [hz_eq, if_neg h0, ← hsite]; exact he0)
          apply Fin.ext; omega
    · exfalso
      have hne_k : (⟨liftSite q i.val, hki⟩ : Fin (walkLen q)) ≠ ⟨liftSite q j.val, hkj⟩ :=
        fun h => hsite (congrArg Fin.val h)
      rcases hcross_pair ⟨liftSite q i.val, hki⟩ ⟨liftSite q j.val, hkj⟩ hne_k hpij with ⟨h1, hp1⟩ | ⟨h2, hp2⟩
      · have hb := isHCross_bounds hq h1
        rw [hp1] at hb
        have hz0 : zStartInt q (liftSite q j.val) = 0 ∧ zEndInt q (liftSite q j.val) = 0 := by
          simp [zStartInt, zEndInt, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
        rw [hz_eq] at hzj; split_ifs at hzj <;> omega
      · have hb := isHCross_bounds hq h2
        rw [hp2] at hb
        have hz0 : zStartInt q (liftSite q i.val) = 0 ∧ zEndInt q (liftSite q i.val) = 0 := by
          simp [zStartInt, zEndInt, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
        rw [hz_eq] at hzi; split_ifs at hzi <;> omega
  -- Prove `x ∈ polygons m`
  have hx_poly : x ∈ polygons m := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · -- Injective
      intro i j hij
      have hpij : p i = p j := Prod.ext (congrFun hij 0) (congrFun hij 1)
      have hzij : x i 2 = x j 2 := congrFun hij 2
      by_cases hz0 : x i 2 = 0
      · obtain ⟨hki, hii, hri⟩ := liftSite_spec i.isLt
        obtain ⟨hkj, hij', hrj⟩ := liftSite_spec j.isLt
        by_cases hsite : liftSite q i.val = liftSite q j.val
        · rw [← hsite] at hij' hrj
          rcases (vertCount_cases hq (liftSite q i.val)).1 with h1 | h2
          · apply Fin.ext; omega
          · rcases (vertCount_cases hq (liftSite q i.val)).2.2 h2 with ⟨_, he1⟩ | ⟨hs1, _⟩
            · have hri0 : liftOff q i.val = 0 := by
                by_contra h; rw [hz_eq, if_neg h] at hz0; rw [hz0] at he1; norm_num at he1
              have hrj0 : liftOff q j.val = 0 := by
                by_contra h; rw [hz_eq j, if_neg h, ← hsite] at hzij; rw [hz0] at hzij; rw [← hzij] at he1; norm_num at he1
              apply Fin.ext; omega
            · have hri1 : liftOff q i.val ≠ 0 := fun h => by
                rw [hz_eq, if_pos h] at hz0; rw [hz0] at hs1; norm_num at hs1
              have hrj1 : liftOff q j.val ≠ 0 := fun h => by
                rw [hz_eq j, if_pos h, ← hsite] at hzij; rw [hz0] at hzij; rw [← hzij] at hs1; norm_num at hs1
              apply Fin.ext; omega
        · exfalso
          have hne_k : (⟨liftSite q i.val, hki⟩ : Fin (walkLen q)) ≠ ⟨liftSite q j.val, hkj⟩ :=
            fun h => hsite (congrArg Fin.val h)
          rcases hcross_pair ⟨liftSite q i.val, hki⟩ ⟨liftSite q j.val, hkj⟩ hne_k hpij with ⟨h1, _⟩ | ⟨h2, _⟩
          · have hzi_nz : x i 2 ≠ 0 := by
              rw [hz_eq]; simp only [zStartInt, zEndInt, h1, ↓reduceIte, ite_self]
              rcases bSign_pm q (liftSite q i.val) with h | h <;> omega
            exact hzi_nz hz0
          · have hzj_nz : x j 2 ≠ 0 := by
              rw [hz_eq]; simp only [zStartInt, zEndInt, h2, ↓reduceIte, ite_self]
              rcases bSign_pm q (liftSite q j.val) with h | h <;> omega
            exact hzj_nz (hzij.symm.trans hz0)
      · exact hP3 i j hpij hz0 (hzij ▸ hz0)
    · -- Rooted at 0
      intro i hi0
      have h0f : isHCross q 0 = false := by
        by_contra h; have := (isHCross_bounds hq (Bool.eq_true_of_not_eq_false h)).1; omega
      have h1f : isHCross q 1 = false := by
        by_contra h; have := (isHCross_bounds hq (Bool.eq_true_of_not_eq_false h)).1; omega
      have hvc0 : 0 < vertCount q 0 := by rcases (vertCount_cases hq 0).1 with h | h <;> omega
      have hMpos : 0 < walkLen q := by have := walkLen_ge_18 hq; omega
      have ha := liftX_at_psum q hMpos hvc0 (by simp only [psum, zero_add]; omega)
      simp only [psum, zero_add] at ha
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]; change liftX q ⟨0, _⟩ = 0
      rw [ha.2.2]
      have hw0 : walkXY q 0 = (0, 0) := by
        have hw := walk_at_psum q ⟨0, by have := hq.1; omega⟩ (r := 0)
          (by dsimp only; have := edgeLen_ge_6 (q := q) (i := 0) (by have := hq.1; omega); omega)
        simp only [psum, zero_add] at hw
        rw [hw.2.2.1, walkXYAt_zero hq, hq.2.2.1 ⟨0, by have := hq.1; omega⟩ rfl]
        simp [uXY, uX, uY]
      have hz0 : zStartInt q 0 = 0 := by simp [zStartInt, h0f]
      rw [hw0, hz0]; funext k; fin_cases k <;> rfl
    · -- Adjacent
      intro i
      obtain ⟨hk_lt, hi_eq, hr_lt⟩ := liftSite_spec i.isLt
      set k : Fin (walkLen q) := ⟨liftSite q i.val, hk_lt⟩
      have hns := liftX_next_site hq i
      have hvc := vertCount_cases hq k.val
      unfold Adjacent; rw [Fin.sum_univ_three]
      by_cases hlast : liftOff q i.val + 1 < vertCount q k.val
      · obtain ⟨_, hns1, hns2⟩ := hns.1 hlast
        have hr0 : liftOff q i.val = 0 := by rcases hvc.1 with h | h <;> omega
        have hvc2 : vertCount q k.val = 2 := by rcases hvc.1 with h | h <;> omega
        have hxp : p i = p (finRotate m i) := by rw [hp_eq, hp_eq, hns1]
        have h0 : x i 0 = x (finRotate m i) 0 := congrArg Prod.fst hxp
        have h1 : x i 1 = x (finRotate m i) 1 := congrArg Prod.snd hxp
        rw [h0, h1, sub_self, sub_self, abs_zero, zero_add, zero_add]
        rw [hz_eq, hz_eq, if_pos hr0, hns1, hns2, if_neg (by omega)]
        rcases hvc.2.2 hvc2 with ⟨hs0, he1⟩ | ⟨hs1, he0⟩
        · rw [hs0, zero_sub, abs_neg]; exact he1
        · rw [he0, sub_zero]; exact hs1
      · have hreq : liftOff q i.val + 1 = vertCount q k.val := by dsimp only [k] at *; omega
        obtain ⟨hns1, hns2⟩ := hns.2 hreq
        have hzeq_i : x i 2 = zEndInt q k.val := by
          rw [hz_eq]
          by_cases hr0 : liftOff q i.val = 0
          · rw [if_pos hr0]; exact hvc.2.1 (by omega)
          · rw [if_neg hr0]
        have hzeq_n : x (finRotate m i) 2 = zStartInt q (finRotate (walkLen q) k).val := by
          rw [hz_eq, hns1, hns2, if_pos rfl]
        rw [hzeq_i, hzeq_n, zEnd_eq_zStart_next hq k, sub_self, abs_zero, add_zero]
        have hst := walkXY_step hq k
        change |(walkXY q k.val).1 - (walkXY q (finRotate (walkLen q) k).val).1| +
               |(walkXY q k.val).2 - (walkXY q (finRotate (walkLen q) k).val).2| = 1 at hst
        have h0i : x i 0 = (walkXY q k.val).1 := rfl
        have h1i : x i 1 = (walkXY q k.val).2 := rfl
        have h0n : x (finRotate m i) 0 = (walkXY q (finRotate (walkLen q) k).val).1 := by
          change (walkXY q (liftSite q (finRotate m i).val)).1 = _; rw [hns1]
        have h1n : x (finRotate m i) 1 = (walkXY q (finRotate (walkLen q) k).val).2 := by
          change (walkXY q (liftSite q (finRotate m i).val)).2 = _; rw [hns1]
        rw [h0i, h1i, h0n, h1n]; exact hst
  -- Now prove (P1), (P2), (P4), (P5), (P6)
  refine ⟨hx_poly, ?_, ?_, hP3, ?_, ?_, ?_⟩
  · -- (P1)
    intro i j hij hpij
    obtain ⟨hki, hii, hri⟩ := liftSite_spec i.isLt
    obtain ⟨hkj, hij', hrj⟩ := liftSite_spec j.isLt
    by_cases hsite : liftSite q i.val = liftSite q j.val
    · rw [← hsite] at hij' hrj
      have hvc2 : vertCount q (liftSite q i.val) = 2 := by
        rcases (vertCount_cases hq (liftSite q i.val)).1 with h | h <;> omega
      have hi_pos : 0 < i.val := by
        have hk2 : 2 ≤ liftSite q i.val := by
          unfold vertCount at hvc2; split_ifs at hvc2 with hc
          · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with hp1 | ⟨_, hm1⟩
            · have := (isHCross_bounds hq hp1).1; omega
            · have := (isHCross_bounds hq hm1).1; omega
          · omega
        have h1 := psum_lower_bound (vertCount q) 1 (liftSite q i.val) (fun t _ => by
          rcases (vertCount_cases hq t).1 with h | h <;> omega)
        omega
      refine ⟨hi_pos, fun u hu => ?_⟩
      obtain ⟨hku, hiu, hru⟩ := liftSite_spec u.isLt
      have hku_eq : liftSite q u.val = liftSite q i.val :=
        congrArg Fin.val (vertCount_two_unique hq (k := ⟨liftSite q i.val, hki⟩) hvc2 ⟨liftSite q u.val, hku⟩ hu)
      rw [hku_eq] at hiu hru
      have hri0 : liftOff q i.val = 0 := by omega
      have hrj1 : liftOff q j.val = 1 := by omega
      rcases (show liftOff q u.val = 0 ∨ liftOff q u.val = 1 by omega) with hu0 | hu1
      · left; apply Fin.ext; omega
      · right; apply Fin.ext; omega
    · have hne_k : (⟨liftSite q i.val, hki⟩ : Fin (walkLen q)) ≠ ⟨liftSite q j.val, hkj⟩ :=
        fun h => hsite (congrArg Fin.val h)
      have hdb := walk_double_bounds hq hne_k hpij
      dsimp only at hdb
      have hi_pos : 0 < i.val := by
        have h1 := psum_lower_bound (vertCount q) 1 (liftSite q i.val) (fun t _ => by
          rcases (vertCount_cases hq t).1 with h | h <;> omega)
        omega
      have hvci := hvc_cross ⟨liftSite q i.val, hki⟩ ⟨liftSite q j.val, hkj⟩ hne_k hpij
      have hvcj := hvc_cross ⟨liftSite q j.val, hkj⟩ ⟨liftSite q i.val, hki⟩ hne_k.symm hpij.symm
      dsimp only at hvci hvcj
      refine ⟨hi_pos, fun u hu => ?_⟩
      obtain ⟨hku, hiu, hru⟩ := liftSite_spec u.isLt
      rcases walk_no_triple hq hne_k hpij (c := ⟨liftSite q u.val, hku⟩) hu with h | h
      · left; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; rw [this] at hiu hru; omega
      · right; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; rw [this] at hiu hru; omega
  · -- (P2)
    intro i j hpi hpair
    obtain ⟨hki, hii, hri⟩ := liftSite_spec i.isLt
    obtain ⟨hkj, hij', hrj⟩ := liftSite_spec j.isLt
    have hpj : (x j 0, x j 1) ≠ (x (finRotate m j) 0, x (finRotate m j) 1) := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hpi
      · rw [← h1, ← h2]; exact hpi.symm
    have hi_last : liftOff q i.val + 1 = vertCount q (liftSite q i.val) := by
      by_contra hlt
      have h1 := (liftX_next_site hq i).1 (by dsimp only; omega)
      exact hpi (show walkXY q (liftSite q i.val) = walkXY q (liftSite q (finRotate m i).val) by rw [h1.2.1])
    have hj_last : liftOff q j.val + 1 = vertCount q (liftSite q j.val) := by
      by_contra hlt
      have h1 := (liftX_next_site hq j).1 (by dsimp only; omega)
      exact hpj (show walkXY q (liftSite q j.val) = walkXY q (liftSite q (finRotate m j).val) by rw [h1.2.1])
    have hni := (liftX_next_site hq i).2 hi_last
    have hnj := (liftX_next_site hq j).2 hj_last
    have hsame_site : (⟨liftSite q i.val, hki⟩ : Fin (walkLen q)) = ⟨liftSite q j.val, hkj⟩ := by
      apply walk_edge_unique hq
      change (walkXY q (liftSite q i.val) = walkXY q (liftSite q j.val) ∧
              walkXY q (liftSite q (finRotate m i).val) = walkXY q (liftSite q (finRotate m j).val)) ∨
             (walkXY q (liftSite q i.val) = walkXY q (liftSite q (finRotate m j).val) ∧
              walkXY q (liftSite q (finRotate m i).val) = walkXY q (liftSite q j.val)) at hpair
      rw [hni.1, hnj.1] at hpair; exact hpair
    have hsite_eq : liftSite q i.val = liftSite q j.val := congrArg Fin.val hsame_site
    rw [← hsite_eq] at hij' hj_last
    apply Fin.ext; omega
  · -- (P4)
    intro s hs t ht hst
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp ht
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    have hk₁_lt : k₁ < k₂ := by
      by_contra hge
      have hle : k₂ - 1 ≤ k₁ - 1 := by omega
      have := psum_mono (vertCount q) hle; omega
    have hsep := hCross_sep hq h1 h2 hk₁_lt
    have hb1 := isHCross_bounds hq h1
    have hvc_m : vertCount q (k₁ - 1) = 2 := by
      unfold vertCount; rw [show k₁ - 1 + 1 = k₁ by omega, h1]; simp
    have hvc_0 : vertCount q k₁ = 1 := by
      unfold vertCount; rw [hb1.2.2.1, hb1.2.2.2.1]; simp
    have hvc_p : vertCount q (k₁ + 1) = 2 := by
      unfold vertCount; rw [show k₁ + 1 - 1 = k₁ by omega, h1, show decide (0 < k₁ + 1) = true by simp]; simp
    have hmono := psum_mono (vertCount q) (show (k₁ - 1) + 3 ≤ k₂ - 1 by omega)
    have hstep : psum (vertCount q) ((k₁ - 1) + 3) = psum (vertCount q) (k₁ - 1) + 5 := by
      have h3 : (k₁ - 1) + 3 = (k₁ - 1) + 1 + 1 + 1 := by omega
      rw [h3]; simp only [psum]
      rw [show k₁ - 1 + 1 = k₁ by omega, show k₁ - 1 + 2 = k₁ + 1 by omega, hvc_m, hvc_0, hvc_p]
    omega
  · -- (P5)
    intro s hs
    obtain ⟨k, hk_f, rfl⟩ := Finset.mem_image.mp hs
    have hk := (Finset.mem_filter.mp hk_f).2
    have hb := isHCross_bounds hq hk
    have hvc_m : vertCount q (k - 1) = 2 := by
      unfold vertCount; rw [show k - 1 + 1 = k by omega, hk]; simp
    have hvc_0 : vertCount q k = 1 := by
      unfold vertCount; rw [hb.2.2.1, hb.2.2.2.1]; simp
    have hvc_p : vertCount q (k + 1) = 2 := by
      unfold vertCount; rw [show k + 1 - 1 = k by omega, hk, show decide (0 < k + 1) = true by simp]; simp
    have hp_m : psum (vertCount q) k = psum (vertCount q) (k - 1) + 2 := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]; simp only [psum, hvc_m]
    have hp_0 : psum (vertCount q) (k + 1) = psum (vertCount q) (k - 1) + 3 := by
      simp only [psum, hp_m, hvc_0]
    have hp_p : psum (vertCount q) (k + 2) = psum (vertCount q) (k - 1) + 5 := by
      calc psum (vertCount q) (k + 2) = psum (vertCount q) (k + 1) + vertCount q (k + 1) := rfl
        _ = psum (vertCount q) (k - 1) + 3 + 2 := by rw [hp_0, hvc_p]
        _ = psum (vertCount q) (k - 1) + 5 := by omega
    have hlt_m : psum (vertCount q) (k - 1) + 4 < m := by
      have h1 := psum_mono (vertCount q) (show k + 2 ≤ walkLen q by omega)
      unfold m liftLen; omega
    have hsite_s : liftSite q (psum (vertCount q) (k - 1)) = k - 1 := by
      have := psumIdxAux_eq (vertCount q) (show k - 1 < walkLen q by omega) (show 0 < vertCount q (k - 1) by omega)
      unfold liftSite; simpa only [add_zero] using this
    have hv_eq : v (psum (vertCount q) (k - 1)) = bSign q k := by
      dsimp only [v, bridgeV]; rw [hsite_s, show k - 1 + 1 = k by omega]
    have hc_eq : c (psum (vertCount q) (k - 1)) = psum (vertCount q) (partnerIdx q k) := by
      dsimp only [c, bridgeC]; rw [hsite_s, show k - 1 + 1 = k by omega]
    have hvnz : v (psum (vertCount q) (k - 1)) ≠ 0 := by
      rw [hv_eq]; rcases bSign_pm q k with h | h <;> omega
    -- Heights at `k - 1`, `k`, `k + 1`, `partnerIdx q k`
    have hz_ms : zStartInt q (k - 1) = 0 := by
      have hm2 := hb.2.2.2.2.1 (by omega)
      have hkm : k - 1 - 1 = k - 2 := by omega
      simp [zStartInt, hb.2.2.1, hkm, hm2]
    have hz_me : zEndInt q (k - 1) = bSign q k := by
      simp [zEndInt, hb.2.2.1, show k - 1 + 1 = k by omega, hk]
    have hz_0s : zStartInt q k = bSign q k := by simp [zStartInt, hk]
    have hz_ps : zStartInt q (k + 1) = bSign q k := by
      simp [zStartInt, hb.2.2.2.1, show k + 1 - 1 = k by omega, hk]
    have hz_pe : zEndInt q (k + 1) = 0 := by
      simp [zEndInt, hb.2.2.2.1, hb.2.2.2.2.2.1]
    have hz_cp : zStartInt q (partnerIdx q k) = 0 := by
      simp [zStartInt, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1]
    refine ⟨hlt_m, hvnz, ?_, ?_⟩
    · intro i hi
      rcases hi with h0 | h4 | hcs
      · have ha := liftX_at_psum q (show k - 1 < walkLen q by omega) (show 0 < vertCount q (k - 1) by omega) (by omega)
        have : i = ⟨psum (vertCount q) (k - 1) + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = 0; rw [ha.2.2]; simp [hz_ms]
      · have ha := liftX_at_psum q (show k + 1 < walkLen q by omega) (show 1 < vertCount q (k + 1) by omega) (by omega)
        have : i = ⟨psum (vertCount q) (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = 0; rw [ha.2.2]; simp [hz_pe]
      · rw [hc_eq] at hcs
        have hvc_c : 0 < vertCount q (partnerIdx q k) := by
          rcases (vertCount_cases hq (partnerIdx q k)).1 with h | h <;> omega
        have hcp_lt : psum (vertCount q) (partnerIdx q k) + 0 < liftLen q := by omega
        have ha := liftX_at_psum q hb.2.2.2.2.2.2.1 hvc_c hcp_lt
        have : i = ⟨psum (vertCount q) (partnerIdx q k) + 0, hcp_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = 0; rw [ha.2.2]; simp [hz_cp]
    · intro i hl hr
      rw [hv_eq]
      rcases (show i.val = psum (vertCount q) (k - 1) + 1 ∨
                   i.val = psum (vertCount q) (k - 1) + 2 ∨
                   i.val = psum (vertCount q) (k - 1) + 3 by omega) with h1 | h2 | h3
      · have ha := liftX_at_psum q (show k - 1 < walkLen q by omega) (show 1 < vertCount q (k - 1) by omega) (by omega)
        have : i = ⟨psum (vertCount q) (k - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = bSign q k; rw [ha.2.2]; simp [hz_me]
      · have ha := liftX_at_psum q (show k < walkLen q by omega) (show 0 < vertCount q k by omega) (by omega)
        have : i = ⟨psum (vertCount q) k + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = bSign q k; rw [ha.2.2]; simp [hz_0s]
      · have ha := liftX_at_psum q (show k + 1 < walkLen q by omega) (show 0 < vertCount q (k + 1) by omega) (by omega)
        have : i = ⟨psum (vertCount q) (k + 1) + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; change (liftX q _ ) 2 = bSign q k; rw [ha.2.2]; simp [hz_ps]
  · -- (P6)
    intro i j hij hpij
    obtain ⟨hki, hii, hri⟩ := liftSite_spec i.isLt
    obtain ⟨hkj, hij', hrj⟩ := liftSite_spec j.isLt
    have hsite_ne : liftSite q i.val ≠ liftSite q j.val := by
      intro hs
      rw [← hs] at hij' hrj
      rcases (vertCount_cases hq (liftSite q i.val)).1 with h | h <;> omega
    have hne_k : (⟨liftSite q i.val, hki⟩ : Fin (walkLen q)) ≠ ⟨liftSite q j.val, hkj⟩ :=
      fun h => hsite_ne (congrArg Fin.val h)
    have hvci := hvc_cross ⟨liftSite q i.val, hki⟩ ⟨liftSite q j.val, hkj⟩ hne_k hpij
    have hvcj := hvc_cross ⟨liftSite q j.val, hkj⟩ ⟨liftSite q i.val, hki⟩ hne_k.symm hpij.symm
    dsimp only at hvci hvcj
    have hi0 : i.val = psum (vertCount q) (liftSite q i.val) := by omega
    have hj0 : j.val = psum (vertCount q) (liftSite q j.val) := by omega
    have hbridge_info : ∀ (kh : ℕ) (hkh : isHCross q kh = true),
        psum (vertCount q) (kh - 1) ∈ S ∧
        psum (vertCount q) kh = psum (vertCount q) (kh - 1) + 2 ∧
        c (psum (vertCount q) (kh - 1)) = psum (vertCount q) (partnerIdx q kh) := by
      intro kh hkh
      have hbk := isHCross_bounds hq hkh
      have hkhL := (isHCross_iff.mp hkh).1
      have hvc_m : vertCount q (kh - 1) = 2 := by
        unfold vertCount; rw [show kh - 1 + 1 = kh by omega, hkh]; simp
      have hsite_s : liftSite q (psum (vertCount q) (kh - 1)) = kh - 1 := by
        have := psumIdxAux_eq (vertCount q) (show kh - 1 < walkLen q by omega) (show 0 < vertCount q (kh - 1) by omega)
        unfold liftSite; simpa only [add_zero] using this
      refine ⟨Finset.mem_image.mpr ⟨kh, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkhL, hkh⟩, rfl⟩, ?_, ?_⟩
      · have : kh = (kh - 1) + 1 := by omega
        conv_lhs => rw [this]; simp only [psum, hvc_m]
      · dsimp only [c, bridgeC]; rw [hsite_s, show kh - 1 + 1 = kh by omega]
    rcases hcross_pair ⟨liftSite q i.val, hki⟩ ⟨liftSite q j.val, hkj⟩ hne_k hpij with ⟨h1, hp1⟩ | ⟨h2, hp2⟩
    · obtain ⟨hmem, h2, hc_eq⟩ := hbridge_info (liftSite q i.val) h1
      dsimp only at hp1
      exact ⟨_, hmem, .inl ⟨by omega, by rw [hc_eq, hp1]; exact hj0⟩⟩
    · obtain ⟨hmem, h2, hc_eq⟩ := hbridge_info (liftSite q j.val) h2
      dsimp only at hp2
      exact ⟨_, hmem, .inr ⟨by omega, by rw [hc_eq, hp2]; exact hi0⟩⟩

/-! ### Section 6: Four-Stage Ambient Isotopy (`curve (liftX q) ≃ curve q`) and `OMA.solution` -/

private lemma segment_subdiv (a b : Fin 3 → ℝ) {K : ℕ} (hK : 0 < K) :
    let pt : ℕ → Fin 3 → ℝ := fun r => (1 - (r : ℝ) / (K : ℝ)) • a + ((r : ℝ) / (K : ℝ)) • b
    segment ℝ a b = ⋃ r : Fin K, segment ℝ (pt r.val) (pt (r.val + 1)) := by
  intro pt
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKr.ne'
  have hcomb : ∀ (r : Fin K) (t : ℝ),
      (1 - t) • pt r.val + t • pt (r.val + 1) =
      (1 - ((r.val : ℝ) + t) / (K : ℝ)) • a + (((r.val : ℝ) + t) / (K : ℝ)) • b := by
    intro r t
    funext k
    simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp [hKne]; ring
  ext x
  simp only [segment_eq_image, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases hτ.2.eq_or_lt with rfl | hlt
    · refine ⟨⟨K - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hcomb]
      have h1 : (((K - 1 : ℕ) : ℝ) + 1) / (K : ℝ) = 1 := by
        push_cast [show 1 ≤ K by omega]; field_simp [hKne]; ring
      dsimp only; rw [h1]
    · have hfl : ⌊(K : ℝ) * τ⌋₊ < K :=
        (Nat.floor_lt (mul_nonneg hKr.le hτ.1)).mpr (by nlinarith)
      refine ⟨⟨⌊(K : ℝ) * τ⌋₊, hfl⟩, (K : ℝ) * τ - (⌊(K : ℝ) * τ⌋₊ : ℝ),
        ⟨by linarith [Nat.floor_le (mul_nonneg hKr.le hτ.1)],
         by linarith [Nat.lt_floor_add_one ((K : ℝ) * τ)]⟩, ?_⟩
      rw [hcomb]
      have heq : ((⌊(K : ℝ) * τ⌋₊ : ℝ) + ((K : ℝ) * τ - (⌊(K : ℝ) * τ⌋₊ : ℝ))) / (K : ℝ) = τ := by
        field_simp [hKne]; ring
      dsimp only; rw [heq]
  · rintro ⟨r, t, ht, rfl⟩
    rw [hcomb]
    refine ⟨((r.val : ℝ) + t) / (K : ℝ), ⟨?_, ?_⟩, rfl⟩
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) hKr.le
    · rw [div_le_one hKr]
      have hr : (r.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast r.isLt
      linarith [ht.2]

private lemma shearScale_image_seg {n : ℕ} (a b : Fin 3 → ℝ) :
    shearScaleMap n '' segment ℝ a b = segment ℝ (shearScaleMap n a) (shearScaleMap n b) := by
  have hlin : ∀ t : ℝ, shearScaleMap n ((1 - t) • a + t • b) =
      (1 - t) • shearScaleMap n a + t • shearScaleMap n b := fun t => by
    apply mk3_ext <;> simp only [shearScaleMap, mk3_zero, mk3_one, mk3_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  ext x; simp only [Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (hlin t).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, hlin t⟩

private lemma shearScale_yR {n : ℕ} {q : Fin n → Fin 3 → ℤ} (i : Fin n) :
    shearScaleMap n (yR q i) = mk3 (uX n (q i) : ℝ) (uY n (q i) : ℝ) (q i 2 : ℝ) := by
  apply mk3_ext <;> simp [shearScaleMap, yR, uX, uY, mk3_zero, mk3_one, mk3_two]

private lemma mem_edgeΓ_zEdge_bounds {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n)
    (U : Finset (Fin n)) {e : Fin n} (hze : q e 2 ≠ q (finRotate n e) 2)
    {p : Fin 3 → ℝ} (hp : p ∈ edgeΓ q U e) :
    let lo := zEdgeLo q e
    (uX n (q lo) : ℝ) ≤ p 0 ∧ p 0 ≤ (uX n (q lo) : ℝ) + 3 ∧
    (uY n (q lo) : ℝ) ≤ p 1 ∧ p 1 ≤ (uY n (q lo) : ℝ) + 3 ∧
    (q lo 2 : ℝ) ≤ p 2 ∧ p 2 ≤ (q lo 2 : ℝ) + 1 := by
  dsimp only
  set lo := zEdgeLo q e
  have hzp := zEdge_props hq hze
  have hhi_uX : (uX n (q (zEdgeHi q e)) : ℝ) = (uX n (q lo) : ℝ) + 3 := by
    unfold uX; rw [hzp.1, hzp.2.2.1]; push_cast; ring
  have hhi_uY : (uY n (q (zEdgeHi q e)) : ℝ) = (uY n (q lo) : ℝ) + 3 := by
    unfold uY; rw [hzp.2.1, hzp.2.2.1]; push_cast; ring
  have hhi_z : (q (zEdgeHi q e) 2 : ℝ) = (q lo 2 : ℝ) + 1 := by rw [hzp.2.2.1]; push_cast; ring
  have hsp_b : ∀ su ed (j : ℕ), j ≤ 6 →
      (0 : ℝ) ≤ ((stairPt su ed j).1 : ℝ) ∧ ((stairPt su ed j).1 : ℝ) ≤ 3 ∧
      (0 : ℝ) ≤ ((stairPt su ed j).2 : ℝ) ∧ ((stairPt su ed j).2 : ℝ) ≤ 3 := fun su ed j hj => by
    interval_cases j <;> cases su <;> cases ed <;> norm_num [stairPt]
  unfold edgeΓ at hp
  split_ifs at hp with heU
  · simp only [Set.mem_iUnion, segment_eq_image, Set.mem_image] at hp
    rcases hp with ⟨j, t, ht, rfl⟩
    have hpt_b : ∀ r : ℕ, r ≤ 6 →
        (uX n (q lo) : ℝ) ≤ ((walkXYAt q e r).1 : ℝ) ∧ ((walkXYAt q e r).1 : ℝ) ≤ (uX n (q lo) : ℝ) + 3 ∧
        (uY n (q lo) : ℝ) ≤ ((walkXYAt q e r).2 : ℝ) ∧ ((walkXYAt q e r).2 : ℝ) ≤ (uY n (q lo) : ℝ) + 3 ∧
        (q lo 2 : ℝ) ≤ walkZAt q e r ∧ walkZAt q e r ≤ (q lo 2 : ℝ) + 1 := fun r hr => by
      have hxy : walkXYAt q e r =
          (uX n (q lo) + (stairPt (startUpFlag q e) (endDownFlag q e) (if q e 2 < q (finRotate n e) 2 then r else 6 - r)).1,
           uY n (q lo) + (stairPt (startUpFlag q e) (endDownFlag q e) (if q e 2 < q (finRotate n e) 2 then r else 6 - r)).2) := by
        unfold walkXYAt; rw [if_pos hze]
      have hb := hsp_b (startUpFlag q e) (endDownFlag q e) (if q e 2 < q (finRotate n e) 2 then r else 6 - r)
        (by split_ifs <;> omega)
      rw [hxy]; dsimp only; push_cast
      refine ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2.1], by linarith [hb.2.2.2], ?_, ?_⟩
      · unfold walkZAt; rw [if_pos hze]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hr6 : (r : ℝ) ≤ 6 := by exact_mod_cast hr
        by_cases hlt : q e 2 < q (finRotate n e) 2
        · rw [if_pos hlt]; have hlo : lo = e := by unfold lo zEdgeLo; rw [if_pos hlt]
          rw [hlo]; linarith
        · rw [if_neg hlt]
          have hhi : zEdgeHi q e = e := by unfold zEdgeHi; rw [if_neg hlt]
          rw [← hhi, hhi_z]; linarith
      · unfold walkZAt; rw [if_pos hze]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hr6 : (r : ℝ) ≤ 6 := by exact_mod_cast hr
        by_cases hlt : q e 2 < q (finRotate n e) 2
        · rw [if_pos hlt]; have hlo : lo = e := by unfold lo zEdgeLo; rw [if_pos hlt]
          rw [hlo]; linarith
        · rw [if_neg hlt]
          have hhi : zEdgeHi q e = e := by unfold zEdgeHi; rw [if_neg hlt]
          rw [← hhi, hhi_z]; linarith
    have b1 := hpt_b j.val (by omega)
    have b2 := hpt_b (j.val + 1) (by omega)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_zero, mk3_one, mk3_two]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
      by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
      by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rw [shearScale_yR, shearScale_yR] at hp
    simp only [segment_eq_image, Set.mem_image] at hp
    rcases hp with ⟨t, ht, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_zero, mk3_one, mk3_two]
    by_cases hlt : q e 2 < q (finRotate n e) 2
    · have hlo : lo = e := by unfold lo zEdgeLo; rw [if_pos hlt]
      have hhi : zEdgeHi q e = finRotate n e := by unfold zEdgeHi; rw [if_pos hlt]
      rw [← hhi, hhi_uX, hhi_uY, hhi_z, hlo]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
        by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
        by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · have hlo : lo = finRotate n e := by unfold lo zEdgeLo; rw [if_neg hlt]
      have hhi : zEdgeHi q e = e := by unfold zEdgeHi; rw [if_neg hlt]
      rw [← hlo, ← hhi, hhi_uX, hhi_uY, hhi_z]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
        by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
        by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma stage_shear_and_staircases {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    let ZEdges : Finset (Fin n) := Finset.univ.filter fun i => q i 2 ≠ q (finRotate n i) 2
    AmbientIsotopic (curve q) (Γcurve q ZEdges) := by
  intro ZEdges
  have hLpos : (0 : ℝ) < (scaleL n : ℝ) := by unfold scaleL; positivity
  have h01 : AmbientIsotopic (curve q) (Γcurve q ∅) := by
    have h := iso_shearScale (curve q) hLpos
    convert h using 1
    change (⋃ i : Fin n, edgeΓ q ∅ i) = shearScaleMap n '' (⋃ i : Fin n, segment ℝ (yR q i) (yR q (finRotate n i)))
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    simp only [edgeΓ, Finset.notMem_empty, ↓reduceIte]
    exact (shearScale_image_seg (yR q i) (yR q (finRotate n i))).symm
  have hrec : ∀ U : Finset (Fin n), U ⊆ ZEdges → AmbientIsotopic (Γcurve q ∅) (Γcurve q U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; exact ambient_refl _
    | @insert i U hiU ih =>
      intro hsub
      have hiZ : i ∈ ZEdges := hsub (Finset.mem_insert_self i U)
      have hUsub : U ⊆ ZEdges := fun e he => hsub (Finset.mem_insert_of_mem he)
      have hzi : q i 2 ≠ q (finRotate n i) 2 := (Finset.mem_filter.mp hiZ).2
      have hzp := zEdge_props hq hzi
      set lo := zEdgeLo q i
      set a₀ : ℝ := (uX n (q lo) : ℝ)
      set b₀ : ℝ := (uY n (q lo) : ℝ)
      set z₀ : ℝ := (q lo 2 : ℝ)
      set su := startUpFlag q i
      set ed := endDownFlag q i
      have hiso := iso_diagToStaircase (Γcurve q U) a₀ b₀ z₀ su ed
      refine ambient_trans (ih hUsub) ?_
      convert hiso using 1
      change (⋃ e : Fin n, edgeΓ q (insert i U) e) = diagStairMap a₀ b₀ z₀ su ed '' (⋃ e : Fin n, edgeΓ q U e)
      rw [Set.image_iUnion]
      refine Set.iUnion_congr fun e => ?_
      by_cases hei : e = i
      · subst e
        have hhi_uX : (uX n (q (zEdgeHi q i)) : ℝ) = a₀ + 3 := by
          dsimp only [a₀]; unfold uX; rw [hzp.1, hzp.2.2.1]; push_cast; ring
        have hhi_uY : (uY n (q (zEdgeHi q i)) : ℝ) = b₀ + 3 := by
          dsimp only [b₀]; unfold uY; rw [hzp.2.1, hzp.2.2.1]; push_cast; ring
        have hhi_z : (q (zEdgeHi q i) 2 : ℝ) = z₀ + 1 := by
          dsimp only [z₀]; rw [hzp.2.2.1]; push_cast; ring
        have hseg_diag : edgeΓ q U i = segment ℝ (mk3 a₀ b₀ z₀) (mk3 (a₀ + 3) (b₀ + 3) (z₀ + 1)) := by
          simp only [edgeΓ, if_neg hiU, shearScale_yR]
          by_cases hlt : q i 2 < q (finRotate n i) 2
          · have hlo : lo = i := by unfold lo zEdgeLo; rw [if_pos hlt]
            have hhi : zEdgeHi q i = finRotate n i := by unfold zEdgeHi; rw [if_pos hlt]
            rw [← hhi, hhi_uX, hhi_uY, hhi_z, ← hlo]
          · have hlo : lo = finRotate n i := by unfold lo zEdgeLo; rw [if_neg hlt]
            have hhi : zEdgeHi q i = i := by unfold zEdgeHi; rw [if_neg hlt]
            rw [segment_symm, ← hlo, ← hhi, hhi_uX, hhi_uY, hhi_z]
        rw [hseg_diag, diagStairMap_image_diag]
        simp only [edgeΓ, Finset.mem_insert_self, ↓reduceIte]
        by_cases hlt : q i 2 < q (finRotate n i) 2
        · have hlo : lo = i := by unfold lo zEdgeLo; rw [if_pos hlt]
          have hzlo : zEdgeLo q i = i := hlo
          refine Set.iUnion_congr fun j => ?_
          congr 1 <;> apply mk3_ext <;>
            simp only [walkXYAt, walkZAt, if_pos hzi, if_pos hlt, mk3_zero, mk3_one, mk3_two,
              a₀, b₀, z₀, su, ed, hlo, hzlo, Int.cast_add]
        · have hlo : lo = finRotate n i := by unfold lo zEdgeLo; rw [if_neg hlt]
          have hhi : zEdgeHi q i = i := by unfold zEdgeHi; rw [if_neg hlt]
          have hzi_eq : (q i 2 : ℝ) = z₀ + 1 := by rw [← hhi, hhi_z]
          ext p; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj⟩
            refine ⟨⟨5 - j.val, by omega⟩, ?_⟩
            rw [segment_symm]
            convert hj using 2 <;> apply mk3_ext <;>
              simp only [walkXYAt, walkZAt, if_pos hzi, if_neg hlt, mk3_zero, mk3_one, mk3_two,
                a₀, b₀, z₀, su, ed, hzi_eq, Int.cast_add]
            · rw [show 6 - j.val = 5 - j.val + 1 by omega]
            · rw [show 6 - j.val = 5 - j.val + 1 by omega]
            · push_cast [show j.val ≤ 5 by omega]; ring
            · rw [show 6 - (j.val + 1) = 5 - j.val by omega]
            · rw [show 6 - (j.val + 1) = 5 - j.val by omega]
            · push_cast [show j.val ≤ 5 by omega]; ring
          · rintro ⟨k, hk⟩
            refine ⟨⟨5 - k.val, by omega⟩, ?_⟩
            rw [segment_symm] at hk
            convert hk using 2 <;> apply mk3_ext <;>
              simp only [walkXYAt, walkZAt, if_pos hzi, if_neg hlt, mk3_zero, mk3_one, mk3_two,
                a₀, b₀, z₀, su, ed, hzi_eq, Int.cast_add]
            · rw [show 6 - (5 - k.val) = k.val + 1 by omega]
            · rw [show 6 - (5 - k.val) = k.val + 1 by omega]
            · push_cast [show k.val ≤ 5 by omega]; ring
            · rw [show 6 - (5 - k.val + 1) = k.val by omega]
            · rw [show 6 - (5 - k.val + 1) = k.val by omega]
            · push_cast [show k.val ≤ 5 by omega]; ring
      · have heq_set : edgeΓ q (insert i U) e = edgeΓ q U e := by
          simp only [edgeΓ, Finset.mem_insert, hei, false_or]
        rw [heq_set]
        have hfix : ∀ p ∈ edgeΓ q U e, diagStairMap a₀ b₀ z₀ su ed p = p := by
          intro p hp
          apply diagStairMap_fix
          by_cases hze : q e 2 ≠ q (finRotate n e) 2
          · obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := mem_edgeΓ_zEdge_bounds hq U hze hp
            set lo' := zEdgeLo q e
            by_cases hzsame : q lo' 2 = q lo 2
            · have hxy_ne : q lo' 0 ≠ q lo 0 ∨ q lo' 1 ≠ q lo 1 := by
                by_contra hall; push Not at hall
                have hzp' := zEdge_props hq hze
                have hlo_eq : q lo' = q lo := fin3_eq (by omega) (by omega) (by omega)
                have hhi_eq : q (zEdgeHi q e) = q (zEdgeHi q i) := by
                  funext k; fin_cases k
                  · change q (zEdgeHi q e) 0 = q (zEdgeHi q i) 0; rw [hzp'.1, hzp.1]; exact hall.1
                  · change q (zEdgeHi q e) 1 = q (zEdgeHi q i) 1; rw [hzp'.2.1, hzp.2.1]; exact hall.2
                  · change q (zEdgeHi q e) 2 = q (zEdgeHi q i) 2; rw [hzp'.2.2.1, hzp.2.2.1, hzsame]
                apply hei; apply same_undir_edge hq
                have h1 : q (zEdgeLo q e) = q (zEdgeLo q i) := hlo_eq
                have h2 : q (zEdgeHi q e) = q (zEdgeHi q i) := hhi_eq
                unfold zEdgeLo at h1; unfold zEdgeHi at h2
                split_ifs at h1 h2 <;>
                  first | exact .inl ⟨h1, h2⟩ | exact .inr ⟨h1, h2⟩ | exact .inr ⟨h2, h1⟩ | exact .inl ⟨h2, h1⟩
              have hL48 : (48 : ℝ) ≤ (scaleL n : ℝ) := by have := hq.1; unfold scaleL; exact_mod_cast (by omega : 48 ≤ 3 * (2 * n + 10))
              rcases hxy_ne with h0 | h1
              · right; right; left
                have hge1 : (1 : ℝ) ≤ |(q lo' 0 : ℝ) - (q lo 0 : ℝ)| := by
                  have h1z : (1 : ℤ) ≤ |q lo' 0 - q lo 0| := by rcases abs_cases (q lo' 0 - q lo 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                  rw [show (q lo' 0 : ℝ) - (q lo 0 : ℝ) = ((q lo' 0 - q lo 0 : ℤ) : ℝ) by push_cast; ring]
                  exact_mod_cast h1z
                have huX_diff : (uX n (q lo') : ℝ) - a₀ = (scaleL n : ℝ) * ((q lo' 0 : ℝ) - (q lo 0 : ℝ)) := by
                  dsimp only [a₀]; unfold uX; rw [hzsame]; push_cast; ring
                have habs48 : 48 ≤ |(uX n (q lo') : ℝ) - a₀| := by
                  rw [huX_diff, abs_mul, abs_of_pos hLpos]; nlinarith
                have hp_abs : |p 0 - (uX n (q lo') : ℝ)| ≤ 3 := by
                  rw [abs_of_nonneg (by linarith)]; linarith
                have htri := abs_sub_abs_le_abs_sub ((uX n (q lo') : ℝ) - a₀) (-(p 0 - (uX n (q lo') : ℝ)))
                rw [abs_neg, sub_neg_eq_add] at htri
                have hsum : (uX n (q lo') : ℝ) - a₀ + (p 0 - (uX n (q lo') : ℝ)) = p 0 - a₀ := by ring
                rw [hsum] at htri; linarith
              · right; right; right
                have hge1 : (1 : ℝ) ≤ |(q lo' 1 : ℝ) - (q lo 1 : ℝ)| := by
                  have h1z : (1 : ℤ) ≤ |q lo' 1 - q lo 1| := by rcases abs_cases (q lo' 1 - q lo 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                  rw [show (q lo' 1 : ℝ) - (q lo 1 : ℝ) = ((q lo' 1 - q lo 1 : ℤ) : ℝ) by push_cast; ring]
                  exact_mod_cast h1z
                have huY_diff : (uY n (q lo') : ℝ) - b₀ = (scaleL n : ℝ) * ((q lo' 1 : ℝ) - (q lo 1 : ℝ)) := by
                  dsimp only [b₀]; unfold uY; rw [hzsame]; push_cast; ring
                have habs48 : 48 ≤ |(uY n (q lo') : ℝ) - b₀| := by
                  rw [huY_diff, abs_mul, abs_of_pos hLpos]; nlinarith
                have hp_abs : |p 1 - (uY n (q lo') : ℝ)| ≤ 3 := by
                  rw [abs_of_nonneg (by linarith)]; linarith
                have htri := abs_sub_abs_le_abs_sub ((uY n (q lo') : ℝ) - b₀) (-(p 1 - (uY n (q lo') : ℝ)))
                rw [abs_neg, sub_neg_eq_add] at htri
                have hsum : (uY n (q lo') : ℝ) - b₀ + (p 1 - (uY n (q lo') : ℝ)) = p 1 - b₀ := by ring
                rw [hsum] at htri; linarith
            · rcases (show q lo' 2 + 1 ≤ q lo 2 ∨ q lo 2 + 1 ≤ q lo' 2 by omega) with hle | hge
              · left; have : (q lo' 2 : ℝ) + 1 ≤ z₀ := by dsimp only [z₀]; exact_mod_cast hle
                linarith
              · right; left; have : z₀ + 1 ≤ (q lo' 2 : ℝ) := by dsimp only [z₀]; exact_mod_cast hge
                linarith
          · have he_notU : e ∉ U := fun h => hze (Finset.mem_filter.mp (hUsub h)).2
            have hzeq : q e 2 = q (finRotate n e) 2 := not_not.mp hze
            simp only [edgeΓ, if_neg he_notU, shearScale_yR, segment_eq_image, Set.mem_image] at hp
            rcases hp with ⟨t, _, rfl⟩
            have hp2 : ((1 - t) • mk3 (uX n (q e) : ℝ) (uY n (q e) : ℝ) (q e 2 : ℝ) +
                t • mk3 (uX n (q (finRotate n e)) : ℝ) (uY n (q (finRotate n e)) : ℝ) (q (finRotate n e) 2 : ℝ)) 2 =
                (q e 2 : ℝ) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_two, hzeq]; ring
            rw [hp2]
            rcases (show q e 2 ≤ q lo 2 ∨ q lo 2 + 1 ≤ q e 2 by omega) with hle | hge
            · left; dsimp only [z₀]; exact_mod_cast hle
            · right; left; dsimp only [z₀]; exact_mod_cast hge
        exact ((Set.image_congr hfix).trans (Set.image_id' _)).symm
  exact ambient_trans h01 (hrec ZEdges Subset.rfl)

private lemma gamma_eq_pw {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    let ZEdges : Finset (Fin n) := Finset.univ.filter fun i => q i 2 ≠ q (finRotate n i) 2
    let hM : 0 < walkLen q := by have := walkLen_ge_18 hq; omega
    Γcurve q ZEdges =
      (fun s => mk3 (pwGlue hM (piSeg q) s).1 (pwGlue hM (piSeg q) s).2
        (pwGlue hM (zOrigSeg q) s)) '' Icc 0 (walkLen q : ℝ) := by
  intro ZEdges hM
  have hpi_glue : ∀ k (hk : k < walkLen q),
      piSeg q k hk 1 = piSeg q (finRotate (walkLen q) ⟨k, hk⟩).val (finRotate (walkLen q) ⟨k, hk⟩).isLt 0 := by
    intro k hk; simp [piSeg, interp2]
  have hz_glue : ∀ k (hk : k < walkLen q),
      zOrigSeg q k hk 1 = zOrigSeg q (finRotate (walkLen q) ⟨k, hk⟩).val (finRotate (walkLen q) ⟨k, hk⟩).isLt 0 := by
    intro k hk; simp [zOrigSeg]
  have hseg_pw : ∀ k : Fin (walkLen q),
      (fun s => mk3 (pwGlue hM (piSeg q) s).1 (pwGlue hM (piSeg q) s).2 (pwGlue hM (zOrigSeg q) s)) ''
        Icc (k.val : ℝ) ((k.val : ℝ) + 1) =
      segment ℝ
        (mk3 ((walkXY q k.val).1 : ℝ) ((walkXY q k.val).2 : ℝ) (walkZ q k.val))
        (mk3 ((walkXY q (finRotate (walkLen q) k).val).1 : ℝ)
             ((walkXY q (finRotate (walkLen q) k).val).2 : ℝ)
             (walkZ q (finRotate (walkLen q) k).val)) := by
    intro k
    ext x; simp only [Set.mem_image, segment_eq_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s - (k.val : ℝ), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt s hs,
          pwGlue_seg hM (zOrigSeg q) hz_glue k.val k.isLt s hs]
      apply mk3_ext <;> simp [piSeg, zOrigSeg, interp2, mk3_zero, mk3_one, mk3_two]
    · rintro ⟨t, ht, rfl⟩
      have hs : (k.val : ℝ) + t ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨(k.val : ℝ) + t, hs, ?_⟩
      rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt _ hs,
          pwGlue_seg hM (zOrigSeg q) hz_glue k.val k.isLt _ hs, add_sub_cancel_left]
      apply mk3_ext <;> simp [piSeg, zOrigSeg, interp2, mk3_zero, mk3_one, mk3_two]
  have hcov : Icc (0 : ℝ) (walkLen q : ℝ) = ⋃ k : Fin (walkLen q), Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
    ext s; simp only [Set.mem_iUnion]
    constructor
    · intro hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨⟨walkLen q - 1, by omega⟩, ?_, ?_⟩ <;>
          · push_cast [show 1 ≤ walkLen q by omega]; linarith
      · exact ⟨⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hlt⟩, Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨(Nat.cast_nonneg k.val).trans hk1, hk2.trans (by exact_mod_cast k.isLt)⟩
  rw [hcov, Set.image_iUnion]
  have hrhs : (⋃ k : Fin (walkLen q),
        (fun s => mk3 (pwGlue hM (piSeg q) s).1 (pwGlue hM (piSeg q) s).2 (pwGlue hM (zOrigSeg q) s)) ''
          Icc (k.val : ℝ) ((k.val : ℝ) + 1)) =
      ⋃ k : Fin (walkLen q), segment ℝ
        (mk3 ((walkXY q k.val).1 : ℝ) ((walkXY q k.val).2 : ℝ) (walkZ q k.val))
        (mk3 ((walkXY q (finRotate (walkLen q) k).val).1 : ℝ)
             ((walkXY q (finRotate (walkLen q) k).val).2 : ℝ)
             (walkZ q (finRotate (walkLen q) k).val)) :=
    Set.iUnion_congr hseg_pw
  rw [hrhs]
  -- Express each `edgeΓ q ZEdges e` as `⋃ r : Fin (edgeLen q e.val), ...`
  have hedge_sub : ∀ e : Fin n, edgeΓ q ZEdges e =
      ⋃ r : Fin (edgeLen q e.val), segment ℝ
        (mk3 ((walkXYAt q e r.val).1 : ℝ) ((walkXYAt q e r.val).2 : ℝ) (walkZAt q e r.val))
        (mk3 ((walkXYAt q e (r.val + 1)).1 : ℝ) ((walkXYAt q e (r.val + 1)).2 : ℝ) (walkZAt q e (r.val + 1))) := by
    intro e
    unfold edgeΓ
    by_cases hze : q e 2 ≠ q (finRotate n e) 2
    · have heZ : e ∈ ZEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze⟩
      have hlen : edgeLen q e.val = 6 := by unfold edgeLen; rw [dif_pos e.isLt, if_pos hze]
      rw [if_pos heZ]
      ext p; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨r, hr⟩ => ⟨⟨r.val, by omega⟩, hr⟩⟩
    · have heZ : e ∉ ZEdges := fun h => hze (Finset.mem_filter.mp h).2
      have hzeq : q e 2 = q (finRotate n e) 2 := not_not.mp hze
      have hlen : edgeLen q e.val = scaleL n := by unfold edgeLen; rw [dif_pos e.isLt, if_neg hze]
      have hLpos : 0 < scaleL n := by unfold scaleL; omega
      have hLne : (scaleL n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
      rw [if_neg heZ, shearScale_yR, shearScale_yR, segment_subdiv _ _ hLpos]
      have hpt : ∀ r : ℕ,
          (1 - (r : ℝ) / (scaleL n : ℝ)) • mk3 (uX n (q e) : ℝ) (uY n (q e) : ℝ) (q e 2 : ℝ) +
          ((r : ℝ) / (scaleL n : ℝ)) • mk3 (uX n (q (finRotate n e)) : ℝ) (uY n (q (finRotate n e)) : ℝ) (q (finRotate n e) 2 : ℝ) =
          mk3 ((walkXYAt q e r).1 : ℝ) ((walkXYAt q e r).2 : ℝ) (walkZAt q e r) := by
        intro r
        rcases adj_cases (hq.2.2.2 e) with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨_, _, hz1⟩
        · have hne0 : q e 0 ≠ q (finRotate n e) 0 := by
            rcases abs_cases (q e 0 - q (finRotate n e) 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          unfold walkXYAt walkZAt; rw [if_neg hze, if_pos hne0, if_neg hze]
          apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_zero, mk3_one, mk3_two, uX, uY, hzeq, hy]
          · push_cast; field_simp [hLne]; ring
          · push_cast; ring
          · ring
        · unfold walkXYAt walkZAt; rw [if_neg hze, if_neg (not_not.mpr hx), if_neg hze]
          apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_zero, mk3_one, mk3_two, uX, uY, hzeq, hx]
          · push_cast; ring
          · push_cast; field_simp [hLne]; ring
          · ring
        · rw [hzeq, sub_self, abs_zero] at hz1; omega
      ext p; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.val, by omega⟩, ?_⟩; dsimp only at hr ⊢; rwa [hpt r.val, hpt (r.val + 1)] at hr
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.val, by omega⟩, ?_⟩; dsimp only at hr ⊢; rwa [hpt r.val, hpt (r.val + 1)]
  change (⋃ e : Fin n, edgeΓ q ZEdges e) = _
  simp_rw [hedge_sub]
  ext p; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨e, r, hp⟩
    have hk_lt : psum (edgeLen q) e.val + r.val < walkLen q := by
      have h1 : psum (edgeLen q) e.val + r.val < psum (edgeLen q) (e.val + 1) := by simp only [psum]; omega
      exact lt_of_lt_of_le h1 (psum_mono (edgeLen q) (by omega))
    refine ⟨⟨psum (edgeLen q) e.val + r.val, hk_lt⟩, ?_⟩
    have ha := walk_at_psum q e r.isLt
    have hn := walk_next hq ⟨psum (edgeLen q) e.val + r.val, hk_lt⟩
    dsimp only at hn ⊢
    rw [ha.2.2.1, ha.2.2.2, hn.1, hn.2]
    have he_eq : (⟨walkEdge q (psum (edgeLen q) e.val + r.val), (walkEdge_spec hk_lt).1⟩ : Fin n) = e :=
      Fin.ext ha.1
    rw [he_eq, ha.2.1]; exact hp
  · rintro ⟨k, hp⟩
    obtain ⟨he_lt, _, hr_lt⟩ := walkEdge_spec k.isLt
    set e : Fin n := ⟨walkEdge q k.val, he_lt⟩
    refine ⟨e, ⟨walkOff q k.val, hr_lt⟩, ?_⟩
    have hcur_xy : walkXY q k.val = walkXYAt q e (walkOff q k.val) := by unfold walkXY; rw [dif_pos he_lt]
    have hcur_z : walkZ q k.val = walkZAt q e (walkOff q k.val) := by unfold walkZ; rw [dif_pos he_lt]
    have hn := walk_next hq k
    rw [hcur_xy, hcur_z, hn.1, hn.2] at hp; exact hp

private lemma curveTilt_eq_bridge {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    let m := liftLen q
    let x := liftX q
    let V_all : Finset (Fin m) := Finset.univ.filter fun i =>
      (x i 0, x i 1) = (x (finRotate m i) 0, x (finRotate m i) 1)
    let hM : 0 < walkLen q := by have := walkLen_ge_18 hq; omega
    curveTilt x V_all =
      (fun s => mk3 (pwGlue hM (piSeg q) s).1 (pwGlue hM (piSeg q) s).2
        (pwGlue hM (zBridgeSeg q) s)) '' Icc 0 (walkLen q : ℝ) := by
  dsimp only
  set V_all : Finset (Fin (liftLen q)) := Finset.univ.filter fun i =>
    (liftX q i 0, liftX q i 1) = (liftX q (finRotate (liftLen q) i) 0, liftX q (finRotate (liftLen q) i) 1)
  have hM : 0 < walkLen q := by have := walkLen_ge_18 hq; omega
  have hpi_glue : ∀ k (hk : k < walkLen q),
      piSeg q k hk 1 = piSeg q (finRotate (walkLen q) ⟨k, hk⟩).val (finRotate (walkLen q) ⟨k, hk⟩).isLt 0 := by
    intro k hk; simp [piSeg, interp2]
  have hzb_glue : ∀ k (hk : k < walkLen q),
      zBridgeSeg q k hk 1 = zBridgeSeg q (finRotate (walkLen q) ⟨k, hk⟩).val (finRotate (walkLen q) ⟨k, hk⟩).isLt 0 := by
    intro k hk
    simp only [zBridgeSeg, show ¬ ((1 : ℝ) ≤ 1 / 8) by norm_num, ↓reduceIte,
      show ((0 : ℝ) ≤ 1 / 8) by norm_num, mul_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg (Int.cast (R := ℝ)) (zEnd_eq_zStart_next hq ⟨k, hk⟩)
  -- Characterize `i ∈ V_all ↔ vertCount q (liftSite q i.val) = 2 ∧ liftOff q i.val = 0`
  have hV_iff : ∀ i : Fin (liftLen q), i ∈ V_all ↔ vertCount q (liftSite q i.val) = 2 ∧ liftOff q i.val = 0 := by
    intro i
    obtain ⟨hk_lt, _, hr_lt⟩ := liftSite_spec i.isLt
    have hns := liftX_next_site hq i
    have hvc := (vertCount_cases hq (liftSite q i.val)).1
    simp only [V_all, Finset.mem_filter, Finset.mem_univ, true_and]
    change walkXY q (liftSite q i.val) = walkXY q (liftSite q (finRotate (liftLen q) i).val) ↔ _
    by_cases hlt : liftOff q i.val + 1 < vertCount q (liftSite q i.val)
    · have h1 := hns.1 hlt
      rw [h1.2.1]
      exact ⟨fun _ => ⟨by rcases hvc with h | h <;> omega, by rcases hvc with h | h <;> omega⟩, fun _ => rfl⟩
    · have heq : liftOff q i.val + 1 = vertCount q (liftSite q i.val) := by omega
      have h2 := hns.2 heq
      rw [h2.1]
      have hne : walkXY q (liftSite q i.val) ≠ walkXY q (finRotate (walkLen q) ⟨liftSite q i.val, hk_lt⟩).val := by
        intro hsame
        have hst := walkXY_step hq ⟨liftSite q i.val, hk_lt⟩
        rw [hsame, sub_self, sub_self, abs_zero, add_zero] at hst; omega
      exact ⟨fun h => (hne h).elim, fun ⟨h2v, hr0⟩ => by omega⟩
  have hpred_notV : ∀ i : Fin (liftLen q), liftOff q i.val = 0 → (finRotate (liftLen q)).symm i ∉ V_all := by
    intro i hi0 hmem
    obtain ⟨hvc2, hj0⟩ := (hV_iff _).mp hmem
    have h1 := (liftX_next_site hq ((finRotate (liftLen q)).symm i)).1 (by dsimp only; omega)
    simp only [Equiv.apply_symm_apply] at h1
    have h1' := h1.2.2; omega
  have hcov : Icc (0 : ℝ) (walkLen q : ℝ) = ⋃ k : Fin (walkLen q), Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
    ext s; simp only [Set.mem_iUnion]
    constructor
    · intro hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨⟨walkLen q - 1, by omega⟩, ?_, ?_⟩ <;>
          · push_cast [show 1 ≤ walkLen q by omega]; linarith
      · exact ⟨⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hlt⟩, Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨(Nat.cast_nonneg k.val).trans hk1, hk2.trans (by exact_mod_cast k.isLt)⟩
  rw [hcov, Set.image_iUnion]
  -- Match each site `k : Fin (walkLen q)` with its 1 or 2 edges in `curveTilt (liftX q) V_all`
  have hsite_eq : ∀ k : Fin (walkLen q),
      (⋃ (i : Fin (liftLen q)) (_ : liftSite q i.val = k.val), edgeSet (liftX q) V_all i) =
      (fun s => mk3 (pwGlue hM (piSeg q) s).1 (pwGlue hM (piSeg q) s).2 (pwGlue hM (zBridgeSeg q) s)) ''
        Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
    intro k
    have hvc := vertCount_cases hq k.val
    rcases hvc.1 with hvc1 | hvc2
    · -- Single vertex `i₀` at site `k`
      have hi0_lt : psum (vertCount q) k.val < liftLen q := by
        have h1 : psum (vertCount q) k.val < psum (vertCount q) (k.val + 1) := by simp only [psum]; omega
        exact lt_of_lt_of_le h1 (psum_mono (vertCount q) (by omega))
      set i₀ : Fin (liftLen q) := ⟨psum (vertCount q) k.val, hi0_lt⟩
      have ha0 := liftX_at_psum q k.isLt (show 0 < vertCount q k.val by omega) (by simpa using hi0_lt)
      simp only [add_zero] at ha0
      have ha0_s : liftSite q i₀.val = k.val := ha0.1
      have ha0_o : liftOff q i₀.val = 0 := ha0.2.1
      have honly : ∀ i : Fin (liftLen q), liftSite q i.val = k.val ↔ i = i₀ := fun i => by
        constructor
        · intro hs; obtain ⟨_, hi_eq, hr_lt⟩ := liftSite_spec i.isLt
          rw [hs] at hi_eq hr_lt; apply Fin.ext; dsimp only [i₀]; omega
        · rintro rfl; exact ha0_s
      have hnotV : i₀ ∉ V_all := fun h => by have := ((hV_iff i₀).mp h).1; rw [ha0_s] at this; omega
      have hnotP : (finRotate (liftLen q)).symm i₀ ∉ V_all := hpred_notV i₀ ha0_o
      have hns := (liftX_next_site hq i₀).2 (by dsimp only; rw [ha0_s, ha0_o, hvc1])
      have hk_eq0 : (⟨liftSite q i₀.val, (liftSite_spec i₀.isLt).1⟩ : Fin (walkLen q)) = k := Fin.ext ha0_s
      rw [hk_eq0] at hns
      have hzeq : zStartInt q k.val = zEndInt q k.val := hvc.2.1 hvc1
      have hyR0 : yR (liftX q) i₀ = mk3 ((walkXY q k.val).1 : ℝ) ((walkXY q k.val).2 : ℝ) (zEndInt q k.val : ℝ) := by
        apply mk3_ext
        · change ((walkXY q (liftSite q i₀.val)).1 : ℝ) = _; rw [ha0_s, mk3_zero]
        · change ((walkXY q (liftSite q i₀.val)).2 : ℝ) = _; rw [ha0_s, mk3_one]
        · simp only [yR, mk3_two]
          change (((if liftOff q i₀.val = 0 then zStartInt q (liftSite q i₀.val) else zEndInt q (liftSite q i₀.val)) : ℤ) : ℝ) = _
          rw [ha0_s, ha0_o, if_pos rfl, hzeq]
      have hyRn : yR (liftX q) (finRotate (liftLen q) i₀) =
          mk3 ((walkXY q (finRotate (walkLen q) k).val).1 : ℝ)
              ((walkXY q (finRotate (walkLen q) k).val).2 : ℝ) (zEndInt q k.val : ℝ) := by
        apply mk3_ext
        · change ((walkXY q (liftSite q (finRotate (liftLen q) i₀).val)).1 : ℝ) = _; rw [hns.1, mk3_zero]
        · change ((walkXY q (liftSite q (finRotate (liftLen q) i₀).val)).2 : ℝ) = _; rw [hns.1, mk3_one]
        · simp only [yR, mk3_two]
          change (((if liftOff q (finRotate (liftLen q) i₀).val = 0 then
                    zStartInt q (liftSite q (finRotate (liftLen q) i₀).val)
                  else zEndInt q (liftSite q (finRotate (liftLen q) i₀).val)) : ℤ) : ℝ) = _
          rw [hns.1, hns.2, if_pos rfl]
          exact congrArg (Int.cast (R := ℝ)) (zEnd_eq_zStart_next hq k).symm
      ext p; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, hi, hp⟩
        rw [(honly i).mp hi] at hp
        simp only [edgeSet, if_neg hnotV, if_neg hnotP, hyR0, hyRn, segment_eq_image, Set.mem_image] at hp
        rcases hp with ⟨t, ht, rfl⟩
        have hs : (k.val : ℝ) + t ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨(k.val : ℝ) + t, hs, ?_⟩
        rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt _ hs,
            pwGlue_seg hM (zBridgeSeg q) hzb_glue k.val k.isLt _ hs, add_sub_cancel_left]
        apply mk3_ext
        · simp [piSeg, interp2, mk3_zero]
        · simp [piSeg, interp2, mk3_one]
        · simp only [zBridgeSeg, hzeq, mk3_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
      · rintro ⟨s, hs, rfl⟩
        refine ⟨i₀, ha0_s, ?_⟩
        simp only [edgeSet, if_neg hnotV, if_neg hnotP, hyR0, hyRn, segment_eq_image, Set.mem_image]
        refine ⟨s - (k.val : ℝ), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt s hs,
            pwGlue_seg hM (zBridgeSeg q) hzb_glue k.val k.isLt s hs]
        apply mk3_ext
        · simp [piSeg, interp2, mk3_zero]
        · simp [piSeg, interp2, mk3_one]
        · simp only [zBridgeSeg, hzeq, mk3_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
    · -- Two vertices `i₀`, `i₁` at site `k`
      have hi1_lt : psum (vertCount q) k.val + 1 < liftLen q := by
        have h1 : psum (vertCount q) k.val + 1 < psum (vertCount q) (k.val + 1) := by simp only [psum]; omega
        exact lt_of_lt_of_le h1 (psum_mono (vertCount q) (by omega))
      set i₀ : Fin (liftLen q) := ⟨psum (vertCount q) k.val, by omega⟩
      set i₁ : Fin (liftLen q) := ⟨psum (vertCount q) k.val + 1, hi1_lt⟩
      have ha0 := liftX_at_psum q k.isLt (show 0 < vertCount q k.val by omega)
        (by simpa using (show psum (vertCount q) k.val < liftLen q by omega))
      have ha1 := liftX_at_psum q k.isLt (show 1 < vertCount q k.val by omega) hi1_lt
      simp only [add_zero] at ha0
      have ha0_s : liftSite q i₀.val = k.val := ha0.1
      have ha0_o : liftOff q i₀.val = 0 := ha0.2.1
      have ha1_s : liftSite q i₁.val = k.val := ha1.1
      have ha1_o : liftOff q i₁.val = 1 := ha1.2.1
      have hrot0 : finRotate (liftLen q) i₀ = i₁ := by
        have h1 := (liftX_next_site hq i₀).1 (by dsimp only; rw [ha0_s, ha0_o, hvc2]; omega)
        exact Fin.ext h1.1
      have hsymm1 : (finRotate (liftLen q)).symm i₁ = i₀ := by rw [← hrot0, Equiv.symm_apply_apply]
      have hi0V : i₀ ∈ V_all := (hV_iff i₀).mpr ⟨by rw [ha0_s]; exact hvc2, ha0_o⟩
      have hi1notV : i₁ ∉ V_all := fun h => by have := ((hV_iff i₁).mp h).2; rw [ha1_o] at this; omega
      have hns1 := (liftX_next_site hq i₁).2 (by dsimp only; rw [ha1_s, ha1_o, hvc2])
      have hk_eq1 : (⟨liftSite q i₁.val, (liftSite_spec i₁.isLt).1⟩ : Fin (walkLen q)) = k := Fin.ext ha1_s
      rw [hk_eq1] at hns1
      have hboth : ∀ i : Fin (liftLen q), liftSite q i.val = k.val ↔ i = i₀ ∨ i = i₁ := fun i => by
        constructor
        · intro hs; obtain ⟨_, hi_eq, hr_lt⟩ := liftSite_spec i.isLt
          rw [hs] at hi_eq hr_lt
          rcases (show liftOff q i.val = 0 ∨ liftOff q i.val = 1 by omega) with h0 | h1
          · left; apply Fin.ext; dsimp only [i₀]; omega
          · right; apply Fin.ext; dsimp only [i₁]; omega
        · rintro (rfl | rfl)
          · exact ha0_s
          · exact ha1_s
      -- Endpoints for `edgeSet i₀` and `edgeSet i₁`
      have hxy0 : liftX q i₀ 0 = (walkXY q k.val).1 ∧ liftX q i₀ 1 = (walkXY q k.val).2 ∧
          liftX q i₀ 2 = zStartInt q k.val := by
        refine ⟨by change (walkXY q (liftSite q i₀.val)).1 = _; rw [ha0_s],
                by change (walkXY q (liftSite q i₀.val)).2 = _; rw [ha0_s],
                by change (if liftOff q i₀.val = 0 then zStartInt q (liftSite q i₀.val)
                           else zEndInt q (liftSite q i₀.val)) = _
                   rw [ha0_s, ha0_o, if_pos rfl]⟩
      have hxy1 : liftX q i₁ 0 = (walkXY q k.val).1 ∧ liftX q i₁ 1 = (walkXY q k.val).2 ∧
          liftX q i₁ 2 = zEndInt q k.val := by
        refine ⟨by change (walkXY q (liftSite q i₁.val)).1 = _; rw [ha1_s],
                by change (walkXY q (liftSite q i₁.val)).2 = _; rw [ha1_s],
                by change (if liftOff q i₁.val = 0 then zStartInt q (liftSite q i₁.val)
                           else zEndInt q (liftSite q i₁.val)) = _
                   rw [ha1_s, ha1_o, if_neg (by omega)]⟩
      have hxyn : liftX q (finRotate (liftLen q) i₁) 0 = (walkXY q (finRotate (walkLen q) k).val).1 ∧
          liftX q (finRotate (liftLen q) i₁) 1 = (walkXY q (finRotate (walkLen q) k).val).2 ∧
          liftX q (finRotate (liftLen q) i₁) 2 = zEndInt q k.val := by
        refine ⟨by change (walkXY q (liftSite q (finRotate (liftLen q) i₁).val)).1 = _; rw [hns1.1],
                by change (walkXY q (liftSite q (finRotate (liftLen q) i₁).val)).2 = _; rw [hns1.1],
                by change (if liftOff q (finRotate (liftLen q) i₁).val = 0 then
                             zStartInt q (liftSite q (finRotate (liftLen q) i₁).val)
                           else zEndInt q (liftSite q (finRotate (liftLen q) i₁).val)) = _
                   rw [hns1.1, hns1.2, if_pos rfl]; exact (zEnd_eq_zStart_next hq k).symm⟩
      ext p; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, hi, hp⟩
        rcases (hboth i).mp hi with rfl | rfl
        · -- `i = i₀`: maps to `[k, k + 1/8]`
          simp only [edgeSet, if_pos hi0V, hrot0, segment_eq_image, Set.mem_image] at hp
          rcases hp with ⟨t, ht, rfl⟩
          have hs : (k.val : ℝ) + t / 8 ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          refine ⟨(k.val : ℝ) + t / 8, hs, ?_⟩
          rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt _ hs,
              pwGlue_seg hM (zBridgeSeg q) hzb_glue k.val k.isLt _ hs, add_sub_cancel_left]
          apply mk3_ext
          · simp only [piSeg, interp2, mk3_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy0.1, hxy1.1, hxyn.1]; ring
          · simp only [piSeg, interp2, mk3_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy0.2.1, hxy1.2.1, hxyn.2.1]; ring
          · simp only [zBridgeSeg, if_pos (show t / 8 ≤ 1 / 8 by linarith [ht.2]), mk3_two,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hxy0.2.2, hxy1.2.2]; ring
        · -- `i = i₁`: maps to `[k + 1/8, k + 1]`
          simp only [edgeSet, if_neg hi1notV, hsymm1, if_pos hi0V, segment_eq_image, Set.mem_image] at hp
          rcases hp with ⟨t, ht, rfl⟩
          have hs : (k.val : ℝ) + (1 + 7 * t) / 8 ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) :=
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          refine ⟨(k.val : ℝ) + (1 + 7 * t) / 8, hs, ?_⟩
          rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt _ hs,
              pwGlue_seg hM (zBridgeSeg q) hzb_glue k.val k.isLt _ hs, add_sub_cancel_left]
          apply mk3_ext
          · simp only [piSeg, interp2, mk3_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy1.1, hxyn.1]; ring
          · simp only [piSeg, interp2, mk3_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy1.2.1, hxyn.2.1]; ring
          · simp only [zBridgeSeg, mk3_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy1.2.2, hxyn.2.2]
            split_ifs with hle
            · have ht0 : t = 0 := by linarith [ht.1]
              subst ht0; ring
            · ring
      · rintro ⟨s, hs, rfl⟩
        rw [pwGlue_seg hM (piSeg q) hpi_glue k.val k.isLt s hs,
            pwGlue_seg hM (zBridgeSeg q) hzb_glue k.val k.isLt s hs]
        set u := s - (k.val : ℝ)
        rcases le_or_gt u (1 / 8) with hu | hu
        · refine ⟨i₀, ha0_s, ?_⟩
          simp only [edgeSet, if_pos hi0V, hrot0, segment_eq_image, Set.mem_image]
          refine ⟨8 * u, ⟨by dsimp only [u]; linarith [hs.1], by linarith⟩, ?_⟩
          apply mk3_ext
          · simp only [piSeg, interp2, mk3_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy0.1, hxy1.1, hxyn.1]; ring
          · simp only [piSeg, interp2, mk3_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy0.2.1, hxy1.2.1, hxyn.2.1]; ring
          · simp only [zBridgeSeg, if_pos hu, mk3_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              yR, hxy0.2.2, hxy1.2.2]
        · refine ⟨i₁, ha1_s, ?_⟩
          simp only [edgeSet, if_neg hi1notV, hsymm1, if_pos hi0V, segment_eq_image, Set.mem_image]
          refine ⟨(8 * u - 1) / 7, ⟨by linarith, by dsimp only [u]; linarith [hs.2]⟩, ?_⟩
          apply mk3_ext
          · simp only [piSeg, interp2, mk3_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy1.1, hxyn.1]; ring
          · simp only [piSeg, interp2, mk3_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
              hxy1.2.1, hxyn.2.1]; ring
          · simp only [zBridgeSeg, if_neg (not_le.mpr hu), mk3_two, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, yR, hxy1.2.2, hxyn.2.2]; ring
  ext p
  change p ∈ (⋃ i : Fin (liftLen q), edgeSet (liftX q) V_all i) ↔ _
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hp⟩
    obtain ⟨hk_lt, _, _⟩ := liftSite_spec i.isLt
    refine ⟨⟨liftSite q i.val, hk_lt⟩, ?_⟩
    rw [← hsite_eq ⟨liftSite q i.val, hk_lt⟩]
    simp only [Set.mem_iUnion]; exact ⟨i, rfl, hp⟩
  · rintro ⟨k, hp⟩
    rw [← hsite_eq k] at hp
    simp only [Set.mem_iUnion] at hp
    rcases hp with ⟨i, _, hi⟩; exact ⟨i, hi⟩

private lemma stage_all_ambient_isotopy {n : ℕ} {q : Fin n → Fin 3 → ℤ} (hq : q ∈ polygons n) :
    AmbientIsotopic (curve (liftX q)) (curve q) := by
  set m := liftLen q
  set x := liftX q
  set M₀ := walkLen q
  have hM18 : 18 ≤ M₀ := walkLen_ge_18 hq
  have hM_pos : 0 < M₀ := by omega
  have hm18 : 18 ≤ m := liftLen_ge_18 hq
  obtain ⟨hx_poly, hP1, _, _, _, _, _⟩ := liftX_polygon_and_props hq
  change x ∈ polygons m at hx_poly
  -- Stage 4: `curve x ≃ curveTilt x V_all = Γ₃`
  have hadj_dec : ∀ i : Fin m,
      (x i 2 = x (finRotate m i) 2 ∧
        |x i 0 - x (finRotate m i) 0| + |x i 1 - x (finRotate m i) 1| = 1 ∧
        (x i 0, x i 1) ≠ (x (finRotate m i) 0, x (finRotate m i) 1)) ∨
      ((x i 0, x i 1) = (x (finRotate m i) 0, x (finRotate m i) 1) ∧
        |x i 2 - x (finRotate m i) 2| = 1) := by
    intro i
    rcases adj_cases (hx_poly.2.2.2 i) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; refine ⟨h2, by rw [h1, sub_self, abs_zero, add_zero]; exact h0, fun heq => ?_⟩
      have hf := congrArg Prod.fst heq; dsimp only at hf; rw [hf, sub_self, abs_zero] at h0; omega
    · left; refine ⟨h2, by rw [h0, sub_self, abs_zero, zero_add]; exact h1, fun heq => ?_⟩
      have hs := congrArg Prod.snd heq; dsimp only at hs; rw [hs, sub_self, abs_zero] at h1; omega
    · right; exact ⟨Prod.ext h0 h1, h2⟩
  have hcyc_m := OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next (m := m)
  have hvert_props : ∀ v : Fin m, (x v 0, x v 1) = (x (finRotate m v) 0, x (finRotate m v) 1) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, (x k 0, x k 1) = (x v 0, x v 1) → k = v ∨ k = finRotate m v) ∧
      (x (finRotate m v) 0, x (finRotate m v) 1) ≠
        (x (finRotate m (finRotate m v)) 0, x (finRotate m (finRotate m v)) 1) ∧
      (x ⟨v.val - 1, by omega⟩ 0, x ⟨v.val - 1, by omega⟩ 1) ≠ (x v 0, x v 1) := by
    intro v hv
    have hv0 : v.val ≠ 0 := by
      intro h0
      have hnv : (finRotate m v).val = 1 := by rcases hcyc_m v with h | ⟨_, h⟩ <;> omega
      have := (hP1 v (finRotate m v) (by omega) hv).1; omega
    have hvm : v.val + 1 ≠ m := by
      intro hm'
      have hnv : (finRotate m v).val = 0 := by rcases hcyc_m v with h | ⟨h, _⟩ <;> omega
      have := (hP1 (finRotate m v) v (by omega) hv.symm).1; omega
    have hnv : (finRotate m v).val = v.val + 1 := by
      rcases hcyc_m v with h | ⟨_, h⟩
      · exact h
      · exact (hvm h).elim
    have hall := (hP1 v (finRotate m v) (by omega) hv).2
    refine ⟨by omega, by omega, hnv, hall, ?_, ?_⟩
    · intro hnext
      rcases hall (finRotate m (finRotate m v)) (hv.trans hnext).symm with h | h
      · have := congrArg Fin.val h; rcases hcyc_m (finRotate m v) with h' | ⟨h', _⟩ <;> omega
      · exact (finRotate m).injective.ne (fun he => by have := congrArg Fin.val he; omega) h
    · intro hprev
      rcases hall ⟨v.val - 1, by omega⟩ hprev with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega)
  have htilt_x := stage1_tilt_all x hadj_dec hvert_props
  rw [curveTilt_eq_bridge hq] at htilt_x
  -- Stage 1+2: `curve q ≃ Γ₂`
  have h02 := stage_shear_and_staircases hq
  have hgp := gamma_eq_pw hq
  dsimp only at h02 hgp
  rw [hgp] at h02
  -- Stage 3: `Γ₂ ≃ Γ₃` via `stage2_match_heights`
  have hpi_glue : ∀ k (hk : k < M₀),
      piSeg q k hk 1 = piSeg q (finRotate M₀ ⟨k, hk⟩).val (finRotate M₀ ⟨k, hk⟩).isLt 0 := by
    intro k hk; simp [piSeg, interp2]
  have hzo_glue : ∀ k (hk : k < M₀),
      zOrigSeg q k hk 1 = zOrigSeg q (finRotate M₀ ⟨k, hk⟩).val (finRotate M₀ ⟨k, hk⟩).isLt 0 := by
    intro k hk; simp [zOrigSeg]
  have hzb_glue : ∀ k (hk : k < M₀),
      zBridgeSeg q k hk 1 = zBridgeSeg q (finRotate M₀ ⟨k, hk⟩).val (finRotate M₀ ⟨k, hk⟩).isLt 0 := by
    intro k hk
    simp only [zBridgeSeg, show ¬ ((1 : ℝ) ≤ 1 / 8) by norm_num, ↓reduceIte,
      show ((0 : ℝ) ≤ 1 / 8) by norm_num, mul_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg (Int.cast (R := ℝ)) (zEnd_eq_zStart_next hq ⟨k, hk⟩)
  have hpi_cont : Continuous (pwGlue hM_pos (piSeg q)) := by
    refine pwGlue_continuous hM_pos (piSeg q) (fun k hk => ?_) hpi_glue
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)) |>.continuousOn
  have hzo_cont : Continuous (pwGlue hM_pos (zOrigSeg q)) := by
    refine pwGlue_continuous hM_pos (zOrigSeg q) (fun k hk => ?_) hzo_glue
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  have hzb_cont : Continuous (pwGlue hM_pos (zBridgeSeg q)) := by
    refine pwGlue_continuous hM_pos (zBridgeSeg q) (fun k hk => ?_) hzb_glue
    refine Continuous.continuousOn ?_
    refine Continuous.if_le
      (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
        ((continuous_const.mul continuous_id).mul continuous_const))
      continuous_const continuous_id continuous_const fun t ht => ?_
    rw [ht]; ring
  have hpi_nat : ∀ k : Fin M₀, pwGlue hM_pos (piSeg q) (k.val : ℝ) = toR2 (walkXY q k.val) := by
    intro k
    rw [pwGlue_seg hM_pos (piSeg q) hpi_glue k.val k.isLt (k.val : ℝ) ⟨le_rfl, by linarith⟩]
    simp [piSeg, interp2, toR2]
  have hzo_nat : ∀ k : Fin M₀, pwGlue hM_pos (zOrigSeg q) (k.val : ℝ) = walkZ q k.val := by
    intro k
    rw [pwGlue_seg hM_pos (zOrigSeg q) hzo_glue k.val k.isLt (k.val : ℝ) ⟨le_rfl, by linarith⟩]
    simp [zOrigSeg]
  have hzb_nat : ∀ k : Fin M₀, pwGlue hM_pos (zBridgeSeg q) (k.val : ℝ) = (zStartInt q k.val : ℝ) := by
    intro k
    rw [pwGlue_seg hM_pos (zBridgeSeg q) hzb_glue k.val k.isLt (k.val : ℝ) ⟨le_rfl, by linarith⟩]
    simp [zBridgeSeg]
  have hW0_uniq : ∀ j : Fin M₀, walkXY q j.val = walkXY q 0 → j.val = 0 := by
    intro j hj
    by_contra hne
    have hdb := walk_double_bounds hq (k₁ := ⟨0, hM_pos⟩) (k₂ := j) (fun h => hne (congrArg Fin.val h).symm) hj.symm
    dsimp only at hdb; omega
  have h23 : AmbientIsotopic
      ((fun s => mk3 (pwGlue hM_pos (piSeg q) s).1 (pwGlue hM_pos (piSeg q) s).2
        (pwGlue hM_pos (zOrigSeg q) s)) '' Icc 0 (M₀ : ℝ))
      ((fun s => mk3 (pwGlue hM_pos (piSeg q) s).1 (pwGlue hM_pos (piSeg q) s).2
        (pwGlue hM_pos (zBridgeSeg q) s)) '' Icc 0 (M₀ : ℝ)) := by
    refine stage2_match_heights hM_pos (fun k : Fin M₀ => walkXY q k.val)
      (walkXY_step hq) (walk_edge_unique hq)
      (fun a b hab hqab k hk => walk_no_triple hq (fun h => by have := congrArg Fin.val h; omega) hqab hk)
      hW0_uniq (pwGlue hM_pos (piSeg q)) hpi_cont
      (fun k hk s hs => pwGlue_seg hM_pos (piSeg q) hpi_glue k hk s hs)
      hpi_nat
      (by have hM_rp : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM_pos
          simp [pwGlue, show ¬ ((M₀ : ℝ) ≤ 0) by linarith, piSeg, interp2, toR2])
      (pwGlue hM_pos (zOrigSeg q)) (pwGlue hM_pos (zBridgeSeg q))
      hzo_cont.continuousOn hzb_cont.continuousOn
      (by have hM_rp : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM_pos
          simp [pwGlue, show ¬ ((M₀ : ℝ) ≤ 0) by linarith])
      (by have hM_rp : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM_pos
          simp [pwGlue, show ¬ ((M₀ : ℝ) ≤ 0) by linarith])
      ?_
    intro a b hab hqab
    have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
    have hc := walk_collision_class hq hne hqab
    have hea := (walkEdge_spec a.isLt).1
    have heb := (walkEdge_spec b.isLt).1
    have hza : walkZ q a.val = (q ⟨walkEdge q a.val, hea⟩ 2 : ℝ) := by
      unfold walkZ; rw [dif_pos hea]; unfold walkZAt
      have hz0 : q ⟨walkEdge q a.val, hea⟩ 2 = q (finRotate n ⟨walkEdge q a.val, hea⟩) 2 := by
        rcases hc.1 with ⟨hx, _⟩ | ⟨hy, _⟩ <;>
        rcases adj_cases (hq.2.2.2 ⟨walkEdge q a.val, hea⟩) with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨hx0, hy0, _⟩
        · exact hz
        · exact hz
        · exact (hx hx0).elim
        · exact hz
        · exact hz
        · exact (hy hy0).elim
      rw [if_neg (not_not.mpr hz0)]
    have hzb : walkZ q b.val = (q ⟨walkEdge q b.val, heb⟩ 2 : ℝ) := by
      unfold walkZ; rw [dif_pos heb]; unfold walkZAt
      have hz0 : q ⟨walkEdge q b.val, heb⟩ 2 = q (finRotate n ⟨walkEdge q b.val, heb⟩) 2 := by
        rcases hc.1 with ⟨_, hy⟩ | ⟨_, hx⟩ <;>
        rcases adj_cases (hq.2.2.2 ⟨walkEdge q b.val, heb⟩) with ⟨_, _, hz⟩ | ⟨_, _, hz⟩ | ⟨hx0, hy0, _⟩
        · exact hz
        · exact hz
        · exact (hy hy0).elim
        · exact hz
        · exact hz
        · exact (hx hx0).elim
      rw [if_neg (not_not.mpr hz0)]
    rw [hzo_nat a, hzo_nat b, hzb_nat a, hzb_nat b, hza, hzb]
    have hzne : q ⟨walkEdge q a.val, hea⟩ 2 ≠ q ⟨walkEdge q b.val, heb⟩ 2 := hc.2.2.2.2.2.1
    rcases hc.1 with ⟨hxa, _⟩ | ⟨_, hxb⟩
    · have haH : isHCross q a.val = true :=
        isHCross_iff.mpr ⟨a.isLt, hea, hxa, b.val, b.isLt, fun h => hne (Fin.ext h.symm), hqab.symm⟩
      have hpa : partnerIdx q a.val = b.val := partnerIdx_spec hq a.isLt b.isLt (fun h => hne (Fin.ext h.symm)) hqab.symm
      have hba := isHCross_bounds hq haH
      rw [hpa] at hba
      have hzs_b : zStartInt q b.val = 0 := by simp [zStartInt, hba.2.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.2.2.1]
      have hzs_a : zStartInt q a.val = bSign q a.val := by simp [zStartInt, haH]
      rw [hzs_a, hzs_b]
      unfold bSign; simp only [hpa, dif_pos heb, dif_pos hea]
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · left; rw [if_neg (not_lt.mpr hlt.le)]; exact ⟨by exact_mod_cast hlt, by norm_num⟩
      · right; rw [if_pos hgt]; exact ⟨by exact_mod_cast hgt, by norm_num⟩
    · have hbH : isHCross q b.val = true :=
        isHCross_iff.mpr ⟨b.isLt, heb, hxb, a.val, a.isLt, fun h => hne (Fin.ext h), hqab⟩
      have hpb : partnerIdx q b.val = a.val := partnerIdx_spec hq b.isLt a.isLt (fun h => hne (Fin.ext h)) hqab
      have hbb := isHCross_bounds hq hbH
      rw [hpb] at hbb
      have hzs_a : zStartInt q a.val = 0 := by simp [zStartInt, hbb.2.2.2.2.2.2.2.2.2.1, hbb.2.2.2.2.2.2.2.2.2.2.1]
      have hzs_b : zStartInt q b.val = bSign q b.val := by simp [zStartInt, hbH]
      rw [hzs_a, hzs_b]
      unfold bSign; simp only [hpb, dif_pos hea, dif_pos heb]
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · left; rw [if_pos hlt]; exact ⟨by exact_mod_cast hlt, by norm_num⟩
      · right; rw [if_neg (not_lt.mpr hgt.le)]; exact ⟨by exact_mod_cast hgt, by norm_num⟩
  exact ambient_trans htilt_x (ambient_symm (ambient_trans h02 h23))

end OMA.Sol_knotted_polygon_H1

theorem OMA.solution :
    OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n q hq
  obtain ⟨hx_poly, hP1, hP2, hP3, hP4, hP5, hP6⟩ :=
    OMA.Sol_knotted_polygon_H1.liftX_polygon_and_props hq
  exact ⟨_, _, _, _, _, hx_poly,
    OMA.Sol_knotted_polygon_H1.stage_all_ambient_isotopy hq,
    hP1, hP2, hP3, hP4, hP5, hP6⟩
