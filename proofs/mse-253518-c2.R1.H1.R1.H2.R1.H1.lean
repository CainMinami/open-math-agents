import OMAReductions.R_mse_253518_c2_R1_H1_R1_H2_R1
import Mathlib

-- Copyright 2027 Dirac-sea1. Licensed under the Apache License, Version 2.0.
-- Credit: @Dirac-sea1 with OpenAI Codex (GPT-6).
-- Source: Apple, https://math.stackexchange.com/questions/253518
-- Source: @PythonProgrammer77 (PR #422735), the potential and flow argument.
-- Source: @charlesbreeze (PR #422313), local corner separation.
-- Source: @jgsuresh and @mikkolaaks0 (PR #422169), Hall packing and flag maps.
-- Source: @TheWaler, LTS notes 3383824-3383825, for the matching bound.
-- Source: @bigdegenenergy and @Genbox for the earlier formalization.
-- Modifications: measure flows also at full corners, split a single family
-- of parallel diagonals with two simultaneous balancing conditions, and
-- use the marked corners as a partial placement before applying Hall.

open Finset OMA.S_mse_253518_c2 Filter Topology

namespace SeparatedDonors

/-!
Choose parallel source diagonals whose incident fans can be separated.

Let V be the set of lattice corners, W the full corners, D the corners of
degree two and B the corners of degree at least three. The flow dimension
argument below includes one extra coordinate for each member of W.
It gives |V|+|W| >= 2n+2 and hence |D|+2|B|+2 <= 2n by counting incidences.

The cells split into runs in direction (1,1). Alternate their colors,
balancing the lengths to within one and at the same time the numbers
of D-endpoints to within two. The smaller color L gives floor(n/2)
diagonals with disjoint ends, covering every full corner. Put their
endpoint fans U in distinct bins of capacity four. To add unmarked
triples and doubles by a single Hall matching one needs
  |D intersect U| + |B| <= n     and     |D minus U| + |B| <= n.
Both follow from the two-unit balance and the incidence count.
Remaining singletons fit into arbitrary unused slots.

This proves only the donor step. No target matching is assumed or
constructed here and the residual contact problem is separate.
-/

/- A predicate shared by edge-neighboring empty squares propagates over the
   whole exterior. Near any exterior point, all floor cells have that point
   in their closure, as does the intermediate cell in a coordinatewise walk. -/
private lemma near_floor (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ⌊s⌋ = ⌊t⌋ ∨ (⌊s⌋ + 1 = ⌊t⌋ ∧ t = (⌊t⌋ : ℝ)) := by
  by_cases h : t = (⌊t⌋ : ℝ)
  · have h₁ : (↑(⌊t⌋ - 1 : ℤ) : ℝ) < t := by push_cast; linarith
    filter_upwards [lt_mem_nhds h₁, gt_mem_nhds (Int.lt_floor_add_one t)] with s h₂ h₃
    have ha : ⌊t⌋ - 1 ≤ ⌊s⌋ := Int.le_floor.mpr (le_of_lt h₂)
    have hb : ⌊s⌋ < ⌊t⌋ + 1 := Int.floor_lt.mpr (by push_cast; exact h₃)
    exact or_iff_not_imp_left.mpr fun hn => ⟨by omega,h⟩
  · filter_upwards [lt_mem_nhds (lt_of_le_of_ne (Int.floor_le t) (Ne.symm h)),
      gt_mem_nhds (Int.lt_floor_add_one t)] with s h₂ h₃
    exact Or.inl (Int.floor_eq_iff.mpr ⟨le_of_lt h₂,h₃⟩)

private theorem outside {A : Finset Cell} (hc : IsConnected (shape A)ᶜ)
    (P : ℤ → ℤ → Prop)
    (hx : ∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → (P x y ↔ P (x+1) y))
    (hy : ∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → (P x y ↔ P x (y+1)))
    {a b : ℤ} (ha : (a,b) ∉ A) (hp : P a b) :
    ∀ x y, (x,y) ∉ A → P x y := by
  have mid : ∀ i j : ℤ, (i,j) ∉ A →
      (⟨i + (1/2 : ℝ), j + (1/2 : ℝ)⟩ : ℂ) ∈ (shape A)ᶜ := by
    rintro i j h ⟨⟨u,v⟩,hm,h₁,h₂,h₃,h₄⟩
    dsimp at h₁ h₂ h₃ h₄
    have hi : u = i := by
      have : u < i+1 := by exact_mod_cast (show (u : ℝ) < i+1 by linarith)
      have : i < u+1 := by exact_mod_cast (show (i : ℝ) < u+1 by linarith)
      omega
    have hj : v = j := by
      have : v < j+1 := by exact_mod_cast (show (v : ℝ) < j+1 by linarith)
      have : j < v+1 := by exact_mod_cast (show (j : ℝ) < v+1 by linarith)
      omega
    exact h (by rwa [hi,hj] at hm)
  let Q := fun z : ℂ => P ⌊z.re⌋ ⌊z.im⌋
  have localEq : ∀ z ∈ (shape A)ᶜ, ∀ᶠ w in 𝓝[(shape A)ᶜ] z, Q z ↔ Q w := by
    intro z hz
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (near_floor z.re),
      (Complex.continuous_im.tendsto z).eventually (near_floor z.im)] with w hr hi
    have bound : ∀ (t : ℝ) (i : ℤ), i = ⌊t⌋ ∨ (i+1 = ⌊t⌋ ∧ t = (⌊t⌋ : ℝ)) →
        (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
      rintro t i (rfl|⟨h,e⟩)
      · exact ⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩
      · have : (i : ℝ)+1 = ↑⌊t⌋ := by exact_mod_cast h
        constructor <;> linarith
    have missing : ∀ i j : ℤ, (↑i ≤ z.re ∧ z.re ≤ ↑i+1) →
        (↑j ≤ z.im ∧ z.im ≤ ↑j+1) → (i,j) ∉ A :=
      fun i j r s h => hz ⟨(i,j),h,r.1,r.2,s⟩
    have hz' := missing _ _ (bound z.re _ (.inl rfl)) (bound z.im _ (.inl rfl))
    have hm := missing _ _ (bound z.re _ hr) (bound z.im _ (.inl rfl))
    have hw := missing _ _ (bound z.re _ hr) (bound z.im _ hi)
    apply Iff.trans (b := P ⌊w.re⌋ ⌊z.im⌋)
    · change P ⌊z.re⌋ ⌊z.im⌋ ↔ _
      rcases hr with h|⟨h,_⟩
      · rw [h]
      · rw [← h] at hz' ⊢
        exact (hx _ _ hm hz').symm
    · change _ ↔ P ⌊w.re⌋ ⌊w.im⌋
      rcases hi with h|⟨h,_⟩
      · rw [h]
      · rw [← h] at hm ⊢
        exact (hy _ _ hw hm).symm
  intro x y h
  have e := hc.isPreconnected.induction₂ (fun z w => Q z ↔ Q w) localEq
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) (mid a b ha) (mid x y h)
  have hf (i : ℤ) : ⌊(i : ℝ) + 1/2⌋ = i := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  simp only [Q,hf] at e
  exact e.mp hp

/- Integrate along diagonals of slope 1 starting to the left of the shape.
   The conservation law supplies the differences along the other diagonals. -/
private def prim (q : Cell → ℚ) (l : ℤ) : ℕ → ℤ → ℚ
  | 0, _ => 0
  | n+1, y => prim q l n (y-1) + q (l+n,y-1)

private lemma potential (p q : Cell → ℚ) (l : ℤ)
    (hl : ∀ x y, x < l → p (x,y) = 0 ∧ q (x,y) = 0)
    (hc : ∀ x y : ℤ, p (x,y) - p (x-1,y-1) + q (x-1,y) - q (x,y-1) = 0) :
    ∃ F : ℤ → ℤ → ℚ, (∀ x y, x ≤ l → F x y = 0) ∧
      (∀ x y, q (x,y) = F (x+1) (y+1) - F x y) ∧
      (∀ x y, p (x,y) = F (x+1) y - F x (y+1)) := by
  let F := fun x y : ℤ => prim q l (x-l).toNat y
  have hF (x y : ℤ) (h : x ≤ l) : F x y = 0 := by
    simp [F,show (x-l).toNat = 0 by omega,prim]
  have hq (x y : ℤ) : q (x,y) = F (x+1) (y+1) - F x y := by
    by_cases h : x < l
    · rw [(hl x y h).2,hF _ _ (by omega), hF _ _ (by omega),sub_zero]
    · simp [F,show (x+1-l).toNat = (x-l).toNat + 1 by omega,prim,
        show l + max (x-l) 0 = x by omega]
  refine ⟨F,hF,hq,?_⟩
  have start (x y : ℤ) (h : x < l) : p (x,y) = F (x+1) y - F x (y+1) := by
    rw [(hl x y h).1,hF _ _ (by omega),hF _ _ (by omega),sub_zero]
  intro x y
  by_cases h : x < l
  · exact start x y h
  have h' : l - 1 ≤ x := by omega
  clear h
  induction x, h' using Int.leInduction generalizing y with
  | base => exact start _ _ (by omega)
  | succ i _ ih =>
    have e := hc (i+1) y
    rw [add_sub_cancel_right, hq, hq, sub_add_cancel] at e
    have f := ih (y-1)
    rw [sub_add_cancel] at f
    linarith

private theorem noFlow {A : Finset Cell} (hn : A.Nonempty)
    (hh : IsConnected (shape A)ᶜ)
    (W : Finset Cell)
    (hw : ∀ x y : ℤ, (x,y) ∈ A → (x-1,y) ∈ A → (x,y-1) ∈ A → (x-1,y-1) ∈ A →
      (x,y) ∈ W)
    (p q : Cell → ℚ) (hz : ∀ c ∉ A, p c = 0 ∧ q c = 0)
    (hwq : ∀ v ∈ W, q v = 0)
    (hc : ∀ x y : ℤ, p (x,y) - p (x-1,y-1) + q (x-1,y) - q (x,y-1) = 0) :
    ∀ c, p c = 0 ∧ q c = 0 := by
  obtain ⟨t,_,ht⟩ := A.exists_min_image Prod.fst hn
  have empty (x y : ℤ) (h : x < t.1) : (x,y) ∉ A :=
    fun m => h.not_ge (ht (x,y) m)
  obtain ⟨F,hF,hq,hp⟩ := potential p q t.1 (fun x y h => hz _ (empty x y h)) hc
  have pair (x y : ℤ) (h : (x,y) ∉ A) :
      F (x+1) (y+1) = F x y ∧ F (x+1) y = F x (y+1) := by
    obtain ⟨a,b⟩ := hz _ h
    rw [hp] at a
    rw [hq] at b
    exact ⟨sub_eq_zero.mp b,sub_eq_zero.mp a⟩
  let P := fun x y => F x y = 0 ∧ F (x+1) y = 0
  have propX : ∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → (P x y ↔ P (x+1) y) := by
    intro x y e f
    dsimp [P]
    rw [(pair _ _ f).2, (pair _ _ e).1, and_comm]
  have propY : ∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → (P x y ↔ P x (y+1)) := by
    intro x y e _
    dsimp [P]
    rw [(pair _ _ e).1, ← (pair _ _ e).2, and_comm]
  have vanish := outside hh P propX propY (empty (t.1-1) 0 (by omega))
    ⟨hF _ _ (by omega), hF _ _ (by omega)⟩
  have support (x y : ℤ) (h : F x y ≠ 0) : (x,y) ∈ W := by
    have bot : (x,y) ∈ A := Classical.byContradiction fun n => h (vanish _ _ n).1
    have left : (x-1,y) ∈ A := by
      by_contra n
      exact h (by simpa using (vanish _ _ n).2)
    have low : (x,y-1) ∈ A := by
      by_contra n
      apply h
      simpa using ((pair _ _ n).2.symm.trans (vanish _ _ n).2)
    have diag : (x-1,y-1) ∈ A := by
      by_contra n
      apply h
      simpa using ((pair _ _ n).1.trans (vanish _ _ n).1)
    exact hw x y bot left low diag
  have zero (x y : ℤ) : F x y = 0 := by
    by_contra h
    let D := W.filter fun z => F z.1 z.2 ≠ 0
    have hd : D.Nonempty := ⟨(x,y),mem_filter.mpr ⟨support _ _ h,h⟩⟩
    obtain ⟨⟨a,b⟩,hm,hmax⟩ := D.exists_max_image Prod.fst hd
    obtain ⟨hw',hf'⟩ := mem_filter.mp hm
    have e : F (a+1) (b+1) = F a b :=
      sub_eq_zero.mp ((hq a b).symm.trans (hwq _ hw'))
    have n : F (a+1) (b+1) ≠ 0 := fun h0 => hf' (e.symm.trans h0)
    have : a+1 ≤ a := hmax (a+1,b+1) (mem_filter.mpr ⟨support _ _ n,n⟩)
    omega
  rintro ⟨x,y⟩
  simp [hp,hq,zero]

/- The sum of the boundary on each color is zero, since every diagonal
   has its two endpoints on the same color. -/
private def divD (p q : Cell → ℚ) (v : Cell) : ℚ :=
  p v - p (v - (1,1)) + q (v - (1,0)) - q (v - (0,1))

private def corners (A V : Finset Cell) : Prop :=
  ∀ a ∈ A, a ∈ V ∧ a + (1,1) ∈ V ∧ a + (1,0) ∈ V ∧ a + (0,1) ∈ V

private lemma shiftSum {A V : Finset Cell} (f w : Cell → ℚ) (d : Cell)
    (hd : ∀ a ∈ A, a + d ∈ V) (hz : ∀ a ∉ A, f a = 0) :
    ∑ v ∈ V, w v * f (v - d) = ∑ a ∈ A, w (a+d) * f a := by
  symm
  apply Finset.sum_of_injOn (fun a => a + d)
  · exact fun _ _ _ _ e => add_right_cancel e
  · exact fun a h => hd a h
  · intro i _ h
    have hn : i - d ∉ A := fun m => h ⟨i-d,m,sub_add_cancel i d⟩
    simp [hz _ hn]
  · intro a _
    simp

private lemma weighted {A V : Finset Cell} (hv : corners A V)
    (p q w : Cell → ℚ) (hz : ∀ a ∉ A, p a = 0 ∧ q a = 0)
    (hd : ∀ a, w (a+(1,1)) = w a)
    (he : ∀ a, w (a+(1,0)) = w (a+(0,1))) :
    ∑ v ∈ V, w v * divD p q v = 0 := by
  have h₀ := shiftSum (A := A) (V := V) p w 0
    (fun a ha => by simpa using (hv a ha).1) (fun a h => (hz a h).1)
  simp only [add_zero,sub_zero] at h₀
  simp only [divD,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  rw [h₀,shiftSum (A := A) p w _ (fun a h => (hv a h).2.1) (fun a h => (hz a h).1),
    shiftSum (A := A) q w (1,0) (fun a h => (hv a h).2.2.1) (fun a h => (hz a h).2),
    shiftSum (A := A) q w (0,1) (fun a h => (hv a h).2.2.2) (fun a h => (hz a h).2)]
  simp only [hd,he,sub_self,zero_add]

private def aug (a : Cell) (p q : Cell → ℚ) (s t : ℚ) (v : Cell) :=
  divD p q v + (if v = a then s else 0) + (if v = a+(1,0) then t else 0)

private lemma auxZero {A V : Finset Cell} (hv : corners A V)
    (a : Cell) (ha : a ∈ A) (p q : Cell → ℚ) (s t : ℚ)
    (hz : ∀ c ∉ A, p c = 0 ∧ q c = 0)
    (h : ∀ v ∈ V, aug a p q s t v = 0) : s = 0 ∧ t = 0 := by
  have test (w : Cell → ℚ) (hd : ∀ c, w (c+(1,1)) = w c)
      (he : ∀ c, w (c+(1,0)) = w (c+(0,1))) :
      w a * s + w (a+(1,0)) * t = 0 := by
    have hh : ∑ v ∈ V, w v * aug a p q s t v = 0 :=
      sum_eq_zero (fun v hv' => by rw [h v hv',mul_zero])
    simp only [aug,mul_add,mul_ite,mul_zero,sum_add_distrib,weighted hv p q w hz hd he,
      sum_ite_eq',if_pos (hv a ha).1,if_pos (hv a ha).2.2.1,zero_add] at hh
    exact hh
  have h₁ := test (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
  let w := fun c : Cell => if (c.1+c.2-a.1-a.2)%2 = 0 then (1 : ℚ) else 0
  have h₂ := test w (by
      intro c
      simp only [w,Prod.fst_add,Prod.snd_add]
      split_ifs <;> first | rfl | omega)
    (by
      intro c
      simp only [w,Prod.fst_add,Prod.snd_add]
      split_ifs <;> first | rfl | omega)
  have wa : w a = 1 := if_pos (by omega)
  have wb : w (a+(1,0)) = 0 := if_neg (by simp only [Prod.fst_add,Prod.snd_add]; omega)
  rw [wa,wb] at h₂
  constructor <;> linarith

private def pad {A : Finset Cell} (f : ↥A → ℚ) (a : Cell) : ℚ :=
  if h : a ∈ A then f ⟨a,h⟩ else 0

private def pack (A V : Finset Cell) (a : Cell) :
    ((↥A → ℚ) × (↥A → ℚ) × ℚ × ℚ) →ₗ[ℚ] (↥V → ℚ) where
  toFun f v := aug a (pad f.1) (pad f.2.1) f.2.2.1 f.2.2.2 v.val
  map_add' f g := by
    funext v
    have hp (u w : ↥A → ℚ) (x : Cell) : pad (u+w) x = pad u x + pad w x := by
      by_cases h : x ∈ A <;> simp [pad,h]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,aug,divD,hp]
    split_ifs <;> ring
  map_smul' r f := by
    funext v
    have hp (u : ↥A → ℚ) (x : Cell) : pad (r • u) x = r * pad u x := by
      by_cases h : x ∈ A <;> simp [pad,h]
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,aug,divD,hp,
      RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

private lemma lower {A V : Finset Cell} (hn : A.Nonempty)
    (hh : IsConnected (shape A)ᶜ)
    (W : Finset Cell)
    (hw : ∀ x y : ℤ, (x,y) ∈ A → (x-1,y) ∈ A → (x,y-1) ∈ A → (x-1,y-1) ∈ A →
      (x,y) ∈ W)
    (hv : corners A V) : 2 * A.card + 2 ≤ V.card + W.card := by
  obtain ⟨a,ha⟩ := hn
  let mark : ((↥A → ℚ) × (↥A → ℚ) × ℚ × ℚ) →ₗ[ℚ] (↥W → ℚ) :=
    { toFun := fun f w => pad f.2.1 w.val
      map_add' := by
        intro f g
        funext w
        by_cases h : w.val ∈ A <;> simp [pad,h]
      map_smul' := by
        intro r f
        funext w
        by_cases h : w.val ∈ A <;> simp [pad,h] }
  have hker : ((pack A V a).prod mark).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨p,q,s,t⟩ e
    have onV (v : Cell) (h : v ∈ V) : aug a (pad p) (pad q) s t v = 0 :=
      congrFun (congrArg Prod.fst e) ⟨v,h⟩
    have onW (v : Cell) (h : v ∈ W) : pad q v = 0 := congrFun (congrArg Prod.snd e) ⟨v,h⟩
    have hout (v : Cell) (h : v ∉ A) : pad p v = 0 ∧ pad q v = 0 := by simp [pad,h]
    obtain ⟨rfl,rfl⟩ := auxZero hv a ha _ _ s t hout onV
    have law (v : Cell) : divD (pad p) (pad q) v = 0 := by
      by_cases h : v ∈ V
      · simpa [aug] using onV v h
      · have h₀ : v ∉ A := fun m => h (hv v m).1
        have h₁ : v-(1,1) ∉ A := fun m => h (by simpa using (hv _ m).2.1)
        have h₂ : v-(1,0) ∉ A := fun m => h (by simpa using (hv _ m).2.2.1)
        have h₃ : v-(0,1) ∉ A := fun m => h (by simpa using (hv _ m).2.2.2)
        simp [divD,pad,h₀,h₁,h₂,h₃]
    have z := noFlow ⟨a,ha⟩ hh W hw (pad p) (pad q) hout onW (fun x y => by
      simpa [divD,Prod.mk_sub_mk] using law (x,y))
    have zp : p = 0 := by
      funext i
      simpa [pad,i.property] using (z i.val).1
    have zq : q = 0 := by
      funext i
      simpa [pad,i.property] using (z i.val).2
    rw [zp,zq]
    rfl
  have d := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,
    Module.finrank_self] at d
  omega

open Filter Topology in
set_option maxHeartbeats 3200000 in
private lemma regular (A : Finset Cell) :
    edgeConnected A → IsConnected (shape A)ᶜ →
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A := by
  classical
  let ray (p : Cell) (x y : ℤ) : ℤ :=
    if x = p.1 ∧ p.2 < y then 1 else 0

  let Walk (A : Finset Cell) (p q : Cell) (f : ℤ → ℤ → ℤ) : Prop :=
    (∀ x y : ℤ, (x, y) ∉ A ∨ (x, y - 1) ∉ A →
      f (x+1) y - f x y = ray q x y - ray p x y) ∧
    (∀ x y : ℤ, (x, y) ∉ A ∨ (x - 1, y) ∉ A → f x (y+1) = f x y)

  have reverseStep {p q : Cell} {f : ℤ → ℤ → ℤ} (h : Walk A p q f) : Walk A q p (fun x y => -f x y) := by
    constructor
    · intro x y he
      dsimp only
      have := h.1 x y he
      omega
    · intro x y he
      exact congrArg Neg.neg (h.2 x y he)

  have joinStep {p q r : Cell} {f g : ℤ → ℤ → ℤ} (h : Walk A p q f) (k : Walk A q r g) :
      Walk A p r (fun x y => f x y + g x y) := by
    constructor
    · intro x y he
      dsimp only
      have := h.1 x y he
      have := k.1 x y he
      omega
    · intro x y he
      dsimp only
      rw [h.2 x y he, k.2 x y he]

  have rightStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a+1,b) ∈ A) :
      Walk A (a,b) (a+1,b) (fun x y => -ray (a+1,b) x y) := by
    constructor
    · intro x y _
      have e : ray (a+1,b) (x+1) y = ray (a,b) x y := by simp [ray]
      dsimp only
      rw [e]
      omega
    · intro x y he
      by_cases h : x = a+1 ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h
        simp [hp, hq] at he
      · simp only [ray]
        split_ifs <;> omega

  have upStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a,b+1) ∈ A) :
      Walk A (a,b) (a,b+1) (fun _ _ => 0) := by
    constructor
    · intro x y he
      by_cases h : x = a ∧ y = b+1
      · obtain ⟨rfl, rfl⟩ := h
        simp [hp, hq] at he
      · simp only [ray]
        split_ifs <;> omega
    · intro _ _ _
      rfl

  have oneStep {p q : Cell} (hp : p ∈ A) (hq : q ∈ A)
      (ha : |p.1-q.1| + |p.2-q.2| = 1) : ∃ g, Walk A p q g := by
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    change |a-c| + |b-d| = 1 at ha
    have cases : (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ b = d) ∨
        (c = a ∧ d = b+1) ∨ (a = c ∧ b = d+1) := by
      rw [abs_eq_max_neg, abs_eq_max_neg] at ha
      omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(fun x y => -ray (a+1,d) x y), rightStep hp hq⟩
    · exact ⟨(fun x y => - -ray (c+1,b) x y), reverseStep (p := (c,b)) (q := (c+1,b)) (f := fun x y => -ray (c+1,b) x y) (rightStep hq hp)⟩
    · exact ⟨(fun _ _ => 0), upStep hp hq⟩
    · exact ⟨(fun _ _ => -0), reverseStep (p := (a,d)) (q := (a,d+1)) (f := fun _ _ => 0) (upStep hq hp)⟩

  have walkExists {p q : Cell} (hc : edgeConnected A) (hp : p ∈ A) (ht : q ∈ A) :
      ∃ f, Walk A p q f := by
    let B := A.filter fun w => ∃ f, Walk A p w f
    have hb : B ⊆ A := Finset.filter_subset _ _
    have pb : p ∈ B := by
      refine Finset.mem_filter.mpr ⟨hp, fun _ _ => 0, ?_⟩
      simp [Walk]
    have h : B = A := by
      by_contra h
      obtain ⟨s, hs, t, ht', he⟩ := hc B hb ⟨p,pb⟩ h
      obtain ⟨ta,tb⟩ := Finset.mem_sdiff.mp ht'
      obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨g,hg⟩ := oneStep (hb hs) ta he
      exact tb (Finset.mem_filter.mpr ⟨ta, (fun x y => f x y + g x y), joinStep hf hg⟩)
    have qb : q ∈ B := h.symm ▸ ht
    exact (Finset.mem_filter.mp qb).2

  /-
  A colouring constant on edge-neighbouring vacant squares is constant
  throughout a connected complement. At a grid vertex outside the shape
  all four incident squares are vacant, so the same argument applies there.
  -/

  let Flat (A : Finset Cell) (c : ℤ → ℤ → ℤ) : Prop :=
    (∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → c x y = c (x+1) y) ∧
    (∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → c x y = c x (y+1))

  have nearFloor (a : ℝ) :
      ∀ᶠ w in 𝓝 a, (⌊w⌋ : ℝ) ≤ a ∧ a ≤ (⌊w⌋ : ℝ) + 1 := by
    have ev : Set.Ioo ((⌈a⌉ : ℝ)-1) ((⌊a⌋ : ℝ)+1) ∈ 𝓝 a :=
      Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one a]) (Int.lt_floor_add_one a)
    filter_upwards [ev] with w hw
    have h1 : ⌊w⌋ < ⌊a⌋ + 1 := Int.floor_lt.mpr (by push_cast; exact hw.2)
    have h2 : ⌈a⌉ - 1 ≤ ⌊w⌋ := Int.le_floor.mpr (by push_cast; exact hw.1.le)
    have h3 : (⌊w⌋ : ℝ) ≤ (⌊a⌋ : ℝ) := Int.cast_le.mpr (by omega)
    have h4 : (⌈a⌉ : ℝ) ≤ (⌊w⌋ : ℝ)+1 := by
      exact_mod_cast (show ⌈a⌉ ≤ ⌊w⌋ + 1 by omega)
    exact ⟨h3.trans (Int.floor_le a), (Int.le_ceil a).trans h4⟩

  have onSide (a : ℝ) (j : ℤ) (hl : (j : ℝ) ≤ a) (hu : a ≤ (j : ℝ)+1) :
      ⌊a⌋ = j ∨ ⌊a⌋ = j+1 := by
    have h := Int.le_floor.mpr hl
    have k : ⌊a⌋ ≤ j+1 := by
      exact_mod_cast (Int.floor_le a).trans hu
    omega

  have nearColour {c : ℤ → ℤ → ℤ} (hc : Flat A c)
      (z : ℂ) (hz : z ∈ (shape A)ᶜ) :
      ∀ᶠ w : ℂ in 𝓝 z, c ⌊w.re⌋ ⌊w.im⌋ = c ⌊z.re⌋ ⌊z.im⌋ := by
    have vacant (x y : ℤ) (hx : (x : ℝ) ≤ z.re ∧ z.re ≤ (x : ℝ)+1)
        (hy : (y : ℝ) ≤ z.im ∧ z.im ≤ (y : ℝ)+1) : (x,y) ∉ A :=
      fun h => hz ⟨_,h,hx.1,hx.2,hy⟩
    have xr := And.intro (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le
    have yi := And.intro (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (nearFloor z.re),
      (Complex.continuous_im.tendsto z).eventually (nearFloor z.im)] with w hx hy
    apply Eq.trans (b := c ⌊z.re⌋ ⌊w.im⌋)
    · rcases onSide z.re ⌊w.re⌋ hx.1 hx.2 with h|h
      · rw [h]
      · rw [h]
        exact hc.1 _ _ (vacant _ _ hx hy) (h ▸ vacant _ _ xr hy)
    · rcases onSide z.im ⌊w.im⌋ hy.1 hy.2 with h|h
      · rw [h]
      · rw [h]
        exact hc.2 _ _ (vacant _ _ xr hy) (h ▸ vacant _ _ xr yi)

  have centreIndex {j k : ℤ}
      (hl : (j : ℝ) ≤ (k : ℝ) + 1/2) (hu : (k : ℝ)+1/2 ≤ (j : ℝ)+1) : j = k := by
    have lo : k < j+1 := by
      exact_mod_cast (show (k : ℝ) < (j : ℝ)+1 by linarith)
    have hi : j < k+1 := by
      exact_mod_cast (show (j : ℝ) < (k : ℝ)+1 by linarith)
    omega

  have vacantCentre {x y : ℤ} (he : (x,y) ∉ A) :
      ∃ z ∈ (shape A)ᶜ, ⌊z.re⌋ = x ∧ ⌊z.im⌋ = y := by
    let z : ℂ := ⟨(x : ℝ)+1/2, (y : ℝ)+1/2⟩
    refine ⟨z, ?_, centreIndex (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le,
      centreIndex (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le⟩
    rintro ⟨⟨j,k⟩, h, l, r, b, t⟩
    have : j = x := centreIndex l r
    have : k = y := centreIndex b t
    subst j k
    exact he h

  have sameColour {c : ℤ → ℤ → ℤ} (hc : Flat A c) (hs : IsConnected (shape A)ᶜ)
      {a b d e : ℤ} (hu : (a,b) ∉ A) (hv : (d,e) ∉ A) : c a b = c d e := by
    by_contra h
    let U := {z : ℂ | c ⌊z.re⌋ ⌊z.im⌋ = c a b}
    have cover : (shape A)ᶜ ⊆ interior U ∪ interior Uᶜ := by
      intro z hz
      by_cases hz' : c ⌊z.re⌋ ⌊z.im⌋ = c a b
      · left
        exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono fun _ hh => hh.trans hz')
      · right
        exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono
          fun _ hh h' => hz' (hh.symm.trans h'))
    have meet : ((shape A)ᶜ ∩ interior U).Nonempty := by
      obtain ⟨z,hz,hx,hy⟩ := vacantCentre hu
      have hm : z ∈ U := by simp [U,hx,hy]
      exact ⟨z,hz,(cover hz).resolve_right fun ht => interior_subset ht hm⟩
    have other : ((shape A)ᶜ ∩ interior Uᶜ).Nonempty := by
      obtain ⟨z,hz,hx,hy⟩ := vacantCentre hv
      have hm : z ∉ U := by simp [U,hx,hy,Ne.symm h]
      exact ⟨z,hz,(cover hz).resolve_left fun ht => hm (interior_subset ht)⟩
    obtain ⟨_,_,hi,hj⟩ := hs.isPreconnected _ _ isOpen_interior isOpen_interior cover meet other
    exact (interior_subset hj) (interior_subset hi)

  /-
  Order the occupied diagonal so that the left cell is (a,b) and the
  right one is (a+1,d). Move the right endpoint of the walk one step
  left on paper, by adding its ray to the potential. The two rays then
  cancel except on the common side of (a,b) and (a,d). Sample the lower
  left or upper left corner consistently, so the exceptional horizontal
  increment runs from (a,d) to (a+1,d), and any exceptional vertical
  increment also touches (a+1,d).
  -/

  have ordered {a b d : ℤ} (hc : edgeConnected A) (hs : IsConnected (shape A)ᶜ)
      (hp : (a,b) ∈ A) (ht : (a+1,d) ∈ A) (hd : d = b+1 ∨ b = d+1) :
      (a,d) ∈ A ∨ (a+1,b) ∈ A := by
    by_contra h
    obtain ⟨hu,hv⟩ := not_or.mp h
    obtain ⟨f,hf⟩ := walkExists hc hp ht
    let s : ℤ := if b < d then 0 else 1
    have hs' : (s = 0 ∧ d = b+1) ∨ (s = 1 ∧ b = d+1) := by
      dsimp [s]
      split <;> omega
    let c : ℤ → ℤ → ℤ := fun x y => f x (y+s) + ray (a+1,d) x (y+s)
    have row (x y : ℤ) (hxy : (x,y) ∉ A) :
        c (x+1) y - c x y = ray (a,d) x (y+s) - ray (a,b) x (y+s) := by
      have he : (x,y+s) ∉ A ∨ (x,y+s-1) ∉ A := by
        rcases hs' with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e,hxy]
      have hrow := hf.1 x (y+s) he
      have e : ray (a+1,d) (x+1) (y+s) = ray (a,d) x (y+s) := by simp [ray]
      dsimp only [c]
      rw [e]
      omega
    have col (x y : ℤ) (hxy : (x,y+s) ∉ A) : c x y = c x (y+1) := by
      have hn : ¬(x = a+1 ∧ y+s = d) := by
        rintro ⟨rfl,he⟩
        exact hxy (he.symm ▸ ht)
      dsimp only [c]
      rw [show y+1+s = y+s+1 by omega, hf.2 x (y+s) (Or.inl hxy)]
      simp only [ray]
      split_ifs <;> omega
    have flat : Flat A c := by
      constructor
      · intro x y hxy hx'
        have hn : ¬(x = a ∧ y = d) := by
          rintro ⟨rfl,rfl⟩
          exact hx' ht
        have e : ray (a,d) x (y+s) = ray (a,b) x (y+s) := by
          simp only [ray]
          split_ifs <;> omega
        exact (sub_eq_zero.mp ((row x y hxy).trans (sub_eq_zero.mpr e))).symm
      · intro x y hxy hy'
        apply col
        rcases hs' with ⟨e,_⟩ | ⟨e,_⟩
        · simpa [e] using hxy
        · rw [e]
          exact hy'
    have vt : c (a+1) b = c (a+1) d := by
      rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
      · rw [hd']
        exact col _ _ (by simpa [e] using hv)
      · rw [hb']
        exact (col _ _ (by rw [e, ← hb']; exact hv)).symm
    have same := (sameColour flat hs hu hv).trans vt
    have jump := row a d hu
    rw [same, sub_self] at jump
    rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
    · simp [ray, e, hd'] at jump
    · simp [ray, e, hb'] at jump
  rintro hc hs ⟨a,b⟩ hp ⟨c,d⟩ ht hx hy
  change |a-c| = 1 at hx
  change |b-d| = 1 at hy
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hx hy
  rcases (show c = a+1 ∨ a = c+1 by omega) with rfl|rfl
  · exact ordered hc hs hp ht (by omega)
  · exact (ordered hc hs ht hp (by omega)).symm

private lemma memFlags {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let flags (A : Finset Cell) := A.biUnion src
  x ∈ flags A ↔ base x ∈ A := by
  intro src base flags
  have hs (a : Cell) : x ∈ src a ↔ base x = a := by
    rcases a with ⟨a,b⟩
    rcases x with ⟨u,w,q⟩
    fin_cases q <;> simp [src,base]
  simp [flags,mem_biUnion,hs]

private lemma inv (x : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (v x) x.2.2 = x := by
  intro v sector
  rcases x with ⟨x,y,q⟩
  simp [sector,v]

private lemma memFan {A : Finset Cell} {z : Cell} {i : Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  i ∈ fan A z ↔ sector z i ∈ flags A := by
  intro src base sector flags fan
  simp only [fan,mem_filter,mem_univ,true_and]
  exact memFlags.symm

private lemma selfFan {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  ∀ (_hx : x ∈ flags A),
  x.2.2 ∈ fan A (v x) := by
  intro src v base sector flags fan hx
  exact memFan.mpr (by rwa [inv])

private lemma isArc {A : Finset Cell} :
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  ∀ (_hr : regular A) (z : Cell),
  arc (fan A z) := by
  intro base sector regular fan arc hr z q hq hq'
  rcases z with ⟨a,b⟩
  simp only [fan,mem_filter,mem_univ,true_and] at hq hq' ⊢
  fin_cases q <;> simp +decide [sector,base] at hq hq' ⊢
  all_goals
    have := hr _ hq _ hq' (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg])
    tauto

private lemma monotoneArc :
  ∀ S T : Finset (Fin 4), (∀ q ∈ S, q+2 ∈ S → q+1 ∈ S ∨ q+3 ∈ S) →
      (∀ q ∈ T, q+2 ∈ T → q+1 ∈ T ∨ q+3 ∈ T) → S.card ≤ T.card →
      ∃ i : Fin 4, ∀ q ∈ S, q + i ∈ T := by
  decide +kernel

-- In a nonempty Hall subset, use the fan of smallest size.
private lemma capacity {X : Finset Cell} {A : Finset Cell} (S C : Cell → Finset (Fin 4)) :
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let accepts (C S : Finset (Fin 4)) : Prop :=
    ∃ i : Fin 4, ∀ q ∈ S, q + i ∈ C
  ∀ (_hs : ∀ z ∈ X, arc (S z))
    (_hc : ∀ p ∈ A, arc (C p))
    (_supply : ∀ m : ℕ, 2 ≤ m → (X.filter (fun z => m ≤ (S z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card) (_big : ∀ z ∈ X, 2 ≤ (S z).card),
  ∃ g : Cell → Cell, Set.InjOn g ↑X ∧ ∀ z ∈ X, g z ∈ A ∧ accepts (C (g z)) (S z) := by
  intro arc accepts hs hc supply big
  classical
  let t : X → Finset Cell := fun z => A.filter (fun p => (S z).card ≤ (C p).card)
  have hh : ∀ U : Finset X, U.card ≤ (U.biUnion t).card := by
    intro U
    by_cases hu : U.Nonempty
    · obtain ⟨z,hz,low⟩ := U.exists_min_image (fun y => (S y).card) hu
      have ib : Set.MapsTo (fun x : X => x.val) ↑U ↑(X.filter (fun x => (S z).card ≤ (S x).card)) :=
        fun y hy => mem_filter.mpr ⟨y.property,low y hy⟩
      have hb := card_le_card_of_injOn (fun x : X => x.val) ib Subtype.val_injective.injOn
      exact hb.trans ((supply _ (big _ z.property)).trans
        (card_le_card fun _ hp => mem_biUnion.mpr ⟨z,hz,hp⟩))
    simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨b,ib,hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let g := fun z => if h : z ∈ X then b ⟨z,h⟩ else (0,0)
  have gb (z : X) : g z = b z := dif_pos z.property
  refine ⟨g,?_,?_⟩
  · intro z hz w hw e
    rw [gb ⟨z,hz⟩,gb ⟨w,hw⟩] at e
    exact congrArg Subtype.val (ib e)
  · intro z hz
    rw [gb ⟨z,hz⟩]
    obtain ⟨hp,hc'⟩ := mem_filter.mp (hb ⟨z,hz⟩)
    exact ⟨hp,monotoneArc _ _ (hs _ hz) (hc _ hp) hc'⟩

private lemma extendLayout {A U X : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let flags (A : Finset Cell) := A.biUnion src
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k)
    (g : Cell → Cell)
    (l : Cell → Fin 4)
    (_hX : ∀ z ∈ X, z ∉ U)
    (_fresh : ∀ x ∈ domain A X, g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k))
    (_hj : Set.InjOn (slots g l) ↑(domain A X)),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4), layout A (U ∪ X) w i ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v flags slots domain layout pack g l hX fresh hj
  let w := fun z => if z ∈ U then f z else g z
  let i := fun z => if z ∈ U then k z else l z
  have old (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A U) : slots w i x = slots f k x := by
    simp [slots,w,i,(mem_filter.mp hx).2]
  have new' (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A X) : slots w i x = slots g l x := by
    simp [slots,w,i,hX _ (mem_filter.mp hx).2]
  have split' {x : (ℤ × ℤ × Fin 4)} (hx : x ∈ domain A (U ∪ X)) : x ∈ domain A U ∨ x ∈ domain A X := by
    simp only [domain,mem_filter,mem_union] at hx ⊢
    tauto
  refine ⟨w,i,⟨?_,?_⟩,fun z hz => by simp [w,i,hz]⟩
  · intro x hx
    change (slots w i x).1 ∈ A
    rcases split' hx with hu|hu
    · rw [old _ hu]
      exact pack.1 _ hu
    rw [new' _ hu]
    exact (fresh x hu).1
  · intro x hx y hy e
    rcases split' hx with h|h <;> rcases split' hy with h'|h'
    · rw [old _ h,old _ h'] at e
      exact pack.2 h h' e
    · rw [old _ h,new' _ h'] at e
      exact ((fresh y h').2 (mem_image.mpr ⟨x,h,e⟩)).elim
    · rw [new' _ h,old _ h'] at e
      exact ((fresh x h).2 (mem_image.mpr ⟨y,h',e.symm⟩)).elim
    · rw [new' _ h,new' _ h'] at e
      exact hj h h' e

private lemma injSlots {A X : Finset Cell} {g : Cell → Cell} (l : Cell → Fin 4) (h : Set.InjOn g ↑X) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let _sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  Set.InjOn (slots g l) ↑(domain A X) := by
  intro src v sector flags slots domain x hx y hy e
  have ve := h (mem_filter.mp hx).2 (mem_filter.mp hy).2 (congrArg Prod.fst e)
  have eq : x.2.2 + l (v x) = y.2.2 + l (v y) := congrArg Prod.snd e
  rw [ve] at eq
  calc
    x = sector (v x) x.2.2 := (inv _).symm
    _ = sector (v y) y.2.2 := by rw [ve,add_right_cancel eq]
    _ = y := inv _

private lemma forLarge {A U : Finset Cell} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let regular (A : Finset Cell) : Prop :=
    ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_hr : regular A)
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (_pack : layout A U f k)
    (C : Cell → Finset (Fin 4))
    (_hc : ∀ p ∈ A, arc (C p))
    (_free : ∀ p ∈ A, ∀ i ∈ C p, (p,i) ∉ (domain A U).image (slots f k))
    (_supply : ∀ m : ℕ, 2 ≤ m → ((verts A \ U).filter (fun z => m ≤ (fan A z).card)).card ≤
      (A.filter (fun p => m ≤ (C p).card)).card),
  ∃ (W : Finset Cell) (w : Cell → Cell) (i : Cell → Fin 4), layout A W w i ∧
      (∀ z ∈ U, z ∈ W ∧ w z = f z ∧ i z = k z) ∧
      (∀ z ∈ verts A \ W, (fan A z).card ≤ 1) := by
  intro src v base sector flags verts regular slots fan arc domain layout hr f k pack C hc free supply
  classical
  let X := (verts A \ U).filter (fun z => 2 ≤ (fan A z).card)
  have ss (m : ℕ) (hm : 2 ≤ m) :
      (X.filter (fun z => m ≤ (fan A z).card)).card ≤ (A.filter (fun p => m ≤ (C p).card)).card := by
    refine le_trans (card_le_card ?_) (supply m hm)
    intro z hz
    obtain ⟨hx,hm'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hm'⟩
  obtain ⟨g,hi,hg⟩ := capacity (X := X) (A := A) (fan A) C (fun z _ => isArc hr z) hc ss
    (fun _ hz => (mem_filter.mp hz).2)
  have pick (z : Cell) : ∃ i : Fin 4, z ∈ X → ∀ q ∈ fan A z, q+i ∈ C (g z) := by
    by_cases hz : z ∈ X
    · obtain ⟨i,hi'⟩ := (hg _ hz).2
      exact ⟨i,fun _ => hi'⟩
    exact ⟨0,fun hz' => (hz hz').elim⟩
  choose l hl using pick
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    obtain ⟨hx',hu⟩ := mem_filter.mp hx
    have hp := (hg _ hu).1
    exact ⟨hp,free _ hp _ (hl _ hu _ (selfFan hx'))⟩
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l
    (fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).2) fresh (injSlots l hi)
  refine ⟨U ∪ X,w,i,hwi,fun z hz => ⟨mem_union_left _ hz,hfix z hz⟩,?_⟩
  intro z hz
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hz
  by_contra h
  exact hn (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hv,fun hu => hn (mem_union_left _ hu)⟩,by omega⟩))

private lemma totalFlags (A : Finset Cell) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let flags (A : Finset Cell) := A.biUnion src
  (flags A).card = 4*A.card := by
  intro src flags
  have hd : (↑A : Set Cell).PairwiseDisjoint src := by
    intro p hp q hq e
    apply disjoint_left.mpr
    intro x hx hy
    rcases p with ⟨u,y⟩
    rcases q with ⟨s,t⟩
    simp [src] at hx hy
    grind
  have hn (p : Cell) : (src p).card = 4 := by simp [src]
  unfold flags
  rw [card_biUnion hd, sum_const_nat (fun p _ => hn p),mul_comm]

-- Extend the remaining singleton fans by an arbitrary finite injection.
private lemma finishSingles {A U : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k) (_small : ∀ z ∈ verts A \ U, (fan A z).card ≤ 1),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4),
      (∀ x ∈ flags A, w (v x) ∈ A) ∧ Set.InjOn (slots w i) ↑(flags A) ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v base sector flags verts slots fan domain layout pack small
  classical
  let X := verts A \ U
  let B := domain A U
  let R := A ×ˢ (univ : Finset (Fin 4))
  let D := R \ B.image (slots f k)
  have sub : B.image (slots f k) ⊆ R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨pack.1 x hx,mem_univ _⟩
  have bound : (domain A X).card ≤ D.card := by
    have ks : domain A X ⊆ flags A \ B := by
      intro x hx
      obtain ⟨hm,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hm,fun hu => (mem_sdiff.mp hn).2 (mem_filter.mp hu).2⟩
    refine le_trans (card_le_card ks) ?_
    have hsq : B ⊆ flags A := filter_subset _ _
    have se := card_sdiff_add_card_eq_card hsq
    have sr := card_sdiff_add_card_eq_card sub
    change D.card + _ = R.card at sr
    have im : (B.image (slots f k)).card ≤ B.card := card_image_le
    have cr : R.card = 4*A.card := by simp [R,mul_comm]
    rw [totalFlags] at se
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(domain A X) ≤ Fintype.card ↥D from by simpa)
  let b : (ℤ × ℤ × Fin 4) → Cell × Fin 4 := fun x =>
    if h : x ∈ domain A X then e ⟨x,h⟩ else ((0,0),0)
  have value (x) (hx : x ∈ domain A X) : b x = (e ⟨x,hx⟩).val := dif_pos hx
  have bx (x) (hx : x ∈ domain A X) : b x ∈ D := by
    rw [value x hx]
    exact (e ⟨x,hx⟩).property
  have anchor (z) : ∃ a : (ℤ × ℤ × Fin 4), ∀ x ∈ domain A X, v x = z → x = a := by
    by_cases hz : z ∈ X
    · obtain ⟨t,ht,vt⟩ := mem_image.mp (mem_sdiff.mp hz).1
      refine ⟨t,fun x hx vx => ?_⟩
      have hp := card_le_one.mp (small _ hz)
      have xx : x.2.2 ∈ fan A (v x) := selfFan (mem_filter.mp hx).1
      have tt : t.2.2 ∈ fan A (v t) := selfFan ht
      rw [vx] at xx
      rw [vt] at tt
      calc
        x = sector (v x) x.2.2 := (inv x).symm
        _ = sector (v t) t.2.2 := by rw [vx,vt,hp _ xx _ tt]
        _ = t := inv t
    exact ⟨(0,0,0),fun _ hx hx' => (hz (hx' ▸ (mem_filter.mp hx).2)).elim⟩
  choose a ha using anchor
  let g := fun z => (b (a z)).1
  let l := fun z => (b (a z)).2 - (a z).2.2
  have bs (x) (hx : x ∈ domain A X) : slots g l x = b x := by
    have ea := (ha _ _ hx rfl).symm
    simp [slots,g,l,ea]
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    change (slots g l x).1 ∈ A ∧ _
    rw [bs _ hx]
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (bx x hx)
    exact ⟨(mem_product.mp hm).1,hn⟩
  have inj : Set.InjOn (slots g l) ↑(domain A X) := by
    intro x hx y hy eq
    rw [bs _ hx,bs _ hy,value _ hx,value _ hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l (fun _ hz => (mem_sdiff.mp hz).2) fresh inj
  have all' : domain A (U ∪ X) = flags A := by
    ext x
    unfold domain
    rw [mem_filter,and_iff_left_iff_imp]
    intro hx
    by_cases hu : v x ∈ U
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem v hx,hu⟩)
  change layout A (U ∪ X) w i at hwi
  unfold layout at hwi
  rw [all'] at hwi
  exact ⟨w,i,hwi.1,hwi.2,hfix⟩

private def base (x : ℤ × ℤ × Fin 4) : Cell := (x.1,x.2.1)

private def v (x : ℤ × ℤ × Fin 4) : Cell :=
  (x.1 + (if x.2.2 = 1 ∨ x.2.2 = 2 then 1 else 0),
   x.2.1 + (if x.2.2 = 2 ∨ x.2.2 = 3 then 1 else 0))

private def sector (z : Cell) (q : Fin 4) : ℤ × ℤ × Fin 4 :=
  (z.1 - (if q = 1 ∨ q = 2 then 1 else 0),z.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)

private def flags (A : Finset Cell) : Finset (ℤ × ℤ × Fin 4) :=
  A.biUnion fun p => {(p.1,p.2,0),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}

private def verts (A : Finset Cell) := (flags A).image v

private def fan (A : Finset Cell) (z : Cell) :=
  univ.filter fun q : Fin 4 => base (sector z q) ∈ A

private def arc (R : Finset (Fin 4)) : Prop :=
  ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R

private def deg (A : Finset Cell) (z : Cell) := (fan A z).card

private def twos (A : Finset Cell) := (verts A).filter (fun z => deg A z = 2)

private def full (A : Finset Cell) := (verts A).filter (fun z => deg A z = 4)

private def large (A : Finset Cell) := (verts A).filter (fun z => 3 ≤ deg A z)

private def domain (A U : Finset Cell) := (flags A).filter fun x => v x ∈ U

private def slots (f : Cell → Cell) (k : Cell → Fin 4) (x : ℤ × ℤ × Fin 4) :=
  (f (v x),x.2.2+k (v x))

private def sw (x : Cell × Bool) : Cell :=
  if x.2 then (x.1.1+1,x.1.2+1) else x.1

private def tips (L : Finset Cell) := (L ×ˢ (univ : Finset Bool)).image sw

private lemma injectWithin (U V : Finset Cell) (h : U.card ≤ V.card) :
    ∃ f : Cell → Cell, Set.MapsTo f ↑U ↑V ∧ Set.InjOn f ↑U := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card V by simpa only [Fintype.card_coe] using h)
  let f := fun a : Cell => if ha : a ∈ U then (g ⟨a,ha⟩).val else a
  have hit {a : Cell} (ha : a ∈ U) : f a = (g ⟨a,ha⟩).val := dif_pos ha
  refine ⟨f,fun a ha => ?_,?_⟩
  · rw [hit ha]
    exact (g ⟨a,ha⟩).property
  · intro a ha b hb e
    rw [hit ha,hit hb] at e
    exact congrArg Subtype.val (g.injective (Subtype.ext e))

private lemma flag_iff {A : Finset Cell} {x : ℤ × ℤ × Fin 4} :
    x ∈ flags A ↔ base x ∈ A := memFlags

private lemma fan_mem {A : Finset Cell} {z : Cell} {i : Fin 4} :
    i ∈ fan A z ↔ sector z i ∈ flags A := memFan

private lemma vi (z : Cell) (i : Fin 4) : v (sector z i) = z := by
  ext <;> simp only [v,sector] <;> split_ifs <;> omega

private lemma fan_of_flag {A : Finset Cell} {x : ℤ × ℤ × Fin 4} (hx : x ∈ flags A) :
    x.2.2 ∈ fan A (v x) := selfFan hx

private lemma atVertex {A : Finset Cell} {z : Cell} : z ∈ verts A ↔ (fan A z).Nonempty := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨x.2.2,fan_of_flag hx⟩
  rintro ⟨i,hi⟩
  exact mem_image.mpr ⟨sector z i,fan_mem.mp hi,vi _ _⟩

private lemma degree_le (A : Finset Cell) (z : Cell) : deg A z ≤ 4 :=
  (card_le_univ _).trans (by simp)

private lemma zero_sector {A : Finset Cell} {z : Cell} : (0:Fin 4) ∈ fan A z ↔ z ∈ A := by
  rw [fan,mem_filter]
  simp [base,sector]

private lemma two_sector {A : Finset Cell} {z : Cell} :
    (2:Fin 4) ∈ fan A z ↔ (z.1-1,z.2-1) ∈ A := by
  rw [fan,mem_filter]
  simp [base,sector]

private lemma full_iff {A : Finset Cell} {z : Cell} :
    z ∈ full A ↔ fan A z = univ := by
  have h : deg A z = 4 ↔ fan A z = univ := by simpa [deg] using card_eq_iff_eq_univ (fan A z)
  rw [full,mem_filter,h,and_iff_right_iff_imp,atVertex]
  intro e
  rw [e]
  exact univ_nonempty

private lemma cornerHyp (A : Finset Cell) : corners A (verts A) := by
  intro a ha
  rcases a with ⟨u,w⟩
  let a : Cell := (u,w)
  have loc (i : Fin 4) : v (a.1,a.2,i) ∈ verts A :=
    mem_image_of_mem v (flag_iff.mpr ha)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [v,a] using loc 0
  · simpa [v,a,Prod.mk_add_mk] using loc 2
  · simpa [v,a,Prod.mk_add_mk] using loc 1
  · simpa [v,a,Prod.mk_add_mk] using loc 3

private lemma allFour (A : Finset Cell) (x y : ℤ)
    (h0 : (x,y) ∈ A) (h1 : (x-1,y) ∈ A) (h3 : (x,y-1) ∈ A) (h2 : (x-1,y-1) ∈ A) :
    (x,y) ∈ full A := by
  apply full_iff.mpr
  ext i
  rw [fan,mem_filter]
  fin_cases i <;> simp +decide [sector,base,h0,h1,h2,h3]

private lemma sizeFlags (A : Finset Cell) :
    4*A.card = (verts A).card + (twos A).card + 2*(large A).card + (full A).card := by
  have fiber (z) : ((flags A).filter (fun x => v x = z)).card = deg A z := by
    apply card_bij (fun x _ => x.2.2)
    · intro x hx
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      exact fan_of_flag hx'
    · intro x hx y hy h
      have e : v x = v y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have ix : sector (v x) x.2.2 = x := inv x
      have iy : sector (v y) y.2.2 = y := inv y
      rw [e,h,iy] at ix
      exact ix.symm
    · intro i hi
      exact ⟨sector z i,mem_filter.mpr ⟨fan_mem.mp hi,vi z i⟩,rfl⟩
  have onV : Set.MapsTo v ↑(flags A) ↑(verts A) := fun _ h => mem_image_of_mem _ h
  have h : (flags A).card = 4*A.card := totalFlags A
  rw [← h,card_eq_sum_card_fiberwise onV]
  have pone : (verts A).card = ∑ _ ∈ verts A, (1:ℕ) := by simp
  rw [pone,twos,large,full,card_filter,card_filter,card_filter,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have lo : 0 < deg A z := card_pos.mpr (atVertex.mp hz)
  have up := degree_le A z
  rw [fiber]
  split_ifs <;> omega

private lemma slack (A : Finset Cell) (hn : A.Nonempty) (hh : IsConnected (shape A)ᶜ) :
    (twos A).card + 2 * (large A).card + 2 ≤ 2 * A.card := by
  have h := lower hn hh (full A) (allFour A) (cornerHyp A)
  have := sizeFlags A
  omega

private def up (x : Cell) : Cell := (x.1+1,x.2+1)

private def down (x : Cell) : Cell := (x.1-1,x.2-1)

private lemma up_down (x : Cell) : up (down x) = x := by simp [up,down]

private lemma down_up (x : Cell) : down (up x) = x := by simp [up,down]

private lemma up_inj : Function.Injective up := Function.LeftInverse.injective down_up

private def free (X : Finset Cell) : Prop := ∀ x ∈ X, up x ∉ X

private def splitDiag (A X Y : Finset Cell) : Prop :=
  X ∪ Y = A ∧ Disjoint X Y ∧ free X ∧ free Y

private def separate (B C : Finset Cell) : Prop := Disjoint (tips B) (tips C)

private def endset (A D : Finset Cell) : Prop := ∀ x ∈ A, up x ∈ A → up x ∉ D

private def tally (D X : Finset Cell) : ℤ := ((tips X ∩ D).card : ℤ)

private lemma top_or_bottom {z : Cell} {X : Finset Cell} :
    z ∈ tips X ↔ z ∈ X ∨ down z ∈ X := by
  constructor
  · intro h
    obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp h
    have hx' : x ∈ X := (mem_product.mp hx).1
    cases b
    · exact Or.inl hx'
    · right
      change down (up x) ∈ X
      rwa [down_up]
  rintro (h|h)
  · exact mem_image.mpr ⟨(z,false),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
  exact mem_image.mpr ⟨(down z,true),mem_product.mpr ⟨h,mem_univ _⟩,up_down z⟩

private lemma sub_tips {X Y : Finset Cell} (h : X ⊆ Y) : tips X ⊆ tips Y := by
  intro z hz
  exact top_or_bottom.mpr ((top_or_bottom.mp hz).imp (@h z) (@h (down z)))

private lemma tips_join (X Y : Finset Cell) : tips (X ∪ Y) = tips X ∪ tips Y := by
  ext z
  simp only [top_or_bottom,mem_union]
  tauto

private lemma free_inj {X : Finset Cell} (h : free X) :
    Set.InjOn sw ↑(X ×ˢ (univ : Finset Bool)) := by
  rintro ⟨p,i⟩ hp ⟨q,j⟩ hq e
  have p' : p ∈ X := (mem_product.mp hp).1
  have q' : q ∈ X := (mem_product.mp hq).1
  cases i <;> cases j
  · exact Prod.ext (show p = q from e) rfl
  · have he : p = up q := e
    exact (h q q' (he ▸ p')).elim
  · have he : up p = q := e
    exact (h p p' (he.symm ▸ q')).elim
  exact Prod.ext (show p = q from up_inj e) rfl

private lemma flip {A X Y : Finset Cell} (s : splitDiag A X Y) : splitDiag A Y X :=
  ⟨(union_comm _ _).trans s.1,s.2.1.symm,s.2.2.2,s.2.2.1⟩

private lemma sides {A X Y : Finset Cell} (s : splitDiag A X Y) : X ⊆ A ∧ Y ⊆ A := by
  rw [← s.1]
  exact ⟨subset_union_left,subset_union_right⟩

private lemma sepSub {X Y B C : Finset Cell} (h : separate B C) (hx : X ⊆ B) (hy : Y ⊆ C) :
    separate X Y := Disjoint.mono (sub_tips hx) (sub_tips hy) h

private lemma no_common {X Y : Finset Cell} (h : separate X Y) : Disjoint X Y :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp h (top_or_bottom.mpr (.inl hx))
    (top_or_bottom.mpr (.inl hy))

private lemma free_join {X Y : Finset Cell} (h : separate X Y) (hx : free X) (hy : free Y) :
    free (X ∪ Y) := by
  intro x hx' hux
  have ht {T : Finset Cell} (h : x ∈ T) : up x ∈ tips T :=
    top_or_bottom.mpr (.inr (by rwa [down_up]))
  rcases mem_union.mp hx' with h1|h1 <;> rcases mem_union.mp hux with h2|h2
  · exact hx _ h1 h2
  · exact disjoint_left.mp h (ht h1) (top_or_bottom.mpr (.inl h2))
  · exact disjoint_left.mp h (top_or_bottom.mpr (.inl h2)) (ht h1)
  exact hy _ h1 h2

private lemma join_parts {A B C X Y U V : Finset Cell} (e : B ∪ C = A)
    (h : separate B C) (hb : splitDiag B X Y) (hc : splitDiag C U V) :
    splitDiag A (X ∪ U) (Y ∪ V) := by
  obtain ⟨hx,hy⟩ := sides hb
  obtain ⟨hu,hv⟩ := sides hc
  refine ⟨?_,?_,free_join (sepSub h hx hu) hb.2.2.1 hc.2.2.1,
    free_join (sepSub h hy hv) hb.2.2.2 hc.2.2.2⟩
  · rw [← e,← hb.1,← hc.1]
    ac_rfl
  · exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hb.2.1,no_common (sepSub h hx hv)⟩,
        disjoint_union_right.mpr ⟨(no_common (sepSub h hy hu)).symm,hc.2.1⟩⟩

private lemma sum_tally {D X Y : Finset Cell} (h : separate X Y) :
    tally D (X ∪ Y) = tally D X + tally D Y := by
  have hd : Disjoint (tips X ∩ D) (tips Y ∩ D) :=
    Disjoint.mono inter_subset_left inter_subset_left h
  simp only [tally,tips_join,union_inter_distrib_right,card_union_of_disjoint hd,Nat.cast_add]

private lemma score_sides {A D X Y : Finset Cell} (hd : endset A D)
    (hv : D ⊆ tips A) (s : splitDiag A X Y) :
    tally D X + tally D Y = D.card := by
  have dis : Disjoint (tips X ∩ D) (tips Y ∩ D) := by
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨hx',hz⟩ := mem_inter.mp hx
    have hy' := (mem_inter.mp hy).1
    have hxA := (sides s).1
    have hyA := (sides s).2
    have bad (hb : z ∈ A) (ht : down z ∈ A) : False := by
      have hs := hd _ ht
      rw [up_down] at hs
      exact hs hb hz
    rcases top_or_bottom.mp hx' with h1|h1 <;> rcases top_or_bottom.mp hy' with h2|h2
    · exact disjoint_left.mp s.2.1 h1 h2
    · exact bad (hxA h1) (hyA h2)
    · exact bad (hyA h2) (hxA h1)
    exact disjoint_left.mp s.2.1 h1 h2
  have eq : (tips X ∩ D) ∪ (tips Y ∩ D) = D := by
    rw [← union_inter_distrib_right,← tips_join,s.1,inter_eq_right.mpr hv]
  unfold tally
  rw [← Nat.cast_add,← card_union_of_disjoint dis,eq]

-- A minimal nonempty successor-closed subset from a leftmost square
-- contains a whole run. Except at the designated start, deletion of
-- any member must break successor closure.
private lemma cut_run {A : Finset Cell} (hn : A.Nonempty) :
    ∃ (B C : Finset Cell) (a : Cell), C ⊂ A ∧ B ∪ C = A ∧ separate B C ∧
      a ∈ B ∧ ∀ x ∈ B, x ≠ a → down x ∈ B := by
  obtain ⟨a,ha,hl⟩ := A.exists_min_image Prod.fst hn
  have start : down a ∉ A := fun hx => by
    have := hl _ hx
    simp [down] at this
  let K := A.powerset.filter fun B : Finset Cell => a ∈ B ∧ ∀ x ∈ B, up x ∈ A → up x ∈ B
  have nk : K.Nonempty := ⟨A,mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,ha,fun _ _ hu => hu⟩⟩
  obtain ⟨B,hb,hmin⟩ := K.exists_min_image Finset.card nk
  obtain ⟨hsub,hab,hs⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp hsub
  have hp (x : Cell) (hx : x ∈ B) (he : x ≠ a) : down x ∈ B := by
    by_contra hn'
    have hg : B.erase x ∈ K := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),
        mem_erase.mpr ⟨Ne.symm he,hab⟩,?_⟩
      intro y hy hu
      have hy' := (mem_erase.mp hy).2
      refine mem_erase.mpr ⟨?_,hs _ hy' hu⟩
      intro e
      apply hn'
      rwa [← e,down_up]
    exact (card_erase_lt_of_mem hx).not_ge (hmin _ hg)
  refine ⟨B,A \ B,a,?_,?_,?_,hab,hp⟩
  · exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h ha)).2 hab⟩
  · ext x
    simp only [mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun he => sub he) And.left,
      fun h => or_iff_not_imp_left.mpr fun ne => ⟨h,ne⟩⟩
  · apply disjoint_left.mpr
    intro z hm ht
    rcases top_or_bottom.mp hm with h|h <;> rcases top_or_bottom.mp ht with e|e
    · exact (mem_sdiff.mp e).2 h
    · obtain ⟨he,hn'⟩ := mem_sdiff.mp e
      exact hn' (hp _ h fun hz => start (hz ▸ he))
    · obtain ⟨he,hn'⟩ := mem_sdiff.mp e
      have next := hs _ h
      rw [up_down] at next
      exact hn' (next he)
    exact (mem_sdiff.mp e).2 h

-- Split one run. If the colors have unequal sizes, both endpoints
-- belong to the larger color. The total endpoint weight is at most two.
private lemma alternating {D B : Finset Cell} {a : Cell} (hd : endset B D)
    (ha : a ∈ B) (hp : ∀ x ∈ B, x ≠ a → down x ∈ B) :
    ∃ X Y, splitDiag B X Y ∧
      (X.card = Y.card ∧ |tally D X - tally D Y| ≤ 2 ∨
       X.card = Y.card+1 ∧ 0 ≤ tally D X - tally D Y ∧ tally D X - tally D Y ≤ 2) := by
  let p := fun x : Cell => x.1 % 2 = a.1 % 2
  let X := B.filter p
  let Y := B.filter fun x => ¬p x
  have sx : X ⊆ B := filter_subset _ _
  have sy : Y ⊆ B := filter_subset _ _
  have ax : a ∈ X := mem_filter.mpr ⟨ha,rfl⟩
  have both : splitDiag B X Y := by
    refine ⟨filter_union_filter_not_eq _ _,?_,?_,?_⟩
    · exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
    · intro x hx hu
      have h := (mem_filter.mp hx).2
      have h' := (mem_filter.mp hu).2
      simp only [p,up] at h h'
      omega
    · intro x hx hu
      have h := (mem_filter.mp hx).2
      have h' := (mem_filter.mp hu).2
      simp only [p,up] at h h'
      omega
  have leftX (x : Cell) (hx : x ∈ X) (e : x ≠ a) : down x ∈ Y := by
    have h := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨hp _ (sx hx) e,?_⟩
    simp only [p,down] at h ⊢
    omega
  have leftY (y : Cell) (hy : y ∈ Y) : down y ∈ X := by
    have h := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨hp _ (sy hy) (fun e => by subst y; exact h rfl),?_⟩
    simp only [p,down] at h ⊢
    omega
  have iy : Y ⊆ X.image up := fun y hy => mem_image.mpr ⟨_,leftY _ hy,up_down y⟩
  have ix : X.erase a ⊆ Y.image up := fun x hx =>
    mem_image.mpr ⟨_,leftX x (mem_erase.mp hx).2 (mem_erase.mp hx).1,up_down x⟩
  have cy := card_le_card iy
  have cx := card_le_card ix
  rw [card_image_of_injective _ up_inj] at cy cx
  have ce : (X.erase a).card+1 = X.card := card_erase_add_one ax
  have forbid (z) (hz : z ∈ D) (prev : down z ∈ B) : z ∉ B := by
    have := hd _ prev
    rw [up_down] at this
    exact fun h => this h hz
  have xx : tips X ∩ D ⊆ insert a (X.image up \ Y) := by
    intro z hz
    obtain ⟨ht,h⟩ := mem_inter.mp hz
    rcases top_or_bottom.mp ht with hm|hm
    · by_cases he : z = a
      · exact mem_insert.mpr (.inl he)
      exact (forbid z h (sy (leftX z hm he)) (sx hm)).elim
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hm,up_down z⟩,
      fun hh => forbid z h (sx hm) (sy hh)⟩)
  have yy : tips Y ∩ D ⊆ Y.image up \ X.erase a := by
    intro z hz
    obtain ⟨ht,h⟩ := mem_inter.mp hz
    rcases top_or_bottom.mp ht with hm|hm
    · exact (forbid z h (sx (leftY z hm)) (sy hm)).elim
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hm,up_down z⟩,
      fun hh => forbid z h (sy hm) (sx (mem_erase.mp hh).2)⟩
  have lx := (card_le_card xx).trans (card_insert_le _ _)
  have ly := card_le_card yy
  rw [card_sdiff_of_subset iy, card_image_of_injective _ up_inj] at lx
  rw [card_sdiff_of_subset ix, card_image_of_injective _ up_inj] at ly
  refine ⟨X,Y,both,?_⟩
  simp only [tally,abs_le]
  omega

private def quota (D A : Finset Cell) (w : ℤ) : Prop :=
  ∃ X Y, splitDiag A X Y ∧
    (X.card = Y.card ∧ |tally D X - tally D Y| ≤ 2 ∨
     Y.card = X.card + 1 ∧ |tally D X - tally D Y + w| ≤ 2)

private lemma glue_quota {w : ℤ} {D A B C X Y U V : Finset Cell} (e : B ∪ C = A)
    (h : separate B C) (hb : splitDiag B X Y) (hc : splitDiag C U V)
    (hp : (X.card + U.card = Y.card + V.card ∧
      |(tally D X - tally D Y) + (tally D U - tally D V)| ≤ 2) ∨
      (Y.card + V.card = X.card + U.card + 1 ∧
      |(tally D X - tally D Y) + (tally D U - tally D V) + w| ≤ 2)) :
    quota D A w := by
  have h1 := sepSub h (sides hb).1 (sides hc).1
  have h2 := sepSub h (sides hb).2 (sides hc).2
  refine ⟨_,_,join_parts e h hb hc,?_⟩
  rw [card_union_of_disjoint (no_common h1),card_union_of_disjoint (no_common h2),
    sum_tally h1,sum_tally h2]
  simp only [abs_le] at hp ⊢
  omega

-- The shift w represents an extra unpaired odd run elsewhere. Balancing
-- uniformly for shifts in [0,2] avoids any arbitrary ordering of odd runs.
set_option maxHeartbeats 1100000 in
private lemma balanced (D A : Finset Cell) (hd : endset A D) (w : ℤ) (hw : 0 ≤ w) (hw' : w ≤ 2) :
    quota D A w := by
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨B,C,a,hc,e,hs,ha,hp⟩ := cut_run hn
      have subB : B ⊆ A := e ▸ subset_union_left
      have eb : endset B D := fun _ hx hu => hd _ (subB hx) (subB hu)
      have ec : endset C D := fun _ hx hu => hd _ (hc.1 hx) (hc.1 hu)
      obtain ⟨X,Y,hb,hn'⟩ := alternating eb ha hp
      rcases hn' with ⟨eq,he⟩ | ⟨eq,lo,hi⟩
      · obtain ⟨U,V,hUV,hq⟩ := ih C hc ec w hw hw'
        by_cases hz : 0 ≤ tally D X - tally D Y ∧
            0 ≤ tally D U - tally D V + (if U.card = V.card then 0 else w) ∨
            tally D X - tally D Y ≤ 0 ∧
            tally D U - tally D V + (if U.card = V.card then 0 else w) ≤ 0
        · apply glue_quota e hs (flip hb) hUV
          simp only [abs_le] at he hq ⊢
          split_ifs at hz <;> omega
        · apply glue_quota e hs hb hUV
          simp only [abs_le] at he hq ⊢
          split_ifs at hz <;> omega
      · obtain ⟨U,V,hUV,hq⟩ := ih C hc ec (tally D X - tally D Y) lo hi
        rcases hq with ⟨hu,ht⟩ | ⟨hu,ht⟩
        · by_cases hz : (0 ≤ w - (tally D X - tally D Y) ∧ 0 ≤ tally D U - tally D V) ∨
              (w - (tally D X - tally D Y) ≤ 0 ∧ tally D U - tally D V ≤ 0)
          · apply glue_quota e hs (flip hb) (flip hUV)
            simp only [abs_le] at ht ⊢
            omega
          · apply glue_quota e hs (flip hb) hUV
            simp only [abs_le] at ht ⊢
            omega
        · apply glue_quota e hs hb hUV
          simp only [abs_le] at ht ⊢
          omega
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,∅,by simp [splitDiag,free],Or.inl ⟨rfl,by simp⟩⟩

private lemma two_vertices {A : Finset Cell}
    (hreg : ∀ z, arc (fan A z)) :
    endset A (twos A) ∧ twos A ⊆ tips A := by
  have every : ∀ S : Finset (Fin 4), (∀ q ∈ S, q+2 ∈ S → q+1 ∈ S ∨ q+3 ∈ S) →
      S.card = 2 → (0 ∈ S ∨ 2 ∈ S) ∧ ¬(0 ∈ S ∧ 2 ∈ S) := by decide
  have aux (z) (hz : z ∈ twos A) : (z ∈ A ∨ down z ∈ A) ∧ ¬(z ∈ A ∧ down z ∈ A) := by
    have hm := every (fan A z) (hreg z) (mem_filter.mp hz).2
    rwa [zero_sector,two_sector] at hm
  constructor
  · intro x hx hu ht
    have := (aux _ ht).2
    rw [down_up] at this
    exact this ⟨hu,hx⟩
  exact fun z hz => top_or_bottom.mpr (aux z hz).1

private lemma hit_full {A X Y : Finset Cell} (h : splitDiag A X Y) : full A ⊆ tips X := by
  intro z hz
  have e := full_iff.mp hz
  have hzA : z ∈ A := zero_sector.mp (by rw [e]; exact mem_univ _)
  have hdA : down z ∈ A := two_sector.mp (by rw [e]; exact mem_univ _)
  rw [← h.1] at hzA hdA
  apply top_or_bottom.mpr
  by_contra hn
  obtain ⟨hz',hd'⟩ := not_or.mp hn
  have := h.2.2.2 _ ((mem_union.mp hdA).resolve_left hd')
  rw [up_down] at this
  exact this ((mem_union.mp hzA).resolve_left hz')

private lemma choose_marked (A : Finset Cell) (hn : A.Nonempty) (hh : IsConnected (shape A)ᶜ)
    (hreg : ∀ z, arc (fan A z)) :
    ∃ L ⊆ A, A.card ≤ 2 * L.card + 1 ∧ free L ∧
      (tips L).card ≤ A.card ∧ full A ⊆ tips L ∧
      (twos A ∩ tips L).card + (large A).card ≤ A.card ∧
      (twos A \ tips L).card + (large A).card ≤ A.card := by
  obtain ⟨hd,hv⟩ := two_vertices hreg
  obtain ⟨X,Y,s,hs⟩ := balanced _ _ hd 0 le_rfl (by decide)
  have htot := score_sides hd hv s
  have cards : A.card = X.card + Y.card := by rw [← s.1,card_union_of_disjoint s.2.1]
  have t : (tips X).card = 2 * X.card := by
    rw [tips,card_image_iff.mpr (free_inj s.2.2.1),card_product,card_univ,Fintype.card_bool,
      mul_comm]
  have sl := slack A hn hh
  have rem := card_sdiff_add_card_inter (twos A) (tips X)
  simp only [abs_le,add_zero,tally] at hs htot
  rw [inter_comm (twos A) (tips X)] at rem
  refine ⟨X,(sides s).1,by omega,s.2.2.1,by omega,hit_full s,?_,?_⟩
  · rw [inter_comm]
    omega
  omega

private lemma tip_occup (A : Finset Cell) : tips A ⊆ verts A := by
  intro z h
  apply atVertex.mpr
  rcases top_or_bottom.mp h with hm|hm
  · exact ⟨0,zero_sector.mpr hm⟩
  exact ⟨2,two_sector.mpr hm⟩

-- If a further fan has size at least m, a bin that already holds at
-- least 5-m occupied slots is blocked. For sizes 2 and 3 the blocked
-- bins have complementary descriptions in terms of marked doubles.
private lemma room {A U : Finset Cell} (sub : U ⊆ verts A)
    (h1 : (twos A ∩ U).card + (large A).card ≤ A.card)
    (h2 : (twos A \ U).card + (large A).card ≤ A.card)
    (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 3) :
    ((verts A \ U).filter fun z => m ≤ deg A z).card +
      (U.filter fun z => 4 < deg A z + m).card ≤ A.card := by
  have l := card_sdiff_add_card_inter (large A) U
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
  · have small : ((verts A \ U).filter fun z => 2 ≤ deg A z) ⊆
        (twos A \ U) ∪ (large A \ U) := by
      intro z h
      obtain ⟨hz,hd⟩ := mem_filter.mp h
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hz
      by_cases he : deg A z = 2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,he⟩,hn⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,by omega⟩,hn⟩)
    have big : (U.filter fun z => 4 < deg A z + 2) ⊆ large A ∩ U := by
      intro z h
      obtain ⟨hu,hd⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hu,by omega⟩,hu⟩
    have := (card_le_card small).trans (card_union_le _ _)
    have := card_le_card big
    omega
  · have small : ((verts A \ U).filter fun z => 3 ≤ deg A z) ⊆ large A \ U := by
      intro z h
      obtain ⟨hz,hd⟩ := mem_filter.mp h
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,hd⟩,hn⟩
    have big : (U.filter fun z => 4 < deg A z + 3) ⊆
        (twos A ∩ U) ∪ (large A ∩ U) := by
      intro z h
      obtain ⟨hu,hd⟩ := mem_filter.mp h
      by_cases he : deg A z = 2
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨sub hu,he⟩,hu⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨sub hu,by omega⟩,hu⟩)
    have := (card_le_card big).trans (card_union_le _ _)
    have := card_le_card small
    omega

private lemma complements (S : Finset (Fin 4)) (hs : arc S) :
    arc (univ \ S) := by
  have every : ∀ R : Finset (Fin 4), (∀ q ∈ R, q+2 ∈ R → q+1 ∈ R ∨ q+3 ∈ R) →
      ∀ q ∈ (univ \ R), q+2 ∈ (univ \ R) → q+1 ∈ (univ \ R) ∨ q+3 ∈ (univ \ R) := by
    decide
  exact every S hs

set_option maxHeartbeats 1400000 in
private lemma fill {A U : Finset Cell}
    (hr : ∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 →
      (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A)
    (sub : U ⊆ verts A) (hcard : U.card ≤ A.card) (hit : full A ⊆ U)
    (h1 : (twos A ∩ U).card + (large A).card ≤ A.card)
    (h2 : (twos A \ U).card + (large A).card ≤ A.card) :
    ∃ (g : Cell → Cell) (l : Cell → Fin 4), (∀ x ∈ flags A, g (v x) ∈ A) ∧
      Set.InjOn (slots g l) ↑(flags A) ∧ Set.InjOn g ↑U := by
  classical
  obtain ⟨f,hf,hi⟩ := injectWithin U A hcard
  let k := fun _ : Cell => (0 : Fin 4)
  have init : (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U) :=
    ⟨fun _ hx => hf (mem_filter.mp hx).2,injSlots k hi⟩
  let C := fun p : Cell =>
    if p ∈ U.image f then univ \ fan A (Function.invFunOn f ↑U p) else univ
  have occ (z) (h : z ∈ U) : C (f z) = univ \ fan A z := by
    unfold C
    rw [if_pos (mem_image_of_mem f h),hi.leftInvOn_invFunOn h]
  have hc (p) (_hp : p ∈ A) : arc (C p) := by
    by_cases e : p ∈ U.image f
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
      rw [occ z hz]
      exact complements _ (isArc hr z)
    rw [show C p = univ from if_neg e]
    exact fun _ _ _ => Or.inl (mem_univ _)
  have clear (p) (_hp : p ∈ A) (i) (hi : i ∈ C p) :
      (p,i) ∉ (domain A U).image (slots f k) := by
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨hr',hu⟩ := mem_filter.mp hx
    have e' : (f (v x),x.2.2) = (p,i) := by simpa [slots,k] using e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
    rw [occ _ hu] at hi
    exact (mem_sdiff.mp hi).2 (fan_of_flag hr')
  have give (m : ℕ) (lo : 2 ≤ m) :
      ((verts A \ U).filter fun z => m ≤ deg A z).card ≤
        (A.filter fun p => m ≤ (C p).card).card := by
    by_cases high : 4 ≤ m
    · have e : ((verts A \ U).filter fun z => m ≤ deg A z) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz',hd⟩ := mem_filter.mp hz
        obtain ⟨hv,hn⟩ := mem_sdiff.mp hz'
        have := degree_le A z
        exact hn (hit (mem_filter.mpr ⟨hv,by omega⟩))
      rw [e,card_empty]
      exact Nat.zero_le _
    let Z := U.filter fun z => 4 < deg A z + m
    have sup : A \ Z.image f ⊆ A.filter fun p => m ≤ (C p).card := by
      intro p hp
      obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
      refine mem_filter.mpr ⟨hp',?_⟩
      by_cases h : p ∈ U.image f
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        have hz' : ¬4 < deg A z + m :=
          fun bad => hn (mem_image_of_mem f (mem_filter.mpr ⟨hz,bad⟩))
        rw [occ _ hz,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        unfold deg at hz'
        omega
      rw [show C p = univ from if_neg h,card_univ,Fintype.card_fin]
      omega
    have hroom := room sub h1 h2 m lo (by omega)
    have hZ : Z.image f ⊆ A := image_subset_iff.mpr fun _ hz => hf (mem_filter.mp hz).1
    have hcount := card_sdiff_add_card_eq_card hZ
    have few : (Z.image f).card ≤ Z.card := card_image_le
    apply le_trans _ (card_le_card sup)
    unfold Z at few hcount ⊢
    omega
  obtain ⟨W,w,i,hw,hfix,ht⟩ := forLarge hr f k init C hc clear give
  obtain ⟨g,l,hg,hs,hgl⟩ := finishSingles hw ht
  have eq (z) (hz : z ∈ U) : g z = f z :=
    (hgl _ (hfix _ hz).1).1.trans (hfix _ hz).2.1
  refine ⟨g,l,hg,hs,?_⟩
  intro a ha b hb e
  rw [eq a ha,eq b hb] at e
  exact hi ha hb e

end SeparatedDonors

open SeparatedDonors

theorem OMA.solution : OMA.R_mse_253518_c2_R1_H1_R1_H2_R1.H1 := by
  intro A hn he hh S c v' ok sw'
  have hr := regular A he hh
  have arc_ok (z) : arc (fan A z) := isArc hr z
  obtain ⟨L,sub,sz,ind,hc,hfull,h1,h2⟩ := choose_marked A hn hh arc_ok
  obtain ⟨f,k,hf,hi,hf'⟩ := fill hr ((sub_tips sub).trans (tip_occup A)) hc hfull h1 h2
  refine ⟨L,f,k,sub,sz,⟨hf,hi⟩,?_⟩
  exact hf'.comp (free_inj ind) (fun _ hx => mem_image_of_mem sw hx)
