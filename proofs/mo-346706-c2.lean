import OMAStatements.S_mo_346706_c2

namespace OMA.S_mo_346706_c2

open Finset
open scoped Classical

variable {P : Type} [PartialOrder P]

private theorem countUp (X Y : Finset P) :
    (∑ x ∈ X, (above Y x).card) = (incid X Y).card := by
  have h := sum_product X Y (fun z : P × P => if z.1 ≤ z.2 then (1 : ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id, above, incid] using h.symm

private theorem countDown (X Y : Finset P) :
    (∑ y ∈ Y, (below X y).card) = (incid X Y).card := by
  have h := sum_product X Y (fun z : P × P => if z.1 ≤ z.2 then (1 : ℕ) else 0)
  rw [sum_comm (s := X) (t := Y)] at h
  simpa only [sum_boole, Nat.cast_id, below, incid] using h.symm

private theorem upRatio (X Y : Finset P) :
    upMean X Y = (incid X Y).card / (X.card : ℚ) := by
  unfold upMean
  rw [← countUp, Nat.cast_sum]

private theorem downRatio (X Y : Finset P) :
    downMean X Y = (incid X Y).card / (Y.card : ℚ) := by
  unfold downMean
  rw [← countDown, Nat.cast_sum]

section Orbit
variable [Fintype P] {T : Tiling P} {I : Type} [Fintype I]

private def pr (i j : Fin 4) (a : Flag T) := (a.val i, a.val j)

private theorem projections (T : Tiling P) {i j : Fin 4} (hij : i ≤ j) :
    univ.image (pr (T := T) i j) = incid (level T i) (level T j) := by
  ext ⟨x,y⟩
  simp only [mem_image, mem_univ, true_and, pr, Prod.mk.injEq, incid, mem_filter, mem_product, level]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨⟨a.property.2 i, a.property.2 j⟩, a.property.1 hij⟩
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨a, ha, hr, ⟨m,rfl⟩, ⟨n,rfl⟩⟩ := T.extend x y hxy
    have hm : m = i := Fin.ext ((hr m).symm.trans hx)
    have hn : n = j := Fin.ext ((hr n).symm.trans hy)
    subst m n
    exact ⟨⟨a, ha, hr⟩, rfl, rfl⟩

omit [Fintype I] in
private theorem sameFiber (O : Orbits T I) (i j : Fin 4) (a b : Flag T)
    (h : O.label a = O.label b) :
    (univ.filter fun x : Flag T => pr i j x = pr i j a).card =
      (univ.filter fun x : Flag T => pr i j x = pr i j b).card := by
  obtain ⟨g, hg, rfl⟩ := (O.same a b).mp h
  have he (x : Flag T) : pr i j (g x) = pr i j (g a) ↔ pr i j x = pr i j a := by
    simp only [pr, Prod.mk.injEq, O.respects g hg]
  apply card_bij' (fun x _ => g x) (fun y _ => g.symm y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (he x).mpr (mem_filter.mp hx).2⟩
  · intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _, (he _).mp ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp hy).2
  · exact fun x _ => g.symm_apply_apply x
  · exact fun y _ => g.apply_symm_apply y

private theorem reciprocalCount {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) :
    (∑ a : A, (1 : ℚ) / (univ.filter fun x => f x = f a).card) =
      ((univ.image f).card : ℚ) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
        (fun a ha => mem_image_of_mem f ha)]
  calc
    _ = ∑ _b ∈ univ.image f, (1 : ℚ) := by
      refine sum_congr rfl fun b hb => ?_
      have hn : (univ.filter fun a => f a = b).Nonempty := by
        obtain ⟨a,ha,h⟩ := mem_image.mp hb
        exact ⟨a, mem_filter.mpr ⟨ha,h⟩⟩
      have hp : ((univ.filter fun a => f a = b).card : ℚ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr hn).ne'
      have hh := sum_congr (s₁ := univ.filter fun a => f a = b) rfl
        (f := fun a => (1 : ℚ) / (univ.filter fun x => f x = f a).card)
        (g := fun _ => (1 : ℚ) / (univ.filter fun x => f x = b).card)
        (fun a ha => by rw [(mem_filter.mp ha).2])
      rw [hh, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hp]
    _ = _ := by simp

private theorem massEq (O : Orbits T I) {i j : Fin 4} (h : i ≤ j) :
    mass O i j = ((incid (level T i) (level T j)).card : ℚ) := by
  rw [← projections T h, ← reciprocalCount (pr (T := T) i j), ← sum_fiberwise univ O.label]
  unfold mass
  refine sum_congr rfl fun k _ => ?_
  let n := (univ.filter fun a : Flag T => pr i j a = pr i j (O.rep k)).card
  calc
    _ = ∑ _a ∈ univ.filter (fun a => O.label a = k), (1 : ℚ) / n := by
      rw [sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      rw [sameFiber O i j a (O.rep k) ((mem_filter.mp ha).2.trans (O.rightInv k).symm)]

private theorem massSelf (O : Orbits T I) (i : Fin 4) :
    mass O i i = ((level T i).card : ℚ) := by
  rw [massEq O le_rfl]
  have hi : incid (level T i) (level T i) = (level T i).image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp only [incid, mem_filter, mem_product, level, mem_univ, true_and, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hxy⟩
      have h : x = y := hxy.eq_of_not_lt (fun hlt => (T.strict hlt).ne (hx.trans hy.symm))
      exact ⟨x,hx,rfl,h⟩
    · rintro ⟨z,hz,rfl,rfl⟩
      exact ⟨⟨hz,hz⟩,le_rfl⟩
  rw [hi, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

private theorem levelPos (T : Tiling P) (i : Fin 4) : 0 < (level T i).card := by
  obtain ⟨x, _⟩ := T.cover 0
  obtain ⟨a, _, ha, _⟩ := T.extend x x le_rfl
  exact card_pos.mpr ⟨a i, mem_filter.mpr ⟨mem_univ _,ha i⟩⟩

private theorem balance (O : Orbits T I) (α β γ η : ℚ) :
    ∑ k, orbitSize O k * score
      (upMean (level T 0) (level T 1)) (downMean (level T 1) (level T 2))
      (upMean (level T 1) (level T 2)) (downMean (level T 2) (level T 3))
      α β γ η (O.rep k) = 0 := by
  let d := upMean (level T 0) (level T 1)
  let p := downMean (level T 1) (level T 2)
  let q := upMean (level T 1) (level T 2)
  let r := downMean (level T 2) (level T 3)
  have pos (i : Fin 4) : ((level T i).card : ℚ) ≠ 0 := by
    exact_mod_cast (levelPos T i).ne'
  calc
    _ = α * (mass O 0 1 - d * mass O 0 0) + β * (mass O 1 2 - p * mass O 2 2) +
        γ * (mass O 1 2 - q * mass O 1 1) + η * (mass O 2 3 - r * mass O 3 3) := by
      simp only [mass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold score
      dsimp only [d,p,q,r]
      ring
    _ = 0 := by
      rw [massSelf O 0, massSelf O 1, massSelf O 2, massSelf O 3,
        massEq O (show (0 : Fin 4) ≤ 1 by decide),
        massEq O (show (1 : Fin 4) ≤ 2 by decide),
        massEq O (show (2 : Fin 4) ≤ 3 by decide)]
      simp only [d,p,q,r,upRatio,downRatio,div_mul_cancel₀ _ (pos _),
        sub_self, mul_zero, add_zero]

private theorem signTest (O : Orbits T I) (s : I → ℚ)
    (h : ∑ k, orbitSize O k * s k = 0) :
    (∀ k, s k = 0) ∨ ((∃ k, s k < 0) ∧ (∃ k, 0 < s k)) := by
  have hp (k : I) : 0 < orbitSize O k := by
    unfold orbitSize
    exact_mod_cast card_pos.mpr
      (show (univ.filter fun a => O.label a = k).Nonempty from
        ⟨O.rep k, mem_filter.mpr ⟨mem_univ _, O.rightInv k⟩⟩)
  by_cases hall : ∀ k, s k = 0
  · exact Or.inl hall
  right
  constructor
  · by_contra! he
    apply hall
    intro k
    have hk := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hp i).le (he i))).mp h k (mem_univ k)
    exact (mul_eq_zero.mp hk).resolve_left (hp k).ne'
  · by_contra! he
    apply hall
    intro k
    have hk := (sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (he i))).mp h k (mem_univ k)
    exact (mul_eq_zero.mp hk).resolve_left (hp k).ne'

end Orbit


omit [PartialOrder P] in
private theorem thinCard {S : Finset P} (h : Thin S) : S.card = 2 := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,⟨hy,hne⟩,hu⟩ := h.2 x hx
  refine card_eq_two.mpr ⟨x,y,Ne.symm hne,?_⟩
  ext z
  simp only [mem_insert, mem_singleton]
  exact ⟨fun hz => or_iff_not_imp_left.mpr (fun hn => hu z ⟨hz,hn⟩),
    by rintro (rfl|rfl) <;> assumption⟩

private theorem sphereCount {X Y Z : Finset P} (h : SphereChains X Y Z) :
    X.card + Z.card = Y.card + 2 := by
  let u := (Matrix.of fun (_ : ↥X) (_ : Unit) => (1 : K)).mulVecLin
  let w := (Matrix.of fun (_ : Unit) (_ : ↥Z) => (1 : K)).mulVecLin
  obtain ⟨hu,hx,hy,hz,hw⟩ := h
  have a := (delta X Y).finrank_range_add_finrank_ker
  have b := (delta Y Z).finrank_range_add_finrank_ker
  have c := w.finrank_range_add_finrank_ker
  rw [← hx, LinearMap.finrank_range_of_inj hu] at a
  rw [← hy] at b
  rw [← hz, LinearMap.range_eq_top.mpr hw, finrank_top] at c
  simp only [Module.finrank_pi, Fintype.card_unit, Fintype.card_coe] at a b c
  omega

/-- Count chains x ≤ y ≤ z first by the two ends, then by the middle. -/
private theorem chains (X Y Z : Finset P)
    (h : ∀ x ∈ X, ∀ z ∈ Z, x ≤ z → Thin (below (above Y x) z)) :
    2 * (incid X Z).card = ∑ y ∈ Y, (below X y).card * (above Z y).card := by
  calc
    _ = ∑ x ∈ X, ∑ z ∈ Z, (below (above Y x) z).card := by
      rw [← countUp, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      calc
        _ = ∑ z ∈ Z, if x ≤ z then 2 else 0 := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
          rfl
        _ = _ := by
          refine sum_congr rfl fun z hz => ?_
          by_cases hxz : x ≤ z
          · rw [if_pos hxz, thinCard (h x hx z hz hxz)]
          · have he : below (above Y x) z = ∅ := by
              ext y
              simp only [above, below, mem_filter, notMem_empty, iff_false]
              exact fun hy => hxz (hy.1.2.trans hy.2)
            rw [if_neg hxz, he, card_empty]
    _ = ∑ x ∈ X, ∑ y ∈ Y, if x ≤ y then (above Z y).card else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [countDown, ← countUp, ← sum_filter]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl


private theorem globalCounts (V E F C : Finset P) (H : LocalManifold V E F C) :
    (incid V E).card = 2 * E.card ∧ (incid F C).card = 2 * F.card ∧
    (V.card : ℤ) - E.card + F.card - C.card = 0 := by
  obtain ⟨he,hf,hvf,hec,hv,hc⟩ := H
  have ve : (incid V E).card = 2 * E.card := by
    rw [← countDown, sum_congr rfl (fun e h => thinCard (he e h)), sum_const,
      smul_eq_mul, mul_comm]
  have fc : (incid F C).card = 2 * F.card := by
    rw [← countUp, sum_congr rfl (fun f h => thinCard (hf f h)), sum_const,
      smul_eq_mul, mul_comm]
  refine ⟨ve, fc, ?_⟩
  have a := chains V E F hvf
  have b := chains E F C hec
  have a' : 2 * (incid V F).card = 2 * (incid E F).card := by
    rw [a, ← countUp, mul_sum]
    exact sum_congr rfl fun e h => by rw [thinCard (he e h)]
  have b' : 2 * (incid E C).card = (incid E F).card * 2 := by
    rw [b, ← countDown, sum_mul]
    exact sum_congr rfl fun f h => by rw [thinCard (hf f h)]
  have vl := sum_congr (s₁ := V) rfl (fun v h => sphereCount (hv v h))
  have cb := sum_congr (s₁ := C) rfl (fun c h => sphereCount (hc c h))
  simp only [sum_add_distrib, countUp, sum_const, smul_eq_mul] at vl
  simp only [sum_add_distrib, countDown, sum_const, smul_eq_mul] at cb
  omega

private theorem tradeoff (V E F C : Finset P)
    (v : 0 < V.card) (e : 0 < E.card) (f : 0 < F.card) (c : 0 < C.card)
    (H : LocalManifold V E F C) :
    (V.card : ℤ) - E.card + F.card - C.card = 0 ∧
    2 * downMean E F * downMean F C = upMean V E *
      (downMean E F * downMean F C - upMean E F * downMean F C + 2 * upMean E F) := by
  obtain ⟨ve,fc,eu⟩ := globalCounts V E F C H
  refine ⟨eu,?_⟩
  have eu' : (V.card : ℚ) - E.card + F.card - C.card = 0 := by exact_mod_cast eu
  rw [upRatio, upRatio, downRatio, downRatio, ve, fc]
  push_cast
  field_simp
  grind

end OMA.S_mo_346706_c2

open OMA.S_mo_346706_c2

theorem OMA.solution : type_of% @OMA.S_mo_346706_c2.main := by
  intro P _ _ T I _ O
  dsimp only
  constructor
  · rw [massSelf O 0, massSelf O 1, massSelf O 2, massSelf O 3,
      massEq O (show (0 : Fin 4) ≤ 1 by decide),
      massEq O (show (1 : Fin 4) ≤ 2 by decide),
      massEq O (show (2 : Fin 4) ≤ 3 by decide)]
    exact ⟨upRatio _ _, downRatio _ _, upRatio _ _, downRatio _ _⟩
  constructor
  · intro α β γ η
    exact signTest O _ (balance O α β γ η)
  · exact tradeoff _ _ _ _ (levelPos T 0) (levelPos T 1) (levelPos T 2) (levelPos T 3)
