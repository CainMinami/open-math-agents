import OMAStatements.S_mo_316555_c2
import Mathlib
namespace MO316555
open Module ValuativeRel QuadraticMap
open OMA.S_mo_316555_c2 (symmetry Preserves IsProductOfSymmetries)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

lemma q_add (Q : QuadraticForm F V) (x y : V) : Q (x + y) = Q x + Q y + polar Q x y := by
  simp only [polar]; ring
lemma pself (Q : QuadraticForm F V) (x : V) : polar Q x x = 2 * Q x := by
  rw [polar_self, two_nsmul, two_mul]
lemma q_smul (Q : QuadraticForm F V) (a : F) (x : V) : Q (a • x) = a * a * Q x := by
  rw [QuadraticMap.map_smul, smul_eq_mul]
lemma pl_smul (Q : QuadraticForm F V) (a : F) (x y : V) : polar Q (a • x) y = a * polar Q x y := by
  rw [polar_smul_left, smul_eq_mul]
lemma pr_smul (Q : QuadraticForm F V) (a : F) (x y : V) : polar Q x (a • y) = a * polar Q x y := by
  rw [polar_smul_right, smul_eq_mul]

/-- the symmetry as a linear map -/
noncomputable def T (Q : QuadraticForm F V) (u : V) : V →ₗ[F] V where
  toFun := symmetry Q u
  map_add' x y := by
    simp only [symmetry, polar_add_right, add_div, add_smul]; abel
  map_smul' a x := by
    simp only [symmetry, pr_smul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

lemma T_apply (Q : QuadraticForm F V) (u x : V) :
    T Q u x = x - (polar Q u x / Q u) • u := rfl

lemma T_iso (Q : QuadraticForm F V) (u : V) (hu : Q u ≠ 0) (x : V) : Q (T Q u x) = Q x := by
  rw [T_apply, sub_eq_add_neg, ← neg_smul, q_add, q_smul, pr_smul, polar_comm Q x u]
  field_simp; ring

lemma T_inv (Q : QuadraticForm F V) (u : V) (hu : Q u ≠ 0) (x : V) : T Q u (T Q u x) = x := by
  have h : polar Q u (T Q u x) = - polar Q u x := by
    rw [T_apply, polar_sub_right, pr_smul, pself]; field_simp; ring
  rw [T_apply Q u (T Q u x), h, T_apply, neg_div, neg_smul]; abel

lemma T_fix (Q : QuadraticForm F V) (u x : V) (h : polar Q u x = 0) : T Q u x = x := by
  rw [T_apply, h, zero_div, zero_smul, sub_zero]

lemma T_swap (Q : QuadraticForm F V) (x y : V) (h : Q y = Q x) (h0 : Q (x - y) ≠ 0) :
    T Q (x - y) y = x := by
  have h1 : Q (x - y) = 2 * Q x - polar Q x y := by
    rw [sub_eq_add_neg, q_add, QuadraticMap.map_neg, h, polar_neg_right]; ring
  have h2 : polar Q (x - y) y = - Q (x - y) := by
    rw [h1, polar_sub_left, pself, h]; ring
  rw [T_apply, h2, neg_div, div_self h0]; simp

lemma iso_polar (Q : QuadraticForm F V) (σ : V →ₗ[F] V) (h : ∀ x, Q (σ x) = Q x) (x y : V) :
    polar Q (σ x) (σ y) = polar Q x y := by
  simp only [polar, ← map_add, h]

section val
variable [ValuativeRel F]
/-- `L` carries an integral form -/
def Int' (Q : QuadraticForm F V) (L : Submodule 𝒪[F] V) : Prop := ∀ x ∈ L, (valuation F) (Q x) ≤ 1

lemma smul_L (L : Submodule 𝒪[F] V) {a : F} (ha : (valuation F) a ≤ 1) {x : V} (hx : x ∈ L) : a • x ∈ L :=
  L.smul_mem (⟨a, ha⟩ : 𝒪[F]) hx

lemma Int'.p {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} (h : Int' Q L) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) : (valuation F) (polar Q x y) ≤ 1 := by
  have : polar Q x y = Q (x + y) - (Q x + Q y) := by simp only [polar]; ring
  rw [this]
  exact ((valuation F).map_sub_le (h _ (L.add_mem hx hy)) (Valuation.map_add_le _ (h _ hx) (h _ hy)))

lemma T_mem {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} (h : Int' Q L) {u x : V}
    (hu : u ∈ L) (hq : (valuation F) (Q u) = 1) (hx : x ∈ L) : T Q u x ∈ L := by
  rw [T_apply]
  exact L.sub_mem hx (smul_L L (by rw [map_div₀, hq, div_one]; exact h.p hu hx) hu)

lemma ne0 {a : F} (h : (valuation F) a = 1) : a ≠ 0 := by rintro rfl; simp at h

/-- Field lemma: at least four elements suffice to avoid the roots of a cubic. -/
lemma field_pick {k : Type} [Field k] (hk : ∃ s : k, s ≠ 0 ∧ s ≠ 1) (h2 : (2 : k) = 0)
    (β δ a b c : k) (hβ : β ≠ 0) (hc : c ≠ 0) :
    ∃ t, β + δ * t ≠ 0 ∧ a + b * t + c * t ^ 2 ≠ 0 := by
  obtain ⟨s, hs0, hs1⟩ := hk
  by_contra H
  push Not at H
  have h11 : (1 : k) + 1 = 0 := by rw [← h2]; norm_num
  have hs2 : 1 + s ≠ 0 := fun h => hs1 (by linear_combination h - h11)
  by_cases hδ : δ = 0
  · subst hδ
    have e0 := H 0 (by simpa using hβ)
    have e1 := H 1 (by simpa using hβ)
    have e2 := H s (by simpa using hβ)
    have : s * (s - 1) * c = 0 := by linear_combination e2 - s * e1 + (s - 1) * e0
    simp [hs0, sub_eq_zero, hs1, hc] at this
  · have key : ∀ t : k, (β + δ * t) * (a + b * t + c * t ^ 2) = 0 := fun t => by
      by_cases h : β + δ * t = 0
      · rw [h, zero_mul]
      · rw [H t h, mul_zero]
    have e0 := key 0
    have e1 := key 1
    have e2 := key s
    have e3 := key (1 + s)
    have : δ * c * (s * (1 + s)) = 0 := by
      linear_combination e0 + e1 + e2 + e3 - (2 * (β * a) + (β * b + δ * a) * (1 + s)
        + (β * c + δ * b) * (1 + s + s ^ 2) + δ * c * (1 + s + s ^ 2 + s ^ 3)) * h2
    simp [hδ, hc, hs0, hs2] at this

/-- The same over the integers of `F`. -/
lemma pick_t (hk : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1) (h2 : (valuation F) 2 < 1)
    {β δ a b c : F} (hβ : (valuation F) β = 1) (hδ : (valuation F) δ ≤ 1) (ha : (valuation F) a ≤ 1) (hb : (valuation F) b ≤ 1) (hc : (valuation F) c = 1) :
    ∃ t, (valuation F) t ≤ 1 ∧ (valuation F) (β + δ * t) = 1 ∧ (valuation F) (a + b * t + c * t ^ 2) = 1 := by
  have hu : ∀ x : 𝒪[F], IsLocalRing.residue 𝒪[F] x ≠ 0 ↔ (valuation F) (x : F) = 1 := fun x => by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      not_not]
    exact (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one
  have h20 : (2 : 𝓀[F]) = 0 := by
    by_contra h
    have := (hu 2).1 (by rw [map_ofNat]; exact h)
    exact h2.ne this
  obtain ⟨t, h1, h3⟩ := field_pick hk h20
    (IsLocalRing.residue 𝒪[F] ⟨β, hβ.le⟩) (IsLocalRing.residue 𝒪[F] ⟨δ, hδ⟩)
    (IsLocalRing.residue 𝒪[F] ⟨a, ha⟩) (IsLocalRing.residue 𝒪[F] ⟨b, hb⟩)
    (IsLocalRing.residue 𝒪[F] ⟨c, hc.le⟩) ((hu _).2 hβ) ((hu _).2 hc)
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective t
  refine ⟨t, t.2, ?_, ?_⟩
  · rw [← map_mul, ← map_add, hu] at h1; exact h1
  · rw [← map_mul, ← map_pow, ← map_mul, ← map_add, ← map_add, hu] at h3; exact h3

lemma add_unit {a b : F} (ha : (valuation F) a = 1) (hb : (valuation F) b < 1) : (valuation F) (a + b) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (by rwa [ha]), ha]
lemma add_unit' {a b : F} (ha : (valuation F) a < 1) (hb : (valuation F) b = 1) : (valuation F) (a + b) = 1 := by
  rw [add_comm]; exact add_unit hb ha

/-- The auxiliary vector. -/
lemma pick_w (hk : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1) (h2 : (valuation F) 2 < 1)
    {Q : QuadraticForm F V} {L W : Submodule 𝒪[F] V} (hQ : Int' Q L) (hW : W ≤ L)
    {x y v1 v2 w1 : V} (hx : x ∈ L) (hy : y ∈ L) (h1 : v1 ∈ W) (h2' : v2 ∈ W) (hw : w1 ∈ W)
    (e1 : (valuation F) (polar Q x v1) = 1) (e2 : (valuation F) (polar Q y v2) = 1) (e3 : (valuation F) (Q w1) = 1) :
    ∃ w ∈ W, (valuation F) (Q w) = 1 ∧ (valuation F) (polar Q x w) = 1 ∧ (valuation F) (polar Q y w) = 1 := by
  have lt : ∀ {z u}, z ∈ L → u ∈ W → (valuation F) (polar Q z u) ≠ 1 → (valuation F) (polar Q z u) < 1 :=
    fun hz hu h => lt_of_le_of_ne (hQ.p hz (hW hu)) h
  -- a vector on which both functionals are units
  obtain ⟨z, hz, z1, z2⟩ : ∃ z ∈ W, (valuation F) (polar Q x z) = 1 ∧ (valuation F) (polar Q y z) = 1 := by
    by_cases a1 : (valuation F) (polar Q y v1) = 1
    · exact ⟨v1, h1, e1, a1⟩
    by_cases a2 : (valuation F) (polar Q x v2) = 1
    · exact ⟨v2, h2', a2, e2⟩
    refine ⟨v1 + v2, W.add_mem h1 h2', ?_, ?_⟩
    · rw [polar_add_right]; exact add_unit e1 (lt hx h2' a2)
    · rw [polar_add_right]; exact add_unit' (lt hy h1 a1) e2
  have main : ∀ {x y}, x ∈ L → y ∈ L → (valuation F) (polar Q x z) = 1 → (valuation F) (polar Q y z) = 1 →
      (valuation F) (polar Q y w1) ≠ 1 → ∃ w ∈ W, (valuation F) (Q w) = 1 ∧ (valuation F) (polar Q x w) = 1 ∧ (valuation F) (polar Q y w) = 1 := by
    intro x y hx hy z1 z2 h
    obtain ⟨t, t0, t1, t3⟩ := pick_t hk h2 z1 (hQ.p hx (hW hw)) (hQ z (hW hz))
      (hQ.p (hW hz) (hW hw)) e3
    refine ⟨z + t • w1, W.add_mem hz (smul_L W t0 hw), ?_, ?_, ?_⟩
    · rw [q_add, q_smul, pr_smul, ← t3]; ring_nf
    · rw [polar_add_right, pr_smul, mul_comm]; exact t1
    · rw [polar_add_right, pr_smul]
      refine add_unit z2 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right t0 zero_le (lt hy hw h)
  by_cases a1 : (valuation F) (polar Q y w1) = 1
  · by_cases a2 : (valuation F) (polar Q x w1) = 1
    · exact ⟨w1, hw, e3, a2, a1⟩
    · obtain ⟨w, i, j, k, l⟩ := main hy hx z2 z1 a2
      exact ⟨w, i, j, l, k⟩
  · exact main hx hy z1 z2 a1

/-- `σ` is an isometry carrying `L` into itself -/
def Good (Q : QuadraticForm F V) (L : Submodule 𝒪[F] V) (σ : V →ₗ[F] V) : Prop :=
  (∀ x, Q (σ x) = Q x) ∧ ∀ x ∈ L, σ x ∈ L

lemma Good.T {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} (hQ : Int' Q L) {u : V} (hu : u ∈ L)
    (hq : (valuation F) (Q u) = 1) {σ : V →ₗ[F] V} (h : Good Q L σ) : Good Q L (T Q u ∘ₗ σ) :=
  ⟨fun x => by rw [LinearMap.comp_apply, T_iso Q u (ne0 hq), h.1],
    fun x hx => T_mem hQ hu hq (h.2 x hx)⟩

omit [ValuativeRel F] in
lemma fix_perp {Q : QuadraticForm F V} {σ : V →ₗ[F] V} (h : ∀ x, Q (σ x) = Q x) {z : V}
    (hz : σ z = z) (x : V) : polar Q (x - σ x) z = 0 := by
  rw [polar_sub_left]
  nth_rewrite 2 [← hz]
  rw [iso_polar Q σ h, sub_self]

/-- One symmetry moves `σ x` back to `x` if `Q (x - σ x)` is a unit. -/
lemma one_step {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V}
    {σ : V →ₗ[F] V} (h : Good Q L σ) {x : V} (hx : x ∈ L) (hu : (valuation F) (Q (x - σ x)) = 1) :
    ∃ u ∈ L, (valuation F) (Q u) = 1 ∧ T Q u (σ x) = x ∧ ∀ z, σ z = z → T Q u (σ z) = z :=
  ⟨x - σ x, L.sub_mem hx (h.2 x hx), hu, T_swap Q x (σ x) (h.1 x) (ne0 hu),
    fun z hz => by rw [hz]; exact T_fix _ _ _ (fix_perp h.1 hz x)⟩

/-- At most two symmetries move `σ x` back to `x`. -/
lemma two_step (hk : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1) (h2 : (valuation F) 2 < 1)
    {Q : QuadraticForm F V} {L W : Submodule 𝒪[F] V} (hQ : Int' Q L) (hW : W ≤ L)
    {σ : V →ₗ[F] V} (h : Good Q L σ) {x v1 w1 : V} (hx : x ∈ L) (h1 : v1 ∈ W) (h1' : σ v1 ∈ W)
    (hw : w1 ∈ W) (e1 : (valuation F) (polar Q x v1) = 1) (e3 : (valuation F) (Q w1) = 1) :
    ∃ l : List V, l.length ≤ 2 ∧ (∀ u ∈ l, u ∈ L ∧ (valuation F) (Q u) = 1) ∧
      ∃ τ : V →ₗ[F] V, Good Q L τ ∧ (∀ z, σ z = l.foldr (symmetry Q) (τ z)) ∧ τ x = x ∧
        ∀ z, σ z = z → (∀ w ∈ W, polar Q w z = 0) → τ z = z := by
  by_cases hu : (valuation F) (Q (x - σ x)) = 1
  · obtain ⟨u, uL, uq, ux, uz⟩ := one_step h hx hu
    refine ⟨[u], by simp, by simpa using ⟨uL, uq⟩, T Q u ∘ₗ σ, h.T hQ uL uq, fun z => ?_, ux,
      fun z hz _ => uz z hz⟩
    exact (T_inv Q u (ne0 uq) (σ z)).symm
  · have hu' : (valuation F) (Q (x - σ x)) < 1 := lt_of_le_of_ne (hQ _ (L.sub_mem hx (h.2 x hx))) hu
    obtain ⟨w, wW, wq, wx, wy⟩ := pick_w hk h2 hQ hW hx (h.2 x hx) h1 h1' hw e1
      (by rw [iso_polar Q σ h.1]; exact e1) e3
    have g' := h.T hQ (hW wW) wq
    have key : Q (x - (T Q w ∘ₗ σ) x) =
        Q (x - σ x) + polar Q (σ x) w * polar Q x w / Q w := by
      have := ne0 wq
      have e : x - (T Q w ∘ₗ σ) x = (x - σ x) + (polar Q w (σ x) / Q w) • w := by
        rw [LinearMap.comp_apply, T_apply]; abel
      rw [e, q_add, q_smul, pr_smul, polar_sub_left, polar_comm Q w]
      field_simp; ring
    have hu2 : (valuation F) (Q (x - (T Q w ∘ₗ σ) x)) = 1 := by
      rw [key]
      exact add_unit' hu' (by rw [map_div₀, map_mul, wx, wy, wq]; simp)
    obtain ⟨u, uL, uq, ux, uz⟩ := one_step g' hx hu2
    refine ⟨[w, u], by simp, by simpa using ⟨⟨hW wW, wq⟩, uL, uq⟩, T Q u ∘ₗ (T Q w ∘ₗ σ),
      g'.T hQ uL uq, fun z => ?_, ux, fun z hz hp => uz z ?_⟩
    · change σ z = T Q w (T Q u (T Q u (T Q w (σ z))))
      rw [T_inv Q u (ne0 uq), T_inv Q w (ne0 wq)]
    · rw [LinearMap.comp_apply, hz]; exact T_fix _ _ _ (hp w wW)

/-- The induction. -/
lemma gen (hk : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1) (h2 : (valuation F) 2 < 1)
    {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} (hQ : Int' Q L) {n : ℕ}
    (x : Basis (Fin n) F V) (w : Fin n → V) (hx : ∀ i, x i ∈ L) (hw : ∀ i, w i ∈ L)
    (hxw : ∀ i j, polar Q (x i) (w j) = if j = i then 1 else 0)
    (hexp : ∀ z, z = ∑ i, polar Q (x i) z • w i)
    (h0 : ∀ h : 0 < n, (valuation F) (Q (w ⟨0, h⟩)) = 1) :
    ∀ j ≤ n, ∀ σ : V →ₗ[F] V, Good Q L σ → (∀ i : Fin n, j ≤ i → σ (x i) = x i) →
      ∃ l : List V, l.length ≤ 2 * j - 1 ∧ (∀ u ∈ l, u ∈ L ∧ (valuation F) (Q u) = 1) ∧
        ∀ z, σ z = l.foldr (symmetry Q) z := by
  intro j
  induction j with
  | zero =>
    intro _ σ _ hf
    refine ⟨[], by simp, by simp, fun z => ?_⟩
    have : σ = LinearMap.id := x.ext fun i => hf i (Nat.zero_le _)
    rw [this]; rfl
  | succ j ih =>
    intro hj σ h hf
    let j' : Fin n := ⟨j, hj⟩
    have hfix' : ∀ {τ : V →ₗ[F] V}, τ (x j') = x j' →
        (∀ i : Fin n, j + 1 ≤ i → τ (x i) = x i) → ∀ i : Fin n, j ≤ i → τ (x i) = x i := by
      intro τ a b i hi
      rcases Nat.eq_or_lt_of_le hi with e | e
      · have : i = j' := Fin.ext e.symm
        rw [this, a]
      · exact b i e
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · -- the last vector: at most one symmetry
      by_cases hs : σ (x j') = x j'
      · obtain ⟨l, a, b, c⟩ := ih (Nat.zero_le _) σ h (hfix' hs hf)
        exact ⟨l, by omega, b, c⟩
      · have hz : x j' - σ (x j') = polar Q (x j') (x j' - σ (x j')) • w j' := by
          conv_lhs => rw [hexp (x j' - σ (x j'))]
          refine Finset.sum_eq_single j' (fun i _ hi => ?_) (by simp)
          have : 1 ≤ (i : ℕ) := by
            rcases Nat.eq_zero_or_pos i with e | e
            · exact absurd (Fin.ext e) hi
            · exact e
          rw [polar_comm, fix_perp h.1 (hf i this), zero_smul]
        have e : Q (x j' - σ (x j')) = polar Q (x j') (x j' - σ (x j')) := by
          rw [polar_sub_right, pself, sub_eq_add_neg, q_add, QuadraticMap.map_neg, h.1,
            polar_neg_right]; ring
        set c := polar Q (x j') (x j' - σ (x j')) with hc
        have hw0 := h0 (by omega)
        have c0 : c ≠ 0 := by
          intro h0
          rw [h0, zero_smul, sub_eq_zero] at hz
          exact hs hz.symm
        have e' : c * Q (w j') = 1 := by
          have : Q (x j' - σ (x j')) = c * c * Q (w j') := by
            conv_lhs => rw [hz]
            exact q_smul _ _ _
          rw [e] at this
          exact mul_left_cancel₀ c0 (by linear_combination -this)
        have hu : (valuation F) (Q (x j' - σ (x j'))) = 1 := by
          rw [e]
          have := congrArg (valuation F) e'
          rwa [map_mul, map_one, hw0, mul_one] at this
        obtain ⟨u, uL, uq, ux, uz⟩ := one_step h (hx j') hu
        obtain ⟨l, a, b, c⟩ := ih (Nat.zero_le _) (T Q u ∘ₗ σ) (h.T hQ uL uq)
          (hfix' ux fun i hi => uz _ (hf i hi))
        refine ⟨u :: l, by simp at a ⊢; exact a, ?_, fun z => ?_⟩
        · simpa using ⟨⟨uL, uq⟩, b⟩
        · rw [List.foldr_cons, ← c z]; exact (T_inv Q u (ne0 uq) (σ z)).symm
    · let W : Submodule 𝒪[F] V :=
        { carrier := {z | z ∈ L ∧ ∀ i : Fin n, j + 1 ≤ i → polar Q z (x i) = 0}
          zero_mem' := ⟨L.zero_mem, fun i _ => by simp⟩
          add_mem' := fun a b => ⟨L.add_mem a.1 b.1, fun i hi => by
            rw [polar_add_left, a.2 i hi, b.2 i hi, add_zero]⟩
          smul_mem' := fun c z a => ⟨L.smul_mem c a.1, fun i hi => by
            change polar Q ((c : F) • z) (x i) = 0
            rw [pl_smul, a.2 i hi, mul_zero]⟩ }
      have hwW : ∀ k : Fin n, (k : ℕ) ≤ j → w k ∈ W := fun k hk => ⟨hw k, fun i hi => by
        rw [polar_comm, hxw, if_neg]; rintro rfl; omega⟩
      have hσW : σ (w j') ∈ W := ⟨h.2 _ (hw _), fun i hi => by
        rw [← hf i hi, iso_polar Q σ h.1]; exact (hwW j' le_rfl).2 i hi⟩
      obtain ⟨l1, a1, b1, τ, gτ, c1, d1, f1⟩ := two_step hk h2 hQ (W := W) (fun _ h => h.1) h
        (hx j') (hwW j' le_rfl) hσW (hwW ⟨0, by omega⟩ (Nat.zero_le _))
        (by rw [hxw, if_pos rfl, map_one]) (h0 (by omega))
      obtain ⟨l, a, b, c⟩ := ih (by omega) τ gτ
        (hfix' d1 fun i hi => f1 _ (hf i hi) fun w hw => hw.2 i hi)
      refine ⟨l1 ++ l, by rw [List.length_append]; omega, ?_, fun z => ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact b1 u hu
        · exact b u hu
      · rw [List.foldr_append, ← c z, c1 z]

section lat
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- the polar form as a bilinear form -/
def BF (Q : QuadraticForm F V) : LinearMap.BilinForm F V := polarBilin Q

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma BF_nd {Q : QuadraticForm F V} (h : ∀ x, (∀ y, polar Q x y = 0) → x = 0) :
    (BF Q).Nondegenerate :=
  ⟨h, fun x hx => h x fun y => by rw [polar_comm]; exact hx y⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma mem_of_dual {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V}
    (hD : ∀ x, (∀ y ∈ L, (valuation F) (polar Q x y) ≤ 1) → x ∈ L) {ι : Type} [Fintype ι]
    (e : Basis ι 𝒪[F] L) (x : V) (h : ∀ i, (valuation F) (polar Q x (e i)) ≤ 1) : x ∈ L := by
  refine hD x fun y hy => ?_
  have : y = ∑ i, ((e.repr ⟨y, hy⟩ i : 𝒪[F]) : F) • (e i : V) := by
    conv_lhs => rw [show y = ((⟨y, hy⟩ : L) : V) from rfl, ← e.sum_repr ⟨y, hy⟩]
    simp only [Submodule.coe_sum, Submodule.coe_smul]; rfl
  rw [this, ← polarBilin_apply_apply, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [polarBilin_apply_apply, pr_smul, map_mul]
  exact mul_le_one' (e.repr ⟨y, hy⟩ i).2 (h i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma exists_dual {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} [L.IsLattice F]
    (hN : ∀ x, (∀ y, polar Q x y = 0) → x = 0)
    (hD : ∀ x, (∀ y ∈ L, (valuation F) (polar Q x y) ≤ 1) → x ∈ L) {n : ℕ} (e : Basis (Fin n) 𝒪[F] L) :
    ∃ x : Basis (Fin n) F V, (∀ i, x i ∈ L) ∧
      ∀ i j, polar Q (x i) (e j) = if j = i then 1 else 0 := by
  classical
  have H : ∀ i j, polar Q ((BF Q).dualBasis (BF_nd hN) (e.extendOfIsLattice F) i) (e j) =
      if j = i then 1 else 0 := fun i j => by
    have := LinearMap.BilinForm.apply_dualBasis_left (BF_nd hN) (e.extendOfIsLattice F) i j
    rwa [Basis.extendOfIsLattice_apply] at this
  refine ⟨_, fun i => mem_of_dual hD e _ fun j => ?_, H⟩
  rw [H]; split_ifs <;> simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma adapted (h2 : (valuation F) 2 < 1) {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} [L.IsLattice F]
    (hN : ∀ x, (∀ y, polar Q x y = 0) → x = 0) (hQ : Int' Q L)
    (hD : ∀ x, (∀ y ∈ L, (valuation F) (polar Q x y) ≤ 1) → x ∈ L) {n : ℕ} (e : Basis (Fin n) 𝒪[F] L) :
    ∃ e : Basis (Fin n) 𝒪[F] L, ∀ h : 0 < n, (valuation F) (Q (e ⟨0, h⟩)) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨e, fun h => absurd h (lt_irrefl _)⟩
  by_cases H : ∃ i, (valuation F) (Q (e i)) = 1
  · obtain ⟨i, hi⟩ := H
    exact ⟨e.reindex (Equiv.swap i ⟨0, hn⟩), fun _ => by simpa using hi⟩
  push Not at H
  have H' : ∀ i, (valuation F) (Q (e i)) < 1 := fun i => lt_of_le_of_ne (hQ _ (e i).2) (H i)
  obtain ⟨x, xL, hx⟩ := exists_dual hN hD e
  let o : Fin n := ⟨0, hn⟩
  obtain ⟨k, hk⟩ : ∃ k, (valuation F) (polar Q (e o) (e k)) = 1 := by
    by_contra hc
    push Not at hc
    have : x o = ∑ i, ((e.repr ⟨x o, xL o⟩ i : 𝒪[F]) : F) • (e i : V) := by
      conv_lhs => rw [show x o = ((⟨x o, xL o⟩ : L) : V) from rfl, ← e.sum_repr ⟨x o, xL o⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul]; rfl
    have h1 : polar Q (e o) (x o) = 1 := by rw [polar_comm, hx, if_pos rfl]
    rw [this, ← polarBilin_apply_apply, map_sum] at h1
    have : (valuation F) (∑ i, polarBilin Q (e o) (((e.repr ⟨x o, xL o⟩ i : 𝒪[F]) : F) • (e i : V))) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rw [polarBilin_apply_apply, pr_smul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (e.repr ⟨x o, xL o⟩ i).2 zero_le
        (lt_of_le_of_ne (hQ.p (e o).2 (e i).2) (hc i))
    rw [h1, map_one] at this
    exact lt_irrefl _ this
  have hko : k ≠ o := by
    rintro rfl
    rw [pself, map_mul] at hk
    exact absurd hk (mul_lt_one_of_nonneg_of_lt_one_left zero_le h2 (H' _).le).ne
  have hf : e.coord o (e k) = 0 := by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hko.symm]
  refine ⟨e.map (LinearEquiv.transvection hf), fun h => ?_⟩
  have : ((e.map (LinearEquiv.transvection hf) ⟨0, h⟩ : L) : V) = (e o : V) + (e k : V) := by
    rw [Basis.map_apply, LinearEquiv.transvection.apply, Basis.coord_apply]
    simp [o]
  rw [this, q_add]
  exact add_unit' (Valuation.map_add_lt _ (H' _) (H' _)) hk

/-- The positive part for an even unimodular lattice. -/
lemma positive (hk : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1) (h2 : (valuation F) 2 < 1) [FiniteDimensional F V]
    {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} [L.IsLattice F]
    (hN : ∀ x, (∀ y, polar Q x y = 0) → x = 0) (hQ : Int' Q L)
    (hD : ∀ x, (∀ y ∈ L, (valuation F) (polar Q x y) ≤ 1) → x ∈ L)
    (σ : V →ₗ[F] V) (hσ : Good Q L σ) :
    ∃ l : List V, l.length ≤ 2 * finrank F V - 1 ∧ (∀ u ∈ l, u ∈ L ∧ (valuation F) (Q u) = 1) ∧
      ∀ z, σ z = l.foldr (symmetry Q) z := by
  have hr : finrank 𝒪[F] L = finrank F V := by
    unfold finrank; rw [Submodule.IsLattice.rank' F L]
  obtain ⟨e, he⟩ := adapted h2 hN hQ hD (finBasisOfFinrankEq 𝒪[F] L hr)
  obtain ⟨x, xL, hx⟩ := exists_dual hN hD e
  refine gen hk h2 hQ x (fun i => (e i : V)) xL (fun i => (e i).2) hx (fun z => ?_) he _ le_rfl σ hσ
    (fun i hi => absurd i.2 (not_lt.2 hi))
  have hz := (e.extendOfIsLattice F).sum_repr z
  have hc : ∀ i, polar Q (x i) z = (e.extendOfIsLattice F).repr z i := fun i => by
    conv_lhs => rw [← hz]
    rw [← polarBilin_apply_apply, map_sum, Finset.sum_eq_single i]
    · rw [polarBilin_apply_apply, pr_smul, Basis.extendOfIsLattice_apply, hx, if_pos rfl, mul_one]
    · intro j _ hj
      rw [polarBilin_apply_apply, pr_smul, Basis.extendOfIsLattice_apply, hx, if_neg hj, mul_zero]
    · simp
  conv_lhs => rw [← hz]
  exact Finset.sum_congr rfl fun i _ => by rw [hc, Basis.extendOfIsLattice_apply]
end lat

lemma preserves_of {Q : QuadraticForm F V} {L : Submodule 𝒪[F] V} {u : V} (hu : Q u ≠ 0)
    (h : ∀ x ∈ L, symmetry Q u x ∈ L) : Preserves L (symmetry Q u) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  · intro x hx; exact ⟨_, h x hx, T_inv Q u hu x⟩

omit [ValuativeRel F] in
lemma symmetry_scale {Q : QuadraticForm F V} {c : F} (hc : c ≠ 0) (u : V) :
    symmetry (c • Q) u = symmetry Q u := by
  funext x
  have : polar (c • Q) u x = c * polar Q u x := by
    simp only [polar, _root_.smul_apply, smul_eq_mul]; ring
  rw [symmetry, symmetry, this, _root_.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/- The example over residue field `𝔽₂` -/

abbrev V4 (R : Type) := Fin 4 → R

/-- two hyperbolic planes -/
noncomputable def H (F : Type) [Field F] : QuadraticForm F (V4 F) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) +
    QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 3)

def h {R : Type} [CommRing R] (x : V4 R) : R := x 0 * x 1 + x 2 * x 3
def bh {R : Type} [CommRing R] (x y : V4 R) : R :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

omit [ValuativeRel F] in
lemma H_apply (x : V4 F) : H F x = h x := rfl
omit [ValuativeRel F] in
lemma H_polar (x y : V4 F) : polar (H F) x y = bh x y := by
  change h (x + y) - h x - h y = bh x y
  simp only [h, bh, Pi.add_apply]; ring

lemma bh_dual {R : Type} [CommRing R] (x : V4 R) (i : Fin 4) :
    ∃ j, bh x (Pi.single j 1) = x i := by
  fin_cases i
  · exact ⟨1, by simp [bh]⟩
  · exact ⟨0, by simp [bh]⟩
  · exact ⟨3, by simp [bh]⟩
  · exact ⟨2, by simp [bh]⟩

variable (F) in
/-- integral vectors -/
def L4 : Submodule 𝒪[F] (V4 F) where
  carrier := {x | ∀ i, (valuation F) (x i) ≤ 1}
  zero_mem' := fun i => by simp
  add_mem' := fun a b i => Valuation.map_add_le _ (a i) (b i)
  smul_mem' := fun c x hx i => by
    change (valuation F) ((c : F) * x i) ≤ 1
    rw [map_mul]; exact mul_le_one' c.2 (hx i)

lemma single_mem (j : Fin 4) : (Pi.single j 1 : V4 F) ∈ L4 F := fun i => by
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma L4_lattice : (L4 F).IsLattice F where
  fg := by
    have : L4 F = Submodule.span 𝒪[F] (Set.range fun j : Fin 4 => (Pi.single j 1 : V4 F)) := by
      apply le_antisymm
      · intro x hx
        have : x = ∑ j, (⟨x j, hx j⟩ : 𝒪[F]) • (Pi.single j 1 : V4 F) := by
          funext i
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · change x i = x i * _; simp
          · intro j _ hj
            change x j * _ = 0; simp [Pi.single_eq_of_ne hj.symm]
          · simp
        rw [this]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact single_mem j
    rw [this]; exact Submodule.fg_span (Set.finite_range _)
  span_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun F (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply]
    exact Submodule.subset_span (single_mem j)

/-- the exchange of the two planes -/
def swap4 (F : Type) [Field F] : V4 F ≃ₗ[F] V4 F := LinearEquiv.funCongrLeft F F (Equiv.addRight 2)

omit [ValuativeRel F] in
lemma swap4_apply (x : V4 F) (i : Fin 4) : swap4 F x i = x (i + 2) := rfl

/-- one of the two triples -/
def Tri (x : V4 (ZMod 2)) : Prop := x = ![1, 1, 0, 0] ∨ x = ![1, 0, 1, 1] ∨ x = ![0, 1, 1, 1]

lemma tri_step : ∀ u x : V4 (ZMod 2), h u = 1 → Tri x → Tri (fun i => x i - bh u x * u i) := by
  unfold Tri h bh; decide

/-- an integral vector whose reduction is in the triple -/
def Inv (r : 𝒪[F] →+* ZMod 2) (x : V4 F) : Prop :=
  ∃ X : V4 𝒪[F], (∀ i, (X i : F) = x i) ∧ Tri fun i => r (X i)

lemma normalize (u : V4 F) (hu : u ≠ 0) :
    ∃ (U : V4 𝒪[F]) (k : Fin 4) (a : F), U k = 1 ∧ a ≠ 0 ∧ u = a • fun i => (U i : F) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => (valuation F) (u i)) Finset.univ_nonempty
  have hk0 : u k ≠ 0 := fun h0 => hu (funext fun i => by
    have := hk i (Finset.mem_univ i)
    rw [h0, map_zero] at this
    exact (map_eq_zero _).1 (le_antisymm this zero_le))
  refine ⟨fun i => ⟨u i / u k, ?_⟩, k, u k, Subtype.ext (div_self hk0), hk0, ?_⟩
  · change (valuation F) (u i / u k) ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ (hk i (Finset.mem_univ i)) zero_le
  · funext i; change u i = u k * (u i / u k); field_simp

omit [ValuativeRel F] in
lemma symmetry_smul (Q : QuadraticForm F V) (u : V) {a : F} (ha : a ≠ 0) (hu : Q u ≠ 0) :
    symmetry Q (a • u) = symmetry Q u := by
  funext x
  rw [symmetry, symmetry, pl_smul, q_smul, smul_smul]
  congr 2; field_simp

lemma inv_step (r : 𝒪[F] →+* ZMod 2) {u : V4 F} (hu : H F u ≠ 0)
    (hp : Preserves (L4 F) (symmetry (H F) u)) {x : V4 F} (hx : Inv r x) :
    Inv r (symmetry (H F) u x) := by
  obtain ⟨U, k, a, hk, ha, he⟩ := normalize u (by rintro rfl; simp at hu)
  set U' : V4 F := fun i => (U i : F) with hU'
  have hq : H F U' ≠ 0 := fun h0 => hu (by rw [he, q_smul, h0, mul_zero])
  rw [he, symmetry_smul _ _ ha hq] at hp ⊢
  -- the coefficients are integral
  have hc : ∀ y ∈ L4 F, (valuation F) (bh U' y / h U') ≤ 1 := fun y hy => by
    have h1 : symmetry (H F) U' y ∈ L4 F := by
      have : symmetry (H F) U' y ∈ (L4 F : Set (V4 F)) := by rw [← hp]; exact ⟨y, hy, rfl⟩
      exact this
    have h2 := (L4 F).sub_mem hy h1 k
    have h3 : (y - symmetry (H F) U' y) k = bh U' y / h U' := by
      rw [symmetry, H_polar, H_apply]
      simp [hU', hk]
    rwa [h3] at h2
  obtain ⟨j, hj⟩ := bh_dual U' k
  have h1 := hc _ (single_mem j)
  rw [hj, show U' k = 1 by simp [hU', hk]] at h1
  obtain ⟨X, hX, hT⟩ := hx
  have hxL : x ∈ L4 F := fun i => by rw [← hX i]; exact (X i).2
  let A : 𝒪[F] := ⟨1 / h U', h1⟩
  have hhU : ((h U : 𝒪[F]) : F) = h U' := by simp [h, hU']
  have hA : A * h U = 1 := Subtype.ext (by
    change (1 / h U') * ((h U : 𝒪[F]) : F) = 1
    rw [hhU]; exact one_div_mul_cancel hq)
  have hrr : r A = 1 ∧ h (fun i => r (U i)) = 1 := by
    have e : r A * h (fun i => r (U i)) = 1 := by
      have := congrArg r hA
      simpa [h] using this
    revert e
    generalize r A = p
    generalize h (fun i => r (U i)) = q
    revert p q; decide
  refine ⟨fun i => X i - A * bh U X * U i, fun i => ?_, ?_⟩
  · rw [symmetry, H_polar, H_apply]
    have : ((bh U X : 𝒪[F]) : F) = bh U' x := by simp [bh, hU', hX]
    change (X i : F) - (1 / h U') * ((bh U X : 𝒪[F]) : F) * (U i : F) = x i - bh U' x / h U' * U' i
    rw [this, hX]; ring
  · have := tri_step _ _ hrr.2 hT
    convert this using 2 with i
    simp [bh, hrr.1]

lemma negative (r : 𝒪[F] →+* ZMod 2) (l : List (V4 F)) :
    ¬ IsProductOfSymmetries (H F) (L4 F) l (swap4 F) := by
  rintro ⟨hl, hs⟩
  have key : ∀ (l : List (V4 F)),
      (∀ u ∈ l, H F u ≠ 0 ∧ Preserves (L4 F) (symmetry (H F) u)) →
      ∀ x, Inv r x → Inv r (l.foldr (symmetry (H F)) x) := by
    intro l
    induction l with
    | nil => exact fun _ x hx => hx
    | cons u l ih =>
      intro hl x hx
      have := hl u List.mem_cons_self
      exact inv_step r this.1 this.2 (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) x hx)
  have h0 : Inv r (fun i => ((![1, 1, 0, 0] : V4 𝒪[F]) i : F)) :=
    ⟨_, fun _ => rfl, Or.inl (by funext i; fin_cases i <;> simp)⟩
  obtain ⟨X, hX, hT⟩ := key l hl _ h0
  have hX' : ∀ i, X i = (![1, 1, 0, 0] : V4 𝒪[F]) (i + 2) := fun i => Subtype.ext (by
    rw [hX i, ← hs, swap4_apply])
  have : (fun i => r (X i)) = ![0, 0, 1, 1] := by
    funext i; rw [hX' i]; fin_cases i <;> simp
  rw [this] at hT
  revert hT; unfold Tri; decide

omit [ValuativeRel F] in
lemma H_nondeg : ∀ x : V4 F, (∀ y, polar (H F) x y = 0) → x = 0 := fun x hx => by
  funext i
  obtain ⟨j, hj⟩ := bh_dual x i
  rw [← hj, ← H_polar, hx]; rfl

omit [ValuativeRel F] in
lemma swap4_iso (x : V4 F) : H F (swap4 F x) = H F x := by
  change x 2 * x 3 + x 0 * x 1 = x 0 * x 1 + x 2 * x 3
  ring

lemma swap4_pres : Preserves (L4 F) (swap4 F) := by
  have h2 : ∀ x : V4 F, swap4 F (swap4 F x) = x := fun x => by
    funext i
    rw [swap4_apply, swap4_apply]
    congr 1; revert i; decide
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact fun i => hx (i + 2)
  · intro x hx; exact ⟨_, fun i => hx (i + 2), h2 x⟩

lemma exists_red (hc : Nat.card 𝓀[F] = 2) : Nonempty (𝒪[F] →+* ZMod 2) := by
  have : Finite 𝓀[F] := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite 𝓀[F]
  exact ⟨((ZMod.ringEquivOfPrime 𝓀[F] Nat.prime_two
    (by rw [← Nat.card_eq_fintype_card, hc])).symm : 𝓀[F] →+* ZMod 2).comp
      (IsLocalRing.residue 𝒪[F])⟩

lemma exists_third (hc : Nat.card 𝓀[F] ≠ 2) : ∃ s : 𝓀[F], s ≠ 0 ∧ s ≠ 1 := by
  by_contra H
  push Not at H
  refine hc (Nat.card_eq_two_iff.2 ⟨0, 1, zero_ne_one, ?_⟩)
  ext s
  by_cases hs : s = 0
  · simp [hs]
  · simp [H s hs]
end val
end MO316555

open MO316555 ValuativeRel Module OMA.S_mo_316555_c2

theorem OMA.solution : type_of% @OMA.S_mo_316555_c2.main := by
  intro F _ _ _ _ _ h2
  have h2' : valuation F 2 < 1 := by
    refine lt_of_le_of_ne (2 : 𝒪[F]).2 fun h => h2 ?_
    exact (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.2 h
  refine ⟨fun V _ _ _ Q hN L _ => ⟨fun u hu hq => ⟨fun hp x hx => ?_, fun hi => ?_⟩, ?_⟩, ?_⟩
  · refine hu.2 _ ?_
    have h1 : symmetry Q u x ∈ L := by
      have : symmetry Q u x ∈ (L : Set V) := by rw [← hp]; exact ⟨x, hx, rfl⟩
      exact this
    have := L.sub_mem hx h1
    rwa [symmetry, sub_sub_cancel] at this
  · exact preserves_of hq fun x hx => L.sub_mem hx (smul_L L (hi x hx) hu.1)
  · rintro hk ⟨c, hc, hint, hdual⟩ σ ⟨hiso, hpres⟩
    have hp : ∀ x y, QuadraticMap.polar (c • Q) x y = c * QuadraticMap.polar Q x y := fun x y => by
      simp only [QuadraticMap.polar, _root_.smul_apply, smul_eq_mul]; ring
    obtain ⟨l, hl, hu, hs⟩ := positive (Q := c • Q) (L := L) (exists_third hk) h2'
      (fun x hx => hN x fun y => by
        have := hx y
        rw [hp] at this
        exact (mul_eq_zero.1 this).resolve_left hc)
      (fun x hx => hint x hx) (fun x hx => hdual x fun y hy => by
        have := hx y hy
        rwa [hp] at this) (σ : V →ₗ[F] V)
      ⟨fun x => by simp [hiso x], fun x hx => by
        have : σ x ∈ (L : Set V) := by rw [← hpres]; exact ⟨x, hx, rfl⟩
        exact this⟩
    have hf : symmetry (c • Q) = symmetry Q := funext fun u => symmetry_scale hc u
    refine ⟨l, hl, fun u hul => ?_, fun x => by rw [← hf]; exact hs x⟩
    have hq : Q u ≠ 0 := fun h0 => ne0 (hu u hul).2 (by simp [h0])
    refine ⟨hq, preserves_of hq fun x hx => ?_⟩
    rw [← hf]
    exact T_mem (Q := c • Q) (fun x hx => hint x hx) (hu u hul).1 (hu u hul).2 hx
  · intro hc
    obtain ⟨r⟩ := exists_red hc
    refine ⟨V4 F, inferInstance, inferInstance, H F, L4 F, by simp, H_nondeg, L4_lattice,
      ⟨1, one_ne_zero, fun x hx => ?_, fun x hx i => ?_⟩, swap4 F, ⟨swap4_iso, swap4_pres⟩,
      negative r⟩
    · rw [one_mul, H_apply]
      exact ((⟨x 0, hx 0⟩ : 𝒪[F]) * ⟨x 1, hx 1⟩ + (⟨x 2, hx 2⟩ : 𝒪[F]) * ⟨x 3, hx 3⟩).2
    · obtain ⟨j, hj⟩ := bh_dual x i
      have := hx _ (single_mem j)
      rw [one_mul, H_polar, hj] at this
      exact this
