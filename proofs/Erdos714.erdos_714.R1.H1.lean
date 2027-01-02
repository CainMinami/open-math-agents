import OMAReductions.R_Erdos714_erdos_714_R1
import Mathlib

namespace OMA.E714H1

open Matrix SimpleGraph Finset

variable {F : Type*} [Field F]

/-- The Gram matrix of the quadratic form: swap the first two coordinates. -/
def P : (Fin 3 → F) →ₗ[F] Fin 3 → F := LinearMap.funLeft F F (Equiv.swap 0 1)

def Q (v : Fin 3 → F) : F := v ⬝ᵥ P v

lemma P_P (v : Fin 3 → F) : P (P v) = v :=
  funext fun i => congrArg v (Equiv.swap_apply_self 0 1 i)

lemma P_symm (v w : Fin 3 → F) : v ⬝ᵥ P w = w ⬝ᵥ P v :=
  (dotProduct_comp_equiv_symm v w (Equiv.swap 0 1)).trans (dotProduct_comm _ _)

lemma P_ne {v : Fin 3 → F} (h : v ≠ 0) : P v ≠ 0 := fun h' => h (by rw [← P_P v, h', map_zero])

lemma P_cross (a b : Fin 3 → F) : P a ⨯₃ P b = -P (a ⨯₃ b) := by
  ext i
  fin_cases i <;> simp [P, LinearMap.funLeft_apply, cross_apply, Equiv.swap_apply_of_ne_of_ne]

lemma par (v w : Fin 3 → F) (hw : w ≠ 0) (h : v ⨯₃ w = 0) : ∃ s : F, s • w = v := by
  by_contra! hc
  exact crossProduct_ne_zero_iff_linearIndependent.2 (linearIndependent_fin2.2 ⟨hw, hc⟩) h

/-- No line contains three points of a sphere of nonsquare radius. -/
lemma noline (a : F) (ha : ¬ IsSquare a) (h2 : (2 : F) ≠ 0) (y e : Fin 3 → F) (he : e ≠ 0)
    (s t : F) (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t) (hy : Q y = a) (h1 : Q (y + s • e) = a)
    (h3 : Q (y + t • e) = a) : False := by
  have k : ∀ r : F, r ≠ 0 → Q (y + r • e) = a → 2 * (y ⬝ᵥ P e) + r * Q e = 0 := fun r hr h => by
    refine (mul_eq_zero.1 ?_).resolve_left hr
    rw [← hy] at h
    simp only [Q, map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, P_symm e y] at h ⊢
    linear_combination h
  have r1 := k s hs h1
  have hQ : Q e = 0 := (mul_eq_zero.1 (show (s - t) * Q e = 0 by
    linear_combination r1 - k t ht h3)).resolve_left (sub_ne_zero.2 hst)
  have hB : y ⬝ᵥ P e = 0 := (mul_eq_zero.1 (show 2 * (y ⬝ᵥ P e) = 0 by
    linear_combination r1 - s * hQ)).resolve_left h2
  obtain ⟨c, hc⟩ := par (y ⨯₃ e) (P e) (P_ne he) (by
    rw [← cross_anticomm, cross_cross_eq_smul_sub_smul', dotProduct_comm, ← Q, hQ, hB]; simp)
  have h := cross_cross_eq_smul_sub_smul' (P y) y e
  rw [← hc, map_smul, P_cross, ← hc, map_smul, P_P, dotProduct_comm (P y), P_symm e, hB, ← Q,
    hy] at h
  exact ha ⟨c, smul_left_injective F he (by simpa [smul_smul] using h.symm)⟩

lemma core (a : F) (h2 : (2 : F) ≠ 0) (ha : ¬ IsSquare a) (x w : Fin 3 → Fin 3 → F)
    (hx : x.Injective) (hw : w.Injective) (h : ∀ i j, Q (x i - w j) = a) : False := by
  have hu : x 1 - x 0 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have k : ∀ i j, Q (x i) - 2 * (w j ⬝ᵥ P (x i)) + Q (w j) = a := fun i j => by
    rw [← h i j]
    simp only [Q, map_sub, sub_dotProduct, dotProduct_sub, P_symm (x i) (w j)]
    ring
  have orth : ∀ i j, (w 0 - w j) ⬝ᵥ P (x i - x 0) = 0 := fun i j => by
    refine (mul_eq_zero.1 ?_).resolve_left h2
    simp only [map_sub, sub_dotProduct, dotProduct_sub]
    linear_combination k i j - k 0 j - k i 0 + k 0 0
  by_cases hc : (x 2 - x 0) ⨯₃ (x 1 - x 0) = 0
  · obtain ⟨l, hl⟩ := par _ _ hu hc
    refine noline a ha h2 (x 0 - w 0) _ hu 1 l one_ne_zero (fun h0 => ?_) (fun h0 => ?_) (h 0 0)
      (by rw [one_smul, sub_add_sub_cancel']; exact h 1 0)
      (by rw [hl, sub_add_sub_cancel']; exact h 2 0)
    · rw [h0, zero_smul, eq_comm, sub_eq_zero] at hl
      exact absurd (hx hl) (by decide)
    · rw [← h0, one_smul, sub_left_inj] at hl
      exact absurd (hx hl) (by decide)
  · have hn : P (x 2 - x 0) ⨯₃ P (x 1 - x 0) ≠ 0 := by
      rw [P_cross, neg_ne_zero]
      exact P_ne hc
    have pd : ∀ j ≠ 0, ∃ s : F, s ≠ 0 ∧ s • (P (x 2 - x 0) ⨯₃ P (x 1 - x 0)) = w 0 - w j := by
      intro j hj
      obtain ⟨s, hs⟩ := par (w 0 - w j) _ hn (by
        rw [cross_cross_eq_smul_sub_smul', orth, dotProduct_comm, orth]; simp)
      exact ⟨s, fun h0 => hj (hw (sub_eq_zero.1 (by rw [← hs, h0, zero_smul])).symm), hs⟩
    obtain ⟨s, s0, hs⟩ := pd 1 (by decide)
    obtain ⟨t, t0, ht⟩ := pd 2 (by decide)
    refine noline a ha h2 (x 0 - w 0) _ hn s t s0 t0 (fun h0 => ?_) (h 0 0)
      (by rw [hs, sub_add_sub_cancel]; exact h 0 1) (by rw [ht, sub_add_sub_cancel]; exact h 0 2)
    rw [h0, ht] at hs
    exact absurd (hw (sub_right_injective hs)) (by decide)

/-- The bipartite sphere graph over `ZMod p` is `K_{3,3}`-free with at least `p^4 (p - 1)` edges. -/
theorem graph_bound3 (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 * p ^ 3 ≤ n) :
    p ^ 4 * (p - 1) ≤ extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  let G : SimpleGraph (Bool × (Fin 3 → ZMod p)) :=
    { Adj := fun u v => u.1 ≠ v.1 ∧ Q (u.2 - v.2) = a
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [← neg_sub]; simpa only [Q, map_neg, neg_dotProduct_neg] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × (Fin 3 → ZMod p))
    (β := Fin n) (by simpa)
  have hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free (G.map f) := by
    rintro ⟨c⟩
    have hadj : ∀ i j, ∃ u v, G.Adj u v ∧ f u = c (.inl i) ∧ f v = c (.inr j) := fun i j =>
      (map_adj ..).1 (c.toHom.map_adj (by simp))
    choose u v hG hu hv using hadj
    have h : ∀ i j, G.Adj (u i 0) (v 0 j) := fun i j => by
      rw [f.injective ((hu i 0).trans (hu i j).symm), f.injective ((hv 0 j).trans (hv i j).symm)]
      exact hG i j
    refine core a h2 ha (fun i => (u i 0).2) (fun j => (v 0 j).2) (fun i i' e => ?_)
      (fun j j' e => ?_) fun i j => (h i j).2
    · have : u i 0 = u i' 0 := Prod.ext
        ((Bool.eq_not_of_ne (h i 0).1).trans (Bool.eq_not_of_ne (h i' 0).1).symm) e
      exact Sum.inl_injective (c.injective ((hu i 0).symm.trans ((congrArg f this).trans (hu i' 0))))
    · have : v 0 j = v 0 j' := Prod.ext
        ((Bool.eq_not_of_ne (h 0 j).1.symm).trans (Bool.eq_not_of_ne (h 0 j').1.symm).symm) e
      exact Sum.inr_injective (c.injective ((hv 0 j).symm.trans ((congrArg f this).trans (hv 0 j'))))
  have hE : p ^ 4 * (p - 1) ≤ #G.edgeFinset := by
    let z : ZMod p × ZMod p → Fin 3 → ZMod p := fun t => ![t.1, (a - t.2 ^ 2) / (2 * t.1), t.2]
    calc p ^ 4 * (p - 1)
        = #((univ : Finset (Fin 3 → ZMod p)) ×ˢ
            (univ.erase (0 : ZMod p) ×ˢ (univ : Finset (ZMod p)))) := by simp; ring
      _ ≤ _ := by
        refine card_le_card_of_injOn (fun t => s((false, t.1), (true, t.1 - z t.2))) ?_ ?_
        · rintro ⟨x, s, t⟩ h
          simp at h
          refine mem_edgeFinset.2 ⟨by simp, ?_⟩
          show Q (x - (x - z (s, t))) = a
          rw [sub_sub_cancel]
          simp [Q, P, LinearMap.funLeft_apply, dotProduct, Fin.sum_univ_three,
            Equiv.swap_apply_of_ne_of_ne, z]
          field_simp
          ring
        · rintro ⟨x, s, t⟩ _ ⟨x', s', t'⟩ _ h
          simp at h
          obtain ⟨rfl, h⟩ := h
          have h := sub_right_injective h
          rw [show s = s' from congr_fun h 0, show t = t' from congr_fun h 2]
  have := card_edgeFinset_le_extremalNumber hfree
  rw [card_edgeFinset_map, Fintype.card_fin] at this
  exact hE.trans this

end OMA.E714H1

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1.H1 := by
  refine ⟨1 / 4096, by norm_num, Filter.eventually_atTop.2 ⟨512, fun n hn => ?_⟩⟩
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht3 : t ^ 3 = n := by rw [ht, ← Real.rpow_mul_natCast n.cast_nonneg]; norm_num
  have ht8 : 8 ≤ t := le_of_pow_le_pow_left₀ three_ne_zero ht0
    (by rw [ht3]; norm_num; exact_mod_cast hn)
  rw [show (n : ℝ) ^ ((2 : ℝ) - 1 / 3) = t ^ 5 by
    rw [ht, ← Real.rpow_mul_natCast n.cast_nonneg]; norm_num]
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊t / 4⌋₊
    (Nat.floor_pos.2 (by linarith)).ne'
  have := Fact.mk hp
  have hm : 2 ≤ ⌊t / 4⌋₊ := Nat.le_floor (by push_cast; linarith)
  have htp := Nat.lt_of_floor_lt hmp
  have hpt : (p : ℝ) ≤ t / 2 := by
    have : (p : ℝ) ≤ 2 * ⌊t / 4⌋₊ := by exact_mod_cast hpm
    linarith [Nat.floor_le (show 0 ≤ t / 4 by positivity)]
  have hpn : 2 * p ^ 3 ≤ n := by
    have := pow_le_pow_left₀ p.cast_nonneg hpt 3
    exact_mod_cast (show (2 : ℝ) * p ^ 3 ≤ n by linarith [n.cast_nonneg (α := ℝ)])
  have hex := (Nat.cast_le (α := ℝ)).2 (OMA.E714H1.graph_bound3 p n (by omega) hpn)
  push_cast [hp.one_le] at hex
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have := pow_le_pow_left₀ ht0 (show t ≤ 4 * p by linarith) 5
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ p ^ 4 by positivity)]
