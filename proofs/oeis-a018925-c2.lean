import OMAStatements.S_oeis_a018925_c2

namespace OMA.S_oeis_a018925_c2

open Module LinearMap.BilinForm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {U L : Submodule K V}

/-- 在 U 的正交补中选取一个向量，扩张后仍然全迷向。 -/
private theorem extend_iso (ha : B.IsAlt) (hu : U ≤ B.orthogonal U)
    {x : V} (hx : x ∈ B.orthogonal U) :
    U ⊔ Submodule.span K {x} ≤ B.orthogonal (U ⊔ Submodule.span K {x}) := by
  have h : U ⊔ Submodule.span K {x} ≤ B.orthogonal U :=
    sup_le hu ((Submodule.span_singleton_le_iff_mem ..).mpr hx)
  have hx' : x ∈ B.orthogonal (U ⊔ Submodule.span K {x}) := by
    have hk : U ⊔ Submodule.span K {x} ≤ (B x).ker := by
      refine sup_le (fun y hy => ha.eq_iff.mp (hx y hy)) ?_
      exact (Submodule.span_singleton_le_iff_mem ..).mpr (ha.self_eq_zero x)
    exact fun y hy => ha.eq_iff.mp (show B x y = 0 from hk hy)
  refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr hx')
  exact fun y hy z hz => ha.eq_iff.mp (h hz y hy)

private abbrev Over (B : LinearMap.BilinForm K V) (U : Submodule K V) :=
  {L : Submodule K V // Maximal (fun W => W ≤ B.orthogonal W) L ∧ U ≤ L}

private theorem maximal_dim [FiniteDimensional K V] {n : ℕ} (hd : finrank K V = 2 * n)
    (ha : B.IsAlt) (hb : B.Nondegenerate)
    (hl : Maximal (fun W => W ≤ B.orthogonal W) L) : finrank K L = n := by
  have he : B.orthogonal L = L := by
    refine le_antisymm ?_ hl.1
    intro x hx
    exact (Submodule.span_singleton_le_iff_mem x L).mp
      (le_sup_right.trans (hl.2 (extend_iso ha hl.1 hx) le_sup_left))
  have h := finrank_orthogonal hb L
  rw [he, hd] at h
  omega

private theorem diff_card [FiniteDimensional K V] [Finite V] (hq : Nat.card K = 4)
    (h : U ≤ L) :
    Nat.card ↥((L : Set V) \ (U : Set V)) = 4 ^ finrank K L - 4 ^ finrank K U := by
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff (show (U : Set V) ⊆ (L : Set V) from h)]
  change Nat.card L - Nat.card U = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L),
    Module.natCard_eq_pow_finrank (K := K) (V := U), hq]

private theorem sigma_card {α : Type} [Finite α] {β : α → Type} [∀ i, Finite (β i)]
    {m : ℕ} (h : ∀ i, Nat.card (β i) = m) :
    Nat.card (Sigma β) = Nat.card α * m := by
  let := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

/-- 将 (L, x) 换序为 (x, L)，此时 L 须包含 U 和 x 张成的空间。 -/
private def incidence (B : LinearMap.BilinForm K V) (U : Submodule K V) :
    (Σ L : Over B U, ↥((L.val : Set V) \ (U : Set V))) ≃
    (Σ x : ↥((B.orthogonal U : Set V) \ (U : Set V)),
      Over B (U ⊔ Submodule.span K {x.val})) where
  toFun p := by
    rcases p with ⟨⟨L, hl, hul⟩, ⟨x, hx, hxu⟩⟩
    exact ⟨⟨x, (orthogonal_le hul) (hl.1 hx), hxu⟩,
      L, hl, sup_le hul ((Submodule.span_singleton_le_iff_mem ..).mpr hx)⟩
  invFun p := by
    rcases p with ⟨⟨x, _, hxu⟩, ⟨L, hl, h⟩⟩
    exact ⟨⟨L, hl, le_sup_left.trans h⟩,
      x, (Submodule.span_singleton_le_iff_mem x L).mp (le_sup_right.trans h), hxu⟩
  left_inv := by rintro ⟨⟨L, hl, hul⟩, ⟨x, hx, hxu⟩⟩; rfl
  right_inv := by rintro ⟨⟨x, hx, hxu⟩, ⟨L, hl, h⟩⟩; rfl

private theorem factor_count {r d n : ℕ} (hr : r + d = n) :
    4 ^ (2 * n - r) - 4 ^ r = (4 ^ n - 4 ^ r) * (4 ^ d + 1) := by
  rw [show 2 * n - r = n + d by omega, pow_add, Nat.sub_mul, mul_add, mul_add,
    mul_one, mul_one, ← pow_add, ← pow_add, hr, add_comm (4 ^ n) (4 ^ r),
    Nat.add_sub_add_right]

/-- 对余下的维数 d 归纳，计算包含 U 的极大全迷向子空间个数。 -/
private theorem count_over [Finite K] [FiniteDimensional K V] (hq : Nat.card K = 4)
    {n : ℕ} (hd : finrank K V = 2 * n) (ha : B.IsAlt) (hb : B.Nondegenerate)
    (d : ℕ) (hu : U ≤ B.orthogonal U) (hr : finrank K U + d = n) :
    Nat.card (Over B U) = ∏ k ∈ Finset.Icc 1 d, (4 ^ k + 1) := by
  have : Finite V := Module.finite_of_finite K
  induction d generalizing U with
  | zero =>
    have he : U = B.orthogonal U := by
      apply Submodule.eq_of_le_of_finrank_le hu
      rw [finrank_orthogonal hb, hd]
      omega
    have hm : Maximal (fun W => W ≤ B.orthogonal W) U := by
      refine ⟨hu, fun W hw h => ?_⟩
      exact (hw.trans (orthogonal_le h)).trans he.ge
    rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), Finset.prod_empty,
      Nat.card_eq_one_iff_exists]
    exact ⟨⟨U, hm, le_rfl⟩, fun L => Subtype.ext (le_antisymm (hm.2 L.2.1.1 L.2.2) L.2.2)⟩
  | succ d ih =>
    have hpos : 0 < 4 ^ n - 4 ^ finrank K U :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 4) (by omega))
    apply Nat.mul_right_cancel hpos
    calc
      _ = Nat.card (Σ L : Over B U, ↥((L.val : Set V) \ (U : Set V))) := by
        symm
        apply sigma_card
        intro L
        rw [diff_card hq L.2.2, maximal_dim hd ha hb L.2.1]
      _ = Nat.card (Σ x : ↥((B.orthogonal U : Set V) \ (U : Set V)),
            Over B (U ⊔ Submodule.span K {x.val})) := Nat.card_congr (incidence B U)
      _ = Nat.card ↥((B.orthogonal U : Set V) \ (U : Set V)) *
            (∏ k ∈ Finset.Icc 1 d, (4 ^ k + 1)) := by
        apply sigma_card
        intro x
        apply ih (extend_iso ha hu x.2.1)
        rw [Submodule.finrank_sup_span_singleton (show x.val ∉ U from x.2.2)]
        omega
      _ = _ := by
        rw [diff_card hq hu, finrank_orthogonal hb, hd, factor_count hr,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1)]
        ac_rfl

end OMA.S_oeis_a018925_c2

open OMA.S_oeis_a018925_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a018925_c2.main := by
  intro n _ K _ _ hq V _ _ _ hd B ha hb
  simpa only [Over, bot_le, and_true, a] using
    count_over hq hd ha hb n (U := ⊥) bot_le (by simp)
