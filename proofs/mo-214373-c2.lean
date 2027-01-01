import OMAStatements.S_mo_214373_c2

open OMA.S_mo_214373_c2
open scoped Pointwise

namespace NonAveragingProof

section Growth

variable {G : Type} [Group G] [DecidableEq G] {B : Finset G}

private lemma inside (H : Subgroup G) (h : ∀ g ∈ B, g ∈ H) :
    ∀ g ∈ expand B, g ∈ H := by
  have hd : ∀ g ∈ B / B, g ∈ H := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hg
    exact H.div_mem (h a ha) (h b hb)
  intro g hg
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
  exact H.mul_mem (H.mul_mem (hd a ha) (hd b hb)) (h y hy)

private lemma grows (h : 1 ∈ B) : B ⊆ expand B := by
  have h1 : (1 : G) ∈ B / B := Finset.Nonempty.one_mem_div ⟨1, h⟩
  intro x hx
  exact Finset.mem_mul.mpr ⟨_, Finset.mul_mem_mul h1 h1, x, hx, by simp⟩

private def IsGroupSet (B : Finset G) : Prop :=
  ∃ H : Subgroup G, ∀ g, g ∈ H ↔ g ∈ B

/-- 若 D D 中有 x 不在 D 内，B 和 xB 不交。否则 D 本身就是子群。 -/
private lemma double_or_group (h : 1 ∈ B) :
    IsGroupSet (expand B) ∨ 2 * B.card ≤ (expand B).card := by
  let D := B / B
  have h1 : (1 : G) ∈ D := Finset.Nonempty.one_mem_div ⟨1, h⟩
  by_cases hc : D * D ⊆ D
  · left
    let H : Subgroup G := {
      carrier := ↑D
      one_mem' := h1
      mul_mem' := fun ha hb => hc (Finset.mul_mem_mul ha hb)
      inv_mem' := by
        intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp (show x ∈ B / B from hx)
        change (a / b)⁻¹ ∈ B / B
        rw [inv_div]
        exact Finset.div_mem_div hb ha
    }
    have hB : ∀ g ∈ B, g ∈ H := fun g hg =>
      Finset.mem_div.mpr ⟨g, hg, 1, h, div_one g⟩
    refine ⟨H, fun g => ⟨fun hg => ?_, inside H hB g⟩⟩
    exact Finset.mem_mul.mpr ⟨_, Finset.mul_mem_mul (show g ∈ D from hg) h1,
      1, h, by simp⟩
  · right
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp hc
    let T := B.image (fun b => x * b)
    have hd : Disjoint B T := by
      apply Finset.disjoint_left.mpr
      intro y hy ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
      exact hn (Finset.mem_div.mpr ⟨_, hy, b, hb, mul_div_cancel_right x b⟩)
    have ht : T ⊆ expand B := by
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mul_mem_mul hx hb
    have he := Finset.card_le_card (Finset.union_subset (grows h) ht)
    have hcard : T.card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ heq => mul_left_cancel heq)
    rwa [Finset.card_union_of_disjoint hd, hcard, ← two_mul] at he

private lemma growth (h : 1 ∈ B) (r : ℕ) :
    B ⊆ expand^[r] B ∧
    (IsGroupSet (expand^[r] B) ∨ 2 ^ r * B.card ≤ (expand^[r] B).card) := by
  induction r with
  | zero => exact ⟨Finset.Subset.refl _, Or.inr (by simp)⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih.1 h
    refine ⟨Finset.Subset.trans ih.1 (grows h1), ?_⟩
    rcases ih.2 with ⟨H, hH⟩ | hcard
    · exact Or.inl ⟨H, fun g => ⟨fun hg => grows h1 ((hH g).mp hg),
        inside H (fun a => (hH a).mpr) g⟩⟩
    · rcases double_or_group h1 with hg | hd
      · exact Or.inl hg
      · right
        rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 hcard).trans hd

end Growth

variable {n : ℕ}

private lemma inj {G : Type} [Group G] {x : Fin n → G}
    (h : NonAveraging x) : Function.Injective x := by
  intro i j hij
  by_contra hn
  exact h i j j (by simp [hn]) (by rw [sq, hij])

/-- 固定一个序列项，所有平方和该项所在乘法表的一行至多交于一点。 -/
private lemma lower {G : Type} [Group G] [Fintype G] {x : Fin n → G}
    (h : NonAveraging x) : 2 * n - 1 ≤ Fintype.card G := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let a : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let S := Finset.univ.image (fun i => x i ^ 2)
  let T := Finset.univ.image (fun j => x a * x j)
  have hs : S.card = n := by
    have hi : Function.Injective (fun i => x i ^ 2) := by
      intro i j hij
      by_contra hn'
      exact h i j j (by simp [hn']) (by simpa only [sq] using hij)
    simp [S, Finset.card_image_of_injective _ hi]
  have ht : T.card = n := by
    have hi : Function.Injective (fun j => x a * x j) :=
      fun _ _ he => inj h (mul_left_cancel he)
    simp [T, Finset.card_image_of_injective _ hi]
  have hsub : S ∩ T ⊆ {x a ^ 2} := by
    intro y hy
    obtain ⟨hys, hyt⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hys
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hyt
    have hi : i = a := by
      by_contra hne
      exact h i a j (by simp [hne]) he.symm
    simp [hi]
  have hu := Finset.card_union_add_card_inter S T
  have hi := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hi
  have := Finset.card_le_univ (S ∪ T)
  omega

/-- 在正则作用中以单位元为观察点，作用域不足的部分由不动点补齐。 -/
private lemma compare_small {G : Type} [Group G] [Fintype G] {x : Fin n → G}
    (h : NonAveraging x) (hG : Fintype.card G ≤ degreeBound n) :
    minOrder n ≤ Fintype.card G := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := G) (β := Fin (degreeBound n)) (by simpa using hG)
  let ρ := (Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G)
  let p : Moves n := fun i => ρ (x i)
  have act (i : Fin n) (g : G) : p i (e g) = e (x i * g) :=
    Equiv.Perm.viaEmbedding_apply (MulAction.toPerm (x i)) e g
  have hp : passes p = true := by
    unfold passes
    apply decide_eq_true
    refine ⟨e 1, fun i j k he => ?_⟩
    rw [act, act, act, act, mul_one, mul_one] at he
    by_contra hn
    exact h i j k hn (by rw [sq]; exact e.injective he)
  have hi (r : ℕ) : ∀ g ∈ expand^[r] (insert 1 (Finset.univ.image p)), g ∈ ρ.range := by
    induction r with
    | zero =>
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hm
      · exact ρ.range.one_mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨x i, rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact inside ρ.range ih
  have hsub : products p ⊆ Finset.univ.image ρ := by
    intro g hg
    obtain ⟨a, ha⟩ := hi (Nat.log 2 (degreeBound n / max 1 n) + 1) g hg
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  calc
    minOrder n ≤ score p := Finset.inf'_le score (Finset.mem_univ p)
    _ = (products p).card := if_pos hp
    _ ≤ (Finset.univ.image ρ).card := Finset.card_le_card hsub
    _ ≤ Fintype.card G := Finset.card_image_le.trans (le_of_eq Finset.card_univ)

/-- 二元向量构造给出搜索上界，也处理空序列。 -/
private lemma upper (n : ℕ) : minOrder n ≤ degreeBound n := by
  let d := Nat.clog 2 n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin d → Fin 2) (by
      simpa [Fintype.card_fun, d] using Nat.le_pow_clog (by decide : 1 < 2) n)
  let G := Multiplicative (Fin d → ZMod 3)
  let x : Fin n → G := fun i => Multiplicative.ofAdd (fun t => ((e i t).val : ZMod 3))
  have hc : Fintype.card G = degreeBound n := by
    simp [G, ZMod.card, degreeBound, d]
  have digit : ∀ a b c : Fin 2, (a.val : ZMod 3) + a.val = (b.val : ZMod 3) + c.val →
      a = b ∧ b = c := by decide
  have h : NonAveraging x := by
    intro i j k hn he
    rw [sq] at he
    have he' (t : Fin d) := congrArg (fun g : G => g.toAdd t) he
    have heq (t : Fin d) := digit (e i t) (e j t) (e k t) (he' t)
    exact hn ⟨e.injective (funext fun t => (heq t).1),
      e.injective (funext fun t => (heq t).2)⟩
  exact (compare_small h hc.le).trans hc.le

private lemma minimal {G : Type} [Group G] [Fintype G] {x : Fin n → G}
    (h : NonAveraging x) : minOrder n ≤ Fintype.card G := by
  rcases le_total (Fintype.card G) (degreeBound n) with hs | hl
  · exact compare_small h hs
  · exact (upper n).trans hl

private lemma winner (p : Moves n) (hp : score p = minOrder n) :
    ∃ H : Subgroup (Equiv.Perm (Fin (degreeBound n))),
      (∀ g, g ∈ H ↔ g ∈ products p) ∧ Nat.card H = minOrder n ∧
      ∃ x : Fin n → H, (∀ i, (x i : Equiv.Perm _) = p i) ∧ NonAveraging x := by
  have hu := upper n
  have hpass : passes p = true := by
    by_contra hn
    rw [score, if_neg hn] at hp
    omega
  rw [score, if_pos hpass] at hp
  obtain ⟨a, ha⟩ := of_decide_eq_true hpass
  have hna : NonAveraging p := by
    intro i j k hn he
    rw [sq] at he
    exact hn (ha i j k (congrArg (fun f : Equiv.Perm (Fin (degreeBound n)) => f a) he))
  let B := insert 1 (Finset.univ.image p)
  have h1 : 1 ∈ B := Finset.mem_insert_self ..
  have hb : max 1 n ≤ B.card := by
    refine max_le (Finset.card_pos.mpr ⟨1, h1⟩) ?_
    have he : (Finset.univ.image p).card = n := by
      rw [Finset.card_image_of_injective _ (inj hna), Finset.card_univ, Fintype.card_fin]
    exact he.ge.trans (Finset.card_le_card (Finset.subset_insert _ _))
  let r := Nat.log 2 (degreeBound n / max 1 n) + 1
  have hl : degreeBound n < 2 ^ r * max 1 n :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < max 1 n)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  obtain ⟨hsub, hg⟩ := growth h1 r
  have hs : IsGroupSet (products p) := by
    refine hg.resolve_right (fun hd => ?_)
    have ht : degreeBound n < (products p).card :=
      hl.trans_le ((Nat.mul_le_mul_left _ hb).trans hd)
    exact ht.not_ge (hp.le.trans hu)
  obtain ⟨H, hH⟩ := hs
  have hc : Nat.card H = minOrder n := by
    let e : H ≃ ↥(products p) := Equiv.subtypeEquivRight hH
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hp]
  have hm (i : Fin n) : p i ∈ H :=
    (hH _).mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_univ i))))
  refine ⟨H, hH, hc, fun i => ⟨p i, hm i⟩, fun _ => rfl, ?_⟩
  intro i j k hn he
  exact hna i j k hn (congrArg H.subtype he)

end NonAveragingProof

open NonAveragingProof

theorem OMA.solution : type_of% @OMA.S_mo_214373_c2.main := by
  classical
  intro n
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score (n := n))
  obtain ⟨H, _, hc, x, _, hx⟩ := winner p hp.symm
  rw [Nat.card_eq_fintype_card] at hc
  refine ⟨⟨⟨H, inferInstance, inferInstance, x, hx, hc⟩, ?_⟩,
    (lower hx).trans hc.le, upper n, winner⟩
  rintro m ⟨G, gG, fG, y, hy, rfl⟩
  exact minimal hy
