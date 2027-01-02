import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
Proof of `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`:
Third symmetric generator-in-kernel case (`p⁻¹ * q ∈ N` with non-`±1` conjugate point),
reduced to `main_p_in_N` via the bipartite re-indexing isomorphism `φ (false, u) = (false, u)`,
`φ (true, v) = (true, p v)` from `Haar(O; 1, p⁻¹ * q, p⁻¹)` to `Haar(O; 1, p, q)`.
-/

namespace LeafMH2R1H1

open SimpleGraph

private lemma cycleNext {m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ i = j + 1 ∨ j = i + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · left; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
    · right; exact (eq_add_of_sub_eq h).trans (add_comm _ _)
  · rintro (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private lemma cyclicOrder {V : Type} {X : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 1 < m)
    (v : Fin m → V) (inj : Function.Injective v)
    (edge : ∀ i, X.Adj (v i) (v (i + 1))) : cycleGraph m ⊑ X := by
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  intro i j h
  rcases (cycleNext hm i j).mp h with rfl | rfl
  · exact (edge j).symm
  · exact edge i

private lemma odd_order_sq_ne {O : Type} [Fintype O] {G : Subgroup (Equiv.Perm O)}
    (hodd : Odd (Nat.card G)) (g : G) (hfpf : ∀ y : O, g.1 y ≠ y) (y : O) :
    g.1 (g.1 y) ≠ y := by
  intro hsq
  have hdvd : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
  have hodd_ord : Odd (orderOf g) := Odd.of_dvd_nat hodd hdvd
  rcases hodd_ord with ⟨k, hk⟩
  have heven : ∀ m : ℕ, (g ^ (2 * m)).1 y = y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpow : g ^ (2 * (m + 1)) = g * (g * g ^ (2 * m)) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ', pow_succ']
      rw [hpow]
      change g.1 (g.1 ((g ^ (2 * m)).1 y)) = y
      rw [ih, hsq]
  have h1 : (g ^ orderOf g).1 y = y := by rw [pow_orderOf_eq_one]; rfl
  rw [hk, pow_succ'] at h1
  change g.1 ((g ^ (2 * k)).1 y) = y at h1
  rw [heven k] at h1
  exact hfpf y h1

private def tag16 (i : Fin 16) : Bool × Bool × Fin 3 × Fin 2 :=
  match i.val with
  | 0  => (false, false, 0, 0)
  | 1  => (true,  false, 0, 0)
  | 2  => (false, false, 1, 0)
  | 3  => (true,  false, 1, 0)
  | 4  => (false, false, 2, 0)
  | 5  => (true,  true,  2, 0)
  | 6  => (false, true,  2, 1)
  | 7  => (true,  true,  2, 1)
  | 8  => (false, false, 2, 1)
  | 9  => (true,  false, 1, 1)
  | 10 => (false, false, 1, 1)
  | 11 => (true,  false, 0, 1)
  | 12 => (false, false, 0, 1)
  | 13 => (true,  true,  0, 1)
  | 14 => (false, true,  0, 1)
  | 15 => (true,  true,  0, 0)
  | _  => (false, false, 0, 0)

private lemma tag16_inj : Function.Injective tag16 := by decide

set_option maxHeartbeats 1600000 in
private lemma main_p_in_N
    {O : Type} [Fintype O] [Nonempty O] (p q : Equiv.Perm O)
    (hnc : ¬ Commute p q)
    (hfpf : ∀ y, p y ≠ y ∧ q y ≠ y ∧ p y ≠ q y)
    (htrans : MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O)
    (hodd : Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))))
    (N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm O))))
    (hN : N.Normal)
    (hNcomm : ∀ a ∈ N, ∀ b ∈ N, Commute a b)
    (x₀ : O) (hstab : ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → g ∈ N)
    (hgp : (⟨p, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({p, q} : Set (Equiv.Perm O))) ∈ N)
    (x : O)
    (hx_ne_inv : q⁻¹ (p⁻¹ (q x)) ≠ p⁻¹ x)
    (hx_ne_pos : q⁻¹ (p⁻¹ (q x)) ≠ p x) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
  let G := Subgroup.closure ({p, q} : Set (Equiv.Perm O))
  let gp : G := ⟨p, Subgroup.subset_closure (by simp)⟩
  let gq : G := ⟨q, Subgroup.subset_closure (by simp)⟩
  let X : SimpleGraph (Bool × O) := SimpleGraph.fromRel (fun u v : Bool × O =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  have hadj_id : ∀ u : O, X.Adj (false, u) (true, u) := fun u =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
  have hadj_p : ∀ u : O, X.Adj (false, u) (true, p u) := fun u =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩⟩
  have hadj_q : ∀ u : O, X.Adj (false, u) (true, q u) := fun u =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩⟩
  have hgq_not : gq ∉ N := by
    intro hgq
    exact hnc (congrArg Subtype.val (hNcomm gp hgp gq hgq))
  have hcoset : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁.1 x ≠ n₂.1 (q x) := by
    intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨g, hg⟩ : ∃ g : G, g.1 x₀ = x := htrans.exists_smul_eq x₀ x
    have hfix : (g⁻¹ * (n₁⁻¹ * n₂ * gq) * g).1 x₀ = x₀ := by
      change g.1⁻¹ (n₁.1⁻¹ (n₂.1 (q (g.1 x₀)))) = x₀
      rw [hg, ← heq]
      change g.1⁻¹ (n₁.1.symm (n₁.1 x)) = x₀
      rw [n₁.1.symm_apply_apply, ← hg]
      exact g.1.symm_apply_apply x₀
    have hmem : g⁻¹ * (n₁⁻¹ * n₂ * gq) * g ∈ N := hstab _ hfix
    have hconj : n₁⁻¹ * n₂ * gq ∈ N := by
      have hc := hN.conj_mem _ hmem g
      simpa [mul_assoc] using hc
    have hgq_mem : gq ∈ N := by
      have h1 : n₂⁻¹ * n₁ * (n₁⁻¹ * n₂ * gq) ∈ N :=
        N.mul_mem (N.mul_mem (N.inv_mem hn₂) hn₁) hconj
      simpa [mul_assoc] using h1
    exact hgq_not hgq_mem
  let d₁ : G := gp⁻¹
  let d₂ : G := gq⁻¹ * gp⁻¹ * gq
  have hd1N : d₁ ∈ N := N.inv_mem hgp
  have hd2N : d₂ ∈ N := by
    have := hN.conj_mem gp⁻¹ hd1N gq⁻¹
    simpa [d₂, mul_assoc] using this
  have hcomm_p_d2 : ∀ y : O, p (d₂.1 y) = d₂.1 (p y) := fun y => by
    have hc : gp * d₂ = d₂ * gp := hNcomm gp hgp d₂ hd2N
    exact congrFun (congrArg Equiv.toFun (congrArg Subtype.val hc)) y
  have hd1_ne : ∀ y : O, p⁻¹ y ≠ y := fun y h =>
    (hfpf (p⁻¹ y)).1 (by change p (p.symm y) = p.symm y; rw [p.apply_symm_apply]; exact h.symm)
  have hd1_sq : ∀ y : O, p⁻¹ (p⁻¹ y) ≠ y := odd_order_sq_ne hodd d₁ hd1_ne
  have hd2_ne : ∀ y : O, d₂.1 y ≠ y := fun y h => by
    have : p⁻¹ (q y) = q y := by
      have hq := congrArg q h
      change q (q.symm (p⁻¹ (q y))) = q y at hq
      rwa [q.apply_symm_apply] at hq
    exact hd1_ne (q y) this
  have hqd2 : ∀ y : O, q (d₂.1 y) = p⁻¹ (q y) := fun y => by
    change q (q.symm (p⁻¹ (q y))) = p⁻¹ (q y)
    exact q.apply_symm_apply _
  -- Case A: d₂ x = p⁻¹ (p⁻¹ x) → explicit C_8
  by_cases hA : d₂.1 x = p⁻¹ (p⁻¹ x)
  · refine ⟨3, by decide, cyclicOrder (by decide : 1 < 8) ?_ ?_ ?_⟩
    · exact fun i => match i.val with
        | 0 => (false, x)
        | 1 => (true, q x)
        | 2 => (false, p⁻¹ (q x))
        | 3 => (true, p⁻¹ (q x))
        | 4 => (false, d₂.1 x)
        | 5 => (true, p⁻¹ x)
        | 6 => (false, p⁻¹ x)
        | 7 => (true, x)
        | _ => (false, x)
    · intro i j heq
      fin_cases i <;> fin_cases j <;> dsimp at heq
      all_goals try rfl
      all_goals try (exfalso; exact Bool.noConfusion (congrArg Prod.fst heq))
      all_goals have h2 := congrArg Prod.snd heq
      all_goals try (exfalso; exact hcoset 1 N.one_mem d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset 1 N.one_mem d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hcoset 1 N.one_mem 1 N.one_mem h2)
      all_goals try (exfalso; exact hcoset 1 N.one_mem 1 N.one_mem h2.symm)
      all_goals try (exfalso; exact hcoset d₁ hd1N 1 N.one_mem h2)
      all_goals try (exfalso; exact hcoset d₁ hd1N 1 N.one_mem h2.symm)
      all_goals try (exfalso; exact hcoset d₁ hd1N d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset d₁ hd1N d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hcoset d₂ hd2N 1 N.one_mem h2)
      all_goals try (exfalso; exact hcoset d₂ hd2N 1 N.one_mem h2.symm)
      all_goals try (exfalso; exact hcoset d₂ hd2N d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset d₂ hd2N d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hd1_ne _ h2)
      all_goals try (exfalso; exact hd1_ne _ h2.symm)
      all_goals try (exfalso; exact hd2_ne _ h2)
      all_goals try (exfalso; exact hd2_ne _ h2.symm)
      all_goals try (exfalso; exact hx_ne_inv h2)
      all_goals try (exfalso; exact hx_ne_inv h2.symm)
    · intro i
      fin_cases i <;> dsimp
      · exact hadj_q x
      · exact (by simpa [p.apply_symm_apply] using (hadj_p (p⁻¹ (q x))).symm)
      · exact hadj_id (p⁻¹ (q x))
      · exact (by simpa [hqd2 x] using (hadj_q (d₂.1 x)).symm)
      · rw [hA]; exact (by simpa [p.apply_symm_apply] using hadj_p (p⁻¹ (p⁻¹ x)))
      · exact (hadj_id (p⁻¹ x)).symm
      · exact (by simpa [p.apply_symm_apply] using hadj_p (p⁻¹ x))
      · exact (hadj_id x).symm
  -- Case B: d₂ x = p (p x) → explicit C_8
  by_cases hB : d₂.1 x = p (p x)
  · refine ⟨3, by decide, cyclicOrder (by decide : 1 < 8) ?_ ?_ ?_⟩
    · exact fun i => match i.val with
        | 0 => (false, x)
        | 1 => (true, q x)
        | 2 => (false, p⁻¹ (q x))
        | 3 => (true, p⁻¹ (q x))
        | 4 => (false, d₂.1 x)
        | 5 => (true, p (p x))
        | 6 => (false, p x)
        | 7 => (true, p x)
        | _ => (false, x)
    · intro i j heq
      fin_cases i <;> fin_cases j <;> dsimp at heq
      all_goals try rfl
      all_goals try (exfalso; exact Bool.noConfusion (congrArg Prod.fst heq))
      all_goals have h2 := congrArg Prod.snd heq
      all_goals try (exfalso; exact hcoset 1 N.one_mem d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset 1 N.one_mem d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hcoset gp hgp 1 N.one_mem h2)
      all_goals try (exfalso; exact hcoset gp hgp 1 N.one_mem h2.symm)
      all_goals try (exfalso; exact hcoset gp hgp d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset gp hgp d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hcoset (gp * gp) (N.mul_mem hgp hgp) 1 N.one_mem h2)
      all_goals try (exfalso; exact hcoset (gp * gp) (N.mul_mem hgp hgp) 1 N.one_mem h2.symm)
      all_goals try (exfalso; exact hcoset (gp * gp) (N.mul_mem hgp hgp) d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset (gp * gp) (N.mul_mem hgp hgp) d₁ hd1N h2.symm)
      all_goals try (exfalso; exact hcoset d₂ hd2N d₁ hd1N h2)
      all_goals try (exfalso; exact hcoset d₂ hd2N d₁ hd1N h2.symm)
      all_goals try (exfalso; exact (hfpf _).1 h2)
      all_goals try (exfalso; exact (hfpf _).1 h2.symm)
      all_goals try (exfalso; exact hd1_ne _ h2)
      all_goals try (exfalso; exact hd1_ne _ h2.symm)
      all_goals try (exfalso; exact hd2_ne _ h2)
      all_goals try (exfalso; exact hd2_ne _ h2.symm)
      all_goals try (exfalso; exact hx_ne_pos h2)
      all_goals try (exfalso; exact hx_ne_pos h2.symm)
    · intro i
      fin_cases i <;> dsimp
      · exact hadj_q x
      · exact (by simpa [p.apply_symm_apply] using (hadj_p (p⁻¹ (q x))).symm)
      · exact hadj_id (p⁻¹ (q x))
      · exact (by simpa [hqd2 x] using (hadj_q (d₂.1 x)).symm)
      · rw [hB]; exact hadj_id (p (p x))
      · exact (hadj_p (p x)).symm
      · exact hadj_id (p x)
      · exact (hadj_p x).symm
  -- Case C: all 6 points pt a b = (d₁^a * d₂^b) x are distinct → explicit C_16
  let pt : Fin 3 → Fin 2 → O := fun a b => (d₁ ^ a.val * d₂ ^ b.val).1 x
  have hpt_same_b : ∀ (a₁ a₂ : Fin 3) (b : Fin 2), pt a₁ b = pt a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b heq
    have hy : (d₁ ^ a₁.val).1 ((d₂ ^ b.val).1 x) = (d₁ ^ a₂.val).1 ((d₂ ^ b.val).1 x) := heq
    set y := (d₂ ^ b.val).1 x
    fin_cases a₁ <;> fin_cases a₂
    · rfl
    · exact absurd hy.symm (hd1_ne y)
    · exact absurd hy.symm (hd1_sq y)
    · exact absurd hy (hd1_ne y)
    · rfl
    · exact absurd (p.symm.injective hy).symm (hd1_ne y)
    · exact absurd hy (hd1_sq y)
    · exact absurd (p.symm.injective hy) (hd1_ne y)
    · rfl
  have hpt_diff_b : ∀ (a₁ a₂ : Fin 3), pt a₁ 0 ≠ pt a₂ 1 := by
    intro a₁ a₂ heq
    change (d₁ ^ a₁.val).1 x = (d₁ ^ a₂.val).1 (d₂.1 x) at heq
    fin_cases a₁ <;> fin_cases a₂
    · exact hd2_ne x heq.symm
    · have h1 := congrArg p heq
      change p x = p (p.symm (d₂.1 x)) at h1
      rw [p.apply_symm_apply] at h1
      exact hx_ne_pos h1.symm
    · have h1 := congrArg (fun y => p (p y)) heq
      change p (p x) = p (p (p.symm (p.symm (d₂.1 x)))) at h1
      rw [p.apply_symm_apply, p.apply_symm_apply] at h1
      exact hB h1.symm
    · exact hx_ne_inv heq.symm
    · exact hd2_ne x (p.symm.injective heq).symm
    · have h1 := congrArg p (p.symm.injective heq)
      change p x = p (p.symm (d₂.1 x)) at h1
      rw [p.apply_symm_apply] at h1
      exact hx_ne_pos h1.symm
    · exact hA heq.symm
    · exact hx_ne_inv (p.symm.injective heq).symm
    · exact hd2_ne x (p.symm.injective (p.symm.injective heq)).symm
  have hpt_inj : ∀ a₁ a₂ b₁ b₂, pt a₁ b₁ = pt a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂ heq
    fin_cases b₁ <;> fin_cases b₂
    · exact ⟨hpt_same_b a₁ a₂ 0 heq, rfl⟩
    · exact absurd heq (hpt_diff_b a₁ a₂)
    · exact absurd heq.symm (hpt_diff_b a₂ a₁)
    · exact ⟨hpt_same_b a₁ a₂ 1 heq, rfl⟩
  have hpt_coset : ∀ a₁ b₁ a₂ b₂, pt a₁ b₁ ≠ q (pt a₂ b₂) := fun a₁ b₁ a₂ b₂ h => by
    have hm1 : d₁ ^ a₁.val * d₂ ^ b₁.val ∈ N := N.mul_mem (N.pow_mem hd1N _) (N.pow_mem hd2N _)
    have hm2 : gq * (d₁ ^ a₂.val * d₂ ^ b₂.val) * gq⁻¹ ∈ N :=
      hN.conj_mem _ (N.mul_mem (N.pow_mem hd1N _) (N.pow_mem hd2N _)) gq
    apply hcoset _ hm1 _ hm2
    simpa [pt, gq, mul_assoc] using h
  let v : Fin 16 → Bool × O := fun i =>
    let t := tag16 i
    (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)
  have hv_inj : Function.Injective v := by
    intro i j heq
    apply tag16_inj
    dsimp only [v] at heq
    have hside : (tag16 i).1 = (tag16 j).1 := congrArg (fun z : Bool × O => z.1) heq
    have hpt : (if (tag16 i).2.1 then q (pt (tag16 i).2.2.1 (tag16 i).2.2.2)
                else pt (tag16 i).2.2.1 (tag16 i).2.2.2) =
               (if (tag16 j).2.1 then q (pt (tag16 j).2.2.1 (tag16 j).2.2.2)
                else pt (tag16 j).2.2.1 (tag16 j).2.2.2) := congrArg (fun z : Bool × O => z.2) heq
    cases hci : (tag16 i).2.1 <;> cases hcj : (tag16 j).2.1 <;> simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte] at hpt
    · obtain ⟨ha, hb⟩ := hpt_inj _ _ _ _ hpt
      exact Prod.ext hside (Prod.ext (hci.trans hcj.symm) (Prod.ext ha hb))
    · exact absurd hpt (hpt_coset _ _ _ _)
    · exact absurd hpt.symm (hpt_coset _ _ _ _)
    · obtain ⟨ha, hb⟩ := hpt_inj _ _ _ _ (q.injective hpt)
      exact Prod.ext hside (Prod.ext (hci.trans hcj.symm) (Prod.ext ha hb))
  refine ⟨4, by decide, cyclicOrder (by decide : 1 < 16) v hv_inj ?_⟩
  intro i
  have hq_pt21 : q (pt 2 1) = p⁻¹ (q (pt 2 0)) := by
    change q ((d₁ ^ 2 * d₂).1 x) = p⁻¹ (q ((d₁ ^ 2).1 x))
    have hc : d₁ ^ 2 * d₂ = d₂ * d₁ ^ 2 := hNcomm (d₁ ^ 2) (N.pow_mem hd1N 2) d₂ hd2N
    rw [hc]
    exact hqd2 _
  have hq_pt01 : q (pt 0 1) = p⁻¹ (q (pt 0 0)) := by
    change q (d₂.1 x) = p⁻¹ (q x)
    exact hqd2 x
  have ht0 : tag16 0 = (false, false, 0, 0) := by decide
  have hv0 : v 0 = (false, pt 0 0) := by
    change (let t := tag16 0; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht0]
    rfl
  have ht1 : tag16 1 = (true,  false, 0, 0) := by decide
  have hv1 : v 1 = (true, pt 0 0) := by
    change (let t := tag16 1; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht1]
    rfl
  have ht2 : tag16 2 = (false, false, 1, 0) := by decide
  have hv2 : v 2 = (false, pt 1 0) := by
    change (let t := tag16 2; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht2]
    rfl
  have ht3 : tag16 3 = (true,  false, 1, 0) := by decide
  have hv3 : v 3 = (true, pt 1 0) := by
    change (let t := tag16 3; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht3]
    rfl
  have ht4 : tag16 4 = (false, false, 2, 0) := by decide
  have hv4 : v 4 = (false, pt 2 0) := by
    change (let t := tag16 4; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht4]
    rfl
  have ht5 : tag16 5 = (true,  true,  2, 0) := by decide
  have hv5 : v 5 = (true, q (pt 2 0)) := by
    change (let t := tag16 5; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht5]
    rfl
  have ht6 : tag16 6 = (false, true,  2, 1) := by decide
  have hv6 : v 6 = (false, q (pt 2 1)) := by
    change (let t := tag16 6; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht6]
    rfl
  have ht7 : tag16 7 = (true,  true,  2, 1) := by decide
  have hv7 : v 7 = (true, q (pt 2 1)) := by
    change (let t := tag16 7; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht7]
    rfl
  have ht8 : tag16 8 = (false, false, 2, 1) := by decide
  have hv8 : v 8 = (false, pt 2 1) := by
    change (let t := tag16 8; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht8]
    rfl
  have ht9 : tag16 9 = (true,  false, 1, 1) := by decide
  have hv9 : v 9 = (true, pt 1 1) := by
    change (let t := tag16 9; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht9]
    rfl
  have ht10 : tag16 10 = (false, false, 1, 1) := by decide
  have hv10 : v 10 = (false, pt 1 1) := by
    change (let t := tag16 10; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht10]
    rfl
  have ht11 : tag16 11 = (true,  false, 0, 1) := by decide
  have hv11 : v 11 = (true, pt 0 1) := by
    change (let t := tag16 11; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht11]
    rfl
  have ht12 : tag16 12 = (false, false, 0, 1) := by decide
  have hv12 : v 12 = (false, pt 0 1) := by
    change (let t := tag16 12; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht12]
    rfl
  have ht13 : tag16 13 = (true,  true,  0, 1) := by decide
  have hv13 : v 13 = (true, q (pt 0 1)) := by
    change (let t := tag16 13; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht13]
    rfl
  have ht14 : tag16 14 = (false, true,  0, 1) := by decide
  have hv14 : v 14 = (false, q (pt 0 1)) := by
    change (let t := tag16 14; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht14]
    rfl
  have ht15 : tag16 15 = (true,  true,  0, 0) := by decide
  have hv15 : v 15 = (true, q (pt 0 0)) := by
    change (let t := tag16 15; (t.1, if t.2.1 then q (pt t.2.2.1 t.2.2.2) else pt t.2.2.1 t.2.2.2)) = _
    rw [ht15]
    rfl

  have he0 : X.Adj (v 0) (v 1) := by
    rw [hv0, hv1]
    exact hadj_id (pt 0 0)
  have he1 : X.Adj (v 1) (v 2) := by
    have hp10 : p (pt 1 0) = pt 0 0 := by
      change p (p⁻¹ x) = x
      exact p.apply_symm_apply x
    rw [hv1, hv2, ← hp10]
    exact (hadj_p (pt 1 0)).symm
  have he2 : X.Adj (v 2) (v 3) := by
    rw [hv2, hv3]
    exact hadj_id (pt 1 0)
  have he3 : X.Adj (v 3) (v 4) := by
    have hp20 : p (pt 2 0) = pt 1 0 := by
      change p (p⁻¹ (p⁻¹ x)) = p⁻¹ x
      exact p.apply_symm_apply _
    rw [hv3, hv4, ← hp20]
    exact (hadj_p (pt 2 0)).symm
  have he4 : X.Adj (v 4) (v 5) := by
    rw [hv4, hv5]
    exact hadj_q (pt 2 0)
  have he5 : X.Adj (v 5) (v 6) := by
    rw [hv5, hv6]
    rw [hq_pt21]; exact (by simpa [p.apply_symm_apply] using (hadj_p (p⁻¹ (q (pt 2 0)))).symm)
  have he6 : X.Adj (v 6) (v 7) := by
    rw [hv6, hv7]
    exact hadj_id (q (pt 2 1))
  have he7 : X.Adj (v 7) (v 8) := by
    rw [hv7, hv8]
    exact (hadj_q (pt 2 1)).symm
  have he8 : X.Adj (v 8) (v 9) := by
    rw [hv8, hv9]
    have hp21 : p (pt 2 1) = pt 1 1 := by
      change p (p⁻¹ (p⁻¹ (d₂.1 x))) = p⁻¹ (d₂.1 x)
      exact p.apply_symm_apply _
    simpa [hp21] using hadj_p (pt 2 1)
  have he9 : X.Adj (v 9) (v 10) := by
    rw [hv9, hv10]
    exact (hadj_id (pt 1 1)).symm
  have he10 : X.Adj (v 10) (v 11) := by
    rw [hv10, hv11]
    have hp11 : p (pt 1 1) = pt 0 1 := by
      change p (p⁻¹ (d₂.1 x)) = d₂.1 x
      exact p.apply_symm_apply _
    simpa [hp11] using hadj_p (pt 1 1)
  have he11 : X.Adj (v 11) (v 12) := by
    rw [hv11, hv12]
    exact (hadj_id (pt 0 1)).symm
  have he12 : X.Adj (v 12) (v 13) := by
    rw [hv12, hv13]
    exact hadj_q (pt 0 1)
  have he13 : X.Adj (v 13) (v 14) := by
    rw [hv13, hv14]
    exact (hadj_id (q (pt 0 1))).symm
  have he14 : X.Adj (v 14) (v 15) := by
    rw [hv14, hv15]
    rw [hq_pt01]; exact (by simpa [p.apply_symm_apply] using hadj_p (p⁻¹ (q (pt 0 0))))
  have he15 : X.Adj (v 15) (v 0) := by
    rw [hv15, hv0]
    exact (hadj_q (pt 0 0)).symm
  fin_cases i
  · exact he0
  · exact he1
  · exact he2
  · exact he3
  · exact he4
  · exact he5
  · exact he6
  · exact he7
  · exact he8
  · exact he9
  · exact he10
  · exact he11
  · exact he12
  · exact he13
  · exact he14
  · exact he15

end LeafMH2R1H1

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro O _ _ p q
  dsimp only
  intro hnc hfpf htrans hodd hN_ex
  rcases hN_ex with ⟨N, hN, hNcomm, ⟨x₀, hstab⟩, hgpq, x, hx1, hx2⟩
  let p' : Equiv.Perm O := p⁻¹ * q
  let q' : Equiv.Perm O := p⁻¹
  have hclos : Subgroup.closure ({p', q'} : Set (Equiv.Perm O)) =
      Subgroup.closure ({p, q} : Set (Equiv.Perm O)) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with hg | hg
      · have hp_eq : p = q'⁻¹ := by simp [q']
        rw [hg, hp_eq]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · have hq_eq : q = q'⁻¹ * p' := by simp [p', q']
        rw [hg, hq_eq]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
  let e : Subgroup.closure ({p', q'} : Set (Equiv.Perm O)) ≃*
      Subgroup.closure ({p, q} : Set (Equiv.Perm O)) :=
    MulEquiv.subgroupCongr hclos
  have hnc' : ¬ Commute p' q' := by
    intro hc
    apply hnc
    have h1 : p⁻¹ * (q * p⁻¹) = p⁻¹ * (p⁻¹ * q) := by
      have hc' : p' * q' = q' * p' := hc
      simpa only [p', q', mul_assoc] using hc'
    have h2 : q * p⁻¹ = p⁻¹ * q := mul_left_cancel h1
    change p * q = q * p
    calc p * q = p * (q * p⁻¹) * p := by simp [mul_assoc]
      _ = p * (p⁻¹ * q) * p := by rw [h2]
      _ = q * p := by simp [mul_assoc]
  have hfpf' : ∀ y, p' y ≠ y ∧ q' y ≠ y ∧ p' y ≠ q' y := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : q y = p y := by
        have := congrArg p h
        simpa [p', Equiv.Perm.mul_apply] using this
      exact (hfpf y).2.2 h1.symm
    · intro h
      have h1 : y = p y := by
        have := congrArg p h
        simpa [q'] using this
      exact (hfpf y).1 h1.symm
    · intro h
      have h1 : q y = y := by
        have := congrArg p h
        simpa [p', q', Equiv.Perm.mul_apply] using this
      exact (hfpf y).2.1 h1
  let N' : Subgroup (Subgroup.closure ({p', q'} : Set (Equiv.Perm O))) := N.comap e.toMonoidHom
  have hN' : N'.Normal := Subgroup.Normal.comap hN e.toMonoidHom
  have hN'comm : ∀ a ∈ N', ∀ b ∈ N', Commute a b := fun a ha b hb => by
    have hc := hNcomm (e a) ha (e b) hb
    apply e.injective
    rw [map_mul, map_mul]
    exact hc
  have hstab' : ∀ g : Subgroup.closure ({p', q'} : Set (Equiv.Perm O)), g.1 x₀ = x₀ → g ∈ N' :=
    fun g hg => hstab (e g) hg
  have hgp' : (⟨p', Subgroup.subset_closure (by simp)⟩ :
      Subgroup.closure ({p', q'} : Set (Equiv.Perm O))) ∈ N' := hgpq
  have htrans' : MulAction.IsPretransitive (Subgroup.closure ({p', q'} : Set (Equiv.Perm O))) O := by
    constructor; intro a b
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq a b
    exact ⟨e.symm g, hg⟩
  have hodd' : Odd (Nat.card (Subgroup.closure ({p', q'} : Set (Equiv.Perm O)))) := by
    rw [Nat.card_congr e.toEquiv]; exact hodd
  have hx1' : q'⁻¹ (p'⁻¹ (q' x)) ≠ p'⁻¹ x := by
    simpa [p', q', Equiv.Perm.mul_apply] using hx1
  have hx2' : q'⁻¹ (p'⁻¹ (q' x)) ≠ p' x := by
    simpa [p', q', Equiv.Perm.mul_apply] using hx2
  obtain ⟨k, hk, hcopy⟩ :=
    LeafMH2R1H1.main_p_in_N p' q' hnc' hfpf' htrans' hodd' N' hN' hN'comm x₀ hstab' hgp' x hx1' hx2'
  refine ⟨k, hk, ?_⟩
  let φ : Bool × O ≃ Bool × O :=
    { toFun := fun u => (u.1, if u.1 then p u.2 else u.2)
      invFun := fun u => (u.1, if u.1 then p⁻¹ u.2 else u.2)
      left_inv := fun ⟨b, u⟩ => by cases b <;> simp
      right_inv := fun ⟨b, u⟩ => by cases b <;> simp }
  have hmap : ∀ u v : Bool × O,
      (SimpleGraph.fromRel (fun a b : Bool × O =>
        a.1 = false ∧ b.1 = true ∧ (b.2 = a.2 ∨ b.2 = p' a.2 ∨ b.2 = q' a.2))).Adj u v →
      (SimpleGraph.fromRel (fun a b : Bool × O =>
        a.1 = false ∧ b.1 = true ∧ (b.2 = a.2 ∨ b.2 = p a.2 ∨ b.2 = q a.2))).Adj (φ u) (φ v) := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨fun h => huv.1 (φ.injective h), ?_⟩
    rcases huv.2 with ⟨hu, hv, hrel⟩ | ⟨hv, hu, hrel⟩
    · left
      refine ⟨by simp [φ, hu], by simp [φ, hv], ?_⟩
      simp only [φ, hu, hv, Bool.false_eq_true, ↓reduceIte]
      rcases hrel with h | h | h
      · right; left
        change (if v.1 = true then p v.2 else v.2) = p (if u.1 = true then p u.2 else u.2)
        rw [hv, hu]
        simpa using h
      · right; right
        change (if v.1 = true then p v.2 else v.2) = q (if u.1 = true then p u.2 else u.2)
        rw [hv, hu]
        simp only [Bool.false_eq_true, ↓reduceIte, if_true]
        simpa [p', Equiv.Perm.mul_apply] using congrArg p h
      · left
        change (if v.1 = true then p v.2 else v.2) = (if u.1 = true then p u.2 else u.2)
        rw [hv, hu]
        simp only [Bool.false_eq_true, ↓reduceIte, if_true]
        simpa [q'] using congrArg p h
    · right
      refine ⟨by simp [φ, hv], by simp [φ, hu], ?_⟩
      simp only [φ, hu, hv, Bool.false_eq_true, ↓reduceIte]
      rcases hrel with h | h | h
      · right; left
        change (if u.1 = true then p u.2 else u.2) = p (if v.1 = true then p v.2 else v.2)
        rw [hu, hv]
        simpa using h
      · right; right
        change (if u.1 = true then p u.2 else u.2) = q (if v.1 = true then p v.2 else v.2)
        rw [hu, hv]
        simp only [Bool.false_eq_true, ↓reduceIte, if_true]
        simpa [p', Equiv.Perm.mul_apply] using congrArg p h
      · left
        change (if u.1 = true then p u.2 else u.2) = (if v.1 = true then p v.2 else v.2)
        rw [hu, hv]
        simp only [Bool.false_eq_true, ↓reduceIte, if_true]
        simpa [q'] using congrArg p h
  rcases hcopy with ⟨f⟩
  exact ⟨⟨⟨fun i => φ (f i), fun {i j} hij => hmap _ _ (f.toHom.map_rel hij)⟩,
    φ.injective.comp f.injective⟩⟩
