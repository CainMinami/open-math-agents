import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R2

-- Reduction Erdos1158.erdos_1158.R1.H3.R2.H1.R1 of step Erdos1158.erdos_1158.R1.H3.R2.H1
-- Credit: @kumagi

/-!
# A cyclic lift with sparse additive rectangles

A cell with label h contributes the matching a ↦ a+h on the two fibres.
A complete bipartite copy projects injectively to each base side. Its
projected rectangle has zero mixed differences. Before lifting we sample
the base cells and delete one cell from each surviving bad rectangle.
The sampling lemma is the finite first-moment alteration argument.
-/

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H1_R1

open Finset Filter
open scoped Classical

/-- Independent set estimate for uniform forbidden sets, proved below. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (F : Finset (Finset V)) (t d : ℕ), 0 < t → 0 < d →
    (∀ e ∈ F, e.card = t) → 2*d*F.card ≤ d^t * Fintype.card V →
    ∃ S : Finset V, Fintype.card V ≤ 2*d*S.card ∧ ∀ e ∈ F, ¬ e ⊆ S

/-- A defect bound on one square matrix. F need only list the distinct
sets of cells, regardless of row or column order. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (m s d : ℕ) (h : Fin m → Fin m → ZMod s)
      (F : Finset (Finset (Fin m × Fin m))),
      0 < s ∧ 0 < d ∧ 2*(m*s) ≤ n ∧
      (2 : ℝ)*d*(n : ℝ)^((2 : ℝ) - (r : ℝ)^(1 - (2 : ℝ)) - ε) ≤ (m : ℝ)*m*s ∧
      (∀ e ∈ F, e.card = r*r) ∧ 2*d*F.card ≤ d^(r*r)*(m*m) ∧
      ∀ x y : Fin r ↪ Fin m,
        (∀ i j u v, h (x i) (y u) + h (x j) (y v) =
          h (x i) (y v) + h (x j) (y u)) →
        (univ.image x ×ˢ univ.image y) ∈ F

/-- Count all colourings taking a fixed value throughout a set of cells. -/
lemma fixed_count {V : Type} [Fintype V] {d : ℕ} (z : Fin d) (e : Finset V) :
    (univ.filter (fun f : V → Fin d => ∀ i ∈ e, f i = z)).card * d^e.card =
      d^Fintype.card V := by
  classical
  let T := fun i : V => if i ∈ e then ({z} : Finset (Fin d)) else univ
  have h : univ.filter (fun f : V → Fin d => ∀ i ∈ e, f i = z) = Fintype.piFinset T := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun i => by by_cases hi : i ∈ e <;> simp [T, hi]
  rw [h, Fintype.card_piFinset]
  have hc (i : V) : (T i).card = if i ∈ e then 1 else d := by
    by_cases hi : i ∈ e <;> simp [T, hi]
  have hc' : univ.filter (fun i => i ∉ e) = univ \ e := by ext; simp
  simp_rw [hc]
  rw [prod_ite, prod_const_one, one_mul, prod_const, hc', ← pow_add,
    card_sdiff_add_card_eq_card (subset_univ e), card_univ]

lemma sample_sum {V I : Type} [Fintype V] {d : ℕ} (z : Fin d)
    (U : Finset I) (e : I → Finset V) (t : ℕ) (ht : ∀ i ∈ U, (e i).card = t) :
    (∑ f : V → Fin d, (U.filter fun i => ∀ a ∈ e i, f a = z).card) * d^t =
      U.card * d^Fintype.card V := by
  classical
  have expand (f : V → Fin d) : (U.filter fun i => ∀ a ∈ e i, f a = z).card =
      ∑ i ∈ U, if ∀ a ∈ e i, f a = z then 1 else 0 := by simp
  simp_rw [expand]
  rw [sum_comm, sum_mul]
  refine (sum_congr rfl fun i hi => ?_).trans
    (show ∑ _i ∈ U, d^Fintype.card V = U.card * d^Fintype.card V by simp)
  rw [sum_boole, Nat.cast_id, ← ht i hi]
  exact fixed_count z _

/-- Remove a single representative of each surviving forbidden set. -/
lemma prune {V : Type} (F : Finset (Finset V)) (B : Finset V)
    (h : ∀ e ∈ F, e.Nonempty) :
    ∃ S : Finset V, B.card ≤ S.card + (F.filter fun e => e ⊆ B).card ∧
      ∀ e ∈ F, ¬ e ⊆ S := by
  classical
  let G := F.filter fun e => e ⊆ B
  have hg (e : ↥G) : e.val.Nonempty := h _ (mem_filter.mp e.property).1
  choose c hc using hg
  let D := G.attach.image c
  have hD : D ⊆ B := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp e.property).2 (hc e)
  refine ⟨B \ D, ?_, ?_⟩
  · have size : D.card ≤ G.card := by simpa using (card_image_le (s := G.attach) (f := c))
    exact (card_sdiff_add_card_eq_card hD).symm.le.trans (Nat.add_le_add_left size _)
  · intro e he hs
    let i : ↥G := ⟨e, mem_filter.mpr ⟨he, hs.trans sdiff_subset⟩⟩
    exact (mem_sdiff.mp (hs (hc i))).2 (mem_image.mpr ⟨i, mem_attach _ _, rfl⟩)

theorem alteration : H1 := by
  classical
  intro V inst F t d ht hd hu hbudget
  let z : Fin d := ⟨0, hd⟩
  let B := fun f : V → Fin d => univ.filter fun a => f a = z
  let bad := fun f : V → Fin d => (F.filter fun e => e ⊆ B f).card
  let N := Fintype.card V
  have mass : (∑ f, (B f).card) * d = N * d^N := by
    simpa [B, N] using sample_sum z (univ : Finset V) (fun a => {a}) 1 (by simp)
  have loss : (∑ f, bad f) * d^t = F.card * d^N := by
    have sub (f : V → Fin d) (e : Finset V) :
        e ⊆ B f ↔ ∀ a ∈ e, f a = z := by simp [B, Finset.subset_iff]
    unfold bad
    simp_rw [sub]
    exact sample_sum z F id t hu
  have estimate : 2*d*(∑ f, bad f) ≤ N * d^N := by
    apply le_of_mul_le_mul_right _ (show 0 < d^t by positivity)
    calc
      _ = 2*d*F.card * d^N := by rw [mul_assoc (2*d), loss, ← mul_assoc (2*d)]
      _ ≤ d^t * N * d^N := Nat.mul_le_mul_right _ hbudget
      _ = _ := by ring
  have avg : ∃ f, N + 2*d*bad f ≤ 2*d*(B f).card := by
    by_contra! h
    have hn : (univ : Finset (V → Fin d)).Nonempty := ⟨fun _ => z, mem_univ _⟩
    have hlt := sum_lt_sum_of_nonempty hn (fun f _ => h f)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at hlt
    change 2*d*(∑ f, (B f).card) < d^N*N + 2*d*(∑ f, bad f) at hlt
    rw [mul_comm _ N] at hlt
    linarith
  obtain ⟨f, hf⟩ := avg
  obtain ⟨S, size, good⟩ := prune F (B f) (fun e he =>
    card_pos.mp ((hu e he).symm ▸ ht))
  change (B f).card ≤ S.card + bad f at size
  refine ⟨S, ?_, good⟩
  have h := hf.trans (Nat.mul_le_mul_left (2*d) size)
  rw [mul_add] at h
  exact Nat.le_of_add_le_add_right h

/-- In a lift by translations, two rows above the same base point
cannot share a neighbour. The resulting grid has zero mixed differences. -/
theorem project {m s r : ℕ} (hr : 0 < r) (h : Fin m → Fin m → ZMod s)
    (X Y : Fin r ↪ Fin m × ZMod s)
    (eq : ∀ i j, (Y j).2 = (X i).2 + h (X i).1 (Y j).1) :
    Function.Injective (fun i => (X i).1) ∧
    Function.Injective (fun j => (Y j).1) ∧
    ∀ i j u v, h (X i).1 (Y u).1 + h (X j).1 (Y v).1 =
      h (X i).1 (Y v).1 + h (X j).1 (Y u).1 := by
  let k : Fin r := ⟨0, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply X.injective
    refine Prod.ext hij ?_
    change (X i).1 = (X j).1 at hij
    have e := eq i k
    rw [hij, eq j k] at e
    exact (add_right_cancel e).symm
  · intro u v huv
    apply Y.injective
    refine Prod.ext huv ?_
    change (Y u).1 = (Y v).1 at huv
    rw [eq k u, eq k v, huv]
  · intro i j u v
    have sub (a b : Fin r) : h (X a).1 (Y b).1 = (Y b).2 - (X a).2 := by
      rw [eq a b, add_sub_cancel_left]
    rw [sub, sub, sub, sub]
    abel

set_option maxHeartbeats 800000 in
/-- Lift each retained cell to a full matching and count the edges exactly. -/
theorem lift_cells {m s r : ℕ} (hr : 0 < r) (hs : 0 < s)
    (h : Fin m → Fin m → ZMod s) (S : Finset (Fin m × Fin m))
    (clean : ∀ x y : Fin r ↪ Fin m,
      (∀ i j u v, h (x i) (y u) + h (x j) (y v) =
        h (x i) (y v) + h (x j) (y u)) →
      ¬ (univ.image x ×ˢ univ.image y) ⊆ S) :
    ∃ A : Finset (Fin 2 → Fin (m*s)), A.card = S.card * s ∧
      ∀ b : Fin 2 → (Fin r ↪ Fin (m*s)),
        ¬ ∀ a : Fin 2 → Fin r, (fun k ↦ b k (a k)) ∈ A := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let τ : (Fin m × ZMod s) ≃ Fin (m*s) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card])
  let edge := fun z : (Fin m × Fin m) × ZMod s =>
    ![τ (z.1.1, z.2), τ (z.1.2, z.2 + h z.1.1 z.1.2)]
  have hinj : Function.Injective edge := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ he
    have left : (i,a) = (k,b) := τ.injective (congrFun he 0)
    have right : (j,a + h i j) = (l,b + h k l) := τ.injective (congrFun he 1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj left
    rw [(Prod.mk.inj right).1]
  refine ⟨(S ×ˢ univ).image edge, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_product, card_univ, ZMod.card]
  intro b box
  let X := (b 0).trans τ.symm.toEmbedding
  let Y := (b 1).trans τ.symm.toEmbedding
  have pair (i j : Fin r) : ((X i).1, (Y j).1) ∈ S ∧
      (Y j).2 = (X i).2 + h (X i).1 (Y j).1 := by
    obtain ⟨⟨⟨u,v⟩,a⟩, hz, he⟩ := mem_image.mp (box ![i,j])
    have ex : X i = (u,a) := τ.symm_apply_eq.mpr (congrFun he 0).symm
    have ey : Y j = (v,a + h u v) := τ.symm_apply_eq.mpr (congrFun he 1).symm
    rw [ex, ey]
    exact ⟨(mem_product.mp hz).1, rfl⟩
  obtain ⟨hx, hy, mixed⟩ := project hr h X Y (fun i j => (pair i j).2)
  apply clean ⟨_, hx⟩ ⟨_, hy⟩ mixed
  rintro ⟨u,v⟩ huv
  obtain ⟨a,b'⟩ := mem_product.mp huv
  obtain ⟨i, _, hi⟩ := mem_image.mp a
  obtain ⟨j, _, hj⟩ := mem_image.mp b'
  change (X i).1 = u at hi
  change (Y j).1 = v at hj
  subst u v
  exact (pair i j).1

/-- Even with all labels zero this method gives the usual random deletion
scale. The inequality on d amounts to a loss of order m^(2/(r+1)).
This finite bound needs no matrix estimate. -/
theorem baseline (r m d : ℕ) (hr : 2 ≤ r) (hd : 0 < d) (h : 2*(m*m) ≤ d^(r+1)) :
    ∃ A : Finset (Fin 2 → Fin m), m*m ≤ 2*d*A.card ∧
      ∀ b : Fin 2 → (Fin r ↪ Fin m),
        ¬ ∀ a : Fin 2 → Fin r, (fun k ↦ b k (a k)) ∈ A := by
  classical
  let I := Fin r ↪ Fin m
  let cells := fun p : I × I => (univ.image p.1 ×ˢ univ.image p.2)
  let F := univ.image cells
  have hi : Fintype.card I ≤ m^r := by
    have hh := Fintype.card_le_of_injective (fun f : I => (f : Fin r → Fin m))
      (fun _ _ hfg => Function.Embedding.ext (congrFun hfg))
    simpa [Fintype.card_fun] using hh
  have size : F.card ≤ (m*m)^r := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, mul_pow]
    exact Nat.mul_le_mul hi hi
  have uniform (e : Finset (Fin m × Fin m)) (he : e ∈ F) : e.card = r*r := by
    obtain ⟨⟨x,y⟩, _, rfl⟩ := mem_image.mp he
    simp [cells, card_image_of_injective _ x.injective, card_image_of_injective _ y.injective]
  have budget : 2*d*F.card ≤ d^(r*r) * Fintype.card (Fin m × Fin m) := by
    have hp : 2 ≤ 2^(r-1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r-1)
    have hh : 2 * (m*m)^(r-1) ≤ d^((r+1)*(r-1)) := by
      rw [pow_mul]
      refine (Nat.mul_le_mul_right _ hp).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h _
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      2*d*F.card ≤ 2*d*(m*m)^r := Nat.mul_le_mul_left _ size
      _ = d * (2 * (m*m)^(r-1)) * (m*m) := by
        have heq : (m*m)^r = (m*m)^(r-1) * (m*m) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
        rw [heq]
        ring
      _ ≤ d * d^((r+1)*(r-1)) * (m*m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by
        have e : (r+1)*(r-1)+1 = r*r := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r)
          rw [Nat.add_sub_cancel_left]
          ring
        rw [mul_comm d, ← pow_succ, e]
  have pos : 0 < r := by omega
  obtain ⟨S, hS, good⟩ := alteration _ _ _ _ (Nat.mul_pos pos pos) hd uniform budget
  obtain ⟨A, hA, free⟩ := lift_cells pos (by decide : 0 < 1) (fun _ _ => 0) S
    (fun x y _ => good _ (mem_image.mpr ⟨(x,y), mem_univ _, rfl⟩))
  simp only [mul_one] at hA
  have out : ∃ B : Finset (Fin 2 → Fin (m*1)), m*m ≤ 2*d*B.card ∧
      ∀ b : Fin 2 → (Fin r ↪ Fin (m*1)),
        ¬ ∀ a : Fin 2 → Fin r, (fun k ↦ b k (a k)) ∈ B :=
    ⟨A, by simpa [hA] using hS, free⟩
  rw [Nat.mul_one] at out
  exact out

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1_H3_R2.H1 := by
  intro thin matrices r hr ε hε
  filter_upwards [matrices r hr ε hε] with n hn
  obtain ⟨m,s,d,h,F,hs,hd,hn',size,uniform,budget,cover⟩ := hn
  have pos : 0 < r := by omega
  have card : Fintype.card (Fin m × Fin m) = m*m := by simp
  obtain ⟨S, large, clean⟩ := thin (Fin m × Fin m) F (r*r) d
    (Nat.mul_pos pos pos) hd uniform (by rwa [card])
  obtain ⟨A, hA, free⟩ := lift_cells pos hs h S (fun x y mix => clean _ (cover x y mix))
  refine ⟨m*s, A, hn', free, ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2*d)
  refine size.trans ?_
  rw [hA]
  rw [card] at large
  have hnat : m*m*s ≤ 2*d*(S.card*s) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ large
  exact_mod_cast hnat

end OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H1_R1
