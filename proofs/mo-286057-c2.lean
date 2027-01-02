import OMAStatements.S_mo_286057_c2

/-!
受 Dev Singh (iis:2611.00536) 的交替环切割构造启发。
这里用沿交替路径移动切口的双射证明计数不变，避免对有色子图作容斥。
-/

section
open Equiv Finset SimpleGraph
open scoped Classical
namespace CutMatching

variable {X : Type} {r p : Perm X}

def blue (r p : Perm X) : Perm X := p * r * p⁻¹

lemma blue_inv (hr : Function.Involutive r) : Function.Involutive (blue r p) :=
  fun z => by simp [blue, hr _]

abbrev H (r : Perm X) := Subgroup.centralizer ({r} : Set (Perm X))

lemma acts (u : H r) (x : X) : r (u.1 x) = u.1 (r x) :=
  DFunLike.congr_fun (u.2 r rfl) x

variable [DecidableEq X]

lemma comm {a b c d : X} (h₁ : c ≠ a) (h₂ : c ≠ b) (h₃ : d ≠ a) (h₄ : d ≠ b) :
    Commute (swap a b) (swap c d) :=
  (mul_swap_eq_swap_mul _ _ _).trans
    (by rw [swap_apply_of_ne_of_ne h₁ h₂, swap_apply_of_ne_of_ne h₃ h₄])

lemma pair_swap {s : Perm X} (hs : Function.Involutive s) (a b : X)
    (h : Commute (swap a b) (swap (s a) (s b))) : swap a b * swap (s a) (s b) ∈ H s := by
  rintro t rfl
  rw [← mul_assoc, mul_swap_eq_swap_mul t a b, mul_assoc,
    mul_swap_eq_swap_mul t (t a) (t b), hs a, hs b, ← mul_assoc, ← h.eq]

lemma block (hr : Function.Involutive r) (q : Perm X) (z : X) (d : ℕ) (hd : 0 < d)
    (h : Function.IsPeriodicPt (blue r q * r) d z) :
    ∃ S : Finset X, S.card ≤ d * 2 ∧ (∀ i, (blue r q * r)^[i] z ∈ S) ∧
      ∀ w ∈ S, r w ∈ S ∧ blue r q w ∈ S := by
  let x i := (blue r q * r)^[i] z
  have step i : blue r q (r (x i)) = x (i+1) := by simp [x, Function.iterate_succ_apply']
  have per : Function.Periodic x d := fun i => by simp only [x, Function.iterate_add_apply, h.eq]
  let S := (range d).biUnion fun i => {x i, r (x i)}
  have m i : x i ∈ S ∧ r (x i) ∈ S := by
    rw [← per.map_mod_nat i]
    simp only [S, mem_biUnion, mem_range, mem_insert, mem_singleton]
    exact ⟨⟨_, Nat.mod_lt _ hd, .inl rfl⟩, _, Nat.mod_lt _ hd, .inr rfl⟩
  refine ⟨S, ?_, fun i => (m i).1, fun w hw => ?_⟩
  · exact (card_biUnion_le_card_mul _ _ 2 fun _ _ => card_le_two).trans_eq (by simp)
  obtain ⟨i, -, hw⟩ := mem_biUnion.mp hw
  rcases show w = x i ∨ w = r (x i) by simpa using hw with rfl | rfl
  · refine ⟨(m i).2, ?_⟩
    rw [← per i, show i + d = i + d - 1 + 1 by omega, ← step, blue_inv hr]
    exact (m _).2
  · exact ⟨(hr _).symm ▸ (m i).1, step i ▸ (m _).1⟩

variable [Fintype X]

def Small (r p : Perm X) : Prop :=
  ∀ x : X, ∃ S : Finset X, x ∈ S ∧ 10 * S.card ≤ 9 * Fintype.card X ∧
    ∀ z ∈ S, r z ∈ S ∧ blue r p z ∈ S

omit [DecidableEq X] in
lemma component_bound (G : SimpleGraph X) (hg : ∀ x y, G.Adj x y → r x = y) (h : Small r p)
    (u v : H r) (S : Finset X)
    (hs : ∀ a ∈ S, ∀ b ∈ S, (G ⊔ G.map (u.1 * p * v.1).toEmbedding).Reachable a b) :
    10 * S.card ≤ 9 * Fintype.card X := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  obtain ⟨C, hxC, hc, hC⟩ := h (u.1.symm x)
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn u.1.symm (fun y hy => ?_)
    u.1.symm.injective.injOn)) hc
  obtain ⟨w⟩ := hs x hx y hy
  clear hx hy
  induction w with
  | nil => exact hxC
  | cons e _ ih =>
    apply ih
    rcases e with e | ⟨-, y, z, e, rfl, rfl⟩
    · simpa [← hg _ _ e] using acts u⁻¹ _ ▸ (hC _ hxC).1
    · simpa [blue, ← hg _ _ e, ← acts v] using (hC _ hxC).2

variable {k : ℕ}

def score (a b : Fin k ↪ X) (q : Perm X) : ℕ :=
  if ∀ j, q (a j) = b j then 1 else 0

-- 对每个均匀抽到的 p 选择一次切割。选择与随后测试的元组无关。
lemma modify {d : ℕ} (hr : Function.Involutive r) (hf : ∀ z, r z ≠ z)
    (hc : Fintype.card X = 8*d) (hd : 0 < d) (p : Perm X) :
    ∃ q : Perm X, Small r q ∧ ∀ k < d, ∀ a b : Fin k ↪ X,
      ∑ y : H r × H r, score a b (y.1 * q * y.2) = ∑ y : H r × H r, score a b (y.1 * p * y.2) := by
  by_cases ok : Small r p
  · exact ⟨p, ok, fun _ _ _ _ => rfl⟩
  obtain ⟨z, hz⟩ := not_forall.mp ok
  -- x i 和 r (x i) 是沿交替路径经过的第 i 条红边。
  let x i := (blue r p * r)^[i] z
  have step i : blue r p (r (x i)) = x (i+1) := by simp [x, Function.iterate_succ_apply']
  have fr : Set.InjOn x (Set.Iio (2*d)) := by
    refine Function.iterate_injOn_Iio_minimalPeriod.mono (Set.Iio_subset_Iio ?_)
    by_contra h
    obtain ⟨S, hS, hm, hcl⟩ := block hr p z _
      (Function.minimalPeriod_pos_of_mem_periodicPts ((blue r p * r).injective.mem_periodicPts z))
      (Function.isPeriodicPt_minimalPeriod _ _)
    exact hz ⟨S, hm 0, by omega, hcl⟩
  have back i j (e : r (x i) = x (j+1)) : r (x (i+1)) = x j := by
    rw [← step i, e, ← step j, blue_inv hr, hr]
  have aux : ∀ m i, r (x i) ≠ x (i+m) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => exact fun i => hf _
    | one => exact fun i e => hf _ (p.eq_symm_apply.mpr ((step i).trans e.symm))
    | more m ih _ => exact fun i e => ih (i+1) (Nat.succ_add i m ▸ back _ _ e)
  have across i j : r (x i) ≠ x j := by
    intro e
    rcases le_total i j with h|h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exacts [aux _ _ e, aux m j (by rw [← e, hr])]
  have inj {i j : ℕ} (h : i ≠ j) (hi : i < 2*d := by omega) (hj : j < 2*d := by omega) :
      x i ≠ x j := fun e => h (fr hi hj e)
  -- 切口把前 d 条红边封成一个分量。该集合至少有 d 个、至多有 2d 个顶点，
  -- 因而它和补集的大小都不超过 8d 个顶点的 90%。
  let t := swap (x 0) (x d)
  let q := t * p
  have hq i (h : i < d) : (blue r q * r) (x i) = x ((i+1) % d) := by
    have : blue r q (r (x i)) = t (x (i+1)) := by
      rw [← step]
      simp only [blue, q, t, mul_inv_rev, swap_inv, Perm.mul_apply,
        swap_apply_of_ne_of_ne (across i 0) (across i d)]
    refine this.trans ?_
    rcases (show i+1 ≤ d by omega).eq_or_lt with e | e
    · rw [e, Nat.mod_self]; exact swap_apply_right ..
    · rw [Nat.mod_eq_of_lt e]
      exact swap_apply_of_ne_of_ne (inj (by omega)) (inj (by omega))
  have hx i : (blue r q * r)^[i] z = x (i % d) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hq _ (Nat.mod_lt _ hd), Nat.mod_add_mod]
  obtain ⟨S, hS, hm, hcl⟩ := block hr q z d hd ((hx d).trans (by rw [Nat.mod_self]; rfl))
  have lo : d ≤ S.card := by
    refine (card_range d).symm.trans_le (card_le_card_of_injOn x (fun i hi => ?_)
      (fr.mono fun i hi => ?_))
    · rw [← Nat.mod_eq_of_lt (mem_range.mp hi), ← hx]; exact hm i
    · simp at hi ⊢; omega
  refine ⟨q, fun w => ?_, fun k hk a b => ?_⟩
  · by_cases hw : w ∈ S
    · exact ⟨S, hw, by omega, hcl⟩
    refine ⟨Sᶜ, mem_compl.mpr hw, by rw [card_compl]; omega, fun y hy => ?_⟩
    simp only [mem_compl] at hy ⊢
    exact ⟨fun h => hy (hr y ▸ (hcl _ h).1), fun h => hy (blue_inv hr y ▸ (hcl _ h).2)⟩
  -- 把切口沿交替路径从 0 移到 i。
  have slide : ∀ i < d, ∃ u v : H r, swap (x i) (x (d+i)) * p = u.1 * q * v.1 ∧
      ∀ j < d, Sym2.map u.1 s(x j, x (d+j)) = s(x j, x (d+j)) := by
    intro i hi
    induction i with
    | zero => exact ⟨1, 1, by simp [q, t]⟩
    | succ i ih =>
      obtain ⟨u, v, h, hu⟩ := ih (by omega)
      let A := swap (x i) (x (d+i))
      let B := swap (r (x i)) (r (x (d+i)))
      let E := swap (x (i+1)) (x (d+(i+1)))
      have hAB : Commute A B := comm (across _ _) (across _ _) (across _ _) (across _ _)
      have h₁ : A * B ∈ H r := pair_swap hr _ _ hAB
      have h₂ : B * E ∈ H (blue r p) := by
        have := pair_swap (blue_inv (p := p) hr) (r (x i)) (r (x (d+i)))
        simp only [step] at this
        exact this (comm (across _ _).symm (across _ _).symm (across _ _).symm (across _ _).symm)
      have h₃ : p⁻¹ * (B * E) * p ∈ H r := by
        rintro _ rfl
        simpa [blue, mul_assoc] using ((Commute.conj_iff p⁻¹).mpr (h₂ _ rfl)).eq
      have key : A * B * (A * p) * (p⁻¹ * (B * E) * p) = E * p := by
        rw [hAB.eq]; simp [A, B, mul_assoc]
      refine ⟨⟨_, h₁⟩ * u, v * ⟨_, h₃⟩, ?_, fun j hj => ?_⟩
      · rw [show A * p = _ from h] at key
        simpa [mul_assoc, E] using key.symm
      have fB m : B (x m) = x m := swap_apply_of_ne_of_ne (across _ _).symm (across _ _).symm
      have : Sym2.map (A * B) s(x j, x (d+j)) = s(x j, x (d+j)) := by
        simp only [Sym2.map_mk, Perm.mul_apply, fB, A]
        rcases eq_or_ne j i with rfl | ne
        · rw [swap_apply_left, swap_apply_right, Sym2.eq_swap]
        · rw [swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;> exact inj (by omega)
      rw [Subgroup.coe_mul, Perm.coe_mul, ← Sym2.map_map, hu j hj, this]
  choose! u v h using slide
  -- N w 是 w 下未被元组命中的位置。移动切口不改变 N。
  let N (w : H r) := {j | j < d ∧ ∀ l, b l ∉ Sym2.map w.1 s(x j, x (d+j))}
  have ex w : sInf (N w) ∈ N w := by
    refine Nat.sInf_mem ?_
    by_contra h0
    have h' (j : Fin d) : ∃ l m, m < 2*d ∧ m % d = j ∧ w.1 (x m) = b l := by
      obtain ⟨l, hl⟩ := not_forall_not.mp fun hh => h0 ⟨j, j.2, hh⟩
      rcases Sym2.mem_iff.mp hl with e | e
      · exact ⟨l, j, by omega, Nat.mod_eq_of_lt j.2, e.symm⟩
      · exact ⟨l, d+j, by omega, by simp [Nat.mod_eq_of_lt j.2], e.symm⟩
    choose l m hm hmod hl using h'
    have : Function.Injective l := fun i j e => Fin.val_injective (by
      rw [← hmod i, ← hmod j, fr (hm i) (hm j) (w.1.injective (by rw [hl, hl, e]))])
    exact hk.not_ge (by simpa using Fintype.card_le_of_injective l this)
  have hit w : sInf (N (w * u (sInf (N w)))) = sInf (N w) := by
    refine congrArg sInf (Set.ext fun j => and_congr_right fun hj => ?_)
    rw [Subgroup.coe_mul, Perm.coe_mul, ← Sym2.map_map, (h _ (ex w).1).2 j hj]
  have bij : Function.Injective fun y : H r × H r =>
      (y.1 * u (sInf (N y.1)), v (sInf (N y.1)) * y.2) := by
    intro y y' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have : sInf (N y.1) = sInf (N y'.1) := by rw [← hit, e1, hit]
    rw [this] at e1 e2
    exact Prod.ext (mul_right_cancel e1) (mul_left_cancel e2)
  refine (Fintype.sum_bijective _ bij.bijective_of_finite _ _ fun y => ?_).symm
  obtain ⟨hI, hN⟩ := ex y.1
  dsimp only
  generalize sInf (N y.1) = i at hI hN ⊢
  have fx l : swap (x i) (x (d+i)) (y.1.1.symm (b l)) = y.1.1.symm (b l) :=
    swap_apply_of_ne_of_ne (fun e => hN l (by simp [← e])) (fun e => hN l (by simp [← e]))
  rw [show ((y.1 * u i : H r) : Perm X) * q * (v i * y.2 : H r) =
    y.1 * (swap (x i) (x (d+i)) * p) * y.2 by simp [(h i hI).1, mul_assoc]]
  simp only [score, Perm.mul_apply, ← y.1.1.eq_symm_apply, swap_apply_eq_iff, fx]

end CutMatching

open CutMatching in
theorem OMA.solution : type_of% @OMA.S_mo_286057_c2.main := by
  intro K N
  let d := N + K + 1
  let X := Fin (4*d) × Bool
  have hr : Function.Involutive fun x : X => (x.1, !x.2) := fun x => by simp
  let r : Perm X := Function.Involutive.toPerm _ hr
  have hf : ∀ x, r x ≠ x := fun x e => Bool.not_ne_self _ (congrArg Prod.snd e)
  have hc : Fintype.card X = 8*d := by
    simp [X]
    omega
  let G : SimpleGraph X := {
    Adj := fun x y => r x = y
    symm := ⟨fun x y e => by rw [← e]; exact hr x⟩
    loopless := ⟨hf⟩ }
  choose f hsmall hcount using modify (r := r) (d := d) hr hf hc (by omega)
  let π (ω : Perm X × H r × H r) : Perm X := ω.2.1 * f ω.1 * ω.2.2
  refine ⟨X, Perm X × H r × H r, inferInstance, inferInstance, G, π,
    by omega, Fintype.card_pos, fun x => ⟨r x, rfl, fun y h => Eq.symm h⟩, fun k hk a b => ?_,
    fun ω S hs => component_bound G (fun _ _ => id) (hsmall ω.1) ω.2.1 ω.2.2 S hs⟩
  have key (c : Fin k ↪ X) : ∑ ω, score a c (π ω) = ∑ _y : H r × H r, ∑ q, score a b q := by
    obtain ⟨σ,hs⟩ := Perm.exists_extending_pair c b c.injective b.injective
    rw [Fintype.sum_prod_type, sum_congr rfl fun p _ => hcount p k (by omega) a c, sum_comm]
    exact sum_congr rfl fun y _ => Fintype.sum_equiv
      ((Equiv.mulLeft (σ * y.1)).trans (Equiv.mulRight y.2.1)) _ _ fun p => by
        simp [score, ← hs, mul_assoc]
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun ω => a.trans (π ω).toEmbedding)
    (t := univ) (by simp), sum_congr rfl fun c _ => show _ = #{ω | ∀ j, π ω (a j) = b j} by
      simp only [card_filter, DFunLike.ext_iff]; exact (key c).trans (key b).symm]
  simp
  left
  congr

end
