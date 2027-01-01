import OMAStatements.S_mo_263200_c2
open OMA.S_mo_263200_c2 Finset

namespace Obstruction

private def flip (x : V 4) : V 4 :=
  (fun i => if i = 0 then x.2 i else x.1 i,
   fun i => if i = 0 then x.1 i else x.2 i)

private lemma twice (x : V 4) : flip (flip x) = x := by
  ext i <;> by_cases h : i = 0 <;> simp [flip, h]

private def T : Change 4 where
  toFun := flip
  invFun := flip
  left_inv := twice
  right_inv := twice
  map_add' := by
    intro x y
    ext i <;> by_cases h : i = 0 <;> simp [flip, h]
  map_smul' := by
    intro a x
    ext i <;> by_cases h : i = 0 <;> simp [flip, h]

private lemma symp : Symplectic T := by
  intro x y
  change pairing (flip x) (flip y) = _
  unfold pairing
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp only [flip, hi, if_true]
    exact add_comm _ _
  · simp [flip, hi]

private lemma stable (x : V 4) : arf (flip x) = arf x := by
  simp [arf, flip, Fin.sum_univ_succ, mul_comm]

private lemma pull (c x : V 4) : refinement (flip c) x = refinement c (T x) := by
  change _ = refinement c (flip x)
  unfold refinement
  rw [stable]
  apply congrArg (arf x + ·)
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp only [flip, hi, if_true]
    exact add_comm _ _
  · simp [flip, hi]

private def tailV (x : V 4) : V 3 :=
  (fun i => x.1 i.succ, fun i => x.2 i.succ)

private lemma count (b : ZMod 2) :
    #{c : Spin 4 b | flip c.val = c.val} = 64 := by
  have sq : ∀ a : ZMod 2, a * a = a := by decide
  have card : #(univ : Finset (V 3)) = 64 := by
    simp [V, ZMod.card]
  rw [← card]
  apply card_bij (fun c _ => tailV c.val)
  · simp
  · intro c hc d hd he
    have head : ∀ z : Spin 4 b, flip z.val = z.val →
        z.val.2 0 = z.val.1 0 ∧ z.val.1 0 + arf (tailV z.val) = b := by
      intro z hz
      have h : z.val.2 0 = z.val.1 0 := by
        simpa [flip] using congrArg (fun w : V 4 => w.1 0) hz
      refine ⟨h, ?_⟩
      have hz' := z.property
      unfold arf at hz'
      rw [Fin.sum_univ_succ, h, sq] at hz'
      exact hz'
    obtain ⟨hc0, hc1⟩ := head c (mem_filter.mp hc).2
    obtain ⟨hd0, hd1⟩ := head d (mem_filter.mp hd).2
    rw [he] at hc1
    have hh := add_right_cancel (hc1.trans hd1.symm)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      cases i using Fin.cases with
      | zero => exact hh
      | succ j => exact congrArg (fun w : V 3 => w.1 j) he
    · funext i
      cases i using Fin.cases with
      | zero => exact hc0.trans (hh.trans hd0.symm)
      | succ j => exact congrArg (fun w : V 3 => w.2 j) he
  · intro y _
    let a := b - arf y
    let z : V 4 := (Fin.cons a y.1, Fin.cons a y.2)
    have hz : arf z = b := by
      unfold arf
      rw [Fin.sum_univ_succ]
      simp [z, sq, a, arf]
    refine ⟨⟨z, hz⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change flip z = z
      ext i <;> by_cases h : i = 0 <;> simp [flip, h, z]
    · change tailV z = y
      ext i <;> simp [tailV, z]

private lemma impossible {n : ℕ} (hn : n = 16 ∨ n = 17)
    (p : Equiv.Perm (Fin n)) (hp : ∀ x, p (p x) = x)
    (E : Finset (Finset (Fin n))) (size : E.card = 64)
    (spec : ∀ s, s ∈ E ↔ s.card = 2 ∧ s.map p.toEmbedding = s) : False := by
  let F := univ.filter fun x => p x = x
  have deg (x : Fin n) :
      #{s ∈ E | x ∈ s} = if p x = x then F.card - 1 else 1 := by
    let D := if p x = x then F.erase x else {p x}
    have hD : D.card = if p x = x then F.card - 1 else 1 := by
      by_cases hx : p x = x
      · have h : x ∈ F := by simp [F, hx]
        simp [D, hx, card_erase_of_mem h]
      · simp [D, hx]
    rw [← hD, eq_comm]
    apply card_bij (fun y _ => ({x,y} : Finset (Fin n)))
    · intro y hy
      rw [mem_filter, spec]
      by_cases hx : p x = x
      · simp [D, hx, F] at hy
        exact ⟨⟨card_eq_two.mpr ⟨x,y,Ne.symm hy.1,rfl⟩,
          by simp [hx, hy.2]⟩, by simp⟩
      · simp [D, hx] at hy
        subst y
        exact ⟨⟨card_eq_two.mpr ⟨x,p x,Ne.symm hx,rfl⟩,
          by simp [hp, pair_comm]⟩, by simp⟩
    · intro y hy z hz h
      have hne (w) (hw : w ∈ D) : w ≠ x := by
        by_cases hx : p x = x
        · exact (mem_erase.mp (by simpa [D, hx] using hw : w ∈ F.erase x)).1
        · simp [D, hx] at hw
          exact hw ▸ hx
      have m : y ∈ ({x,z} : Finset (Fin n)) := h ▸ (by simp : y ∈ ({x,y} : Finset (Fin n)))
      simpa [hne y hy] using m
    · intro s hs
      rw [mem_filter, spec] at hs
      obtain ⟨⟨hc, hm⟩, hx⟩ := hs
      obtain ⟨y, hxy, rfl⟩ : ∃ y, x ≠ y ∧ s = {x,y} := by
        obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨v,huv,rfl⟩
        · exact ⟨u,huv.symm,pair_comm _ _⟩
      refine ⟨y, ?_, rfl⟩
      have m (w) (hw : w ∈ ({x,y} : Finset (Fin n))) : p w = x ∨ p w = y := by
        have h : p w ∈ ({x,y} : Finset (Fin n)) := by
          rw [← hm]
          exact mem_map.mpr ⟨w,hw,rfl⟩
        simpa using h
      by_cases h : p x = x
      · have hy := (m y (by simp)).resolve_left (fun e => hxy (p.injective (h.trans e.symm)))
        simp [D, h, F, hy, hxy.symm]
      · simpa [D, h] using ((m x (by simp)).resolve_left h).symm
  have total : (∑ x, if p x = x then F.card - 1 else 1) = 128 := by
    calc
      _ = ∑ x, ∑ s ∈ E, if x ∈ s then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro x _
        simp only [sum_boole, Nat.cast_id, deg]
      _ = ∑ _s ∈ E, (2 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s hs
        simpa [sum_boole, filter_mem_eq_inter] using ((spec s).mp hs).1
      _ = 128 := by simp [size]
  rw [← sum_filter_add_sum_filter_not univ (fun x => p x = x)] at total
  have a : ∑ x ∈ F, (if p x = x then F.card - 1 else 1) = F.card * (F.card - 1) := by
    calc
      _ = ∑ _x ∈ F, (F.card - 1) := sum_congr rfl fun x hx => if_pos (mem_filter.mp hx).2
      _ = _ := by simp
  have b : ∑ x ∈ univ.filter (fun x => ¬p x = x), (if p x = x then F.card - 1 else 1) =
      #{x | ¬p x = x} := by
    calc
      _ = ∑ _x ∈ univ.filter (fun x => ¬p x = x), (1 : ℕ) :=
        sum_congr rfl fun x hx => if_neg (mem_filter.mp hx).2
      _ = _ := by simp
  rw [a, b] at total
  have bound : F.card + #{x | ¬p x = x} = n := by
    simpa [F] using card_filter_add_card_filter_not (s := univ) (fun x => p x = x)
  have arith (k m : ℕ) (eq : k * (k - 1) + m = 128) (sum : k + m = n) : False := by
    by_cases hk : k ≤ 11
    · have h := Nat.mul_le_mul hk (show k - 1 ≤ 10 by omega)
      omega
    · have h := Nat.mul_le_mul (show 12 ≤ k by omega) (show 11 ≤ k - 1 by omega)
      omega
  exact arith F.card _ total bound

private lemma obstruct (b : ZMod 2) (n : ℕ) (hn : n = 16 ∨ n = 17) :
    ¬ Canonical 4 b n := by
  rintro ⟨e, act, hid, hcomp, he⟩
  have ht : T.trans T = LinearEquiv.refl _ _ := by
    apply LinearEquiv.ext
    exact twice
  have hp (i) : act T (act T i) = i := by
    rw [← hcomp T T symp symp, ht, hid]
  let A := univ.filter fun c : Spin 4 b => flip c.val = c.val
  let f := fun c : Spin 4 b => (e c).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have equiv (c : Spin 4 b) :
      (f c).map (act T).toEmbedding = f c ↔ flip c.val = c.val := by
    let d : Spin 4 b := ⟨flip c.val, (stable c.val).trans c.property⟩
    have hd : f d = (f c).map (act T).toEmbedding := he T symp c d (pull c.val)
    rw [← hd, inj.eq_iff, Subtype.ext_iff]
  apply impossible hn (act T) hp (A.image f)
  · rw [card_image_of_injective _ inj]
    exact count b
  · intro s
    rw [mem_image]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(e c).property, (equiv c).mpr (mem_filter.mp hc).2⟩
    · rintro ⟨hs,hm⟩
      obtain ⟨c,hc⟩ := e.surjective ⟨s,hs⟩
      have h : f c = s := congrArg Subtype.val hc
      exact ⟨c, mem_filter.mpr ⟨mem_univ _, (equiv c).mp (by rw [h]; exact hm)⟩, h⟩

end Obstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263200_c2.main) := by
  rintro (h | h)
  · exact Obstruction.obstruct 0 17 (Or.inr rfl) (h 4)
  · exact Obstruction.obstruct 1 16 (Or.inl rfl) (h 4)
