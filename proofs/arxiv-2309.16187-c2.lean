import OMAStatements.S_arxiv_2309_16187_c2

namespace OMA.P_arxiv_2309_16187_c2

open DihedralGroup OMA.S_arxiv_2309_16187_c2

variable {n : ℕ}

def jm (h : ZMod n) : (ZMod n → ℤ) →ₗ[ℤ] (DihedralGroup n → ℤ) where
  toFun u g := match g with
    | r i => u (i + h) - u (i - h)
    | sr i => -(u (-i + h) - u (-i - h))
  map_add' u v := by
    funext g; cases g <;> simp <;> ring
  map_smul' c u := by
    funext g; cases g <;> simp <;> ring

def pm [NeZero n] : (DihedralGroup n → ℤ) →ₗ[ℤ] (ZMod n → ℤ) × (ZMod 2 → ℤ) where
  toFun f := (fun x => f (r x) + f (sr (-x)),
    fun e => if e = 0 then -∑ i, f (r i) else -∑ i, f (sr i))
  map_add' u v := by
    ext e
    · simp; ring
    · by_cases h : e = 0 <;> simp [h, Finset.sum_add_distrib] <;> ring
  map_smul' c u := by
    ext e
    · simp; ring
    · by_cases h : e = 0 <;> simp [h, Finset.mul_sum]

theorem sA [NeZero n] (a : ZMod n) (F : ZMod n → ℤ) : ∑ x, F (a + x) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addLeft a) F
theorem sB [NeZero n] (a : ZMod n) (F : ZMod n → ℤ) : ∑ x, F (x - a) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.subRight a) F
theorem sC [NeZero n] (F : ZMod n → ℤ) : ∑ x, F (-x) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.neg (ZMod n)) F
theorem sD [NeZero n] (a : ZMod n) (F : ZMod n → ℤ) : ∑ x, F (x + a) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight a) F

theorem e01 (e : ZMod 2) : e = 0 ∨ e = 1 := by revert e; decide

theorem j_equiv (h : ZMod n) (g) (u : ZMod n → ℤ) : jm h (actPts g u) = actReg g (jm h u) := by
  funext x
  rcases g with i | i <;> rcases x with k | k <;>
    simp only [jm, actPts, actReg, onPts, LinearMap.coe_mk, AddHom.coe_mk, inv_r, inv_sr, r_mul_r,
      r_mul_sr, sr_mul_r, sr_mul_sr]
  · congr 2 <;> ring
  · congr 3 <;> ring
  · rw [neg_sub]; congr 2 <;> ring
  · rw [neg_sub]; congr 2 <;> ring

theorem p_equiv [NeZero n] (g) (f : DihedralGroup n → ℤ) :
    pm (actReg g f) = (actPts g (pm f).1, actEnds g (pm f).2) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases g with i | i
  · refine Prod.ext (funext fun x => ?_) (funext fun e => ?_)
    · simp only [pm, actPts, actReg, onPts, LinearMap.coe_mk, AddHom.coe_mk, inv_r, r_mul_r, r_mul_sr]
      congr 3 <;> ring
    · simp only [pm, actEnds, actReg, onEnds, LinearMap.coe_mk, AddHom.coe_mk, inv_r, r_mul_r, r_mul_sr]
      rw [sA (-i) (fun k => f (r k)),
        sB (-i) (fun k => f (sr k))]
  · refine Prod.ext (funext fun x => ?_) (funext fun e => ?_)
    · simp only [pm, actPts, actReg, onPts, LinearMap.coe_mk, AddHom.coe_mk, inv_sr, sr_mul_r, sr_mul_sr]
      rw [add_comm]
      congr 3 <;> ring
    · simp only [pm, actEnds, actReg, onEnds, LinearMap.coe_mk, AddHom.coe_mk, inv_sr, sr_mul_r, sr_mul_sr]
      rw [sA i (fun k => f (sr k)),
        sB i (fun k => f (r k))]
      rcases e01 e with rfl | rfl <;> simp [h10, h11]

theorem step_const [NeZero n] (u : ZMod n → ℤ) (h : ∀ k, u (k + 1) = u k) (x) : u x = u 0 := by
  have : ∀ m : ℕ, u (m : ZMod n) = u 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val x]; exact this _

theorem step_solve [NeZero n] (f : ZMod n → ℤ) (h : ∑ i, f i = 0) :
    ∃ u : ZMod n → ℤ, ∀ k, u (k + 1) = u k + f k := by
  have hs : ∑ t ∈ Finset.range n, f (t : ZMod n) = 0 := by
    rw [← h]
    refine Finset.sum_bij (fun t _ => (t : ZMod n)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have := congrArg ZMod.val hab
      rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 ha), ZMod.val_cast_of_lt (Finset.mem_range.1 hb)] at this
    · intro b _
      exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  refine ⟨fun k => ∑ t ∈ Finset.range k.val, f (t : ZMod n), fun k => ?_⟩
  have hk : ((k.val + 1 : ℕ) : ZMod n) = k + 1 := by simp
  have e1 : ∑ t ∈ Finset.range (k.val + 1), f (t : ZMod n)
      = ∑ t ∈ Finset.range k.val, f (t : ZMod n) + f k := by
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
  show ∑ t ∈ Finset.range (k + 1).val, f (t : ZMod n) = _
  rw [← e1]
  rcases Nat.lt_or_ge (k.val + 1) n with hl | hl
  · rw [← hk, ZMod.val_cast_of_lt hl]
  · have he : k.val + 1 = n := le_antisymm (ZMod.val_lt k) hl
    rw [he, hs, ← hk, he]; simp

theorem range_p [NeZero n] (v : ZMod n → ℤ) (w : ZMod 2 → ℤ) :
    (v, w) ∈ LinearMap.range (pm (n := n)) ↔ ∑ x, v x + (w 0 + w 1) = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · rintro ⟨f, hf⟩
    have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    simp only [pm, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    subst h1 h2
    simp only [if_true, if_neg h10, Finset.sum_add_distrib]
    rw [sC (fun k => f (sr k))]
    ring
  · intro h
    refine ⟨fun g => match g with
      | r i => v i + (if i = 0 then w 1 else 0)
      | sr i => if i = 0 then - w 1 else 0, ?_⟩
    refine Prod.ext (funext fun x => ?_) (funext fun e => ?_)
    · simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, neg_eq_zero]
      split_ifs <;> ring
    · simp only [pm, LinearMap.coe_mk, AddHom.coe_mk]
      rcases e01 e with rfl | rfl
      · simp [Finset.sum_add_distrib]; linarith
      · simp [h10]

end OMA.P_arxiv_2309_16187_c2

open DihedralGroup OMA.S_arxiv_2309_16187_c2 OMA.P_arxiv_2309_16187_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187_c2.main := by
  intro n _ hn
  obtain ⟨m, hm⟩ := hn
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i) (k | k) x <;> simp only [onPts, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring
  · intro x; exact ⟨r x, by simp [onPts]⟩
  · rintro (i | i)
    · show 0 + i = 0 ↔ r i = r 0 ∨ r i = sr 0
      rw [zero_add, r.injEq]; exact ⟨Or.inl, fun h => h.resolve_right (by rintro ⟨⟩)⟩
    · show -(0 + i) = 0 ↔ sr i = r 0 ∨ sr i = sr 0
      rw [zero_add, neg_eq_zero, sr.injEq]; exact ⟨Or.inr, fun h => h.resolve_left (by rintro ⟨⟩)⟩
  · rintro (i | i) (k | k) x <;> simp only [onEnds, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
    rw [add_assoc, h11, add_zero]
  · intro e
    rcases e01 e with rfl | rfl
    · exact ⟨r 0, rfl⟩
    · exact ⟨sr 0, rfl⟩
  · rintro (i | i) <;> simp [onEnds]
  · have hh : ((m + 1 : ℕ) : ZMod n) + ((m + 1 : ℕ) : ZMod n) = 1 := by
      have : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hm]; simp
      push_cast at this ⊢
      linear_combination this
    generalize ((m + 1 : ℕ) : ZMod n) = h at hh
    have hz : ∑ x : ZMod n, (1 : ℤ) = 2 * m + 1 := by
      simp [ZMod.card]; exact_mod_cast hm
    have hz0 : ((fun _ => 1, fun _ => -(m : ℤ)) : (ZMod n → ℤ) × (ZMod 2 → ℤ)) ≠ 0 := by
      intro h0
      have := congrFun (congrArg Prod.fst h0) 0
      simp at this
    have hc : IsCompl (LinearMap.range (pm (n := n)))
        (Submodule.span ℤ {((fun _ => 1, fun _ => -(m : ℤ)) : (ZMod n → ℤ) × (ZMod 2 → ℤ))}) := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx2
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
        have := (range_p _ _).1 hx
        change ∑ x : ZMod n, c * 1 + (c * -(m : ℤ) + c * -(m : ℤ)) = 0 at this
        rw [← Finset.mul_sum, hz] at this
        have hc0 : c = 0 := by linarith
        simp [hc0]
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨v, w⟩ -
        set c := ∑ x, v x + (w 0 + w 1) with hcdef
        refine Submodule.mem_sup.2 ⟨(v - fun _ => c, w + fun _ => c * m), ?_,
          c • (fun _ => 1, fun _ => -(m : ℤ)), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
        · rw [range_p]
          have : ∑ x : ZMod n, c = c * (2 * m + 1) := by rw [← hz, Finset.mul_sum]; simp
          simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, this]
          rw [hcdef]; ring
        · ext e <;> simp
    refine ⟨jm h, pm, (fun _ => 1, fun _ => -(m : ℤ)), j_equiv h, p_equiv, ?_, ?_, hz0, fun g => rfl, hc, ?_⟩
    · ext u
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hu
        refine ⟨u 0, ?_⟩
        funext x
        have hs : ∀ k, u (k + 1) = u k := by
          intro k
          have := congrFun hu (r (k + h))
          simp only [jm, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          rw [add_assoc, hh, add_sub_cancel_right] at this
          linarith
        simp [step_const u hs x]
      · rintro ⟨c, rfl⟩
        funext g
        rcases g with i | i <;> simp [jm]
    · ext f
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨u, rfl⟩
        have hsum : ∑ i, (u (i + h) - u (i - h)) = 0 := by
          rw [Finset.sum_sub_distrib, sD h u, sB h u,
            sub_self]
        refine Prod.ext (funext fun x => ?_) (funext fun e => ?_)
        · simp [pm, jm]
        · simp only [pm, jm, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_neg_distrib,
            sC (fun i => u (i + h) - u (i - h)), hsum]
          simp
      · intro hf
        have h1 : ∀ x, f (r x) + f (sr (-x)) = 0 := fun x => congrFun (congrArg Prod.fst hf) x
        have h2 : -∑ i, f (r i) = 0 := by
          have := congrFun (congrArg Prod.snd hf) 0
          exact this
        obtain ⟨u, hu⟩ := step_solve (fun k => f (r (k + h))) (by
          rw [sD h (fun k => f (r k))]; linarith)
        have h3 : ∀ i, u (i + h) - u (i - h) = f (r i) := by
          intro i
          have := hu (i - h)
          simp only [sub_add_cancel] at this
          have e : i - h + 1 = i + h := by rw [← hh]; ring
          rw [e] at this
          linarith
        refine ⟨u, ?_⟩
        funext g
        rcases g with i | i
        · exact h3 i
        · have := h1 (-i)
          rw [neg_neg] at this
          show -(u (-i + h) - u (-i - h)) = _
          rw [h3]; linarith
    · have e := (Submodule.prodEquivOfIsCompl _ _ hc).finrank_eq
      have e2 := (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ hz0).finrank_eq
      rw [Module.finrank_prod, ← e2, Module.finrank_self, Module.finrank_prod, Module.finrank_pi,
        Module.finrank_pi, ZMod.card, ZMod.card] at e
      omega
