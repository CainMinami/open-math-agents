import OMAReductions.R_arxiv_2606_27961_R1

/-!
# Step H1 of the reduction arxiv-2606.27961.R1

Let `s` be a section of the reduction map and `D t x = s (x + t) - s x`. Summing `D t` along an
orbit of `x ↦ x + t` telescopes to `0`, so `D t` is never constant when `t ≠ 0`. Take independent
directions `u`, `v` in which `D` has two values. If `a, b` are the values of `D u`, the orbit sum
gives `N • b + M • a = 0` with `N + M = p` and `0 < N < p`, so `N` is a unit mod `p ^ 2` and `b`
lies in the span of `a`. Spans of lifts of independent directions are disjoint, hence `D u` is
invariant under translation by `v` and conversely, and the values of `D (i • u + j • v)` contain
all sums of a value of `D (i • u)` and one of `D (j • v)`, these sums being pairwise distinct.
Summing over the basis coordinates gives `(2p - 1)^2`.

The difference formula `reduce_sub` is the one already proved in the reduction file.
-/

namespace OMA.Helpers

open OMA.S_arxiv_2606_27961

theorem tsd_red (p : ℕ) [NeZero p] (s : Plane p → Plane (p ^ 2))
    (hs : Function.RightInverse s (reduce p)) (t x : Plane p) :
    reduce p (s (x + t) - s x) = t := by
  rw [OMA.R_arxiv_2606_27961_R1.reduce_sub, hs, hs, add_sub_cancel_left]

theorem tsd_tele (p : ℕ) (s : Plane p → Plane (p ^ 2)) (t x : Plane p) (n : ℕ) :
    ∑ k ∈ Finset.range n, (s (x + k • t + t) - s (x + k • t)) = s (x + n • t) - s x := by
  simpa only [succ_nsmul, ← add_assoc, zero_smul, add_zero] using
    Finset.sum_range_sub (fun k : ℕ => s (x + k • t)) n

theorem tsd_const (p : ℕ) [NeZero p] (s : Plane p → Plane (p ^ 2))
    (hs : Function.RightInverse s (reduce p)) (t : Plane p) (e : Plane (p ^ 2))
    (h : ∀ k ∈ Finset.range p, s (k • t + t) - s (k • t) = e) : t = 0 := by
  have h1 := tsd_tele p s t 0 p
  have hpt : p • t = 0 := by ext <;> simp
  simp only [zero_add] at h1
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, hpt, sub_self] at h1
  rw [← tsd_red p s hs t (0 • t), h 0 (Finset.mem_range.2 (NeZero.pos p))]
  have key : ∀ w : ZMod (p ^ 2), p • w = 0 → (w.val : ZMod p) = 0 := fun w hw => by
    rw [ZMod.natCast_eq_zero_iff, ← Nat.mul_dvd_mul_iff_left (NeZero.pos p), ← sq,
      ← ZMod.natCast_eq_zero_iff]
    simpa using hw
  exact Prod.ext (key _ (congrArg Prod.fst h1)) (key _ (congrArg Prod.snd h1))

theorem tsd_two (p : ℕ) [NeZero p] (s : Plane p → Plane (p ^ 2))
    (hs : Function.RightInverse s (reduce p)) (t : Plane p) (ht : t ≠ 0) :
    2 ≤ (Set.range (fun x : Plane p => s (x + t) - s x)).ncard := by
  by_contra hlt
  have h := (Set.ncard_le_one (Set.toFinite (Set.range fun x => s (x + t) - s x))).1 (by omega)
  exact ht (tsd_const p s hs t _ fun k _ => h _ ⟨_, rfl⟩ _ ⟨0, rfl⟩)

theorem tsd_par (p : ℕ) [NeZero p] (hp : p.Prime) (s : Plane p → Plane (p ^ 2))
    (hs : Function.RightInverse s (reduce p)) (u : Plane p) (hu0 : u ≠ 0)
    (hu : (Set.range (fun x : Plane p => s (x + u) - s x)).ncard = 2) :
    ∃ a, reduce p a = u ∧ ∀ x, s (x + u) - s x ∈ Submodule.span (ZMod (p ^ 2)) {a} := by
  obtain ⟨a, b, hab, hr⟩ := Set.ncard_eq_two.mp hu
  have mem : ∀ z, s (z + u) - s z = a ∨ s (z + u) - s z = b := fun z => hr.subset ⟨z, rfl⟩
  obtain ⟨x, hx⟩ : a ∈ Set.range (fun x : Plane p => s (x + u) - s x) := hr ▸ Or.inl rfl
  refine ⟨a, hx ▸ tsd_red p s hs u x, ?_⟩
  have h1 : ∑ k ∈ Finset.range p, (if s (k • u + u) - s (k • u) = b then b else a) = 0 := by
    have hpu : p • u = 0 := by ext <;> simp
    have h := tsd_tele p s u 0 p
    simp only [zero_add, hpu, sub_self] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases mem (k • u) with h | h <;> simp only [h, if_neg hab, if_true]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h1
  set S := (Finset.range p).filter (fun k : ℕ => s (k • u + u) - s (k • u) = b)
  have h0 : S.card ≠ 0 := fun h => hu0 <| tsd_const p s hs u a fun k hk =>
    (mem _).resolve_right (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) hk)
  have hp' : S.card ≠ p := fun h => hu0 <| tsd_const p s hs u b
    (Finset.card_filter_eq_iff.1 (h.trans (Finset.card_range p).symm))
  have hunit : IsUnit (S.card : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime _ _).2
    ((Nat.coprime_of_lt_prime h0 (lt_of_le_of_ne
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_range p)) hp') hp).symm.pow_right 2)
  have hb : b ∈ Submodule.span (ZMod (p ^ 2)) {a} := by
    rw [← Submodule.smul_mem_iff_of_isUnit _ hunit, Nat.cast_smul_eq_nsmul,
      eq_neg_of_add_eq_zero_left h1]
    exact neg_mem (nsmul_mem (Submodule.mem_span_singleton_self a) _)
  intro x
  rcases mem x with h | h <;> rw [h]
  exacts [Submodule.mem_span_singleton_self a, hb]

theorem tsd_sep (p : ℕ) [NeZero p] (hp : p.Prime) (U V : Plane (p ^ 2))
    (hind : (reduce p U).1 * (reduce p V).2 ≠ (reduce p U).2 * (reduce p V).1) :
    Disjoint (Submodule.span (ZMod (p ^ 2)) {U}) (Submodule.span (ZMod (p ^ 2)) {V}) := by
  have hd : IsUnit (U.1 * V.2 - U.2 * V.1) := by
    rw [← ZMod.natCast_zmod_val (U.1 * V.2 - U.2 * V.1), ZMod.isUnit_iff_coprime]
    refine (hp.coprime_iff_not_dvd.2 fun h => hind (sub_eq_zero.1 ?_)).symm.pow_right 2
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
      ← ZMod.castHom_apply (h := dvd_pow_self p two_ne_zero), map_sub, map_mul, map_mul] at h
    simpa [reduce] using h
  refine Submodule.disjoint_def.2 fun z h1 h2 => ?_
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨β, h⟩ := Submodule.mem_span_singleton.1 h2
  have h1 : β * V.1 = α * U.1 := congrArg Prod.fst h
  have h2 : β * V.2 = α * U.2 := congrArg Prod.snd h
  rw [hd.mul_left_eq_zero.1 (show α * (U.1 * V.2 - U.2 * V.1) = 0 by
    linear_combination V.1 * h2 - V.2 * h1), zero_smul]

theorem tsd_lift (p : ℕ) (s : Plane p → Plane (p ^ 2)) (u v : Plane p)
    (S T : Submodule (ZMod (p ^ 2)) (Plane (p ^ 2))) (h : Disjoint S T)
    (A : ∀ x, s (x + u) - s x ∈ S) (B : ∀ x, s (x + v) - s x ∈ T) (n : ℕ) :
    (∀ x, s (x + n • u) - s x ∈ S) ∧
      ∀ (j : ℕ) x, s (x + j • v + n • u) - s (x + j • v) = s (x + n • u) - s x := by
  have inv : Function.Periodic (fun x => s (x + u) - s x) v := fun x => by
    refine sub_eq_zero.1 (Submodule.disjoint_def.1 h _ (sub_mem (A _) (A _)) ?_)
    beta_reduce
    rw [sub_sub_sub_comm, add_right_comm]
    exact sub_mem (B _) (B _)
  simp only [← tsd_tele p s u]
  refine ⟨fun x => sum_mem fun k _ => A _, fun j x => Finset.sum_congr rfl fun k _ => ?_⟩
  rw [add_right_comm x]
  exact inv.nsmul j _

end OMA.Helpers

open OMA.Helpers OMA.S_arxiv_2606_27961 in
theorem OMA.solution : OMA.R_arxiv_2606_27961_R1.H1 := by
  intro p _ hp _ s hs c ⟨u, v, huv, hu, hv⟩
  have := Fact.mk hp
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  obtain ⟨a, ha, A⟩ := tsd_par p hp s hs u hu0 hu
  obtain ⟨b, hb, B⟩ := tsd_par p hp s hs v hv0 hv
  have hsep := tsd_sep p hp a b (by rwa [ha, hb])
  have Lu := tsd_lift p s u v _ _ hsep A B
  have Lv := tsd_lift p s v u _ _ hsep.symm B A
  have hn : ∀ (a : ZMod p) (t : Plane p), a.val • t = a • t := fun a t => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have he : Function.Bijective (fun q : ZMod p × ZMod p => q.1 • u + q.2 • v) := by
    refine Function.Injective.bijective_of_finite ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a * u.1 + b * v.1 = a' * u.1 + b' * v.1 := congrArg Prod.fst h
    have h2 : a * u.2 + b * v.2 = a' * u.2 + b' * v.2 := congrArg Prod.snd h
    have hD := sub_ne_zero.2 huv
    exact Prod.ext (mul_right_cancel₀ hD (by linear_combination v.2 * h1 - v.1 * h2))
      (mul_right_cancel₀ hD (by linear_combination u.1 * h2 - u.2 * h1))
  have hprod : ∀ i j : ℕ, c (i • u) * c (j • v) ≤ c (i • u + j • v) := by
    intro i j
    refine Set.ncard_prod.symm.trans_le
      (Set.ncard_le_ncard_of_injOn (fun q => q.1 + q.2) ?_ ?_)
    · rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, y, rfl⟩
      obtain ⟨⟨α, β⟩, h : α • u + β • v = y - x⟩ := he.2 (y - x)
      refine ⟨x + β.val • v, ?_⟩
      have e : x + β.val • v + α.val • u = y := by
        rw [hn, hn, add_right_comm, add_assoc, h, add_sub_cancel]
      show s (x + β.val • v + (i • u + j • v)) - s (x + β.val • v) =
        (s (x + i • u) - s x) + (s (y + j • v) - s y)
      rw [← (Lu i).2 β.val x, ← e, (Lv j).2 α.val, ← (Lu i).2 j (x + β.val • v),
        add_comm (i • u), ← add_assoc, sub_add_sub_cancel]
    · rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, y, rfl⟩ ⟨_, _⟩ ⟨⟨x', rfl⟩, y', rfl⟩ h
      have e : (s (x + i • u) - s x) - (s (x' + i • u) - s x') =
          (s (y' + j • v) - s y') - (s (y + j • v) - s y) :=
        sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))
      have h' := sub_eq_zero.1 (Submodule.disjoint_def.1 hsep _
        (sub_mem ((Lu i).1 x) ((Lu i).1 x')) (e ▸ sub_mem ((Lv j).1 y') ((Lv j).1 y)))
      dsimp only at h
      rw [h'] at h
      exact Prod.ext h' (add_left_cancel h)
  have hlow : ∀ t : Plane p, t ≠ 0 → ∀ α : ZMod p, (if α = 0 then 1 else 2) ≤ c (α • t) := by
    intro t ht α
    split_ifs with hα
    · exact (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
    · exact tsd_two p s hs _ (smul_ne_zero hα ht)
  have hsum : ∑ α : ZMod p, (if α = 0 then 1 else 2) = 2 * p - 1 := by
    simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', ZMod.card]
    have := hp.two_le
    omega
  rw [sq, ← hsum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type', ← he.sum_comp c]
  refine Finset.sum_le_sum fun q _ => (Nat.mul_le_mul (hlow u hu0 q.1) (hlow v hv0 q.2)).trans ?_
  simpa only [hn] using hprod q.1.val q.2.val
