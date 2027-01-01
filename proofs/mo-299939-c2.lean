import OMAStatements.S_mo_299939_c2

namespace OMA.S_mo_299939_c2
variable {n : ℕ}

private lemma dual (n : ℕ) : weyl (rootsB n) = weyl (rootsC n) := by
  unfold weyl
  congr 1
  ext s
  have swap (p : L n × L n) (hp : p ∈ rootsB n) (x : L n) :
      (x ⬝ᵥ p.2) • p.1 = (x ⬝ᵥ p.1) • p.2 := by
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, dotProduct_smul, smul_eq_mul, mul_smul, smul_comm]
    · rw [h]
  constructor
  · rintro ⟨p, hp, hs⟩
    refine ⟨p.swap, ⟨p, hp, rfl⟩, fun x => ?_⟩
    rw [hs, swap p hp]
    rfl
  · rintro ⟨_, ⟨p, hp, rfl⟩, hs⟩
    refine ⟨p, hp, fun x => ?_⟩
    rw [hs, swap p hp]
    rfl

private lemma preserves (g : AutL n) (hg : g ∈ weyl (rootsB n)) :
    ∀ x y : L n, g x ⬝ᵥ g y = x ⬝ᵥ y := by
  induction hg using Subgroup.closure_induction with
  | one => exact fun _ _ => rfl
  | mul a b _ _ ha hb =>
    intro x y
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
  | inv a _ ha =>
    intro x y
    have h := ha (a.symm x) (a.symm y)
    rw [a.apply_symm_apply, a.apply_symm_apply] at h
    exact h.symm
  | mem s hs =>
    obtain ⟨p, hp, h⟩ := hs
    intro x y
    rw [h, h, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm p.1 y]
    rcases hp with ⟨hn, he⟩ | ⟨hn, he⟩ <;>
      simp only [he, hn, dotProduct_smul, smul_eq_mul] <;> ring

private lemma reflection (a : L n) (k : ℤ) (hk : k * (a ⬝ᵥ a) = 2)
    (hroot : (a, k • a) ∈ rootsB n) :
    ∃ s ∈ weyl (rootsB n), ∀ x : L n, s x = x - (x ⬝ᵥ k • a) • a := by
  let f : L n →ₗ[ℤ] L n :=
    { toFun := fun x => x - (x ⬝ᵥ k • a) • a
      map_add' := by
        intro x y
        rw [add_dotProduct, add_smul]
        abel
      map_smul' := by
        intro c x
        simp only [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc] }
  have hi : Function.Involutive f := by
    intro x
    change (x - (x ⬝ᵥ k • a) • a) - ((x - (x ⬝ᵥ k • a) • a) ⬝ᵥ k • a) • a = x
    have h : a ⬝ᵥ k • a = 2 := by rw [dotProduct_smul, smul_eq_mul, hk]
    rw [sub_dotProduct, smul_dotProduct, h, smul_eq_mul, mul_two,
      sub_add_cancel_left, neg_smul]
    abel
  refine ⟨LinearEquiv.ofInvolutive f hi, Subgroup.subset_closure ?_, fun _ => rfl⟩
  exact ⟨(a, k • a), hroot, fun _ => rfl⟩

/- Integral unit vectors are equal, opposite, or perpendicular. In every
case the move taking one to the other fixes their common perpendicular. -/
private lemma moveUnit (x y : L n) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∃ s ∈ weyl (rootsB n), s x = y ∧
      ∀ z : L n, z ⬝ᵥ x = 0 → z ⬝ᵥ y = 0 → s z = z := by
  have pos (v : L n) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hd : (x - y) ⬝ᵥ (x - y) = 2 - 2 * (x ⬝ᵥ y) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hy, dotProduct_comm y x]
    ring
  have ha : (x + y) ⬝ᵥ (x + y) = 2 + 2 * (x ⬝ᵥ y) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hx, hy, dotProduct_comm y x]
    ring
  have cases' : x ⬝ᵥ y = 1 ∨ x ⬝ᵥ y = -1 ∨ x ⬝ᵥ y = 0 := by
    have := pos (x - y)
    have h := pos (x + y)
    omega
  rcases cases' with h | h | h
  · have e : x = y := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by omega : (x-y) ⬝ᵥ (x-y) = 0))
    exact ⟨1, (weyl (rootsB n)).one_mem, e, fun _ _ _ => rfl⟩
  · have e : x + y = 0 := dotProduct_self_eq_zero.mp (by omega)
    obtain ⟨s, hs, act⟩ := reflection x 2 (by rw [hx, mul_one]) (Or.inl ⟨hx, rfl⟩)
    refine ⟨s, hs, ?_, fun z hz _ => ?_⟩
    · rw [act, dotProduct_smul, hx, smul_eq_mul, mul_one, two_smul]
      exact (show x - (x + x) = -x by abel).trans (eq_neg_of_add_eq_zero_left (by rw [add_comm, e] : y + x = 0)).symm
    · rw [act, dotProduct_smul, hz, smul_zero, zero_smul, sub_zero]
  · have hn : (x - y) ⬝ᵥ (x - y) = 2 := by omega
    obtain ⟨s, hs, act⟩ := reflection (x-y) 1 (by rw [one_mul, hn])
      (Or.inr ⟨hn, one_smul ℤ _⟩)
    refine ⟨s, hs, ?_, fun z hz hz' => ?_⟩
    · rw [act, one_smul, dotProduct_sub, hx, h, sub_zero, one_smul, sub_sub_cancel]
    · rw [act, one_smul, dotProduct_sub, hz, hz', sub_zero, zero_smul, sub_zero]

private lemma generate (g : AutL n) (hg : g ∈ orthogonal n) : g ∈ weyl (rootsB n) := by
  change ∀ x y : L n, g x ⬝ᵥ g y = x ⬝ᵥ y at hg
  let e : Fin n → L n := fun i => Pi.single i 1
  have unit (i : Fin n) : e i ⬝ᵥ e i = 1 := by simp [e, dotProduct_single]
  have perp (i j : Fin n) (h : i ≠ j) : e i ⬝ᵥ e j = 0 := by
    simp [e, dotProduct_single, Ne.symm h]
  have matchOn (S : Finset (Fin n)) :
      ∃ w ∈ weyl (rootsB n), ∀ i ∈ S, w (e i) = g (e i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, (weyl (rootsB n)).one_mem, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w, hw, agree⟩ := ih
      obtain ⟨s, hs, step, fix⟩ := moveUnit (w (e i)) (g (e i))
        (by rw [preserves w hw, unit]) (by rw [hg, unit])
      refine ⟨s * w, (weyl (rootsB n)).mul_mem hs hw, ?_⟩
      intro j hj
      rw [LinearEquiv.mul_apply]
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact step
      have hji : j ≠ i := by intro h; exact hi (h ▸ hjS)
      exact (fix _ (by rw [preserves w hw, perp j i hji])
        (by rw [agree j hjS, hg, perp j i hji])).trans (agree j hjS)
  obtain ⟨w, hw, agree⟩ := matchOn Finset.univ
  have eq : w = g := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨y, hy⟩ := g.surjective (w x)
    have he : y = x := by
      funext i
      have h := hg y (e i)
      rw [hy, ← agree i (Finset.mem_univ i), preserves w hw] at h
      simpa [e, dotProduct_single] using h.symm
    exact hy.symm.trans (congrArg g he)
  exact eq ▸ hw

end OMA.S_mo_299939_c2

open OMA.S_mo_299939_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_299939_c2.main := by
  intro n
  exact ⟨Set.ext fun g => ⟨generate g, preserves g⟩, dual n⟩
