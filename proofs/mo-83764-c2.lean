import OMAStatements.S_mo_83764_c2

open OMA.S_mo_83764_c2
open scoped ContDiff

private theorem inverse_derivative {n : ℕ} {U V : Set (Rn n)}
    {f g : Rn n → Rn n} (hU : IsOpen U) (hV : IsOpen V)
    (hm : Set.MapsTo f U V) (hi : Set.LeftInvOn g f U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (x : Rn n) (hx : x ∈ U) (v : Rn n) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have df := ((hf.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)
  have dg := ((hg.differentiableOn (by simp)) (f x) (hm hx)).differentiableAt
    (hV.mem_nhds (hm hx))
  have hd := dg.hasFDerivAt.comp x df.hasFDerivAt
  have he : id =ᶠ[nhds x] g ∘ f := by
    filter_upwards [hU.mem_nhds hx] with z hz using (hi hz).symm
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id x)) v

theorem OMA.solution : type_of% @OMA.S_mo_83764_c2.main := by
  intro n m _ _ U V hU hV ψ φ hp hq hl hr dp dq F
  let G := fun y => (fderiv ℝ φ (ψ y)).comp (F (ψ y))
  have eqn (y) (hy : y ∈ U) (u : Rn m) (v : Rn n) :
      F (ψ y) u = fderiv ℝ ψ y v ↔ v = G y u := by
    have left := inverse_derivative hU hV hp hl dp dq y hy
    have right := inverse_derivative hV hU hq hr dq dp (ψ y) (hp hy)
    rw [hl hy] at right
    change _ ↔ v = fderiv ℝ φ (ψ y) (F (ψ y) u)
    constructor
    · intro h
      rw [h, left]
    · intro h
      rw [h, right]
  have nullEq (y) (hy : y ∈ U) (u : Rn m) :
      F (ψ y) u = 0 ↔ G y u = 0 := by
    simpa only [map_zero] using (eqn y hy u 0).trans eq_comm
  constructor
  · rintro ⟨M, smooth, inv⟩
    have lift (y) (hy : y ∈ U) (u : Rn m) : F y (M y u) = G y u :=
      (eqn y hy u _).mp (((inv y hy).2 u _).mpr rfl)
    refine ⟨?_, ⟨M, smooth, lift⟩, ?_⟩
    · intro y hy
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        exact ⟨M y u, lift y hy u⟩
      · rintro _ ⟨v, rfl⟩
        obtain ⟨u, rfl⟩ := (inv y hy).1.2 v
        exact ⟨u, (lift y hy u).symm⟩
    · rintro A ⟨sa, la⟩
      refine ⟨fun y => M y - A y, smooth.sub sa, ?_⟩
      intro y hy
      constructor
      · intro u
        rw [sub_apply, map_sub, lift y hy, la y hy, sub_self]
      · rw [add_sub_cancel]
        refine ⟨?_, (inv y hy).1.1.injOn, ?_⟩
        · intro u hu
          exact (lift y hy u).trans ((nullEq y hy u).mp hu)
        · intro v hv
          obtain ⟨u, rfl⟩ := (inv y hy).1.2 v
          exact ⟨u, (nullEq y hy u).mpr ((lift y hy u).symm.trans hv), rfl⟩
  · rintro ⟨ranges, ⟨A, sa, la⟩, correct⟩
    obtain ⟨K, sk, hk⟩ := correct A ⟨sa, la⟩
    let M := fun y => A y + K y
    refine ⟨M, sa.add sk, ?_⟩
    intro y hy
    have lift (u : Rn m) : F y (M y u) = G y u := by
      change F y (A y u + K y u) = G y u
      rw [map_add, (hk y hy).1, add_zero]
      exact la y hy u
    have ker : Set.BijOn (M y) {u | F (ψ y) u = 0} {u | F y u = 0} := (hk y hy).2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have hz : M y (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hn := (nullEq y hy (a - b)).mpr (by rw [← lift, hz, map_zero])
      exact sub_eq_zero.mp (ker.injOn hn (map_zero (F (ψ y)))
        (hz.trans (map_zero (M y)).symm))
    · intro v
      have mem : F y v ∈ LinearMap.range (G y).toLinearMap := by
        rw [ranges y hy]
        exact ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp mem
      change G y u = F y v at hu
      have hn : F y (v - M y u) = 0 := by rw [map_sub, lift, hu, sub_self]
      obtain ⟨w, _, hw⟩ := ker.surjOn hn
      exact ⟨w + u, by rw [map_add, hw, sub_add_cancel]⟩
    · intro u v
      rw [eqn y hy, lift]
