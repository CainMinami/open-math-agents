import OMAStatements.S_mo_392653_c2

open WeierstrassCurve.Affine
open OMA.S_mo_392653_c2

namespace Trace392653

private theorem columns {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite B]
    (f : A →+ B) {m : ℕ} (g : Fin m → A)
    (hg : ∀ x, ∃ a : Fin m → ℤ, ∑ i, a i • g i = x) :
    Function.Surjective f ↔ columnTest (fun i => f (g i)) := by
  constructor
  · intro h b
    obtain ⟨x, rfl⟩ := h b
    obtain ⟨a, rfl⟩ := hg x
    have : NeZero (Nat.card B) := ⟨Nat.card_pos.ne'⟩
    refine ⟨fun i => (a i : ZMod (Nat.card B)), ?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, ← natCast_zsmul, ZMod.val_intCast, mod_natCard_zsmul]
  · intro h b
    obtain ⟨c, hc⟩ := h b
    exact ⟨∑ i, (c i).val • g i, by simpa only [map_sum, map_nsmul] using hc⟩

private theorem lift_test {A D T : Type} [AddCommGroup A] [AddCommGroup D] [AddCommGroup T]
    {n r : ℕ} [NeZero n] (f : A →+ D) (e : D ≃+ ((Fin r → ℤ) × T))
    (hn : ∀ y, ∃ x, f x = n • y) :
    Function.Surjective f ↔ Function.Surjective ((reduce n r).comp (e.toAddMonoidHom.comp f)) := by
  constructor
  · rintro h ⟨v,t⟩
    obtain ⟨x,hx⟩ := h (e.symm (fun i => ((v i).val : ℤ), t))
    refine ⟨x, ?_⟩
    change reduce n r (e (f x)) = _
    rw [hx, e.apply_symm_apply]
    exact Prod.ext (funext fun i => by change (((v i).val : ℤ) : ZMod n) = v i; simp) rfl
  · intro h y
    obtain ⟨x,hx⟩ := h (reduce n r (e y))
    change reduce n r (e (f x)) = reduce n r (e y) at hx
    have hz : reduce n r (e (y - f x)) = 0 := by rw [map_sub, map_sub, hx, sub_self]
    have hd (i : Fin r) : (n : ℤ) ∣ (e (y - f x)).1 i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun b => b.1 i) hz)
    choose v hv using hd
    obtain ⟨z,hz'⟩ := hn (e.symm (v,0))
    refine ⟨z + x, ?_⟩
    rw [map_add, ← eq_sub_iff_add_eq, hz']
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply]
    apply Prod.ext
    · funext i
      change n • v i = _
      simpa only [nsmul_eq_mul] using (hv i).symm
    · change n • (0 : T) = _
      rw [smul_zero]
      exact (congrArg Prod.snd hz).symm

variable {K L : Type} [Field K] [Field L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [DecidableEq K] [DecidableEq L] {E : WeierstrassCurve K}

omit [FiniteDimensional K L] [IsGalois K L] [DecidableEq K] in
private theorem act (s t : L ≃ₐ[K] L) (Q : Points E L) :
    conjPt E s (conjPt E t Q) = conjPt E (s * t) Q := by
  unfold conjPt
  rw [Point.map_map]
  rfl

private theorem descent (Q : Points E L) (h : ∀ s : L ≃ₐ[K] L, conjPt E s Q = Q) :
    ∃ P : Points E K, inc E P = Q := by
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    have hf (s : L ≃ₐ[K] L) : s x = x ∧ s y = y := by
      specialize h s
      unfold conjPt at h
      rw [Point.map_some] at h
      exact Point.some.inj h
    obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr (fun s => (hf s).1)
    obtain ⟨b,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr (fun s => (hf s).2)
    exact ⟨Point.some a b ((E.toAffine.baseChange_nonsingular
      (Algebra.ofId K L).injective a b).mp hxy), rfl⟩

private theorem trace_exists (E : WeierstrassCurve K) :
    ∃ tr : Points E L →+ Points E K,
      ∀ Q, inc E (tr Q) = ∑ s : L ≃ₐ[K] L, conjPt E s Q := by
  have hd (Q : Points E L) := descent (∑ s : L ≃ₐ[K] L, conjPt E s Q) (by
    intro t
    simp only [map_sum, act]
    exact Equiv.sum_comp (Equiv.mulLeft t) (fun s => conjPt E s Q))
  choose f hf using hd
  have hi : Function.Injective (inc (L := L) E) := Point.map_injective _
  exact ⟨{ toFun := f
           map_zero' := hi (by simp only [hf, map_zero, Finset.sum_const_zero])
           map_add' := fun x y => hi (by simp only [hf, map_add, Finset.sum_add_distrib]) }, hf⟩


/- 每个共轭在迹中出现的次数相同。不同共轭之和本身下降到 K。 -/
private theorem orbit_factor (Q : Points E L) :
    ∃ (d : ℕ) (P : Points E K),
      (∑ s : L ≃ₐ[K] L, conjPt E s Q) = inc E (d • P) ∧
      (d = 1 → Function.Injective (fun s : L ≃ₐ[K] L => conjPt E s Q)) := by
  classical
  let u := fun s : L ≃ₐ[K] L => conjPt E s Q
  let S := Finset.univ.image u
  let fiber := fun R : Points E L => Finset.univ.filter (fun s => u s = R)
  let d := (fiber (u 1)).card
  have perm (s : L ≃ₐ[K] L) : Function.Injective (conjPt E s) :=
    Point.map_injective _
  have move (s t : L ≃ₐ[K] L) : u (s * t) = conjPt E s (u t) := (act s t Q).symm
  have hc (s : L ≃ₐ[K] L) : (fiber (u s)).card = d := by
    unfold d fiber
    rw [Finset.card_filter, Finset.card_filter]
    symm
    refine (Finset.sum_congr rfl ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft s) (fun t => if u t = u s then 1 else (0 : ℕ)))
    intro t _
    change (if u t = u 1 then 1 else (0 : ℕ)) = if u (s * t) = u s then 1 else 0
    have hs : conjPt E s (u 1) = u s := by rw [← move, mul_one]
    have iff' : u (s * t) = u s ↔ u t = u 1 := by
      rw [move, ← hs, (perm s).eq_iff]
    simp only [iff']
  have fixed (s : L ≃ₐ[K] L) : conjPt E s (∑ R ∈ S, R) = ∑ R ∈ S, R := by
    rw [map_sum]
    refine Finset.sum_bij (fun R _ => conjPt E s R) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro R hR
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hR
      exact Finset.mem_image.mpr ⟨s * t, Finset.mem_univ _, move s t⟩
    · exact fun _ _ _ _ h => perm s h
    · intro R hR
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hR
      refine ⟨u (s⁻¹ * t), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [← move, mul_inv_cancel_left]
  obtain ⟨P,hP⟩ := descent _ fixed
  refine ⟨d,P,?_,?_⟩
  · rw [map_nsmul, hP, Finset.smul_sum]
    refine (Finset.sum_comp (s := Finset.univ) id u).trans ?_
    apply Finset.sum_congr rfl
    intro R hR
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hR
    exact congrArg (fun k : ℕ => k • u s) (hc s)
  · intro hd s t h
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp ((hc t).trans hd)
    have mem (b) (hb : u b = u t) : b = a := by
      apply Finset.mem_singleton.mp
      rw [← ha]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    exact (mem s h).trans (mem t rfl).symm

end Trace392653

open Trace392653

theorem OMA.solution : type_of% @OMA.S_mo_392653_c2.main := by
  intro K L _ _ _ _ _ _ _ _ _ E _
  obtain ⟨tr,ht⟩ := trace_exists (L := L) E
  have hi : Function.Injective (inc (L := L) E) := Point.map_injective _
  refine ⟨tr,ht,?_⟩
  intro r hr T _ _ coord
  constructor
  · intro h
    let i : Fin r := ⟨0,hr⟩
    obtain ⟨Q,hQ⟩ := h (coord.symm (fun _ => 1, 0))
    obtain ⟨d,P,hP,hinj⟩ := orbit_factor Q
    refine ⟨Q,hinj ?_⟩
    have he := hi ((ht Q).trans hP)
    rw [hQ] at he
    have hc := congrArg coord he
    rw [coord.apply_symm_apply, map_nsmul] at hc
    have hd : (1 : ℤ) = d • (coord P).1 i := congrArg (fun v => v.1 i) hc
    rw [nsmul_eq_mul] at hd
    have hdiv : (d : ℤ) ∣ 1 := ⟨_,hd⟩
    exact_mod_cast (Int.natCast_dvd_natCast.mp (show (d : ℤ) ∣ ((1 : ℕ) : ℤ) by simpa using hdiv) |>
      Nat.eq_one_of_dvd_one)
  · intro m gen hg
    let n := Fintype.card (L ≃ₐ[K] L)
    have hn : ∀ P, ∃ Q, tr Q = n • P := by
      intro P
      refine ⟨inc E P, hi ?_⟩
      rw [ht, map_nsmul]
      have hf (s : L ≃ₐ[K] L) : conjPt E s (inc E P) = inc E P :=
        Point.map_baseChange (W' := E) s.toAlgHom P
      simp only [hf, Finset.sum_const, Finset.card_univ, n]
    have : NeZero n := ⟨Fintype.card_pos.ne'⟩
    exact (lift_test tr coord hn).trans (columns _ gen hg)
