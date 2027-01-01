import OMAStatements.S_mo_164333_c2

namespace OMA.S_mo_164333_c2

noncomputable section

variable {d n p : ℕ} {F : Type} [Group F] [TopologicalSpace F] {b : Fin d → F}

private def trivialTest (p : ℕ) : TestGroup p :=
  ⟨Unit, inferInstance, inferInstance, IsPGroup.of_subsingleton p Unit⟩

private def joint [Fact p.Prime] (P Q : TestGroup p) : TestGroup p where
  carrier := P.carrier × Q.carrier
  grp := inferInstance
  fin := inferInstance
  isp := by
    obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp P.isp
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp Q.isp
    exact IsPGroup.iff_card.mpr ⟨i+j, by rw [Nat.card_prod, hi, hj, pow_add]⟩

private lemma test_sep (P : TestGroup p) : SeparatedByP p P.carrier :=
  fun _ _ h => ⟨P, MonoidHom.id _, continuous_id, h⟩

variable (h : FreeBasis p b)

private def ev (P : TestGroup p) (x : Fin d → P.carrier) : F →* P.carrier :=
  (h.2.2 _ (test_sep P) x).choose

private lemma ev_spec (P : TestGroup p) (x : Fin d → P.carrier) :
    Continuous (ev h P x) ∧ ∀ i, ev h P x (b i) = x i :=
  (h.2.2 _ (test_sep P) x).choose_spec.1

private lemma ev_eq (P : TestGroup p) (g : F →* P.carrier) (hg : Continuous g) :
    ev h P (g ∘ b) = g :=
  ((h.2.2 _ (test_sep P) (g ∘ b)).choose_spec.2 g ⟨hg, fun _ => rfl⟩).symm

/-- 以 a 为自由基的像时，预合成在有限表示上的作用。 -/
private def act (P : TestGroup p) (a : Fin d → F) (x : Fin d → P.carrier) :
    Fin d → P.carrier := ev h P x ∘ a

private lemma act_cts (P : TestGroup p) : Continuous (act h P) :=
  continuous_pi fun x => continuous_pi fun i =>
    (ev_spec h P x).1.comp (continuous_apply i)

private lemma naturality (P Q : TestGroup p) (u : P.carrier →* Q.carrier)
    (a : Fin d → F) :
    Function.Semiconj (fun x => u ∘ x) (act h P a) (act h Q a) := by
  intro x
  have he : ev h Q (u ∘ x) = u.comp (ev h P x) := by
    have e : (u.comp (ev h P x)) ∘ b = u ∘ x := by
      funext i
      simp only [Function.comp_apply, MonoidHom.comp_apply, (ev_spec h P x).2]
    have hc := (show Continuous u from continuous_of_discreteTopology).comp (ev_spec h P x).1
    rw [← e]
    exact ev_eq h Q (u.comp (ev h P x)) hc
  change u ∘ (ev h P x ∘ a) = ev h Q (u ∘ x) ∘ a
  rw [he]
  rfl

private lemma descend (P Q : TestGroup p) (u : P.carrier →* Q.carrier)
    (v : Q.carrier →* P.carrier) (hu : ∀ x, v (u x) = x)
    (a : Fin d → F) (k : ℕ) (hk : (act h Q a)^[k] = id) :
    (act h P a)^[k] = id := by
  funext x i
  have e := (naturality h P Q u a).iterate_right k x
  rw [hk] at e
  have ei := congrArg v (congrFun e i)
  change v (u ((act h P a)^[k] x i)) = v (u (x i)) at ei
  rwa [hu, hu] at ei

private lemma split_joint [Fact p.Prime] (P Q : TestGroup p) (a : Fin d → F)
    (k : ℕ) (hk : (act h (joint P Q) a)^[k] = id) :
    (act h P a)^[k] = id ∧ (act h Q a)^[k] = id :=
  ⟨descend h P (joint P Q) (MonoidHom.inl _ _) (MonoidHom.fst _ _) (fun _ => rfl) a k hk,
   descend h Q (joint P Q) (MonoidHom.inr _ _) (MonoidHom.snd _ _) (fun _ => rfl) a k hk⟩

private lemma act_iter (P : TestGroup p) (f : F →* F) (hf : Continuous f)
    (k : ℕ) (g : F →* P.carrier) (hg : Continuous g) :
    (act h P (f ∘ b))^[k] (g ∘ b) = g ∘ f^[k] ∘ b := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have e : act h P (f ∘ b) (g ∘ b) = (g.comp f) ∘ b := by
      unfold act
      rw [ev_eq h P g hg]
      rfl
    have hgf := hg.comp hf
    rw [e, ih (g.comp f) hgf]
    funext i
    simp only [Function.comp_apply, MonoidHom.comp_apply, Function.iterate_succ_apply']

private lemma detect [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    (f : F →* F) (hf : Continuous f) (k : ℕ) :
    f^[k] = id ↔ ∀ P : TestGroup p, (act h P (f ∘ b))^[k] = id := by
  constructor
  · intro he P
    funext x
    have ex : ev h P x ∘ b = x := funext (ev_spec h P x).2
    have eq := act_iter h P f hf k (ev h P x) (ev_spec h P x).1
    rw [he, ex] at eq
    exact eq.trans ex
  · intro he
    have hb : ∀ i, f^[k] (b i) = b i := by
      intro i
      by_contra hi
      obtain ⟨P, g, hg, hne⟩ := h.1 _ _ hi
      have eq := act_iter h P f hf k g hg
      rw [he P] at eq
      exact hne (congrFun eq.symm i)
    let r : F →* F := {
      toFun := f^[k]
      map_one' := Function.iterate_fixed (map_one f) k
      map_mul' := by
        intro x y
        clear he hb
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ _ x,
            Function.iterate_succ_apply' _ _ y, ih, map_mul] }
    have er : r = MonoidHom.id F :=
      (h.2.2 F h.1 b).unique ⟨hf.iterate k, hb⟩ ⟨continuous_id, fun _ => rfl⟩
    exact funext (DFunLike.congr_fun er)

private def pack (P Q : TestGroup p) :
    F →* (((Fin d → P.carrier) → P.carrier) × ((Fin d → Q.carrier) → Q.carrier)) :=
  (MonoidHom.pi (ev h P)).prod (MonoidHom.pi (ev h Q))

/-- 两个有限函数表能同时由 F 的一个元素给出，当且仅当它们属于投影生成的子群。 -/
private lemma pack_range (P Q : TestGroup p) :
    (pack h P Q).range = projections d P.carrier Q.carrier := by
  let e := pack h P Q
  let v : Fin d → (((Fin d → P.carrier) → P.carrier) × ((Fin d → Q.carrier) → Q.carrier)) :=
    fun i => (fun x => x i, fun y => y i)
  have eb : ∀ i, e (b i) = v i := fun i =>
    Prod.ext (funext fun x => (ev_spec h P x).2 i) (funext fun y => (ev_spec h Q y).2 i)
  have ec : Continuous e :=
    (continuous_pi fun x => (ev_spec h P x).1).prodMk (continuous_pi fun y => (ev_spec h Q y).1)
  change e.range = Subgroup.closure (Set.range v)
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨z, rfl⟩
    rw [← FreeGroup.range_lift_eq_closure]
    refine h.2.1.induction_on (p := fun x => e x ∈ (FreeGroup.lift v).range) z ?_ ?_
    · exact (isClosed_discrete (↑(FreeGroup.lift v).range : Set _)).preimage ec
    · intro w
      exact ⟨w, (FreeGroup.lift_unique (f := v) (e.comp (FreeGroup.lift b))
        (by intro i; simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, eb]) (x := w)).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, eb i⟩

private lemma realize (P Q : TestGroup p)
    (s : (Fin d → P.carrier) → (Fin d → P.carrier))
    (t : (Fin d → Q.carrier) → (Fin d → Q.carrier))
    (hs : ∀ i, (fun x => s x i, fun y => t y i) ∈ projections d P.carrier Q.carrier) :
    ∃ a, act h P a = s ∧ act h Q a = t := by
  rw [← pack_range h P Q] at hs
  change ∀ i, ∃ z, pack h P Q z = (fun x => s x i, fun y => t y i) at hs
  choose a ha using hs
  exact ⟨a, funext fun x => funext fun i => congrFun (congrArg Prod.fst (ha i)) x,
    funext fun y => funext fun i => congrFun (congrArg Prod.snd (ha i)) y⟩

/-- 有限多个非平凡幂可在同一有限 p 群上检测。 -/
private lemma witness [Fact p.Prime] (a : Fin d → F) (k : ℕ)
    (hn : ∀ m : ℕ, m < k → 0 < m → ¬ ∀ P : TestGroup p, (act h P a)^[m] = id) :
    ∃ P : TestGroup p, ∀ m : ℕ, m < k → 0 < m → (act h P a)^[m] ≠ id := by
  induction k with
  | zero => exact ⟨trivialTest p, fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih (fun m hm => hn m (Nat.lt_succ_of_lt hm))
    by_cases hk : 0 < k
    · obtain ⟨Q, hQ⟩ := not_forall.mp (hn k (Nat.lt_succ_self _) hk)
      refine ⟨joint P Q, ?_⟩
      intro m hm hp he
      obtain ⟨e₁, e₂⟩ := split_joint h P Q a m he
      rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl | hlt
      · exact hQ e₂
      · exact hP m hlt hp e₁
    · exact ⟨P, fun m hm hp => by omega⟩

private lemma simultaneous [Fact p.Prime] [CompactSpace F] (hc : finiteCriterion d n p) :
    ∃ a : Fin d → F, (∀ Q : TestGroup p, (act h Q a)^[n] = id) ∧
      ∀ m : ℕ, m < n → 0 < m → ¬ ∀ Q : TestGroup p, (act h Q a)^[m] = id := by
  obtain ⟨P, hP⟩ := hc
  let S : TestGroup p → Set (Fin d → F) := fun Q =>
    {a | (act h Q a)^[n] = id ∧ ∀ m : ℕ, m < n → 0 < m → (act h P a)^[m] ≠ id}
  have closed : ∀ Q, IsClosed (S Q) := by
    intro Q
    let T : Set (((Fin d → Q.carrier) → (Fin d → Q.carrier)) ×
        ((Fin d → P.carrier) → (Fin d → P.carrier))) :=
      {z | z.1^[n] = id ∧ ∀ m : ℕ, m < n → 0 < m → z.2^[m] ≠ id}
    exact (isClosed_discrete T).preimage ((act_cts h Q).prodMk (act_cts h P))
  have dir : Directed (· ⊇ ·) S := by
    intro Q R
    exact ⟨joint Q R, fun a ha => ⟨(split_joint h Q R a n ha.1).1, ha.2⟩,
      fun a ha => ⟨(split_joint h Q R a n ha.1).2, ha.2⟩⟩
  have ne : ∀ Q, (S Q).Nonempty := by
    intro Q
    obtain ⟨s, t, hs, _, ht, hm⟩ := hP Q
    obtain ⟨a, rfl, rfl⟩ := realize h P Q s t hs
    exact ⟨a, ht, hm⟩
  let : Nonempty (TestGroup p) := ⟨P⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun Q => (closed Q).isCompact) closed
  have hall := Set.mem_iInter.mp ha
  exact ⟨a, fun Q => (hall Q).1, fun m hm hp he => (hall P).2 m hm hp (he P)⟩

omit [TopologicalSpace F] in
private lemma power_eq (u : MulAut F) (k : ℕ) :
    u ^ k = 1 ↔ (⇑u)^[k] = id := by
  have e : ∀ x, (u ^ k) x = (⇑u)^[k] x := by
    intro x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ_apply', ← ih]
      rfl
  exact ⟨fun h => funext fun x => (e x).symm.trans (DFunLike.congr_fun h x),
    fun h => DFunLike.ext _ _ fun x => (e x).trans (congrFun h x)⟩

private lemma makeAut (f : F →* F) (hf : Continuous f) (hn : 0 < n)
    (he : f^[n] = id) (hm : ∀ m : ℕ, m < n → 0 < m → f^[m] ≠ id) :
    ∃ u : MulAut F, Continuous u ∧ Continuous u.symm ∧ orderOf u = n := by
  cases n with
  | zero => omega
  | succ k =>
    let u : MulAut F := {
      toFun := f
      invFun := f^[k]
      left_inv := fun x => (Function.iterate_succ_apply f k x).symm.trans (congrFun he x)
      right_inv := fun x => (Function.iterate_succ_apply' f k x).symm.trans (congrFun he x)
      map_mul' := map_mul f }
    exact ⟨u, hf, hf.iterate k, (orderOf_eq_iff hn).mpr
      ⟨(power_eq u _).mpr he, fun m h₁ h₂ e => hm m h₁ h₂ ((power_eq u m).mp e)⟩⟩

end
end OMA.S_mo_164333_c2

open OMA.S_mo_164333_c2

theorem OMA.solution : type_of% @OMA.S_mo_164333_c2.main := by
  intro d n p hp hn F _ _ _ _ _ b h
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨u, hu, _, ho⟩
    obtain ⟨e, ne⟩ := (orderOf_eq_iff hn).mp ho
    let f : F →* F := u.toMonoidHom
    have hall := (detect h f hu n).mp ((power_eq u n).mp e)
    obtain ⟨P, hP⟩ := witness h (f ∘ b) n (fun m hm hm' he =>
      ne m hm hm' ((power_eq u m).mpr ((detect h f hu m).mpr he)))
    refine ⟨P, fun Q => ⟨act h P (f ∘ b), act h Q (f ∘ b), ?_, hall P, hall Q, hP⟩⟩
    intro i
    rw [← pack_range h P Q]
    exact ⟨f (b i), rfl⟩
  · intro hc
    obtain ⟨a, ha, hm⟩ := simultaneous h hc
    obtain ⟨f, ⟨hf, hb⟩, _⟩ := h.2.2 F h.1 a
    have e : f ∘ b = a := funext hb
    rw [← e] at ha hm
    exact makeAut f hf hn ((detect h f hf n).mpr ha)
      (fun m h₁ h₂ he => hm m h₁ h₂ ((detect h f hf m).mp he))
