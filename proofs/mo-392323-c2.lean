import OMAStatements.S_mo_392323_c2

open OMA.S_mo_392323_c2

namespace OMA.S_mo_392323_c2

private theorem sound {H : Set Seq} {s : Seq} (d : Deriv H s)
    (h : ∀ t ∈ H, Valid t) : Valid s := by
  induction d with
  | hyp ht => exact h _ ht
  | init a => intro M w; simp [Holds]
  | absurdL => intro M w; simp [Holds, Sat]
  | structural hl hr _ ih =>
    intro M w hw
    obtain ⟨b, hb, hv⟩ := ih M w (fun a ha => hw a (hl ha))
    exact ⟨b, hr hb, hv⟩
  | cut _ _ ih ik | orL _ _ ih ik =>
    intro M w
    specialize ih M w
    specialize ik M w
    simp [Holds, Sat] at ih ik ⊢
    tauto
  | negL _ ih | negR _ ih | orR _ ih | orR' _ ih =>
    intro M w
    specialize ih M w
    simp [Holds, Sat] at ih ⊢
    tauto
  | necessitate _ ih =>
    intro M w
    simp only [Holds, List.not_mem_nil, false_implies, implies_true,
      List.mem_singleton, exists_eq_left, true_implies, Sat]
    intro v _
    simpa [Holds] using ih M v

private theorem decode (M : Model) (w : M.World) (Γ Δ : List Form) :
    Sat M w (encode ⟨Γ, Δ⟩) ↔ Holds M w ⟨Γ, Δ⟩ := by
  induction Γ with
  | nil =>
    simp [encode, Holds]
    induction Δ with
    | nil => simp [Sat]
    | cons a Δ ih => simp [Sat, ih]
  | cons a Γ ih =>
    simp [encode, Holds, Sat] at ih ⊢
    rw [ih]
    tauto

private theorem local_iff (s t : Seq) :
    Valid (link s t) ↔ ∀ M w, Holds M w s → Holds M w t := by
  cases s
  cases t
  unfold Valid
  simp only [link, Holds, List.mem_singleton, forall_eq, exists_eq_left]
  simp only [decode, Holds]

private theorem asserted (M : Model) (w : M.World) (a : Form) :
    Holds M w (assertion a) ↔ Sat M w a := by
  simp [Holds, assertion]

private def twoWorlds : Model :=
  ⟨Bool, fun _ _ => True, fun w _ => w = true⟩

private theorem atomBoxInvalid : ¬ Valid ⟨[.atom 0], [.box (.atom 0)]⟩ := by
  intro h
  have hh := h twoWorlds true
  simp [Holds, Sat, twoWorlds] at hh

end OMA.S_mo_392323_c2

theorem OMA.solution : type_of% @OMA.S_mo_392323_c2.main := by
  refine ⟨fun _ _ => sound, local_iff, ?_, ?_, ?_, atomBoxInvalid, ?_, ?_⟩
  · intro Γ Δ a b
    dsimp only
    have step : ∀ M w, Holds M w ⟨Γ, a :: Δ⟩ →
        Holds M w ⟨Γ, .disj a b :: Δ⟩ := by
      intro M w
      simp [Holds, Sat]
      tauto
    exact ⟨⟨.orR (.hyp (Set.mem_singleton _)), fun d => .orR d,
      fun h M w => step M w (h M w)⟩, (local_iff _ _).mpr step⟩
  · intro a
    refine ⟨.necessitate (.hyp (Set.mem_singleton _)), fun d => .necessitate d, ?_⟩
    intro h M w
    apply (asserted _ _ _).mpr
    rw [Sat]
    exact fun v _ => (asserted _ _ _).mp (h M v)
  · have d : Deriv ∅ (assertion (.disj (.neg (.atom 0)) (.atom 0))) := by
      have e : Deriv ∅ ⟨[], [.neg (.atom 0), .atom 0]⟩ := .negR (.init _)
      have f : Deriv ∅ ⟨[], [.disj (.neg (.atom 0)) (.atom 0), .atom 0]⟩ := .orR e
      have g : Deriv ∅ ⟨[], [.atom 0, .disj (.neg (.atom 0)) (.atom 0)]⟩ :=
        .structural (by simp) (by simp) f
      have k : Deriv ∅ ⟨[], [.disj (.neg (.atom 0)) (.atom 0),
          .disj (.neg (.atom 0)) (.atom 0)]⟩ := .orR' g
      exact .structural (by simp) (by simp) k
    exact ⟨_, d, .necessitate d⟩
  · intro h
    apply atomBoxInvalid
    intro M w
    have step := (local_iff _ _).mp h M w
    simpa [Holds, assertion] using step
  · exact fun d => atomBoxInvalid (sound d (by simp))
