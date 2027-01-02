import OMAStatements.S_mo_96494_c2

open OMA.S_mo_96494_c2

namespace Discharge

variable {G : Plane} {s t : G.V} {r : ℕ} {A : Set Pass}

private theorem relax {a b : G.V → Prop} (h : ∀ v, a v → b v)
    (paths : G.Local s t a) : G.Local s t b := by
  have step (x y : G.V) (p : G.Short a x y) : G.Short b x y := by
    rcases p with e | e | ⟨w, xw, wy, hw⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨w, xw, wy, h w hw⟩)
  exact fun v => ⟨step v s (paths v).1, step v t (paths v).2⟩

private theorem castEight (n : ℕ) : (n : WithTop ℕ) ≤ 8 ↔ n ≤ 8 := by
  rw [← WithTop.coe_ofNat (α := ℕ) 8]
  exact WithTop.coe_le_coe (a := (8 : ℕ)) (b := n)

/-- 从每个被接受的 pass 中只选一个对齐见证，允许存在其他对齐方式。 -/
private theorem readRule (R : Rule G r s t) (h : ∀ P, P ∈ A ↔ R.obeys P) :
    ∃ D : ↥A → G.V → ℕ,
      (∀ p, Fits G r s t p.val (D p)) ∧
      (∀ d, Samples D d → G.Local s t (fun w => d w ≤ 8)) ∧
      (∀ P d, Fits G r s t P d → BetweenSamples D d → P ∈ A) := by
  have pick (p : ↥A) : ∃ d, Fits G r s t p.val d ∧
      ∀ v, R.β v ≤ d v ∧ (d v : WithTop ℕ) ≤ R.δ v := (h p.val).mp p.property
  choose D fit bounds using pick
  refine ⟨D, fit, ?_, ?_⟩
  · intro d hd
    refine relax ?_ R.paths
    intro w hw
    obtain ⟨p, e⟩ := hd w
    rw [e]
    exact (castEight _).mp ((bounds p w).2.trans hw)
  · intro P d hp hd
    refine (h P).mpr ⟨d, hp, ?_⟩
    intro v
    obtain ⟨⟨p, lo⟩, q, hi⟩ := hd v
    exact ⟨(bounds p v).1.trans lo,
      (WithTop.coe_le_coe.mpr hi).trans (bounds q v).2⟩

/-- 自然数离散，所以任何不超过上确界的有限值都能被某个样本达到或超过。 -/
private theorem upperWitness {ι : Type} (i : ι) (f : ι → ℕ) (n : ℕ)
    (hn : (n : WithTop ℕ) ≤ ⨆ j, (f j : WithTop ℕ)) : ∃ j, n ≤ f j := by
  cases n with
  | zero => exact ⟨i, Nat.zero_le _⟩
  | succ k =>
    by_contra! h
    have bound : (⨆ j, (f j : WithTop ℕ)) ≤ (k : WithTop ℕ) :=
      iSup_le fun j => WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (h j))
    exact (Nat.not_succ_le_self k) (WithTop.coe_le_coe.mp (hn.trans bound))

/-- 同时选出各顶点超过 8 的见证（若有）。在这个样本上找到的路径
对全部转移的逐点上确界都有效，即使有的顶点度数无界。 -/
private theorem uniformPaths (D : ↥A → G.V → ℕ) (p₀ : ↥A)
    (paths : ∀ d, Samples D d → G.Local s t (fun w => d w ≤ 8)) :
    G.Local s t (fun w => (⨆ p, (D p w : WithTop ℕ)) ≤ 8) := by
  classical
  have pick (w : G.V) : ∃ p, D p w ≤ 8 → ∀ q, D q w ≤ 8 := by
    by_cases h : ∀ q, D q w ≤ 8
    · exact ⟨p₀, fun _ => h⟩
    · push Not at h
      obtain ⟨p, hp⟩ := h
      exact ⟨p, fun le => (not_le.mpr hp le).elim⟩
  choose f hf using pick
  have sample : Samples D (fun w => D (f w) w) := fun w => ⟨f w, rfl⟩
  exact relax (fun w hw => iSup_le fun q => (castEight _).mpr (hf w hw q))
    (paths _ sample)

private theorem buildRule (near : G.Near) (del : ∀ v, G.countAfter v = 1)
    (pos : 0 < r) (edge : G.Adj s t) (p₀ : ↥A) (D : ↥A → G.V → ℕ)
    (fit : ∀ p, Fits G r s t p.val (D p))
    (paths : ∀ d, Samples D d → G.Local s t (fun w => d w ≤ 8))
    (closed : ∀ P d, Fits G r s t P d → BetweenSamples D d → P ∈ A) :
    ∃ R : Rule G r s t, ∀ P, P ∈ A ↔ R.obeys P := by
  let lo := fun v => sInf (Set.range fun p => D p v)
  let hi := fun v => ⨆ p, (D p v : WithTop ℕ)
  have lower (p : ↥A) (v : G.V) : lo v ≤ D p v :=
    Nat.sInf_le (s := Set.range fun q => D q v) ⟨p, rfl⟩
  have upper (p : ↥A) (v : G.V) : (D p v : WithTop ℕ) ≤ hi v :=
    le_iSup (fun q => (D q v : WithTop ℕ)) p
  have ord (v : G.V) : (lo v : WithTop ℕ) ≤ hi v :=
    (WithTop.coe_le_coe.mpr (lower p₀ v)).trans (upper p₀ v)
  refine ⟨⟨lo, hi, near, del, ord, pos, edge, uniformPaths D p₀ paths⟩, ?_⟩
  intro P
  constructor
  · intro hP
    let p : ↥A := ⟨P, hP⟩
    exact ⟨D p, fit p, fun v => ⟨lower p v, upper p v⟩⟩
  · rintro ⟨d, hd, bounds⟩
    refine closed P d hd ?_
    intro v
    have att : lo v ∈ Set.range (fun p => D p v) :=
      Nat.sInf_mem ⟨D p₀ v, p₀, rfl⟩
    obtain ⟨p, hp⟩ := att
    exact ⟨⟨p, hp.le.trans (bounds v).1⟩,
      upperWitness p₀ (fun q => D q v) (d v) (bounds v).2⟩

private theorem emptyRule (near : G.Near) (del : ∀ v, G.countAfter v = 1)
    (pos : 0 < r) (edge : G.Adj s t) (paths : G.Local s t (fun _ => True))
    (empty : ¬ A.Nonempty) :
    ∃ R : Rule G r s t, ∀ P, P ∈ A ↔ R.obeys P := by
  have short : G.Local s t (fun _ => (0 : WithTop ℕ) ≤ 8) :=
    relax (fun _ _ => (castEight 0).mpr (Nat.zero_le _)) paths
  refine ⟨⟨fun _ => 0, fun _ => 0, near, del, fun _ => le_rfl, pos, edge, short⟩, ?_⟩
  intro P
  constructor
  · exact fun h => (empty ⟨P, h⟩).elim
  · rintro ⟨d, ⟨_, _, f, _, _, _, _, _, values⟩, bounds⟩
    have low := (P.config.2.2.1 (f s)).1
    rw [values s] at low
    have high : d s ≤ 0 := WithTop.coe_le_coe.mp (bounds s).2
    exact (show ¬ (5 : ℕ) ≤ 0 by decide) (low.trans high) |>.elim

end Discharge

open Discharge

theorem OMA.solution : type_of% @OMA.S_mo_96494_c2.main := by
  intro G r s t A
  constructor
  · rintro ⟨R, h⟩
    exact ⟨R.near, R.deletion, R.positive, R.edge,
      relax (fun _ _ => True.intro) R.paths, readRule R h⟩
  · rintro ⟨near, del, pos, edge, short, D, fit, paths, closed⟩
    by_cases h : A.Nonempty
    · obtain ⟨P, hp⟩ := h
      exact buildRule near del pos edge ⟨P, hp⟩ D fit paths closed
    · exact emptyRule near del pos edge short h
