import OMAStatements.S_mo_231753_c2

open OMA.S_mo_231753_c2

namespace Counterexample

abbrev A : V := (5,0,0)
abbrev B : V := (0,5,0)
abbrev C : V := (0,0,5)
abbrev P : V := (1,1,3)
abbrev Q : V := (2,2,1)

def fan : List Cone := [(P,B,C), (A,P,C), (Q,B,P), (A,Q,P), (A,B,Q)]

private theorem chart : resolution 5 1 1 3 fan := by
  refine ⟨?_, ?_, ?_⟩
  · have ha : junior 5 1 1 3 A := ⟨by unfold orthant A; decide, rfl, 0, by decide⟩
    have hb : junior 5 1 1 3 B := ⟨by unfold orthant B; decide, rfl, 0, by decide⟩
    have hc : junior 5 1 1 3 C := ⟨by unfold orthant C; decide, rfl, 0, by decide⟩
    have hp : junior 5 1 1 3 P := ⟨by unfold orthant P; decide, rfl, 1, by decide⟩
    have hq : junior 5 1 1 3 Q := ⟨by unfold orthant Q; decide, rfl, 2, by decide⟩
    simp [fan, rays, ha, hb, hc, hp, hq]
    all_goals decide
  · simp [fan, List.pairwise_cons]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    exact ⟨(-1,1,0), by decide⟩
    exact ⟨(-3,0,1), by decide⟩
    exact ⟨(-4,1,1), by decide⟩
    exact ⟨(-1,0,1), by decide⟩
    exact ⟨(1,-4,1), by decide⟩
    exact ⟨(0,-3,1), by decide⟩
    exact ⟨(0,-1,1), by decide⟩
    exact ⟨(-1,1,0), by decide⟩
    exact ⟨(-1,0,2), by decide⟩
    exact ⟨(0,-1,2), by decide⟩
  · rintro ⟨x,y,z⟩ h
    simp [orthant] at h
    simp [fan, containsPoint, det, A, B, C, P, Q]
    omega

private theorem classify (u : V) (hu : junior 5 1 1 3 u) :
    u ∈ [A,B,C,P,Q] := by
  obtain ⟨x,y,z⟩ := u
  simp [junior, orthant] at hu
  obtain ⟨⟨hx,hy,hz⟩, hsum, j, h₁, h₂, h₃⟩ := hu
  have hxy : 5 ∣ x - y := by
    rw [show x - y = (x - j) - (y - j) by ring]
    exact dvd_sub h₁ h₂
  have hxz : 5 ∣ z - 3*x := by
    rw [show z - 3*x = (z - j*3) - 3*(x - j) by ring]
    exact dvd_sub h₃ (dvd_mul_of_dvd_right h₁ 3)
  clear h₁ h₂ h₃ j
  have xmax : x ≤ 5 := by omega
  simp [A,B,C,P,Q]
  interval_cases x <;> omega

set_option maxHeartbeats 800000 in
private theorem obstruction (σ : Cone) (h : ∀ u ∈ rays σ, junior 5 1 1 3 u)
    (hd : det σ.1 σ.2.1 σ.2.2 = 5*5) (hs : smoothAbove σ)
    (hx : containsPoint σ (1,1,1)) : False := by
  obtain ⟨u,v,w⟩ := σ
  simp [rays] at h
  have hu := classify u h.1
  have hv := classify v h.2.1
  have hw := classify w h.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
  revert hd hs hx
  rcases hu with rfl|rfl|rfl|rfl|rfl <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl <;>
    rcases hw with rfl|rfl|rfl|rfl|rfl <;>
    unfold smoothAbove containsPoint <;> decide

theorem negative : ¬ (type_of% @OMA.S_mo_231753_c2.main) := by
  intro claim
  obtain ⟨F, ⟨valid, _, cover⟩, smooth⟩ :=
    claim 5 1 1 3 (by decide) rfl (by exact isCoprime_one_right)
      (by exact isCoprime_one_right) ⟨-1, 2, by norm_num⟩ ⟨fan, chart⟩
  obtain ⟨σ, hσ, hx⟩ := cover (1,1,1) (by unfold orthant; decide)
  exact obstruction σ (valid σ hσ).1 (valid σ hσ).2 (smooth σ hσ) hx

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231753_c2.main) :=
  Counterexample.negative
