import OMAStatements.S_mo_105002_c2

open OMA.S_mo_105002_c2

private theorem polySub {p q : F} (hp : QPlanePoly p) (hq : QPlanePoly q) : QPlanePoly (p - q) := by
  have e : p - q = p + C (-1) * q := by
    funext z
    simp [C, sub_eq_add_neg]
  rw [e]
  exact hp.add ((QPlanePoly.const _).mul hq)

private theorem kernelAt (z : H × H) :
    Admissible {p : F | QPlanePoly p ∧ p z = 0} where
  inside _ h := h.1
  zero := ⟨QPlanePoly.const 0, rfl⟩
  sub hp hq := ⟨polySub hp.1 hq.1, by simp [hp.2, hq.2]⟩
  left hp hq := ⟨hp.mul hq.1, by simp [hq.2]⟩
  right hp hq := ⟨hp.1.mul hq, by simp [hp.2]⟩
  proper h := one_ne_zero (α := H) h.2
  repr p hp := ⟨p z, polySub hp (.const _), sub_self (p z)⟩

private theorem classify {I : Set F} (h : Admissible I) :
    ∃ z : H × H, ∀ p, QPlanePoly p → (p ∈ I ↔ p z = 0) := by
  obtain ⟨a, ha⟩ := h.repr _ .x
  obtain ⟨b, hb⟩ := h.repr _ .y
  let z := (a,b)
  have plus {u v : F} (hu : u ∈ I) (hv : v ∈ I) : u + v ∈ I := by
    simpa using h.sub hu (h.sub h.zero hv)
  have red : ∀ p, QPlanePoly p → p - C (p z) ∈ I := by
    intro p hp
    induction hp with
    | const c => change C c - C c ∈ I; rw [sub_self]; exact h.zero
    | x => exact ha
    | y => exact hb
    | @add u v hu hv iu iv =>
      have e : u + v - C ((u + v) z) = (u - C (u z)) + (v - C (v z)) := by
        change u + v - (C (u z) + C (v z)) = _
        abel
      rw [e]
      exact plus iu iv
    | @mul u v hu hv iu iv =>
      have e : u * v - C ((u * v) z) =
          (u - C (u z)) * v + C (u z) * (v - C (v z)) := by
        change u * v - C (u z) * C (v z) = _
        rw [sub_mul, mul_sub]
        abel
      rw [e]
      exact plus (h.right iu hv) (h.left (.const _) iv)
  refine ⟨z, fun p hp => ⟨fun hi => ?_, fun he => ?_⟩⟩
  · have hc : C (p z) ∈ I := by simpa using h.sub hi (red p hp)
    by_contra hn
    apply h.proper
    have e : C ((p z)⁻¹) * C (p z) = (1 : F) := by
      funext t
      exact inv_mul_cancel₀ hn
    rw [← e]
    exact h.left (.const _) hc
  · have r := red p hp
    rw [he, show C 0 = (0 : F) from rfl, sub_zero] at r
    exact r

theorem OMA.solution : type_of% @OMA.S_mo_105002_c2.main := by
  intro p q hp hq
  constructor
  · intro eq I h
    obtain ⟨z, hz⟩ := classify h
    rw [hz p hp, hz q hq]
    exact Set.ext_iff.mp eq z
  · intro h
    ext z
    simpa [hp, hq] using h _ (kernelAt z)
