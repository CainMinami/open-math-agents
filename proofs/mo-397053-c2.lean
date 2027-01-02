import OMAStatements.S_mo_397053_c2

open OMA.S_mo_397053_c2

private theorem slide {X : Type} {n : ℕ} (f : State X n → X)
    (v : ℕ → State X n) (hv : ∀ t, v (t + 1) = step f (v t)) (t : ℕ) :
    window n (fun k => v k 0) t = v t := by
  funext i
  obtain ⟨i, hi⟩ := i
  change v (t + i) 0 = v t ⟨i, hi⟩
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [show t + (i + 1) = t + 1 + i by omega, ih (t + 1) (by omega), hv]
    simp [step, show i < n by omega]

private theorem advance {X : Type} {n : ℕ} (f : State X n → X)
    (u : ℕ → X) (hu : ∀ t, u (t + (n + 1)) = f (window n u t)) (t : ℕ) :
    step f (window n u t) = window n u (t + 1) := by
  funext i
  unfold step
  split
  · change u (t + (i.val + 1)) = u (t + 1 + i.val)
    congr 1
    omega
  · rw [← hu]
    change u _ = u (t + 1 + i.val)
    congr 1
    omega

theorem OMA.solution : type_of% @OMA.S_mo_397053_c2.main := by
  intro X n
  constructor
  · intro f A
    ext y
    constructor
    · rintro ⟨x, hx, s, rfl⟩
      let v := fun t : ℕ => (step f)^[t] x
      have hv : ∀ t, v (t + 1) = step f (v t) :=
        fun t => Function.iterate_succ_apply' _ _ _
      refine ⟨fun k => v k 0, ?_, ?_, s, slide f v hv s⟩
      · rw [slide f v hv]
        exact hx
      · intro t
        rw [slide f v hv]
        have h := congrFun (slide f v hv (t + 1)) (Fin.last n)
        change v (t + 1 + n) 0 = v (t + 1) (Fin.last n) at h
        rw [hv t] at h
        change v (t + (n + 1)) 0 = f (v t)
        rw [show t + (n + 1) = t + 1 + n by omega, h]
        simp [step]
    · rintro ⟨u, hu, hr, t, rfl⟩
      refine ⟨window n u 0, hu, t, ?_⟩
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, advance f u hr]
  · intro g
    let e : X → State X n := fun x i => g^[i.val] x
    let f : State X n → X := fun z => g (z (Fin.last n))
    have he : ∀ x, step f (e x) = e (g x) := by
      intro x
      funext i
      unfold step
      split
      · exact Function.iterate_succ_apply g i.val x
      · have hi : i.val = n := by omega
        change g (g^[n] x) = g^[i.val] (g x)
        rw [hi, ← Function.iterate_succ_apply' g n x, Function.iterate_succ_apply]
    refine ⟨f, e, fun x y h => congrFun h 0, he, ?_⟩
    intro B
    have iter (x : X) (t : ℕ) : (step f)^[t] (e x) = e (g^[t] x) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, he, Function.iterate_succ_apply']
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, t, rfl⟩
      exact ⟨_, ⟨x, hx, t, rfl⟩, (iter x t).symm⟩
    · rintro ⟨_, ⟨x, hx, t, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, t, iter x t⟩
