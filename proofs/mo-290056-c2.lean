import OMAStatements.S_mo_290056_c2

open OMA.S_mo_290056_c2

private theorem event_eq {a b : Event} (h : priority a = priority b) : a = b := by
  cases a <;> cases b <;> simp [priority] at * <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_290056_c2.main := by
  classical
  constructor
  · rintro p ⟨b,hb⟩
    constructor
    · rintro ⟨k,hk,N,hN⟩ i hi
      obtain ⟨m,hm,he⟩ := hi N
      specialize hN m hm
      rw [he] at hN
      simp only [priority] at hN
      refine ⟨k-1, by omega, fun n => ?_⟩
      obtain ⟨t,ht,he'⟩ := hk n
      exact ⟨t,ht,event_eq (by rw [he']; simp only [priority]; omega)⟩
    · intro h
      let P := fun k : ℕ => ∃ n, ∀ m ≥ n, priority (p m) ≤ k
      have ex : ∃ k, P k := ⟨b,0,fun m _ => hb m⟩
      let d := Nat.find ex
      have hd : P d := Nat.find_spec ex
      obtain ⟨N,hN⟩ := hd
      have freq : ∀ n, ∃ m ≥ n, priority (p m) = d := by
        intro n
        by_contra! hn
        have small : ∀ m ≥ max n N, priority (p m) < d := by
          intro m hm
          exact lt_of_le_of_ne (hN m (le_of_max_le_right hm)) (hn m (le_of_max_le_left hm))
        have pos := small _ (le_refl _)
        have lt : d ≤ d-1 := Nat.find_min' ex
          (show P (d-1) from ⟨max n N,fun m hm => Nat.le_sub_one_of_lt (small m hm)⟩)
        omega
      obtain ⟨t,_,ht⟩ := freq 0
      have recE : Recurs p (p t) := by
        intro n
        obtain ⟨m,hm,he⟩ := freq n
        exact ⟨m,hm,event_eq (he.trans ht.symm)⟩
      have evenD : ∃ k, d = 2*k := by
        cases et : p t with
        | step => rw [et] at ht; exact ⟨0,ht.symm⟩
        | nu i => rw [et] at ht; simp only [priority] at ht; exact ⟨i+1,by omega⟩
        | mu i =>
          rw [et] at ht recE
          obtain ⟨j,hj,rj⟩ := h i recE
          obtain ⟨m,hm,he⟩ := rj N
          specialize hN m hm
          rw [he] at hN
          simp only [priority] at ht hN
          omega
      obtain ⟨k,hk⟩ := evenD
      exact ⟨k,hk ▸ freq,N,hk ▸ hN⟩
  · intro V S R x
    let F := body S R
    let T : Set V := {z | ¬ ∃ f : ℕ → V, f 0 = z ∧ ∀ n, R (f n) (f (n+1))}
    constructor
    · intro hx
      refine ⟨F.lfp_le_gfp hx, F.lfp_le (a := T) ?_ hx⟩
      intro z hz
      rintro ⟨f,rfl,hf⟩
      exact hz.2 _ (hf 0) ⟨fun n => f (n+1),rfl,fun n => hf (n+1)⟩
    · rintro ⟨hx,ht⟩
      by_contra hn
      let B := {z : V // z ∈ F.gfp ∧ z ∉ F.lfp}
      have next : ∀ z : B, ∃ w : B, R z.val w.val := by
        intro z
        have hz : z.val ∈ F F.gfp := by rw [F.map_gfp]; exact z.property.1
        by_contra h
        apply z.property.2
        apply (show F F.lfp ≤ F.lfp from le_of_eq F.map_lfp)
        refine ⟨hz.1,fun y hy => ?_⟩
        by_contra bad
        exact h ⟨⟨y,hz.2 y hy,bad⟩,hy⟩
      choose g hg using next
      let seq : ℕ → B := Nat.rec ⟨x,hx,hn⟩ (fun _ z => g z)
      exact ht ⟨fun n => (seq n).val,rfl,fun n => hg (seq n)⟩
