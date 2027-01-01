import OMAStatements.S_mo_444650_c2
open OMA.S_mo_444650_c2

private lemma pull {X : Set V} {Y : Set W} (G : Y → X)
    (hg : ∀ i, Poly (ps Y) (fun q => (G q).val i))
    {f} (h : Poly (xs X) f) : Poly (ps Y) (fun q => f (G q)) := by
  induction h with
  | coord f hf => obtain ⟨i,rfl⟩ := hf; exact hg i
  | const c => exact .const c
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b

private lemma incidence {X : Set V} (h : SmoothCurve X) {x : X}
    (hx : x.val ≠ 0) {p : W} (hp : Gauss X x p)
    {u} (hu : u ∈ tangent X x) (k i j : Fin 4) :
    u k * p i j - u i * p k j + u j * p k i = 0 := by
  obtain ⟨v,_,e⟩ := (h.2.2.2.2 x hx).2
  obtain ⟨_,w,hw,rfl⟩ := hp
  rw [e] at hu hw
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hw
  simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma decomp {X : Set V} {Y : Set W} (h : SmoothCurve X)
    (iso : GaussIso X Y) (p : Y) (hp : p.val ≠ 0)
    (D : (Y → ℂ) → ℂ) (hd : AtPoint (ps Y) p D) :
    ∃ x v : V, (fun i j => D (fun q => q.val i j)) = wedge x v := by
  obtain ⟨G,hg,hx,H⟩ := iso.2.2 p hp
  let u : V := fun i => D (fun q => (G q).val i)
  have hu : u ∈ tangent X (G p) := by
    refine ⟨fun f => D (fun q => f (G q)), ?_, rfl⟩
    exact ⟨hd.constant, fun hf hj => hd.add (pull G hg hf) (pull G hg hj),
      fun hf hj => hd.sub (pull G hg hf) (pull G hg hj),
      fun hf hj => hd.mul (pull G hg hf) (pull G hg hj)⟩
  have pc (i j) : Poly (ps Y) (fun q => q.val i j) := .coord _ ⟨i,j,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, (G p).val k ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  refine ⟨(G p).val, fun j => D (fun q => q.val k j) / (G p).val k, ?_⟩
  funext i j
  have eq : (fun q : Y => (G q).val k * q.val i j - (G q).val i * q.val k j +
      (G q).val j * q.val k i) = fun _ => (0 : ℂ) := by
    funext q
    by_cases a : q.val = 0
    · simp [a]
    by_cases b : (G q).val = 0
    · simp [b]
    obtain ⟨_,w,_,e⟩ := H q a b
    rw [e]
    unfold wedge
    ring
  have t := congrArg D eq
  rw [hd.add (((hg k).mul (pc i j)).sub ((hg i).mul (pc k j))) ((hg j).mul (pc k i)),
    hd.sub ((hg k).mul (pc i j)) ((hg i).mul (pc k j)),
    hd.mul (hg k) (pc i j), hd.mul (hg i) (pc k j), hd.mul (hg j) (pc k i),
    hd.constant] at t
  have s := incidence h hx (H p hp hx) hu k i j
  dsimp [u] at s
  dsimp [wedge]
  field_simp
  linear_combination t - s

theorem OMA.solution : type_of% @OMA.S_mo_444650_c2.main := by
  intro X h iso w hw
  have pc (i j : Fin 4) : Poly {f | ∃ i j, f = fun p : W => p i j}
      (fun p : W => p i j) := .coord _ ⟨i,j,rfl⟩
  constructor
  · intro i j
    apply hw _ ((pc i j).add (pc j i))
    rintro _ ⟨p,hp,D,hd,rfl⟩
    rw [show (fun i j => D (fun q => q.val i j)) = _ from (decomp h iso p hp D hd).choose_spec.choose_spec]
    unfold wedge
    ring
  · apply hw _ ((((pc 0 1).mul (pc 2 3)).sub ((pc 0 2).mul (pc 1 3))).add
      ((pc 0 3).mul (pc 1 2)))
    rintro _ ⟨p,hp,D,hd,rfl⟩
    obtain ⟨x,v,e⟩ := decomp h iso p hp D hd
    rw [e]
    unfold wedge
    ring
