import OMAStatements.S_mo_228526_c2

namespace OMA.S_mo_228526_c2

variable {G E : Type} [Group G] {p : E → G} {A : Circle → E → E}
  {s : G → E} {m : E → E → E} {T : G → E → E}

lemma frameExtension [Group E] (π : E →* G) (hp : Function.Surjective π)
    (ι : Circle →* E) (hi : Function.Injective ι)
    (hk : ∀ e, π e = 1 ↔ e ∈ Set.range ι) (hc : ∀ z e, ι z * e = e * ι z) :
    ∃ s : G → E, Framed (⇑π) (fun z e => ι z * e) s ∧
      Extension (⇑π) (fun z e => ι z * e) s (· * ·) := by
  classical
  choose r hr using hp
  let t := fun x => if x = 1 then (1 : E) else r x
  have ht : t 1 = 1 := by simp [t]
  have ker (z) : π (ι z) = 1 := (hk _).mpr ⟨z,rfl⟩
  refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨mul_assoc, ?_, ?_, ?_, map_mul π, ?_⟩⟩
  · intro x
    by_cases h : x = 1 <;> simp [t,h,hr]
  · intro z e
    simp [ker]
  · intro e
    simp
  · intro z w e
    simp [mul_assoc]
  · intro e f h
    obtain ⟨z,hz⟩ := (hk (f * e⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
    refine ⟨z, by simp [hz], ?_⟩
    intro w hw
    apply hi
    rw [hz, eq_mul_inv_iff_mul_eq]
    exact hw
  · simp [ht]
  · simp [ht]
  · exact fun e => ⟨e⁻¹, by simp [ht]⟩
  · intro z e
    simp [ht,hc z e]

omit [Group G] in
lemma free (B : Framed p A s) (e : E) {z w : Circle} (h : A z e = A w e) : z = w :=
  (B.torsor e (A w e) (B.vertical w e).symm).unique h rfl

omit [Group G] in
lemma coord (B : Framed p A s) (e : E) : ∃ z, A z (s (p e)) = e :=
  (B.torsor _ _ (B.section_eq (p e))).exists

lemma shift (M : Extension p A s m) (e f : E) (z : Circle) :
    m e (A z f) = A z (m e f) := by
  rw [← (M.central z f).1, ← M.assoc, (M.central z e).2,
      ← (M.central z e).1, M.assoc, (M.central z _).1]

lemma forward (B : Framed p A s) (M : Extension p A s m) :
    Connection p A s (fun g e => m e (s g)) := by
  constructor
  · intro g e
    rw [M.project, B.section_eq]
  · intro g z e
    rw [← (M.central z e).1, M.assoc, (M.central z _).1]
  · intro g
    obtain ⟨f,h,k⟩ := M.inverse (s g)
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun e => m e f, fun e => by simp only [M.assoc,h,M.right],
        fun e => by simp only [M.assoc,k,M.right]⟩
  · exact fun g => M.left _
  · exact M.right
  · intro g h
    obtain ⟨z,hz⟩ := (B.torsor (s (g*h)) (m (s g) (s h))
      (by rw [M.project, B.section_eq,B.section_eq,B.section_eq])).exists
    exact ⟨z, fun e => by rw [M.assoc, ← hz, shift M]⟩

lemma backward (B : Framed p A s) (C : Connection p A s T) :
    ∃! m, Extension p A s m ∧ ∀ g e, T g e = m e (s g) := by
  choose c hc using coord B
  let d := fun e f => A (c f) (T (p f) e)
  have formula (e z x) : d e (A z (s x)) = A z (T x e) := by
    have h := hc (A z (s x))
    rw [B.vertical,B.section_eq] at h
    unfold d
    rw [B.vertical,B.section_eq,free B _ h]
  have liftD (x e) : T x e = d e (s x) := by
    simpa only [B.unit] using (formula e 1 x).symm
  have leftD (e) : d (s 1) e = e := by
    unfold d
    rw [C.based,hc]
  have rightD (e) : d e (s 1) = e := by rw [← liftD,C.identity]
  have assocD (a b f) : d (d a b) f = d a (d b f) := by
    obtain ⟨z,hz⟩ := coord B b
    obtain ⟨w,hw⟩ := coord B f
    generalize p b = x at hz
    generalize p f = y at hw
    obtain ⟨u,hu⟩ := C.projective x y
    have h := hu (s 1)
    rw [C.based,C.based] at h
    rw [← hz,← hw,formula,formula,C.equivariant,hu,formula,C.equivariant,h,
      B.action w z, B.action (w*z) u, B.action w z,B.action,formula]
  have invD (e) : ∃ f, d f e = s 1 := by
    obtain ⟨f,hf⟩ := (C.bijective (p e)).2 (A (c e)⁻¹ (s 1))
    exact ⟨f, by unfold d; rw [hf,B.action,mul_inv_cancel,B.unit]⟩
  refine ⟨d, ⟨⟨assocD,leftD,rightD,?_,?_,?_⟩,liftD⟩,?_⟩
  · intro e
    obtain ⟨f,hf⟩ := invD e
    obtain ⟨a,ha⟩ := invD f
    have he : a = e := by rw [← rightD a,← hf,← assocD,ha,leftD]
    exact ⟨f,he ▸ ha,hf⟩
  · intro e f
    unfold d
    rw [B.vertical,C.covers]
  · intro z e
    constructor
    · unfold d
      rw [C.equivariant,C.based,B.action,mul_comm,← B.action,hc]
    · rw [formula,C.identity]
  · rintro m' ⟨M,H⟩
    funext e f
    obtain ⟨z,hz⟩ := coord B f
    generalize p f = x at hz
    rw [← hz,shift M,formula,H]

def quarter : Circle := ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp [Metric.mem_sphere]⟩

lemma quarter_ne : quarter * quarter ≠ 1 := by
  intro h
  have k := congrArg (fun z : Circle => (z : ℂ)) h
  change Complex.I * Complex.I = 1 at k
  rw [Complex.I_mul_I] at k
  norm_num at k

lemma wilson (B : Framed p A s) (C : Connection p A s T) :
    ∃! θ : G → G → Circle, (∀ x g, T g (s x) = A (θ x g) (s (x*g))) ∧
      ∀ l : List G, l.prod = 1 → ∀ z, Holonomy p A T l z ↔ z = integral θ 1 l := by
  have existsθ (x g : G) : ∃ z, A z (s (x*g)) = T g (s x) :=
    (B.torsor _ _ (by rw [C.covers,B.section_eq,B.section_eq])).exists
  choose θ H using existsθ
  have path (l : List G) (x : G) (w : Circle) :
      transport T l (A w (s x)) = A (w * integral θ x l) (s (x*l.prod)) := by
    induction l generalizing x w with
    | nil => simp [transport,integral]
    | cons g l ih =>
      rw [transport,C.equivariant,← H,B.action,ih,integral,List.prod_cons,
        mul_assoc,mul_assoc]
  refine ⟨θ,⟨fun x g => (H x g).symm,?_⟩,?_⟩
  · intro l hl z
    constructor
    · intro h
      have k := path l 1 1
      rw [B.unit,hl,one_mul,one_mul,h _ (B.section_eq 1)] at k
      exact free B _ k
    · rintro rfl e he
      obtain ⟨w,hw⟩ := (B.torsor (s 1) e ((B.section_eq 1).trans he.symm)).exists
      rw [← hw,path,hl,one_mul,B.action,mul_comm]
  · rintro φ ⟨h,_⟩
    funext x g
    exact free B _ ((h x g).symm.trans (H x g).symm)

lemma changeFrame (B : Framed p A s) (M : Extension p A s m) (g : G) (hg : g ≠ 1) :
    ∃ ρ : G → Circle, ρ 1 = 1 ∧ Framed p A (fun x => A (ρ x) (s x)) ∧
      Extension p A (fun x => A (ρ x) (s x)) m ∧
      ∃ z w, z ≠ w ∧ Holonomy p A (fun h e => m e (s h)) [g,g⁻¹] z ∧
        Holonomy p A (fun h e => m e (A (ρ h) (s h))) [g,g⁻¹] w := by
  classical
  let ρ := fun x : G => if x = 1 then (1 : Circle) else quarter
  have h1 : ρ 1 = 1 := by simp [ρ]
  have hs : A (ρ 1) (s 1) = s 1 := by rw [h1,B.unit]
  refine ⟨ρ,h1,⟨fun x => (B.vertical _ _).trans (B.section_eq x),
    B.vertical,B.unit,B.action,B.torsor⟩,⟨M.assoc,?_,?_,?_,M.project,?_⟩,?_⟩
  · rw [hs]; exact M.left
  · rw [hs]; exact M.right
  · rw [hs]; exact M.inverse
  · rw [hs]; exact M.central
  · have C := forward B M
    obtain ⟨z,hz⟩ := C.projective g g⁻¹
    have loop (e) : m (m e (s g)) (s g⁻¹) = A z e := by
      simpa only [mul_inv_cancel,M.right] using hz e
    refine ⟨z,quarter * quarter * z,?_,fun e _ => loop e,?_⟩
    · intro h
      exact quarter_ne (mul_right_cancel (h.symm.trans (one_mul z).symm))
    · intro e _
      change m (m e (A (ρ g) (s g))) (A (ρ g⁻¹) (s g⁻¹)) = _
      rw [shift M,shift M,C.equivariant,loop,B.action,B.action]
      simp [ρ,hg]

end OMA.S_mo_228526_c2

open OMA.S_mo_228526_c2

theorem OMA.solution : type_of% @OMA.S_mo_228526_c2.main := by
  refine ⟨fun π hp ι hi hk hc => frameExtension π hp ι hi hk hc, ?_⟩
  intro G E inst p A s B
  refine ⟨?_,fun _ C => backward B C,fun _ C => wilson B C,
    fun _ M => changeFrame B M⟩
  intro m M
  refine ⟨_,⟨forward B M,fun _ _ => rfl⟩,?_⟩
  rintro T ⟨_,h⟩
  exact funext fun g => funext (h g)
