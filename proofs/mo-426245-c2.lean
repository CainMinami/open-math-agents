import OMAStatements.S_mo_426245_c2

/-!
The collapse argument uses identity (P) of user582761 on MathOverflow 426245.
To certify generic definedness, propagate rational coordinates from one
regular configuration and use analytic continuation on affine lines.
-/
open OMA.S_mo_426245_c2 OMA.S_mo_426245_c2.Term
open Filter Topology
namespace OrthProof
noncomputable section

def Large (w : Env) (P : Env → Prop) : Prop :=
  ∃ U : Set Env, IsOpen U ∧ Dense U ∧ w ∈ U ∧ ∀ x ∈ U, P x

variable {w : Env} {P Q : Env → Prop}

lemma Large.atW (h : Large w P) : P w := by
  obtain ⟨_,_,_,hw,h⟩ := h
  exact h _ hw

lemma Large.imp (h : Large w P) (k : ∀ x, P x → Q x) : Large w Q := by
  obtain ⟨U,o,d,m,h⟩ := h
  exact ⟨U,o,d,m,fun x hx => k x (h x hx)⟩

lemma Large.both (h : Large w P) (k : Large w Q) : Large w (fun x => P x ∧ Q x) := by
  obtain ⟨U,o,d,m,h⟩ := h
  obtain ⟨V,p,e,n,k⟩ := k
  exact ⟨U ∩ V,o.inter p,d.inter_of_isOpen_left e o,⟨m,n⟩,fun x hx =>
    ⟨h x hx.1,k x hx.2⟩⟩

def Reg (f : Env → ℝ) : Prop := Continuous f ∧
  ∀ x y : Env, ∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ => f (x + s • y)) t

variable {f g : Env → ℝ}

lemma Reg.add (a : Reg f) (b : Reg g) : Reg (fun x => f x + g x) :=
  ⟨a.1.add b.1,fun x y t => (a.2 x y t).add (b.2 x y t)⟩
lemma Reg.mul (a : Reg f) (b : Reg g) : Reg (fun x => f x * g x) :=
  ⟨a.1.mul b.1,fun x y t => (a.2 x y t).mul (b.2 x y t)⟩
lemma Reg.neg (a : Reg f) : Reg (fun x => -f x) :=
  ⟨a.1.neg,fun x y t => (a.2 x y t).neg⟩

lemma Reg.nz (a : Reg f) (h : f w ≠ 0) : Large w (fun x => f x ≠ 0) := by
  refine ⟨{x | f x ≠ 0},isOpen_ne_fun a.1 continuous_const,?_,h,fun _ hx => hx⟩
  rw [dense_iff_inter_open]
  rintro U o ⟨x,hx⟩
  by_contra hn
  have hc : Continuous (fun s : ℝ => x + s • (w - x)) := by fun_prop
  have he : (fun s : ℝ => f (x + s • (w - x))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(o.preimage hc).mem_nhds (x := (0 : ℝ)) (by simpa using hx)] with s hs
    exact Classical.byContradiction fun hh => hn ⟨_,hs,hh⟩
  have ha : AnalyticOnNhd ℝ (fun s : ℝ => f (x + s • (w - x))) Set.univ :=
    fun t _ => a.2 _ _ t
  have eq := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
  apply h
  simpa using congrFun eq 1

def RatAt (u : Env) (F : Env → ℝ) : Prop :=
  ∃ p q : Env → ℝ, Reg p ∧ Reg q ∧ Large u (fun x => q x ≠ 0 ∧ F x = p x / q x)

lemma Reg.rat (a : Reg f) : RatAt w f :=
  ⟨f,fun _ => 1,a,⟨continuous_const,fun _ _ _ => analyticAt_const⟩,
    Set.univ,isOpen_univ,dense_univ,Set.mem_univ _,fun _ _ => ⟨one_ne_zero,(div_one _).symm⟩⟩

lemma RatAt.nz (a : RatAt w f) (h : f w ≠ 0) : Large w (fun x => f x ≠ 0) := by
  obtain ⟨p,q,hp,_,k⟩ := a
  have n : p w ≠ 0 := fun e => h (by rw [k.atW.2,e,zero_div])
  exact (k.both (hp.nz n)).imp fun x hx => hx.1.2.symm ▸ div_ne_zero hx.2 hx.1.1

lemma RatAt.add (a : RatAt w f) (b : RatAt w g) : RatAt w (fun x => f x + g x) := by
  obtain ⟨p,q,hp,hq,k⟩ := a
  obtain ⟨r,s,hr,hs,l⟩ := b
  refine ⟨_,_,(hp.mul hs).add (hr.mul hq),hq.mul hs,(k.both l).imp ?_⟩
  rintro x ⟨⟨u,e⟩,v,d⟩
  exact ⟨mul_ne_zero u v,by dsimp only; rw [e,d]; field_simp⟩

lemma RatAt.neg (a : RatAt w f) : RatAt w (fun x => -f x) := by
  obtain ⟨p,q,hp,hq,k⟩ := a
  exact ⟨_,_,hp.neg,hq,k.imp fun x hx => ⟨hx.1,by dsimp only; rw [hx.2,neg_div]⟩⟩

lemma RatAt.sub (a : RatAt w f) (b : RatAt w g) : RatAt w (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

lemma RatAt.mul (a : RatAt w f) (b : RatAt w g) : RatAt w (fun x => f x * g x) := by
  obtain ⟨p,q,hp,hq,k⟩ := a
  obtain ⟨r,s,hr,hs,l⟩ := b
  refine ⟨_,_,hp.mul hr,hq.mul hs,(k.both l).imp ?_⟩
  rintro x ⟨⟨u,e⟩,v,d⟩
  exact ⟨mul_ne_zero u v,by dsimp only; rw [e,d,div_mul_div_comm]⟩

lemma RatAt.div (a : RatAt w f) (b : RatAt w g) (h : g w ≠ 0) :
    RatAt w (fun x => f x / g x) := by
  obtain ⟨p,q,hp,hq,k⟩ := a
  obtain ⟨r,s,hr,hs,l⟩ := b
  have n : r w ≠ 0 := fun e => h (by rw [l.atW.2,e,zero_div])
  refine ⟨_,_,hp.mul hs,hq.mul hr,((k.both l).both (hr.nz n)).imp ?_⟩
  rintro x ⟨⟨⟨u,e⟩,v,d⟩,z⟩
  exact ⟨mul_ne_zero u z,by dsimp only; rw [e,d]; field_simp⟩

def RP (u : Env) (F : Env → Pt) :=
  RatAt u (fun x => (F x).1) ∧ RatAt u (fun x => (F x).2)

variable {A B C : Env → Pt}

lemma RP.sub (a : RP w A) (b : RP w B) : RP w (fun x => A x - B x) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩
lemma RP.rotated (a : RP w A) : RP w (fun x => rot (A x)) :=
  ⟨a.2.neg,a.1⟩
lemma RP.inner (a : RP w A) (b : RP w B) : RatAt w (fun x => dot (A x) (B x)) :=
  (a.1.mul b.1).add (a.2.mul b.2)

lemma regularTerm (t : Term) (h : definedAt w t) :
    RP w (fun x => val x t) ∧ Large w (fun x => definedAt x t) := by
  induction t with
  | var i =>
    refine ⟨⟨Reg.rat ?_,Reg.rat ?_⟩,Set.univ,isOpen_univ,dense_univ,Set.mem_univ _,fun _ _ => trivial⟩
    · exact ⟨(continuous_apply i).fst,fun x y _ =>
        analyticAt_const.add (analyticAt_id.mul analyticAt_const)⟩
    · exact ⟨(continuous_apply i).snd,fun x y _ =>
        analyticAt_const.add (analyticAt_id.mul analyticAt_const)⟩
  | op a b c ia ib ic =>
    rw [definedAt] at h
    obtain ⟨ra,ha⟩ := ia h.1
    obtain ⟨rb,hb⟩ := ib h.2.1
    obtain ⟨rc,hc⟩ := ic h.2.2.1
    have r := (ra.sub rb).rotated
    have d := r.inner (rb.sub rc)
    have k := ((ra.sub rc).inner (rb.sub rc)).div d h.2.2.2
    exact ⟨⟨rc.1.add (k.mul r.1),rc.2.add (k.mul r.2)⟩,
      ha.both (hb.both (hc.both (d.nz h.2.2.2)))⟩

lemma law {s t : Term} (hw : definedAt w s) (hv : definedAt w t)
    (eq : ∀ x, definedAt x s → definedAt x t → val x s = val x t) : T s t := by
  obtain ⟨U,o,d,_,k⟩ := (regularTerm s hw).2.both (regularTerm t hv).2
  apply Deriv.ax
  exact ⟨U,o,d,fun x hx => ⟨(k x hx).1,(k x hx).2,eq x (k x hx).1 (k x hx).2⟩⟩

lemma altC (a b c : Pt) : dot (orth a b c - c) (a - b) = 0 := by
  rw [orth,add_sub_cancel_left]
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rot]
  ring

lemma altA {a b c : Pt} (h : area a b c ≠ 0) :
    dot (orth a b c - a) (b - c) = 0 := by
  let r := dot (a - c) (b - c) / area a b c
  have e : r * area a b c = dot (a - c) (b - c) := div_mul_cancel₀ _ h
  change dot (c + r • rot (a - b) - a) (b - c) = 0
  simp only [area,dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
  linear_combination e

lemma unique {a b c p : Pt} (h : area a b c ≠ 0)
    (u : dot (p - c) (a - b) = 0) (v : dot (p - a) (b - c) = 0) :
    orth a b c = p := by
  have s := altC a b c
  have t := altA h
  generalize orth a b c = q at s t ⊢
  apply Prod.ext
  all_goals
    apply mul_left_cancel₀ h
    simp only [area,rot,dot,Prod.fst_sub,Prod.snd_sub] at u v s t ⊢
  · linear_combination (b.2-c.2) * (s-u) - (a.2-b.2) * (t-v)
  · linear_combination (a.1-b.1) * (t-v) - (b.1-c.1) * (s-u)

lemma invol {a b c : Pt} (h : area a b c ≠ 0) (k : area a b (orth a b c) ≠ 0) :
    orth a b (orth a b c) = c := by
  apply unique k
  all_goals
    have s := altC a b c
    have t := altA h
    generalize orth a b c = q at s t ⊢
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at s t ⊢
  · linear_combination -s
  · linear_combination t + s

lemma shift (a b d c : Pt) :
    ∃ r : ℝ, orth d (orth a b d) c = c + r • (a - b) := by
  let k := dot (a - d) (b - d) / area a b d
  have e : rot (d - orth a b d) = k • (a - b) := by
    change rot (d - (d + k • rot (a - b))) = _
    ext <;> simp [rot] <;> ring
  rw [orth,e,smul_smul]
  exact ⟨_,rfl⟩

lemma geom (a b c d e : Pt) :
    let p := orth e (orth a b e) c
    let q := orth d (orth a b d) p
    let h := orth c q a
    area a h b ≠ 0 → orth a h b = a := by
  intro p q h hn
  obtain ⟨r,hr⟩ := shift a b e c
  obtain ⟨s,hs⟩ := shift a b d p
  have eq : c - q = (-(r+s)) • (a-b) := by
    unfold q
    rw [hs,show p = _ from hr,neg_smul,add_smul]
    abel
  have u : dot (a - b) (a - h) = 0 := by
    unfold h
    rw [orth,eq]
    generalize dot (c - a) (q - a) / area c q a = z
    simp only [dot,rot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact unique hn u (by simp [dot])

def sample : Env
  | 0 => (0,0)
  | 1 => (4,0)
  | 2 => (1,2)
  | 3 => (2,3)
  | _ => (3,4)

def double (a b c : Term) := op a b (op a b c)
def stepT (a b d c : Term) := op d (op a b d) c
def lhs (a b c d e : Term) :=
  op a (op c (stepT a b d (stepT a b e c)) a) b

set_option maxHeartbeats 1200000 in
lemma P_law : T (lhs (var 0) (var 1) (var 2) (var 3) (var 4)) (var 0) := by
  apply law (w := sample)
  · norm_num [lhs,stepT,definedAt,val,sample,orth,area,rot,dot]
  · trivial
  · intro x hx _
    exact geom (x 0) (x 1) (x 2) (x 3) (x 4) hx.2.2.2

lemma I_law : T (double (var 0) (var 1) (var 2)) (var 2) := by
  apply law (w := sample)
  · norm_num [double,definedAt,val,sample,orth,area,rot,dot]
  · trivial
  · intro x hx _
    exact invol (a := x 0) (b := x 1) (c := x 2) hx.2.2.1.2.2.2 hx.2.2.2

lemma flip (a b c : Term) : T (op a b (op a b c)) c :=
  Deriv.inst (fun | 0 => a | 1 => b | _ => c) I_law

lemma collapse (a b : Term) : T b (op a (op a a a) a) := by
  have p : T (lhs a b a a a) a :=
    Deriv.inst (fun | 1 => b | _ => a) P_law
  have k : T (stepT a b a (stepT a b a a)) a := flip a (op a b a) a
  have l : T (op a (op a a a) b) a :=
    Deriv.trans (Deriv.congr (.refl a) (.congr (.refl a) (.symm k) (.refl a)) (.refl b)) p
  exact Deriv.trans (.symm (flip a (op a a a) b)) (.congr (.refl a) (.refl _) l)

end
end OrthProof

theorem OMA.solution : type_of% @OMA.S_mo_426245_c2.main := by
  refine ⟨{(var 0,var 1)},Set.finite_singleton _,fun x y => ⟨fun _ => ?_,fun _ => ?_⟩⟩
  · exact Deriv.inst (fun | 0 => x | _ => y)
      (Deriv.ax (x := var 0) (y := var 1) (Set.mem_singleton _))
  · exact Deriv.trans (OrthProof.collapse x x) (.symm (OrthProof.collapse x y))
