import OMAStatements.S_mo_139639_c2
open OMA.S_mo_139639_c2
namespace StripProof

def Fits (l u : ℤ) (a b c d : ℝ) (p : Pt) : Prop :=
  l ≤ p.1 ∧ p.1 ≤ u ∧ a*p.1+b < p.2 ∧ (p.2 : ℝ) < c*p.1+d

def Good (n : ℕ) (F : Search) : Prop :=
  ∀ (l u : ℤ) (a b c d : ℝ), u-l ≤ (2:ℤ)^n+1 →
  ∀ x y : ℤ, Fits l u a b c d (x,y) → Fits l u a b c d (F l u a b c d)

lemma above (a b : ℝ) (x : ℤ) : a*x+b < (bottom a b x : ℝ) := by
  simp only [bottom, Int.cast_add, Int.cast_one]
  exact Int.lt_floor_add_one _

lemma leastY {a b : ℝ} {x y : ℤ} (h : a*x+b < y) : (bottom a b x : ℝ) ≤ y := by
  exact_mod_cast (show bottom a b x ≤ y from by
    unfold bottom
    have := Int.floor_lt.mpr h
    omega)

lemma base : Good 0 (search 0) := by
  intro l u a b c d hw x y h
  rcases h with ⟨hl,hu,hb,ht⟩
  have ok := lt_of_le_of_lt (leastY hb) ht
  simp only [pow_zero] at hw
  rw [search]
  dsimp only
  split
  · exact ⟨le_rfl, hl.trans hu, above _ _ _, by assumption⟩
  split
  · exact ⟨hl.trans hu, le_rfl, above _ _ _, by assumption⟩
  · change l ≤ x at hl
    change x ≤ u at hu
    change (bottom a b x : ℝ) < c*x+d at ok
    have hx : x = l+1 := by
      by_cases e : x = l
      · subst x; contradiction
      by_cases e' : x = u
      · subst x; contradiction
      omega
    subst x
    exact ⟨hl,hu,above _ _ _,ok⟩

lemma reduce {n : ℕ} {F : Search} (ih : Good n F)
    (l u : ℤ) (a b c d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hw : u-l ≤ (2:ℤ)^(n+1)+1) (x y : ℤ) (h : Fits l u a b c d (x,y)) :
    Fits l u a b c d (step F l u a b c d) := by
  simp only [Fits] at h
  obtain ⟨hl,hu,hb,ht⟩ := h
  unfold step
  split
  · exact ⟨le_rfl, hl.trans hu, above _ _ _, by assumption⟩
  rename_i el
  split
  · exact ⟨hl.trans hu, le_rfl, above _ _ _, by assumption⟩
  rename_i eu
  replace el := le_of_not_gt el
  replace eu := le_of_not_gt eu
  have lx : (l:ℝ) ≤ x := by exact_mod_cast hl
  have xu : (x:ℝ) ≤ u := by exact_mod_cast hu
  have yl : bottom a b l ≤ y := by
    exact_mod_cast leastY (show a*l+b < (y:ℝ) by nlinarith)
  have cp : 0 < c := by
    have yl' : (bottom a b l : ℝ) ≤ y := by exact_mod_cast yl
    by_contra! hn
    nlinarith
  have yu : y ≤ bottom a b u - 1 := by
    have : (y:ℝ) < bottom a b u := by nlinarith
    have : y < bottom a b u := by exact_mod_cast this
    omega
  have ap : 0 < a := by
    by_contra! hn
    have e : a = 0 := by linarith
    simp [e,bottom] at yl yu
    omega
  rw [if_neg (show ¬ (a ≤ 0 ∨ c ≤ 0) by exact not_or.mpr ⟨ap.not_ge,cp.not_ge⟩)]
  have width : bottom a b u - 1 - bottom a b l ≤ (2:ℤ)^n+1 := by
    rw [pow_succ] at hw
    have hw' : (u:ℝ)-l ≤ (↑((2:ℤ)^n):ℝ)*2+1 := by exact_mod_cast hw
    have bd : (↑⌊a*u+b⌋:ℝ) - (↑⌊a*l+b⌋:ℝ) ≤ (↑((2:ℤ)^n):ℝ)+2 := by
      nlinarith [Int.floor_le (a*u+b), Int.lt_floor_add_one (a*l+b),
        mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr (lx.trans xu))]
    have : ⌊a*u+b⌋ - ⌊a*l+b⌋ ≤ (2:ℤ)^n+2 := by exact_mod_cast bd
    unfold bottom
    omega
  have swap (v w : ℤ) :
      (1/c*(v:ℝ)+ -d/c < w ∧ (w:ℝ) < 1/a*v+ -b/a) ↔
      (a*w+b < v ∧ (v:ℝ) < c*w+d) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_lt_iff₀ cp, lt_div_iff₀ ap]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith
  obtain ⟨p,q,r,s⟩ := ih _ _ (1/c) (-d/c) (1/a) (-b/a) width y x
    ⟨yl,yu,(swap y x).mpr ⟨hb,ht⟩⟩
  have finish (v w : ℤ) (hv : bottom a b l ≤ v) (hv' : v ≤ bottom a b u - 1)
      (hs : 1/c*(v:ℝ)+ -d/c < w ∧ (w:ℝ) < 1/a*v+ -b/a) :
      Fits l u a b c d (w,v) := by
    obtain ⟨lo,hi⟩ := (swap v w).mp hs
    have pl : (bottom a b l : ℝ) ≤ v := by exact_mod_cast hv
    have pu : (v:ℝ) ≤ a*u+b := Int.le_floor.mp (by unfold bottom at hv'; omega)
    refine ⟨?_,?_,lo,hi⟩
    · exact_mod_cast (show (l:ℝ) ≤ w by by_contra! hn; nlinarith)
    · exact_mod_cast (show (w:ℝ) ≤ u by by_contra! hn; nlinarith)
  exact finish _ _ p q ⟨r,s⟩

lemma correct (n : ℕ) : Good n (search n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro l u a b c d hw x y h
    simp only [Fits] at h
    obtain ⟨hl,hu,hb,ht⟩ := h
    let k := ⌊a+1/2⌋
    have km : (k:ℝ) ≤ a+1/2 := Int.floor_le _
    have kp : a+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    have undo (p : Pt) (hp : Fits l u (a-k) b (c-k) d p) :
        Fits l u a b c d (p.1,p.2+k*p.1) := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
      refine ⟨h₁,h₂,?_,?_⟩ <;> push_cast <;> nlinarith
    rw [search]
    unfold shear
    apply undo
    dsimp only
    split
    · rename_i hn
      change a - (k:ℝ) < 0 at hn
      have hh : Fits (-u) (-l) (-(a-k)) b (-(c-k)) d (-x,y-k*x) := by
        simp only [Fits, Int.cast_neg, Int.cast_sub, Int.cast_mul]
        exact ⟨neg_le_neg hu,neg_le_neg hl,by nlinarith,by nlinarith⟩
      obtain ⟨r,s,t,v⟩ := reduce ih _ _ _ _ _ _ (by linarith) (by linarith)
        (by omega) _ _ hh
      simp only [Fits, Int.cast_neg]
      exact ⟨by simpa only [neg_neg] using neg_le_neg s,by simpa only [neg_neg] using neg_le_neg r,by nlinarith,by nlinarith⟩
    · rename_i hn
      change ¬ a - (k:ℝ) < 0 at hn
      apply reduce ih _ _ _ _ _ _ (by linarith) (by linarith) hw x (y-k*x)
      simp only [Fits, Int.cast_sub, Int.cast_mul]
      exact ⟨hl,hu,by nlinarith,by nlinarith⟩

def InRange (I : Pt) (x : ℤ) := I.1 ≤ x ∧ x ≤ I.2

lemma clipped (I : Pt) (f g : Line) (hne : f.1 ≠ g.1) (x : ℤ) :
    InRange (clip I f g) x ↔ InRange I x ∧ val f x ≤ val g x := by
  unfold clip
  dsimp only
  split
  · rename_i h
    simp only [InRange, val, le_min_iff, Int.le_floor, le_div_iff₀ (sub_pos.mpr h)]
    constructor
    · rintro ⟨l,u,e⟩; exact ⟨⟨l,u⟩,by nlinarith⟩
    · rintro ⟨⟨l,u⟩,e⟩; exact ⟨l,u,by nlinarith⟩
  · rename_i h
    have hn : f.1-g.1 < 0 := by rcases lt_or_gt_of_ne hne with t|t <;> linarith
    simp only [InRange, val, max_le_iff, Int.ceil_le, div_le_iff_of_neg hn]
    constructor
    · rintro ⟨⟨l,e⟩,u⟩; exact ⟨⟨l,u⟩,by nlinarith⟩
    · rintro ⟨⟨l,u⟩,e⟩; exact ⟨⟨l,by nlinarith⟩,u⟩

lemma shorter (I : Pt) (f g : Line) :
    (clip I f g).2 - (clip I f g).1 ≤ I.2 - I.1 := by
  unfold clip
  dsimp only
  split <;> simp only <;> omega

def Box (f g h j : Line) (p : Pt) : Prop :=
  val f p.1 < p.2 ∧ val g p.1 < p.2 ∧ (p.2:ℝ) < val h p.1 ∧ (p.2:ℝ) < val j p.1

lemma hit {I : Pt} {n : ℕ} (hw : I.2-I.1 ≤ (2:ℤ)^n+1)
    {x y : ℤ} (rx : InRange I x) {f g h j : Line}
    (fg : f.1 ≠ g.1) (hj : h.1 ≠ j.1)
    (lo : val g x ≤ val f x) (hi : val h x ≤ val j x)
    (bot : val f x < y) (top : (y:ℝ) < val h x) :
    Box f g h j (trial n I f g h j) := by
  let J := clip (clip I g f) h j
  have r : InRange J x := (clipped _ _ _ hj x).mpr
    ⟨(clipped _ _ _ fg.symm x).mpr ⟨rx,lo⟩,hi⟩
  have w : J.2-J.1 ≤ (2:ℤ)^n+1 :=
    (shorter _ h j).trans ((shorter I g f).trans hw)
  let p := trial n I f g h j
  have hp : Fits J.1 J.2 f.1 f.2 h.1 h.2 p :=
    correct n _ _ _ _ _ _ w x y ⟨r.1,r.2,bot,top⟩
  obtain ⟨rr,hh⟩ := (clipped (clip I g f) h j hj p.1).mp ⟨hp.1,hp.2.1⟩
  have gg := ((clipped I g f fg.symm p.1).mp rr).2
  exact ⟨hp.2.2.1,gg.trans_lt hp.2.2.1,hp.2.2.2,hp.2.2.2.trans_le hh⟩

lemma cover {I : Pt} {n : ℕ} (hw : I.2-I.1 ≤ (2:ℤ)^n+1)
    {x y : ℤ} (rx : InRange I x) {f g h j : Line}
    (fg : f.1 ≠ g.1) (hj : h.1 ≠ j.1) (b : Box f g h j (x,y)) :
    ∃ p ∈ candidates n I f g h j, Box f g h j p := by
  obtain ⟨bf,bg,bh,bj⟩ := b
  rcases le_total (val g x) (val f x) with l|l <;>
    rcases le_total (val h x) (val j x) with u|u
  · exact ⟨_,List.mem_cons_self ..,hit hw rx fg hj l u bf bh⟩
  · obtain ⟨r,s,t,v⟩ := hit hw rx fg hj.symm l u bf bj
    exact ⟨trial n I f g j h,by simp [candidates],r,s,v,t⟩
  · obtain ⟨r,s,t,v⟩ := hit hw rx fg.symm hj l u bg bh
    exact ⟨trial n I g f h j,by simp [candidates],s,r,t,v⟩
  · obtain ⟨r,s,t,v⟩ := hit hw rx fg.symm hj.symm l u bg bj
    exact ⟨trial n I g f j h,by simp [candidates],s,r,v,t⟩

lemma bounds {a c b₁ b₂ b₃ b₄ : ℝ} (hne : a ≠ c) {x y : ℤ}
    (hp : inside a c b₁ b₂ b₃ b₄ (x,y)) : InRange (span a c b₁ b₂ b₃ b₄) x := by
  simp only [inside] at hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  let s := (b₄-b₁)/(a-c)
  let t := (b₃-b₂)/(a-c)
  have bd : min s t < (x:ℝ) ∧ (x:ℝ) < max s t := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hn := sub_neg.mpr h
      exact ⟨lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff_of_neg hn).mpr (by nlinarith)),
        lt_of_lt_of_le ((lt_div_iff_of_neg hn).mpr (by nlinarith)) (le_max_left _ _)⟩
    · have hn := sub_pos.mpr h
      exact ⟨lt_of_le_of_lt (min_le_left _ _) ((div_lt_iff₀ hn).mpr (by nlinarith)),
        lt_of_lt_of_le ((lt_div_iff₀ hn).mpr (by nlinarith)) (le_max_right _ _)⟩
  have ll := Int.floor_lt.mpr bd.1
  have uu := Int.lt_ceil.mpr bd.2
  change ⌊min s t⌋ + 1 ≤ x ∧ x ≤ ⌈max s t⌉ - 1
  omega

end StripProof
open StripProof

theorem OMA.solution : type_of% @OMA.S_mo_139639_c2.main := by
  intro a c b₁ b₂ b₃ b₄ hne I n hw
  constructor
  · rintro ⟨⟨x,y⟩,hp⟩
    have rx := bounds hne hp
    obtain ⟨r,s,t,v⟩ := hp
    obtain ⟨p,mem,w,z,k,m⟩ := cover (f := (a,b₂)) (g := (c,b₄))
      (h := (a,b₁)) (j := (c,b₃)) hw rx hne hne (y := y) ⟨s,v,r,t⟩
    exact ⟨p,mem,k,w,m,z⟩
  · rintro ⟨p,_,hp⟩
    exact ⟨p,hp⟩
