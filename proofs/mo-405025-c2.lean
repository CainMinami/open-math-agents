import OMAStatements.S_mo_405025_c2
open OMA.S_mo_405025_c2

namespace OMA.S_mo_405025_c2.Axis
variable {G : Type} [AddCommGroup G] (T : Tree G)

lemma diag (x : T.V) : T.d x x = 0 := (T.sep x x).2 rfl

lemma shift (g : G) (x y : T.V) : T.d (T.act g x) y = T.d x (T.act (-g) y) := by
  rw [← T.isom g x (T.act (-g) y), ← T.add, add_neg_cancel, T.zero]

lemma along (x y z t : T.V) (hz : T.d x z + T.d z y = T.d x y) :
    T.d z t ≤ max (T.d x t - T.d x z) (T.d y t - T.d z y) := by
  have h := T.four x y z t
  rw [T.sym y z] at h
  omega

lemma displacement (g : G) (x y : T.V) : T.d y (T.act g y) = T.d x (T.act g x) := by
  suffices h : ∀ a b, T.d b (T.act g b) ≤ T.d a (T.act g a) from
    le_antisymm (h x y) (h y x)
  intro a b
  refine T.minimal {z | T.d z (T.act g z) ≤ T.d a (T.act g a)} ⟨a, by change T.d a (T.act g a) ≤ _; exact le_rfl⟩ ?_ ?_ b
  · intro k z hz
    change T.d (T.act k z) (T.act g (T.act k z)) ≤ _
    rw [← T.add, add_comm g, T.add, T.isom]
    exact hz
  · intro u v z hu hv hz
    change T.d u (T.act g u) ≤ _ at hu
    change T.d v (T.act g v) ≤ _ at hv
    change T.d z (T.act g z) ≤ _
    have h₁ := along T u v z (T.act g u) hz
    have h₂ := along T u v z (T.act g v) hz
    have h₃ := T.tri v u (T.act g u)
    rw [T.sym v u] at h₃
    have h₄ := T.tri u v (T.act g v)
    have h₅ := along T (T.act g u) (T.act g v) (T.act g z) z (by simp only [T.isom, hz])
    simp only [T.isom, T.sym (T.act g u) z, T.sym (T.act g v) z, T.sym (T.act g z) z] at h₅
    have huz := T.nn u z
    have hzv := T.nn z v
    rcases le_max_iff.mp h₅ with hh|hh
    · rcases le_max_iff.mp h₁ with h'|h' <;> omega
    · rcases le_max_iff.mp h₂ with h'|h' <;> omega

lemma moved [Nontrivial T.V] : ∃ g x, T.act g x ≠ x := by
  by_contra! h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne T.V
  apply hxy.symm
  refine T.minimal {x} ⟨x,rfl⟩ (by intro g z hz; rw [h]; exact hz) ?_ y
  rintro a b z (rfl : a = x) (rfl : b = a) hz
  rw [diag] at hz
  exact (T.sep z b).1 (by have := T.nn z b; have := T.nn b z; omega)

def Forward (g : G) (x y : T.V) : Prop :=
  T.d x y = 1 ∧ T.d y (T.act g x) = T.d x (T.act g x) - 1

lemma direction (g : G) (x y : T.V) (h : T.d x y = 1)
    (hp : 0 < T.d x (T.act g x)) :
    Forward T g x y ↔ ¬ Forward T g y x := by
  have hy := displacement T g x y
  have h₁ := T.four x (T.act g y) y (T.act g x)
  have h₂ := T.four x (T.act g x) y (T.act g y)
  rw [T.sym (T.act g y) (T.act g x), T.isom, T.sym (T.act g y) y] at h₁
  rw [T.isom, T.sym (T.act g x) y] at h₂
  have c₁ := T.change x y (T.act g x) h
  have c₂ := T.change y x (T.act g y) ((T.sym y x).trans h)
  have hn : ¬ (T.d y (T.act g x) = 0 ∧ T.d x (T.act g y) = 0) := by
    rintro ⟨u,v⟩
    exact T.noInv g x y h ((T.sep _ _).1 u).symm ((T.sep _ _).1 v).symm
  unfold Forward
  rw [T.sym y x]
  omega

lemma backwards (g : G) (x y : T.V) : Forward T (-g) x y ↔ Forward T g y x := by
  unfold Forward
  rw [← shift, ← shift, T.sym (T.act g y) x, T.sym (T.act g x) x,
    displacement T g y x, T.sym y x]

lemma successor [Nontrivial T.V] :
    ∃ p : Equiv.Perm T.V, (∀ x, T.d x (p x) = 1) ∧
      (∀ x, p (p x) ≠ x) ∧ (∀ x y, T.d x y = 1 → p x = y ∨ p y = x) ∧
      ∀ g x, p (T.act g x) = T.act g (p x) := by
  obtain ⟨g,a,ha⟩ := moved T
  have hp (x) : 0 < T.d x (T.act g x) := by
    rw [displacement T g a x]
    have := T.nn a (T.act g a)
    have hn : T.d a (T.act g a) ≠ 0 := mt (T.sep _ _).1 ha.symm
    omega
  have hu (x) : ∃! y, Forward T g x y :=
    T.step x (T.act g x) (fun e => (hp x).ne' ((T.sep _ _).2 e))
  have hv (x) : ∃! y, Forward T g y x := by
    simp only [← backwards T g x]
    apply T.step
    intro e
    have := (T.sep _ _).2 e
    rw [← shift, T.sym] at this
    exact (hp x).ne' this
  choose p h using fun x => (hu x).exists
  choose q k using fun x => (hv x).exists
  let e : Equiv.Perm T.V := ⟨p, q, fun x => (hv _).unique (k _) (h x),
    fun x => (hu _).unique (h _) (k x)⟩
  refine ⟨e, fun x => (h x).1, ?_, ?_, ?_⟩
  · intro x he
    have hx : Forward T g (e x) (e (e x)) := h _
    rw [he] at hx
    exact (direction T g x (e x) (h x).1 (hp x)).1 (h x) hx
  · intro x y hxy
    by_cases hf : Forward T g y x
    · exact Or.inr ((hu y).unique (h y) hf)
    exact Or.inl ((hu x).unique (h x) ((direction T g x y hxy (hp x)).2 hf))
  · intro b x
    apply (hu _).unique (h _)
    unfold Forward
    rw [← T.add, add_comm g, T.add, T.isom, T.isom, T.isom]
    exact h x


lemma pathDist (f : ℤ → T.V) (e : ∀ i, T.d (f i) (f (i+1)) = 1)
    (b : ∀ i, f (i+1+1) ≠ f i) (i j : ℤ) : T.d (f i) (f j) = |i-j| := by
  have h (s : ℤ) (n : ℕ) : T.d (f (s+n)) (f s) = (n : ℤ) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [diag]
    | one => simpa using (T.sym _ _).trans (e s)
    | more n h₀ h₁ =>
      push_cast at *
      rw [← add_assoc] at h₁
      rw [show s + (↑n + 2) = s + ↑n + 1 + 1 by omega]
      rcases T.change _ _ (f s) (e (s+n+1)) with hh | hh
      · have hn : f (s+n+1) ≠ f s := fun he => by rw [he, diag] at h₁; omega
        apply (b (s+n) _).elim
        apply (T.step _ _ hn).unique
        · exact ⟨e _, hh⟩
        · exact ⟨(T.sym _ _).trans (e _), by omega⟩
      · omega
  rcases le_total i j with h'|h'
  · have hh := h i (j-i).toNat
    rw [show i + ↑(j-i).toNat = j by omega, T.sym] at hh
    rw [abs_of_nonpos (by omega)]
    omega
  · have hh := h j (i-j).toNat
    rw [show j + ↑(i-j).toNat = i by omega] at hh
    rw [abs_of_nonneg (by omega)]
    omega


lemma chart [Nontrivial T.V] : ∃ ψ : G →+ ℤ, Line T ψ 1 := by
  obtain ⟨p,he,hb,hn,hc⟩ := successor T
  obtain ⟨a⟩ := T.inhabited
  let f : ℤ → T.V := fun i => (p ^ i) a
  have fs (i : ℤ) : f (i+1) = p (f i) := by
    unfold f
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hd := pathDist T f (by intro i; rw [fs]; exact he _) (by
    intro i; rw [fs, fs]; exact hb _)
  have inj : Function.Injective f := by
    intro i j h
    have h' := hd i j
    rw [h, diag] at h'
    exact sub_eq_zero.mp (abs_eq_zero.mp h'.symm)
  have onto : Function.Surjective f := by
    suffices aux : ∀ (n : ℕ) (x : T.V), T.d x (f 0) ≤ n → ∃ i, f i = x from
      fun x => aux (T.d x (f 0)).toNat x (by omega)
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨0, ((T.sep _ _).1 (by have := T.nn x (f 0); omega)).symm⟩
    | succ n ih =>
      intro x hx
      by_cases hh : x = f 0
      · exact ⟨0,hh.symm⟩
      obtain ⟨y,⟨hy,hy'⟩,_⟩ := T.step _ _ hh
      obtain ⟨i,rfl⟩ := ih y (by omega)
      rcases hn _ _ hy with hi | hi
      · exact ⟨i-1, p.injective (by rw [← fs, sub_add_cancel, hi])⟩
      · exact ⟨i+1, (fs i).trans hi⟩
  let c := (Equiv.ofBijective f ⟨inj,onto⟩).symm
  have fc (x) : f (c x) = x := c.symm_apply_apply x
  have cf (i) : c (f i) = i := c.apply_symm_apply i
  have tr (g : G) (i : ℤ) : T.act g (f i) = f (i + c (T.act g (f 0))) := by
    induction i using Int.induction_on with
    | zero => rw [zero_add, fc]
    | succ n ih =>
      rw [fs, ← hc, ih, ← fs]
      congr 1
      omega
    | pred n ih =>
      apply p.injective
      rw [hc, ← fs, sub_add_cancel, ih, ← fs]
      congr 1
      omega
  have ct (g x) : c (T.act g x) = c x + c (T.act g (f 0)) := by
    obtain ⟨i,rfl⟩ := onto x
    rw [tr, cf, cf]
  let ψ : G →+ ℤ := {
    toFun := fun g => c (T.act g (f 0))
    map_zero' := by rw [T.zero, cf]
    map_add' := by intro g h; rw [T.add, ct g, add_comm] }
  refine ⟨ψ,c,fun x y => ?_,fun g x => ?_⟩
  · simpa only [fc] using hd (c x) (c y)
  · rw [one_mul]; exact ct g x


def point (G : Type) [AddCommGroup G] : Tree G where
  V := Unit
  inhabited := inferInstance
  d := fun _ _ => 0
  nn := by simp
  sep := by simp
  sym := by simp
  tri := by simp
  four := by simp
  step := by simp
  change := by simp
  act := fun _ x => x
  zero := by simp
  add := by simp
  isom := by simp
  noInv := by simp
  minimal := by rintro C ⟨⟨⟩,h⟩ _ _ ⟨⟩; exact h

def model (χ : G →+ ℤ) (hχ : Function.Surjective χ) (n : ℤ) (hn : 0 < n) :
    Tree G where
  V := ℤ
  inhabited := inferInstance
  d := fun x y => |x-y|
  nn := by intros; apply abs_nonneg
  sep := by simp [sub_eq_zero]
  sym := by intros; apply abs_sub_comm
  tri := by intros; apply abs_sub_le
  four := by
    intro w x y z
    rw [le_max_iff]
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> omega
  step := by
    intro x y h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact ⟨x+1, by simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega, by
        intro z hz; simp only [abs_eq_max_neg, max_def] at hz; split_ifs at hz <;> omega⟩
    · exact ⟨x-1, by simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega, by
        intro z hz; simp only [abs_eq_max_neg, max_def] at hz; split_ifs at hz <;> omega⟩
  change := by
    intro x y z h
    simp only [abs_eq_max_neg,max_def] at *
    split_ifs at * <;> omega
  act := fun g x => x + n * χ g
  zero := by simp
  add := by intros; rw [map_add, mul_add]; omega
  isom := by intros; rw [add_sub_add_right_eq_sub]
  noInv := by
    intro g x y h hx hy
    have : x = y := by omega
    simp [this] at h
  minimal := by
    rintro C ⟨x,hx⟩ h hconv y
    obtain ⟨a,ha⟩ := hχ |y-x|
    have h₁ := h a x hx
    have h₂ := h (-a) x hx
    rw [map_neg,ha,mul_neg] at h₂
    rw [ha] at h₁
    apply hconv _ _ _ h₂ h₁
    have h₃ : |y-x| ≤ n * |y-x| := le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have h₄ := le_abs_self (y-x)
    have h₅ := neg_le_abs (y-x)
    generalize |y-x| = r at *
    rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    omega


variable {T} {χ : G →+ ℤ} {n : ℤ} {A : Set (AddSubgroup G)}

lemma normalize [Nontrivial T.V] :
    ∃ χ : G →+ ℤ, Function.Surjective χ ∧ ∃ n : ℤ, 0 < n ∧ Line T χ n := by
  obtain ⟨ψ,f,d,act⟩ := chart T
  let P (k : ℤ) := 0 < k ∧ ∃ g, ψ g = k
  have ex : ∃ k, P k := by
    obtain ⟨g,x,hg⟩ := moved T
    have h : ψ g ≠ 0 := by
      intro he
      apply hg
      apply f.injective
      rw [act,he,mul_zero,add_zero]
    rcases lt_or_gt_of_ne h with hh|hh
    · exact ⟨-ψ g, by omega, -g, map_neg ψ g⟩
    · exact ⟨ψ g, hh, g, rfl⟩
  obtain ⟨m,⟨hm,a,ha⟩,hle⟩ := Int.exists_least_of_bdd (P := P)
    ⟨0, fun _ h => h.1.le⟩ ex
  have fac (g : G) : m * (ψ g / m) = ψ g := by
    have ht := Int.emod_add_mul_ediv (ψ g) m
    have h₁ := Int.emod_nonneg (ψ g) hm.ne'
    have h₂ := Int.emod_lt_of_pos (ψ g) hm
    by_contra h
    apply h₂.not_ge
    refine hle _ ⟨by omega, g - (ψ g / m) • a, ?_⟩
    rw [map_sub, map_zsmul, ha, zsmul_eq_mul, Int.cast_id, mul_comm]
    omega
  let χ : G →+ ℤ := {
    toFun := fun g => ψ g / m
    map_zero' := by simp
    map_add' := by
      intro x y
      apply mul_left_cancel₀ hm.ne'
      rw [mul_add, fac, fac, fac, map_add] }
  refine ⟨χ, ?_, m, hm, f, d, ?_⟩
  · intro k
    refine ⟨k • a, ?_⟩
    change ψ (k • a) / m = k
    apply mul_left_cancel₀ hm.ne'
    rw [fac, map_zsmul, ha, zsmul_eq_mul, Int.cast_id, mul_comm]
  · intro g x
    rw [act, one_mul, ← fac g]
    exact congrArg (fun z => f x + z) (by rfl)


lemma lineModel (χ : G →+ ℤ) (hχ : Function.Surjective χ) (n : ℤ) (hn : 0 < n) :
    Line (model χ hχ n hn) χ n := ⟨Equiv.refl ℤ, fun _ _ => rfl, fun _ _ => rfl⟩

lemma stab_eq (hn : 0 < n) (l : Line T χ n) (x : T.V) : stab T x = χ.ker := by
  obtain ⟨f,_,a⟩ := l
  ext g
  change T.act g x = x ↔ χ g = 0
  rw [← f.injective.eq_iff, a]
  simp [hn.ne']

lemma ell_eq (hn : 0 < n) (l : Line T χ n) (H : AddSubgroup G) :
    Ell T H ↔ H ≤ χ.ker := by
  obtain ⟨x⟩ := T.inhabited
  exact ⟨fun ⟨y,h⟩ => (stab_eq hn l y) ▸ h,
    fun h => ⟨x, by rw [stab_eq hn l]; exact h⟩⟩

lemma edge (l : Line T χ n) : ∃ x y, T.d x y = 1 := by
  obtain ⟨f,d,_⟩ := l
  exact ⟨f.symm 0, f.symm 1, by simp [d]⟩

lemma nontriv (l : Line T χ n) : Nontrivial T.V := by
  obtain ⟨x,y,h⟩ := edge l
  exact ⟨x,y,fun he => by rw [he,diag] at h; omega⟩

lemma over_eq (hn : 0 < n) (l : Line T χ n) : Over A T ↔ χ.ker ∈ A := by
  obtain ⟨x,y,h⟩ := edge l
  constructor
  · intro ho
    simpa only [stab_eq hn l, inf_idem] using ho x y h
  · intro hk u v _
    simpa only [stab_eq hn l, inf_idem] using hk

lemma red_eq (hχ : Function.Surjective χ) (hn : 0 < n) (l : Line T χ n) :
    Reduced T ↔ n = 1 := by
  have ks := stab_eq hn l
  obtain ⟨f,d,a⟩ := l
  constructor
  · intro r
    obtain ⟨g,hg⟩ := r (f.symm 0) (f.symm 1) (by simp [d]) (by rw [ks,ks])
    have h := a g (f.symm 0)
    rw [hg, f.apply_symm_apply, f.apply_symm_apply, zero_add] at h
    exact le_antisymm (Int.le_of_dvd (by decide) ⟨χ g,h⟩) hn
  · rintro rfl x y _ _
    obtain ⟨g,hg⟩ := hχ (f y - f x)
    refine ⟨g,f.injective ?_⟩
    rw [a,hg,one_mul]
    omega

lemma sameLine {S : Tree G} (l : Line T χ n) (s : Line S χ n) : Iso T S := by
  obtain ⟨f,d,a⟩ := l
  obtain ⟨k,e,b⟩ := s
  refine ⟨f.trans k.symm, ?_, ?_⟩
  · intro x y; simp [d,e]
  · intro g x; apply k.injective; simp [a,b]

lemma length_eq {S : Tree G} {m : ℤ} (hχ : Function.Surjective χ)
    (hn : 0 < n) (hm : 0 < m) (l : Line T χ n) (s : Line S χ m) (i : Iso T S) :
    n = m := by
  obtain ⟨f,d,a⟩ := l
  obtain ⟨k,e,b⟩ := s
  obtain ⟨p,u,v⟩ := i
  obtain ⟨g,hg⟩ := hχ 1
  obtain ⟨x⟩ := T.inhabited
  have h := u (T.act g x) x
  rw [v,e,b,d,a,hg,mul_one,mul_one,add_sub_cancel_left,add_sub_cancel_left,
    abs_of_pos hn,abs_of_pos hm] at h
  exact h.symm


/- A primitive character whose kernel is an allowed universally elliptic
edge group provides the whole JSJ space. -/
def Good (A : Set (AddSubgroup G)) (χ : G →+ ℤ) : Prop :=
  Function.Surjective χ ∧ χ.ker ∈ A ∧ ∀ S : Tree G, Over A S → Ell S χ.ker

lemma goodOfUE [Nontrivial T.V] (o : Over A T) (u : UE A T) :
    ∃ χ, Good A χ := by
  obtain ⟨ψ,hψ,m,hm,l⟩ := normalize (T := T)
  obtain ⟨x,y,h⟩ := edge l
  refine ⟨ψ,hψ,(over_eq hm l).1 o,?_⟩
  simpa only [stab_eq hm l,inf_idem] using u x y h

lemma ofLine (h : Good A χ) (hn : 0 < n) (l : Line T χ n) : JSJ A T := by
  refine ⟨(over_eq hn l).2 h.2.1, ?_, ?_⟩
  · intro x y _ S o
    rw [stab_eq hn l, stab_eq hn l, inf_idem]
    exact h.2.2 S o
  · intro S o _ H he
    obtain ⟨x,hx⟩ := h.2.2 S o
    exact ⟨x, ((ell_eq hn l H).1 he).trans hx⟩

lemma factor (hχ : Function.Surjective χ) (ψ : G →+ ℤ) (hk : χ.ker ≤ ψ.ker) :
    ∃ k : ℤ, ∀ g, ψ g = k * χ g := by
  obtain ⟨a,ha⟩ := hχ 1
  refine ⟨ψ a, fun g => ?_⟩
  have he : g - χ g • a ∈ χ.ker := by
    change χ (g - χ g • a) = 0
    simp [map_zsmul,ha]
  have hf : ψ (g - χ g • a) = 0 := hk he
  rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm] at hf
  exact sub_eq_zero.mp hf

lemma fromGood [Nontrivial T.V] (h : Good A χ) (o : Over A T) :
    ∃ n : ℤ, 0 < n ∧ Line T χ n := by
  obtain ⟨ψ,l⟩ := chart T
  obtain ⟨k,hk⟩ := factor h.1 ψ ((ell_eq zero_lt_one l χ.ker).1 (h.2.2 T o))
  obtain ⟨f,d,a⟩ := l
  have kn : k ≠ 0 := by
    obtain ⟨g,x,hg⟩ := moved T
    intro he
    apply hg
    apply f.injective
    rw [a,hk,he,zero_mul,mul_zero,add_zero]
  rcases lt_or_gt_of_ne kn with hneg|hpos
  · refine ⟨-k, by omega, f.trans (Equiv.neg ℤ), ?_, ?_⟩
    · intro x y
      change T.d x y = |-f x - -f y|
      rw [d, neg_sub_neg, abs_sub_comm]
    · intro g x
      change -f (T.act g x) = -f x + -k * χ g
      rw [a,hk,one_mul,neg_mul]
      omega
  · refine ⟨k,hpos,f,d,?_⟩
    intro g x
    rw [a,hk,one_mul]

lemma notPoint (h : Good A χ) (j : JSJ A T) : Nontrivial T.V := by
  let M := model χ h.1 1 zero_lt_one
  have l : Line M χ 1 := lineModel _ _ _ _
  have u := ofLine h zero_lt_one l
  obtain ⟨x⟩ := T.inhabited
  obtain ⟨g,hg⟩ := h.1 1
  refine ⟨T.act g x,x,fun he => ?_⟩
  have incl := (ell_eq zero_lt_one l (stab T x)).1 (j.2.2 M u.1 u.2.1 _ ⟨x,le_rfl⟩)
  have hz : χ g = 0 := incl (show g ∈ stab T x from he)
  omega

lemma lineCase (h : Good A χ) : LineCase A := by
  refine ⟨χ,h.1,h.2.1,?_,?_,?_,?_⟩
  · intro S
    constructor
    · intro j
      have := notPoint h j
      obtain ⟨m,hm,l⟩ := fromGood h j.1
      refine ⟨m,⟨hm,l⟩,?_⟩
      rintro n ⟨hn,s⟩
      exact length_eq h.1 hn hm s l (sameLine l l)
    · rintro ⟨n,⟨hn,l⟩,_⟩
      exact ofLine h hn l
  · intro m hm
    have l := lineModel χ h.1 m hm
    exact ⟨_,ofLine h hm l,l,red_eq h.1 hm l⟩
  · intro S m hm l
    exact ⟨ofLine h hm l,red_eq h.1 hm l⟩
  · intro S o
    refine ⟨notPoint h, fun ht => ?_⟩
    obtain ⟨m,hm,l⟩ := fromGood h o
    exact ofLine h hm l

lemma noEdge (ht : Subsingleton T.V) (x y : T.V) : T.d x y ≠ 1 := by
  rw [ht.elim x y,diag]
  decide

lemma pointCase (h : ¬ ∃ χ, Good A χ) : PointCase A := by
  have sub (S : Tree G) (o : Over A S) (u : UE A S) : Subsingleton S.V := by
    rcases subsingleton_or_nontrivial S.V with hs|hs
    · exact hs
    · exact (h (goodOfUE o u)).elim
  intro S
  refine ⟨fun j => sub S j.1 j.2.1, fun hs =>
    ⟨fun x y e => (noEdge hs x y e).elim, fun x y e => (noEdge hs x y e).elim, ?_⟩⟩
  intro U o u H _
  obtain ⟨x⟩ := U.inhabited
  exact ⟨x,fun g _ => (sub U o u).elim (U.act g x) x⟩

def UniqueReduced (A : Set (AddSubgroup G)) : Prop :=
  ∃ T : Tree G, JSJ A T ∧ Reduced T ∧ ∀ S : Tree G, JSJ A S → Reduced S → Iso T S

lemma pointUnique (h : PointCase A) : UniqueReduced A := by
  have hp : Subsingleton (point G).V := inferInstanceAs (Subsingleton Unit)
  refine ⟨point G,(h _).2 hp,fun x y e => (noEdge hp x y e).elim,?_⟩
  intro S j _
  have hs := (h S).1 j
  obtain ⟨a⟩ := S.inhabited
  obtain ⟨b⟩ := (point G).inhabited
  refine ⟨⟨fun _ => a,fun _ => b,fun _ => hp.elim _ _,fun _ => hs.elim _ _⟩,
    ?_,fun _ _ => hs.elim _ _⟩
  intro x y
  change S.d a a = (point G).d x y
  rw [hp.elim x y,diag,diag]

lemma lineUnique (h : Good A χ) : UniqueReduced A := by
  have l := lineModel χ h.1 1 zero_lt_one
  refine ⟨_,ofLine h zero_lt_one l,(red_eq h.1 zero_lt_one l).2 rfl,?_⟩
  intro S j r
  have := notPoint h j
  obtain ⟨m,hm,s⟩ := fromGood h j.1
  obtain rfl := (red_eq h.1 hm s).1 r
  exact sameLine l s


lemma oneKernel : OneKernel A ↔ ∃ χ, Good A χ := by
  constructor
  · rintro ⟨K,⟨hk,χ,hχ,rfl⟩,hu⟩
    refine ⟨χ,hχ,hk,?_⟩
    intro S o
    rcases subsingleton_or_nontrivial S.V with hs|hs
    · obtain ⟨x⟩ := S.inhabited
      exact ⟨x,fun g _ => hs.elim (S.act g x) x⟩
    obtain ⟨ψ,hψ,m,hm,l⟩ := normalize (T := S)
    have e := hu ψ.ker ⟨(over_eq hm l).1 o,ψ,hψ,rfl⟩
    exact (ell_eq hm l _).2 (le_of_eq e.symm)
  · rintro ⟨χ,h⟩
    refine ⟨χ.ker,⟨h.2.1,χ,h.1,rfl⟩,?_⟩
    rintro K ⟨hk,ψ,hψ,rfl⟩
    have l := lineModel ψ hψ 1 zero_lt_one
    have inc := (ell_eq zero_lt_one l χ.ker).1
      (h.2.2 _ ((over_eq zero_lt_one l).2 hk))
    obtain ⟨k,hk'⟩ := factor h.1 ψ inc
    obtain ⟨b,hb⟩ := hψ 1
    have kn : k ≠ 0 := fun hz => by rw [hk',hz,zero_mul] at hb; contradiction
    refine le_antisymm ?_ inc
    intro g hg
    change ψ g = 0 at hg
    rw [hk'] at hg
    exact (mul_eq_zero.mp hg).resolve_left kn

lemma rankOne {B : Set (AddSubgroup ℤ)} (hb : Family B) :
    Good B (AddMonoidHom.id ℤ) := by
  refine ⟨fun z => ⟨z,rfl⟩, ?_, ?_⟩
  · obtain ⟨H,hH⟩ := hb.1
    apply hb.2.1 H hH
    intro g hg
    change g = 0 at hg
    rw [hg]
    exact H.zero_mem
  · intro S _
    obtain ⟨x⟩ := S.inhabited
    refine ⟨x,?_⟩
    intro g hg
    change g = 0 at hg
    rw [hg]
    exact (stab S x).zero_mem

lemma coord (B : Set (AddSubgroup (ℤ × ℤ)))
    (hf : (AddMonoidHom.fst ℤ ℤ).ker ∈ B) (hs : (AddMonoidHom.snd ℤ ℤ).ker ∈ B) :
    PointCase B ∧ ∃ T S : Tree (ℤ × ℤ), Over B T ∧ Over B S ∧
      Nontrivial T.V ∧ Nontrivial S.V ∧ Reduced T ∧ Reduced S ∧
      ∃ H, Ell T H ∧ ¬ Ell S H := by
  let f := AddMonoidHom.fst ℤ ℤ
  let s := AddMonoidHom.snd ℤ ℤ
  have pf : Function.Surjective f := fun z => ⟨(z,0),rfl⟩
  have ps : Function.Surjective s := fun z => ⟨(0,z),rfl⟩
  have ne : ¬ f.ker ≤ s.ker := by
    intro h
    have he : (1 : ℤ) = 0 := h (show ((0,1) : ℤ × ℤ) ∈ f.ker from rfl)
    contradiction
  have l := lineModel f pf 1 zero_lt_one
  have r := lineModel s ps 1 zero_lt_one
  refine ⟨pointCase ?_,_,_,(over_eq zero_lt_one l).2 hf,(over_eq zero_lt_one r).2 hs,
    nontriv l,nontriv r,(red_eq pf zero_lt_one l).2 rfl,(red_eq ps zero_lt_one r).2 rfl,
    f.ker,(ell_eq zero_lt_one l _).2 le_rfl, mt (ell_eq zero_lt_one r _).1 ne⟩
  intro ex
  have u := oneKernel.mpr ex
  exact ne (le_of_eq (u.unique (y₁ := f.ker) (y₂ := s.ker)
    ⟨hf,f,pf,rfl⟩ ⟨hs,s,ps,rfl⟩))

end OMA.S_mo_405025_c2.Axis

open OMA.S_mo_405025_c2.Axis

theorem OMA.solution : type_of% @OMA.S_mo_405025_c2.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro G _ _ A _ T j
    ext S
    constructor
    · rintro ⟨o,u,e⟩
      exact ⟨o,u,fun V v w H h => j.2.2 V v w H ((e H).1 h)⟩
    · intro s
      exact ⟨s.1,s.2.1,fun H => ⟨s.2.2 T j.1 j.2.1 H,j.2.2 S s.1 s.2.1 H⟩⟩
  · intro G _ _ A _
    refine ⟨?_,?_⟩
    · intro T _ x Q _ p hp a b
      obtain ⟨u,rfl⟩ := hp a
      obtain ⟨v,rfl⟩ := hp b
      rw [← map_add,add_comm u v,map_add]
    · by_cases h : OneKernel A
      · obtain ⟨χ,hχ⟩ := oneKernel.mp h
        exact ⟨lineUnique hχ,Or.inr ⟨h,lineCase hχ⟩⟩
      · have hp := pointCase (mt oneKernel.mpr h)
        exact ⟨pointUnique hp,Or.inl ⟨h,hp⟩⟩
  · intro A ha
    have h := rankOne ha
    refine ⟨lineCase h,?_,?_⟩
    · intro T o ht x
      obtain ⟨m,hm,l⟩ := fromGood h o
      rw [stab_eq hm l]
      ext g
      exact Iff.rfl
    · have l := lineModel _ h.1 1 zero_lt_one
      have r := lineModel _ h.1 2 (by decide)
      refine ⟨_,_,ofLine h zero_lt_one l,ofLine h (by decide : (0 : ℤ) < 2) r,?_⟩
      intro i
      have := length_eq h.1 zero_lt_one (by decide : (0 : ℤ) < 2) l r i
      contradiction
  · exact ⟨⟨⊥,Set.mem_univ _⟩,fun _ _ _ _ => Set.mem_univ _,fun _ _ _ => Set.mem_univ _⟩
  · exact fun A _ hf hs => coord A hf hs

