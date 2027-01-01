import OMAStatements.S_mo_284241_c2
open OMA.S_mo_284241_c2
open scoped Classical

namespace LaverCount

variable {N : ℕ}

structure Table (op : Fin N → Fin N → Fin N) : Prop where
  pos : 0 < N
  power : ∃ n : ℕ, N = 2 ^ n
  step : ∀ x, (op x ⟨N-1, by omega⟩).val = if x.val = 0 then N-1 else x.val-1
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)

variable {op : Fin N → Fin N → Fin N} (T : Table op)
include T

private def idx (i : ℕ) : Fin N := ⟨N-1-i%N, by have := T.pos; omega⟩

private theorem start (x : Fin N) :
    (op x (idx T 0)).val = if x.val = 0 then N-1 else x.val-1 := by
  simpa [idx] using T.step x

private theorem nextIdx (i : ℕ) : idx T (i+1) = op (idx T i) (idx T 0) := by
  apply Fin.ext
  rw [start]
  have := Nat.mod_lt i T.pos
  change N-1-(i+1)%N = if N-1-i%N = 0 then N-1 else N-1-i%N-1
  rw [← Nat.mod_add_mod i N 1]
  by_cases h : i%N + 1 = N
  · rw [h, Nat.mod_self, if_pos (show N-1-i%N = 0 by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show i%N + 1 < N by omega)]
    rw [if_neg (show N-1-i%N ≠ 0 by omega)]; omega

private theorem enumIdx (y : Fin N) : idx T (N-1-y.val) = y := by
  apply Fin.ext
  simp only [idx, Nat.mod_eq_of_lt (show N-1-y.val < N by omega)]
  omega

private theorem recRow (x : Fin N) (i : ℕ) :
    op x (idx T (i+1)) = op (op x (idx T i)) (op x (idx T 0)) := by
  rw [nextIdx, T.ld]

private theorem identity (x : Fin N) (hx : x.val = 0) (y : Fin N) : op x y = y := by
  suffices ∀ i, op x (idx T i) = idx T i by
    simpa only [enumIdx] using this (N-1-y.val)
  intro i
  have h : op x (idx T 0) = idx T 0 := by
    apply Fin.ext
    rw [start, if_pos hx]
    simp [idx]
  induction i with
  | zero => exact h
  | succ i ih => rw [recRow T x, ih, h, ← nextIdx T]

private theorem decreases (x : Fin N) (hx : 0 < x.val) (y : Fin N) :
    (op x y).val < x.val := by
  induction x using WellFounded.induction (measure (fun x : Fin N => x.val)).wf generalizing y with
  | h x ih =>
    suffices ∀ i, (op x (idx T i)).val < x.val by
      simpa only [enumIdx] using this (N-1-y.val)
    intro i
    have b : (op x (idx T 0)).val < x.val := by rw [start]; split <;> omega
    induction i with
    | zero => exact b
    | succ i hi =>
      rw [recRow T x]
      by_cases hz : (op x (idx T i)).val = 0
      · rw [identity T _ hz]; exact b
      · exact lt_trans (ih _ hi (by omega) _) hi

private theorem period (x : Fin N) (hx : 0 < x.val) :
    ∃ p : ℕ, 0 < p ∧ p ≤ x.val ∧ p ∣ N ∧
      ∀ i : ℕ, p ∣ i → op x (idx T i) = op x (idx T 0) := by
  let f := fun i => op x (idx T i)
  have hn : f N = f 0 := by simp [f, idx]
  have ex : ∃ p : ℕ, 0 < p ∧ f p = f 0 := ⟨N,T.pos,hn⟩
  let p := Nat.find ex
  have hp : 0 < p ∧ f p = f 0 := Nat.find_spec ex
  have per : ∀ i, f (i+p) = f i := by
    intro i
    induction i with
    | zero => simpa using hp.2
    | succ i ih =>
      rw [Nat.succ_add]
      unfold f at *
      rw [recRow T x, recRow T x i, ih]
  have dvd : ∀ i, f i = f 0 → p ∣ i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hz : i = 0
      · simp [hz]
      have hle : p ≤ i := Nat.find_min' ex ⟨by omega, hi⟩
      have he := per (i-p)
      rw [Nat.sub_add_cancel hle] at he
      exact Nat.sub_add_cancel hle ▸ (dvd_add (ih (i-p) (by omega) (he.symm.trans hi)) (dvd_refl p))
  have bound : ∀ i, i < p → (f i).val + i < x.val := by
    intro i hi
    induction i with
    | zero => exact decreases T x hx _
    | succ i ih =>
      have h := ih (by omega)
      have eq : f (i+1) = op (f i) (f 0) := recRow T x i
      have hz : (f i).val ≠ 0 := by
        intro e
        rw [identity T _ e] at eq
        exact Nat.find_min ex hi ⟨by omega, eq⟩
      have d := decreases T (f i) (by omega) (f 0)
      rw [eq]; omega
  refine ⟨p,hp.1,?_,dvd N hn,?_⟩
  · have := bound (p-1) (by omega); omega
  · rintro i ⟨j,rfl⟩
    change f (p*j) = f 0
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, per, ih]

private theorem special (k : ℕ) (hk : k ∣ N) (hpos : 0 < k) (hle : k ≤ N)
    (x : Fin N) (hx : x.val < k) :
    (op x ⟨k-1, by omega⟩).val = if x.val = 0 then k-1 else x.val-1 := by
  split
  next h => rw [identity T _ h]
  next h =>
    obtain ⟨p,_,hp,hd,per⟩ := period T x (by omega)
    have pk : p ∣ k := by
      obtain ⟨n,hn⟩ := T.power
      rw [hn] at hd hk
      obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
      exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega))
    have e : idx T (N-k) = ⟨k-1, by omega⟩ := by
      apply Fin.ext
      simp only [idx, Nat.mod_eq_of_lt (show N-k < N by omega)]
      omega
    rw [← e, per _ (Nat.dvd_sub hd pk), start, if_neg h]

private theorem project (k : ℕ) (hk : k ∣ N) (hpos : 0 < k) :
    ∃ a, ∀ y, (op a y).val = y.val % k := by
  have hle := Nat.le_of_dvd T.pos hk
  by_cases he : k = N
  · subst k
    refine ⟨⟨0,T.pos⟩,fun y => ?_⟩
    rw [identity T _ rfl, Nat.mod_eq_of_lt y.isLt]
  let a : Fin N := ⟨k,by omega⟩
  have base : op a (idx T 0) = ⟨k-1,by omega⟩ := by
    apply Fin.ext
    rw [start T, if_neg (show a.val ≠ 0 from hpos.ne')]
  have form : ∀ i, (op a (idx T i)).val = k-1-i%k := by
    intro i
    induction i with
    | zero => simp [base]
    | succ i ih =>
      have h := Nat.mod_lt i hpos
      rw [recRow T a, base, special T k hk hpos hle _ (by omega), ih,
        ← Nat.mod_add_mod i k 1]
      by_cases e : i%k + 1 = k
      · rw [e, Nat.mod_self, if_pos (show k-1-i%k = 0 by omega)]; omega
      · rw [Nat.mod_eq_of_lt (show i%k+1 < k by omega),
          if_neg (show k-1-i%k ≠ 0 by omega)]; omega
  refine ⟨a,fun y => ?_⟩
  have hf := form (N-1-y.val)
  rw [enumIdx] at hf
  rw [hf]
  have hs : ((N-1-y.val)%k + (y.val%k + 1)) % k = 0 := by
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      show N-1-y.val + (y.val+1) = N by omega, Nat.mod_eq_zero_of_dvd hk]
  have hd := Nat.dvd_of_mod_eq_zero hs
  have b := Nat.mod_lt (N-1-y.val) hpos
  have c := Nat.mod_lt y.val hpos
  have l := Nat.le_of_dvd (by omega) hd
  have d := Nat.dvd_sub hd (dvd_refl k)
  by_contra h
  have := Nat.le_of_dvd (by omega) d
  omega

private theorem separate (x y z : Fin N) (hxy : x ≠ y) :
    ∃ (a : Fin N) (i r : ℕ), r < 2^i ∧
      (op a x ≠ op a y ∨ op a x ≠ op a z) ∧
      ∀ t, t = x ∨ t = y ∨ t = z →
        (op a t).val = r ∨ (op a t).val = r + 2^i := by
  obtain ⟨n,hn⟩ := T.power
  let P := fun j : ℕ => x.val % 2^j ≠ y.val % 2^j ∨ x.val % 2^j ≠ z.val % 2^j
  have pn : P n := by
    left
    rw [← hn, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
    exact fun e => hxy (Fin.ext e)
  have ex : ∃ j, P j := ⟨n,pn⟩
  have hm := Nat.find_spec ex
  have le := Nat.find_min' ex pn
  cases he : Nat.find ex with
  | zero => rw [he] at hm; simp [P, Nat.mod_one] at hm
  | succ i =>
    rw [he] at hm le
    have prev := Nat.find_min ex (m := i) (by omega)
    simp only [P, not_or, not_not] at prev
    obtain ⟨a,ha⟩ := project T (2^(i+1)) (hn.symm ▸ pow_dvd_pow 2 le) (by positivity)
    refine ⟨a,i,x.val % 2^i,Nat.mod_lt _ (by positivity),?_,?_⟩
    · unfold P at hm
      contrapose! hm
      exact ⟨by rw [← ha, ← ha, hm.1], by rw [← ha, ← ha, hm.2]⟩
    · intro t ht
      have h : (op a t).val % 2^i = x.val % 2^i := by
        rw [ha, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))]
        rcases ht with rfl | rfl | rfl
        · rfl
        · exact prev.1.symm
        · exact prev.2.symm
      have b : (op a t).val < 2^i * 2 := by
        rw [ha, ← pow_succ]; exact Nat.mod_lt _ (by positivity)
      by_cases l : (op a t).val < 2^i
      · left; rwa [Nat.mod_eq_of_lt l] at h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
        right; omega

omit T in
private theorem edge (a x y : Fin N) (hne : op a x ≠ op a y) :
    Linked op x y (op a x) (op a y) := fun _ h => h a x y hne

private theorem normal (c : Components op) :
    ∃ (x y : Fin N) (i : ℕ) (h : x ≠ y),
      y.val < 2^i ∧ x.val = y.val + 2^i ∧
      Quot.mk _ (⟨(x,y),h⟩ : Pair (Fin N)) = c := by
  obtain ⟨⟨⟨x,y⟩,h⟩,rfl⟩ := Quot.exists_rep c
  change x ≠ y at h
  obtain ⟨a,i,r,b,d,v⟩ := separate T x y x h
  have ne : op a x ≠ op a y := d.resolve_right (by simp)
  have nv : (op a x).val ≠ (op a y).val := fun e => ne (Fin.ext e)
  rcases v x (.inl rfl) with hx | hx <;> rcases v y (.inr (.inl rfl)) with hy | hy
  · omega
  · refine ⟨op a y,op a x,i,ne.symm,by omega,by omega,?_⟩
    symm
    apply Quot.sound
    exact Or.inr (edge a x y ne)
  · refine ⟨op a x,op a y,i,ne,by omega,by omega,?_⟩
    symm
    apply Quot.sound
    exact Or.inl (edge a x y ne)
  · omega

private theorem upper : Nat.card (Components op) ≤ N-1 := by
  choose x y i h low eq rep using normal T
  have pos (c) : 0 < (x c).val := by rw [eq]; positivity
  let f := fun c => (⟨(x c).val-1,by have := pos c; omega⟩ : Fin (N-1))
  suffices Function.Injective f by
    simpa using Nat.card_le_card_of_injective f this
  intro c d he
  have hv := congrArg Fin.val he
  change (x c).val-1 = (x d).val-1 at hv
  have ex : x c = x d := Fin.ext (by have := pos c; have := pos d; omega)
  have lc := low c
  have ld := low d
  have ec := eq c
  have ed := eq d
  have ei : i c = i d := by
    rcases lt_trichotomy (i c) (i d) with l|l|l
    · have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (show i c+1 ≤ i d from l)
      rw [pow_succ] at hl; omega
    · exact l
    · have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (show i d+1 ≤ i c from l)
      rw [pow_succ] at hl; omega
  rw [ei] at ec
  have ey : y c = y d := Fin.ext (by omega)
  exact (rep c).symm.trans ((congrArg (Quot.mk _) (Subtype.ext (Prod.ext ex ey))).trans (rep d))

private def Oriented (r : Fin N → Fin N → Prop) :=
  (∀ x, ¬ r x x) ∧ ∀ x y, x ≠ y → (r x y ↔ ¬ r y x)

private theorem toOrder {r : Fin N → Fin N → Prop} (s : Stable op r) (o : Oriented r) :
    IsStrictTotalOrder (Fin N) r := by
  have asymm : ∀ x y, r x y → ¬ r y x := by
    intro x y h
    by_cases e : x = y
    · subst y; exact o.1 x
    exact (o.2 x y e).mp h
  have mono (a x y) (h : r x y) : op a x = op a y ∨ r (op a x) (op a y) :=
    or_iff_not_imp_left.mpr fun e => (s _ _ _ e).mp h
  refine { irrefl := o.1, trichotomous := ?_, trans := ?_ }
  · intro x y h g
    by_contra e
    exact h ((o.2 _ _ e).mpr g)
  intro x y z xy yz
  have hxy : x ≠ y := by rintro rfl; exact o.1 _ xy
  have hxz : x ≠ z := by rintro rfl; exact asymm _ _ xy yz
  apply (o.2 x z hxz).mpr
  intro zx
  obtain ⟨a,i,k,_,d,b⟩ := separate T x y z hxy
  have e : op a x = op a y ∨ op a y = op a z ∨ op a z = op a x := by
    have := b x (Or.inl rfl)
    have := b y (Or.inr (Or.inl rfl))
    have := b z (Or.inr (Or.inr rfl))
    omega
  have h := mono a _ _ xy
  have g := mono a _ _ yz
  have l := mono a _ _ zx
  rcases e with e|e|e
  · rw [e] at d l
    exact asymm _ _ (g.resolve_left (d.resolve_left (by simp)))
      (l.resolve_left (d.resolve_left (by simp)).symm)
  · rw [e] at d h
    have ne : op a x ≠ op a z := d.elim id id
    exact asymm _ _ (h.resolve_left ne) (l.resolve_left ne.symm)
  · rw [e] at d g
    have ne := d.resolve_right (by simp)
    exact asymm _ _ (h.resolve_left ne) (g.resolve_left ne.symm)

omit T

private theorem props (q : Orders op) : Stable op q.val ∧ Oriented q.val := by
  let := q.property.1
  have irr : ∀ x, ¬ q.val x x := Std.Irrefl.irrefl
  have asymm (x y) (h : q.val x y) (g : q.val y x) : False :=
    irr x (IsTrans.trans x y x h g)
  have tri (x y) (ne : x ≠ y) : q.val x y ↔ ¬ q.val y x := by
    refine ⟨asymm _ _, fun g => ?_⟩
    by_contra h
    exact ne (Std.Trichotomous.trichotomous _ _ h g)
  refine ⟨?_,irr,tri⟩
  intro a x y ne
  refine ⟨fun h => (q.property.2 a x y h).resolve_left ne, fun h => ?_⟩
  apply (tri x y (fun e => ne (congrArg (op a) e))).mpr
  intro g
  exact asymm _ _ h ((q.property.2 a y x g).resolve_left ne.symm)

private theorem necessary (q : Orders op) : Consistent op := by
  intro x y ne e
  have h := e _ (props q).1
  have g := (props q).2.2 x y ne
  tauto

private theorem orientable (hc : Consistent op) :
    ∃ b, Stable op b ∧ Oriented b := by
  let B := {r : Fin N → Fin N → Prop // Stable op r}
  obtain ⟨m,⟨f⟩⟩ := Finite.exists_equiv_fin (B → Prop)
  let code := fun x y => f (fun r : B => r.val x y)
  have same (a x y) (ne : op a x ≠ op a y) : code x y = code (op a x) (op a y) := by
    apply congrArg f
    funext r
    exact propext (r.property a x y ne)
  refine ⟨fun x y => code x y < code y x, ?_, fun x => lt_irrefl _, ?_⟩
  · intro a x y ne
    dsimp only
    rw [same a x y ne, same a y x ne.symm]
  intro x y ne
  have diff : code x y ≠ code y x := by
    intro h
    apply hc x y ne
    intro r s
    exact Iff.of_eq (congrFun (f.injective h) (⟨r,s⟩ : B))
  exact ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) diff⟩

private def comp (op : Fin N → Fin N → Fin N) (x y : Fin N) (h : x ≠ y) :
    Components op := Quot.mk _ (⟨(x,y),h⟩ : Pair (Fin N))

private theorem swap (x y : Fin N) (h : x ≠ y) : comp op x y h = comp op y x h.symm := by
  apply Quot.sound
  exact Or.inr fun _ _ => Iff.rfl

private theorem move (a x y : Fin N) (ne : op a x ≠ op a y) (h : x ≠ y) :
    comp op x y h = comp op (op a x) (op a y) ne := by
  apply Quot.sound
  exact Or.inl (edge a x y ne)

variable {b : Fin N → Fin N → Prop}

private def readBits (sb : Stable op b) (ob : Oriented b) (q : Orders op) :
    Components op → Prop :=
  Quot.lift (fun p : Pair (Fin N) => q.val p.val.1 p.val.2 ↔ b p.val.1 p.val.2) (by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,g⟩ e
    apply propext
    change (q.val x y ↔ b x y) ↔ (q.val u v ↔ b u v)
    rcases e with e|e
    · exact iff_congr (e _ (props q).1) (e _ sb)
    · change Linked op x y v u at e
      rw [e _ (props q).1, e _ sb, (props q).2.2 v u (Ne.symm g), ob.2 v u (Ne.symm g)]
      tauto)

private def flipBy (b : Fin N → Fin N → Prop) (f : Components op → Prop) (x y : Fin N) :=
  ∃ h : x ≠ y, f (comp op x y h) ↔ b x y

private theorem flip_iff (f : Components op → Prop) (x y : Fin N) (h : x ≠ y) :
    flipBy b f x y ↔ (f (comp op x y h) ↔ b x y) :=
  ⟨fun ⟨_,g⟩ => g,fun g => ⟨h,g⟩⟩

include T in
private theorem realize (sb : Stable op b) (ob : Oriented b) (f : Components op → Prop) :
    ∃ q : Orders op, q.val = flipBy b f := by
  have s : Stable op (flipBy b f) := by
    intro a x y ne
    have h : x ≠ y := fun e => ne (congrArg (op a) e)
    rw [flip_iff f x y h, flip_iff f _ _ ne, move a x y ne h, sb a x y ne]
  have o : Oriented (flipBy b f) := by
    refine ⟨fun x ⟨h,_⟩ => h rfl,?_⟩
    intro x y h
    rw [flip_iff f x y h, flip_iff f y x h.symm, swap x y h, ob.2 x y h]
    tauto
  refine ⟨⟨flipBy b f,toOrder T s o,?_⟩,rfl⟩
  intro a x y h
  exact or_iff_not_imp_left.mpr fun ne => (s a x y ne).mp h

include T in
private theorem count (hc : Consistent op) : Nat.card (Orders op) = 2 ^ Nat.card (Components op) := by
  obtain ⟨b,sb,ob⟩ := orientable hc
  have bij : Function.Bijective (readBits sb ob) := by
    constructor
    · intro q q' e
      apply Subtype.ext
      funext x y
      apply propext
      by_cases h : x = y
      · subst y
        exact iff_of_false ((props q).2.1 x) ((props q').2.1 x)
      have he := congrFun e (comp op x y h)
      change (q.val x y ↔ b x y) = (q'.val x y ↔ b x y) at he
      have := Iff.of_eq he
      tauto
    · intro f
      obtain ⟨q,hq⟩ := realize T sb ob f
      refine ⟨q,?_⟩
      funext c
      obtain ⟨⟨⟨x,y⟩,h⟩,rfl⟩ := Quot.exists_rep c
      change (q.val x y ↔ b x y) = f (comp op x y h)
      rw [hq,flip_iff f x y h]
      apply propext
      tauto
  have : Finite (Components op) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  rw [Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fun]
  simp

include T in
theorem result :
    Nat.card (Orders op) = (if Consistent op then 2 ^ Nat.card (Components op) else 0) ∧
    Nat.card (Components op) ≤ N - 1 := by
  refine ⟨?_,upper T⟩
  split
  next h => exact count T h
  next h =>
    have : IsEmpty (Orders op) := ⟨fun q => h (necessary q)⟩
    simp

end LaverCount

theorem OMA.solution : type_of% @OMA.S_mo_284241_c2.main := by
  intro n op hs hd
  obtain ⟨e,u⟩ := LaverCount.result (op := op) ⟨Nat.two_pow_pos n,⟨n,rfl⟩,hs,hd⟩
  refine ⟨e,u,?_⟩
  rw [e]
  split
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr u
  · exact Nat.zero_le _
