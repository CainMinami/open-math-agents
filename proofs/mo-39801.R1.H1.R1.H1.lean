import OMAReductions.R_mo_39801_R1_H1_R1

/-!
# Cyclic cubic norm descent for MO 39801

Credit to @RGerhardt-Pressmind for statements/mo-39801.lean and
reductions/mo-39801.R1.lean, and to @para1lel for
reductions/mo-39801.R1.H1.R1.lean.

We use Chevalley's argument with finite congruence quotients. For a set S of
finite primes write s for the size of S plus the number of infinite places.
The local cube quotients have product of orders 3^(2s). S-units modulo
cubes have order 3^s. We construct s-1 auxiliary split primes T at which
the enlarged group of units surjects onto the local quotients.

The first inequality, applied to a new radical extension, then makes
restriction to the original places injective modulo cubes. Comparing
the S ∪ T unit norm index with the local obstruction indices forces
everywhere local norms to be global norms.

All subgroup indices below use the Mathlib convention in which
A.relIndex B is the index of the intersection in B.
-/

noncomputable section
namespace Kummer39801
open Subgroup

section
variable {G B : Type*} [CommGroup G] [CommGroup B]

def cub (A : Subgroup G) := A.map (powMonoidHom 3)

lemma mc {A : Subgroup G} {x : G} :
    x ∈ cub A ↔ ∃ y ∈ A, y^3 = x := Iff.rfl

lemma pc {A : Subgroup G} {x : G} (hx : x ∈ A) : x^3 ∈ cub A :=
  ⟨x,hx,rfl⟩

lemma cle (A : Subgroup G) : cub A ≤ A := by
  rintro _ ⟨x,hx,rfl⟩
  exact A.pow_mem hx 3

lemma cmap (A : Subgroup G) (f : G →* B) :
    cub (A.map f) = (cub A).map f := by
  unfold cub
  rw [map_map, map_map]
  congr 1
  ext x
  exact (map_pow f x 3).symm

lemma cmono {A M : Subgroup G} (h : A ≤ M) : cub A ≤ cub M :=
  map_mono h

lemma keepR {A B C : Subgroup G} (h : B ≤ C)
    (e : A.relIndex C ≠ 0) : A.relIndex B ≠ 0 :=
  mt (relIndex_eq_zero_of_le_right h) e

lemma keepL {A B C : Subgroup G} (h : A ≤ B)
    (e : A.relIndex C ≠ 0) : B.relIndex C ≠ 0 :=
  mt (relIndex_eq_zero_of_le_left h) e

lemma riEq {A B C : Subgroup G} (h : A ≤ B) (g : B ≤ C)
    (hn : A.relIndex C ≠ 0) (he : A.relIndex C ≤ B.relIndex C) : A = B := by
  have e := relIndex_mul_relIndex A B C h g
  rw [le_antisymm he (relIndex_le_of_le_left h hn)] at e
  exact le_antisymm h (relIndex_eq_one.mp
    ((mul_eq_right₀ (keepL h hn)).mp e))

lemma three {A B : Subgroup G} (e : A.relIndex B ≠ 0)
    {x : G} (hx : x ∈ B) (hn : x ∉ A) (h3 : x^3 ∈ A) :
    3 ≤ A.relIndex B := by
  have e1 : A.relIndex B ≠ 1 := fun h => hn (relIndex_eq_one.mp h hx)
  have e2 : A.relIndex B ≠ 2 := by
    intro h
    have m := A.pow_relIndex_mem hx
    rw [h] at m
    rw [pow_succ] at h3
    exact hn ((A.mul_mem_cancel_left m).mp h3)
  omega

lemma factor (f : G →* B) {A M : Subgroup G} (h : A ≤ M) :
    A.relIndex (f.ker ⊓ M) * (A.map f).relIndex (M.map f) =
    A.relIndex M := by
  rw [← relIndex_comap, comap_map_eq,
    ← inf_relIndex_right (A ⊔ f.ker) M, sup_inf_assoc_of_le _ h,
    ← relIndex_sup_left (f.ker ⊓ M) A]
  exact relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_right)

lemma idxmap (f : G →* B) {A M : Subgroup G} (h : A ≤ M) :
    (A.map f).relIndex (M.map f) = (A ⊔ (f.ker ⊓ M)).relIndex M := by
  rw [← relIndex_comap, comap_map_eq,
    ← inf_relIndex_right (A ⊔ f.ker) M, sup_inf_assoc_of_le _ h]

lemma icub (A : Subgroup G) (f : G →* B) (hf : Function.Injective f) :
    (cub (A.map f)).relIndex (A.map f) = (cub A).relIndex A := by
  rw [cmap, relIndex_map_map_of_injective _ _ hf]

lemma icubTop : (cub (⊤ : Subgroup G)).relIndex ⊤ =
    (powMonoidHom 3 : G →* G).range.index := by
  rw [relIndex_top_right, cub, ← MonoidHom.range_eq_map]

lemma icubSub (A : Subgroup G) :
    (cub A).relIndex A = (powMonoidHom 3 : A →* A).range.index := by
  rw [← icubTop, ← icub _ A.subtype A.subtype_injective, ← MonoidHom.range_eq_map,
    range_subtype]

/-- S-unit count using Hilbert 90. All groups are inside the larger field. -/
lemma globalBound (d n : G →* G) (M A : Subgroup G)
    (hD : d.ker ⊓ M = A) (hN : n.ker ⊓ M = M.map d)
    (hA : A.map n = cub A)
    (hdd : ((M.map d).map d).map d = cub (M.map d))
    (e : (cub M).relIndex M ≠ 0) (ea : (cub A).relIndex A ≠ 0)
    {u : G} (hu : u ∈ A) (huc : u ∈ cub M) (hnu : u ∉ cub A)
    {z : G} (hz : z ∈ d.ker) (hm : z ∈ M.map d)
    (hz3 : z^3 = 1) (hz' : z ∉ (M.map d).map d) :
    9 * (cub M).relIndex M ≤
      (cub A).relIndex A * ((cub A).relIndex (M.map n))^2 := by
  let H := M.map d
  have am : A ≤ M := hD ▸ inf_le_right
  have hm' : H ≤ M := show M.map d ≤ M by rw [← hN]; exact inf_le_right
  have dh : H.map d ≤ H := map_mono hm'
  have p : (H.map d).relIndex H = (cub A).relIndex (M.map n) := by
    change (H.map d).relIndex (M.map d) = _
    rw [idxmap d hm', ← hA, idxmap n am, hD, hN, sup_comm]
  have f := factor d dh
  rw [hdd] at f
  have g := factor d (cle M)
  rw [hD, ← cmap] at g
  have q := relIndex_inf_mul_relIndex (cub A) (cub M) A
  rw [inf_of_le_left (cmono am)] at q
  have i := three (keepR inf_le_right ea)
    (show u ∈ cub M ⊓ A from ⟨huc,hu⟩) hnu (pc hu)
  have hpos : (cub H).relIndex H ≠ 0 := by
    intro l
    exact e (by rw [← g, show (cub (M.map d)).relIndex (M.map d) = 0 from l, mul_zero])
  have j := three (keepR inf_le_right (keepL (show cub H ≤ H.map d by
      rw [← show (H.map d).map d = cub H from hdd]
      exact map_mono dh) hpos))
    (show z ∈ d.ker ⊓ H from ⟨hz,hm⟩) hz' (by rw [hz3]; exact one_mem _)
  have ib : 3 * (cub M).relIndex A ≤ (cub A).relIndex A :=
    (Nat.mul_le_mul_right _ i).trans_eq q
  have jb : 3 * (cub H).relIndex H ≤ ((cub A).relIndex (M.map n))^2 := by
    rw [← p, sq]
    have r := relIndex_mul_relIndex _ _ _ (show (H.map d).map d ≤ H.map d from
      map_mono dh) dh
    rw [show (H.map d).map d = cub H from hdd] at r
    rw [← r, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ j).trans_eq f)
  rw [← g]
  apply le_trans _ (Nat.mul_le_mul ib jb)
  change 9 * ((cub M).relIndex A * (cub H).relIndex H) ≤ _
  exact le_of_eq (by ring)

end
end Kummer39801

/-! The difference operator on local cube classes has cube zero in additive notation. -/

namespace Kummer39801
open Subgroup
section
variable {G B : Type*} [CommGroup G] [CommGroup B]

lemma tower {A B C : Subgroup G} (h : A ≤ B) :
    A.relIndex (B ⊓ C) * B.relIndex C = A.relIndex C := by
  rw [relIndex_inf_mul_relIndex, inf_of_le_left h]

lemma full {A B : Subgroup G} (h : A ⊔ B = ⊤) :
    A.relIndex B = A.index := by
  rw [← relIndex_sup_left B A, h, relIndex_top_right]

lemma contain {V A B : Subgroup G} (h : A ≤ V ⊔ B) (e : V.index ≠ 0) :
    V.relIndex A ≤ V.relIndex B := by
  rw [← relIndex_sup_left B V]
  exact relIndex_le_of_le_right h (mt index_eq_zero_of_relIndex_eq_zero e)

/-- The local nilpotent filtration forces a proper norm image. -/
lemma proper (j : G →* B) (n : B →* G) (d : B →* B)
    (V : Subgroup G) (W : Subgroup B)
    (hj : V ≤ W.comap j) (hn : W ≤ V.comap n) (hd : W ≤ W.comap d)
    (hnd : d.range ≤ V.comap n) (hdj : j.range ≤ W.comap d)
    (h2 : ∀ y, j (n y) / d (d y) ∈ W)
    (k : V.relIndex (W.comap j) ≤ 3)
    (size : 81 * W.index = V.index ^ 3) (e : V.index ≠ 0) :
    V ⊔ n.range ≠ ⊤ := by
  intro bad
  have ew : W.index ≠ 0 := by
    intro en
    rw [en, mul_zero] at size
    exact pow_ne_zero 3 e size.symm
  have r : j.range ≤ W ⊔ (d.range.map d) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨v,hv,_,⟨y,rfl⟩,rfl⟩ := mem_sup.mp (show x ∈ V ⊔ n.range by rw [bad]; trivial)
    exact mem_sup.mpr ⟨j v * (j (n y) / d (d y)), W.mul_mem (hj hv) (h2 y),
      _, ⟨d y,⟨y,rfl⟩,rfl⟩, by rw [map_mul, mul_assoc, div_mul_cancel]⟩
  have r' : j.range ≤ W ⊔ (W.comap d ⊓ d.range) := by
    intro x hx
    obtain ⟨w,hw,_,⟨y,_,rfl⟩,rfl⟩ := mem_sup.mp (r hx)
    exact mem_sup.mpr ⟨_, hw, _, ⟨(W.comap d).mul_mem_cancel_left (hd hw) |>.mp
      (hdj hx), ⟨y,rfl⟩⟩,rfl⟩
  have i := Nat.mul_le_mul (contain r' ew) (contain r ew)
  rw [← relIndex_comap W d d.range, tower hd] at i
  have l := i.trans (relIndex_le_of_le_right hnd (mt index_eq_zero_of_relIndex_eq_zero ew))
  have a := Nat.mul_le_mul_right V.index l
  have m := relIndex_mul_index hn
  rw [index_comap, full bad] at m
  rw [m] at a
  have b := relIndex_mul_index hj
  rw [index_comap] at b
  have c := Nat.mul_le_mul_right (W.relIndex j.range) k
  rw [b] at c
  have u : V.index ^ 3 ≤ 9 * W.index := calc
    _ = V.index * V.index * V.index := by ring
    _ ≤ (3 * W.relIndex j.range) * (3 * W.relIndex j.range) * V.index :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul c c)
    _ = 9 * (W.relIndex j.range * W.relIndex j.range * V.index) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a
  omega

end
end Kummer39801

/-! Principal congruence subgroups in the global field. No local logarithm is needed. -/

namespace Kummer39801
open Subgroup
section
variable {G : Type*} [CommGroup G]

lemma cyclicBound {A B : Subgroup G} {x : G} (h : x^3 ∈ A)
    (e : ∀ y ∈ B, ∃ i : ℕ, y / x^i ∈ A) : A.relIndex B ≤ 3 := by
  let f := QuotientGroup.mk' A
  have hx : f x ^ 3 = 1 := by rw [← map_pow]; exact QuotientGroup.eq_one_iff _ |>.mpr h
  have g : B.map f ≤ zpowers (f x) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := e y hy
    have he : f (y / x^i) = 1 := (QuotientGroup.eq_one_iff _).mpr hi
    rw [map_div, map_pow, div_eq_one] at he
    rw [he]
    exact pow_mem (mem_zpowers _) _
  have k : f.ker = A := QuotientGroup.ker_mk' A
  have fin : Nat.card (zpowers (f x)) ≠ 0 := by
    rw [Nat.card_zpowers]
    exact ne_zero_of_dvd_ne_zero (by decide : 3 ≠ 0) (orderOf_dvd_of_pow_eq_one hx)
  have hi := relIndex_le_of_le_right (H := ⊥) g (by rwa [relIndex_bot_left])
  rw [relIndex_bot_left, relIndex_bot_left, Nat.card_zpowers] at hi
  rw [← k, relIndex_ker]
  exact hi.trans (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hx))

end

variable {K : Type} [Field K] [CharZero K]
abbrev Vn (K : Type) [Field K] := Valuation K (WithZero (Multiplicative ℤ))

lemma val1 {u : (WithZero (Multiplicative ℤ))} {n : ℕ} (hn : n ≠ 0) :
    u ^ n = 1 ↔ u = 1 := by
  simpa only [one_pow] using
    (pow_left_inj₀ (show 0 ≤ u from zero_le) (show (0 : WithZero (Multiplicative ℤ)) ≤ 1 from zero_le) hn)

omit [CharZero K] in
lemma v3 (v : Vn K) : v 3 ≤ 1 := by
  rw [show (3 : K) = 1+1+1 by norm_num]
  exact v.map_add_le (v.map_add_le v.map_one.le v.map_one.le) v.map_one.le

lemma vp (v : Vn K) : 0 < v 3 := v.pos_iff.mpr (by norm_num)

def un (v : Vn K) : Subgroup Kˣ where
  carrier := {x | v x = 1}
  one_mem' := v.map_one
  mul_mem' {a b} ha hb := show v ((a:K)*b) = 1 by rw [map_mul,show v a = 1 from ha,show v b = 1 from hb,mul_one]
  inv_mem' {a} ha := show v (↑(a⁻¹) : K) = 1 by rw [Units.val_inv_eq_inv_val,v.map_inv,show v a = 1 from ha,inv_one]

omit [CharZero K] in
lemma small1 {v : Vn K} {x : K} (h : v (x-1) < 1) : v x = 1 :=
  (v.map_eq_of_sub_lt (by rwa [map_one] : v (x-1) < v 1)).trans v.map_one

def near (v : Vn K) (n : ℕ) : Subgroup Kˣ where
  carrier := {x | v ((x : K)-1) < v 3^n}
  one_mem' := by
    change v ((1:K)-1) < _
    rw [sub_self,map_zero]
    exact pow_pos (vp v) _
  mul_mem' {x y} hx hy := by
    change v ((x:K)-1) < v 3^n at hx
    change v ((x:K)*(y:K)-1) < _
    rw [show (x:K)*y-1 = (x:K)*(y-1)+(x-1) by ring]
    apply v.map_add_lt _ hx
    rw [map_mul, small1 (hx.trans_le (pow_le_one₀ zero_le (v3 v))),one_mul]
    exact hy
  inv_mem' {x} hx := by
    change v ((x:K)-1) < v 3^n at hx
    change v ((↑(x⁻¹):K)-1) < _
    rw [Units.val_inv_eq_inv_val,show (x:K)⁻¹-1 = (1-x)/(x:K) by field_simp,
      v.map_div, small1 (hx.trans_le (pow_le_one₀ zero_le (v3 v))),div_one,v.map_sub_swap]
    exact hx

lemma mn {v : Vn K} {n : ℕ} {x : Kˣ} :
    x ∈ near v n ↔ v ((x:K)-1) < v 3^n := Iff.rfl

lemma nunit (v : Vn K) (n : ℕ) : near v n ≤ un v :=
  fun _ h => small1 ((mn.mp h).trans_le (pow_le_one₀ zero_le (v3 v)))

lemma nmono (v : Vn K) {n m : ℕ} (h : m ≤ n) : near v n ≤ near v m :=
  fun _ hx => (mn.mp hx).trans_le (pow_le_pow_of_le_one zero_le (v3 v) h)

lemma ndiv {v : Vn K} {y : Kˣ} (h : y ∈ un v) (x : Kˣ) (n : ℕ) :
    x / y ∈ near v n ↔ v ((x:K)-y) < v 3^n := by
  rw [mn, Units.val_div_eq_div_val, div_sub_one y.ne_zero,
    v.map_div,show v y = 1 from h,div_one]

def gam (v : Vn K) (n : ℕ := 2) := cub ⊤ ⊔ near v n

lemma mg {v : Vn K} {x : Kˣ} {n : ℕ} :
    x ∈ gam v n ↔ ∃ y : Kˣ, x / y^3 ∈ near v n := by
  constructor
  · rintro h
    obtain ⟨_,⟨y,_,rfl⟩,z,hz,rfl⟩ := mem_sup.mp h
    exact ⟨y, by simpa [powMonoidHom_apply] using hz⟩
  · rintro ⟨y,h⟩
    exact mem_sup.mpr ⟨_,pc (mem_top y),_,h,mul_div_cancel _ _⟩

def Root (w : Kˣ) := w^3 = 1 ∧ w ≠ 1

namespace Root
omit [CharZero K]
variable {w : Kˣ}

lemma one (h : Root w) (v : Vn K) : w ∈ un v := by
  apply (val1 (n:=3) (by decide)).mp
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h.1]
  exact v.map_one

lemma eqn (h : Root w) : (w:K)^2 + w + 1 = 0 := by
  have a : (w:K)^3 = 1 := by rw [← Units.val_pow_eq_pow_val,h.1]; rfl
  have b : (w:K)-1 ≠ 0 := sub_ne_zero.mpr fun e => h.2 (Units.ext e)
  apply (mul_eq_zero.mp (show ((w:K)-1)*((w:K)^2+w+1) = 0 by linear_combination a)).resolve_left b

lemma dist (h : Root w) (v : Vn K) : v ((w:K)-1)^2 = v 3 := by
  rw [← map_pow, show ((w:K)-1)^2 = -(3*(w:K)) by linear_combination h.eqn,
    v.map_neg, map_mul,show v w = 1 from h.one v,mul_one]

end Root
end Kummer39801

/-! Separation of the three roots, including places above three. -/

namespace Kummer39801
open Subgroup
variable {K : Type} [Field K] [CharZero K] {w : Kˣ} {v : Vn K}

lemma raise_aux {u : Kˣ} (h : v ((u:K)-1)^2 < v 3) :
    v ((u:K)^3-1) = v ((u:K)-1) * v 3 := by
  let t := (u:K)-1
  have ht : v t < 1 := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    rw [one_pow]
    exact h.trans_le (v3 v)
  have e : v (t^2+3*t) < v 3 := by
    apply v.map_add_lt
    · rwa [map_pow]
    rw [map_mul]
    exact mul_lt_of_lt_one_right (vp v) ht
  rw [show (u:K)^3-1 = t*(t^2+3*t+3) by dsimp [t]; ring,
    map_mul,v.map_add_eq_of_lt_right e]

lemma raiseN {n : ℕ} (hn : 1 ≤ n) {u : Kˣ} (h : u ∈ near v n) :
    u^3 ∈ near v (n+1) := by
  have a := mn.mp (nmono v hn h)
  rw [pow_one] at a
  have b := (pow_le_of_le_one zero_le (a.le.trans (v3 v)) (by decide : 2 ≠ 0)).trans_lt a
  rw [mn, Units.val_pow_eq_pow_val, raise_aux b,pow_succ]
  exact mul_lt_mul_of_pos_right (mn.mp h) (vp v)

lemma Root.far (hw : Root w) {n : ℕ} (hn : 1 ≤ n) : w ∉ near v n := by
  intro h
  have a := mn.mp (nmono v hn h)
  rw [pow_one] at a
  exact ((pow_le_of_le_one zero_le (a.le.trans (v3 v)) (by decide : 2 ≠ 0)).trans_lt a).ne
    (hw.dist v)

lemma Root.sep (hw : Root w) {n : ℕ} (hn : 1 ≤ n) {u : Kˣ}
    (h : u^3 ∈ near v (n+1)) : ∃ i : ℕ, u / w^i ∈ near v n := by
  let t := v ((w:K)-1)
  have te : t^2 = v 3 := hw.dist v
  have tl : t ≤ 1 := (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    (by rw [one_pow,te]; exact v3 v)
  have hh := mn.mp h
  rw [Units.val_pow_eq_pow_val] at hh
  have sub : ∃ i : ℕ, v ((u:K) - (↑(w^i) : K)) < t := by
    by_contra! bad
    have p := mul_le_mul' (mul_le_mul' (bad 0) (bad 1)) (bad 2)
    simp only [pow_zero,pow_one,Units.val_one,Units.val_pow_eq_pow_val,← map_mul] at p
    rw [show ((u:K)-1)*(u-w)*((u:K)-(w:K)^2) = (u:K)^3-1 by
      linear_combination ((u:K)-1)*((w:K)-u-1)*hw.eqn] at p
    refine (p.trans_lt hh).not_ge ?_
    calc
      v 3^(n+1) ≤ v 3^2 := pow_le_pow_of_le_one zero_le (v3 v) (by omega)
      _ = t*t*(t*t) := by rw [← te, sq, sq]
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_of_le_one_right zero_le tl)
  obtain ⟨i,hi⟩ := sub
  refine ⟨i,?_⟩
  let y := u / w^i
  have a : v ((y:K)-1) < t := by
    rw [show (y:K) = (u:K)/(↑(w^i):K) from Units.val_div_eq_div_val _ _,
      div_sub_one (w^i).ne_zero,v.map_div,
      show v (↑(w^i):K) = 1 from (un v).pow_mem (hw.one v) i,div_one]
    exact hi
  have b : v ((y:K)-1)^2 < v 3 := by
    rw [← te]
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mpr a
  have c : y^3 = u^3 := by
    dsimp [y]
    rw [div_pow, ← pow_mul, mul_comm i, pow_mul,hw.1,one_pow,div_one]
  rw [← Units.val_pow_eq_pow_val,← c,Units.val_pow_eq_pow_val, raise_aux b,
    pow_succ,mul_lt_mul_iff_left₀ (vp v)] at hh
  exact hh

end Kummer39801

/-! Compute the finite index of consecutive congruence levels using ideal norms. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField
abbrev Pl (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

lemma disc {x : WithZero (Multiplicative ℤ)} {m : ℤ} :
    x < exp m ↔ x ≤ exp (m-1) := by
  by_cases hx : x = 0
  · rw [hx]; exact iff_of_true exp_pos zero_le
  rw [← exp_log hx,exp_lt_exp,exp_le_exp]; omega

lemma stepNear {K : Type} [Field K] {v : Vn K} {a b c : K}
    {r : WithZero (Multiplicative ℤ)} (h : v (a-b) < r) (g : v (b-c) < r) :
    v (a-c) < r := by simpa only [sub_add_sub_cancel] using v.map_add_lt h g

variable {K : Type} [Field K] [NumberField K] (p : Pl K)
abbrev va := p.valuation K
def dep := multiplicity p.asIdeal (Ideal.span {(3 : 𝓞 K)})
def weight := Ideal.absNorm p.asIdeal ^ dep p

lemma wpos : weight p ≠ 0 := pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)

lemma dep_val : va p 3 = exp (-(dep p : ℤ)) := by
  have h := p.valuation_of_algebraMap (K:=K) (3:𝓞 K)
  change va p (algebraMap (𝓞 K) K 3) = _ at h
  rw [map_ofNat (algebraMap (𝓞 K) K),p.intValuation_eq_exp_neg_multiplicity (by norm_num)] at h
  exact h

lemma bare (a b : 𝓞 K) (m : ℕ) :
    Ideal.Quotient.mk (p.asIdeal^m) a = Ideal.Quotient.mk (p.asIdeal^m) b ↔
    va p (algebraMap (𝓞 K) K a - algebraMap (𝓞 K) K b) ≤ exp (-(m:ℤ)) := by
  rw [Ideal.Quotient.eq, ← map_sub,va, valuation_of_algebraMap,
    intValuation_le_pow_iff_mem]

lemma redMap (m : ℕ) :
    ∃ f : K → 𝓞 K ⧸ p.asIdeal^m,
      (∀ x y, va p x ≤ 1 → va p y ≤ 1 →
        (f x = f y ↔ va p (x-y) ≤ exp (-(m:ℤ)))) ∧
      ∀ t, ∃ x, va p x ≤ 1 ∧ f x = t := by
  let i := algebraMap (𝓞 K) K
  let r := exp (-(m:ℤ))
  have aux (x : K) : ∃ a : 𝓞 K, va p x ≤ 1 → va p (i a-x) < r := by
    by_cases h : va p x ≤ 1
    · obtain ⟨a,ha⟩ := p.exists_valuation_sub_lt_of_integer h (Units.mk0 r exp_pos.ne')
      exact ⟨a, fun _ => ha⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose a ha using aux
  have trans {x y z : K} (h : va p (x-y) ≤ r) (g : va p (y-z) ≤ r) :
      va p (x-z) ≤ r := by simpa only [sub_add_sub_cancel] using (va p).map_add_le h g
  have rev {x : K} (h : va p x ≤ 1) : va p (x-i (a x)) ≤ r := by
    rw [(va p).map_sub_swap]; exact (ha x h).le
  refine ⟨fun x => Ideal.Quotient.mk _ (a x),fun x y hx hy => (bare p _ _ _).trans
    ⟨fun h => trans (rev hx) (trans h (ha y hy).le),
     fun h => trans (ha x hx).le (trans h (rev hy))⟩, ?_⟩
  intro t
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective t
  have hb : va p (i b) ≤ 1 := p.valuation_le_one b
  exact ⟨_,hb,(bare p _ _ _).mpr (ha _ hb).le⟩

lemma unitFin (n : ℕ) : (near (va p) n).relIndex (un (va p)) ≠ 0 := by
  let v := va p
  let m := n * dep p + 1
  obtain ⟨f,hf,_⟩ := redMap p m
  have hv : v 3 ^ n = exp (-((n*dep p : ℕ):ℤ)) := by
    rw [show v 3 = _ from dep_val p,← exp_nsmul,nsmul_eq_mul]
    simp
  let U := un v
  let Q := (near v n).subgroupOf U
  let g := Function.surjInv (QuotientGroup.mk'_surjective Q)
  have := Ideal.finiteQuotientOfFreeOfNeBot (p.asIdeal^m) (pow_ne_zero _ p.ne_bot)
  apply index_ne_zero_iff_finite.mpr
  apply Finite.of_injective (fun x : U ⧸ Q => f (g x).val)
  intro x y e
  have u (x : U) : v x.val = 1 := x.property
  have l := (hf _ _ (u (g x)).le (u (g y)).le).mp e
  have t : (g x).val / (g y).val ∈ near v n := by
    rw [ndiv (g y).property, hv,disc]
    simpa only [m,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg] using l
  have z : QuotientGroup.mk' Q (g x) = QuotientGroup.mk' Q (g y) :=
    QuotientGroup.eq_iff_div_mem.mpr t
  simpa only [g,Function.surjInv_eq] using z

lemma layer (n : ℕ) :
    (near (va p) (n+1)).relIndex (near (va p) n) = weight p := by
  let v := va p
  obtain ⟨c,hc⟩ := p.valuation_surjective K (v 3^n * exp (-1))
  change v c = _ at hc
  have cp : 0 < v c := hc.symm ▸ mul_pos (pow_pos (vp v) _) exp_pos
  have cn := v.pos_iff.mp cp
  have small (x : K) : v x < v 3^n ↔ v x ≤ v c := by
    rw [hc,show v 3 = _ from dep_val p, ← exp_nsmul,← exp_add,disc,sub_eq_add_neg]
  have smaller (x : K) : v x < v 3^(n+1) ↔ v x ≤ v c * v 3 := by
    rw [hc, pow_succ, mul_right_comm, show v 3 = _ from dep_val p,
      ← exp_nsmul,← exp_add,← exp_add,disc,sub_eq_add_neg]
  let U := near v n
  let Q := (near v (n+1)).subgroupOf U
  let g := Function.surjInv (QuotientGroup.mk'_surjective Q)
  let z (x : U) := ((x.val:K)-1)/c
  have hz (x : U) : v (z x) ≤ 1 := by
    dsimp only [z]
    rw [v.map_div, div_le_one₀ cp,← small]
    exact x.property
  obtain ⟨f,hf,hs⟩ := redMap p (dep p)
  have iff' (x y : U) : f (z x) = f (z y) ↔
      QuotientGroup.mk' Q x = QuotientGroup.mk' Q y := by
    rw [hf _ _ (hz x) (hz y),← dep_val p,QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
    change v (z x - z y) ≤ v 3 ↔ x.val/y.val ∈ near v (n+1)
    rw [ndiv (nunit v n y.property),smaller]
    dsimp only [z]
    rw [← sub_div,sub_sub_sub_cancel_right, v.map_div,div_le_iff₀ cp,mul_comm]
  rw [weight, ← map_pow,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x : U ⧸ Q => f (z (g x))) ⟨?_,?_⟩
  · intro x y e
    simpa only [g,Function.surjInv_eq] using (iff' (g x) (g y)).mp e
  intro t
  obtain ⟨y,hy,rfl⟩ := hs t
  have a : v ((1+c*y)-1) < v 3^n := by
    rw [add_sub_cancel_left,small,map_mul]
    exact mul_le_of_le_one_right zero_le hy
  have b : 1+c*y ≠ 0 := v.ne_zero_iff.mp (by
    rw [small1 (a.trans_le (pow_le_one₀ zero_le (v3 v)))]
    exact one_ne_zero)
  let x : U := ⟨Units.mk0 _ b,a⟩
  refine ⟨QuotientGroup.mk' Q x, ((iff' _ x).mpr (Function.surjInv_eq _ _)).trans ?_⟩
  change f ((1+c*y-1)/c) = _
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ cn]

end Kummer39801

/-! The local cube quotient has order 9 times the local factor of the norm of (3). -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField

lemma freeCub (G : Type*) [CommGroup G] [Module.Free ℤ (Additive G)]
    [Module.Finite ℤ (Additive G)] :
    (powMonoidHom 3 : G →* G).range.index = 3 ^ Module.finrank ℤ (Additive G) := by
  rw [← AddSubgroup.index_range_nsmul]
  rfl

lemma multCub : (cub (⊤ : Subgroup (Multiplicative ℤ))).relIndex ⊤ = 3 := by
  rw [icubTop]
  change (nsmulAddMonoidHom 3 : ℤ →+ ℤ).range.index = _
  rw [AddSubgroup.index_range_nsmul,Module.finrank_self,pow_one]

section
variable {G : Type*} [CommGroup G]

lemma unitCubes (U : Subgroup G) (P : Subgroup G) (hu : P ≤ U)
    (h : ∀ x : G, x^3 ∈ U → x ∈ U) :
    (cub ⊤ ⊔ P) ⊓ U = P ⊔ cub U := by
  rw [sup_comm, sup_inf_assoc_of_le _ hu]
  congr 1
  apply le_antisymm _ (le_inf (cmono le_top) (cle U))
  rintro _ ⟨⟨x,_,rfl⟩,hx⟩
  exact pc (h x hx)

lemma scaleIndex (U P : Subgroup G) (hu : P ≤ U) (e : P.relIndex U ≠ 0) :
    (P ⊔ cub U).relIndex U =
      P.relIndex ((P.comap (powMonoidHom 3)) ⊓ U) := by
  let f : G →* G := powMonoidHom 3
  have hc : P ≤ P.comap f := fun _ hx => P.pow_mem hx _
  have a := tower (C:=U) hc
  rw [relIndex_comap] at a
  have b := relIndex_mul_relIndex P (P ⊔ cub U) U le_sup_left (sup_le hu (cle U))
  rw [relIndex_sup_left] at b
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (keepR (cle U) e))
  rw [b,mul_comm]
  exact a.symm

lemma outsideIndex {B : Type*} [CommGroup B] (f : G →* B)
    (h : Function.Surjective f) (P : Subgroup G) (hp : P ≤ f.ker) :
    ((cub ⊤ ⊔ P) ⊔ f.ker).index = (cub (⊤ : Subgroup B)).relIndex ⊤ := by
  rw [sup_assoc,sup_eq_right.mpr hp,← comap_map_eq,index_comap_of_surjective _ h,
    ← cmap,map_top_of_surjective f h,relIndex_top_right]

end

variable {K : Type} [Field K] [NumberField K] (p : Pl K)
abbrev ordM : Kˣ →* Multiplicative ℤ := p.valuationOfNeZero

lemma kerOrd : (ordM p).ker = un (va p) := by
  ext x
  change ordM p x = 1 ↔ va p x = 1
  rw [va,← valuationOfNeZero_eq]
  exact WithZero.coe_injective.eq_iff.symm

lemma ordSurj : Function.Surjective (ordM p) := by
  intro t
  obtain ⟨x,h⟩ := p.valuation_surjective K t
  have nx := (va p).ne_zero_iff.mp (h ▸ WithZero.coe_ne_zero)
  refine ⟨Units.mk0 x nx,WithZero.coe_injective ?_⟩
  exact (p.valuationOfNeZero_eq _).trans h

lemma relGam {w : Kˣ} (hw : Root w) {n : ℕ} (hn : 1 ≤ n) :
    (gam (va p) (n+1)).relIndex (un (va p)) = 3 * weight p := by
  let v := va p
  let U := un v
  let P := near v (n+1)
  let S := near v n
  let H := P.comap (powMonoidHom 3) ⊓ U
  have hp : P ≤ U := nunit _ _
  have hs : S ≤ H := le_inf (fun _ h => raiseN hn h) (nunit _ _)
  have hi : S.relIndex H = 3 := by
    apply le_antisymm
    · exact cyclicBound (x:=w) (by rw [hw.1]; exact S.one_mem) fun _ h => hw.sep hn h.1
    · have h3 : w^3 ∈ P := by rw [hw.1]; exact P.one_mem
      exact three (keepR (show H ≤ U from inf_le_right) (unitFin p n))
        (show w ∈ H from ⟨h3,hw.one v⟩) (hw.far hn) (by rw [hw.1]; exact S.one_mem)
  have rt (x : Kˣ) (hx : x^3 ∈ U) : x ∈ U := by
    change v (↑(x^3):K) = 1 at hx
    rwa [Units.val_pow_eq_pow_val,map_pow,val1 (by decide : 3 ≠ 0)] at hx
  unfold gam
  rw [← inf_relIndex_left, inf_comm, unitCubes U P hp rt, scaleIndex U P hp (unitFin p _)]
  change P.relIndex H = _
  rw [← relIndex_mul_relIndex P S H (nmono v (Nat.le_succ n)) hs,hi,mul_comm,layer]

lemma sizeGam {w : Kˣ} (hw : Root w) {n : ℕ} (hn : 1 ≤ n) :
    (gam (va p) (n+1)).index = 9 * weight p := by
  have h := outsideIndex _ (ordSurj p) (near (va p) (n+1))
    (by rw [kerOrd]; exact nunit _ _)
  rw [kerOrd,multCub] at h
  have e := relIndex_mul_index (show gam (va p) (n+1) ≤
    gam (va p) (n+1) ⊔ un (va p) from le_sup_left)
  rw [relIndex_sup_left,relGam p hw hn] at e
  rw [← e,show (gam (va p) (n+1) ⊔ un (va p)).index = 3 from h]
  ring

lemma good {w : Kˣ} (hw : Root w) : (gam (va p)).index ≠ 0 := by
  rw [sizeGam p hw (n:=1) le_rfl]
  exact mul_ne_zero (by decide) (wpos p)

lemma deep {w : Kˣ} (hw : Root w) : gam (va p) 3 = gam (va p) 2 := by
  have h := sizeGam p hw (n:=2) (by decide)
  have a : gam (va p) 3 ≤ gam (va p) 2 := sup_le_sup_left (nmono _ (by decide : 2 ≤ 3)) _
  apply riEq a (show gam (va p) 2 ≤ ⊤ from le_top)
  · rw [relIndex_top_right,h]; exact mul_ne_zero (by decide) (wpos p)
  rw [relIndex_top_right,relIndex_top_right,h,sizeGam p hw (n:=1) le_rfl]

end Kummer39801

/-! Dirichlet rank and the contribution of the torsion subgroup to the cube index. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField Classical

lemma multSub (H : Subgroup (Multiplicative ℤ)) (h : H ≠ ⊥) :
    (cub H).relIndex H = 3 := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α:=H)
  have hn : x ≠ 1 := by
    intro e
    apply h
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨n,en⟩ := hx ⟨y,hy⟩
    change x^n = _ at en
    rw [e,one_zpow] at en
    exact (congrArg Subtype.val en).symm
  let f := zpowersHom H x
  have hi : Function.Injective f := by
    intro a b e
    have t : x ^ (a.toAdd-b.toAdd) = 1 := by rw [zpow_sub,← div_eq_mul_inv,div_eq_one]; exact e
    by_contra g
    exact hn (zpow_left_injective (show a.toAdd-b.toAdd ≠ 0 from sub_ne_zero.mpr fun h => g (Multiplicative.toAdd.injective h))
      (t.trans (one_zpow _).symm))
  have hs : Function.Surjective f := by
    intro a
    obtain ⟨n,hn⟩ := hx a
    exact ⟨Multiplicative.ofAdd n,hn⟩
  rw [icubSub,← icubTop,← map_top_of_surjective f hs,icub _ f hi,multCub]

variable {K : Type} [Field K] [NumberField K]

def su (S : Finset (Pl K)) : Subgroup Kˣ where
  carrier := {x | ∀ p ∉ S, x ∈ un (va p)}
  one_mem' := fun _ _ => one_mem _
  mul_mem' ha hb := fun p hp => (un (va p)).mul_mem (ha p hp) (hb p hp)
  inv_mem' ha := fun p hp => (un (va p)).inv_mem (ha p hp)

lemma ms {x : Kˣ} {S : Finset (Pl K)} :
    x ∈ su S ↔ ∀ p ∉ S, va p x = 1 := Iff.rfl

lemma suc {x : Kˣ} {S : Finset (Pl K)} : x^3 ∈ su S ↔ x ∈ su S := by
  simp only [ms, Units.val_pow_eq_pow_val,map_pow,val1 (by decide : 3 ≠ 0)]

lemma smono {S T : Finset (Pl K)} (h : S ⊆ T) : su S ≤ su T :=
  fun _ hx p hp => hx p fun e => hp (h e)

omit [NumberField K] in
lemma Root.prim {w : Kˣ} (h : Root w) : IsPrimitiveRoot (w:K) 3 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_eq_prime (by rw [← Units.val_pow_eq_pow_val,h.1];rfl)
    (fun e => h.2 (Units.ext e))

abbrev arch (K : Type) [Field K] [NumberField K] := Fintype.card (InfinitePlace K)
def dimS (S : Finset (Pl K)) := arch K + S.card

lemma Root.rank {w : Kˣ} (h : Root w) : 2 * arch K = Module.finrank ℚ K := by
  open InfinitePlace in
    have hr := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
      (by decide : 2 < 3) h.prim
    rw [arch,card_eq_nrRealPlaces_add_nrComplexPlaces,← card_add_two_mul_card_eq_rank,hr,
      zero_add,zero_add]

lemma ordUnits : su (∅ : Finset (Pl K)) =
    (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range := by
  let i := algebraMap (𝓞 K) K
  ext x
  constructor
  · intro hx
    have lift (y : Kˣ) (hy : y ∈ su (∅ : Finset (Pl K))) :=
      mem_integers_of_valuation_le_one K y fun p => (ms.mp hy p (by simp)).le
    obtain ⟨a,ha⟩ := lift x hx
    obtain ⟨b,hb⟩ := lift _ ((su _).inv_mem hx)
    have ab : a*b = 1 := by
      apply RingOfIntegers.coe_injective
      rw [map_mul, ha,hb,map_one]
      exact x.val_inv
    exact ⟨⟨a,b,ab,(mul_comm _ _).trans ab⟩,Units.ext ha⟩
  rintro ⟨a,rfl⟩
  intro p _
  change va p (i a) = 1
  exact p.valuation_eq_one_iff_notMem.mpr (fun e =>
    p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ e a.isUnit))

lemma ordCount {w : Kˣ} (hw : Root w) :
    (cub (su (∅ : Finset (Pl K)))).relIndex (su ∅) = 3 ^ arch K := by
  let G := (𝓞 K)ˣ
  let T := NumberField.Units.torsion K
  let f : G →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have fi : Function.Injective f := Units.map_injective RingOfIntegers.coe_injective
  have e : su (∅ : Finset (Pl K)) = (⊤ : Subgroup G).map f :=
    ordUnits.trans f.range_eq_map
  have ew : w ∈ su (∅ : Finset (Pl K)) := fun p _ => hw.one (va p)
  obtain ⟨a,ha⟩ := (show w ∈ f.range by rwa [← ordUnits])
  have ap : IsPrimitiveRoot (a.val : 𝓞 K) 3 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have h : a^3 = 1 := fi (by rw [map_pow,ha,hw.1,map_one])
    exact orderOf_eq_prime (by rw [← Units.val_pow_eq_pow_val,h];rfl) fun g =>
      hw.2 (ha.symm.trans ((congrArg f (Units.ext g)).trans (map_one _)))
  have ht : (cub T).relIndex T = 3 := by
    rw [← bot_sup_eq (cub T),scaleIndex T ⊥ bot_le
      (by rw [relIndex_bot_left];exact Nat.card_pos.ne'),relIndex_bot_left]
    have r : (⊥ : Subgroup G).comap (powMonoidHom 3) ⊓ T = rootsOfUnity 3 (𝓞 K) := by
      ext x
      change (x^3 = 1 ∧ x ∈ T) ↔ x^3 = 1
      exact ⟨And.left,fun h => ⟨h,(CommGroup.mem_torsion _).mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,h⟩)⟩⟩
    rw [r,ap.card_rootsOfUnity]
  have oq := outsideIndex (G := (𝓞 K)ˣ) (B := (𝓞 K)ˣ ⧸ T) (QuotientGroup.mk' T)
    (by exact QuotientGroup.mk'_surjective T) ⊥ bot_le
  rw [sup_bot_eq, show (QuotientGroup.mk' T).ker = T from QuotientGroup.ker_mk' T,
    icubTop,freeCub,NumberField.Units.finrank_modTorsion] at oq
  have ct : (cub (⊤ : Subgroup G)).relIndex T = 3 := by
    have pp (x : G) (h : x^3 ∈ T) : x ∈ T :=
      (CommGroup.mem_torsion _).mpr (((CommGroup.mem_torsion _).mp h).of_pow (by decide))
    have r := unitCubes T ⊥ bot_le pp
    rw [sup_bot_eq,bot_sup_eq] at r
    rw [← inf_relIndex_right,r,ht]
  have z := relIndex_mul_index (show cub (⊤ : Subgroup G) ≤ cub ⊤ ⊔ T from le_sup_left)
  rw [relIndex_sup_left,ct,oq] at z
  have pos : 0 < arch K := Fintype.card_pos
  rw [e,icub _ _ fi,relIndex_top_right,← z,← pow_succ',show NumberField.Units.rank K + 1 =
    arch K from Nat.sub_add_cancel pos]

end Kummer39801

/-! Adding a prime multiplies the S-unit cube index by three. Choosing a large S. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField Classical nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

def pria (p : Pl K) : (Ideal (𝓞 K))⁰ :=
  ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot⟩

lemma away (p q : Pl K) (h : p ≠ q) : ¬ q.asIdeal ∣ p.asIdeal :=
  fun d => h (HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top
    (Ideal.dvd_iff_le.mp d)))

lemma aval (p : Pl K) {a : 𝓞 K} (ha : a ≠ 0) :
    va p (algebraMap (𝓞 K) K a) = exp (-(multiplicity p.asIdeal (Ideal.span {a}):ℤ)) :=
  (p.valuation_of_algebraMap a).trans (p.intValuation_eq_exp_neg_multiplicity ha)

lemma ordnz (S : Finset (Pl K)) (p : Pl K) (hp : p ∈ S) :
    (su S).map (ordM p) ≠ ⊥ := by
  let n := Fintype.card (ClassGroup (𝓞 K))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have he : ClassGroup.mk0 (pria p ^ n) = 1 := by rw [map_pow]; exact pow_card_eq_one
  have hpr : (p.asIdeal ^ n).IsPrincipal := (ClassGroup.mk0_eq_one_iff _).mp he
  obtain ⟨a,ha⟩ := hpr.principal
  change p.asIdeal ^ n = Ideal.span {a} at ha
  have na : a ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr
    (ha ▸ pow_ne_zero n p.ne_bot)
  let x := Units.mk0 (algebraMap (𝓞 K) K a) ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr na)
  have hu : x ∈ su S := by
    intro q hq
    apply q.valuation_eq_one_iff_notMem.mpr
    intro m
    have hle := (Ideal.span_singleton_le_iff_mem _).mpr m
    rw [← ha] at hle
    exact away p q (by rintro rfl; contradiction)
      (q.prime.dvd_of_dvd_pow (Ideal.dvd_iff_le.mpr hle))
  intro e
  have hx : ordM p x ∈ (su S).map (ordM p) := ⟨_,hu,rfl⟩
  rw [e,mem_bot] at hx
  have u : va p x = 1 := (show x ∈ un (va p) by rw [← kerOrd]; exact hx)
  have t : a ∈ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp (ha ▸ Ideal.pow_le_self hn)
  exact p.valuation_eq_one_iff_notMem.mp u t

lemma suCount {w : Kˣ} (hw : Root w) (S : Finset (Pl K)) :
    (cub (su S)).relIndex (su S) = 3^dimS S := by
  induction S using Finset.induction_on with
  | empty => simpa [dimS] using ordCount hw
  | @insert p S hp ih =>
    let T := insert p S
    have eq : (ordM p).ker ⊓ su T = su S := by
      rw [kerOrd]
      ext x
      constructor
      · rintro ⟨e,f⟩ q hq
        by_cases h : q = p
        · exact h.symm ▸ e
        exact f q (by simp [T,h,hq])
      exact fun h => ⟨h p hp,smono (Finset.subset_insert _ _) h⟩
    have a := factor (ordM p) (cle (su T))
    rw [eq,← cmap,multSub _ (ordnz T p (by simp [T]))] at a
    have g : cub (su T) ⊓ su S = cub (su S) := by
      refine le_antisymm ?_ (le_inf (cmono (smono (Finset.subset_insert _ _))) (cle _))
      rintro _ ⟨⟨x,_,rfl⟩,hx⟩
      exact pc (suc.mp hx)
    rw [← inf_relIndex_right _ (su S),g,ih] at a
    rw [← a, dimS,dimS,Finset.card_insert_of_notMem hp,← add_assoc,pow_succ]

def Principal (S : Finset (Pl K)) : Prop :=
  ∀ p ∉ S, ∃ x : Kˣ, va p x = exp (-1) ∧ ∀ q ∉ S, p ≠ q → va q x = 1

lemma principalSet (K : Type) [Field K] [NumberField K] :
    ∃ B : Finset (Pl K), ∀ S, B ⊆ S → Principal S := by
  choose J hJ using (ClassGroup.mk0_surjective (R:=𝓞 K))
  let t (c : ClassGroup (𝓞 K)) := (Ideal.finite_factors
    (nonZeroDivisors.ne_zero (J c).property)).toFinset
  refine ⟨Finset.univ.biUnion t,?_⟩
  intro S hS p hp
  let c := (ClassGroup.mk0 (pria p))⁻¹
  have nd (q : Pl K) (hq : q ∉ S) : ¬ q.asIdeal ∣ (J c).val :=
    fun m => hq <| hS <| Finset.mem_biUnion.mpr
      ⟨c,Finset.mem_univ _,by simpa [t] using m⟩
  obtain ⟨x,nx,hx⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp
    (show ClassGroup.mk0 (pria p) = (ClassGroup.mk0 (J c))⁻¹ by rw [hJ];exact (inv_inv _).symm)
  change p.asIdeal * (J c).val = _ at hx
  have m : multiplicity p.asIdeal (Ideal.span {x}) = 1 := by
    rw [← hx]
    refine multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact dvd_mul_right _ _) ?_
    rw [pow_succ',pow_one,mul_dvd_mul_iff_left p.ne_bot]
    exact nd p hp
  have n : algebraMap (𝓞 K) K x ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr nx
  refine ⟨Units.mk0 _ n,?_,?_⟩
  · rw [Units.val_mk0,aval p nx,m,Nat.cast_one]
  intro q hq h
  rw [Units.val_mk0,aval q nx,← hx,multiplicity_eq_zero.mpr
    (fun d => (q.prime.dvd_or_dvd d).elim (away p q h) (nd q hq))]
  simp

end Kummer39801

/-! A cyclic field model for a noncube and the three conjugates of the radical. -/

namespace Kummer39801
open NumberField Subgroup Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L]
abbrev inc (K L : Type) [Field K] [Field L] [Algebra K L] :=
  Units.map (algebraMap K L).toMonoidHom
lemma incI : Function.Injective (inc K L) :=
  Units.map_injective (algebraMap K L).injective
lemma incV (x : Kˣ) : (inc K L x : L) = algebraMap K L (x:K) := rfl

lemma Root.incR {w : Kˣ} (h : Root w) : Root (inc K L w) :=
  ⟨by rw [← map_pow,h.1,map_one],fun e => h.2 (incI (e.trans (map_one _).symm))⟩

def form {F : Type} [Field F] (a x y z : F) :=
  x ^ 3 + a*y^3 + a^2*z^3 - 3*a*x*y*z
def Sol {F : Type} [Field F] (a b : F) := ∃ x y z, form a x y z = b

def NC (a : Kˣ) := a ∉ cub ⊤
lemma ncf {a : Kˣ} (h : NC a) (x : K) : x^3 ≠ (a:K) := by
  intro e
  have nx : x ≠ 0 := fun g => a.ne_zero (by rw [← e,g]; norm_num)
  exact h ⟨Units.mk0 x nx,mem_top _,Units.ext (by simpa using e)⟩

structure Ext (K L : Type) [Field K] [Field L] [Algebra K L] (w a : Kˣ) where
  hw : Root w
  ha : NC a
  s : L ≃ₐ[K] L
  t : Lˣ
  deg : Module.finrank K L = 3
  ht : t^3 = inc K L a
  act : s t = algebraMap K L w * t

lemma extension [NumberField K] {w a : Kˣ} (hw : Root w) (ha : NC a)
    {P : Prop} (r : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      Ext K L w a → P) : P := by
  let f := (X^3 - C (a:K))
  have ir := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) (ncf ha)
  have : Fact (Irreducible f) := ⟨ir⟩
  let E := AdjoinRoot f
  have h : (primitiveRoots 3 K).Nonempty := ⟨w,(mem_primitiveRoots (by decide)).mpr hw.prim⟩
  have : IsSplittingField K E f := isSplittingField_AdjoinRoot_X_pow_sub_C h ir
  have : IsGalois K E := isGalois_of_isSplittingField_X_pow_sub_C h ir E
  have : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E f
  have : NumberField E := NumberField.of_module_finite K E
  let u : rootsOfUnity 3 K := ⟨w,hw.1⟩
  have ht : (AdjoinRoot.root f)^3 = algebraMap K E (a:K) := root_X_pow_sub_C_pow 3 _
  have nt : AdjoinRoot.root f ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at ht
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr a.ne_zero ht.symm
  refine r E ⟨hw,ha,autAdjoinRootXPowSubC 3 (a:K) u,Units.mk0 _ nt,
    finrank_of_isSplittingField_X_pow_sub_C h ir E,Units.ext ?_,?_⟩
  · rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact ht
  exact (autAdjoinRootXPowSubC_root (a:K) u).trans (Algebra.smul_def _ _)

namespace Ext
variable [NumberField K] [NumberField L] [IsGalois K L] {w a : Kˣ} (E : Ext K L w a)
abbrev sig := Units.map E.s.toAlgHom.toRingHom.toMonoidHom
def d := E.sig / MonoidHom.id Lˣ
abbrev N (K L : Type) [Field K] [Field L] [Algebra K L] :=
  Units.map (Algebra.norm K : L →* K)
abbrev NN (K L : Type) [Field K] [Field L] [Algebra K L] :=
  (inc K L).comp (N K L)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma sv (x : Lˣ) : (E.sig x : L) = E.s x := rfl
omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma dv (x : Lˣ) : E.d x = E.sig x / x := rfl

lemma s3 : E.s ^ 3 = 1 := by
  have h := pow_card_eq_one' (x := E.s)
  rwa [IsGalois.card_aut_eq_finrank,E.deg] at h

lemma s3x (x : L) : E.s (E.s (E.s x)) = x := by
  simpa only [pow_succ,pow_zero,one_mul, AlgEquiv.mul_apply,AlgEquiv.one_apply] using
    DFunLike.congr_fun E.s3 x

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma dt : E.d E.t = inc K L w := by
  rw [dv,show E.sig E.t = inc K L w * E.t from Units.ext E.act,mul_div_cancel_right]

lemma ord : orderOf E.s = 3 := by
  apply orderOf_eq_prime E.s3
  intro e
  have ht := E.act
  rw [e,AlgEquiv.one_apply,eq_comm,mul_eq_right₀ E.t.ne_zero] at ht
  exact E.hw.2 (Units.ext ((algebraMap K L).injective (ht.trans (map_one _).symm)))

lemma gal : Function.Bijective (fun i : Fin 3 => E.s ^ (i:ℕ)) := by
  rw [Nat.bijective_iff_injective_and_card,IsGalois.card_aut_eq_finrank,E.deg,Nat.card_fin]
  refine ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf (x:=E.s) ?_ ?_ h),rfl⟩
  · rw [Set.mem_Iio,E.ord]; exact i.isLt
  rw [Set.mem_Iio,E.ord]; exact j.isLt

lemma casesS (g : L ≃ₐ[K] L) : g = 1 ∨ g = E.s ∨ g = E.s*E.s := by
  obtain ⟨i,rfl⟩ := E.gal.2 g
  fin_cases i <;> simp [sq]

lemma fixed {x : L} (h : E.s x = x) : ∃ y : K, algebraMap K L y = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro g
  rcases E.casesS g with rfl|rfl|rfl
  · rfl
  · exact h
  rw [AlgEquiv.mul_apply,h,h]

include E in
lemma nval (x : Lˣ) : NN K L x = x * E.sig x * E.sig (E.sig x) := by
  apply Units.ext
  change algebraMap K L (Algebra.norm K (x:L)) = (x:L)*E.s x*E.s (E.s x)
  let e := Equiv.ofBijective _ E.gal
  rw [Algebra.norm_eq_prod_automorphisms,← Equiv.prod_comp e,Fin.prod_univ_three]
  change (E.s ^ 0) _ * (E.s ^ 1) _ * (E.s ^ 2) _ = _
  rw [pow_zero,pow_one,sq,AlgEquiv.one_apply,AlgEquiv.mul_apply]

lemma h90 (x : Lˣ) (h : NN K L x = 1) : ∃ y, E.d y = x := by
  have all (g : L ≃ₐ[K] L) : g ∈ zpowers E.s := by
    obtain ⟨i,rfl⟩ := E.gal.2 g
    exact pow_mem (mem_zpowers _) _
  have : IsCyclic (L ≃ₐ[K] L) := ⟨E.s,all⟩
  have nx : Algebra.norm K (x:L) = 1 :=
    congrArg Units.val (incI (show inc K L (N K L x) = inc K L 1 by rw [map_one]; exact h))
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one all nx
  refine ⟨y⁻¹,?_⟩
  rw [dv,map_inv,inv_div_inv]
  exact Units.ext (by rw [Units.val_div_eq_div_val,sv,hy])

end Ext
end Kummer39801

/-! Hilbert 90, the second difference, and the norm in the radical basis. -/

namespace Kummer39801
open Subgroup
lemma ident {F : Type} [Field F] {w : F} (hw : w^2+w+1 = 0) (x y z : F) :
    (x+y+z)*(x+w*y+w^2*z)*(x+w^2*y+w*z) =
    x^3 + y^3 + z^3 - 3*x*y*z := by
  linear_combination (x+y+z)*(x*(y+z)+(w-1)*(y^2+z^2)+(w^2-w+1)*y*z)*hw

namespace Ext
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable [NumberField K] [NumberField L] [IsGalois K L] {w a : Kˣ} (E : Ext K L w a)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma si (x : Kˣ) : E.sig (inc K L x) = inc K L x := Units.ext (E.s.commutes x)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma di (x : Kˣ) : E.d (inc K L x) = 1 := by rw [dv,si,div_self']

lemma sg3 (y : Lˣ) : E.sig (E.sig (E.sig y)) = y := Units.ext (E.s3x y)

include E in
lemma ni (x : Kˣ) : NN K L (inc K L x) = (inc K L x)^3 := by
  rw [E.nval, si, si]
  rw [pow_succ,sq]

lemma nd (x : Lˣ) : NN K L (E.d x) = 1 := by
  rw [E.nval,dv,map_div,map_div,sg3]
  apply Units.ext
  simp only [Units.val_mul,Units.val_div_eq_div_val,Units.val_one]
  field_simp

lemma dd (x : Lˣ) : NN K L x / E.d (E.d x) = E.sig x ^ 3 := by
  rw [E.nval,dv,dv,map_div]
  apply Units.ext
  simp only [Units.val_mul,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
  field_simp

lemma kerD {x : Lˣ} (h : E.d x = 1) : ∃ y, inc K L y = x := by
  rw [dv,div_eq_one] at h
  obtain ⟨y,hy⟩ := E.fixed (congrArg Units.val h : E.s x = (x:L))
  have n : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact x.ne_zero hy.symm
  exact ⟨Units.mk0 _ n,Units.ext hy⟩

lemma ddCub (M : Subgroup Lˣ) (hs : M.map E.sig ≤ M) :
    ((M.map E.d).map E.d).map E.d = cub (M.map E.d) := by
  let H := M.map E.d
  have cl {x} (h : x ∈ H) : E.sig x ∈ H := by
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨E.sig y,hs ⟨_,hy,rfl⟩,by rw [dv,dv,map_div]⟩
  have eq {x} (h : x ∈ H) : E.d (E.d x) = (E.sig x)⁻¹ ^ 3 := by
    obtain ⟨y,_,rfl⟩ := h
    have b := E.dd (E.d y)
    rwa [nd,one_div,inv_eq_iff_eq_inv,← inv_pow] at b
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [eq hx]
    exact pc (H.inv_mem (cl hx))
  rintro _ ⟨x,hx,rfl⟩
  have h := H.inv_mem (cl (cl hx))
  exact ⟨_,⟨_,h,rfl⟩,by rw [eq h,map_inv,sg3,inv_inv];rfl⟩

lemma znot : inc K L w ∉ ((⊤ : Subgroup Lˣ).map E.d).map E.d := by
  rintro ⟨_,⟨x,_,rfl⟩,h⟩
  have u : (E.d x)^3 = 1 := by
    have m := E.nd x
    have s : E.sig (E.d x) = inc K L w * E.d x := div_eq_iff_eq_mul.mp h
    rw [E.nval,s,map_mul,si,s] at m
    calc
      _ = (inc K L w)^3 * E.d x ^ 3 := by rw [E.hw.incR.1,one_mul]
      _ = 1 := by convert m using 1; simp only [pow_succ,pow_zero,one_mul]; ac_rfl
  obtain ⟨i,_,hi⟩ := (E.hw.incR (L:=L)).prim.eq_pow_of_pow_eq_one
    (show (E.d x:L)^3 = 1 by rw [← Units.val_pow_eq_pow_val,u];rfl)
  have h' : (inc K L w)^i = E.d x := Units.ext (by rwa [Units.val_pow_eq_pow_val])
  rw [← h',map_pow,di,one_pow] at h
  exact (E.hw.incR (L:=L)).2 h.symm

include E in
lemma restrict {x : Kˣ} (h : inc K L x ∈ cub ⊤) :
    ∃ i : ℕ, x / a^i ∈ cub ⊤ := by
  obtain ⟨y,_,hy⟩ := mc.mp h
  have dy : E.d y ^ 3 = 1 := by rw [← map_pow,hy,di]
  obtain ⟨i,_,hi⟩ := (E.hw.incR (L:=L)).prim.eq_pow_of_pow_eq_one
    (show (E.d y:L)^3 = 1 by rw [← Units.val_pow_eq_pow_val,dy];rfl)
  have h' : (inc K L w)^i = E.d y := Units.ext (by rwa [Units.val_pow_eq_pow_val])
  obtain ⟨z,hz⟩ := E.kerD (x:=y/E.t^i) (by rw [map_div,map_pow,dt,h',div_self'])
  refine ⟨i, z,mem_top _,incI (L:=L) ?_⟩
  change inc K L (z^3) = _
  rw [map_pow,hz,div_pow,hy,← pow_mul,mul_comm i,pow_mul,E.ht,map_div,map_pow]

lemma coords (Y : L) :
    ∃ x y z : K, Y = algebraMap K L x + algebraMap K L y * E.t +
      algebraMap K L z * (E.t:L)^2 := by
  let W := algebraMap K L w
  have h3 : W^3 = 1 := (E.hw.incR (L:=L)).prim.pow_eq_one
  have h2 : W^2+W+1 = 0 := (E.hw.incR (L:=L)).eqn
  have sw : E.s W = W := E.s.commutes _
  let U := (Y + E.s Y + E.s (E.s Y))/3
  let V := (Y + W^2 * E.s Y + W * E.s (E.s Y))/3
  let Z := (Y + W * E.s Y + W^2 * E.s (E.s Y))/3
  have hu : E.s U = U := by
    dsimp only [U]; rw [map_div₀,map_add,map_add,s3x,map_ofNat]; ring
  have hv : E.s V = W * V := by
    dsimp only [V]
    rw [map_div₀,map_add,map_add,map_mul,map_mul,map_pow,sw,s3x,map_ofNat]
    linear_combination -E.s Y / 3 * h3
  have hz : E.s Z = W^2 * Z := by
    dsimp only [Z]
    rw [map_div₀,map_add,map_add,map_mul,map_mul,map_pow,sw,s3x,map_ofNat]
    linear_combination -(E.s Y + W*E.s (E.s Y)) / 3 * h3
  have nw : W ≠ 0 := (inc K L w).ne_zero
  obtain ⟨x,hx⟩ := E.fixed hu
  obtain ⟨y,hy⟩ := E.fixed (x:=V/E.t) (by
    rw [map_div₀,hv,E.act]; exact mul_div_mul_left _ _ nw)
  obtain ⟨z,he⟩ := E.fixed (x:=Z/(E.t:L)^2) (by
    rw [map_div₀,hz,map_pow,E.act,mul_pow]; exact mul_div_mul_left _ _ (pow_ne_zero _ nw))
  refine ⟨x,y,z,?_⟩
  rw [hx,hy,he,div_mul_cancel₀ _ E.t.ne_zero,div_mul_cancel₀ _ (pow_ne_zero _ E.t.ne_zero)]
  dsimp only [U,V,Z]
  linear_combination -(E.s Y + E.s (E.s Y)) / 3 * h2

lemma normForm (x y z : K) (Y : Lˣ)
    (h : (Y:L) = algebraMap K L x + algebraMap K L y * E.t +
      algebraMap K L z * (E.t:L)^2) :
    (N K L Y : K) = form (a:K) x y z := by
  apply (algebraMap K L).injective
  change (NN K L Y:L) = _
  let W := algebraMap K L w
  let X := algebraMap K L x
  let B := algebraMap K L y * E.t
  let C := algebraMap K L z * (E.t:L)^2
  have sW : E.s W = W := E.s.commutes _
  have sX : E.s X = X := E.s.commutes _
  have sB : E.s B = W*B := by
    dsimp only [B,W]; rw [map_mul,E.s.commutes,E.act]; ring
  have sC : E.s C = W^2*C := by
    dsimp only [C,W]; rw [map_mul,E.s.commutes,map_pow,E.act]; ring
  have h4 : W^2 * W^2 = W := by
    rw [← pow_add,show 2+2 = 3+1 by decide,pow_succ,show W^3 = 1 from
      (E.hw.incR (L:=L)).prim.pow_eq_one,one_mul]
  change (Y:L) = X+B+C at h
  rw [E.nval, Units.val_mul,Units.val_mul,sv,sv,sv,h]
  have b : E.s (X+B+C) = X+W*B+W^2*C := by rw [map_add,map_add,sX,sB,sC]
  rw [b,map_add,map_add,map_mul E.s W B,map_mul E.s (W^2) C,map_pow,sW,sX,sB,sC,
    ← mul_assoc W W,← mul_assoc (W^2) (W^2) C,← sq,h4,ident (show W^2+W+1 = 0 from (E.hw.incR (L:=L)).eqn)]
  have ht : (E.t:L)^3 = algebraMap K L a := by rw [← Units.val_pow_eq_pow_val,E.ht];rfl
  simp only [form,X,B,C,map_sub,map_mul,map_add,map_pow,map_ofNat,← ht]
  ring

end Ext
end Kummer39801

/-! Restriction of orders and counting the primes in each fibre. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField Classical

section
variable (K : Type) {L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

abbrev down (q : Pl L) : Pl K := q.under (𝓞 K)
abbrev ram (q : Pl L) := q.asIdeal.ramificationIdx (𝓞 K)

lemma rpos (q : Pl L) : 0 < ram K q := Ideal.ramificationIdx_pos _ _

lemma lies (q : Pl L) : q.asIdeal.LiesOver (down K q).asIdeal := ⟨rfl⟩

lemma vaExt (q : Pl L) (x : K) :
    va q (algebraMap K L x) = va (down K q) x ^ ram K q := by
  have := lies K q
  have h := valuation_liesOver L (down K q) q x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (down K q).ne_bot] at h
  exact h.symm

lemma vUnit (q : Pl L) (x : Kˣ) :
    va q (inc K L x) = 1 ↔ va (down K q) x = 1 := by
  rw [incV,vaExt,val1 (rpos K q).ne']

lemma vNear (q : Pl L) (x : Kˣ) (n : ℕ) :
    inc K L x ∈ near (va q) n ↔ x ∈ near (va (down K q)) n := by
  rw [mn,mn,incV,← map_one (algebraMap K L),← map_sub,vaExt,
    ← map_ofNat (algebraMap K L) 3, vaExt,← pow_mul,mul_comm (ram K q),pow_mul]
  exact pow_lt_pow_iff_left₀ zero_le zero_le (rpos K q).ne'

lemma vg (q : Pl L) (n : ℕ) :
    gam (va (down K q)) n ≤ (gam (va q) n).comap (inc K L) := by
  intro x h
  obtain ⟨y,hy⟩ := mg.mp h
  apply mg.mpr
  exact ⟨inc K L y,by rw [← map_pow,← map_div,vNear]; exact hy⟩

end

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (L) in
lemma overImage (p : Pl K) :
    asIdeal '' {q : Pl L | down K q = p} = p.asIdeal.primesOver (𝓞 L) := by
  ext I
  constructor
  · rintro ⟨q,hq,rfl⟩
    change down K q = p at hq
    rw [← hq]
    exact ⟨q.isPrime,lies K q⟩
  intro h
  have := h.2
  exact ⟨⟨I,h.1,Ideal.ne_bot_of_mem_primesOver p.ne_bot h⟩,
    HeightOneSpectrum.ext (Ideal.over_def I p.asIdeal).symm,rfl⟩

variable (L) in
def fib (p : Pl K) : Finset (Pl L) :=
  (Set.Finite.of_finite_image (f:=asIdeal) (s:={q : Pl L | down K q = p})
    (by rw [overImage]; exact IsDedekindDomain.primesOver_finite _ _)
    asIdeal_injective.injOn).toFinset

lemma mf {q : Pl L} {p : Pl K} : q ∈ fib L p ↔ down K q = p := by
  simp [fib]

variable (L) in
lemma fcard (p : Pl K) : (fib L p).card = (p.asIdeal.primesOver (𝓞 L)).ncard := by
  rw [← overImage L p, Set.ncard_image_of_injective _ asIdeal_injective]
  exact (Set.ncard_eq_toFinset_card _ _).symm

variable (L) in
lemma existsAbove (p : Pl K) : ∃ q : Pl L, down K q = p := by
  have h : (fib L p).card ≠ 0 := by rw [fcard]; exact IsDedekindDomain.primesOver_ncard_ne_zero _ _
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨q,mf.mp hq⟩

variable (L) in
def up (S : Finset (Pl K)) := S.biUnion (fib L)

lemma mup {S : Finset (Pl K)} {q : Pl L} : q ∈ up L S ↔ down K q ∈ S := by
  simp [up,mf]

lemma msu {S : Finset (Pl K)} {x : Kˣ} : inc K L x ∈ su (up L S) ↔ x ∈ su S := by
  simp only [ms,mup,vUnit]
  constructor
  · intro h p
    obtain ⟨q,rfl⟩ := existsAbove L p
    exact h q
  exact fun h q => h _

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a)
include E
lemma degEq (q : Pl L) :
    (fib L (down K q)).card * (ram K q * q.asIdeal.inertiaDeg (𝓞 K)) = 3 := by
  let : MulSemiringAction (L ≃ₐ[K] L) (𝓞 L) :=
    IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have := lies K q
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (down K q).asIdeal (𝓞 L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ q.asIdeal (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg _ q.asIdeal (L ≃ₐ[K] L),
    IsGalois.card_aut_eq_finrank,E.deg,← fcard] at h
  exact h

lemma fsize (p : Pl K) : (fib L p).card = 1 ∨ (fib L p).card = 3 := by
  obtain ⟨q,rfl⟩ := existsAbove L p
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ⟨_, E.degEq q |>.symm⟩

lemma localSize (q : Pl L) (h : (fib L (down K q)).card = 1) :
    81 * (gam (va q)).index = (gam (va (down K q))).index ^ 3 := by
  let p := down K q
  have := lies K q
  have e := E.degEq q
  rw [h,one_mul] at e
  have r := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver q.asIdeal p.asIdeal p.isPrime p.ne_bot
  rw [Ideal.inertiaDeg'_eq_inertiaDeg] at r
  have de : dep q = dep p * ram K q := by
    have z := vaExt K q (3:K)
    rw [map_ofNat (algebraMap K L),dep_val,dep_val,← exp_nsmul,nsmul_eq_mul,mul_neg,exp_inj] at z
    exact_mod_cast (show (dep q:ℤ) = (dep p:ℤ) * ram K q from
      by rw [mul_comm]; exact neg_injective z)
  rw [sizeGam q E.hw.incR (n:=1) le_rfl,sizeGam _ E.hw (n:=1) le_rfl]
  change 81 * (9 * (Ideal.absNorm q.asIdeal)^dep q) = (9 * (Ideal.absNorm p.asIdeal)^dep p)^3
  rw [r,de,← pow_mul,mul_pow,← pow_mul,show q.asIdeal.inertiaDeg (𝓞 K) *
    (dep p * ram K q) = dep p * 3 by rw [← e]; ring]
  ring

end Ext
end Kummer39801

/-! Transport of valuations by Galois automorphisms. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

lemma finiteU (x : Kˣ) : ∃ S, x ∈ su (K:=K) S := by
  obtain ⟨a,b,nb,he⟩ := IsFractionRing.div_surjective (𝓞 K) (x:K)
  have na : a ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at he
    exact x.ne_zero he.symm
  have f (z : 𝓞 K) (h : z ≠ 0) : {v : Pl K | z ∈ v.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using
      Ideal.finite_factors (I:=Ideal.span {z}) (mt Ideal.span_singleton_eq_bot.mp h)
  refine ⟨((f a na).union (f b (nonZeroDivisors.ne_zero nb))).toFinset,ms.mpr ?_⟩
  intro p hp
  simp only [Set.Finite.mem_toFinset,Set.mem_union, Set.mem_ofPred_eq,not_or] at hp
  rw [← he,(va p).map_div,p.valuation_eq_one_iff_notMem.mpr hp.1,
    p.valuation_eq_one_iff_notMem.mpr hp.2,div_one]

def twist (g : L ≃ₐ[K] L) (q : Pl L) : Pl L :=
  let f := galRestrict (𝓞 K) K L (𝓞 L) g
  q.comap f.toRingEquiv.toRingHom f.surjective

lemma downTw (g : L ≃ₐ[K] L) (q : Pl L) : down K (twist g q) = down K q := by
  apply HeightOneSpectrum.ext
  ext x
  let f := galRestrict (𝓞 K) K L (𝓞 L) g
  change f (algebraMap (𝓞 K) (𝓞 L) x) ∈ q.asIdeal ↔ _
  rw [f.commutes]
  rfl

lemma vaTw (g : L ≃ₐ[K] L) (q : Pl L) (x : L) : va q (g x) = va (twist g q) x := by
  let f := galRestrict (𝓞 K) K L (𝓞 L) g
  let r := twist g q
  have im : Ideal.map f r.asIdeal = q.asIdeal := Ideal.map_comap_of_surjective f f.surjective _
  have i (z : 𝓞 L) : va q (g (algebraMap (𝓞 L) L z)) = va r (algebraMap (𝓞 L) L z) := by
    rw [← algebraMap_galRestrict_apply (𝓞 K),va,va,valuation_of_algebraMap, valuation_of_algebraMap]
    by_cases h : z = 0
    · simp [h]
    have a (n : ℕ) : q.intValuation (f z) ≤ exp (-(n:ℤ)) ↔
        r.intValuation z ≤ exp (-(n:ℤ)) := by
      rw [intValuation_le_pow_iff_mem,intValuation_le_pow_iff_mem,
        ← Ideal.mem_comap,← im,← Ideal.map_pow,Ideal.comap_map_of_bijective f f.bijective]
    have m := r.intValuation_eq_exp_neg_multiplicity h
    have l := q.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff f f.injective).mpr h)
    exact le_antisymm (m.symm ▸ (a _).mpr m.le) (l.symm ▸ (a _).mp l.le)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀, (va q).map_div,(va (twist g q)).map_div,i,i]

lemma transitive [IsGalois K L] {q r : Pl L} (h : down K q = down K r) :
    ∃ g : L ≃ₐ[K] L, twist g q = r := by
  have a : q.asIdeal ∈ (down K q).asIdeal.primesOver (𝓞 L) := ⟨q.isPrime,lies K q⟩
  have b : r.asIdeal ∈ (down K q).asIdeal.primesOver (𝓞 L) := by
    rw [h]; exact ⟨r.isPrime,lies K r⟩
  obtain ⟨g,hg⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K L (𝓞 L) a b
  exact ⟨g, HeightOneSpectrum.ext hg⟩

lemma constV {q : Pl L} (h : (fib L (down K q)).card = 1)
    (g : L ≃ₐ[K] L) (x : L) : va q (g x) = va q x := by
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp h
  have t : twist g q ∈ fib L (down K q) := mf.mpr (downTw g q)
  have u : q ∈ fib L (down K q) := mf.mpr rfl
  rw [hr,Finset.mem_singleton] at t u
  rw [vaTw,t.trans u.symm]

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a) {S : Finset (Pl K)}

omit [IsGalois K L] in
lemma stable : (su (up L S)).map E.sig ≤ su (up L S) := by
  rintro _ ⟨x,hx,rfl⟩
  apply ms.mpr
  intro q hq
  rw [sv,vaTw]
  exact ms.mp hx _ (by rwa [mup,downTw,← mup])

lemma invar {x : Lˣ} (h : E.d x ∈ su (up L S)) {q r : Pl L}
    (e : down K q = down K r) (hq : down K q ∉ S) :
    va q x = va r x := by
  have u (p : Pl L) (hp : down K p ∉ S) : va p (E.s x) = va p x := by
    have z := ms.mp h p (by rwa [mup])
    rw [dv,Units.val_div_eq_div_val,sv,(va p).map_div,div_eq_iff ((va p).ne_zero_of_unit _),one_mul] at z
    exact z
  obtain ⟨g,hg⟩ := transitive e
  rw [← hg,← vaTw]
  rcases E.casesS g with rfl | rfl | rfl
  · rfl
  · exact (u q hq).symm
  rw [AlgEquiv.mul_apply,vaTw,u _ (by rwa [downTw]),← vaTw,u q hq]

end Ext
end Kummer39801

/-! Outside S the ramification index is one. A base-field correction gives S-unit Hilbert 90. -/

namespace Kummer39801
open NumberField Subgroup WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

def Large (S : Finset (Pl K)) : Prop :=
  Principal S ∧ ∀ p ∉ S, va p 3 = 1

lemma Large.mono {S T : Finset (Pl K)} (h : Large S) (e : S ⊆ T) : Large T := by
  constructor
  · intro p hp
    obtain ⟨x,hx,g⟩ := h.1 p (mt (@e p) hp)
    exact ⟨x,hx,fun q hq => g q (mt (@e q) hq)⟩
  exact fun p hp => h.2 p (mt (@e p) hp)

lemma enlarge (S : Finset (Pl K)) : ∃ T, S ⊆ T ∧ Large T := by
  obtain ⟨B,hB⟩ := principalSet K
  obtain ⟨T,hT⟩ := finiteU (Units.mk0 (3:K) (by norm_num))
  exact ⟨S ∪ B ∪ T,Finset.subset_union_left.trans Finset.subset_union_left,
    hB _ (Finset.subset_union_right.trans Finset.subset_union_left),
    fun p hp => ms.mp hT _ (mt (@Finset.subset_union_right _ _ _ T p) hp)⟩

lemma realize {S : Finset (Pl K)} (h : Principal S) (T : Finset (Pl K))
    (r : Pl K → WithZero (Multiplicative ℤ)) (nr : ∀ p, r p ≠ 0) :
    ∃ x : Kˣ, ∀ p ∉ S, va p x = if p ∈ T then r p else 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by intro p _; simp⟩
  | @insert p T hp ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases e : p ∈ S
    · refine ⟨x,fun q hq => ?_⟩
      simp [hx q hq,show q ≠ p by rintro rfl;contradiction]
    obtain ⟨d,hd,gd⟩ := h p e
    refine ⟨x*d^(-(r p).log),fun q hq => ?_⟩
    rw [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,hx q hq]
    by_cases g : p = q
    · subst q
      rw [hd,← exp_zsmul,Int.zsmul_eq_mul,neg_mul_neg,mul_one,exp_log (nr p),if_neg hp,
        if_pos (Finset.mem_insert_self _ _),one_mul]
    simp [gd q hq g,Ne.symm g]

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a) {S : Finset (Pl K)}

include E in
lemma ramOne (h : Large S) (ha : a ∈ su S) (q : Pl L) (hq : down K q ∉ S) :
    ram K q = 1 := by
  have g := E.degEq q
  rcases E.fsize (down K q) with hs|hs
  case inr =>
    rw [hs] at g
    have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (g.trans (mul_one _).symm)
    exact Nat.eq_one_of_mul_eq_one_right this
  let v := va q
  let i := algebraMap K L
  have vt : v E.t = 1 := by
    rw [← val1 (by decide : 3 ≠ 0), ← map_pow,← Units.val_pow_eq_pow_val,E.ht,vUnit]
    exact ms.mp ha _ hq
  have v3' : v 3 = 1 := by
    have b := vaExt K q 3
    rw [map_ofNat (algebraMap K L),h.2 _ hq,one_pow] at b
    exact b
  obtain ⟨Y,hY⟩ := q.valuation_exists_uniformizer L
  change v Y = _ at hY
  obtain ⟨x,y,z,eq⟩ := E.coords Y
  let W := i w
  have Wv : v W = 1 := (E.hw.incR (L:=L)).one v
  have r : W^2+W+1 = 0 := (E.hw.incR (L:=L)).eqn
  have c : W^3 = 1 := (E.hw.incR (L:=L)).prim.pow_eq_one
  let X := i x
  let B := i y * E.t
  let C := i z * (E.t:L)^2
  have b : E.s Y = X + W*B + W^2*C := by
    rw [eq,map_add,map_add,map_mul E.s _ (E.t:L), map_mul E.s _ ((E.t:L)^2),
      map_pow,E.s.commutes,E.s.commutes,E.s.commutes,E.act]
    dsimp [X,W,B,C,i]; ring
  have d : E.s (E.s Y) = X + W^2*B + W*C := by
    rw [b,map_add,map_add,map_mul E.s W B,map_mul E.s (W^2) C,map_pow,
      show E.s W = W from E.s.commutes _,show E.s X = X from E.s.commutes _]
    have hB : E.s B = W*B := by dsimp [B,W,i];rw [map_mul,E.s.commutes,E.act];ring
    have hC : E.s C = W^2*C := by dsimp [C,W,i];rw [map_mul,map_pow,E.s.commutes,E.act];ring
    rw [hB,hC]
    linear_combination W*C*c
  change Y = X+B+C at eq
  have sm (j k : ℕ) :
      v (Y + W^j * E.s Y + W^k * E.s (E.s Y)) ≤ v Y := by
    apply v.map_add_le
    · apply v.map_add_le le_rfl
      rw [map_mul,map_pow,Wv,one_pow,one_mul,constV hs]
    rw [map_mul,map_pow,Wv,one_pow,one_mul,constV hs,constV hs]
  have l1 := sm 0 0
  have l2 := sm 2 1
  have l3 := sm 1 2
  have ex : Y+W^0*E.s Y+W^0*E.s (E.s Y) = 3*X := by
    rw [d,b,eq]; linear_combination (B+C)*r
  have ey : Y+W^2*E.s Y+W^1*E.s (E.s Y) = 3*B := by
    rw [d,b,eq]; linear_combination (X+W^2*C-W*C+C)*r + 2*B*c
  have ez : Y+W^1*E.s Y+W^2*E.s (E.s Y) = 3*C := by
    rw [d,b,eq]; linear_combination (X+W^2*B-W*B+B)*r + 2*C*c
  rw [ex,map_mul,v3',one_mul] at l1
  rw [ey,map_mul,v3',one_mul] at l2
  rw [ez,map_mul,v3',one_mul] at l3
  have hit : ∃ t : K, v (i t) = v Y := by
    by_contra! bad
    apply lt_irrefl (v Y)
    conv_lhs => rw [eq]
    apply v.map_add_lt (v.map_add_lt (lt_of_le_of_ne l1 (bad x)) (lt_of_le_of_ne l2 ?_))
      (lt_of_le_of_ne l3 ?_)
    · dsimp only [B]; rw [map_mul,vt,mul_one];exact bad y
    dsimp only [C];rw [map_mul,map_pow,vt,one_pow,mul_one];exact bad z
  obtain ⟨t,ht⟩ := hit
  rw [hY] at ht
  change va q (algebraMap K L t) = _ at ht
  rw [vaExt] at ht
  have z := congrArg WithZero.log ht
  rw [log_pow,log_exp,nsmul_eq_mul] at z
  have m := congrArg Int.natAbs z
  rw [Int.natAbs_mul,Int.natAbs_natCast, Int.natAbs_neg,Int.natAbs_one] at m
  exact Nat.eq_one_of_mul_eq_one_right m

lemma unitH90 (h : Large S) (ha : a ∈ su S) :
    (NN K L).ker ⊓ su (up L S) = (su (up L S)).map E.d := by
  apply le_antisymm
  · rintro x ⟨hx,hu⟩
    obtain ⟨y,rfl⟩ := E.h90 _ hx
    choose f hf using existsAbove (K:=K) L
    obtain ⟨T,hT⟩ := finiteU y
    obtain ⟨b,hb⟩ := realize h.1 (T.image (down K)) (fun p => va (f p) y)
      (fun _ => Valuation.ne_zero_of_unit _ _)
    refine ⟨y / inc K L b,ms.mpr ?_,by rw [map_div,di,div_one]⟩
    intro q hq
    rw [mup] at hq
    rw [Units.val_div_eq_div_val,(va q).map_div,incV,vaExt,E.ramOne h ha q hq,
      pow_one,hb _ hq]
    split
    · rw [← E.invar hu (hf _).symm hq,div_self ((va q).ne_zero_of_unit y)]
    next hn => rw [div_one]; exact ms.mp hT _ (by intro e; exact hn (Finset.mem_image_of_mem _ e))
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨E.nd x,(su _).div_mem (E.stable ⟨x,hx,rfl⟩) hx⟩

end Ext
end Kummer39801

/-! First bound on the norm index in S-units, with one factor lost to the global relation. -/

namespace Kummer39801
open NumberField Subgroup
open scoped Classical

lemma quotientArith {M A P B T : ℕ} (h : 9*M ≤ A*P^2)
    (e : M*T^2 = A^3) (p : P*B = A) (m : M ≠ 0) : 3 * B ≤ T := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero m)
  calc
    _ = 9*M*B^2 := by ring
    _ ≤ A*P^2*B^2 := Nat.mul_le_mul_right _ h
    _ = A*(P*B)^2 := by ring
    _ = M*T^2 := by rw [p,e]; ring

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (L) in
def singles (S : Finset (Pl K)) := S.filter fun p => (fib L p).card = 1

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a)
include E
lemma dimUp (S : Finset (Pl K)) :
    dimS (up L S) + (singles L S).card * 2 = dimS S * 3 := by
  have r := Module.finrank_mul_finrank ℚ K L
  rw [E.deg,← E.hw.rank,← (E.hw.incR (L:=L)).rank] at r
  have h : (up L S).card = ∑ p ∈ S, (fib L p).card := by
    apply Finset.card_biUnion
    intro p _ q _ h
    exact Finset.disjoint_left.mpr fun _ x y => h ((mf.mp x).symm.trans (mf.mp y))
  have u : ∑ p ∈ S, ((fib L p).card + if (fib L p).card = 1 then 2 else 0) =
      ∑ _p ∈ S, (3:ℕ) := by
    apply Finset.sum_congr rfl
    intro p _
    rcases E.fsize p with e|e <;> simp [e]
  rw [Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul] at u
  unfold dimS singles
  omega

lemma baseN (x : Kˣ) : N K L (inc K L x) = x^3 := by
  apply incI (L:=L)
  rw [map_pow]
  exact E.ni x

lemma nunitS (S : Finset (Pl K)) :
    (su (up L S)).map (N K L) ≤ su S := by
  rintro _ ⟨x,hx,rfl⟩
  apply (msu (L:=L)).mp
  change NN K L x ∈ _
  rw [E.nval]
  have hx' := E.stable (S:=S) ⟨x,hx,rfl⟩
  exact mul_mem (mul_mem hx hx') (E.stable ⟨_,hx',rfl⟩)

lemma cubN (S : Finset (Pl K)) :
    cub (su S) ≤ (su (up L S)).map (N K L) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,msu.mpr hx,E.baseN x⟩

lemma bound {S : Finset (Pl K)} (h : Large S) (ha : a ∈ su S) :
    3 * ((su (up L S)).map (N K L)).relIndex (su S) ≤ 3^(singles L S).card := by
  let M := su (up L S)
  let A := (su S).map (inc K L)
  have ht : E.t ∈ M := suc.mp (by rw [E.ht]; exact msu.mpr ha)
  have dd : E.d.ker ⊓ M = A := by
    apply le_antisymm
    · rintro x ⟨hx,hu⟩
      obtain ⟨y,rfl⟩ := E.kerD hx
      exact ⟨y,msu.mp hu,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨E.di x,msu.mpr hx⟩
  have nn : A.map (NN K L) = cub A := by
    dsimp only [A,cub]
    rw [map_map,map_map]
    congr 1
    ext x
    exact congrArg Units.val (E.ni x)
  have ncu : inc K L a ∉ cub A := by
    dsimp only [A]
    rw [cmap]
    rintro ⟨x,hx,e⟩
    exact E.ha (incI e ▸ cmono le_top hx)
  have e : (cub M).relIndex M = 3^dimS (up L S) := suCount E.hw.incR _
  have ea : (cub A).relIndex A = 3^dimS S :=
    (icub _ _ incI).trans (suCount E.hw S)
  have r := globalBound E.d (NN K L) M A dd (E.unitH90 h ha) nn
    (E.ddCub M E.stable) (by rw [e];positivity) (by rw [ea];positivity)
    (show inc K L a ∈ A from ⟨a,ha,rfl⟩) (E.ht ▸ pc ht) ncu
    (show inc K L w ∈ E.d.ker from E.di w) ⟨E.t,ht,E.dt⟩ E.hw.incR.1
    (fun z => E.znot (map_mono (map_mono le_top) z))
  rw [e,ea,show M.map (NN K L) = (M.map (N K L)).map (inc K L) from
    (map_map _ _ _).symm,show cub A = _ from cmap (su S) (inc K L),
    relIndex_map_map_of_injective _ _ incI] at r
  refine quotientArith r ?_ ?_ (by positivity)
  · rw [← pow_mul, ← pow_add, E.dimUp, pow_mul]
  exact (relIndex_mul_relIndex _ _ _ (E.cubN S) (E.nunitS S)).trans (suCount E.hw S)

end Ext
end Kummer39801

/-! Approximate eigenvectors and descent at a prime with just one prime above it. -/

namespace Kummer39801.Ext
open NumberField Subgroup
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a) {q : Pl L}
variable (h : (fib L (down K q)).card = 1)
include h

omit [IsGalois K L] in
lemma nearS {x : Lˣ} {n : ℕ} (e : x ∈ near (va q) n) : E.sig x ∈ near (va q) n := by
  rw [mn,sv,← map_one E.s,← map_sub,constV h]
  exact e

omit [IsGalois K L] in
lemma nearD {x : Lˣ} {n : ℕ} (e : x ∈ near (va q) n) : E.d x ∈ near (va q) n :=
  (near _ _).div_mem (E.nearS h e) e

include E

omit [IsGalois K L] in
lemma singleNC : a ∉ gam (va (down K q)) := by
  intro g
  obtain ⟨y,hy⟩ := mg.mp g
  have t : (E.t / inc K L y)^3 ∈ near (va q) 2 := by
    rw [div_pow,E.ht,← map_pow,← map_div,vNear]
    exact hy
  have hw := E.hw.incR (L:=L)
  obtain ⟨i,hi⟩ := hw.sep (n:=1) le_rfl t
  have e := E.nearD h hi
  rw [map_div,map_div,map_pow,dt,di,di,one_pow,div_one,div_one] at e
  exact hw.far le_rfl e

lemma average {z : Lˣ} (hz : E.d z ∈ near (va q) 2) :
    ∃ c : Kˣ, z / inc K L c ∈ near (va q) 1 := by
  let v := va q
  have hs : E.sig (E.sig z) / z ∈ near v 2 := by
    have g := (near v 2).mul_mem (E.nearS h hz) hz
    rwa [dv,map_div,div_mul_div_cancel] at g
  let Y := (z:L)
  let Z := (Y+E.s Y+E.s (E.s Y))/3
  have hf : E.s Z = Z := by
    dsimp only [Z]
    rw [map_div₀,map_ofNat,map_add,map_add,s3x]
    ring
  obtain ⟨c,hc⟩ := E.fixed hf
  have a := mn.mp hz
  have b := mn.mp hs
  rw [dv,Units.val_div_eq_div_val,sv] at a
  rw [Units.val_div_eq_div_val,sv,sv] at b
  have k : v (Z / Y - 1) < v 3 ^ 1 := by
    have ny : Y ≠ 0 := z.ne_zero
    rw [show Z / Y - 1 = ((E.s Y/Y-1)+(E.s (E.s Y)/Y-1))/3 by
      dsimp only [Z]; field_simp; ring, v.map_div,pow_one,div_lt_iff₀ (vp v),← sq]
    exact v.map_add_lt a b
  have hne : c ≠ 0 := by
    intro f
    rw [← hc,f,map_zero,zero_div,zero_sub,v.map_neg,map_one,pow_one] at k
    exact k.not_ge (v3 v)
  let u := Units.mk0 c hne
  have hu : inc K L u / z ∈ near v 1 := by
    rw [mn,Units.val_div_eq_div_val,incV,show (u:K) = c from rfl,hc]
    exact k
  exact ⟨u,by simpa only [inv_div] using (near v 1).inv_mem hu⟩

lemma localKer :
    (gam (va (down K q))).relIndex ((gam (va q)).comap (inc K L)) ≤ 3 := by
  refine cyclicBound (x:=a) (mem_sup_left (pc (mem_top a))) ?_
  intro x hx
  change inc K L x ∈ gam (va q) at hx
  rw [← deep q E.hw.incR] at hx
  obtain ⟨y,hy⟩ := mg.mp hx
  have g := (near _ _).inv_mem (E.nearD h hy)
  rw [map_div,di,map_pow,one_div,inv_inv] at g
  obtain ⟨i,hi⟩ := (E.hw.incR (L:=L)).sep (n:=2) (by decide) g
  have z : E.d (y/E.t^i) ∈ near (va q) 2 := by rw [map_div,map_pow,dt]; exact hi
  obtain ⟨c,hc⟩ := E.average h z
  refine ⟨i,mg.mpr ⟨c, (vNear K q _ 2).mp ?_⟩⟩
  have eq : inc K L (x / a^i / c^3) = (inc K L x / y^3) * (y/E.t^i/inc K L c)^3 := by
    rw [map_div,map_div,map_pow,map_pow,div_pow,div_pow,
      ← pow_mul,mul_comm i,pow_mul,E.ht,
      ← mul_div_assoc,← mul_div_assoc,div_mul_cancel]
  rw [eq]
  exact (near _ _).mul_mem (nmono _ (by decide : 2 ≤ 3) hy) (raiseN le_rfl hc)

lemma normNear {x : Lˣ} (hx : x ∈ near (va q) 2) :
    N K L x ∈ near (va (down K q)) 2 := by
  apply (vNear K q _ 2).mp
  change NN K L x ∈ _
  rw [E.nval]
  exact mul_mem (mul_mem hx (E.nearS h hx)) (E.nearS h (E.nearS h hx))

omit E h in
lemma sendGam {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B]
    (f : Aˣ →* Bˣ) {v : Vn A} {u : Vn B}
    (g : ∀ x ∈ near v 2, f x ∈ near u 2) :
    gam v ≤ (gam u).comap f := by
  intro x hx
  obtain ⟨y,hy⟩ := mg.mp hx
  exact mg.mpr ⟨f y,by rw [← map_pow,← map_div];exact g _ hy⟩

lemma obs : gam (va (down K q)) ⊔ (N K L).range ≠ ⊤ := by
  apply proper (inc K L) (N K L) E.d _ (gam (va q)) (vg K q 2) _ _ _ _ _
    (E.localKer h) (E.localSize q h) (good _ E.hw)
  · exact sendGam _ (fun _ => E.normNear h)
  · exact sendGam _ (fun _ => E.nearD h)
  · rintro _ ⟨x,rfl⟩
    have z : N K L (E.d x) = 1 := incI (L:=L) (by rw [map_one];exact E.nd x)
    rw [mem_comap,z]; exact one_mem _
  · rintro _ ⟨x,rfl⟩
    rw [mem_comap,di]; exact one_mem _
  intro y
  change NN K L y / E.d (E.d y) ∈ _
  rw [dd]
  exact mem_sup_left (pc (mem_top _))

end Kummer39801.Ext

/-! The Chinese remainder theorem makes the finite congruence indices multiply. -/

namespace Kummer39801
open NumberField IsDedekindDomain Subgroup HeightOneSpectrum WithZero
open scoped NumberField Classical
variable {K : Type} [Field K] [NumberField K]

def cap {G I : Type} [CommGroup G] (R : Finset I) (f : I → Subgroup G) : Subgroup G where
  carrier := {x | ∀ i ∈ R, x ∈ f i}
  one_mem' := fun _ _ => one_mem _
  mul_mem' ha hb := fun i hi => mul_mem (ha i hi) (hb i hi)
  inv_mem' ha := fun i hi => inv_mem (ha i hi)

section
variable {G I : Type} [CommGroup G] (f : I → Subgroup G)
lemma cap0 : cap ∅ f = ⊤ := by ext; simp [cap]
lemma capIns (p : I) (R : Finset I) :
    cap (insert p R) f = f p ⊓ cap R f := by
  ext; simp [cap]
lemma capMono {S T : Finset I} (h : S ⊆ T) : cap T f ≤ cap S f :=
  fun _ hx _ hi => hx _ (h hi)
end

abbrev localC (p : Pl K) := gam (va p)
abbrev Cset (S : Finset (Pl K)) := cap S localC
abbrev Uset (S : Finset (Pl K)) := cap S (fun p => un (va p))

lemma csubset (p : Pl K) : cub ⊤ ≤ localC p := le_sup_left
lemma csub (S : Finset (Pl K)) : cub ⊤ ≤ Cset S := fun _ hx p _ => csubset p hx

lemma crt {S : Finset (Pl K)} {p : Pl K} (hp : p ∉ S) :
    localC p ⊔ Cset S = ⊤ := by
  apply top_unique
  intro x _
  let i := algebraMap (𝓞 K) K
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 K) (x:K)
  have na : a ≠ 0 := by
    rintro rfl; rw [map_zero,zero_div] at h;exact x.ne_zero h.symm
  have nb := nonZeroDivisors.ne_zero hb
  let t (q : Pl K) := if q = p then a else b
  have nt (q : Pl K) : t q ≠ 0 := by unfold t;split <;> assumption
  let m (q : Pl K) := multiplicity q.asIdeal (Ideal.span {t q}) + 2*dep q + 1
  obtain ⟨y,hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s:=insert p S) asIdeal m (fun q _ => q.prime)
    (fun _ _ _ _ hn => asIdeal_injective.ne hn) (fun q => t q)
  have hh (q : Pl K) (hq : q ∈ insert p S) :
      va q (i y / i (t q) - 1) < va q 3^2 := by
    have nq : i (t q) ≠ 0 := (map_ne_zero_iff i RingOfIntegers.coe_injective).mpr (nt q)
    rw [div_sub_one nq,(va q).map_div,div_lt_iff₀ ((va q).pos_iff.mpr nq),
      ← map_sub,dep_val,← exp_nsmul, aval q (nt q),← exp_add,disc]
    have u := (q.intValuation_le_pow_iff_mem _ _).mpr (hy q hq)
    rw [va,valuation_of_algebraMap]
    convert u using 2
    dsimp only [m];simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  have ny : i y ≠ 0 := by
    intro e
    have u := hh p (Finset.mem_insert_self _ _)
    rw [e,zero_div,zero_sub,(va p).map_neg,map_one] at u
    exact u.not_ge (pow_le_one₀ zero_le (v3 _))
  have ib := (map_ne_zero_iff i RingOfIntegers.coe_injective).mpr nb
  let z := Units.mk0 (i y / i b) (div_ne_zero ny ib)
  refine mem_sup.mpr ⟨x/z,?_,z,?_,div_mul_cancel _ _⟩
  · rw [← inv_div]
    apply inv_mem
    apply mem_sup_right
    rw [mn,Units.val_div_eq_div_val,← h]
    change va p (i y/i b/(i a/i b)-1) < _
    rw [div_div_div_cancel_right₀ ib]
    simpa only [t,if_pos rfl] using hh p (Finset.mem_insert_self _ _)
  intro q hq
  have ne : q ≠ p := by rintro rfl;contradiction
  apply mem_sup_right
  rw [mn]
  simpa only [t,if_neg ne,z,Units.val_mk0] using hh q (Finset.mem_insert_of_mem hq)

lemma capIndex (S : Finset (Pl K)) (f : Pl K → Subgroup Kˣ)
    (h : ∀ p, localC p ≤ f p) :
    (cap S f).index = ∏ p ∈ S, (f p).index := by
  induction S using Finset.induction_on with
  | empty => rw [cap0,index_top,Finset.prod_empty]
  | @insert p S hp ih =>
    have g : f p ⊔ cap S f = ⊤ := top_unique ((crt hp).ge.trans
      (sup_le_sup (h p) (show Cset S ≤ cap S f from fun _ hx q hq => h q (hx q hq))))
    have z := relIndex_mul_index (show f p ⊓ cap S f ≤ cap S f from inf_le_right)
    rw [inf_relIndex_right,full g,ih] at z
    rw [capIns,Finset.prod_insert hp,z]

lemma off3 (p : Pl K) (h : va p 3 = 1) : dep p = 0 := by
  rw [dep_val,← exp_zero (M:=ℤ),exp_inj] at h
  omega

lemma tame {w : Kˣ} (hw : Root w) (p : Pl K) (h : va p 3 = 1) :
    (localC p).relIndex (un (va p)) = 3 := by
  rw [localC,relGam p hw (n:=1) le_rfl,weight,off3 _ h,pow_zero,mul_one]

lemma csize {w : Kˣ} (hw : Root w) {S : Finset (Pl K)} (h : Large S) :
    (Cset S).index = (3 ^ dimS S)^2 := by
  have i : ∏ p ∈ S, p.asIdeal ^ dep p = Ideal.span {(3:𝓞 K)} := by
    have f := Ideal.finprod_heightOneSpectrum_pow_multiplicity
      (I:=Ideal.span {(3:𝓞 K)}) (mt Ideal.span_singleton_eq_bot.mp (by norm_num))
    rw [← f]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro p hp
    by_contra e
    exact hp (by change p.asIdeal ^ dep p = 1;rw [off3 p (h.2 _ e),pow_zero])
  have b := congrArg Ideal.absNorm i
  rw [map_prod,show (3:𝓞 K) = ((3:ℕ):𝓞 K) from by norm_num,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,← hw.rank] at b
  simp only [map_pow] at b
  rw [Cset,capIndex _ _ (fun _ => le_rfl)]
  simp only [localC,sizeGam _ hw (n:=1) le_rfl,weight,Finset.prod_mul_distrib,Finset.prod_const,b]
  rw [dimS,pow_add,mul_pow,pow_mul,show (9:ℕ) = 3^2 by decide,← pow_mul,← pow_mul,
    ← pow_mul,← pow_mul,mul_comm S.card,mul_comm (arch K),mul_comm]

end Kummer39801

/-! Every noncube is detected outside an arbitrary finite set of primes. -/

namespace Kummer39801
open NumberField Subgroup
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (L) in
abbrev nLocal (p : Pl K) := localC p ⊔ (Ext.N K L).range
variable (L) in
abbrev nCap (S : Finset (Pl K)) := cap (singles L S) (nLocal L)
variable (L) in
abbrev norms (S : Finset (Pl K)) := (su (up L S)).map (Ext.N K L)

lemma intoN (S : Finset (Pl K)) : norms L S ≤ nCap L S :=
  fun _ hx _ _ => mem_sup_right (map_le_range _ _ hx)

lemma suFin {w : Kˣ} (hw : Root w) (S : Finset (Pl K)) :
    (cub (su S)).relIndex (su S) ≠ 0 := by rw [suCount hw];positivity

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a)
include E

lemma nIndex (S : Finset (Pl K)) : 3^(singles L S).card ≤ (nCap L S).index := by
  rw [nCap,capIndex _ _ (fun _ => le_sup_left),← Finset.prod_const]
  apply Finset.prod_le_prod (by intros;omega)
  intro p hp
  obtain ⟨q,rfl⟩ := existsAbove L p
  have e := E.obs (q:=q) (Finset.mem_filter.mp hp).2
  have n : ¬(⊤ : Subgroup Kˣ) ≤ nLocal L (down K q) := fun h => e (top_unique h)
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp n
  rw [← relIndex_top_right]
  refine three ?_ (show x ∈ (⊤ : Subgroup Kˣ) from hx) hn (mem_sup_left (csubset _ (pc hx)))
  apply keepL (show localC (down K q) ≤ nLocal L _ from le_sup_left)
  rw [relIndex_top_right]; exact good _ E.hw

lemma first {R S : Finset (Pl K)} (h : Large S) (ha : a ∈ su S)
    (f : Cset R ⊔ su S = ⊤) : ∃ p ∈ S, p ∉ R ∧ (fib L p).card = 1 := by
  by_contra! bad
  have le : Cset R ≤ nCap L S := by
    intro x hx p hp
    obtain ⟨ps,pp⟩ := Finset.mem_filter.mp hp
    exact mem_sup_left (hx p (by by_contra g;exact bad p ps g pp))
  have nn := keepL (E.cubN S) (suFin E.hw S)
  have i := relIndex_le_of_le_left (intoN (L:=L) S) nn
  rw [full (show nCap L S ⊔ su S = ⊤ from top_unique (f.ge.trans
    (sup_le_sup le le_rfl)))] at i
  have g : 3 * (norms L S).relIndex (su S) ≤ (norms L S).relIndex (su S) :=
    (E.bound h ha).trans ((E.nIndex S).trans i)
  exact (show ∀ x : ℕ, x ≠ 0 → 3*x ≤ x → False by omega) _ nn g

end Ext

lemma finiteLift {w : Kˣ} (hw : Root w) {R : Finset (Pl K)} (h : Large R) :
    ∃ S, R ⊆ S ∧ Cset R ⊔ su S = ⊤ := by
  let H := Cset R
  have : Finite (Kˣ ⧸ H) := index_ne_zero_iff_finite.mp
    (show (Cset R).index ≠ 0 by rw [csize hw h];positivity)
  let _ := Fintype.ofFinite (Kˣ ⧸ H)
  let f := Function.surjInv (QuotientGroup.mk'_surjective H)
  choose T hT using fun u => finiteU (f u)
  let S := R ∪ Finset.univ.biUnion T
  refine ⟨S,Finset.subset_union_left,top_unique ?_⟩
  intro x _
  let t := QuotientGroup.mk' H x
  have h : x / f t ∈ H :=
    QuotientGroup.eq_iff_div_mem.mp (Function.surjInv_eq (QuotientGroup.mk'_surjective H) t).symm
  have u : T t ⊆ S := (Finset.subset_biUnion_of_mem T (Finset.mem_univ t)).trans
    Finset.subset_union_right
  exact mem_sup.mpr ⟨_,h,_,smono u (hT t),div_mul_cancel x (f t)⟩

lemma detect {w x : Kˣ} (hw : Root w) (hx : NC x) (T : Finset (Pl K)) :
    ∃ p ∉ T, x ∉ localC p := by
  obtain ⟨U,hU⟩ := finiteU x
  obtain ⟨R,r,h⟩ := enlarge (U ∪ T)
  obtain ⟨S,s,f⟩ := finiteLift hw h
  refine extension hw hx ?_
  intro L _ _ _ _ E
  obtain ⟨p,_,hp,g⟩ := E.first (h.mono s) (smono (Finset.subset_union_left.trans
    (r.trans s)) hU) f
  refine ⟨p,fun a => hp (r (Finset.mem_union_right _ a)),?_⟩
  obtain ⟨q,rfl⟩ := existsAbove L p
  exact E.singleNC (q:=q) g

lemma inject {w : Kˣ} (hw : Root w) {S R T : Finset (Pl K)}
    (h : Large S) (f : Cset T ⊔ su S = ⊤) (u : S ⊆ R ∪ T) :
    Cset R ⊓ su S = cub (su S) := by
  apply le_antisymm _ (le_inf ((cmono le_top).trans (csub _)) (cle _))
  rintro x ⟨xr,xs⟩
  by_cases g : NC x
  · refine extension hw g ?_
    intro L _ _ _ _ E
    obtain ⟨p,hp,ht,e⟩ := E.first h xs f
    obtain ⟨q,rfl⟩ := existsAbove L p
    exact (E.singleNC (q:=q) e (xr _ ((Finset.mem_union.mp (u hp)).resolve_right ht))).elim
  obtain ⟨y,_,rfl⟩ := mc.mp (not_not.mp g)
  exact pc (suc.mp xs)

end Kummer39801

/-! Apply detection upstairs to select independent auxiliary primes downstairs. -/

namespace Kummer39801
open NumberField Subgroup
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

lemma croot {S : Finset (Pl K)} {x : Kˣ} (h : x ∈ su S) (c : x ∈ cub ⊤) :
    x ∈ cub (su S) := by
  obtain ⟨y,_,rfl⟩ := mc.mp c
  exact pc (suc.mp h)

lemma boundU {w : Kˣ} (hw : Root w) {T : Finset (Pl K)}
    (hT : ∀ p ∈ T, va p 3 = 1) (A : Subgroup Kˣ) (h : A ≤ Uset T) :
    (Cset T).relIndex A ≤ 3^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [Cset,cap0]
  | @insert p T hp ih =>
    have f : A ≤ un (va p) := fun _ hx => h hx _ (Finset.mem_insert_self _ _)
    have g := tame hw p (hT p (Finset.mem_insert_self _ _))
    have i := relIndex_le_of_le_right f (show (localC p).relIndex (un (va p)) ≠ 0 by
      rw [g];decide)
    have j := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      (fun _ hx _ hq => h hx _ (Finset.mem_insert_of_mem hq))
    rw [Cset,capIns,Finset.card_insert_of_notMem hp,pow_succ']
    exact relIndex_inf_le.trans (Nat.mul_le_mul (i.trans_eq g) j)

lemma fullU {w : Kˣ} (hw : Root w) {S T : Finset (Pl K)}
    (h : Large S) (d : Disjoint S T)
    (e : (Cset T).relIndex (su S) = 3^T.card) : Cset T ⊔ su (S ∪ T) = ⊤ := by
  have s : su S ≤ Uset T := fun _ hx p hp => hx p (Finset.disjoint_right.mp d hp)
  have t : ∀ p ∈ T, va p 3 = 1 := fun p hp => h.2 p (Finset.disjoint_right.mp d hp)
  have r := boundU hw t (Uset T) le_rfl
  have a : (Cset T).relIndex (Uset T) ≠ 0 := by
    apply mt (relIndex_eq_zero_of_le_right (show Uset T ≤ ⊤ from le_top))
    rw [relIndex_top_right,Cset,capIndex _ _ (fun _ => le_rfl)]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => good p hw
  have b : Uset T ≤ Cset T ⊔ su S := by
    have u := relIndex_mul_relIndex (Cset T) (Cset T ⊔ su S) (Cset T ⊔ Uset T)
      le_sup_left (sup_le_sup le_rfl s)
    rw [relIndex_sup_left,e,relIndex_sup_left] at u
    have f : (Cset T).relIndex (Uset T) = 3^T.card :=
      le_antisymm r (e ▸ relIndex_le_of_le_right s a)
    rw [f] at u
    exact le_sup_right.trans (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_left
      (by positivity) (u.trans (mul_one _).symm)))
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := realize h.1 T (fun p => va p x) (fun _ => Valuation.ne_zero_of_unit _ _)
  have sy : y ∈ su (S ∪ T) := by
    apply ms.mpr
    intro p hp
    rw [Finset.mem_union,not_or] at hp
    rw [hy p hp.1,if_neg hp.2]
  have xy : x/y ∈ Uset T := by
    intro p hp
    change va p (↑(x/y):K) = 1
    rw [Units.val_div_eq_div_val,(va p).map_div,hy _ (Finset.disjoint_right.mp d hp),
      if_pos hp,div_self ((va p).ne_zero_of_unit _)]
  have u : x/y ∈ Cset T ⊔ su (S ∪ T) :=
    (sup_le_sup le_rfl (smono Finset.subset_union_left)) (b xy)
  exact (div_mul_cancel x y) ▸ mul_mem u (mem_sup_right sy)

namespace Ext
variable [IsGalois K L] {w a : Kˣ} (E : Ext K L w a) {S T : Finset (Pl K)}
include E

lemma outside (ha : a ∈ su S) (g : (Cset T).relIndex (su S) = 3^T.card)
    (e : T.card + 1 < dimS S) : ∃ x ∈ Cset T ⊓ su S, NC (inc K L x) := by
  by_contra! h
  have f : (cub (su S)).relIndex (Cset T ⊓ su S) ≤ 3 := by
    apply cyclicBound (pc ha)
    intro x hx
    obtain ⟨i,hi⟩ := E.restrict (not_not.mp (h x hx))
    exact ⟨i,croot ((su S).div_mem hx.2 ((su S).pow_mem ha _)) hi⟩
  have z := tower (C:=su S) ((cmono (show su S ≤ ⊤ from le_top)).trans (csub T))
  rw [g,suCount E.hw] at z
  have y := Nat.pow_lt_pow_right (by decide : 1 < 3) e
  rw [pow_succ',← z] at y
  exact y.not_ge (Nat.mul_le_mul_right _ f)

omit [IsGalois K L] in
lemma nextPrime (h : Large S) (ha : a ∈ su S) {x : Kˣ} (hx : x ∈ su S)
    (e : NC (inc K L x)) (T : Finset (Pl K)) :
    ∃ p ∉ S ∪ T, a ∈ localC p ∧ x ∉ localC p := by
  obtain ⟨q,hq,hxq⟩ := detect E.hw.incR e (up L (S ∪ T))
  rw [mup] at hq
  let p := down K q
  let H := (localC q).comap (inc K L)
  have ps : p ∉ S := fun g => hq (Finset.mem_union_left _ g)
  have f : localC p ≤ H := vg K q 2
  refine ⟨p,hq,?_,fun g => hxq (f g)⟩
  have ac : a ∈ H := csubset q (mc.mpr ⟨E.t,mem_top _,E.ht⟩)
  have r := tame E.hw p (h.2 p ps)
  have n : (localC p).relIndex (un (va p)) ≠ 0 := by rw [r];decide
  have g := three (keepL f n) (show x ∈ un (va p) from hx p ps) (show x ∉ H from hxq)
    (f (csubset _ (pc (mem_top x))))
  have u : localC p ⊓ un (va p) = H ⊓ un (va p) := by
    apply riEq (inf_le_inf_right _ f) (show H ⊓ un (va p) ≤ un (va p) from inf_le_right)
    · rw [inf_relIndex_right];exact n
    rw [inf_relIndex_right,inf_relIndex_right,r]
    exact g
  exact (show a ∈ localC p ⊓ un (va p) by rw [u];exact ⟨ac,ha p ps⟩).1

lemma auxiliary (h : Large S) (ha : a ∈ su S) (m : ℕ) (hm : m < dimS S) :
    ∃ T : Finset (Pl K), Disjoint S T ∧ a ∈ Cset T ∧ T.card = m ∧
      (Cset T).relIndex (su S) = 3^T.card := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp [Cset,cap0],rfl,by simp [Cset,cap0]⟩
  | succ m ih =>
    obtain ⟨T,d,at',c,i⟩ := ih (by omega)
    obtain ⟨x,hx,nx⟩ := E.outside ha i (by omega)
    obtain ⟨p,hp,ap,xp⟩ := E.nextPrime h ha hx.2 nx T
    rw [Finset.mem_union,not_or] at hp
    have l := tame E.hw p (h.2 p hp.1)
    have b : Cset T ⊓ su S ≤ un (va p) := fun _ hy => hy.2 p hp.1
    have u : (localC p).relIndex (un (va p)) ≠ 0 := by rw [l];decide
    have r := le_antisymm ((relIndex_le_of_le_right b u).trans_eq l)
      (three (keepR b u) hx xp (csubset _ (pc (mem_top _))))
    refine ⟨insert p T,Finset.disjoint_insert_right.mpr ⟨hp.1,d⟩,
      ?_,by rw [Finset.card_insert_of_notMem hp.2,c],?_⟩
    · rw [Cset,capIns];exact ⟨ap,at'⟩
    rw [Cset,capIns,← relIndex_inf_mul_relIndex, Finset.card_insert_of_notMem hp.2,pow_succ']
    exact congrArg₂ (· * ·) r i

end Ext
end Kummer39801

/-! Pass from a completed solution to the image of a global norm modulo local cubes. -/

namespace Kummer39801
open NumberField Subgroup
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

def At (p : Pl K) (a b : Kˣ) :=
  Sol (algebraMap K (p.adicCompletion K) (a:K)) (algebraMap K (p.adicCompletion K) (b:K))

lemma approxSol (p : Pl K) {a b : Kˣ} (h : At p a b) :
    ∃ x y z : K, va p (form (a:K) x y z / (b:K) - 1) < va p 3^2 := by
  let F := p.adicCompletion K
  let i := algebraMap K F
  let f (u : F × F × F) := form (i a) u.1 u.2.1 u.2.2 / i b - 1
  have fc : Continuous f := by
    dsimp only [f,form]
    fun_prop
  have vi (x : K) : Valued.v (i x) = va p x := p.valuedAdicCompletion_eq_valuation' x
  have d := p.denseRange_algebraMap K
  let U := {x : F | Valued.v.restrict x < Valued.v.restrict (i (3^2))}
  have u : (f ⁻¹' U).Nonempty := by
    obtain ⟨x,y,z,e⟩ := h
    refine ⟨(x,y,z),?_⟩
    change Valued.v.restrict (form (i a) x y z / i b - 1) < Valued.v.restrict (i (3^2))
    have n : i b ≠ 0 := (map_ne_zero_iff i i.injective).mpr b.ne_zero
    rw [Valuation.restrict_lt_iff, e,div_self n,sub_self,map_zero,vi,map_pow]
    exact pow_pos (vp _) _
  obtain ⟨⟨x,y,z⟩,e⟩ := (d.prodMap (d.prodMap d)).exists_mem_open
    ((Valued.isOpen_ball F (Valued.v.restrict (i (3^2)))).preimage fc) u
  refine ⟨x,y,z,?_⟩
  change Valued.v.restrict (form (i a) (i x) (i y) (i z) / i b - 1) <
    Valued.v.restrict (i (3^2)) at e
  have ev : i (form (a:K) x y z / (b:K) - 1) =
      form (i a) (i x) (i y) (i z) / i b - 1 := by simp [form,map_ofNat]
  rwa [Valuation.restrict_lt_iff,← ev,vi,vi,map_pow] at e

namespace Ext
variable [IsGalois K L] {w a b : Kˣ} (E : Ext K L w a)

omit [IsGalois K L] in
lemma nz (x y z : K) (h : form (a:K) x y z ≠ 0) :
    algebraMap K L x + algebraMap K L y * E.t + algebraMap K L z * (E.t:L)^2 ≠ 0 := by
  intro e
  have ht : (E.t:L)^3 = algebraMap K L a := by rw [← Units.val_pow_eq_pow_val,E.ht];rfl
  have g := ident (E.hw.incR (L:=L)).eqn (algebraMap K L x)
    (algebraMap K L y * E.t) (algebraMap K L z * (E.t:L)^2)
  rw [e,zero_mul,zero_mul] at g
  apply h
  apply (algebraMap K L).injective
  rw [map_zero,g]
  simp only [form,map_sub,map_add,map_mul,map_pow,map_ofNat,← ht]
  ring

include E in
lemma input (p : Pl K) (h : At p a b) : b ∈ nLocal L p := by
  obtain ⟨x,y,z,hx⟩ := approxSol p h
  have n : form (a:K) x y z ≠ 0 := by
    intro e
    rw [e,zero_div,zero_sub,(va p).map_neg,map_one] at hx
    exact hx.not_ge (pow_le_one₀ zero_le (v3 _))
  let Y := Units.mk0 _ (E.nz x y z n)
  have b1 : N K L Y / b ∈ near (va p) 2 := by
    rw [mn,Units.val_div_eq_div_val,E.normForm x y z Y rfl]
    exact hx
  have b2 : N K L Y / b ∈ nLocal L p := mem_sup_left (mem_sup_right b1)
  have b3 : N K L Y ∈ nLocal L p := mem_sup_right ⟨Y,rfl⟩
  simpa only [div_div_cancel] using (nLocal L p).div_mem b3 b2

end Ext
end Kummer39801

/-! Keep the auxiliary primes in the enlarged S-unit group until the last comparison. -/

namespace Kummer39801
open NumberField Subgroup
open scoped Classical

lemma comparison {G : Type} [CommGroup G] {C B D N : Subgroup G}
    (inB : N ≤ B) (inD : N ≤ D) (cb : C ≤ B) (c : C ⊓ D = cub D)
    (cn : cub D ≤ N) (fin : (cub D).relIndex D ≠ 0)
    (size : C.index = 3 * (cub D).relIndex D)
    (bnd : 3 * N.relIndex D ≤ B.index) : N = B ⊓ D := by
  have ne : C.index ≠ 0 := by rw [size];exact mul_ne_zero (by decide) fin
  have z : C.relIndex B ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero ne
  have e := tower (C:=D) cb
  rw [← inf_relIndex_right C D,c] at e
  have i := relIndex_le_of_le_right (show B ⊓ D ≤ B from inf_le_left) z
  have f : C.relIndex (B ⊓ D) ≠ 0 := keepR inf_le_left z
  apply riEq (le_inf inB inD) inf_le_right (keepL cn fin)
  rw [inf_relIndex_right]
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (mul_ne_zero (by decide : 3 ≠ 0) f))
  calc
    _ = C.relIndex (B ⊓ D) * (3 * N.relIndex D) := by ring
    _ ≤ C.relIndex B * B.index := Nat.mul_le_mul i bnd
    _ = _ := by rw [relIndex_mul_index cb,size,← e,mul_assoc]

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
namespace Ext
variable [IsGalois K L] {w a b : Kˣ} (E : Ext K L w a)
include E

lemma allNorm {S : Finset (Pl K)} (h : Large S) (ha : a ∈ su S)
    (hb : b ∈ su S) (loc : ∀ p, At p a b) : b ∈ (N K L).range := by
  have s : 0 < dimS S := Nat.add_pos_left (show 0 < arch K from Fintype.card_pos) _
  obtain ⟨T,d,ca,t,f⟩ := E.auxiliary h ha (dimS S-1) (by omega)
  let R := S ∪ T
  have sr : S ⊆ R := Finset.subset_union_left
  have l : Large R := h.mono sr
  have inj : Cset S ⊓ su R = cub (su R) :=
    inject E.hw l (fullU E.hw h d f) (by exact Finset.Subset.refl _)
  have g : singles L R ⊆ S := by
    intro p hp
    obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp hr with u|u
    · exact u
    obtain ⟨q,rfl⟩ := existsAbove L p
    exact (E.singleNC (q:=q) hi (ca _ u)).elim
  have cb : Cset S ≤ nCap L R := fun _ hx p hp => mem_sup_left (hx p (g hp))
  have sz : (Cset S).index = 3 * (cub (su R)).relIndex (su R) := by
    rw [csize E.hw h,suCount E.hw,← pow_succ',← pow_mul]
    congr 1
    change dimS S * 2 = arch K + (S ∪ T).card + 1
    rw [Finset.card_union_of_disjoint d,t]
    unfold dimS at *
    omega
  have eq := comparison (intoN (L:=L) R) (E.nunitS R) cb inj (E.cubN R)
    (suFin E.hw R) sz ((E.bound l (smono sr ha)).trans (E.nIndex R))
  have v : b ∈ norms L R := eq.symm ▸
    (show b ∈ nCap L R ⊓ su R from ⟨fun p _ => E.input p (loc p),smono sr hb⟩)
  exact map_le_range _ _ v

lemma descend (loc : ∀ p, At p a b) : Sol (a:K) (b:K) := by
  obtain ⟨U,u⟩ := finiteU a
  obtain ⟨V,v⟩ := finiteU b
  obtain ⟨S,t,h⟩ := enlarge (U ∪ V)
  obtain ⟨Y,rfl⟩ := E.allNorm h (smono (Finset.subset_union_left.trans t) u)
    (smono (Finset.subset_union_right.trans t) v) loc
  obtain ⟨x,y,z,g⟩ := E.coords Y
  exact ⟨x,y,z,(E.normForm _ _ _ Y g).symm⟩
end Ext

lemma prove {w a b : Kˣ} (hw : Root w) (loc : ∀ p, At p a b) : Sol (a:K) (b:K) := by
  by_cases h : NC a
  · exact extension hw h fun _ _ _ _ _ E => E.descend loc
  obtain ⟨c,_,rfl⟩ := mc.mp (not_not.mp h)
  refine ⟨((b:K)+2)/3, ((b:K)-1)/(3*c), ((b:K)-1)/(3*(c:K)^2),?_⟩
  rw [Units.val_pow_eq_pow_val,form]
  field_simp
  ring

end Kummer39801

end

theorem OMA.solution : OMA.R_mo_39801_R1_H1_R1.H1 := by
  intro K _ _ ω a b hw ha hb loc
  have nw : ω ≠ 0 := by
    rintro rfl
    norm_num at hw
  have h : Kummer39801.Root (Units.mk0 ω nw) := by
    constructor
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one]
      linear_combination (ω-1)*hw
    intro g
    have e : ω = 1 := congrArg Units.val g
    rw [e] at hw
    norm_num at hw
  exact Kummer39801.prove (a:=Units.mk0 a ha) (b:=Units.mk0 b hb) h loc
