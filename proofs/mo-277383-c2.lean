import OMAStatements.S_mo_277383_c2

open OMA.S_mo_277383_c2
namespace MomentPaths

variable {q m n : ℕ} [Fact q.Prime]

abbrev Line (q : ℕ) := ZMod q × ZMod q × ZMod q × ZMod q
abbrev Point (q m : ℕ) := Fin (m+1) × ZMod q × ZMod q × ZMod q

def atLayer (p : Line q) (i : Fin (m+1)) : Point q m :=
  (i, p.2.1 + i.val * p.1, p.2.2.1 + i.val * p.1^2, p.2.2.2 + i.val * p.1^3)

lemma uniqueLine {p r : Line q} {i j : Fin (m+1)}
    (h : atLayer p i = atLayer r j) (hs : p.1 = r.1) : p = r := by
  have e : i = j := congrArg Prod.fst h
  subst j
  simp only [atLayer, hs, Prod.mk.injEq, add_left_inj, true_and] at h
  exact Prod.ext hs (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

/- 沿斜率为 s 的路径，每前进一层，这个量增加 (s-a)(s-c)(s-t)。 -/
def height (a c t : ZMod q) (x : Point q m) : ZMod q :=
  x.2.2.2 - (a+c+t)*x.2.2.1 + (a*c+a*t+c*t)*x.2.1 - a*c*t*x.1.val

lemma delta (a c t : ZMod q) (p : Line q) (i j : Fin (m+1)) :
    height a c t (atLayer p j) - height a c t (atLayer p i) =
      (j.val - (i.val : ZMod q)) * (p.1-a) * (p.1-c) * (p.1-t) := by
  simp only [height, atLayer]
  ring

lemma noQuad (hq : m < q) {a b c d : Line q} (hab : a ≠ b) (hbc : b ≠ c)
    {i j k l : Fin (m+1)} (ij : i < j) (jk : j < k) (kl : k < l)
    (x : atLayer a i = atLayer d i) (y : atLayer a j = atLayer b j)
    (z : atLayer b k = atLayer c k) (w : atLayer c l = atLayer d l) : False := by
  have ba : b.1 ≠ a.1 := fun e => hab (uniqueLine y e.symm)
  have bc : b.1 ≠ c.1 := fun e => hbc (uniqueLine z e)
  have key (t : ZMod q) :
      (k.val - (j.val : ZMod q)) * (b.1-a.1) * (b.1-c.1) * (b.1-t) =
      (l.val - (i.val : ZMod q)) * (d.1-a.1) * (d.1-c.1) * (d.1-t) := by
    have A := delta a.1 c.1 t a i j
    have C := delta a.1 c.1 t c k l
    rw [x,y] at A
    rw [← z,w] at C
    simp only [sub_self, mul_zero, zero_mul, sub_eq_zero] at A C
    rw [← delta, ← delta, A, C]
  have val (u : Fin (m+1)) : (u.val : ZMod q).val = u.val :=
    ZMod.val_natCast_of_lt (by omega)
  have kj : (k.val : ZMod q) ≠ j.val := by
    intro e
    have h := congrArg ZMod.val e
    rw [val, val] at h
    omega
  -- 先取 t 为直达路径的斜率，使右侧为零。
  have bd : b.1 = d.1 := by
    by_contra ne
    have h := key d.1
    rw [sub_self, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr kj)
      (sub_ne_zero.mpr ba)) (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ne) h
  -- 再取 t 为第一段的斜率，约去非零因子后比较层数差。
  have h := key a.1
  rw [← bd] at h
  have e := mul_right_cancel₀ (sub_ne_zero.mpr ba)
    (mul_right_cancel₀ (sub_ne_zero.mpr bc) (mul_right_cancel₀ (sub_ne_zero.mpr ba) h))
  rw [← Nat.cast_sub (show j.val ≤ k.val by omega),
      ← Nat.cast_sub (show i.val ≤ l.val by omega)] at e
  have f := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at f
  omega

def path (V : Point q m ↪ Fin n) (p : Line q) : Fin (m+1) ↪ Fin n :=
  ⟨fun i => V (atLayer p i), fun _ _ h => congrArg Prod.fst (V.injective h)⟩

lemma build (hm : 1 ≤ m) (hq : m < q) (V : Point q m ↪ Fin n) (L : Fin n ↪ Line q) :
    ∃ P : Paths n m, ¬ SquareD P := by
  have inj : Function.Injective (path V) := by
    intro p r h
    have atI (i : Fin (m+1)) : atLayer p i = atLayer r i :=
      V.injective (DFunLike.congr_fun h i)
    have A := atI ⟨0, by omega⟩
    have B := atI ⟨1, by omega⟩
    apply uniqueLine A
    have h0 := congrArg (fun x : Point q m => x.2.1) A
    have h1 := congrArg (fun x : Point q m => x.2.1) B
    simp [atLayer] at h0 h1
    rw [h0] at h1
    exact add_left_cancel h1
  let P : Paths n m := ⟨fun a => path V (L a), inj.comp L.injective⟩
  refine ⟨P, ?_⟩
  rintro ⟨x,y,z,w,a,b,c,d,_,nd,⟨i,j,ij,hx,hy⟩,⟨j',k,jk,hy',hz⟩,
    ⟨k',l,kl,hz',hw⟩,⟨i',l',_,hx',hw'⟩⟩
  have eqn {p r : Fin n} {s t : Fin (m+1)} (h : P p s = P r t) :
      atLayer (L p) s = atLayer (L r) t := V.injective h
  have X := eqn (hx.trans hx'.symm)
  have Y := eqn (hy.trans hy'.symm)
  have Z := eqn (hz.trans hz'.symm)
  have W := eqn (hw.trans hw'.symm)
  have ei : i = i' := congrArg Prod.fst X
  have ej : j = j' := congrArg Prod.fst Y
  have ek : k = k' := congrArg Prod.fst Z
  have el : l = l' := congrArg Prod.fst W
  subst i' j' k' l'
  simp at nd
  exact noQuad hq (L.injective.ne nd.1.1) (L.injective.ne nd.2.1.1) ij jk kl X Y Z W

end MomentPaths

open MomentPaths in
theorem OMA.solution : type_of% @OMA.S_mo_277383_c2.main := by
  intro n m hm lo hi
  obtain ⟨q, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (128*(m+1)) (by omega)
  let _ : Fact q.Prime := ⟨prime⟩
  have hv : Fintype.card (Point q m) ≤ Fintype.card (Fin n) := by
    simp only [Point, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    calc
      _ = (m+1)*q^3 := by ring
      _ ≤ (2*m)*(512*m)^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (128*m)^4 := by ring
      _ ≤ n := lo
  have hp : Fintype.card (Fin n) ≤ Fintype.card (Line q) := by
    simp only [Line, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hi.le.trans ((Nat.pow_le_pow_left lower.le 4).trans (by exact le_of_eq (by ring)))
  obtain ⟨V⟩ := Function.Embedding.nonempty_of_card_le hv
  obtain ⟨L⟩ := Function.Embedding.nonempty_of_card_le hp
  exact build hm (by omega) V L
