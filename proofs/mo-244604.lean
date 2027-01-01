import OMAStatements.S_mo_244604
import Mathlib

/-!
# A faithful mirror-symmetric Heawood drawing of coordinate degree at most 18

For the below-21 question of Moritz Firsching (MathOverflow 244604), take
seven point vertices and reflect them in a vertical axis to get the seven
line vertices of the Fano incidence graph. In coordinates with edge length
two, the first four points are (1,s), (1,-s), (-1,t), (d,0), and the last
three are (u,v), (r,j), (w,k). Requiring w = u + 2 and k - t = v - s
makes two edges equal as directed vectors. The resulting coordinates are
polynomials in one isolated real root s of degree at most eighteen.

Eight circle identities give all twenty-one edges. Rational enclosures
certify that all other distances differ from the edge length. To exclude
vertices on edge interiors, separate points using rational linear forms.
-/

noncomputable section

namespace Heawood18

open OMA.S_mo_244604
open scoped Matrix IntermediateField

/-- A rational center and an absolute error bound. -/
structure BI where
  c : ℚ
  r : ℚ

namespace BI
def fits (b : BI) (z : ℝ) : Prop := |z - (b.c : ℝ)| ≤ (b.r : ℝ)
def atom (q : ℚ) : BI := ⟨q, 0⟩
def plus (a b : BI) : BI := ⟨a.c+b.c, a.r+b.r⟩
def minus (a b : BI) : BI := ⟨a.c-b.c, a.r+b.r⟩
def times (a b : BI) : BI :=
  ⟨a.c*b.c, |a.c| * b.r+|b.c| * a.r+a.r*b.r⟩
lemma exactVal (q : ℚ) : (atom q).fits q := by simp [fits,atom]
section
variable {a b : BI} {x y : ℝ} (ha : a.fits x) (hb : b.fits y)
include ha hb
lemma addVal :
    (plus a b).fits (x+y) := by
  unfold fits at *
  simp only [plus, Rat.cast_add]
  rw [show x+y-((a.c:ℝ)+b.c) = (x-a.c)+(y-b.c) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)
lemma subVal :
    (minus a b).fits (x-y) := by
  unfold fits at *
  simp only [minus, Rat.cast_sub, Rat.cast_add]
  rw [show x-y-((a.c:ℝ)-b.c) = (x-a.c)-(y-b.c) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)
lemma mulVal :
    (times a b).fits (x*y) := by
  unfold fits at *
  have hA : 0 ≤ (a.r:ℝ) := (abs_nonneg _).trans ha
  simp only [times, Rat.cast_mul, Rat.cast_add, Rat.cast_abs]
  rw [show x*y-(a.c:ℝ)*b.c =
    (a.c:ℝ)*(y-b.c) + (b.c:ℝ)*(x-a.c) + (x-a.c)*(y-b.c) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
end
lemma widen {a b : BI} {x : ℝ} (ha : a.fits x) (h : |a.c-b.c|+a.r ≤ b.r) :
    b.fits x := by
  unfold fits at *
  have h' : |(a.c:ℝ)-b.c|+a.r ≤ b.r := by exact_mod_cast h
  rw [show x-(b.c:ℝ) = ((a.c:ℝ)-b.c)+(x-a.c) by ring]
  exact (abs_add_le ..).trans ((add_le_add (le_refl _) ha).trans h')
lemma ltVal {a b : BI} {x y : ℝ} (ha : a.fits x) (hb : b.fits y)
    (h : a.c+a.r < b.c-b.r) : x < y := by
  have h' : (a.c:ℝ)+a.r < (b.c:ℝ)-b.r := by exact_mod_cast h
  unfold fits at ha hb
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]
lemma excludes {a : BI} {x : ℝ} {q : ℚ} (ha : a.fits x) (h : a.r < |q-a.c|) :
    x ≠ (q:ℝ) := by
  rintro rfl
  unfold fits at ha
  exact (not_lt_of_ge ha) (by exact_mod_cast h)
end BI

/-- Evaluate a coefficient list, constant term first. -/
def ev (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: p => (c : ℝ) + x * ev x p

def eb (x : BI) : List ℚ → BI
  | [] => .atom 0
  | c :: p => .plus (.atom c) (.times x (eb x p))

lemma evFits {x : ℝ} {b : BI} (h : b.fits x) (cs : List ℚ) : (eb b cs).fits (ev x cs) := by
  induction cs with
  | nil => simpa [eb, ev] using BI.exactVal 0
  | cons c cs ih => exact BI.addVal (BI.exactVal c) (BI.mulVal h ih)

lemma evIn (x : ℝ) (cs : List ℚ) : ev x cs ∈ ℚ⟮x⟯ := by
  induction cs with
  | nil => exact zero_mem _
  | cons c cs ih =>
    exact add_mem ((ℚ⟮x⟯).algebraMap_mem c)
      (mul_mem (IntermediateField.mem_adjoin_simple_self ℚ x) ih)

open scoped IntermediateField

/-- The chosen root has positive second coordinate in the twice-unit normalization. -/
def polyR (x : ℝ) : ℝ := (-6912) + (-59904) * x ^ 2 + 147552 * x ^ 4 + (-98704) * x ^ 6 + 117981 * x ^ 8 + (-67023) * x ^ 10 + 35128 * x ^ 12 + (-12192) * x ^ 14 + 5760 * x ^ 16 + 576 * x ^ 18
def seed : BI := ⟨(61701205463879 / 80000000000000), (1 / 400000000000000)⟩

lemma seedExists : ∃ x : ℝ, seed.fits x ∧ polyR x = 0 := by
  obtain ⟨x, hx, hzero⟩ := @intermediate_value_Icc ℝ _ _ _ _ ℝ _ _ _ (154253013659697 / 200000000000000) (77126506829849 / 100000000000000) (by norm_num) polyR (by unfold polyR; fun_prop) 0 (by norm_num [polyR])
  refine ⟨x, ?_, hzero⟩
  rcases hx with ⟨hl,hu⟩
  unfold BI.fits seed
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def box (q : ℚ) : BI := ⟨q, 1 / 500000⟩

lemma enc {x : ℝ} (hx : seed.fits x) (cs : List ℚ) (q : ℚ)
    (bound : |(eb seed cs).c-q|+(eb seed cs).r ≤ 1/500000 := by decide +kernel) :
    (box q).fits (ev x cs) :=
  BI.widen (evFits hx _) bound

def coeffD : List ℚ := ([-85800421326528, 0, 247004069801616, 0, -200661316700052, 0, 262655783951147, 0, -160535504104693, 0, 92438708421992, 0, -37318344547296, 0, 14223064878720, 0, 1473427811520] : List ℚ).map (· / 36603376478208)

def coeffS : List ℚ := [0, 1]

def coeffT : List ℚ := ([0, -251102259737538342336, 0, 668209623755288632272, 0, -448426511120602271652, 0, 528755393736698509255, 0, -302103413916708665177, 0, 162005149301453728648, 0, -52913837434230948192, 0, 24398383678222151808, 0, 2456535181104077760] : List ℚ).map (· / 27686940381622444032)

def restU : List ℚ := ([0, -410630353211503667376, 0, 311801147959388222508, 0, -297157047383940991561, 0, 122269845100646608391, 0, -42316741081919284600, 0, 15071371015592393376, 0, -7315170560682318720, 0, -729766828392049728] : List ℚ).map (· / 166121642289734664192)
def coeffU : List ℚ := 86341289837323031 / 96135209658411264 :: restU

def coeffV : List ℚ := ([0, -320592817584722695104, 0, 191347721827030463184, 0, -433764867181290489732, 0, 326163377374928814695, 0, -141202670508225337177, 0, 66002220816547389320, 0, -41127323089241575776, 0, 6631792595436525696, 0, 862427811981859776] : List ℚ).map (· / 221495523052979552256)

def coeffR : List ℚ := ([-704718082487055373632, 0, 1531639551696832960560, 0, -1222487283542505020556, 0, 1489200361006641363889, 0, -850848029781483832223, 0, 461842793913289905208, 0, -184437841549309694880, 0, 71865469559822256000, 0, 7416806970461894208] : List ℚ).map (· / 166121642289734664192)

def restJ : List ℚ := ([0, 503365882897212683760, 0, -365561541467828060268, 0, 414200593388046989885, 0, -232548180167444968963, 0, 123822128657107019864, 0, -42221638414826287392, 0, 18347169274655794560, 0, 1864973569164952896] : List ℚ).map (· / 20135956641179959296)
def coeffJ : List ℚ := 0 :: -122548973878631599 / 11652752685868032 :: restJ

def coeffW : List ℚ := 278611709154145559 / 96135209658411264 :: restU

def coeffK : List ℚ := 0 :: -134201726564499631 / 11652752685868032 :: restJ

structure FR where
  d : ℝ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  j : ℝ
  w : ℝ
  k : ℝ

def realF (x : ℝ) : FR := ⟨ev x coeffD, ev x coeffS, ev x coeffT, ev x coeffU, ev x coeffV, ev x coeffR, ev x coeffJ, ev x coeffW, ev x coeffK⟩

/-- The eight circle equations. The other edges follow by reflection. -/
structure Crc (f : FR) : Prop where
  c0 : (f.d + 1)^2 + f.s^2 = 4
  c1 : (f.d - 1)^2 + f.t^2 = 4
  c2 : (f.u + 1)^2 + (f.v - f.s)^2 = 4
  c3 : (f.r + 1)^2 + (f.j + f.s)^2 = 4
  c4 : (f.w - 1)^2 + (f.k - f.t)^2 = 4
  c5 : (f.u + f.r)^2 + (f.v - f.j)^2 = 4
  c6 : (f.u + f.w)^2 + (f.v - f.k)^2 = 4
  c7 : (f.r + f.w)^2 + (f.j - f.k)^2 = 4

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
section
lemma crc (x : ℝ) (hx : polyR x = 0) : Crc (realF x) := by
  unfold polyR at hx
  constructor <;>
    simp only [realF, coeffD, coeffS, coeffT, coeffU, coeffV, coeffR, coeffJ, coeffW,
      coeffK, restJ, restU, List.map_cons, List.map_nil, ev, Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg,
      Rat.cast_one, Rat.cast_zero] <;> ring_nf <;> grind only

open Polynomial (C X) in
lemma degreeSeed {x : ℝ} (hx : polyR x = 0) :
    IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ 18 := by
  let p : Polynomial ℚ := C ((-6912) : ℚ)+ C ((-59904) : ℚ) * X ^ 2 + C (147552 : ℚ) * X ^ 4 + C ((-98704) : ℚ) * X ^ 6 + C (117981 : ℚ) * X ^ 8 + C ((-67023) : ℚ) * X ^ 10 + C (35128 : ℚ) * X ^ 12 + C ((-12192) : ℚ) * X ^ 14 + C (5760 : ℚ) * X ^ 16 + C (576 : ℚ) * X ^ 18
  have hd : p.natDegree = 18 := by dsimp [p]; compute_degree <;> norm_num
  have hn : p ≠ 0 := by intro h; simp [h] at hd
  have he : Polynomial.aeval x p = 0 := by
    norm_num [p, polyR, map_add, map_mul, map_pow, Polynomial.aeval_C] at hx ⊢
    exact hx
  exact ⟨(show IsAlgebraic ℚ x from ⟨p, hn, he⟩).isIntegral,
    hd ▸ (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x he) hn)⟩

lemma degreeOfMem {x y : ℝ} (hx : polyR x = 0) (hy : y ∈ ℚ⟮x⟯) :
    IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree ≤ 18 := by
  have ⟨hint,hdeg⟩ := degreeSeed hx
  let := IntermediateField.adjoin.finiteDimensional hint
  let a : ℚ⟮x⟯ := ⟨y,hy⟩
  have heq : minpoly ℚ y = minpoly ℚ a := minpoly.algHom_eq _ (ℚ⟮x⟯).val.injective a
  have halg := (Algebra.IsIntegral.isIntegral (R := ℚ) a).isAlgebraic
  refine ⟨?_, heq ▸ (minpoly.natDegree_le a).trans ((IntermediateField.adjoin.finrank hint) ▸ hdeg)⟩
  exact ⟨minpoly ℚ a, minpoly.ne_zero halg.isIntegral, minpoly.dvd_iff.mp (heq ▸ dvd_refl _)⟩


def FR.xx (f : FR) : Fin 14 → ℝ := ![1, -(f.u), f.w, -(f.r), 1, -(f.d), (-1), -((-1)), f.d, -(1), f.r, -(f.w), f.u, -(1)]
def FR.yy (f : FR) : Fin 14 → ℝ := ![f.s, f.v, f.k, f.j, -f.s, 0, f.t, f.t, 0, -f.s, f.j, f.k, f.v, f.s]

def bx : Fin 14 → BI := ![⟨1, 0⟩, box (13041 / 62500), box (111959 / 62500), box (-53961 / 1000000), ⟨1, 0⟩, box (-169061 / 200000), ⟨(-1), 0⟩, ⟨1, 0⟩, box (169061 / 200000), ⟨(-1), 0⟩, box (53961 / 1000000), box (-111959 / 62500), box (-13041 / 62500), ⟨(-1), 0⟩]
def byy : Fin 14 → BI := ![box (154253 / 200000), box (-1065519 / 1000000), box (19653 / 125000), box (928489 / 1000000), box (-154253 / 200000), ⟨0, 0⟩, box (249251 / 125000), box (249251 / 125000), ⟨0, 0⟩, box (-154253 / 200000), box (928489 / 1000000), box (19653 / 125000), box (-1065519 / 1000000), box (154253 / 200000)]

def edge (i j : Fin 14) : Prop :=
  (i-j = 1 ∨ j-i = 1) ∨ (Even i.val ∧ j = i+5) ∨ (Even j.val ∧ i = j+5)
instance : DecidableRel edge := λ i j ↦ by unfold edge; infer_instance

lemma adjIff (i j : Fin 14) : heawoodGraph.Adj i j ↔ edge i j := by
  change ((i-j = 1 ∨ j-i = 1) ∨
    ((∃ k : {v : Fin 14 // Even v.val}, s(k.val,k.val+5) = s(i,j)) ∧ i ≠ j)) ↔ edge i j
  revert i j
  decide +kernel

noncomputable def ptF (f : FR) (i : Fin 14) : Plane := !₂[f.xx i / 2, f.yy i / 2]

lemma distEq (f : FR) (i j : Fin 14) : dist (ptF f i) (ptF f j) = 1 ↔
    (f.xx i-f.xx j)^2+(f.yy i-f.yy j)^2=4 := by
  have h : ∀ x y z w : ℝ, dist !₂[x,y] !₂[z,w] = 1 ↔ (x-z)^2+(y-w)^2=1 := by
    intro x y z w
    simp [dist_eq_norm_sub, PiLp.norm_eq_of_L2]
  rw [ptF,ptF,h]
  constructor <;> intro hh <;> linarith

lemma edgeLengths (f : FR) (hc : Crc f) : ∀ i j : Fin 14,
    edge i j → (f.xx i-f.xx j)^2+(f.yy i-f.yy j)^2=4 := by
  intro i j hij
  cases hc
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide +kernel)
    | simp [FR.xx, FR.yy]; linarith

def dBox (i j : Fin 14) : BI :=
  let x := BI.minus (bx i) (bx j)
  let y := BI.minus (byy i) (byy j)
  BI.plus (BI.times x x) (BI.times y y)

def FitB (f : FR) := ∀ i, (bx i).fits (f.xx i) ∧ (byy i).fits (f.yy i)

lemma sepC : ∀ i j : Fin 14, i ≠ j →
    (bx i).c+(bx i).r < (bx j).c-(bx j).r ∨ (bx j).c+(bx j).r < (bx i).c-(bx i).r ∨
    (byy i).c+(byy i).r < (byy j).c-(byy j).r ∨ (byy j).c+(byy j).r < (byy i).c-(byy i).r := by
  decide +kernel

lemma injPt (f : FR) (hf : FitB f) : Function.Injective (ptF f) := by
  intro i j hh
  by_contra hn
  have h0 := congrArg (λ p : Plane => p 0) hh
  have h1 := congrArg (λ p : Plane => p 1) hh
  change f.xx i / 2 = f.xx j / 2 at h0
  change f.yy i / 2 = f.yy j / 2 at h1
  rcases sepC i j hn with q|q|q|q
  · linarith [BI.ltVal (hf i).1 (hf j).1 q]
  · linarith [BI.ltVal (hf j).1 (hf i).1 q]
  · linarith [BI.ltVal (hf i).2 (hf j).2 q]
  · linarith [BI.ltVal (hf j).2 (hf i).2 q]

lemma distanceData : ∀ i j : Fin 14, ¬edge i j →
    (dBox i j).r < |4-(dBox i j).c| := by
  decide +kernel

lemma noExtra (f : FR) (hf : FitB f) (i j : Fin 14)
    (h : dist (ptF f i) (ptF f j) = 1) : heawoodGraph.Adj i j := by
  apply (adjIff i j).2
  by_contra hn
  have ax := BI.subVal (hf i).1 (hf j).1
  have ay := BI.subVal (hf i).2 (hf j).2
  have b := BI.addVal (BI.mulVal ax ax) (BI.mulVal ay ay)
  have he := BI.excludes (a := dBox i j) (q := 4) b (distanceData i j hn)
  apply he
  simpa [pow_two] using (distEq f i j).1 h

def sBox (q : ℚ × ℚ) (i : Fin 14) : BI :=
  BI.plus (BI.times (BI.atom q.1) (bx i)) (BI.times (BI.atom q.2) (byy i))
def score (q : ℚ × ℚ) (f : FR) (i : Fin 14) : ℝ :=
  (q.1 : ℝ)*f.xx i+(q.2 : ℝ)*f.yy i
def below (q : ℚ × ℚ) (i w : Fin 14) : Prop :=
  (sBox q i).c+(sBox q i).r < (sBox q w).c-(sBox q w).r
instance (q : ℚ × ℚ) (i w : Fin 14) : Decidable (below q i w) := by unfold below; infer_instance

lemma scoreFits {f : FR} (hf : FitB f) (q : ℚ × ℚ) (i : Fin 14) :
    (sBox q i).fits (score q f i) :=
  BI.addVal (BI.mulVal (BI.exactVal _) (hf i).1) (BI.mulVal (BI.exactVal _) (hf i).2)

def dirs : Fin 13 → ℚ × ℚ := ![((-8), (-5)), (8, 5), (1, (-1)), ((-1), 3), (1, 7), (0, (-1)), ((-2), (-1)), ((-1), (-1)), ((-2), 1), (1, 2), (2, (-1)), ((-5), (-1)), (5, (-1))]
lemma sepData : ∀ i j w : Fin 14, edge i j → ∃ q : Fin 13,
    (i = w ∨ below (dirs q) i w) ∧ (j = w ∨ below (dirs q) j w) := by
  intro i; fin_cases i <;> decide +kernel

lemma noInterior (f : FR) (hf : FitB f) {i j : Fin 14} (hij : heawoodGraph.Adj i j)
    (w : Fin 14) : ptF f w ∉ openSegment ℝ (ptF f i) (ptF f j) := by
  rintro ⟨a,b,ha,hb,hab,hh⟩
  obtain ⟨q,hi,hj⟩ := sepData i j w ((adjIff ..).1 hij)
  let L := score (dirs q) f
  have strict (n : Fin 14) (hn : below (dirs q) n w) : L n < L w :=
    BI.ltVal (scoreFits hf _ n) (scoreFits hf _ w) hn
  have h0 := congrArg (λ p : Plane => p 0) hh
  have h1 := congrArg (λ p : Plane => p 1) hh
  change a * (f.xx i / 2) + b * (f.xx j / 2) = f.xx w / 2 at h0
  change a * (f.yy i / 2) + b * (f.yy j / 2) = f.yy w / 2 at h1
  have he : a*L i+b*L j=L w := by
    dsimp [L,score]
    linear_combination (2*((dirs q).1:ℝ))*h0+(2*((dirs q).2:ℝ))*h1
  have hz : a*(L w-L i)+b*(L w-L j)=0 := by linear_combination (L w)*hab - he
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact hij.ne (hi.trans hj.symm)
  · rw [hi,sub_self,mul_zero,zero_add] at hz
    exact (mul_pos hb (sub_pos.mpr (strict j hj))).ne' hz
  · rw [hj,sub_self,mul_zero,add_zero] at hz
    exact (mul_pos ha (sub_pos.mpr (strict i hi))).ne' hz
  · exact (add_pos (mul_pos ha (sub_pos.mpr (strict i hi)))
      (mul_pos hb (sub_pos.mpr (strict j hj)))).ne' hz

def flip (p : Plane) : Plane := !₂[-p 0, p 1]
lemma flipTwice (p : Plane) : flip (flip p) = p := by
  ext i
  fin_cases i <;> simp [flip]
noncomputable def mirror : Plane ≃ᵢ Plane where
  toFun := flip
  invFun := flip
  left_inv := flipTwice
  right_inv := flipTwice
  isometry_toFun := Isometry.of_dist_eq (by
    intro p q
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two,flip])
def reversal : heawoodGraph ≃g heawoodGraph where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro i j
    rw [adjIff, adjIff]
    revert i j
    decide +kernel

lemma positionSym (f : FR) (i : Fin 14) : mirror (ptF f i) = ptF f (reversal i) := by
  change flip (ptF f i) = ptF f i.rev
  fin_cases i <;> ext n <;> fin_cases n <;> simp [flip,ptF,FR.xx,FR.yy] <;> ring



lemma negB {a : BI} {x : ℝ} (h : a.fits x) : (⟨-a.c,a.r⟩ : BI).fits (-x) := by
  unfold BI.fits at *
  push_cast
  rwa [show -x- -(a.c:ℝ) = -(x-a.c) by ring, abs_neg]

lemma realizedBoxes {x : ℝ} (hx : seed.fits x) : FitB (realF x) := by
  have hD := enc hx coeffD (169061 / 200000)
  have nD := negB hD
  have hS := enc hx coeffS (154253 / 200000)
  have nS := negB hS
  have hT := enc hx coeffT (249251 / 125000)
  have hU := enc hx coeffU (-13041 / 62500)
  have nU := negB hU
  have hV := enc hx coeffV (-1065519 / 1000000)
  have hR := enc hx coeffR (53961 / 1000000)
  have nR := negB hR
  have hJ := enc hx coeffJ (928489 / 1000000)
  have hW := enc hx coeffW (111959 / 62500)
  have nW := negB hW
  have hK := enc hx coeffK (19653 / 125000)
  intro i
  fin_cases i <;> constructor <;> first
    | exact hS
    | exact hD
    | exact hT
    | exact hU
    | exact hV
    | exact hR
    | exact hJ
    | exact hW
    | exact hK
    | exact BI.widen nU (by decide +kernel)
    | exact BI.widen nR (by decide +kernel)
    | exact BI.widen nS (by decide +kernel)
    | exact BI.widen nD (by decide +kernel)
    | exact BI.widen nW (by decide +kernel)
    | norm_num [bx,byy,FR.xx,FR.yy,BI.fits]

lemma coordsIn (x : ℝ) (i : Fin 14) (j : Fin 2) : ptF (realF x) i j ∈ ℚ⟮x⟯ := by
  have two : (2:ℝ) ∈ ℚ⟮x⟯ := natCast_mem _ 2
  fin_cases i <;> fin_cases j <;> refine div_mem ?_ two <;> repeat first
    | exact evIn x _
    | exact one_mem _
    | exact zero_mem _
    | apply neg_mem

end
end Heawood18

open Heawood18 OMA.S_mo_244604

theorem OMA.solution : type_of% @OMA.S_mo_244604.main := by
  obtain ⟨x,hbox,hroot⟩ := seedExists
  let f := realF x
  have hb : FitB f := realizedBoxes hbox
  let drawing : Drawing := ⟨⟨ptF f, injPt f hb⟩, λ {i j} e ↦
    (distEq f i j).2 (edgeLengths f (crc x hroot) i j ((adjIff i j).1 e))⟩
  refine ⟨drawing,18,by decide,?_,?_,?_,?_⟩
  · intro i j h w; exact noInterior f hb h w
  · intro i j h; exact noExtra f hb i j h
  · exact ⟨reversal,mirror,⟨0,by decide⟩,positionSym f⟩
  · intro i j; exact degreeOfMem hroot (coordsIn x i j)
