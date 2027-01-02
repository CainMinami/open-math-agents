import OMAReductions.R_mo_195198_R1

/-!
Finite propagation for the two-barrier Dirichlet tests, mo-195198.R1.H2.

The determinant argument is known from the desk discussion cited in
https://github.com/lefttosolve2/open-math-agents/pull/248510
(see also the 2026-12-12 note mentioning WalkH2Native on
https://lefttosolve.com/p/mo-195198/agent.txt).
Anchoring the moving window at the left edge leaves just b+1 determinant
rows. The bound here is (a+b+1)^(b+1). No asymmetric law is constructed.
-/

open Set Module

namespace WalkShift
noncomputable section

section Orbit

variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A first nonzero evaluation makes all translates up to that time independent. -/
lemma propagate (F : MultilinearMap ℝ (fun _ : I => E) ℝ)
    (r : ℕ → I → E) (A : I → Module.End ℝ E)
    (hr : ∀ n i, r (n+1) i = A i (r n i))
    (h : ∀ n < finrank ℝ E ^ Fintype.card I, F (r n) = 0) (k : ℕ) : F (r k) = 0 := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra hk
    let G (i : Fin (k+1)) := F.compLinearMap (fun j => A j ^ i.val)
    have step (n m : ℕ) (j : I) : (A j ^ m) (r n j) = r (n+m) j := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ', Module.End.mul_apply, hm, ← hr, ← Nat.add_assoc]
    have eval (i : Fin (k+1)) (n : ℕ) : G i (r n) = F (r (n+i.val)) := by
      simp only [G, MultilinearMap.compLinearMap_apply, step]
    have ind : LinearIndependent ℝ G := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      by_contra hl
      let S := Finset.univ.filter (fun i => c i ≠ 0)
      have hS : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
      let i := S.max' hS
      have hi := (Finset.mem_filter.mp (show i ∈ S from S.max'_mem hS)).2
      have eq := congrArg (fun f : MultilinearMap ℝ (fun _ : I => E) ℝ =>
        f (r (k-i.val))) hc
      simp only [sum_apply, smul_apply, eval,
        smul_eq_mul, zero_apply] at eq
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_,
        Nat.sub_add_cancel (by omega : i.val ≤ k)] at eq
      · exact mul_ne_zero hi hk eq
      intro j hj hji
      by_cases hz : c j = 0
      · rw [hz, zero_mul]
      have hj' : j < i := lt_of_le_of_ne
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, hz⟩)) hji
      rw [ih _ (by omega), mul_zero]
    let e := Module.finBasis ℝ E
    let L : MultilinearMap ℝ (fun _ : I => E) ℝ →ₗ[ℝ] ((I → Fin (finrank ℝ E)) → ℝ) :=
      { toFun := fun f v => f (fun i => e (v i))
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective L := by
      intro f g hfg
      exact Module.Basis.ext_multilinear (fun _ => e) (fun v => congrFun hfg v)
    have bound := (ind.map' L (LinearMap.ker_eq_bot.mpr inj)).fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] at bound
    exact hk (h k bound)

variable [DecidableEq I]

/-- Singularity persists when each row evolves by its own fixed linear update. -/
lemma singular (B : (I → ℝ) →ₗ[ℝ] E) (r : ℕ → I → Dual ℝ E) (A : I → Module.End ℝ E)
    (hr : ∀ n i x, r (n+1) i x = r n i (A i x))
    (h : ∀ n < finrank ℝ E ^ Fintype.card I, ∃ v ≠ 0, ∀ i, r n i (B v) = 0)
    (k : ℕ) : ∃ v ≠ 0, ∀ i, r k i (B v) = 0 := by
  let L : Dual ℝ E →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun f j => f (B (Pi.single j 1))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F := (Matrix.detRowAlternating (n := I) (R := ℝ)).toMultilinearMap.compLinearMap
    (fun _ => L)
  have iff (m : ℕ) : F (r m) = 0 ↔ ∃ v ≠ 0, ∀ i, r m i (B v) = 0 := by
    let C : Module.End ℝ (I → ℝ) := LinearMap.pi fun i => (r m i).comp B
    change (LinearMap.toMatrix' C).det = 0 ↔ _
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    simp only [LinearMap.toMatrix'_mulVec, funext_iff, C, LinearMap.pi_apply,
      LinearMap.comp_apply, Pi.zero_apply]
  apply (iff k).mp
  refine propagate F r (fun i => (A i).dualMap) (fun n i => LinearMap.ext (hr n i)) ?_ k
  intro n hn
  rw [show finrank ℝ (Dual ℝ E) = finrank ℝ E from Module.finrank_linearMap_self ℝ ℝ E] at hn
  exact (iff n).mpr (h n hn)

end Orbit

abbrev Window (a b : ℕ) := (Fin (a+b) → ℝ) × ℝ
variable {a b : ℕ} {p : PMF ℤ}

def atPos (i : ℕ) : Dual ℝ (Window a b) :=
  if hi : i < a+b then (LinearMap.proj (⟨i, hi⟩ : Fin (a+b))).comp
    (LinearMap.fst ℝ _ _) else 0

lemma atPos_eq (w : Window a b) {i : ℕ} (hi : i < a+b) :
    atPos i w = w.1 ⟨i, hi⟩ := by rw [atPos, dif_pos hi]; rfl

def jumps (a b : ℕ) := Finset.Icc (-(a : ℤ)) (b : ℤ)

/-- Solve the averaging equation for the one new entry. -/
def append (p : PMF ℤ) : Dual ℝ (Window a b) :=
  (p b).toReal⁻¹ • (atPos a - ∑ j ∈ (jumps a b).erase (b : ℤ),
    (p j).toReal • atPos ((a : ℤ) + j).toNat)

def shift (p : PMF ℤ) : Module.End ℝ (Window a b) :=
  (LinearMap.pi fun i : Fin (a+b) =>
    if i.val + 1 < a+b then atPos (i.val+1) else append p).prod (LinearMap.snd ℝ _ _)

lemma shift_at (w : Window a b) {i : ℕ} (hi : i < a+b) :
    atPos i (shift p w) =
      if i+1 < a+b then atPos (i+1) w else append p w := by
  rw [atPos_eq _ hi]
  change (if i+1 < a+b then atPos (i+1) else append p) w = _
  split <;> rfl

def Fits (w : Window a b) (f : ℤ → ℝ) (x : ℤ) : Prop :=
  ∀ i : ℕ, i < a+b → atPos i w = f (x - a + i)

lemma average_iff (hb : 0 < b) (hp : p b ≠ 0) {w : Window a b}
    {f : ℤ → ℝ} {x : ℤ} (hw : Fits w f x) :
    f x = ∑ j ∈ jumps a b, (p j).toReal * f (x + j) ↔ append p w = f (x + b) := by
  have hj : (b : ℤ) ∈ jumps a b := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hn := (ENNReal.toReal_pos hp (p.apply_ne_top b)).ne'
  have mid : atPos a w = f x := by simpa using hw a (by omega)
  have hs : (∑ j ∈ (jumps a b).erase (b : ℤ),
      (p j).toReal • (atPos ((a : ℤ)+j).toNat : Dual ℝ (Window a b))) w =
      ∑ j ∈ (jumps a b).erase (b : ℤ), (p j).toReal * f (x+j) := by
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j hj' => ?_
    obtain ⟨hne, hjm⟩ := Finset.mem_erase.mp hj'
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hjm
    rw [LinearMap.smul_apply, smul_eq_mul, hw _ (by omega),
      show x - a + (((a : ℤ)+j).toNat : ℤ) = x+j by omega]
  rw [← Finset.add_sum_erase _ _ hj, append, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.sub_apply, mid, hs, inv_mul_eq_iff_eq_mul₀ hn]
  exact sub_eq_iff_eq_add.symm

lemma advance {w : Window a b} {f : ℤ → ℝ} {x : ℤ} (hw : Fits w f x)
    (he : append p w = f (x+b)) : Fits (shift p w) f (x+1) := by
  intro i hi
  rw [shift_at _ hi]
  split
  · rw [hw _ (by omega)]; congr 1; omega
  · rw [he]; congr 1; omega

/-- Read a trajectory by following the first position of the window. -/
def path (p : PMF ℤ) (w : Window a b) (k : ℕ) (z : ℤ) : ℝ :=
  atPos 0 ((shift p ^ (z + k + a).toNat) w)

lemma fits_path (w : Window a b) (k m : ℕ) :
    Fits ((shift p ^ m) w) (path p w k) ((m : ℤ)-k) := by
  intro i hi
  unfold path
  rw [show ((m : ℤ) - k - a + i + k + a).toNat = m+i by omega]
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [show m + i.succ = (m+1)+i by omega, ← ih (m+1) (by omega),
      pow_succ', Module.End.mul_apply, shift_at _ (by omega), if_pos hi]

lemma path_avg (hb : 0 < b) (hp : p b ≠ 0) (w : Window a b) (k m : ℕ) :
    path p w k ((m : ℤ)-k) =
      ∑ j ∈ jumps a b, (p j).toReal * path p w k ((m : ℤ)-k+j) := by
  apply (average_iff hb hp (fits_path w k m)).mpr
  have ht := fits_path (p := p) w k (m+1) (a+b-1) (by omega)
  rw [pow_succ', Module.End.mul_apply, shift_at _ (by omega), if_neg (by omega)] at ht
  rw [ht]; congr 1; omega

abbrev Index (b : ℕ) := Option (Fin b)

def initial (a b : ℕ) : (Index b → ℝ) →ₗ[ℝ] Window a b :=
  (LinearMap.pi fun i : Fin (a+b) =>
    if h : i.val < a then -(LinearMap.proj none : Dual ℝ (Index b → ℝ))
    else LinearMap.proj (some (⟨i.val-a, by omega⟩ : Fin b))).prod (LinearMap.proj none)

lemma initial_left (v : Index b → ℝ) {i : ℕ} (hi : i < a) :
    atPos i (initial a b v) = -v none := by
  rw [atPos_eq _ (by omega)]
  simp [initial, hi]

lemma initial_right (v : Index b → ℝ) (i : Fin b) :
    atPos (a+i.val) (initial a b v) = v (some i) := by
  rw [atPos_eq _ (by omega)]
  simp [initial]

/-- With radius k+1 the averaging centers run from −k to k. The origin
is k shifts from the first center. After all 2k+1 shifts the final b
positions are exactly the right boundary strip. -/
def row (p : PMF ℤ) (k : ℕ) : Index b → Dual ℝ (Window a b)
  | none => (atPos a).comp (shift p ^ k)
  | some j => (atPos (a+j.val)).comp (shift p ^ (2*k+1)) - LinearMap.snd ℝ _ _

def update (p : PMF ℤ) : Index b → Module.End ℝ (Window a b)
  | none => shift p
  | some _ => shift p ^ 2

lemma row_step (k : ℕ) (i : Index b) (w : Window a b) :
    row p (k+1) i w = row p k i (update p i w) := by
  cases i with
  | none => simp only [row, update, pow_succ, LinearMap.comp_apply, Module.End.mul_apply]
  | some j =>
    simp only [row, update, LinearMap.sub_apply, LinearMap.comp_apply,
      show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, Module.End.mul_apply]
    rfl

def Test (p : PMF ℤ) (a b n : ℕ) : Prop :=
  ∃ f : ℤ → ℝ, f 0 = 0 ∧
    (∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), f x = -1) ∧
    (∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), f x = 1) ∧
    ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
      f x = ∑ j ∈ jumps a b, (p j).toReal * f (x + j)

lemma to_kernel (hb : 0 < b) (hp : p b ≠ 0) (k : ℕ) (h : Test p a b (k+1)) :
    ∃ v ≠ 0, ∀ i, row p k i (initial a b v) = 0 := by
  obtain ⟨f, hz, hl, hr, ha⟩ := h
  let v : Index b → ℝ := fun i => match i with
    | none => 1
    | some j => f (-(k : ℤ)+j.val)
  have fits (m : ℕ) (hm : m ≤ 2*k+1) :
      Fits ((shift p ^ m) (initial a b v)) f ((m : ℤ)-k) := by
    induction m with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      intro i hi
      by_cases hia : i < a
      · rw [initial_left v hia, hl _ ⟨by omega, by omega⟩]
      let j : Fin b := ⟨i-a, by omega⟩
      rw [show i = a + j.val from by dsimp [j]; omega, initial_right]
      change f (-(k : ℤ)+j.val) = _
      congr 1; omega
    | succ m ih =>
      have hw := ih (by omega)
      rw [pow_succ', Module.End.mul_apply, show (↑(m+1 : ℕ) : ℤ)-k = m-k+1 by omega]
      exact advance hw ((average_iff hb hp hw).mp (ha _ ⟨by omega, by omega⟩))
  refine ⟨v, fun he => one_ne_zero (α := ℝ) (congrFun he none), ?_⟩
  rintro (_ | j)
  · change atPos a ((shift p ^ k) (initial a b v)) = 0
    rw [fits k (by omega) _ (by omega), show (k : ℤ)-k-a+a = 0 by omega, hz]
  · change atPos (a+j.val) ((shift p ^ (2*k+1)) (initial a b v)) - 1 = 0
    rw [fits (2*k+1) le_rfl _ (by omega), hr _ ⟨by omega, by omega⟩, sub_self]

-- Source: https://lefttosolve.com/p/mo-195198.R1.H1 (our companion proof,
-- proofs/mo-195198.R1.H1.lean, off_support and zero_of_boundary).
lemma off_support {p : PMF ℤ} {a b : ℕ} (hp : p.support ⊆ Icc (-(a : ℤ)) b)
    {j : ℤ} (hj : j ∉ Finset.Icc (-(a : ℤ)) b) : p j = 0 := by
  by_contra h
  exact hj (Finset.mem_Icc.mpr (hp ((p.mem_support_iff j).mpr h)))

/-- On the interval extended by all possible overshoots, a harmonic function
with zero boundary values vanishes. The rightmost absolute maximizer must
lie on the boundary or fail the averaging equation. -/
lemma zero_of_boundary {p : PMF ℤ} {a b n : ℕ} (hb : 0 < b)
    (hp : p.support ⊆ Icc (-(a : ℤ)) b) (hp' : p b ≠ 0) (f : ℤ → ℝ)
    (hl : ∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), f x = 0)
    (hr : ∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), f x = 0)
    (ha : ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
      f x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * f (x + j)) :
    ∀ z ∈ Icc (1 - (n : ℤ) - a) ((n : ℤ) + b - 1), f z = 0 := by
  intro z hz
  by_contra hne
  let D := Finset.Icc (1 - (n : ℤ) - a) ((n : ℤ) + b - 1)
  let J := Finset.Icc (-(a : ℤ)) (b : ℤ)
  have hzD : z ∈ D := Finset.mem_Icc.mpr hz
  obtain ⟨y, hy, hmax⟩ := D.exists_max_image (fun x => |f x|) ⟨z, hzD⟩
  let M := D.filter (fun x => |f x| = |f y|)
  have hM : M.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  let x := M.max' hM
  obtain ⟨hx, hxy⟩ := Finset.mem_filter.mp (show x ∈ M from M.max'_mem hM)
  have hpos : 0 < |f x| := hxy.symm ▸ (abs_pos.mpr hne).trans_le (hmax z hzD)
  obtain ⟨hxl, hxr⟩ := Finset.mem_Icc.mp hx
  have hi : x ∈ Ioo (-(n : ℤ)) (n : ℤ) := by
    constructor
    · by_contra! h
      simp [hl x ⟨hxl, h⟩] at hpos
    · by_contra! h
      simp [hr x ⟨h, hxr⟩] at hpos
  have hmem (j : ℤ) (hj : j ∈ J) : x + j ∈ D := by
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle (j : ℤ) (hj : j ∈ J) : |f (x + j)| ≤ |f x| :=
    (hmax _ (hmem j hj)).trans_eq hxy.symm
  have hbJ : (b : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hlt : |f (x + b)| < |f x| := by
    refine lt_of_le_of_ne (hle b hbJ) fun heq => ?_
    have hmb : x + b ∈ M := Finset.mem_filter.mpr ⟨hmem b hbJ, heq.trans hxy⟩
    have : x + b ≤ x := Finset.le_max' M _ hmb
    omega
  have hmass : ∑ j ∈ J, (p j).toReal = 1 := by
    have hsum : ∑ j ∈ J, p j = 1 :=
      (tsum_eq_sum (f := p) (fun j hj => off_support hp hj)).symm.trans p.tsum_coe
    rw [← ENNReal.toReal_sum (fun j _ => p.apply_ne_top j), hsum, ENNReal.toReal_one]
  apply lt_irrefl |f x|
  calc
    |f x| = |∑ j ∈ J, (p j).toReal * f (x + j)| := congrArg abs (ha x hi)
    _ ≤ ∑ j ∈ J, |(p j).toReal * f (x + j)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ j ∈ J, (p j).toReal * |f x| := by
      simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact Finset.sum_lt_sum
        (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) ENNReal.toReal_nonneg)
        ⟨b, hbJ, mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos hp' (p.apply_ne_top b))⟩
    _ = |f x| := by rw [← Finset.sum_mul, hmass, one_mul]

/-- With scale zero the maximum principle kills the whole initial window. -/
lemma of_kernel (hb : 0 < b) (hs : p.support ⊆ Icc (-(a : ℤ)) b) (hp : p b ≠ 0)
    (k : ℕ) (v : Index b → ℝ) (hv : v ≠ 0)
    (he : ∀ i, row p k i (initial a b v) = 0) : Test p a b (k+1) := by
  let w := initial a b v
  let f := path p w k
  let n := k + 1
  have hf (m : ℕ) : Fits ((shift p ^ m) w) f ((m : ℤ)-k) := fits_path w k m
  have start := hf 0
  rw [pow_zero, Module.End.one_apply] at start
  have h0 : f 0 = 0 := by
    have h : atPos a ((shift p ^ k) w) = 0 := he none
    rwa [hf k _ (by omega), show (k : ℤ)-k-a+a = 0 by omega] at h
  have left (x : ℤ) (hx : x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ))) : f x = -v none := by
    obtain ⟨hl, hu⟩ := hx
    let i := (x+k+a).toNat
    have hi : i < a := by dsimp [n] at hl hu; dsimp [i]; omega
    have hi' : (↑(0 : ℕ) : ℤ)-k-a+i = x := by dsimp [n] at hl hu; dsimp [i]; omega
    have eq := start i (by omega)
    rw [hi'] at eq
    exact eq.symm.trans (initial_left v hi)
  have right (x : ℤ) (hx : x ∈ Icc (n : ℤ) ((n : ℤ)+b-1)) : f x = v none := by
    obtain ⟨hl, hu⟩ := hx
    let j : Fin b := ⟨(x-n).toNat, by omega⟩
    have h : atPos (a+j.val) ((shift p ^ (2*k+1)) w) - v none = 0 := he (some j)
    rw [hf (2*k+1) _ (by omega), sub_eq_zero] at h
    have hj : (↑(2*k+1 : ℕ) : ℤ)-k-a+(↑(a+j.val : ℕ) : ℤ) = x := by
      dsimp [n] at hl hu; dsimp [j, n]; omega
    rwa [hj] at h
  have avg (x : ℤ) (hx : x ∈ Ioo (-(n : ℤ)) n) :
      f x = ∑ j ∈ jumps a b, (p j).toReal * f (x+j) := by
    have hx' := hx.1
    have eq := path_avg hb hp w k (x+k).toNat
    rw [show ((x+k).toNat : ℤ)-k = x by dsimp [n] at hx'; omega] at eq
    exact eq
  have hne : v none ≠ 0 := by
    intro ht
    have zero := zero_of_boundary (a := a) (n := n) hb hs hp f
      (fun x hx => by rw [left x hx, ht, neg_zero]) (fun x hx => by rw [right x hx, ht]) avg
    apply hv
    funext i
    cases i with
    | none => exact ht
    | some j =>
      have eq := start (a+j.val) (by omega)
      change v (some j) = 0
      rw [← initial_right (a := a) v j, eq]
      apply zero
      dsimp only [n]
      constructor <;> omega
  refine ⟨fun x => f x / v none, by simp only [h0, zero_div], ?_, ?_, ?_⟩
  · intro x hx
    simp only [left x hx, neg_div, div_self hne]
  · intro x hx
    simp only [right x hx, div_self hne]
  · intro x hx
    dsimp only
    rw [avg x hx, Finset.sum_div]
    simp only [mul_div_assoc]

/-- The left strip is built into the initial condition. Only the middle
and the right strip contribute rows, regardless of the left jump range. -/
theorem finite_tests (hb : 0 < b) (hs : p.support ⊆ Icc (-(a : ℤ)) b) (hp : p b ≠ 0)
    (h : ∀ n, 0 < n → n ≤ (a+b+1) ^ (b+1) → Test p a b n) :
    ∀ n, 0 < n → Test p a b n := by
  intro n hn
  have tests (m : ℕ) (hm : m < finrank ℝ (Window a b) ^ Fintype.card (Index b)) :
      ∃ v ≠ 0, ∀ i, row p m i (initial a b v) = 0 := by
    simp only [Window, Index, finrank_prod, finrank_pi, Fintype.card_fin,
      finrank_self, Fintype.card_option] at hm
    exact to_kernel hb hp m (h (m+1) (by omega) hm)
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨v, hv, he⟩ := singular (initial a b) (row p) (update p) row_step tests k
    exact of_kernel hb hs hp k v hv he

end
end WalkShift

open WalkShift in
theorem OMA.solution : OMA.R_mo_195198_R1.H2 := by
  intro p a b ha hb hs _ hp _ h
  apply finite_tests hb hs hp
  intro n hn hle
  exact h n hn (hle.trans (Nat.pow_le_pow_right (by omega) (by omega)))
