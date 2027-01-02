import OMAStatements.S_arxiv_2410_07261_c2

/-!
# The mean resistance does not tend to 5/4

Mehdi Nikopour Deilami and Bohdan Zhelyabovskyy, arXiv:2410.07261.
Every eventual lower bound on the means is at most 249951/200000.

The proof uses finite sums. Flatten the series classes into multisets, and
mark one component. At a weight z for which the total mass of all nonempty
multisets is just below one, the total size-weighted mass can be arbitrarily
large. The normalized first moments are bounded by monotone iteration.
We use both orientations of rounding, exchanging them under reciprocation.
The tails outside the grid are estimated by removing a component.

The last section supplies compressed intermediate values for a finite
integer calculation. Every transition and the final inequalities are checked
by the kernel. No floating point calculations or external tables are required.
-/

namespace CircuitMean

open OMA.S_arxiv_2410_07261_c2

open Filter Topology Function Finset

section
variable {u : Bool} {p q : ℕ} {F G : Law} {f : ℝ → ℝ} {t : Table}

lemma whenTrue {c : Prop} [Decidable c] (hc : c) {α : Sort _} {a b : α} :
    (if c then a else b) = a := by simp [hc]

lemma whenFalse {c : Prop} [Decidable c] (hc : ¬c) {α : Sort _} {a b : α} :
    (if c then a else b) = b := by simp [hc]

end

section
variable {α β : Type} {B w : ℕ} {s : Finset α} {a k : α → ℕ}

/- Integer polynomials with nonnegative coefficients. The exponents need not be distinct. -/
def pack (B : ℕ) (s : Finset α) (a k : α → ℕ) : ℕ := ∑ i ∈ s, a i * B ^ k i

def dig (B x j : ℕ) := x / B ^ j % B

lemma pack_lt {n : ℕ} (h : ∑ i ∈ s, a i < B)
    (hk : ∀ i ∈ s, k i < n) : pack B s a k < B ^ n := by
  have hb : 0 < B := by omega
  cases n
  · have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (hk i hi)
    simp [pack, hs]
  rename_i n
  refine lt_of_le_of_lt (b := (∑ i ∈ s, a i) * B ^ n) ?_ ?_
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (hk i hi)))
  · rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right h (pow_pos hb _)

lemma pack_split (n : ℕ) :
    pack B s a k = pack B {i ∈ s | k i < n} a k +
      B ^ n * pack B {i ∈ s | n ≤ k i} a (fun i => k i - n) := by
  unfold pack
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => k i < n)]
  simp only [not_lt, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hi).2]

lemma submass {u : Finset α} (h : ∑ i ∈ s, a i < B) (hu : u ⊆ s) :
    ∑ i ∈ u, a i < B := by
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hu) h

lemma pack_parts (n : ℕ) (h : ∑ i ∈ s, a i < B) :
    pack B s a k % B ^ n = pack B {i ∈ s | k i < n} a k ∧
    pack B s a k / B ^ n = pack B {i ∈ s | n ≤ k i} a (fun i => k i - n) := by
  have hb : 0 < B := by omega
  have hl : pack B {i ∈ s | k i < n} a k < B ^ n :=
    pack_lt (submass h (filter_subset _ _)) (fun i hi => (mem_filter.mp hi).2)
  rw [pack_split n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.div_eq_of_lt hl, zero_add]
  exact ⟨rfl, rfl⟩

lemma dig_pack (h : ∑ i ∈ s, a i < B) (n : ℕ) :
    dig B (pack B s a k) n = ∑ i ∈ s with k i = n, a i := by
  rw [dig, (pack_parts n h).2]
  have r := (pack_parts (k := fun i => k i - n) 1
    (submass h (filter_subset (fun i => n ≤ k i) s))).1
  rw [pow_one] at r
  rw [r, pack, filter_filter]
  refine Finset.sum_congr ?_ ?_
  · ext i
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  · intro i hi
    simp [(mem_filter.mp hi).2]

lemma dig_bit (w x i j : ℕ) (hj : j < w) :
    (dig (2^w) x i).testBit j = x.testBit (w*i+j) := by
  rw [dig, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm j]
  simp [hj]

lemma dig_ext {x y : ℕ} (hw : 0 < w)
    (e : ∀ i, dig (2^w) x i = dig (2^w) y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun t : ℕ => t.testBit (i%w)) (e (i/w))
    
  rwa [dig_bit _ _ _ _ (Nat.mod_lt i hw), dig_bit _ _ _ _ (Nat.mod_lt i hw),
    add_comm, Nat.mod_add_div] at h

lemma dig_and (w x y i : ℕ) :
    dig (2 ^ w) (x &&& y) i = dig (2 ^ w) x i &&& dig (2 ^ w) y i := by
  simp only [dig, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

lemma dig_drop (x i d : ℕ) (hd : d ≤ w) :
    dig (2^w) (x >>> d) i &&& (2^(w-d)-1) = dig (2^w) x i / 2^d := by
  rw [Nat.and_two_pow_sub_one_eq_mod, dig, dig, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le w d))]
  rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ d), ← Nat.div_div_eq_div_mul]
  have e : 2 ^ d * 2 ^ (w-d) = (2:ℕ)^w := by rw [← pow_add, Nat.add_sub_of_le hd]
  rw [← Nat.mod_mul_right_div_self, e]

def geo (w n : ℕ) : ℕ := ((1 <<< (w*n))-1)/((1 <<< w)-1)

lemma geo_eq {n : ℕ} (hw : 0 < w) : geo w n = ∑ i ∈ range n, (2^w)^i := by
  rw [Nat.geomSum_eq (Nat.le_self_pow (by omega) 2)]
  simp [geo, Nat.shiftLeft_eq, pow_mul]

lemma dig_range {n : ℕ} {v : ℕ → ℕ} (h : ∑ i ∈ range n, v i < B) (j : ℕ) :
    dig B (pack B (range n) v id) j = if j < n then v j else 0 := by
  rw [dig_pack h]
  by_cases hh : j < n <;> simp [hh]

def scaleBlock (w n d x : ℕ) := (x >>> d) &&& (geo w n * (2^(w-d)-1))

lemma dig_scale {n d x : ℕ} (hw : 0 < w) (hd : d ≤ w)
    (h : n * (2^(w-d)-1) < 2 ^ w) (i : ℕ) :
    dig (2^w) (scaleBlock w n d x) i =
      if i < n then dig (2^w) x i / 2^d else 0 := by
  have hg : geo w n * (2^(w-d)-1) =
      pack (2 ^ w) (range n) (fun _ => 2^(w-d)-1) id := by
    rw [geo_eq hw, mul_comm, Finset.mul_sum]
    rfl
  have hh : ∑ _i ∈ range n, ((2:ℕ)^(w-d)-1) < 2^w := by simpa using h
  rw [scaleBlock, hg, dig_and, dig_range hh]
  split
  · exact dig_drop _ _ _ hd
  · simp

lemma group_sum {M : Type} [AddCommMonoid M] (v : α → M) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ s with k i = j, v i = ∑ i ∈ s with k i < n, v i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma pack_scale {n d : ℕ} (hw : 0 < w) (hd : d ≤ w)
    (h : n * (2^(w-d)-1) < 2 ^ w) (ha : ∑ i ∈ s, a i < 2 ^ w) :
    scaleBlock w n d (pack (2^w) s a k) =
    pack (2^w) (range n) (fun j => (∑ i ∈ s with k i = j, a i) / 2 ^ d) id := by
  have hs : ∑ j ∈ range n, ((∑ i ∈ s with k i = j, a i) / 2 ^ d) < 2 ^ w := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun j hj => Nat.div_le_self _ _)) ?_
    rw [group_sum]
    exact submass ha (filter_subset _ _)
  apply dig_ext hw
  intro i
  rw [dig_scale hw hd h, dig_pack ha, dig_range hs]

lemma pack_residue (hb : 1 < B) (m : ℕ) :
    B^m ≡ 1 + (B-1) * m [MOD (B-1)^2] := by
  induction m
  · simp [Nat.ModEq]
  rename_i m ih
  rw [pow_succ]
  refine (ih.mul_right B).trans ?_
  have hx : B = 1 + (B-1) := by omega
  have e : (1 + (B-1) * m) * B = (1 + (B-1)*(m+1)) + (B-1)^2*m := by
    conv => lhs; rhs; rw [hx]
    ring
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

lemma pack_times {t : Finset β} {b l : β → ℕ} (q : ℕ) :
    pack B s a k * pack B t b l * q = pack B (s ×ˢ t)
      (fun p => a p.1 * b p.2 * q) (fun p => k p.1 + l p.2) := by
  rw [pack, pack, pack, Finset.sum_product]
  simp only [Finset.sum_mul, Finset.mul_sum, pow_add]
  
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  ring

lemma pack_moments (hb : 1 < B) :
    pack B s a k ≡ (∑ i ∈ s, a i) + (B-1) * ∑ i ∈ s, a i * k i [MOD (B-1)^2] := by
  rw [pack, Finset.mul_sum, ← Finset.sum_add_distrib]
  classical
  induction s using Finset.induction_on
  · simp [Nat.ModEq]
  rename_i i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  refine Nat.ModEq.add ?_ ih
  have r := (pack_residue hb (k i)).mul_left (a i)
  rwa [mul_add, mul_one, mul_left_comm (a i) (B-1)] at r

lemma pack_weight (h : ∑ i ∈ s, a i < B-1) :
    pack B s a k % (B-1) = ∑ i ∈ s, a i := by
  have hx := (pack_moments (s := s) (a := a) (k := k) (B := B) (by omega)).of_dvd
    (dvd_pow_self (B-1) (by decide))
  rw [Nat.ModEq] at hx
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

lemma pack_first (h : ∑ i ∈ s, a i < B-1) (hk : ∑ i ∈ s, a i * k i < B-1) :
    pack B s a k / (B-1) % (B-1) = ∑ i ∈ s, a i * k i := by
  have hp : 0 < B-1 := by omega
  have hx := pack_moments (s := s) (a := a) (k := k) (B := B) (by omega)
  rw [Nat.ModEq, sq] at hx
  rw [← Nat.mod_mul_right_div_self, hx, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt hk]

def remap (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, a, x =>
    if x=0 then 0 else
    let k := 1 <<< d
    if f a = f (a+2*k-1) then x % ((1 <<< w)-1) else
    let l := remap f w d a (x % (1 <<< (k*w)))
    let r := remap f w d (a+k) (x >>> (k*w))
    (l <<< ((f (a+k-1)-f (a+2*k-1))*w)) + r

lemma pack_eq_zero (hb : 0 < B) (h : pack B s a k = 0) (v : α → ℕ) :
    pack B s a v = 0 := by
  rw [pack, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  refine Finset.sum_eq_zero fun i hi => ?_
  have e := (mul_eq_zero.mp (h i hi)).resolve_right (pow_pos hb _).ne'
  rw [e, zero_mul]

lemma pack_remap_step (f : ℕ → ℕ) (p n l r : ℕ)
    (hf : Antitone f)
    (hl : l * B ^ f (p+n-1) =
      pack B {i ∈ s | k i < n} a (fun i => f (p+k i)))
    (hr : r * B ^ f (p+2*n-1) =
      pack B {i ∈ s | n ≤ k i} a (fun i => f (p+n+(k i-n)))) :
    (l * B ^ (f (p+n-1)-f (p+2*n-1)) + r) * B ^ f (p+2*n-1) =
    pack B s a (fun i => f (p+k i)) := by
  have he : f (p+2*n-1) ≤ f (p+n-1) := hf (by omega)
  rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel he, hl, hr]
  conv => rhs; rw [pack, ← Finset.sum_filter_add_sum_filter_not _ (fun i => k i < n)]
  simp only [pack, not_lt]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [add_assoc, Nat.add_sub_of_le (mem_filter.mp hi).2]

lemma pack_remap (f : ℕ → ℕ) (hf : Antitone f) (p d : ℕ)
    (h : ∑ i ∈ s, a i < 2^w-1) (hk : ∀ i ∈ s, k i < 2^d) :
    remap f w d p (pack (2^w) s a k) * (2^w) ^ f (p+2^d-1) =
      pack (2^w) s a (fun i => f (p+k i)) := by
  induction d generalizing p s k
  · rw [remap]
    have hk' : ∀ i ∈ s, k i = 0 := fun i hi => by simpa using hk i hi
    simp only [pack, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hk' i hi]
  rename_i d ih
  rw [remap]
  split
  · rename_i he
    rw [zero_mul, pack_eq_zero (by positivity) he]
  simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, pow_succ'] at hk ⊢
  split
  · rename_i e
    rw [pack_weight h, Finset.sum_mul, pack]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h₁ := hf (Nat.le_add_right p (k i))
    have h₂ := hf (show p+k i ≤ p+2*2^d-1 from by have := hk i hi; omega)
    rw [show f (p+k i) = f (p+2*2^d-1) by omega]
  have hh : ∑ i ∈ s, a i < 2^w := by omega
  rw [mul_comm _ w, pow_mul, mul_comm _ w, pow_mul, (pack_parts (2^d) hh).1,
    (pack_parts (2^d) hh).2]
  refine pack_remap_step f p (2^d) _ _ hf ?_ ?_
  · exact ih p (submass h (filter_subset _ _)) (fun i hi => (mem_filter.mp hi).2)
  · rw [show p + 2 * 2^d - 1 = p + 2^d + 2^d - 1 by omega]
    apply ih _ (submass h (filter_subset _ _))
    intro i hi
    have := hk i (mem_filter.mp hi).1
    omega

/- The lattice spacing is 1/2100. Its last point is 14. -/
/-! ## Order bounds for weighted point masses -/

def grid : ℕ := 2100
def last : ℕ := 29400
def den : ℕ := 1 <<< 42
def base : ℕ := 2 ^ 130
def one : ℝ → ℝ := fun _ => 1
noncomputable def posn (i : ℕ) : ℝ := (i : ℝ) / grid
abbrev Law := (ℝ → ℝ) → ℝ

structure Test (u : Bool) (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  inc : u = false → Monotone f
  dec : u = true → Antitone f

def Positive (F : Law) : Prop :=
  (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ F f) ∧
  (∀ f g : ℝ → ℝ, (∀ x, f x ≤ g x) → F f ≤ F g)

structure Table where
  I : Type
  s : Finset I
  a : I → ℕ
  k : I → ℕ
  b : ∀ i ∈ s, k i ≤ last

def Table.code (t : Table) := pack base t.s t.a t.k
def Table.wt (t : Table) := ∑ i ∈ t.s, t.a i
noncomputable def Table.eval (t : Table) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ t.s, (t.a i : ℝ) / den * f (posn (t.k i))

def Fits (u : Bool) (p : ℕ) (F : Law) : Prop :=
  ∃ t : Table, p = t.code ∧ ∀ f, Test u f → t.eval f ≤ F f

end

section
variable {u : Bool} {p q : ℕ} {F G : Law} {f : ℝ → ℝ} {t : Table}

lemma den_pos : 0 < (den : ℝ) := Nat.cast_pos.mpr (by decide)

lemma grid_pos : 0 < (grid : ℝ) := Nat.cast_pos.mpr (by decide)

lemma test_one (u : Bool) : Test u one :=
  ⟨fun _ => zero_le_one, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

lemma Test.addLeft (h : Test u f) (x : ℝ) : Test u (fun y => f (x+y)) :=
  ⟨fun _ => h.pos _, fun e _ _ hxy => h.inc e (add_le_add_right hxy _),
    fun e _ _ hxy => h.dec e (add_le_add_right hxy _)⟩

lemma Test.integrate (h : Test u f) (hg : Positive G) :
    Test u (fun x => G (fun y => f (x+y))) := by
  refine ⟨fun x => hg.1 _ (fun y => h.pos _), ?_, ?_⟩
  · exact fun e _ _ hxy => hg.2 _ _ (fun _ => h.inc e (add_le_add_left hxy _))
  · exact fun e _ _ hxy => hg.2 _ _ (fun _ => h.dec e (add_le_add_left hxy _))

lemma Table.eval_one (t : Table) : t.eval one = (t.wt : ℝ) / den := by
  simp [Table.eval, one, Table.wt, div_eq_mul_inv, Finset.sum_mul]

lemma Table.small (h : ∀ f, Test u f → t.eval f ≤ F f) (hb : F one ≤ 3) :
    t.wt ≤ 3 * den := by
  have he := le_trans (h _ (test_one u)) hb
  rw [Table.eval_one, div_le_iff₀ den_pos] at he
  exact_mod_cast he

lemma Fits.weaken (h : Fits u p F) (he : ∀ f, Test u f → F f ≤ G f) :
    Fits u p G := by
  obtain ⟨t, ht, hv⟩ := h
  exact ⟨t, ht, fun f hf => (hv f hf).trans (he f hf)⟩

lemma Fits.add (h : Fits u p F) (g : Fits u q G) :
    Fits u (p+q) (fun f => F f + G f) := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨r, rfl, hr⟩ := g
  have hh : ∀ i ∈ t.s.disjSum r.s, Sum.elim t.k r.k i ≤ last := by
    intro i hi
    cases i
    · exact t.b _ (inl_mem_disjSum.mp hi)
    · exact r.b _ (inr_mem_disjSum.mp hi)
  let t' : Table := ⟨t.I ⊕ r.I, t.s.disjSum r.s, Sum.elim t.a r.a, Sum.elim t.k r.k, hh⟩
  refine ⟨t', ?_, ?_⟩
  · simp [Table.code, pack, t', sum_disjSum]
  · intro f hf
    simpa [Table.eval, t', sum_disjSum] using add_le_add (ht f hf) (hr f hf)

def atom (i a : ℕ) := a <<< (i*130)

lemma fit_atom {i a : ℕ} (hi : i ≤ last) (u : Bool) :
    Fits u (atom i a) (fun f => (a : ℝ) / den * f (posn i)) := by
  let t : Table := ⟨Unit, {()}, fun _ => a, fun _ => i, fun _ _ => hi⟩
  refine ⟨t, ?_, ?_⟩
  · simp [t, atom, Nat.shiftLeft_eq, Table.code, pack, base, pow_mul, mul_comm i]
  · intro f hf
    simp [t, Table.eval]

lemma fit_zero (u : Bool) : Fits u 0 (fun _ => 0) := by
  simpa [atom] using fit_atom (a := 0) (i := 0) (Nat.zero_le _) u

def mulD (x y j : ℕ) := scaleBlock 130 (last+1) 84 (x*y*(den/j))

lemma scale_real (v j : ℕ) :
    ((v * (den/j) / 2^84 : ℕ) : ℝ) / den ≤ (v : ℝ) / den / den / j := by
  have hd := den_pos
  have e : (2 : ℕ)^84 = den * den := by decide
  rw [e]
  refine le_trans (div_le_div_of_nonneg_right Nat.cast_div_le hd.le) ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  have z : ((den/j : ℕ) : ℝ) ≤ (den : ℝ) / j := Nat.cast_div_le
  refine le_trans (b := ((v:ℝ) * ((den:ℝ) / j) / (den * (den:ℝ))) / den) ?_ ?_
  · gcongr
  · rw [div_eq_mul_inv _ (j:ℝ), div_eq_mul_inv _ (j:ℝ)]
    field_simp
    exact le_rfl

def rounded {ι : Type} (s : Finset ι) (v k : ι → ℕ) (j : ℕ) : Table :=
  ⟨ℕ, range (last+1), fun i => (∑ x ∈ s with k x = i, v x) * (den/j) / 2^84,
    id, fun _ hi => Nat.le_of_lt_succ (mem_range.mp hi)⟩

lemma rounded_code {ι : Type} (s : Finset ι) (v k : ι → ℕ) (j : ℕ)
    (hv : ∑ i ∈ s, v i ≤ (3*den)^2) :
    (rounded s v k j).code = scaleBlock 130 (last+1) 84
      (pack base s (fun i => v i * (den/j)) k) := by
  have h : ∑ i ∈ s, v i * (den/j) < 2^130 := by
    rw [← Finset.sum_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul hv (Nat.div_le_self den j)) (by decide)
  rw [base, pack_scale (by decide) (by decide) (by decide) h]
  simp only [rounded, Table.code, base, Finset.sum_mul]

lemma rounded_eval {ι : Type} (s : Finset ι) (v k : ι → ℕ) (j : ℕ) (hf : Test u f) :
    (rounded s v k j).eval f ≤ ∑ i ∈ s, (v i : ℝ) / den / den / j * f (posn (k i)) := by
  let g : ι → ℝ := fun i => (v i : ℝ) / den / den / j * f (posn (k i))
  have h : ∑ i ∈ s with k i < last+1, g i ≤ ∑ i ∈ s, g i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    exact fun i _ _ => mul_nonneg (by positivity) (hf.pos _)
  apply le_trans _ h
  rw [← group_sum]
  simp only [Table.eval, rounded, id_eq]
  refine Finset.sum_le_sum fun x hx => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (scale_real _ j) (hf.pos _)) ?_
  simp only [g, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

lemma mulD_table (t r : Table) (j : ℕ) (ht : t.wt ≤ 3*den) (hr : r.wt ≤ 3*den) :
    Fits u (mulD t.code r.code j)
      (fun f => t.eval (fun x => r.eval (fun y => f (x+y))) / j) := by
  let v : t.I × r.I → ℕ := fun p => t.a p.1 * r.a p.2
  let k : t.I × r.I → ℕ := fun p => t.k p.1 + r.k p.2
  have h : ∑ i ∈ t.s ×ˢ r.s, v i ≤ (3*den)^2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    simpa [Table.wt, sq, v, Finset.sum_mul, Finset.mul_sum] using Nat.mul_le_mul ht hr
  refine ⟨rounded (t.s ×ˢ r.s) v k j, ?_, ?_⟩
  · rw [rounded_code _ _ _ _ h, mulD, Table.code, Table.code, pack_times]
  · intro f hf
    refine (rounded_eval _ v k j hf).trans ?_
    simp only [Table.eval, v, k, Finset.sum_product, Nat.cast_mul,
      posn, Nat.cast_add, add_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    ring

noncomputable def conv (F G : Law) : Law :=
  fun f => F (fun x => G (fun y => f (x+y)))

lemma Fits.convolve (hp : Fits u p F) (hq : Fits u q G) (j : ℕ) (hg : Positive G)
    (hb : F one ≤ 3) (hc : G one ≤ 3) :
    Fits u (mulD p q j) (fun f => conv F G f / j) := by
  obtain ⟨t, rfl, ht⟩ := hp
  obtain ⟨r, rfl, hr⟩ := hq
  apply (mulD_table t r j (Table.small ht hb) (Table.small hr hc)).weaken
  intro f hf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg j)
  apply le_trans _ (ht _ (hf.integrate hg))
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (hr _ (hf.addLeft _)) (by positivity)

def downIdx (i : ℕ) := if i = 0 then last else min last (grid^2/i)
def upIdx (i : ℕ) := if i = 0 then last+1 else min (last+1) ((grid^2-1)/i+1)
def idx (u : Bool) : ℕ → ℕ := if u then upIdx else downIdx

lemma anti_idx (u : Bool) : Antitone (idx u) := by
  intro i j h
  by_cases hi : i=0
  · subst i
    cases j <;> cases u <;> simp [idx, upIdx, downIdx]
  have hj : j ≠ 0 := by omega
  cases u <;> simp only [idx, Bool.false_eq_true, ite_false, ite_true, downIdx, upIdx,
    hi, hj]
  · exact min_le_min_left _ (Nat.div_le_div_left h (by omega))
  · exact min_le_min_left _ (Nat.add_le_add_right (Nat.div_le_div_left h (by omega)) _)

noncomputable def flipAt (u : Bool) (f : ℝ → ℝ) (x : ℝ) :=
  if u then if 0 < x then f x⁻¹ else 0
  else if 0 < x then f (min 14 x⁻¹) else f 14

lemma Test.flip (hf : Test u f) : Test (!u) (flipAt u f) := by
  cases u
  · refine ⟨fun x => ?_, by simp, fun _ x y hxy => ?_⟩
    · simp only [flipAt, Bool.false_eq_true, ite_false]
      split <;> apply hf.pos
    · simp only [flipAt, Bool.false_eq_true, ite_false]
      by_cases hx : 0 < x
      · rw [whenTrue hx, whenTrue (lt_of_lt_of_le hx hxy)]
        exact hf.inc rfl (min_le_min_left _ (inv_anti₀ hx hxy))
      · rw [whenFalse hx]
        split
        · exact hf.inc rfl (min_le_left _ _)
        · exact le_rfl
  · refine ⟨fun x => ?_, fun _ x y hxy => ?_, by simp⟩
    · simp only [flipAt, ite_true]
      split
      · apply hf.pos
      · exact le_rfl
    · simp only [flipAt, ite_true]
      by_cases hx : 0 < x
      · rw [whenTrue hx, whenTrue (lt_of_lt_of_le hx hxy)]
        exact hf.dec rfl (inv_anti₀ hx hxy)
      · rw [whenFalse hx]
        split
        · apply hf.pos
        · exact le_rfl

lemma Test.flip_le (hf : Test u f) {x : ℝ} (hx : 0 < x) :
    flipAt u f x ≤ f x⁻¹ := by
  cases u
  · exact (whenTrue hx : (if 0 < x then f (min 14 x⁻¹) else f 14) = _).le.trans
      (hf.inc rfl (min_le_right _ _))
  · simp [flipAt, hx]

lemma posn_le {i : ℕ} (hi : i ≤ last) : posn i ≤ 14 := by
  rw [posn, div_le_iff₀ grid_pos]
  have h : i ≤ 14 * grid := hi
  exact_mod_cast h

lemma Test.flip_grid (hf : Test u f) {i : ℕ} (hi : idx u i ≤ last) :
    f (posn (idx u i)) ≤ flipAt u f (posn i) := by
  by_cases h : i = 0
  · subst i
    cases u
    · norm_num [idx, downIdx, last, posn, flipAt, grid]
    · simp [idx, upIdx] at hi
  have hp : 0 < posn i := div_pos (Nat.cast_pos.mpr (by omega)) grid_pos
  cases u
  · simp only [flipAt, Bool.false_eq_true, ite_false, whenTrue hp]
    apply hf.inc rfl
    refine le_min (posn_le hi) ?_
    rw [← one_div, le_div_iff₀ hp, posn, posn, div_mul_div_comm, div_le_iff₀ (mul_pos grid_pos grid_pos), one_mul]
    have h₀ : idx false i * i ≤ grid ^ 2 := by
      simp only [idx, Bool.false_eq_true, ite_false, downIdx, whenFalse h]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    rw [sq] at h₀
    exact_mod_cast h₀
  · simp only [flipAt, ite_true, whenTrue hp]
    apply hf.dec rfl
    rw [inv_le_iff_one_le_mul₀ hp, posn, posn, div_mul_div_comm, le_div_iff₀ (mul_pos grid_pos grid_pos), one_mul]
    have h₀ : grid * grid ≤ idx true i * i := by
      simp only [idx, ite_true, upIdx, whenFalse h] at hi ⊢
      rw [min_eq_right (by omega), mul_comm _ i]
      have ht := Nat.lt_mul_div_succ (grid^2-1) (show 0 < i by omega)
      rw [sq] at ht ⊢
      omega
    exact_mod_cast h₀

def revGrid (u : Bool) (p : ℕ) :=
  (remap (idx u) 130 15 0 p <<< (idx u 32767 * 130)) % (1 <<< (130*(last+1)))

def Table.rev (t : Table) (u : Bool) : Table :=
  ⟨t.I, {i ∈ t.s | idx u (t.k i) < last+1}, t.a, fun i => idx u (t.k i),
    fun _ hi => Nat.le_of_lt_succ (mem_filter.mp hi).2⟩

lemma Table.rev_code (u : Bool) (ht : t.wt ≤ 3*den) :
    revGrid u t.code = (t.rev u).code := by
  have hm : ∑ i ∈ t.s, t.a i < 2^130-1 := lt_of_le_of_lt ht (by decide)
  have h := pack_remap _ (anti_idx u) 0 15 hm (k := t.k)
    (fun i hi => lt_of_le_of_lt (t.b i hi) (by decide))
  simp only [zero_add] at h
  rw [revGrid, Table.code, base, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
    mul_comm _ 130, pow_mul, pow_mul]
  rw [show 32767 = (2:ℕ)^15-1 by decide, h]
  exact (pack_parts (last+1) (k := fun i => idx u (t.k i)) (lt_of_lt_of_le hm (Nat.sub_le _ _))).1

lemma Fits.invert (hp : Fits (!u) p F) (hb : F one ≤ 3)
    (hm : ∀ f, Test u f → F (flipAt u f) ≤ G f) : Fits u (revGrid u p) G := by
  obtain ⟨t, rfl, ht⟩ := hp
  refine ⟨t.rev u, Table.rev_code _ (Table.small ht hb), ?_⟩
  intro f hf
  apply le_trans _ ((ht _ hf.flip).trans (hm f hf))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun i => idx u (t.k i) < last+1) _) ?_)
  · simp only [Table.eval, Table.rev]
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (hf.flip_grid
      (Nat.le_of_lt_succ (mem_filter.mp hi).2)) (by positivity)
  · exact fun i _ _ => mul_nonneg (by positivity) (hf.flip.pos _)

noncomputable def centered (f : ℝ → ℝ) (x : ℝ) := f (max 0 x) - f 0

lemma Test.center (h : Test false f) : Test false (centered f) := by
  refine ⟨fun x => sub_nonneg.mpr (h.inc rfl (le_max_left _ _)), ?_, by simp⟩
  exact fun _ _ _ hxy => sub_le_sub_right (h.inc rfl (max_le_max_left _ hxy)) _

lemma Table.eval_center (t : Table) (f : ℝ → ℝ) :
    t.eval (centered f) = t.eval f - (t.wt : ℝ) / den * f 0 := by
  have hp : ∀ i, 0 ≤ posn i := by
    intro i
    unfold posn
    positivity
  simp [Table.eval, centered, max_eq_right (hp _), mul_sub, Finset.sum_sub_distrib,
    Table.wt, div_eq_mul_inv, Finset.sum_mul]

def weight (p : ℕ) := p % (base-1)
def pad (p b : ℕ) := p + (b - weight p)

lemma Table.weight_eq (h : t.wt ≤ 3*den) : weight t.code = t.wt :=
  pack_weight (lt_of_le_of_lt h (show 3*den < base-1 by decide))

lemma Fits.padZero {b : ℕ} (h : Fits false p F) (hb : F one ≤ 3)
    (ha : (b:ℝ) / den ≤ F one)
    (he : ∀ f, Test false f → F (centered f) = F f - F one * f 0) :
    Fits false (pad p b) F := by
  obtain ⟨t, rfl, ht⟩ := h
  rw [pad, Table.weight_eq (Table.small ht hb)]
  by_cases hlt : b ≤ t.wt
  · rw [Nat.sub_eq_zero_of_le hlt, add_zero]
    exact ⟨t, rfl, ht⟩
  have h₁ : Fits false t.code t.eval := ⟨t, rfl, fun _ _ => le_rfl⟩
  have h₂ := fit_atom (a := b-t.wt) (i := 0) (Nat.zero_le _) false
  rw [show atom 0 (b-t.wt) = b-t.wt by simp [atom]] at h₂
  apply (h₁.add h₂).weaken
  intro f hf
  have e := ht _ hf.center
  rw [Table.eval_center, he _ hf] at e
  rw [Nat.cast_sub (le_of_not_ge hlt), sub_div, show posn 0 = 0 by simp [posn]]
  linarith [mul_le_mul_of_nonneg_right ha (hf.pos 0)]

end

/- A small tree is recorded by its size and the numerator and denominator of
   its conductance. The repeated entry (5,1,2) represents two different trees. -/
/-! ## The two finite iterations and their target inequalities -/

abbrev Row := ℕ × ℕ × ℕ
def rows : List Row :=
  [(1,1,1), (2,1,2), (3,2,3), (3,1,3),
   (4,1,1), (4,3,4), (4,3,5), (4,2,5), (4,1,4),
   (5,6,5), (5,6,7), (5,4,5), (5,5,7), (5,5,8), (5,4,7),
   (5,1,2), (5,1,2), (5,3,7), (5,3,8), (5,2,7), (5,1,5)]

def downward (n j : ℕ) := den * 2808319^(n*j) / (10000000^(n*j)*j)
def beta0 := den * 6404159 / 10000000
def down0 := den * 2808319 / 10000000

def repeatAtom (u : Bool) (r : Row) (j : ℕ) :=
  let n := r.1
  let a := grid*j*r.2.1
  let b := r.2.2
  let i := if u then (a+b-1)/b else a/b
  if i ≤ last then atom i (downward n j) else 0

def repeatRow (u : Bool) (r : Row) :=
  ((List.range (16 / r.1 - 1)).map fun i => repeatAtom u r (i+2)).sum

def hGrid (u : Bool) := (rows.map (repeatRow u)).sum

def expTail (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mulD b (b + expTail b k) (10-k)

def cGrid (u : Bool) (p : ℕ) := hGrid u + expTail (p + hGrid u) 9

def side : ℕ → Bool
  | 0 => false
  | n+1 => !side n

def invertGrid (u : Bool) (p b : ℕ) :=
  if u then revGrid u p else pad (revGrid u p) b

def pGrid : ℕ → ℕ
  | 0 => beta0
  | n+1 => invertGrid (!side n) (atom grid down0 + cGrid (side n) (pGrid n)) beta0

def first (p : ℕ) := p / (base-1) % (base-1)
def above (p : ℕ) := weight (p >>> (150*130))

def stepP (u : Bool) (p : ℕ) :=
  invertGrid (!u) (atom grid down0 + cGrid u p) beta0

def six (f : Bool → ℕ → ℕ) (p : ℕ) :=
  f true (f false (f true (f false (f true (f false p)))))

def grid18 (p : ℕ) (u : Bool) :=
  let r := if u then stepP false p else p
  r + cGrid u r

def stepY (p : ℕ) (u : Bool) (y : ℕ) :=
  invertGrid (!u) (mulD (grid18 p u) y 1) (den-1)

abbrev values (p y : ℕ) : Prop :=
    weight (stepP false p) = 2816527661422 ∧
    first (stepP false p) = 4536014647557348 ∧
    above (grid18 p false) = 4397892314017 ∧
    above y = 4397840109062 ∧
    weight (stepY p false y) = 4397994559866 ∧
    first (stepY p false y) = 5951542116254393

def yGrid (p : ℕ) : ℕ → ℕ
  | 0 => den-1
  | n+1 => stepY p (side n) (yGrid p n)

def verified : Prop := ∃ p y, pGrid 18 = p ∧ yGrid p 18 = y ∧ values p y

section
variable {u : Bool} {p q : ℕ} {F G : Law} {f : ℝ → ℝ} {t : Table}

lemma six_steps {v : ℕ → ℕ} {f : Bool → ℕ → ℕ}
    (hr : ∀ n, v (n+1) = f (side n) (v n))
    (n : ℕ) (h : side n = false) : v (n+6) = six f (v n) := by
  rw [hr, hr, hr, hr, hr, hr]
  simp only [side, h, Bool.not_false, Bool.not_true, six]

lemma jump18 {v : ℕ → ℕ} {f : Bool → ℕ → ℕ}
    (hr : ∀ n, v (n+1) = f (side n) (v n))
    {a b c d : ℕ} (h0 : v 0 = a) (h1 : six f a = b) (h2 : six f b = c)
    (h3 : six f c = d) : v 18 = d := by
  rw [six_steps hr 12 (by decide), six_steps hr 6 (by decide), six_steps hr 0 (by decide)]
  rw [h0, h1, h2, h3]

lemma pGrid_step (n : ℕ) : pGrid (n+1) = stepP (side n) (pGrid n) :=
  pGrid.eq_2 _

lemma certify {a b c d e f : ℕ}
    (hp : six stepP beta0 = a) (hq : six stepP a = b) (hr : six stepP b = c)
    (ha : six (stepY c) (den-1) = d) (hb : six (stepY c) d = e)
    (hc : six (stepY c) e = f) (hv : values c f) : verified := by
  refine ⟨c, f, jump18 pGrid_step pGrid.eq_1 hp hq hr, ?_, hv⟩
  exact jump18 (yGrid.eq_2 c) (yGrid.eq_1 c) ha hb hc

lemma Table.first_eq (h : t.wt ≤ 3*den) :
    first t.code = ∑ i ∈ t.s, t.a i * t.k i := by
  have hr : ∑ i ∈ t.s, t.a i * t.k i ≤ 3*den*last := by
    apply le_trans _ (Nat.mul_le_mul_right last h)
    rw [Table.wt, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (t.b i hi)
  exact pack_first (lt_of_le_of_lt h (show 3*den < base-1 by decide))
    (lt_of_le_of_lt hr (by decide))

lemma Table.above_eq (h : t.wt ≤ 3*den) :
    above t.code = ∑ i ∈ t.s with 150 ≤ t.k i, t.a i := by
  have he : ∑ i ∈ t.s, t.a i < base-1 := lt_of_le_of_lt h (by decide)
  have hg := (pack_parts 150 (k := t.k) (lt_of_lt_of_le he (Nat.sub_le _ _))).2
  rw [above, Nat.shiftRight_eq_div_pow, mul_comm, pow_mul, Table.code]
  rw [show (2:ℕ)^130 = base by rfl, hg]
  exact pack_weight (submass he (filter_subset _ _))

noncomputable def loss (x : ℝ) := max 0 (14-x)
noncomputable def high (x : ℝ) : ℝ := if 1/14 ≤ x then 1 else 0

lemma test_loss : Test true loss := by
  refine ⟨fun _ => le_max_left _ _, by simp, ?_⟩
  exact fun _ x y h => max_le_max_left _ (sub_le_sub_left h _)

lemma test_high : Test false high := by
  refine ⟨fun x => ?_, fun _ x y h => ?_, by simp⟩
  · unfold high
    split <;> norm_num
  · by_cases hx : 1/14 ≤ x
    · simp only [high, whenTrue hx, whenTrue (hx.trans h), le_refl]
    · simp only [high, whenFalse hx]
      split <;> norm_num

lemma high_posn (i : ℕ) : high (posn i) = if 150 ≤ i then 1 else 0 := by
  have h : (1:ℝ)/14 ≤ posn i ↔ 150 ≤ i := by
    rw [posn, le_div_iff₀ grid_pos]
    norm_num [grid]
  simp only [high, h]

lemma Fits.high_le (h : Fits false p F) (hb : F one ≤ 3) :
    (above p : ℝ) / den ≤ F high := by
  obtain ⟨t, rfl, ht⟩ := h
  apply le_trans _ (ht _ test_high)
  rw [Table.above_eq (Table.small ht hb)]
  simp [Table.eval, high_posn, Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, ite_mul]

lemma Fits.loss_le (h : Fits true p F) (hb : F one ≤ 3) :
    14 * ((weight p : ℝ)/den) - (first p : ℝ)/den/grid ≤ F loss := by
  obtain ⟨t, rfl, ht⟩ := h
  apply le_trans _ (ht _ test_loss)
  rw [Table.first_eq (Table.small ht hb), Table.weight_eq (Table.small ht hb)]
  simp only [Table.wt, Table.eval, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [loss, max_eq_right (sub_nonneg.mpr (posn_le (t.b i hi))), posn]
  apply le_of_eq
  ring

lemma den_num : (den : ℝ) = 4398046511104 := by
  exact_mod_cast (show den = 4398046511104 by decide)

lemma static_values {y : ℕ} (v : values p y)
    (hf : Fits true (stepP false p) F) (hg : Fits false (grid18 p false) G)
    (h : F one ≤ 640417/10^6) (g : G one ≤ 1) :
    14 * F one - F loss ≤ 491308/10^6 ∧ G one - G high ≤ 36/10^6 := by
  have hm := hf.loss_le (h.trans (by norm_num))
  have hh := hg.high_le (g.trans (by norm_num))
  rw [v.1, v.2.1, den_num] at hm
  rw [v.2.2.1, den_num] at hh
  norm_num [grid] at hm hh
  constructor <;> linarith

lemma marked_values {y : ℕ} (v : values p y)
    (hf : Fits true (stepY p false y) F) (hg : Fits false y F)
    (h : F one ≤ 1) :
    14 * F one - F loss ≤ 644558/10^6 ∧ F one - F high ≤ 47/10^6 := by
  have hm := hf.loss_le (h.trans (by norm_num))
  have hh := hg.high_le (h.trans (by norm_num))
  rw [v.2.2.2.2.1, v.2.2.2.2.2, den_num] at hm
  rw [v.2.2.2.1, den_num] at hh
  norm_num [grid] at hm hh
  constructor <;> linarith

end

section
variable {a b : Net}

/- Normal form for the exact equivalence relation in the question. -/
/-! ## The quotient and its canonical multiset description -/

abbrev Circuit := Quotient circuitSetoid
def cl (a : Net) : Circuit := Quotient.mk circuitSetoid a

def swapNet : Net → Net
  | .unit => .unit
  | .ser a b => .par (swapNet a) (swapNet b)
  | .par a b => .ser (swapNet a) (swapNet b)

def kind : Net → Option Bool
  | .unit => none
  | .ser _ _ => some true
  | .par _ _ => some false

lemma swap_same (h : Same a b) : Same (swapNet a) (swapNet b) := by
  induction h
  · exact .refl _
  · exact .symm (by assumption)
  · exact .trans (by assumption) (by assumption)
  · exact .par_comm _ _
  · exact .par_assoc _ _ _
  · exact .par_congr (by assumption) (by assumption)
  · exact .ser_comm _ _
  · exact .ser_assoc _ _ _
  · exact .ser_congr (by assumption) (by assumption)

lemma same_size (h : Same a b) : a.size = b.size := by
  induction h <;> simp_all [Net.size, add_comm, add_assoc]

lemma same_res (h : Same a b) : a.res = b.res := by
  induction h <;> simp_all [Net.res, add_comm, add_assoc]

lemma same_kind (h : Same a b) : kind a = kind b := by
  induction h <;> simp_all [kind]

def dualN : Circuit → Circuit := Quotient.map swapNet (fun _ _ h => swap_same h)
def seriesN : Circuit → Circuit → Circuit :=
  Quotient.map₂ Net.ser (fun _ _ h _ _ g => Same.ser_congr h g)
def sizeC : Circuit → ℕ := Quotient.lift Net.size (fun _ _ h => same_size h)
def tag : Circuit → Option Bool := Quotient.lift kind (fun _ _ h => same_kind h)
noncomputable def res : Circuit → ℝ :=
  Quotient.lift (fun a => (a.res : ℝ)) (fun _ _ h => congrArg Rat.cast (same_res h))

def unitC := cl .unit

lemma size_out (x : Circuit) : x.out.size = sizeC x :=
  congrArg sizeC (Quotient.out_eq x)

lemma res_out (x : Circuit) : (x.out.res : ℝ) = res x :=
  congrArg res (Quotient.out_eq x)

lemma dual_invol (x : Circuit) : dualN (dualN x) = x := by
  refine Quotient.inductionOn x (fun a => congrArg cl ?_)
  induction a <;> simp_all [swapNet]

lemma dual_size (x : Circuit) : sizeC (dualN x) = sizeC x := by
  refine Quotient.inductionOn x ?_
  intro a
  change (swapNet a).size = a.size
  induction a <;> simp_all [swapNet, Net.size]

lemma dual_res (x : Circuit) : res (dualN x) = (res x)⁻¹ := by
  refine Quotient.inductionOn x ?_
  intro a
  have h : (swapNet a).res = a.res⁻¹ := by
    induction a <;> simp_all [swapNet, Net.res]
  change ((swapNet a).res : ℝ) = (a.res : ℝ)⁻¹
  simp [h]

lemma csize_pos (x : Circuit) : 0 < sizeC x := by
  rw [← size_out]
  induction x.out <;> simp only [Net.size] <;> omega

lemma cres_pos (x : Circuit) : 0 < res x := by
  rw [← res_out]
  apply Rat.cast_pos.mpr
  induction x.out <;> simp only [Net.res] <;> positivity

lemma parallel_bound {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (x⁻¹ + y⁻¹)⁻¹ ≤ x := by
  have h := inv_anti₀ (inv_pos.mpr hx) (le_add_of_nonneg_right (inv_pos.mpr hy).le)
  simpa using h

lemma raw_pos (a : Net) : 0 < a.res := by
  exact Rat.cast_pos.mp (show (0:ℝ) < a.res from cres_pos (cl a))

lemma raw_bound (a : Net) : a.res ≤ (a.size : ℚ) := by
  induction a
  · simp [Net.res, Net.size]
  · simp only [Net.res, Net.size, Nat.cast_add]
    exact add_le_add (by assumption) (by assumption)
  · rename_i a b ha hb
    simp only [Net.res, Net.size, Nat.cast_add]
    exact (parallel_bound (raw_pos a) (raw_pos b)).trans
      (ha.trans (le_add_of_nonneg_right (by positivity)))

lemma cres_le (x : Circuit) : res x ≤ (sizeC x : ℝ) := by
  rw [← res_out, ← size_out]
  exact_mod_cast raw_bound x.out

abbrev Tree := {x : Circuit // tag x ≠ some false}
abbrev Bag := Multiset Tree

def Tree.c (t : Tree) : Circuit := t.val
def Tree.n (t : Tree) : ℕ := sizeC t.c
noncomputable def Tree.r (t : Tree) : ℝ := res t.c
noncomputable def Tree.p (t : Tree) : ℝ := res (dualN t.c)

def tip : Tree := ⟨unitC, by decide⟩
def prong (a b : Net) : Tree := ⟨dualN (cl (.par a b)), show some true ≠ some false by decide⟩

def flatten : Net → Bag
  | .unit => {tip}
  | .ser a b => flatten a + flatten b
  | .par a b => {prong a b}

lemma prong_eq {c d : Net} (h : Same (.par a b) (.par c d)) :
    prong a b = prong c d :=
  Subtype.ext (congrArg dualN (Quotient.sound h))

lemma same_flatten (h : Same a b) : flatten a = flatten b := by
  induction h
  · rfl
  · exact Eq.symm (by assumption)
  · exact Eq.trans (by assumption) (by assumption)
  · exact add_comm _ _
  · exact add_assoc _ _ _
  · exact congrArg₂ (·+·) (by assumption) (by assumption)
  · exact congrArg (fun t : Tree => ({t} : Bag)) (prong_eq (.par_comm _ _))
  · exact congrArg (fun t : Tree => ({t} : Bag)) (prong_eq (.par_assoc _ _ _))
  · exact congrArg (fun t : Tree => ({t} : Bag)) (prong_eq (.par_congr (by assumption) (by assumption)))

def parts : Circuit → Bag := Quotient.lift flatten fun _ _ h => same_flatten h

lemma series_comm (x y : Circuit) : seriesN x y = seriesN y x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (Same.ser_comm a b)

lemma series_assoc (x y z : Circuit) :
    seriesN (seriesN x y) z = seriesN x (seriesN y z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (Same.ser_assoc a b c)

lemma parts_series (x y : Circuit) : parts (seriesN x y) = parts x + parts y :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

lemma size_series (x y : Circuit) : sizeC (seriesN x y) = sizeC x + sizeC y :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

lemma res_series (x y : Circuit) : res (seriesN x y) = res x + res y :=
  Quotient.inductionOn₂ x y fun a b => Rat.cast_add a.res b.res

lemma tag_series (x y : Circuit) : tag (seriesN x y) = some true :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

def stitch := Option.merge seriesN

instance stitchComm : Std.Commutative stitch := by
  constructor
  intro x y
  cases x <;> cases y <;> simp [stitch, Option.merge, series_comm]

instance stitchAssoc : Std.Associative stitch := by
  constructor
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [stitch, Option.merge, series_assoc]

def assemble (m : Bag) : Option Circuit :=
  (m.map fun t => some (dualN t.c)).fold stitch none

lemma assemble_add (m n : Bag) : assemble (m+n) = stitch (assemble m) (assemble n) := by
  simpa only [assemble, Multiset.map_add, show stitch none none = none by rfl] using Multiset.fold_add stitch none none
    (m.map fun t => some (dualN t.c)) (n.map fun t => some (dualN t.c))

lemma assemble_single (t : Tree) : assemble {t} = some (dualN t.c) := by
  simp [assemble, Multiset.fold_singleton, stitch, Option.merge]

lemma assemble_parts (x : Circuit) : assemble (parts x) = some x := by
  refine Quotient.inductionOn x ?_
  intro a
  change assemble (flatten a) = some (cl a)
  induction a
  · exact assemble_single tip
  · rename_i a b ha hb
    rw [flatten, assemble_add, ha, hb]
    rfl
  · rename_i a b _ _
    rw [flatten, assemble_single]
    exact congrArg some (dual_invol (cl (.par a b)))

lemma parts_dual (t : Tree) : parts (dualN t.c) = {t} := by
  obtain ⟨x, hx⟩ := t
  induction x using Quotient.inductionOn
  rename_i a
  cases a
  · rfl
  · rename_i a b
    change ({prong (swapNet a) (swapNet b)} : Bag) = _
    apply congrArg (fun u : Tree => ({u} : Bag))
    exact Subtype.ext (dual_invol (cl (.ser a b)))
  · exact (hx rfl).elim

def pieces : Option Circuit → Bag
  | none => 0
  | some x => parts x

lemma pieces_stitch (x y : Option Circuit) :
    pieces (stitch x y) = pieces x + pieces y := by
  cases x <;> cases y <;> simp [stitch, Option.merge, pieces, parts_series]

lemma pieces_assemble (m : Bag) : pieces (assemble m) = m := by
  induction m using Multiset.induction_on
  · rfl
  · rename_i t m ih
    rw [← Multiset.singleton_add, assemble_add, pieces_stitch, ih, assemble_single,
      pieces, parts_dual]

lemma parts_inj : Injective parts := by
  intro x y h
  exact Option.some.inj ((assemble_parts x).symm.trans ((congrArg assemble h).trans (assemble_parts y)))

lemma parts_surj (m : Bag) (h : m ≠ 0) : ∃ x : Circuit, parts x = m := by
  have g := pieces_assemble m
  cases e : assemble m <;> rw [e] at g
  · exact (h g.symm).elim
  · exact ⟨_, g⟩

lemma parts_ne_zero (x : Circuit) : parts x ≠ 0 := by
  intro h
  have hh := assemble_parts x
  rw [h, show assemble 0 = none by rfl] at hh
  contradiction

lemma parts_many (x : Circuit) : 2 ≤ (parts x).card ↔ tag x = some true := by
  induction x using Quotient.inductionOn
  rename_i a
  cases a
  · change 2 ≤ ({tip} : Bag).card ↔ none = some true
    simp
  · rename_i a b
    have h₁ := Multiset.card_pos.mpr (parts_ne_zero (cl a))
    have h₂ := Multiset.card_pos.mpr (parts_ne_zero (cl b))
    change 2 ≤ (parts (cl a) + parts (cl b)).card ↔ some true = some true
    rw [Multiset.card_add]
    exact iff_of_true (by omega) rfl
  · rename_i a b
    change 2 ≤ ({prong a b} : Bag).card ↔ some false = some true
    simp

def sz (m : Bag) := (m.map Tree.n).sum
noncomputable def ohm (m : Bag) := (m.map Tree.p).sum

lemma sz_zero : sz 0 = 0 := rfl
lemma ohm_zero : ohm 0 = 0 := rfl
lemma sz_single (t : Tree) : sz {t} = t.n := by simp [sz]
lemma ohm_single (t : Tree) : ohm {t} = t.p := by simp [ohm]
lemma sz_add (m n : Bag) : sz (m+n) = sz m + sz n := by simp [sz]
lemma ohm_add (m n : Bag) : ohm (m+n) = ohm m + ohm n := by simp [ohm]
lemma Tree.npos (t : Tree) : 0 < t.n := csize_pos _
lemma Tree.rpos (t : Tree) : 0 < t.r := cres_pos _
lemma Tree.ppos (t : Tree) : 0 < t.p := cres_pos _
lemma Tree.inv_r (t : Tree) : t.r⁻¹ = t.p := (dual_res _).symm
lemma Tree.inv_p (t : Tree) : t.p⁻¹ = t.r := by rw [← t.inv_r, inv_inv]
lemma Tree.r_le (t : Tree) : t.r ≤ t.n := cres_le _
lemma Tree.p_le (t : Tree) : t.p ≤ t.n := by
  simpa only [dual_size, Tree.p, Tree.n] using cres_le (dualN t.c)

lemma sz_parts (x : Circuit) : sz (parts x) = sizeC x := by
  induction x using Quotient.inductionOn
  rename_i a
  induction a
  · exact sz_single tip
  · rename_i a b ha hb
    exact (sz_add _ _).trans (congrArg₂ Nat.add ha hb)
  · rename_i a b _ _
    exact (sz_single (prong a b)).trans (dual_size (cl (.par a b)))

lemma ohm_parts (x : Circuit) : ohm (parts x) = res x := by
  induction x using Quotient.inductionOn
  rename_i a
  induction a
  · exact ohm_single tip
  · rename_i a b ha hb
    exact (ohm_add _ _).trans ((congrArg₂ (·+·) ha hb).trans (res_series (cl a) (cl b)).symm)
  · rename_i a b _ _
    exact (ohm_single (prong a b)).trans (congrArg res (dual_invol (cl (.par a b))))

lemma card_bound (m : Bag) : m.card ≤ sz m := by
  induction m using Multiset.induction_on
  · simp [sz_zero]
  · rename_i t m ih
    have h := t.npos
    rw [Multiset.card_cons, ← Multiset.singleton_add, sz_add, sz_single]
    omega

end

section
variable {M N : ℕ} {z : ℝ} {x : Circuit} {m : Bag} {t : Tree}

lemma raw_finite (N : ℕ) : {a : Net | a.size ≤ N}.Finite := by
  have hp : ∀ a : Net, 0 < a.size := fun a => csize_pos (cl a)
  induction N
  · apply Set.finite_empty.subset
    exact fun a ha => False.elim ((hp a).not_ge ha)
  · rename_i n ih
    have p := ih.prod ih
    apply ((Set.finite_singleton Net.unit).union
      ((p.image (uncurry Net.ser)).union (p.image (uncurry Net.par)))).subset
    intro a ha
    change a.size ≤ n+1 at ha
    cases a
    · exact Or.inl rfl
    · rename_i a b
      rw [Net.size] at ha
      have := hp a
      have h := hp b
      exact Or.inr (Or.inl ⟨(a,b), ⟨show a.size ≤ n by omega, show b.size ≤ n by omega⟩, rfl⟩)
    · rename_i a b
      rw [Net.size] at ha
      have := hp a
      have h := hp b
      exact Or.inr (Or.inr ⟨(a,b), ⟨show a.size ≤ n by omega, show b.size ≤ n by omega⟩, rfl⟩)

lemma circuit_finite (N : ℕ) : {x : Circuit | sizeC x ≤ N}.Finite := by
  apply ((raw_finite N).image cl).subset
  intro x hx
  exact ⟨x.out, show x.out.size ≤ N from (size_out x).le.trans hx, Quotient.out_eq x⟩

lemma bag_finite (N : ℕ) : {m : Bag | sz m ≤ N}.Finite := by
  apply (((circuit_finite N).image parts).insert 0).subset
  intro m hm
  by_cases h : m = 0
  · exact Or.inl h
  obtain ⟨x, rfl⟩ := parts_surj m h
  exact Or.inr ⟨x, (sz_parts x).ge.trans hm, rfl⟩

lemma tree_finite (N : ℕ) : {t : Tree | t.n ≤ N}.Finite :=
  (circuit_finite N).preimage (f := Tree.c) Subtype.val_injective.injOn

noncomputable def cset (N : ℕ) := (circuit_finite N).toFinset
noncomputable def trees (N : ℕ) := (tree_finite N).toFinset
noncomputable def bags (N : ℕ) := (bag_finite N).toFinset

lemma mem_cset : x ∈ cset N ↔ sizeC x ≤ N := (circuit_finite N).mem_toFinset
lemma mem_trees : t ∈ trees N ↔ t.n ≤ N := (tree_finite N).mem_toFinset
lemma mem_bags : m ∈ bags N ↔ sz m ≤ N := (bag_finite N).mem_toFinset

lemma cset_mono (h : M ≤ N) : cset M ⊆ cset N :=
  fun _ hx => mem_cset.mpr ((mem_cset.mp hx).trans h)
lemma trees_mono (h : M ≤ N) : trees M ⊆ trees N :=
  fun _ ht => mem_trees.mpr ((mem_trees.mp ht).trans h)
lemma bags_mono (h : M ≤ N) : bags M ⊆ bags N :=
  fun _ hm => mem_bags.mpr ((mem_bags.mp hm).trans h)

lemma mem_zero (N : ℕ) : (0:Bag) ∈ bags N := mem_bags.mpr (Nat.zero_le _)
lemma tip_in (h : 1 ≤ N) : tip ∈ trees N := mem_trees.mpr h
lemma unit_in (h : 1 ≤ N) : unitC ∈ cset N := mem_cset.mpr h

lemma dual_tag (x : Circuit) : tag (dualN x) = (tag x).map Bool.not := by
  induction x using Quotient.inductionOn
  rename_i a
  cases a <;> rfl

lemma tag_unit (x : Circuit) : tag x = none ↔ x = unitC := by
  constructor
  · induction x using Quotient.inductionOn
    rename_i a
    cases a
    · exact fun _ => rfl
    · exact fun h => nomatch (show some true = none from h)
    · exact fun h => nomatch (show some false = none from h)
  · rintro rfl
    rfl

lemma dual_ok (x : Circuit) : tag (dualN x) ≠ some true ↔ tag x ≠ some false := by
  rw [dual_tag]
  cases tag x
  · simp
  · rename_i b
    cases b <;> decide

lemma sum_circuits (N : ℕ) (f : Circuit → ℝ) :
    ∑ x ∈ cset N, f x = (∑ t ∈ trees N, f (dualN t.c)) +
      ∑ x ∈ cset N with tag x = some true, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not (cset N) (fun x => tag x = some true),
    add_comm, add_left_inj]
  symm
  refine Finset.sum_bij (fun t _ => dualN t.c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [mem_filter, mem_cset, dual_size]
    exact ⟨mem_trees.mp ht, (dual_ok _).mpr t.property⟩
  · intro t _ r _ he
    exact Subtype.ext (Involutive.injective dual_invol he)
  · intro x hx
    rw [mem_filter, mem_cset] at hx
    have hh : tag (dualN x) ≠ some false := (dual_ok _).mp (by rw [dual_invol]; exact hx.2)
    refine ⟨⟨dualN x, hh⟩, mem_trees.mpr ?_, dual_invol x⟩
    exact (dual_size _).le.trans hx.1

lemma sum_trees (hN : 1 ≤ N) (f : Circuit → ℝ) :
    ∑ t ∈ trees N, f t.c = f unitC + ∑ x ∈ cset N with tag x = some true, f x := by
  classical
  rw [← Finset.add_sum_erase _ _ (tip_in hN)]
  refine congrArg (f unitC + ·) ?_
  refine Finset.sum_bij (fun t _ => t.c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [mem_erase, mem_trees] at ht
    refine mem_filter.mpr ⟨mem_cset.mpr ht.2, ?_⟩
    have hn : tag t.c ≠ none := fun h => ht.1 (Subtype.ext ((tag_unit _).mp h))
    have hp : tag t.c ≠ some false := t.property
    rcases he : tag t.c with _ | (_ | _) <;> first | exact (hn he).elim | exact (hp he).elim | rfl
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    rw [mem_filter, mem_cset] at hx
    have hg : tag x ≠ some false := by simp [hx.2]
    refine ⟨⟨x, hg⟩, mem_erase.mpr ⟨?_, mem_trees.mpr hx.1⟩, rfl⟩
    intro h
    have he : x = unitC := congrArg Tree.c h
    have := (tag_unit x).mpr he
    simp [hx.2] at this

lemma sum_bags (N : ℕ) (f : Bag → ℝ) :
    ∑ m ∈ bags N, f m = f 0 + ∑ x ∈ cset N, f (parts x) := by
  classical
  rw [← Finset.add_sum_erase _ _ (mem_zero N), add_right_inj]
  symm
  refine Finset.sum_bij (fun x _ => parts x) ?_ (fun _ _ _ _ h => parts_inj h) ?_
    (fun _ _ => rfl)
  · intro x hx
    exact mem_erase.mpr ⟨parts_ne_zero x, mem_bags.mpr ((sz_parts x).le.trans (mem_cset.mp hx))⟩
  · intro m hm
    obtain ⟨h, hg⟩ := mem_erase.mp hm
    obtain ⟨x, rfl⟩ := parts_surj m h
    exact ⟨x, mem_cset.mpr ((sz_parts x).ge.trans (mem_bags.mp hg)), rfl⟩

lemma sum_many (N : ℕ) (f : Bag → ℝ) :
    ∑ m ∈ bags N with 2 ≤ m.card, f m =
      ∑ x ∈ cset N with tag x = some true, f (parts x) := by
  rw [Finset.sum_filter, sum_bags, Finset.sum_filter]
  simp [parts_many]

lemma sum_dual (N : ℕ) (f : Circuit → ℝ) :
    ∑ x ∈ cset N, f (dualN x) = ∑ x ∈ cset N, f x := by
  refine Finset.sum_bij (fun x _ => dualN x) ?_
    (fun _ _ _ _ h => Involutive.injective dual_invol h) ?_ (fun _ _ => rfl)
  · exact fun x h => mem_cset.mpr ((dual_size x).le.trans (mem_cset.mp h))
  · exact fun x h => ⟨dualN x, mem_cset.mpr ((dual_size x).le.trans (mem_cset.mp h)), dual_invol x⟩

end

open scoped Classical

section
variable {M N : ℕ} {z : ℝ} {x : Circuit} {m : Bag} {t : Tree}

lemma n_le_sz (ht : t ∈ m) : t.n ≤ sz m := by
  obtain ⟨r, e⟩ := Multiset.exists_cons_of_mem ht
  rw [e, ← Multiset.singleton_add, sz_add, sz_single]
  omega

lemma sum_count (g : Bag → ℝ) (h0 : g 0 = 0)
    (hadd : ∀ x y, g (x+y) = g x + g y) (hm : m ∈ bags N) :
    ∑ t ∈ trees N, (m.count t : ℝ) * g {t} = g m := by
  induction m using Multiset.induction_on
  · simp [h0]
  · rename_i t m ih
    have ht := mem_trees.mpr ((n_le_sz (Multiset.mem_cons_self t m)).trans (mem_bags.mp hm))
    rw [mem_bags, ← Multiset.singleton_add, sz_add] at hm
    have he := ih (mem_bags.mpr (by omega))
    simp only [Multiset.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, he]
    rw [← Multiset.singleton_add, hadd]
    simp [ite_mul, ht, add_comm]

abbrev Cycle := Tree × ℕ

def mult (c : Cycle) := c.2 + 1
def batch (c : Cycle) := Multiset.replicate (mult c) c.1
noncomputable def full (N : ℕ) := trees N ×ˢ range N

lemma sz_batch (c : Cycle) : sz (batch c) = mult c * c.1.n := by
  simp [batch, sz]

lemma card_batch (c : Cycle) : (batch c).card = mult c := Multiset.card_replicate _ _
lemma ohm_batch (c : Cycle) : ohm (batch c) = (mult c : ℝ) * c.1.p := by
  simp [batch, ohm]
lemma batch_pos (c : Cycle) : 0 < sz (batch c) := by
  rw [sz_batch]
  exact Nat.mul_pos (Nat.succ_pos _) c.1.npos

lemma batch_le (t : Tree) (j : ℕ) (m : Bag) :
    j < m.count t ↔ batch (t,j) ≤ m :=
  Multiset.le_count_iff_replicate_le

lemma mark_one (g : Bag → ℝ) (h0 : g 0 = 0)
    (hadd : ∀ x y, g (x+y) = g x + g y) (hm : m ∈ bags N) :
    ∑ c ∈ full N with batch c ≤ m, g {c.1} = g m := by
  rw [← sum_count g h0 hadd hm, Finset.sum_filter, full, Finset.sum_product]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h : m.count t ≤ N := (Multiset.count_le_card t m).trans
    ((card_bound m).trans (mem_bags.mp hm))
  have e : {j ∈ range N | batch (t,j) ≤ m} = range (m.count t) := by
    ext i
    rw [mem_filter, mem_range, mem_range, ← batch_le]
    omega
  rw [← Finset.sum_filter, e]
  simp

lemma shift_bags (N : ℕ) (r : Bag) (g : Bag → ℝ) :
    ∑ m ∈ bags N with r ≤ m, g m =
      ∑ m ∈ bags N with sz (m+r) ≤ N, g (m+r) := by
  symm
  refine Finset.sum_bij (fun m _ => m+r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    (fun _ _ => rfl)
  · exact fun m hm => mem_filter.mpr ⟨mem_bags.mpr (mem_filter.mp hm).2, le_add_self⟩
  · intro m hm
    rw [mem_filter, mem_bags] at hm
    have h := Multiset.sub_add_cancel hm.2
    refine ⟨m-r, mem_filter.mpr ⟨mem_bags.mpr ?_, (congrArg sz h).le.trans hm.1⟩, h⟩
    have hg := hm.1
    rw [← h, sz_add] at hg
    omega

lemma mark_raw (N : ℕ) (g f : Bag → ℝ) (h0 : g 0 = 0)
    (hadd : ∀ x y, g (x+y) = g x + g y) :
    ∑ m ∈ bags N, g m * f m =
    ∑ c ∈ full N, g {c.1} * ∑ m ∈ bags N with sz (m+batch c) ≤ N, f (m+batch c) := by
  simp only [← shift_bags]
  simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← mark_one g h0 hadd hm, Finset.sum_mul, Finset.sum_filter]

noncomputable def Z (z : ℝ) (N : ℕ) (f : Bag → ℝ) :=
  ∑ m ∈ bags N, z ^ sz m * f m

noncomputable def leave (z : ℝ) (N : ℕ) (c : Cycle) (f : Bag → ℝ) :=
  ∑ m ∈ bags N with sz (m+batch c) ≤ N, z ^ sz m * f (m+batch c)

lemma mark (z : ℝ) (N : ℕ) (g f : Bag → ℝ) (h0 : g 0 = 0)
    (ha : ∀ x y, g (x+y) = g x + g y) :
    Z z N (fun m => g m * f m) =
    ∑ c ∈ full N, g {c.1} * z ^ sz (batch c) * leave z N c f := by
  have e := mark_raw N g (fun m => z^sz m * f m) h0 ha
  unfold Z
  conv => lhs; arg 2; ext m; rw [mul_left_comm]
  rw [e]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [leave, mul_assoc, Finset.mul_sum _ _ (z^_)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [sz_add, pow_add]
  ring

/-! ## Counting by size and listing the small trees -/

noncomputable def treeCount (n : ℕ) : ℕ :=
  #{t ∈ trees n | t.n = n}

noncomputable def bagCount (n : ℕ) : ℕ :=
  #{m ∈ bags n | sz m = n}

lemma tree_fiber (h : M ≤ N) :
    #{t ∈ trees N | t.n = M} = treeCount M := by
  unfold treeCount
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_trees]
  omega

lemma bag_fiber (h : M ≤ N) :
    #{m ∈ bags N | sz m = M} = bagCount M := by
  unfold bagCount
  apply congrArg Finset.card
  ext m
  simp only [mem_filter, mem_bags]
  omega

lemma by_size (N : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ trees N, f t.n = ∑ i ∈ range (N+1), (treeCount i : ℝ) * f i := by
  have h : ∀ t ∈ trees N, t.n ∈ range (N+1) := fun _ ht =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_trees.mp ht))
  rw [← Finset.sum_fiberwise_of_maps_to' h f]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_const, tree_fiber (Nat.le_of_lt_succ (mem_range.mp hn)), nsmul_eq_mul]

lemma sum_sizes (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ m ∈ bags N, f (sz m)) + f 1 = f 0 + 2 * ∑ t ∈ trees N, f t.n := by
  rw [sum_bags, sz_zero, sum_circuits]
  have hs := sum_trees hN (fun x => f (sizeC x))
  simp only [sz_parts, dual_size]
  change (∑ t ∈ trees N, f t.n) = f 1 + _ at hs
  unfold Tree.n at hs ⊢
  linarith

lemma counts_link (n : ℕ) :
    (bagCount n : ℝ) + (if 1 = n then 1 else 0) =
      (if 0 = n then 1 else 0) + 2 * (treeCount n : ℝ) := by
  have h := sum_sizes (N := n+1) (by omega) (fun i => if i = n then 1 else 0)
  simp only [Finset.sum_boole, bag_fiber (Nat.le_succ n), tree_fiber (Nat.le_succ n)] at h
  exact h

lemma treeCount_zero : treeCount 0 = 0 := by
  rw [treeCount, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro t ht
  exact t.npos.ne' (mem_filter.mp ht).2

lemma tree_single (t : Tree) (h : t.n ≤ 1) : t = tip := by
  apply Subtype.ext
  apply (tag_unit t.c).mp
  have h₁ : tag t.c ≠ some true := fun e =>
    (by have := ((parts_many _).mpr e).trans ((card_bound _).trans ((sz_parts t.c).le.trans h)); omega)
  have h₂ : tag t.c ≠ some false := t.property
  rcases he : tag t.c with _ | (_ | _) <;> first | rfl | exact (h₁ he).elim | exact (h₂ he).elim

lemma treeCount_one : treeCount 1 = 1 := by
  rw [treeCount, Finset.card_eq_one]
  refine ⟨tip, ?_⟩
  ext t
  rw [mem_filter, mem_trees, mem_singleton]
  exact ⟨fun h => tree_single t h.1, fun h => h.symm ▸ (show tip.n ≤ 1 ∧ tip.n = 1 from ⟨le_rfl,rfl⟩)⟩

lemma shifted_count (n : ℕ) (r : Bag) :
    ∑ m ∈ bags n with sz (m+r) ≤ n,
      (if sz (m+r) = n then (1:ℝ) else 0) =
      if sz r ≤ n then (bagCount (n-sz r) : ℝ) else 0 := by
  rw [Finset.sum_boole]
  by_cases h : sz r ≤ n
  · rw [whenTrue h, ← bag_fiber (Nat.sub_le n (sz r))]
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext m
    simp only [mem_filter, mem_bags, sz_add]
    omega
  · rw [whenFalse h, Nat.cast_eq_zero, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
    intro m hm
    have := (mem_filter.mp hm).2
    rw [sz_add] at this
    omega

lemma weight_count (n : ℕ) :
    (∑ m ∈ bags n, (sz m:ℝ) * (if sz m = n then 1 else 0)) =
      (n:ℝ) * bagCount n := by
  rw [← bag_fiber (le_refl n), ← Finset.sum_boole]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split
  · rename_i e
    rw [e]
  · simp

noncomputable def contribution (n i : ℕ) :=
  (treeCount i:ℝ) * ∑ j ∈ range n, (i:ℝ) *
    (if (j+1)*i ≤ n then (bagCount (n-(j+1)*i) : ℝ) else 0)

lemma count_recurrence (n : ℕ) :
    (n:ℝ) * bagCount n = ∑ i ∈ range (n+1), contribution n i := by
  have h := mark_raw n (fun m => (sz m:ℝ)) (fun m => if sz m = n then 1 else 0)
    (by simp [sz_zero]) (fun m r => by simp only [sz_add, Nat.cast_add])
  rw [weight_count] at h
  simp only [shifted_count, sz_single, sz_batch, mult, full, Finset.sum_product] at h
  rw [h]
  exact by_size n (fun i => ∑ j ∈ range n, (i:ℝ) *
    (if (j+1)*i ≤ n then (bagCount (n-(j+1)*i) : ℝ) else 0))

lemma counts0 : (treeCount 0 : ℝ) = 0 ∧ (bagCount 0 : ℝ) = 1 := by
  have h := counts_link 0
  norm_num [treeCount_zero] at h ⊢
  exact h

lemma counts1 : (treeCount 1 : ℝ) = 1 ∧ (bagCount 1 : ℝ) = 1 := by
  have h := counts_link 1
  norm_num [treeCount_one] at h ⊢
  exact_mod_cast (show (bagCount 1:ℝ) = 1 by linarith)

lemma counts2 : (treeCount 2 : ℝ) = 1 ∧ (bagCount 2 : ℝ) = 2 := by
  have h := counts_link 2
  norm_num at h
  have e := count_recurrence 2
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1] at e
  constructor <;> linarith

lemma counts3 : (treeCount 3 : ℝ) = 2 ∧ (bagCount 3 : ℝ) = 4 := by
  have h := counts_link 3
  norm_num at h
  have e := count_recurrence 3
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2] at e
  constructor <;> linarith

lemma counts4 : (treeCount 4 : ℝ) = 5 ∧ (bagCount 4 : ℝ) = 10 := by
  have h := counts_link 4
  norm_num at h
  have e := count_recurrence 4
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts5 : (treeCount 5 : ℝ) = 12 ∧ (bagCount 5 : ℝ) = 24 := by
  have h := counts_link 5
  norm_num at h
  have e := count_recurrence 5
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts6 : (treeCount 6 : ℝ) = 33 ∧ (bagCount 6 : ℝ) = 66 := by
  have h := counts_link 6
  norm_num at h
  have e := count_recurrence 6
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts7 : (treeCount 7 : ℝ) = 90 ∧ (bagCount 7 : ℝ) = 180 := by
  have h := counts_link 7
  norm_num at h
  have e := count_recurrence 7
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts8 : (treeCount 8 : ℝ) = 261 ∧ (bagCount 8 : ℝ) = 522 := by
  have h := counts_link 8
  norm_num at h
  have e := count_recurrence 8
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts9 : (treeCount 9 : ℝ) = 766 ∧ (bagCount 9 : ℝ) = 1532 := by
  have h := counts_link 9
  norm_num at h
  have e := count_recurrence 9
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8] at e
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma counts10 : (treeCount 10 : ℝ) = 2312 ∧ (bagCount 10 : ℝ) = 4624 := by
  have h := counts_link 10
  norm_num at h
  have e := count_recurrence 10
  norm_num [contribution, Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8, counts9] at e
  constructor <;> linarith

def rawSmall : List Net := [
  .unit,
  (.ser .unit .unit),
  (.ser .unit (.par .unit .unit)),
  (.ser (.ser .unit .unit) .unit),
  (.ser (.par .unit .unit) (.par .unit .unit)),
  (.ser .unit (.par (.par .unit .unit) .unit)),
  (.ser .unit (.par .unit (.ser .unit .unit))),
  (.ser (.ser .unit .unit) (.par .unit .unit)),
  (.ser (.ser (.ser .unit .unit) .unit) .unit),
  (.ser (.par .unit .unit) (.par (.par .unit .unit) .unit)),
  (.ser (.par .unit .unit) (.par .unit (.ser .unit .unit))),
  (.ser .unit (.par (.par (.par .unit .unit) .unit) .unit)),
  (.ser .unit (.par (.par .unit .unit) (.ser .unit .unit))),
  (.ser .unit (.par .unit (.ser .unit (.par .unit .unit)))),
  (.ser .unit (.par .unit (.ser (.ser .unit .unit) .unit))),
  (.ser (.ser .unit (.par .unit .unit)) (.par .unit .unit)),
  (.ser .unit (.par (.ser .unit .unit) (.ser .unit .unit))),
  (.ser (.ser .unit .unit) (.par (.par .unit .unit) .unit)),
  (.ser (.ser .unit .unit) (.par .unit (.ser .unit .unit))),
  (.ser (.ser (.ser .unit .unit) .unit) (.par .unit .unit)),
  (.ser (.ser (.ser (.ser .unit .unit) .unit) .unit) .unit)]

def asTree (a : Net) : Tree :=
  match a with
  | .ser u v => ⟨cl (.ser u v), show some true ≠ some false by decide⟩
  | _ => tip

def smallTrees := rawSmall.map asTree

def pRat (t : Tree) : ℚ :=
  (Quotient.lift Net.res (fun _ _ h => same_res h) t.c)⁻¹

def rowRat (r : Row) : ℚ := (r.2.1:ℚ) / r.2.2

def fingerprint (t : Tree) := (t.n, pRat t, (parts t.c).card)

set_option maxHeartbeats 1800000 in
lemma small_nodup : smallTrees.Nodup := by
  apply List.Nodup.of_map fingerprint
  decide +kernel

lemma small_rows : smallTrees.map (fun t => (t.n, pRat t)) =
    rows.map (fun r => (r.1, rowRat r)) := by decide +kernel

lemma small_bound : ∀ t ∈ smallTrees, t.n ≤ 5 := by decide +kernel

lemma all_small : smallTrees.toFinset = trees 5 := by
  apply Finset.eq_of_subset_of_card_le
  · exact fun t h => mem_trees.mpr (small_bound t (List.mem_toFinset.mp h))
  · rw [List.toFinset_card_of_nodup small_nodup, show smallTrees.length = 21 by decide]
    have he := by_size 5 (fun _ => 1)
    norm_num [Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5] at he
    exact le_of_eq (by exact_mod_cast he)

lemma pRat_real (t : Tree) : (pRat t : ℝ) = t.p := by
  rw [← t.inv_r, Tree.r, pRat, Rat.cast_inv]
  congr 1
  induction t.c using Quotient.inductionOn
  rfl

lemma small_sum (f : ℕ → ℝ → ℝ) :
    (∑ t ∈ trees 5, f t.n t.p) = (rows.map (fun r => f r.1 (rowRat r))).sum := by
  rw [← all_small, List.sum_toFinset _ small_nodup]
  have e := congrArg (List.map (fun r : ℕ × ℚ => f r.1 r.2)) small_rows
  simp only [List.map_map, Function.comp_def, pRat_real] at e
  rw [e]

end

section
variable {M N : ℕ} {z : ℝ} {s : Finset Cycle} {f g : Bag → ℝ}

/- Finite cycle expansion. Marking a component turns the factorial denominator
   into the factorial for the remaining number of cycles. -/
noncomputable def D (z : ℝ) (s : Finset Cycle) (f : Bag → ℝ) (m : Bag) :=
  ∑ c ∈ s, z ^ sz (batch c) / (mult c:ℝ) * f (m+batch c)

noncomputable def D₁ (z : ℝ) (s : Finset Cycle) (f : Bag → ℝ) (m : Bag) :=
  ∑ c ∈ s, z ^ sz (batch c) * f (m+batch c)

noncomputable def walk (z : ℝ) (s : Finset Cycle) : ℕ → (Bag → ℝ) → Bag → ℝ
  | 0, f => f
  | n+1, f => D z s (walk z s n f)

noncomputable def expo (z : ℝ) (s : Finset Cycle) (d : ℕ) (f : Bag → ℝ) :=
  ∑ i ∈ range (d+1), walk z s i f 0 / (Nat.factorial i:ℝ)

lemma mult_pos (c : Cycle) : (0:ℝ) < mult c := Nat.cast_pos.mpr (Nat.succ_pos _)

lemma D_comm (z : ℝ) (s : Finset Cycle) (f : Bag → ℝ) :
    D₁ z s (D z s f) = D z s (D₁ z s f) := by
  funext m
  simp only [D, D₁, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [add_right_comm m, mul_left_comm]

lemma walk_comm (z : ℝ) (s : Finset Cycle) (n : ℕ) (f : Bag → ℝ) :
    D₁ z s (walk z s n f) = walk z s n (D₁ z s f) := by
  induction n
  · rfl
  · rename_i n ih
    rw [walk, D_comm, ih, walk]

noncomputable def timesK (f : Bag → ℝ) (m : Bag) := (m.card:ℝ) * f m

lemma D_card (z : ℝ) (s : Finset Cycle) (f : Bag → ℝ) (m : Bag) :
    D z s (timesK f) m = m.card * D z s f m + D₁ z s f m := by
  simp only [D, D₁, timesK, Multiset.card_add, Nat.cast_add, card_batch,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h := mult_pos c
  field_simp

lemma D_linear (z : ℝ) (s : Finset Cycle) (f g : Bag → ℝ) (v : ℝ) (m : Bag) :
    D z s (fun x => f x + v * g x) m = D z s f m + v * D z s g m := by
  simp only [D, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

lemma walk_mark (z : ℝ) (s : Finset Cycle) (n : ℕ) (f : Bag → ℝ) :
    walk z s (n+1) (timesK f) =
      fun m => timesK (walk z s (n+1) f) m + ((n:ℝ)+1) * walk z s n (D₁ z s f) m := by
  induction n
  · funext m
    simp only [walk, D_card, Nat.cast_zero, zero_add, one_mul, timesK]
  · rename_i n ih
    funext m
    rw [walk, ih, D_linear, D_card, walk_comm]
    simp only [timesK, walk, Nat.cast_add, Nat.cast_one]
    ring

noncomputable def per (f : Bag → ℝ) (m : Bag) := f m / (m.card:ℝ)

lemma timesK_per (f : Bag → ℝ) (m : Bag) (h : m ≠ 0) :
    timesK (per f) m = f m := by
  have hh := Nat.cast_pos (α := ℝ) |>.mpr (Multiset.card_pos.mpr h)
  exact mul_div_cancel₀ _ hh.ne'

lemma add_batch_ne (m : Bag) (c : Cycle) : m+batch c ≠ 0 := by
  apply Multiset.card_pos.mp
  rw [Multiset.card_add, card_batch]
  exact Nat.add_pos_right _ (Nat.succ_pos _)

lemma walk_extra (z : ℝ) (s : Finset Cycle) (n : ℕ) (f : Bag → ℝ) :
    walk z s (n+1) (timesK (per f)) = walk z s (n+1) f := by
  induction n
  · funext m
    simp only [walk, D, timesK_per _ _ (add_batch_ne _ _)]
  · rename_i n ih
    simpa only [walk] using congrArg (D z s) ih

lemma expo_step (z : ℝ) (s : Finset Cycle) (d : ℕ) (f : Bag → ℝ) :
    expo z s (d+1) f = f 0 + expo z s d (D₁ z s (per f)) := by
  rw [expo, Finset.sum_range_succ', expo, add_comm]
  simp only [show walk z s 0 f = f by rfl, Nat.factorial_zero, Nat.cast_one, div_one]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← walk_extra, walk_mark, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [timesK, Multiset.card_zero, Nat.cast_zero, zero_mul, zero_add]
  exact mul_div_mul_left _ _ (by positivity)

lemma Z_step (z : ℝ) (N : ℕ) (f : Bag → ℝ) :
    Z z N f = f 0 + ∑ c ∈ full N, z^sz (batch c) * leave z N c (per f) := by
  have e := mark z N (fun m => (m.card:ℝ)) (per f) (by simp)
    (fun x y => by simp [Multiset.card_add])
  simp only [Multiset.card_singleton, Nat.cast_one, one_mul] at e
  rw [← e]
  simp only [Z, sum_bags, sz_zero, pow_zero, one_mul, Multiset.card_zero, Nat.cast_zero,
    zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  exact congrArg (z^sz (parts x) * ·) (timesK_per f _ (parts_ne_zero x)).symm

lemma Z_D₁ (z : ℝ) (N : ℕ) (s : Finset Cycle) (f : Bag → ℝ) :
    Z z N (D₁ z s f) = ∑ c ∈ s, z^sz (batch c) * Z z N (fun m => f (m+batch c)) := by
  simp only [Z, D₁, Finset.mul_sum, mul_left_comm]
  rw [Finset.sum_comm]

lemma leave_full (z : ℝ) (N : ℕ) (c : Cycle)
    (h : ∀ m, N < sz m → f m = 0) :
    leave z N c (per f) = Z z N (fun m => per f (m+batch c)) := by
  rw [leave, Finset.sum_filter, Z]
  refine Finset.sum_congr rfl fun m hm => ?_
  split
  · rfl
  · rename_i he
    simp [per, h _ (lt_of_not_ge he)]

lemma expo_eq (z : ℝ) (N d : ℕ) (f : Bag → ℝ)
    (hs : ∀ m, N < sz m → f m = 0)
    (hk : ∀ m : Bag, d < m.card → f m = 0) :
    expo z (full N) d f = Z z N f := by
  induction d generalizing f
  · rw [Z_step]
    have h : ∀ c, leave z N c (per f) = 0 := by
      intro c
      refine Finset.sum_eq_zero fun m hm => ?_
      simp [per, hk _ (Multiset.card_pos.mpr (add_batch_ne m c))]
    simp [expo, walk, h]
  · rename_i d ih
    rw [Z_step, expo_step, ih (D₁ z (full N) (per f)), Z_D₁]
    · simp only [leave_full _ N _ hs]
    · intro m hm
      refine Finset.sum_eq_zero fun c hc => ?_
      have h : N < sz (m+batch c) := by rw [sz_add]; omega
      simp [per, hs _ h]
    · intro m hm
      refine Finset.sum_eq_zero fun c hc => ?_
      have h : d+1 < (m+batch c).card := by
        rw [Multiset.card_add, card_batch, mult]
        omega
      simp [per, hk _ h]

lemma in_full {c : Cycle} (h : sz (batch c) ≤ N) : c ∈ full N := by
  rw [sz_batch] at h
  have hm : 1 ≤ mult c := Nat.succ_pos _
  have hn := c.1.npos
  exact mem_product.mpr ⟨mem_trees.mpr ((Nat.le_mul_of_pos_left _ hm).trans h),
    mem_range.mpr ((Nat.le_mul_of_pos_right _ hn).trans h)⟩

lemma leave_nonneg (hz : 0 ≤ z) (hf : ∀ m, 0 ≤ f m) (N : ℕ) (c : Cycle) :
    0 ≤ leave z N c f := by
  exact Finset.sum_nonneg (fun m hm => mul_nonneg (pow_nonneg hz _) (hf _))

lemma leave_le (hz : 0 ≤ z) (hf : ∀ m, 0 ≤ f m) (N : ℕ) (c : Cycle) :
    leave z N c f ≤ Z z N (fun m => f (m+batch c)) := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))

lemma le_leave (hz : 0 ≤ z) (hf : ∀ m, 0 ≤ f m) {c : Cycle}
    (h : M + sz (batch c) ≤ N) :
    Z z M (fun m => f (m+batch c)) ≤ leave z N c f := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))
  intro m hm
  rw [mem_filter, mem_bags, sz_add]
  have := mem_bags.mp hm
  omega

lemma expo_le (hz : 0 ≤ z) (hs : ∀ c ∈ s, sz (batch c) ≤ M)
    (d : ℕ) (hf : ∀ m, 0 ≤ f m) : expo z s d f ≤ Z z (d*M) f := by
  induction d generalizing f
  · rw [Z_step]
    simp only [expo, zero_add, range_one, Finset.sum_singleton, walk, Nat.factorial_zero, Nat.cast_one, div_one]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun c hc => ?_)
    exact mul_nonneg (pow_nonneg hz _) (leave_nonneg hz
      (fun m => div_nonneg (hf _) (by positivity)) _ _)
  · rename_i d ih
    have hp : ∀ m, 0 ≤ per f m := fun m => div_nonneg (hf _) (by positivity)
    rw [expo_step, Z_step, Nat.succ_mul]
    apply add_le_add_right
    have hv : ∀ m, 0 ≤ D₁ z s (per f) m := fun m =>
      Finset.sum_nonneg fun c _ => mul_nonneg (pow_nonneg hz _) (hp _)
    apply le_trans (ih hv)
    rw [Z_D₁]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := s) ?_
      (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (leave_nonneg hz hp _ _)))
    · refine Finset.sum_le_sum fun c hc => ?_
      exact mul_le_mul_of_nonneg_left (le_leave hz hp (Nat.add_le_add_left (hs c hc) _))
        (pow_nonneg hz _)
    · exact fun c hc => in_full ((hs c hc).trans (by omega))

lemma walk_mono (hz : 0 ≤ z) (s : Finset Cycle) (n : ℕ) (h : ∀ m, f m ≤ g m)
    (m : Bag) : walk z s n f m ≤ walk z s n g m := by
  induction n generalizing m
  · exact h m
  · rename_i n ih
    rw [walk, walk, D, D]
    exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (ih _)
      (div_nonneg (pow_nonneg hz _) (mult_pos c).le)

lemma expo_mono (hz : 0 ≤ z) (s : Finset Cycle) (d : ℕ) (h : ∀ m, f m ≤ g m) :
    expo z s d f ≤ expo z s d g := by
  exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right (walk_mono hz s i h _)
    (Nat.cast_nonneg _)

noncomputable def logSum (z : ℝ) (N : ℕ) :=
  ∑ c ∈ full N, z ^ sz (batch c) / (mult c:ℝ)

noncomputable def W (z : ℝ) (N : ℕ) := Z z N (fun _ => 1)

lemma walk_const (z : ℝ) (N n : ℕ) (m : Bag) :
    walk z (full N) n (fun _ => 1) m = logSum z N ^ n := by
  induction n generalizing m
  · simp [walk]
  · rename_i n ih
    simp only [walk, D, ih]
    rw [pow_succ', logSum, Finset.sum_mul]

lemma W_upper (hz : 0 ≤ z) (N : ℕ) : W z N ≤ Real.exp (logSum z N) := by
  let f : Bag → ℝ := fun m => if sz m ≤ N then 1 else 0
  have h : W z N = Z z N f := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [f, whenTrue (mem_bags.mp hm)]
  have hs : ∀ m, N < sz m → f m = 0 := fun m hm => whenFalse (not_le.mpr hm)
  have hk : ∀ m : Bag, N < m.card → f m = 0 :=
    fun m hm => hs m (hm.trans_le (card_bound _))
  rw [h, ← expo_eq z N N f hs hk]
  refine le_trans (expo_mono hz (full N) N (g := fun _ => 1) ?_) ?_
  · intro m
    unfold f
    split <;> norm_num
  · simp only [expo, walk_const]
    apply Real.sum_le_exp_of_nonneg
    exact Finset.sum_nonneg fun c _ => div_nonneg (pow_nonneg hz _) (mult_pos c).le

lemma W_lower (hz : 0 ≤ z) (N d : ℕ) :
    ∑ i ∈ range (d+1), logSum z N ^ i / (Nat.factorial i:ℝ) ≤ W z (d*(N*N)) := by
  have h : ∀ c ∈ full N, sz (batch c) ≤ N*N := by
    intro c hc
    rw [sz_batch]
    exact Nat.mul_le_mul (mem_range.mp (mem_product.mp hc).2)
      (mem_trees.mp (mem_product.mp hc).1)
  simpa only [W, expo, walk_const] using expo_le hz h d (f := fun _ => 1) (fun _ => zero_le_one)

lemma logSum_upper (hz : 0 ≤ z) (hw : ∀ n, W z n ≤ 2) (N : ℕ) :
    logSum z N < 693148/10^6 := by
  by_contra! h
  have he : (2:ℝ) < ∑ i ∈ range (10+1), ((693148:ℝ)/10^6)^i / (Nat.factorial i:ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (not_le.mpr he) (le_trans ?_ ((W_lower hz N 10).trans (hw _)))
  exact Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h _) (Nat.cast_nonneg _)

lemma exp_low_test : Real.exp (693147/10^6) < 2 - 1/10^7 := by
  have h := le_trans (le_abs_self _) (Real.exp_bound
    (show |(693147:ℝ)/10^6| ≤ 1 by norm_num) (show 0 < 12 by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma logSum_lower (hz : 0 ≤ z) (h : 2 - 1/10^7 ≤ W z N) :
    693147/10^6 < logSum z N := by
  exact Real.exp_lt_exp.mp (exp_low_test.trans_le (h.trans (W_upper hz N)))

end

section
variable {M N : ℕ} {z w : ℝ} {m : Bag} {t : Tree}

/-! ## Bounds for the mass at fixed z -/

noncomputable def Fmass (z : ℝ) (N : ℕ) := ∑ t ∈ trees N, z ^ t.n
noncomputable def Qmass (z : ℝ) (N : ℕ) := ∑ x ∈ cset N, z ^ sizeC x
noncomputable def Bmass (z : ℝ) (N : ℕ) := ∑ t ∈ trees N, (t.n:ℝ) * z ^ t.n

lemma W_eq (z : ℝ) (N : ℕ) : W z N = 1 + Qmass z N := by
  simp only [W, Z, sum_bags, sz_zero, pow_zero, mul_one, sz_parts, Qmass]

lemma Fmass_eq (z : ℝ) (hN : 1 ≤ N) : 2*Fmass z N = Qmass z N + z := by
  have h := sum_sizes hN (fun n => z^n)
  rw [sum_bags, sz_zero, pow_zero, pow_one] at h
  simp only [sz_parts] at h
  unfold Fmass Qmass
  linarith

noncomputable def repLog (w : ℝ) (d : ℕ) :=
  ∑ j ∈ range d, w^(j+2) / ((j:ℝ)+2)

lemma logSum_split (z : ℝ) (N : ℕ) :
    logSum z (N+1) = Fmass z (N+1) +
      ∑ t ∈ trees (N+1), repLog (z^t.n) N := by
  rw [logSum, full, Finset.sum_product, Fmass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_range_succ', add_comm, repLog]
  simp only [sz_batch, mult, zero_add, one_mul, Nat.cast_one, div_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_comm _ t.n, pow_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  ring

lemma repLog_pos (hw : 0 ≤ w) (N : ℕ) : 0 ≤ repLog w N := by
  exact Finset.sum_nonneg fun j _ => by positivity

lemma repLog_mono (hz : 0 ≤ z) (h : z ≤ w) (hd : M ≤ N) :
    repLog z M ≤ repLog w N := by
  have hw := hz.trans h
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (range_mono hd) ?_)
  · exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hz h _) (by positivity)
  · exact fun i _ _ => by positivity

lemma geo_upper (hw : 0 ≤ w) (h : w < 1) (n : ℕ) :
    (∑ i ∈ range n, w^i) ≤ 1 / (1-w) := by
  rw [le_div_iff₀ (sub_pos.mpr h), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hw _)

lemma repLog_upper (hw : 0 ≤ w) (h : w < 1) (d n : ℕ) :
    repLog w n ≤ repLog w d + w ^ (d+2) / (2*(1-w)) := by
  apply le_trans (repLog_mono hw le_rfl (Nat.le_add_left n d))
  rw [repLog, Finset.sum_range_add, repLog]
  apply add_le_add_right
  apply le_trans (b := (w^(d+2)/2) * ∑ j ∈ range n, w^j)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [show d+j+2 = d+2+j by omega, pow_add, div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) le_rfl (by norm_num)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · apply le_trans (mul_le_mul_of_nonneg_left (geo_upper hw h n) (by positivity))
    apply le_of_eq
    rw [div_mul_div_comm, mul_one]

noncomputable def leftZ : ℝ := 2808319 / 10^7
noncomputable def rightZ : ℝ := 280834 / 10^6
noncomputable def stub (z : ℝ) (n : ℕ) := repLog (z^n) (20/n-1)
noncomputable def topStub (z : ℝ) (n : ℕ) :=
  stub z n + (z^n)^(20/n-1+2) / (2*(1-z^n))
noncomputable def remRate (z : ℝ) := z^11/(2*(1-z^11))

lemma left_pos : 0 < leftZ := by norm_num [leftZ]
lemma z_order : leftZ < rightZ := by norm_num [leftZ, rightZ]
lemma right_half : rightZ < 1/2 := by norm_num [rightZ]
lemma right_one : rightZ < 1 := by norm_num [rightZ]
lemma left_one : leftZ < 1 := z_order.trans right_one

set_option maxHeartbeats 6000000 in
lemma left_test : (1+leftZ)/2 + (∑ t ∈ trees 10, topStub leftZ t.n) +
    remRate leftZ * ((1+leftZ)/2) < 693147/10^6 := by
  rw [by_size 10 (topStub leftZ)]
  norm_num [Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8, counts9, counts10,
    stub, topStub, remRate, repLog, leftZ]

set_option maxHeartbeats 6000000 in
lemma right_test : 693148/10^6 < (1-1/10^7+rightZ)/2 +
    ∑ t ∈ trees 10, stub rightZ t.n := by
  rw [by_size 10 (stub rightZ)]
  norm_num [Finset.sum_range_succ, counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8, counts9, counts10,
    stub, repLog, rightZ]

lemma left_tail (hz : 0 ≤ z) (hl : z ≤ leftZ) (ht : 11 ≤ t.n) (n : ℕ) :
    repLog (z ^ t.n) n ≤ remRate leftZ * z^t.n := by
  have hh : z^t.n ≤ leftZ^11 :=
    (pow_le_pow_left₀ hz hl _).trans (pow_le_pow_of_le_one left_pos.le left_one.le ht)
  have hu : leftZ^11 < 1 := pow_lt_one₀ left_pos.le left_one (by decide)
  have hp := pow_nonneg hz t.n
  apply le_trans (repLog_upper hp (hh.trans_lt hu) 0 n)
  rw [show repLog (z^t.n) 0 = 0 by simp [repLog], zero_add, remRate,
    div_mul_eq_mul_div, sq]
  apply div_le_div₀ (mul_nonneg (pow_nonneg left_pos.le _) hp)
    (mul_le_mul_of_nonneg_right hh hp) (by linarith)
  linarith

lemma left_repeat (hz : 0 ≤ z) (hl : z ≤ leftZ) (hN : 10 ≤ N) (d : ℕ) :
    (∑ t ∈ trees N, repLog (z^t.n) d) ≤
      (∑ t ∈ trees 10, topStub leftZ t.n) + remRate leftZ * Fmass z N := by
  rw [← Finset.sum_sdiff (trees_mono hN), add_comm, Fmass, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun t ht => ?_
    have h := pow_lt_one₀ left_pos.le left_one t.npos.ne'
    exact (repLog_mono (pow_nonneg hz _) (pow_le_pow_left₀ hz hl t.n) le_rfl).trans
      (repLog_upper (pow_nonneg left_pos.le _) h (20/t.n-1) d)
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := trees N \ trees 10) sdiff_subset ?_)
    · refine Finset.sum_le_sum fun t ht => left_tail hz hl ?_ d
      exact lt_of_not_ge (fun he => (mem_sdiff.mp ht).2 (mem_trees.mpr he))
    · intro t ht hn
      unfold remRate
      have hm := left_pos
      have h := sub_pos.mpr (pow_lt_one₀ hm.le left_one (show 11 ≠ 0 by decide))
      positivity

lemma above_left (hz : 0 ≤ z) (hN : 20 ≤ N)
    (hl : 1-1/10^7 ≤ Qmass z N) (hu : Qmass z N ≤ 1) : leftZ < z := by
  by_contra! h
  cases N
  · omega
  rename_i n
  have he := logSum_lower hz (N := n+1) (by rw [W_eq]; linarith)
  rw [logSum_split] at he
  have ht := left_repeat hz h (show 10 ≤ n+1 by omega) n
  have hf : Fmass z (n+1) ≤ (1+leftZ)/2 := by
    linarith [Fmass_eq z (show 1 ≤ n+1 by omega)]
  have hp : 0 ≤ remRate leftZ := by norm_num [remRate, leftZ]
  linarith [mul_le_mul_of_nonneg_left hf hp, left_test]

lemma below_right (hz : 0 ≤ z) (hN : 20 ≤ N)
    (hl : 1-1/10^7 ≤ Qmass z N) (hu : ∀ n, Qmass z n ≤ 1) : z < rightZ := by
  by_contra! h
  cases N
  · omega
  rename_i n
  have he := logSum_upper hz (fun k => by rw [W_eq]; linarith [hu k]) (n+1)
  rw [logSum_split] at he
  have hf : (1-1/10^7+rightZ)/2 ≤ Fmass z (n+1) := by
    linarith [Fmass_eq z (show 1 ≤ n+1 by omega)]
  have ht : (∑ t ∈ trees 10, stub rightZ t.n) ≤
    ∑ t ∈ trees (n+1), repLog (z^t.n) n := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (trees_mono (show 10 ≤ n+1 by omega)) (fun _ _ _ => repLog_pos (by positivity) _))
    refine Finset.sum_le_sum fun t ht => ?_
    have hr := (left_pos.trans z_order).le
    have hd : 20/t.n ≤ 20 := Nat.div_le_self _ _
    exact repLog_mono (pow_nonneg hr _) (pow_le_pow_left₀ hr h _) (by omega)
  linarith [right_test]

end

section
variable {N M : ℕ} {z : ℝ} {t : Tree} {f : ℝ → ℝ}

/- Single copy and repeated copies in the marked sum. -/
noncomputable def rootSum (z : ℝ) (N : ℕ) (t : Tree) (f : ℝ → ℝ) :=
  ∑ x ∈ cset N with sizeC x + t.n ≤ N, z ^ sizeC x * f (res x + t.p)

noncomputable def extra (z : ℝ) (N : ℕ) (t : Tree) (f : ℝ → ℝ) :=
  ∑ j ∈ range (N-1), (z ^ t.n) ^ (j+2) *
    leave z N (t,j+1) (fun m => f (ohm m))

noncomputable def forest (z : ℝ) (N : ℕ) (t : Tree) (f : ℝ → ℝ) :=
  z^t.n * rootSum z N t f + extra z N t f

lemma batch_single (t : Tree) : batch (t,0) = {t} := by
  simp [batch, mult]

lemma leave_single (z : ℝ) (ht : t ∈ trees N) (f : ℝ → ℝ) :
    leave z N (t,0) (fun m => f (ohm m)) = f t.p + rootSum z N t f := by
  rw [leave, Finset.sum_filter, sum_bags, rootSum, Finset.sum_filter]
  simp only [batch_single, sz_add, ohm_add, sz_single, ohm_single, sz_zero,
    zero_add, pow_zero, one_mul, whenTrue (mem_trees.mp ht), sz_parts, ohm_parts]

lemma sum_copies (z : ℝ) (hN : 1 ≤ N) (ht : t ∈ trees N) (f : ℝ → ℝ) :
    (∑ j ∈ range N, z ^ sz (batch (t,j)) * leave z N (t,j) (fun m => f (ohm m))) =
      z ^ t.n * f t.p + forest z N t f := by
  cases N
  · omega
  rename_i n
  rw [Finset.sum_range_succ', leave_single _ ht, forest, extra]
  simp only [Nat.add_sub_cancel, batch_single, sz_single]
  rw [mul_add, add_comm, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sz_batch, mult, Nat.mul_comm, pow_mul]

lemma mark_large (z : ℝ) (hN : 1 ≤ N) (g : Bag → ℝ) (f : ℝ → ℝ)
    (h0 : g 0 = 0) (ha : ∀ x y, g (x+y) = g x + g y) :
    (∑ x ∈ cset N with tag x = some true, z ^ sizeC x * (g (parts x) * f (res x))) =
      ∑ t ∈ trees N, g {t} * forest z N t f := by
  have h := mark z N g (fun m => f (ohm m)) h0 ha
  rw [Z, sum_bags, h0, zero_mul, mul_zero, zero_add, sum_circuits, full, Finset.sum_product] at h
  simp only [parts_dual, sz_single, ohm_single, sz_parts, ohm_parts] at h
  apply add_left_cancel (a := ∑ t ∈ trees N, z^t.n * (g {t} * f t.p))
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_copies z hN ht]
  ring

noncomputable def A (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ x ∈ cset N, z ^ sizeC x * f (res x)
noncomputable def P (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ t ∈ trees N, z^t.n * f t.p
noncomputable def C (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ x ∈ cset N with tag x = some true, z ^ sizeC x * f (res x)
noncomputable def Yraw (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ t ∈ trees N, z^t.n * ((t.n:ℝ) * f t.p)
noncomputable def Vraw (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ t ∈ trees N, z^t.n * ((t.n:ℝ) * f t.r)
noncomputable def total (z : ℝ) (N : ℕ) :=
  ∑ x ∈ cset N, z ^ sizeC x * ((sizeC x:ℝ) * res x)

lemma unit_res : res unitC = 1 := Rat.cast_one
lemma unit_size : sizeC unitC = 1 := rfl
lemma Tree.n_c (t : Tree) : sizeC t.c = t.n := rfl
lemma Tree.r_c (t : Tree) : res t.c = t.r := rfl

lemma V_eq (z : ℝ) (hN : 1 ≤ N) (f : ℝ → ℝ) :
    Vraw z N f = z * f 1 + ∑ t ∈ trees N, (t.n:ℝ) * forest z N t f := by
  have h := mark_large z hN (fun m => (sz m:ℝ)) f (by simp [sz_zero])
    (fun x y => by simp only [sz_add, Nat.cast_add])
  simp only [sz_single, sz_parts] at h
  have hv := sum_trees hN (fun x => z^sizeC x * ((sizeC x:ℝ) * f (res x)))
  simp only [unit_res, unit_size, pow_one, Nat.cast_one, one_mul, h] at hv
  exact hv

lemma B_eq (z : ℝ) (hN : 1 ≤ N) :
    Bmass z N = z + ∑ t ∈ trees N, (t.n:ℝ) * forest z N t one := by
  simpa only [Vraw, one, mul_one, one_mul, Bmass, mul_comm] using V_eq z hN one

lemma A_split (z : ℝ) (N : ℕ) (f : ℝ → ℝ) : A z N f = P z N f + C z N f := by
  rw [A, sum_circuits]
  simp only [dual_size, Tree.n_c, P, C, Tree.p]

lemma total_eq (z : ℝ) (hN : 1 ≤ N) :
    total z N = Yraw z N id + ∑ t ∈ trees N, (t.n:ℝ) * forest z N t id := by
  have h := mark_large z hN (fun m => (sz m:ℝ)) id (by simp [sz_zero])
    (fun x y => by simp only [sz_add, Nat.cast_add])
  simp only [sz_single, sz_parts, id_eq] at h
  rw [total, sum_circuits, h]
  simp only [dual_size, Tree.n_c, Yraw, Tree.p, id_eq]

lemma A_first (z : ℝ) (hN : 1 ≤ N) :
    A z N id = P z N id + ∑ t ∈ trees N, t.p * forest z N t one := by
  have h := mark_large z hN ohm one ohm_zero ohm_add
  simp only [ohm_single, ohm_parts, one, mul_one] at h
  rw [A_split]
  exact congrArg (P z N id + ·) h

lemma A_inv (z : ℝ) (N : ℕ) :
    A z N (fun x => x⁻¹) = A z N id := by
  have h := sum_dual N (fun x => z^sizeC x * res x)
  simpa only [A, id_eq, dual_size, dual_res] using h

lemma A_one (z : ℝ) (N : ℕ) : A z N one = Qmass z N := by
  simp [A, one, Qmass]

lemma P_one (z : ℝ) (N : ℕ) : P z N one = Fmass z N := by
  simp [P, one, Fmass]

lemma Yraw_one (z : ℝ) (N : ℕ) : Yraw z N one = Bmass z N := by
  simp [Yraw, one, Bmass, mul_comm]

lemma A_pos (hz : 0 ≤ z) (N : ℕ) :
    Positive (A z N) := by
  exact ⟨fun f h => Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg hz _) (h _),
    fun f g h => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (pow_nonneg hz _)⟩

lemma P_pos (hz : 0 ≤ z) (N : ℕ) :
    Positive (P z N) := by
  exact ⟨fun f h => Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg hz _) (h _),
    fun f g h => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (pow_nonneg hz _)⟩

lemma C_pos (hz : 0 ≤ z) (N : ℕ) :
    Positive (C z N) := by
  exact ⟨fun f h => Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg hz _) (h _),
    fun f g h => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (pow_nonneg hz _)⟩

lemma Fmass_pos (hz : 0 ≤ z) (N : ℕ) : 0 ≤ Fmass z N :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hz _
lemma Qmass_pos (hz : 0 ≤ z) (N : ℕ) : 0 ≤ Qmass z N :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hz _
lemma Bmass_pos (hz : 0 ≤ z) (N : ℕ) : 0 ≤ Bmass z N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _)

lemma A_nonneg (hz : 0 ≤ z) (N : ℕ) : 0 ≤ A z N id :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hz _) (cres_pos _).le
lemma P_nonneg (hz : 0 ≤ z) (N : ℕ) : 0 ≤ P z N id :=
  Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hz _) t.ppos.le

lemma Q_mono (hz : 0 ≤ z) (h : M ≤ N) : Qmass z M ≤ Qmass z N :=
  Finset.sum_le_sum_of_subset_of_nonneg (cset_mono h) (fun _ _ _ => pow_nonneg hz _)
lemma F_mono (hz : 0 ≤ z) (h : M ≤ N) : Fmass z M ≤ Fmass z N :=
  Finset.sum_le_sum_of_subset_of_nonneg (trees_mono h) (fun _ _ _ => pow_nonneg hz _)
lemma B_mono (hz : 0 ≤ z) (h : M ≤ N) : Bmass z M ≤ Bmass z N :=
  Finset.sum_le_sum_of_subset_of_nonneg (trees_mono h)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _))

lemma root_pos (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) (N : ℕ) (t : Tree) :
    0 ≤ rootSum z N t f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hz _) (hf _)
lemma extra_pos (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) (N : ℕ) (t : Tree) :
    0 ≤ extra z N t f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (pow_nonneg hz _) _)
    (leave_nonneg hz (fun _ => hf _) _ _)

lemma root_upper (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) (N : ℕ) (t : Tree) :
    rootSum z N t f ≤ A z N (fun x => f (x + t.p)) := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))

lemma root_lower (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) (h : M+t.n ≤ N) :
    A z M (fun x => f (x+t.p)) ≤ rootSum z N t f := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))
  exact fun x hx => mem_filter.mpr ⟨cset_mono (by omega) hx,
    (Nat.add_le_add_right (mem_cset.mp hx) _).trans h⟩

lemma forest_pos (hz : 0 ≤ z) (hf : ∀ x, 0 ≤ f x) (N : ℕ) (t : Tree) :
    0 ≤ forest z N t f := by
  exact add_nonneg (mul_nonneg (pow_nonneg hz _) (root_pos hz hf _ _)) (extra_pos hz hf _ _)

lemma root_one (hz : 0 ≤ z) (N : ℕ) (t : Tree) : rootSum z N t one ≤ Qmass z N := by
  rw [← A_one]
  exact root_upper hz (test_one false).pos _ _

lemma B_lower (hz : 0 ≤ z) (hN : 1 ≤ N) :
    z + Qmass z N * Bmass z N ≤ Bmass z (N+N) := by
  rw [B_eq z (show 1 ≤ N+N by omega), Bmass, Finset.mul_sum]
  apply add_le_add_right
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (trees_mono (Nat.le_add_right N N))
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (forest_pos hz (test_one false).pos _ _)))
  refine Finset.sum_le_sum fun t ht => ?_
  have h : Qmass z N ≤ rootSum z (N+N) t one := by
    rw [← A_one]
    exact root_lower hz (test_one false).pos (Nat.add_le_add_left (mem_trees.mp ht) _)
  rw [mul_left_comm, mul_comm (Qmass z N)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hz _)).trans
    (le_add_of_nonneg_right (extra_pos hz (test_one false).pos _ _))

lemma geom_two {w : ℝ} (hw : 0 ≤ w) (h : w < 1) (n : ℕ) :
    (∑ j ∈ range n, w^(j+2)) ≤ w^2/(1-w) := by
  simp only [pow_add, ← Finset.sum_mul]
  simpa only [div_mul_eq_mul_div, one_mul] using
    mul_le_mul_of_nonneg_right (geo_upper hw h n) (sq_nonneg w)

lemma geom_linear {w : ℝ} (hw : 0 ≤ w) (h : w ≤ 1/2) (n a : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+a)*w^j) ≤ 2*a+2 := by
  induction n generalizing a
  · simp
    positivity
  · rename_i n ih
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    have ht := mul_le_mul h (ih (a+1))
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    simp only [Finset.mul_sum, Nat.cast_succ] at ht
    have hh : (∑ x ∈ range n, ((x:ℝ)+1+a)*w^(x+1)) =
        ∑ x ∈ range n, w * (((x:ℝ)+(a+1))*w^x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [pow_succ]
      ring
    simp only [Nat.cast_succ, hh]
    linarith

lemma square_le_exp (n : ℕ) : (n:ℝ)^2 ≤ 2*2^n := by
  induction n
  · norm_num
  · rename_i n ih
    by_cases hn : 3 ≤ n
    · have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [Nat.cast_succ, pow_succ (2:ℝ)]
      nlinarith
    · have he : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases he with rfl|rfl|rfl <;> norm_num

lemma sq_weight (hz : 0 ≤ z) (hu : z ≤ 1/2) (n : ℕ) :
    (n:ℝ)^2 * z^n ≤ 2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu n) (sq_nonneg _))
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact square_le_exp n

lemma lin_weight (hz : 0 ≤ z) (hu : z ≤ 1/2) (n : ℕ) : (n:ℝ) * z^n ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu n) (Nat.cast_nonneg _))
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (@Nat.lt_two_pow_self n).le

lemma tree_half (hz : 0 ≤ z) (hu : z ≤ 1/2) (t : Tree) : z ^ t.n ≤ 1/2 := by
  exact (pow_le_of_le_one hz (hu.trans (by norm_num)) t.npos.ne').trans hu

lemma extra_one (hz : 0 ≤ z) (hu : z ≤ 1/2) (N : ℕ) (t : Tree) :
    extra z N t one ≤ (z ^ t.n)^2 / (1-z^t.n) * W z N := by
  have hh := (tree_half hz hu t).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hw : 0 ≤ W z N := by rw [W_eq]; exact add_nonneg zero_le_one (Qmass_pos hz _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (geom_two (pow_nonneg hz _) hh (N-1)) hw)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (leave_le hz (f := fun _ => 1) (fun _ => zero_le_one) _ _) (pow_nonneg (pow_nonneg hz _) _)

lemma W_nonneg (hz : 0 ≤ z) (N : ℕ) : 0 ≤ W z N := by
  rw [W_eq]
  exact add_nonneg zero_le_one (Qmass_pos hz _)

lemma extra_weight (hz : 0 ≤ z) (hu : z ≤ 1/2) (hw : W z N ≤ 2) (t : Tree) :
    (t.n:ℝ) * extra z N t one ≤ 4 * z^t.n := by
  have hx := tree_half hz hu t
  have hp := pow_nonneg hz t.n
  apply le_trans (mul_le_mul_of_nonneg_left (extra_one hz hu N t) (Nat.cast_nonneg _))
  have hr : z^t.n / (1-z^t.n) ≤ 2*z^t.n := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z^t.n)]
    nlinarith
  rw [sq, ← mul_div_assoc', ← mul_assoc, ← mul_assoc]
  apply le_trans (b := (1:ℝ) * (2*z^t.n) * 2)
  · exact mul_le_mul (mul_le_mul (lin_weight hz hu _) hr
      (div_nonneg hp (by linarith)) zero_le_one) hw (W_nonneg hz _) (by positivity)
  · exact le_of_eq (by ring)

lemma Fmass_le (hu : z ≤ 1/2) (hq : Qmass z N ≤ 1) :
    Fmass z N ≤ 1 := by
  cases N
  · have e : trees 0 = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun t ht => t.npos.not_ge (mem_trees.mp ht))
    simp [Fmass, e]
  · rename_i n
    linarith [Fmass_eq z (show 1 ≤ n+1 by omega)]

lemma B_upper (hz : 0 ≤ z) (hu : z ≤ 1/2) (hN : 1 ≤ N) (hq : Qmass z N ≤ 1) :
    (1-Qmass z N) * Bmass z N ≤ 5 := by
  have h : Bmass z N ≤ z + (Bmass z N * Qmass z N + 4 * Fmass z N) := by
    conv => lhs; rw [B_eq z hN]
    apply add_le_add_right
    rw [Bmass, Fmass, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [forest, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (root_one hz N t) (by positivity))
      (extra_weight hz hu (by rw [W_eq]; linarith) t)
  linarith [Fmass_le hu hq]

lemma Q_cont (N : ℕ) : Continuous (fun x : ℝ => Qmass x N) := by
  exact continuous_finsetSum _ (fun i _ => continuous_id.pow _)

lemma Q_zero (N : ℕ) : Qmass 0 N = 0 := by
  exact Finset.sum_eq_zero fun x hx => zero_pow (csize_pos x).ne'

lemma Q_half : Qmass (1/2) 2 = 1 := by
  have h := Fmass_eq (1/2) (show 1 ≤ 2 by decide)
  rw [Fmass, by_size 2 (fun i => ((1:ℝ)/2)^i)] at h
  norm_num [Finset.sum_range_succ, counts0, counts1, counts2] at h
  linarith

lemma pow_gap {x : ℝ} (hz : 0 ≤ z) (h : z ≤ x) (n : ℕ) :
    (x^n - z^n) * x ≤ (x-z) * ((n:ℝ) * x^n) := by
  have hx := hz.trans h
  induction n
  · simp
  · rename_i n ih
    have e := mul_le_mul_of_nonneg_right ih hx
    have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz h n)
      (mul_nonneg (sub_nonneg.mpr h) hx)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith

lemma F_gap {x : ℝ} (hz : 0 ≤ z) (h : z ≤ x) (N : ℕ) :
    (Fmass x N - Fmass z N) * x ≤ (x-z) * Bmass x N := by
  rw [Fmass, Fmass, Bmass, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht => pow_gap hz h t.n

lemma Q_gap {x : ℝ} (hz : 0 ≤ z) (h : z ≤ x) (hN : 1 ≤ N) :
    (Qmass x N - Qmass z N) * x ≤ 2 * ((x-z) * Bmass x N) := by
  have he := Fmass_eq x hN
  have hg := Fmass_eq z hN
  linarith [F_gap hz h N, congrArg (· * x) he, congrArg (· * x) hg,
    mul_nonneg (sub_nonneg.mpr h) (hz.trans h)]

lemma radius_max {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1/2 ∧ (∀ n, Qmass z n ≤ 1-δ) ∧
      ∀ y : ℝ, z < y → y ≤ 1/2 → ∃ n, 1-δ < Qmass y n := by
  let s := Set.Icc (0:ℝ) (1/2) ∩ ⋂ n : ℕ, {x : ℝ | Qmass x n ≤ 1-δ}
  have hs : IsCompact s := isCompact_Icc.inter_right
    (isClosed_iInter fun n => isClosed_le (Q_cont n) continuous_const)
  have h0 : (0:ℝ) ∈ s := by
    refine ⟨⟨le_rfl, by norm_num⟩, Set.mem_iInter.mpr fun n => ?_⟩
    change Qmass 0 n ≤ 1-δ
    rw [Q_zero]
    linarith
  obtain ⟨x, hx, hm⟩ := hs.exists_isGreatest ⟨_, h0⟩
  have hq : ∀ n, Qmass x n ≤ 1-δ := fun n => (Set.mem_iInter.mp hx.2) n
  refine ⟨x, hx.1.1, hx.1.2.lt_of_ne ?_, hq, ?_⟩
  · intro e
    have he := hq 2
    rw [e, Q_half] at he
    linarith
  · intro y hxy hy
    by_contra! hh
    exact hxy.not_ge (hm ⟨⟨hx.1.1.trans hxy.le,hy⟩, Set.mem_iInter.mpr (fun n => hh n)⟩)

lemma gap_small {x δ : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) (hu : x ≤ 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1/10^8) (hg : x-z ≤ δ^2/100)
    (hN : 20 ≤ N) (he : Qmass x N = 1-δ) : 1-2*δ ≤ Qmass z N := by
  have hp := hz.trans hx
  have hl : 1/5 < x := (show 1/5 < leftZ by norm_num [leftZ]).trans
    (above_left hp hN (by linarith) (by linarith))
  have h₁ := B_upper hp hu (show 1 ≤ N by omega) (by linarith)
  have h₂ := Q_gap hz hx (show 1 ≤ N by omega)
  have hb : δ * Bmass x N ≤ 5 := by rwa [he, sub_sub_cancel] at h₁
  by_contra! h
  have h₃ : δ/5 < (Qmass x N - Qmass z N) * x := by
    have h₄ : δ < Qmass x N - Qmass z N := by linarith
    nlinarith
  have h₅ := mul_lt_mul_of_pos_left (h₃.trans_le h₂) hd
  have h₆ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hx)
  nlinarith

lemma radius_near {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/10^8) :
    ∃ z : ℝ, leftZ < z ∧ z < rightZ ∧ (∀ n, Qmass z n ≤ 1-δ) ∧
      ∀ᶠ n in atTop, 1-2*δ ≤ Qmass z n := by
  obtain ⟨r, hr, hr', hq, hm⟩ := radius_max hd (by linarith)
  let y := min (1/2) (r+δ^2/100)
  have hy : r < y := lt_min hr' (lt_add_of_pos_right _ (by positivity))
  have hy' : y ≤ 1/2 := min_le_left _ _
  obtain ⟨k, hk⟩ := hm y hy hy'
  let n := max k 20
  have hn : 20 ≤ n := le_max_right _ _
  have hw := hk.trans_le (Q_mono (hr.trans hy.le) (show k ≤ n from le_max_left _ _))
  obtain ⟨x, ⟨hx,hx'⟩, he⟩ :=
    intermediate_value_Icc hy.le (Q_cont n).continuousOn (show 1-δ ∈ Set.Icc _ _ from ⟨hq n, hw.le⟩)
  have hg : x-r ≤ δ^2/100 := by
    linarith [hx'.trans (show y ≤ r+δ^2/100 from min_le_right _ _)]
  have hs := gap_small hr hx (hx'.trans hy') hd hd' hg hn he
  have hu : ∀ j, Qmass r j ≤ 1 := fun j => (hq j).trans (by linarith)
  refine ⟨r, above_left hr hn (by linarith) (hu n), below_right hr hn (by linarith) hu, hq, ?_⟩
  exact (eventually_ge_atTop n).mono fun j hj => hs.trans (Q_mono hr hj)

end

section
variable {N M : ℕ} {z b : ℝ} {t : Tree} {f : ℝ → ℝ}

/-! ## Parameters with arbitrarily large size-weighted mass -/

structure Edge (z b : ℝ) : Prop where
  lo : leftZ < z
  hi : z < rightZ
  q : ∀ n, Qmass z n ≤ 1
  close : ∀ᶠ n in atTop, 1-1/10^7 ≤ Qmass z n
  pos : 0 < b
  lim : Tendsto (Bmass z) atTop (𝓝 b)
  upper : ∀ n, Bmass z n ≤ b

lemma Edge.z0 (e : Edge z b) : 0 ≤ z := (left_pos.trans e.lo).le
lemma Edge.half (e : Edge z b) : z ≤ 1/2 := (e.hi.trans right_half).le
lemma Edge.w (e : Edge z b) (n : ℕ) : W z n ≤ 2 := by
  rw [W_eq]
  linarith [e.q n]
lemma Edge.F (e : Edge z b) (n : ℕ) : Fmass z n ≤ 1 :=
  Fmass_le e.half (e.q n)

lemma B_bounded {δ : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2)
    (hd : 0 < δ) (hq : ∀ n, Qmass z n ≤ 1-δ) : BddAbove (Set.range (Bmass z)) := by
  refine ⟨5/δ, ?_⟩
  rintro _ ⟨n, rfl⟩
  let k := n+1
  apply le_trans (B_mono hz (Nat.le_succ n))
  rw [le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_right (show δ ≤ 1-Qmass z k by linarith [hq k]) (Bmass_pos hz k)).trans
    (B_upper hz hu (show 1 ≤ k by omega) (by linarith [hq k]))

lemma arbitrarily_large {r : ℝ} (hr : 0 < r) :
    ∃ z b, Edge z b ∧ r < b := by
  let δ := min (1/10^8) (1/(16*r))
  have hd : 0 < δ := by
    unfold δ
    positivity
  have hsmall : δ ≤ 1/10^8 := min_le_left _ _
  obtain ⟨x, hxl, hxu, hq, hclose⟩ := radius_near hd hsmall
  have hx := (left_pos.trans hxl).le
  have hb := B_bounded hx (hxu.trans right_half).le hd hq
  let B := ⨆ n, Bmass x n
  have hm : Monotone (Bmass x) := fun _ _ h => B_mono hx h
  have hlim : Tendsto (Bmass x) atTop (𝓝 B) := tendsto_atTop_ciSup hm hb
  have htop : x + (1-2*δ) * B ≤ B := by
    refine le_of_tendsto ((hlim.const_mul (1-2*δ)).const_add x) ?_
    filter_upwards [hclose, eventually_ge_atTop 1] with n hn he
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hn (Bmass_pos hx n)) x).trans
      ((B_lower hx he).trans (le_ciSup hb _))
  have hδ := (le_div_iff₀ (by positivity : 0 < 16*r)).mp (show δ ≤ 1/(16*r) from min_le_right _ _)
  have hbig : r < B := by
    by_contra! hu
    have hh : (1:ℝ)/4 < x := (show (1:ℝ)/4 < leftZ by norm_num [leftZ]).trans hxl
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
  refine ⟨x, B, ⟨hxl, hxu, ?_, ?_, hr.trans hbig, hlim, le_ciSup hb⟩, hbig⟩
  · exact fun n => (hq n).trans (by linarith)
  · exact hclose.mono fun n hn => le_trans (by linarith : 1-1/10^7 ≤ 1-2*δ) hn

lemma Edge.F_bounds (e : Edge z b) :
    ∀ᶠ n in atTop, 6404159/10^7 ≤ Fmass z n ∧ Fmass z n ≤ 640417/10^6 := by
  filter_upwards [e.close, eventually_ge_atTop 1] with n hn h1
  have hl := e.lo
  have hu := e.hi
  unfold leftZ at hl
  unfold rightZ at hu
  constructor <;> linarith [e.q n, Fmass_eq z h1]

lemma Edge.B_close (e : Edge z b) :
    ∀ᶠ n in atTop, (1-1/(den:ℝ))*b ≤ Bmass z n := by
  apply e.lim.eventually_const_le
  exact mul_lt_of_lt_one_left e.pos (sub_lt_self _ (one_div_pos.mpr den_pos))

end

section
variable {N : ℕ} {z b : ℝ} {s : Finset Cycle} {k : ℕ} {u : Bool} {p : ℕ}

/- The chosen cycles for the distributional estimates. -/
/-! ## The finite cycle expansion used in the iteration -/

def depth (n : ℕ) := 16/n-1

noncomputable def subcycles : Finset Cycle :=
  (trees 5 ×ˢ range 15).filter (fun c => c.2 < depth c.1.n)

def upCycle (c : Cycle) : Cycle := (c.1,c.2+1)

noncomputable def chosen (N : ℕ) : Finset Cycle :=
  (trees N).image (fun t => (t,0)) ∪ subcycles.image upCycle

lemma depth_le (n : ℕ) : depth n ≤ 15 := by
  have h := Nat.div_le_self 16 n
  unfold depth
  omega

lemma chosen_size (hN : 80 ≤ N) : ∀ c ∈ chosen N, sz (batch c) ≤ N := by
  intro c hc
  rcases mem_union.mp hc with ht|hu
  · obtain ⟨t, h, rfl⟩ := mem_image.mp ht
    rw [batch_single, sz_single]
    exact mem_trees.mp h
  · obtain ⟨⟨t,j⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hh,hj⟩ := mem_product.mp (mem_filter.mp h).1
    have h₁ : j+1+1 ≤ 16 := by
      have := mem_range.mp hj
      omega
    rw [sz_batch]
    exact (Nat.mul_le_mul h₁ (mem_trees.mp hh)).trans hN

lemma chosen_sum (N : ℕ) (a : Cycle → ℝ) :
    ∑ c ∈ chosen N, a c =
      (∑ t ∈ trees N, a (t,0)) + ∑ t ∈ trees 5, ∑ j ∈ range (depth t.n), a (t,j+1) := by
  have h : Disjoint ((trees N).image (fun t => (t,0))) (subcycles.image upCycle) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    obtain ⟨⟨r,k⟩,hr,he⟩ := mem_image.mp hu
    simp [upCycle] at he
  rw [chosen, Finset.sum_union h, Finset.sum_image, Finset.sum_image]
  · congr 1
    rw [subcycles, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_filter]
    have he : {j ∈ range 15 | j < depth t.n} = range (depth t.n) := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      have := depth_le t.n
      omega
    rw [he]
    rfl
  · exact fun ⟨_,_⟩ _ ⟨_,_⟩ _ e => by simpa [upCycle] using e
  · exact fun _ _ _ _ e => (Prod.mk.inj e).1

noncomputable def repFn (z : ℝ) (n : ℕ) (p : ℝ) (j : ℕ) : Law :=
  fun f => (z^(n*j) / (j:ℝ)) * f (j*p)

noncomputable def H (z : ℝ) : Law := fun f =>
  ∑ t ∈ trees 5, ∑ j ∈ range (depth t.n), repFn z t.n t.p (j+2) f

noncomputable def massLaw (z : ℝ) (s : Finset Cycle) : Law :=
  fun f => D z s (fun m => f (ohm m)) 0

lemma massLaw_eq (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    massLaw z (chosen N) f = P z N f + H z f := by
  rw [massLaw, D, chosen_sum, P, H]
  congr 1
  · simp only [zero_add, batch_single, mult, sz_single, ohm_single, Nat.cast_one, div_one]
  · refine Finset.sum_congr rfl fun t ht => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [zero_add, sz_batch, ohm_batch, Nat.mul_comm, repFn]
    rfl

lemma mass_positive (hz : 0 ≤ z) (s : Finset Cycle) : Positive (massLaw z s) := by
  refine ⟨fun f hf => ?_, fun f g h => ?_⟩
  · exact Finset.sum_nonneg fun c _ => mul_nonneg (div_nonneg
      (pow_nonneg hz _) (mult_pos c).le) (hf _)
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _)
      (div_nonneg (pow_nonneg hz _) (mult_pos c).le)

lemma mass_le (e : Edge z b) (hN : 80 ≤ N) : massLaw z (chosen N) one ≤ 1 := by
  have h : chosen N ⊆ full N := fun c hc => in_full (chosen_size hN c hc)
  have hu : logSum z N ≤ 1 := (logSum_upper e.z0 e.w N).le.trans (by norm_num)
  simp only [massLaw, D, one, mul_one]
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun c _ _ =>
    div_nonneg (pow_nonneg e.z0 _) (mult_pos c).le)).trans hu

noncomputable def coef (k j : ℕ) :=
  (Nat.factorial (10-k) : ℝ) / (Nat.factorial (10-k+1+j) : ℝ)

noncomputable def higher (z : ℝ) (s : Finset Cycle) (k : ℕ) : Law :=
  fun f => ∑ i ∈ range k, coef k i * walk z s (i+2) (fun m => f (ohm m)) 0

lemma coef_start (hk : k+1 ≤ 9) :
    coef (k+1) 0 = 1 / ((10-k : ℕ):ℝ) := by
  rw [coef, add_zero, show 10-k = 10-(k+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have h : (Nat.factorial (10-(k+1)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp

lemma coef_shift (hk : k+1 ≤ 9) (i : ℕ) :
    coef (k+1) (i+1) = coef k i / ((10-k : ℕ):ℝ) := by
  have h : (0:ℝ) < ((10-k : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (Nat.factorial (10-k) : ℝ) =
      ((10-k : ℕ):ℝ) * (Nat.factorial (10-(k+1)) : ℝ) := by
    rw [show 10-k = 10-(k+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
  rw [coef, coef, he, show 10-(k+1)+1+(i+1) = 10-k+1+i by omega]
  field_simp

lemma walk_swap (z : ℝ) (s : Finset Cycle) (n : ℕ) (g : Bag → ℝ) :
    walk z s (n+1) g = walk z s n (D z s g) := by
  induction n
  · rfl
  · rename_i n ih
    simpa only [walk] using congrArg (D z s) ih

lemma translate_D (z : ℝ) (s : Finset Cycle) (f : ℝ → ℝ) :
    (fun m => massLaw z s (fun y => f (ohm m + y))) =
      D z s (fun m => f (ohm m)) := by
  funext m
  simp only [massLaw, D, zero_add, ohm_add]

lemma higher_step (z : ℝ) (s : Finset Cycle) (hk : k+1 ≤ 9) (f : ℝ → ℝ) :
    higher z s (k+1) f =
      conv (fun g => massLaw z s g + higher z s k g) (massLaw z s) f /
        ((10-k : ℕ):ℝ) := by
  rw [higher, Finset.sum_range_succ', conv, add_div, add_comm]
  congr 1
  · rw [coef_start hk, massLaw, translate_D]
    simp only [walk]
    ring
  · rw [higher, translate_D]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coef_shift hk, show i+1+2 = i+2+1 by omega, walk_swap]
    ring

lemma higher_mono (hz : 0 ≤ z) (s : Finset Cycle) (k : ℕ) {f g : ℝ → ℝ}
    (h : ∀ x, f x ≤ g x) : higher z s k f ≤ higher z s k g := by
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (walk_mono hz s _ (fun _ => h _) _) ?_
  unfold coef
  positivity

lemma higher_le (hz : 0 ≤ z) (hb : massLaw z s one ≤ 1) (hk : k ≤ 9) :
    higher z s k one ≤ 1 := by
  induction k
  · simp [higher]
  · rename_i k ih
    rw [higher_step z s hk, conv]
    have hh : (2:ℝ) ≤ ((10-k : ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 10-k by omega)
    rw [div_le_iff₀ (by linarith : (0:ℝ) < ((10-k : ℕ):ℝ)), one_mul]
    have hv : ∀ x, massLaw z s (fun y => one (x+y)) ≤ one x := fun _ => hb
    apply le_trans (add_le_add ((mass_positive hz s).2 _ _ hv) (higher_mono hz s k hv))
    linarith [ih (by omega)]

lemma Fits.higher (h : Fits u p (massLaw z s)) (hz : 0 ≤ z)
    (hb : massLaw z s one ≤ 1) (hk : k ≤ 9) :
    Fits u (expTail p k) (higher z s k) := by
  induction k
  · rw [show CircuitMean.higher z s 0 = (fun _ => 0) by funext f; simp [CircuitMean.higher]]
    exact fit_zero u
  · rename_i k ih
    have hl : k ≤ 9 := by omega
    have hu := higher_le hz hb hl
    have he := (h.add (ih hl)).convolve h (10-k) (mass_positive hz s)
      (by linarith) (by linarith)
    rw [expTail, show mulD p (p+expTail p k) (10-k) =
      mulD (p+expTail p k) p (10-k) by rw [mulD, mulD, mul_comm p]]
    exact he.weaken fun f _ => (higher_step z s hk f).ge

noncomputable def many (f : ℝ → ℝ) (m : Bag) : ℝ :=
  if 2 ≤ m.card then f (ohm m) else 0

lemma many_apply (f : ℝ → ℝ) (m : Bag) (c d : Cycle) :
    many f (m+batch c+batch d) = f (ohm (m+batch c+batch d)) :=
  whenTrue (by simp only [Multiset.card_add, card_batch, mult]; omega)

lemma many_Z (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    Z z N (many f) = C z N f := by
  simp only [Z, many, mul_ite, mul_zero, ← Finset.sum_filter, sum_many, sz_parts, ohm_parts, C]

lemma many_walk (z : ℝ) (s : Finset Cycle) (i : ℕ) (f : ℝ → ℝ) :
    walk z s (i+2) (many f) = walk z s (i+2) (fun m => f (ohm m)) := by
  induction i
  · funext m
    simp only [walk, D, many_apply]
  · rename_i i ih
    exact congrArg (D z s) ih

lemma many_first (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    walk z (chosen N) 1 (many f) 0 = H z f := by
  rw [walk, walk, D, chosen_sum, H]
  simp only [zero_add, many, card_batch, mult, show ¬ 2 ≤ 0 + 1 by decide,
    Nat.le_add_left 2, ite_true, ite_false, mul_zero, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sz_batch, ohm_batch, Nat.mul_comm, repFn]
  rfl

lemma many_exp (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    expo z (chosen N) 10 (many f) = H z f + higher z (chosen N) 9 f := by
  rw [expo, Finset.sum_range_succ', Finset.sum_range_succ', many_first]
  rw [show walk z (chosen N) 0 (many f) 0 = 0 by simp [walk, many], zero_div, add_zero,
    zero_add, Nat.factorial_one, Nat.cast_one, div_one]
  rw [add_comm, higher]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [many_walk, coef, show 10-9 = 1 by decide, Nat.factorial_one, Nat.cast_one,
    show 1+1+i = i+2 by omega]
  ring

lemma fits_C_of_H (e : Edge z b) (hN : 80 ≤ N) (h : Fits u p (P z N))
    (hg : Fits u (hGrid u) (H z)) : Fits u (cGrid u p) (C z (10*N)) := by
  have hm : Fits u (p+hGrid u) (massLaw z (chosen N)) :=
    (h.add hg).weaken fun f _ => (massLaw_eq z N f).ge
  apply (hg.add (hm.higher e.z0 (mass_le e hN) le_rfl)).weaken
  intro f hf
  rw [← many_exp, ← many_Z]
  apply expo_le e.z0 (chosen_size hN)
  intro m
  unfold many
  split
  · exact hf.pos _
  · exact le_rfl

lemma fits_list {ι : Type} (l : List ι) (a : ι → ℕ) (F : ι → Law)
    (h : ∀ i ∈ l, Fits u (a i) (F i)) :
    Fits u (l.map a).sum (fun f => (l.map (fun i => F i f)).sum) := by
  induction l
  · simpa using fit_zero u
  · rename_i i l ih
    have hx := h i List.mem_cons_self
    have hy := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons, List.sum_cons] using hx.add hy

lemma down_le (e : Edge z b) (n j : ℕ) (hj : 0 < j) :
    (downward n j:ℝ) / den ≤ z^(n*j) / (j:ℝ) := by
  apply le_trans _ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ left_pos.le e.lo.le (n*j)) (Nat.cast_nonneg j))
  rw [downward]
  apply le_trans (div_le_div_of_nonneg_right Nat.cast_div_le den_pos.le)
  push_cast
  have hd := den_pos
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rw [leftZ, div_pow]
  norm_num
  field_simp
  exact le_rfl

lemma down0_num : down0 = 1235111758001 := by decide
lemma beta0_num : beta0 = 2816578914650 := by decide
lemma den_rows : ∀ r ∈ rows, 0 < r.2.2 := by decide

lemma down0_le (e : Edge z b) : (down0:ℝ) / den ≤ z :=
  le_trans (by norm_num [down0_num, den_num, leftZ] : (down0:ℝ)/den ≤ leftZ) e.lo.le

lemma beta0_le : (beta0:ℝ) / den ≤ 6404159 / 10^7 := by
  norm_num [beta0_num, den_num]

lemma rep_posn {r : Row} (hr : 0 < r.2.2) (j : ℕ) {f : ℝ → ℝ} (hf : Test u f) :
    let a := grid*j*r.2.1
    let d := r.2.2
    f (posn (if u then (a+d-1)/d else a/d)) ≤ f ((j:ℝ) * rowRat r) := by
  intro a d
  have he : (j:ℝ) * rowRat r = (a:ℝ)/d/grid := by
    simp only [a, d, rowRat, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul]
    have hg := grid_pos
    rw [mul_div_assoc, mul_div_assoc]
    field_simp
  rw [he, posn]
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr hr
  cases u
  · apply hf.inc rfl
    apply div_le_div_of_nonneg_right _ grid_pos.le
    exact Nat.cast_div_le
  · apply hf.dec rfl
    apply div_le_div_of_nonneg_right _ grid_pos.le
    rw [div_le_iff₀ hd]
    have hu : a ≤ (a+d-1)/d * d := by
      have h := Nat.lt_mul_div_succ (a+d-1) hr
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h
      dsimp [d] at *
      omega
    exact_mod_cast hu

lemma fit_repeat (e : Edge z b) {r : Row} (hr : 0 < r.2.2) (j : ℕ) (hj : 0 < j)
    (u : Bool) : Fits u (repeatAtom u r j) (repFn z r.1 (rowRat r) j) := by
  unfold repeatAtom
  dsimp only
  let i := if u then (grid*j*r.2.1+r.2.2-1)/r.2.2 else grid*j*r.2.1/r.2.2
  by_cases hi : i ≤ last
  · rw [whenTrue hi]
    apply (fit_atom hi u).weaken
    intro f hf
    exact mul_le_mul (down_le e r.1 j hj) (rep_posn hr j hf) (hf.pos _)
      (div_nonneg (pow_nonneg e.z0 _) (by positivity))
  · rw [whenFalse hi]
    apply (fit_zero u).weaken
    intro f hf
    exact mul_nonneg (div_nonneg (pow_nonneg e.z0 _) (Nat.cast_nonneg j)) (hf.pos _)

lemma fit_row (e : Edge z b) {r : Row} (hr : 0 < r.2.2) (u : Bool) :
    Fits u (repeatRow u r)
      (fun f => ∑ j ∈ range (depth r.1), repFn z r.1 (rowRat r) (j+2) f) := by
  have h := fits_list (List.range (depth r.1)) (fun j => repeatAtom u r (j+2))
    (fun j => repFn z r.1 (rowRat r) (j+2)) (fun j _ => fit_repeat e hr _ (by omega) u)
  apply h.weaken
  intro f hf
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

lemma fit_H (e : Edge z b) (u : Bool) : Fits u (hGrid u) (H z) := by
  let F (n : ℕ) (x : ℝ) (f : ℝ → ℝ) := ∑ j ∈ range (depth n), repFn z n x (j+2) f
  have h := fits_list rows (repeatRow u) (fun r => F r.1 (rowRat r))
    (fun r hr => fit_row e (den_rows r hr) u)
  apply h.weaken
  intro f hf
  exact (small_sum (fun n x => F n x f)).ge

end

section
variable {N M : ℕ} {z b : ℝ} {u : Bool} {p a k : ℕ} {F G : Law}

lemma fit_start (hf : Positive F) (ha : (a:ℝ)/den ≤ F one)
    (he : ∀ f, Test false f → F (centered f) = F f - F one * f 0) :
    Fits false a F := by
  have h := fit_atom (a := a) (i := 0) (Nat.zero_le _) false
  rw [show atom 0 a = a by simp [atom]] at h
  apply h.weaken
  intro f hft
  have hh := hf.1 _ hft.center.pos
  rw [he f hft] at hh
  rw [show posn 0 = 0 by simp [posn]]
  linarith [mul_le_mul_of_nonneg_right ha (hft.pos 0)]

lemma Fits.invertPad (h : Fits u p F) (hf : F one ≤ 3)
    (hl : ∀ f, Test (!u) f → F (flipAt (!u) f) ≤ G f)
    (hg : G one ≤ 3) (ha : (a:ℝ)/den ≤ G one)
    (he : ∀ f, Test false f → G (centered f) = G f - G one * f 0) :
    Fits (!u) (invertGrid (!u) p a) G := by
  have hh : Fits (!(!u)) p F := by simpa
  have hi := hh.invert hf hl
  cases u
  · exact hi
  · exact hi.padZero hg ha he

lemma P_center (z : ℝ) (N : ℕ) (f : ℝ → ℝ) (_ : Test false f) :
    P z N (centered f) = P z N f - P z N one * f 0 := by
  rw [P, P, P, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [centered, max_eq_right t.ppos.le, one, mul_one, mul_sub]

lemma P_mono (hz : 0 ≤ z) (hm : N ≤ M) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    P z N f ≤ P z M f :=
  Finset.sum_le_sum_of_subset_of_nonneg (trees_mono hm)
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))

lemma C_mono (hz : 0 ≤ z) (hm : N ≤ M) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    C z N f ≤ C z M f :=
  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (cset_mono hm))
    (fun _ _ _ => mul_nonneg (pow_nonneg hz _) (hf _))

/-! ## Inversion and the two alternating sequences -/

noncomputable def V (z : ℝ) (N : ℕ) : Law :=
  fun f => ∑ t ∈ trees N, z^t.n * f t.r

lemma V_one (z : ℝ) (N : ℕ) : V z N one = Fmass z N := P_one z N

lemma V_split (z : ℝ) (hN : 1 ≤ N) (f : ℝ → ℝ) :
    V z N f = z * f 1 + C z N f := by
  have h := sum_trees hN (fun x => z^sizeC x * f (res x))
  simpa only [unit_size, unit_res, pow_one, V, C, Tree.n_c, Tree.r_c] using h

lemma V_flip (hz : 0 ≤ z) (N : ℕ) (f : ℝ → ℝ) (hf : Test u f) :
    V z N (flipAt u f) ≤ P z N f := by
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  rw [← t.inv_r]
  exact hf.flip_le t.rpos

lemma fit_unit (e : Edge z b) (u : Bool) :
    Fits u (atom grid down0) (fun f => z * f 1) := by
  apply (fit_atom (show grid ≤ last by decide) u).weaken
  intro f hf
  rw [posn, div_self grid_pos.ne']
  exact mul_le_mul_of_nonneg_right (down0_le e) (hf.pos 1)

lemma fit_C (e : Edge z b) (h : ∀ᶠ n in atTop, Fits u p (P z n)) :
    ∀ᶠ n in atTop, Fits u (cGrid u p) (C z n) := by
  obtain ⟨n, hn, hN⟩ := (h.and (eventually_ge_atTop 80)).exists
  have hu := fits_C_of_H e hN hn (fit_H e u)
  filter_upwards [eventually_ge_atTop (10*n)] with m hm
  exact hu.weaken fun _ hf => C_mono e.z0 hm hf.pos

lemma fit_stepP (e : Edge z b) (h : ∀ᶠ n in atTop, Fits u p (P z n)) :
    ∀ᶠ n in atTop, Fits (!u) (stepP u p) (P z n) := by
  filter_upwards [fit_C e h, e.F_bounds, eventually_ge_atTop 1] with n hc hF hn
  have hv : Fits u (atom grid down0 + cGrid u p) (V z n) :=
    ((fit_unit e u).add hc).weaken fun f _ => (V_split z hn f).ge
  apply hv.invertPad _ (V_flip e.z0 n) _ _ (P_center z n)
  · rw [V_one]
    linarith [e.F n]
  · rw [P_one]
    linarith [e.F n]
  · rw [P_one]
    exact beta0_le.trans hF.1

lemma fit_P (e : Edge z b) (k : ℕ) :
    ∀ᶠ n in atTop, Fits (side k) (pGrid k) (P z n) := by
  induction k
  · filter_upwards [e.F_bounds] with n hf
    exact fit_start (P_pos e.z0 n)
      (show (beta0:ℝ)/den ≤ P z n one by rw [P_one]; exact beta0_le.trans hf.1) (P_center z n)
  · rename_i k ih
    rw [pGrid_step]
    exact fit_stepP e ih

lemma fit_sides (e : Edge z b) (hp : pGrid 18 = p) :
    ∀ᶠ n in atTop, Fits false p (P z n) := by
  have h := fit_P e 18
  rw [hp, show side 18 = false by decide] at h
  exact h

lemma fit_A (e : Edge z b) (hp : pGrid 18 = p) (u : Bool) :
    ∀ᶠ n in atTop, Fits u (grid18 p u) (A z n) := by
  have h : ∀ᶠ n in atTop, Fits u (if u then stepP false p else p) (P z n) := by
    cases u
    · rw [whenFalse (by decide : ¬ false = true)]
      exact fit_sides e hp
    · rw [whenTrue (rfl : true = true)]
      exact fit_stepP e (fit_sides e hp)
  filter_upwards [h, fit_C e h] with n hP hC
  exact (hP.add hC).weaken fun f _ => (A_split z n f).ge

lemma static_bounds (e : Edge z b) {y : ℕ} (hp : pGrid 18 = p) (v : values p y) :
    ∀ᶠ n in atTop,
      14 * P z n one - P z n loss ≤ 491308/10^6 ∧ A z n one - A z n high ≤ 36/10^6 := by
  filter_upwards [fit_stepP e (fit_sides e hp), fit_A e hp false, e.F_bounds]
    with n hP hA hF
  apply static_values v hP hA
  · rw [P_one]
    exact hF.2
  · rw [A_one]
    exact e.q n

lemma conv_raw (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    conv (A z N) (Yraw z N) f =
      ∑ t ∈ trees N, (t.n:ℝ) * (z^t.n * A z N (fun x => f (x+t.p))) := by
  rw [conv]
  simp only [A, Yraw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma conv_lower (hz : 0 ≤ z) (hN : 1 ≤ N) (hM : N+N ≤ M)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    conv (A z N) (Yraw z N) f ≤ Vraw z M f := by
  rw [conv_raw, V_eq z (show 1 ≤ M by omega)]
  apply le_add_of_nonneg_of_le (mul_nonneg hz (hf 1))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (trees_mono (show N ≤ M by omega))
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (forest_pos hz hf _ _)))
  refine Finset.sum_le_sum fun t ht => ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_add_of_le_of_nonneg _ (extra_pos hz hf _ _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  exact root_lower hz hf ((Nat.add_le_add_left (mem_trees.mp ht) _).trans hM)

noncomputable def Y (z b : ℝ) (N : ℕ) : Law :=
  fun f => Yraw z N f / b

lemma Y_one (e : Edge z b) (N : ℕ) : Y z b N one ≤ 1 := by
  simpa only [Y, Yraw_one] using (div_le_one_of_le₀ (e.upper N) e.pos.le)

lemma Y_pos (e : Edge z b) (N : ℕ) : Positive (Y z b N) := by
  constructor
  · intro f hf
    exact div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg e.z0 _)
      (mul_nonneg (Nat.cast_nonneg _) (hf _))) e.pos.le
  · intro f g h
    apply div_le_div_of_nonneg_right _ e.pos.le
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)) (pow_nonneg e.z0 _)

lemma Y_center (z b : ℝ) (N : ℕ) (f : ℝ → ℝ) (_ : Test false f) :
    Y z b N (centered f) = Y z b N f - Y z b N one * f 0 := by
  simp only [Y, div_mul_eq_mul_div, ← sub_div]
  apply congrArg (· / b)
  simp only [Yraw, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [centered, max_eq_right t.ppos.le, one]
  ring

lemma Y_close (e : Edge z b) :
    ∀ᶠ n in atTop, ((den-1:ℕ):ℝ)/den ≤ Y z b n one := by
  filter_upwards [e.B_close] with n hn
  rw [Y, Yraw_one, le_div_iff₀ e.pos]
  rw [Nat.cast_sub (show 1 ≤ den by decide), Nat.cast_one, sub_div, div_self den_pos.ne']
  exact hn

lemma conv_Y (z b : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    conv (A z N) (Y z b N) f = conv (A z N) (Yraw z N) f / b := by
  simp only [conv, A, Y, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

lemma mark_flip (e : Edge z b) (hN : 1 ≤ N) (hM : N+N ≤ M)
    (f : ℝ → ℝ) (hf : Test u f) :
    conv (A z N) (Y z b N) (flipAt u f) / (↑(1:ℕ):ℝ) ≤ Y z b M f := by
  rw [Nat.cast_one, div_one, conv_Y, Y]
  apply div_le_div_of_nonneg_right _ e.pos.le
  apply le_trans (conv_lower e.z0 hN hM hf.flip.pos)
  refine Finset.sum_le_sum fun t ht => ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg e.z0 _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← t.inv_r]
  exact hf.flip_le t.rpos

lemma conv_one (e : Edge z b) (N : ℕ) :
    conv (A z N) (Y z b N) one / (↑(1:ℕ):ℝ) ≤ 3 := by
  rw [conv, Nat.cast_one, div_one]
  apply le_trans ((A_pos e.z0 N).2 _ one (fun _ => Y_one e N))
  rw [A_one]
  linarith [e.q N]

lemma fit_stepY (e : Edge z b) {y : ℕ} (hp : pGrid 18 = p)
    (h : ∀ᶠ n in atTop, Fits u y (Y z b n)) :
    ∀ᶠ n in atTop, Fits (!u) (stepY p u y) (Y z b n) := by
  obtain ⟨n, hY, hA, hn⟩ := (h.and ((fit_A e hp u).and (eventually_ge_atTop 1))).exists
  have hA1 : A z n one ≤ 3 := by rw [A_one]; linarith [e.q n]
  have hY1 : Y z b n one ≤ 3 := (Y_one e n).trans (by norm_num)
  have hF := hA.convolve hY 1 (Y_pos e n) hA1 hY1
  filter_upwards [eventually_ge_atTop (n+n), Y_close e] with m hm hcl
  exact hF.invertPad (conv_one e n) (mark_flip e hn hm)
    ((Y_one e m).trans (by norm_num)) hcl (Y_center z b m)

lemma fit_Y (e : Edge z b) (hp : pGrid 18 = p) (k : ℕ) :
    ∀ᶠ n in atTop, Fits (side k) (yGrid p k) (Y z b n) := by
  induction k
  · filter_upwards [Y_close e] with n hn
    exact fit_start (Y_pos e n) hn (Y_center z b n)
  · rename_i k ih
    rw [yGrid]
    exact fit_stepY e hp ih

lemma marked_bounds (e : Edge z b) {y : ℕ} (hp : pGrid 18 = p)
    (hy : yGrid p 18 = y) (v : values p y) :
    ∀ᶠ n in atTop,
      14 * Y z b n one - Y z b n loss ≤ 644558/10^6 ∧
      Y z b n one - Y z b n high ≤ 47/10^6 := by
  have h := fit_Y e hp 18
  rw [hy, show side 18 = false by decide] at h
  filter_upwards [fit_stepY e hp h, h] with n hu hd
  exact marked_values v hu hd (Y_one e n)

end

section
variable {N M : ℕ} {z b x y : ℝ} {t : Tree}

/- Removing the cutoff at 14. -/
noncomputable def excess14 (x : ℝ) := max 0 (x-14)
noncomputable def far (x : ℝ) := excess14 x⁻¹
noncomputable def low (x : ℝ) := 1 - high x

lemma over_pos (x : ℝ) : 0 ≤ excess14 x := le_max_left _ _
lemma far_pos (x : ℝ) : 0 ≤ far x := over_pos _
lemma far_one : far 1 = 0 := by norm_num [far, excess14]
lemma low_pos (x : ℝ) : 0 ≤ low x := by
  simp [low, high]
  split <;> norm_num

lemma clip_real (x : ℝ) : x = 14 * one x - loss x + excess14 x := by
  unfold one loss excess14
  rcases le_total x 14 with hx | hx
  · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hx)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_right (sub_nonneg.mpr hx)]
    ring

lemma far_le (hx : 0 < x) : far x ≤ x⁻¹ := by
  apply max_le (inv_nonneg.mpr hx.le)
  linarith

lemma far_shift (hx : 0 < x) (hy : 0 < y) :
    far (x+y) ≤ x⁻¹ * low y := by
  have hs := add_pos hx hy
  unfold low high
  split
  · rename_i h
    have h₁ : (x+y)⁻¹ ≤ 14 := by
      rw [inv_le_comm₀ hs (by norm_num), ← one_div]
      linarith
    rw [far, excess14, max_eq_left (sub_nonpos.mpr h₁)]
    simp
  · rw [sub_zero, mul_one]
    exact (far_le hs).trans ((inv_le_inv₀ hs hx).mpr (by linarith))

lemma P_clip (z : ℝ) (N : ℕ) :
    P z N id = 14 * P z N one - P z N loss + P z N excess14 := by
  simp only [P, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  dsimp only [id]
  linear_combination z^t.n * clip_real t.p

lemma A_low (z : ℝ) (N : ℕ) : A z N low = A z N one - A z N high := by
  simp only [A, low, one, mul_sub, Finset.sum_sub_distrib]

lemma P_over (z : ℝ) (hN : 1 ≤ N) : P z N excess14 = C z N far := by
  have h := V_split z hN far
  rw [far_one, mul_zero, zero_add] at h
  rw [← h, P, V]
  simp only [far, Tree.inv_r]

lemma C_bags (z : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    C z N f = ∑ m ∈ bags N with 2 ≤ m.card, z^sz m * f (ohm m) := by
  rw [sum_many]
  simp only [sz_parts, ohm_parts, C]

noncomputable def attach (q : Tree × Circuit) : Bag := {q.1} + parts q.2

lemma attach_cover (N : ℕ) :
    {m ∈ bags N | 2 ≤ m.card} ⊆ (trees N ×ˢ cset N).image attach := by
  intro m hm
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hm
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < m.card))
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ht
  rw [hs, Multiset.card_cons] at h₂
  obtain ⟨x, rfl⟩ := parts_surj s (Multiset.card_pos.mp (by omega))
  rw [← Multiset.singleton_add] at hs
  rw [mem_bags, hs, sz_add, sz_single, sz_parts] at h₁
  exact mem_image.mpr ⟨(t,x), mem_product.mpr
    ⟨mem_trees.mpr (by dsimp; omega), mem_cset.mpr (by dsimp; omega)⟩, hs.symm⟩

lemma C_pair (hz : 0 ≤ z) (N : ℕ) :
    C z N far ≤ V z N id * A z N low := by
  rw [C_bags]
  have h : ∀ m : Bag, 0 ≤ z^sz m * far (ohm m) := fun m =>
    mul_nonneg (pow_nonneg hz _) (far_pos _)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (attach_cover N) (fun m _ _ => h m))
  apply le_trans (Finset.sum_image_le_of_nonneg (fun m _ => h m))
  rw [Finset.sum_product, V, Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [A, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  simp only [attach, sz_add, sz_single, sz_parts, ohm_add, ohm_single, ohm_parts, pow_add, id_eq]
  apply le_trans (mul_le_mul_of_nonneg_left (far_shift t.ppos (cres_pos x))
    (mul_nonneg (pow_nonneg hz _) (pow_nonneg hz _)))
  rw [t.inv_p]
  exact le_of_eq (by ring)

lemma P_tip (hz : 0 ≤ z) (hN : 1 ≤ N) : z ≤ P z N id := by
  have h := V_split z hN (fun x => x⁻¹)
  simp only [V, Tree.inv_r, inv_one, mul_one] at h
  rw [P]
  change z ≤ ∑ t ∈ trees N, z^t.n * t.p
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
    mul_nonneg (pow_nonneg hz _) (inv_nonneg.mpr (cres_pos x).le))

lemma V_le_A (hz : 0 ≤ z) (hN : 1 ≤ N) : V z N id ≤ A z N id := by
  rw [V_split z hN, A_split, id_eq, mul_one]
  exact add_le_add_left (P_tip hz hN) _

lemma P_upper (hz : 0 ≤ z) (hN : 1 ≤ N)
    (hP : 14 * P z N one - P z N loss ≤ 491308/10^6)
    (hA : A z N one - A z N high ≤ 36/10^6) :
    P z N id ≤ 491308/10^6 + A z N id * (36/10^6) := by
  rw [P_clip, P_over z hN]
  apply add_le_add hP
  apply le_trans (C_pair hz N)
  rw [← A_low] at hA
  exact mul_le_mul (V_le_A hz hN) hA ((A_pos hz N).1 _ low_pos) (A_nonneg hz N)

/-! ## The untruncated first moment -/

noncomputable def jTerm (z : ℝ) (n : ℕ) (p : ℝ) :=
  p * ((z^n)^2 / (1-z^n))
noncomputable def J (z : ℝ) (N : ℕ) :=
  ∑ t ∈ trees N, jTerm z t.n t.p

set_option maxHeartbeats 5000000 in
lemma J_small : J rightZ 5 ≤ 113682/10^6 := by
  rw [J, small_sum (jTerm rightZ)]
  norm_num [rows, rowRat, jTerm, rightZ]

lemma J_le_small (e : Edge z b) : J z 5 ≤ 113682/10^6 := by
  apply le_trans _ J_small
  refine Finset.sum_le_sum fun t _ => ?_
  have hp := pow_nonneg e.z0 t.n
  have hu := pow_le_pow_left₀ e.z0 e.hi.le t.n
  have hq := pow_lt_one₀ (left_pos.trans z_order).le right_one t.npos.ne'
  apply mul_le_mul_of_nonneg_left _ t.ppos.le
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hp hu _) (by linarith) (by linarith)

lemma J_late (e : Edge z b) (ht : 6 ≤ t.n) :
    jTerm z t.n t.p ≤ (5/10000) * (z^t.n * t.p) := by
  have hh : z^t.n ≤ rightZ^6 :=
    (pow_le_pow_left₀ e.z0 e.hi.le _).trans
      (pow_le_pow_of_le_one (left_pos.trans z_order).le right_one.le ht)
  have h : z^t.n / (1-z^t.n) ≤ 5/10000 := by
    rw [div_le_iff₀ (by linarith [tree_half e.z0 e.half t] : 0 < 1-z^t.n)]
    norm_num [rightZ] at hh
    linarith
  rw [jTerm, sq, ← mul_div_assoc']
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg e.z0 _)) t.ppos.le)
  exact le_of_eq (by ring)

lemma J_bound (e : Edge z b) (hN : 5 ≤ N) :
    J z N ≤ 113682/10^6 + 5/10000 * (P z N id - 28/100) := by
  have h : 28/100 ≤ P z 5 id :=
    le_trans (by norm_num [leftZ] : (28:ℝ)/100 ≤ leftZ)
      (e.lo.le.trans (P_tip e.z0 (by decide)))
  unfold J
  rw [← Finset.sum_sdiff (trees_mono hN), add_comm]
  apply add_le_add (J_le_small e)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h (P z N id)) (by norm_num : (0:ℝ) ≤ 5/10000))
  rw [P, P, ← Finset.sum_sdiff (trees_mono hN), add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => J_late e ?_
  exact lt_of_not_ge (fun he => (mem_sdiff.mp ht).2 (mem_trees.mpr he))

lemma forest_one (e : Edge z b) (N : ℕ) (t : Tree) :
    forest z N t one ≤ z^t.n + (z^t.n)^2 / (1-z^t.n) * 2 := by
  unfold forest
  apply add_le_add
  · exact mul_le_of_le_one_right (pow_nonneg e.z0 _) ((root_one e.z0 N t).trans (e.q N))
  · apply le_trans (extra_one e.z0 e.half N t)
    exact mul_le_mul_of_nonneg_left (e.w N)
      (div_nonneg (sq_nonneg _) (by linarith [tree_half e.z0 e.half t]))

lemma A_J (e : Edge z b) (hN : 1 ≤ N) :
    A z N id ≤ 2 * (P z N id + J z N) := by
  rw [A_first z hN]
  have h : ∑ t ∈ trees N, t.p * forest z N t one ≤ P z N id + 2 * J z N := by
    rw [P, J, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (forest_one e N t) t.ppos.le)
    unfold jTerm id
    exact le_of_eq (by ring)
  linarith

lemma A_bound (e : Edge z b) (hN : 5 ≤ N)
    (hP : 14 * P z N one - P z N loss ≤ 491308/10^6)
    (hA : A z N one - A z N high ≤ 36/10^6) :
    A z N id ≤ 121028/10^5 := by
  have hp := P_upper e.z0 (show 1 ≤ N by omega) hP hA
  linarith [A_J e (show 1 ≤ N by omega), J_bound e hN]

/-! ## The size-weighted first moment -/

lemma Y_clip (z : ℝ) (N : ℕ) :
    Yraw z N id = 14 * Yraw z N one - Yraw z N loss + Vraw z N far := by
  simp only [Yraw, Vraw, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [id_eq, far, t.inv_r]
  linear_combination z^t.n * (t.n:ℝ) * clip_real t.p

lemma Y_low (z : ℝ) (N : ℕ) : Yraw z N low = Yraw z N one - Yraw z N high := by
  simp only [Yraw, low, one, mul_sub, Finset.sum_sub_distrib]

lemma root_far (hz : 0 ≤ z) (N : ℕ) (t : Tree) :
    rootSum z N t far ≤ A z N id * low t.p := by
  apply le_trans (root_upper hz far_pos N t)
  rw [← A_inv, A, A, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (far_shift (cres_pos x) t.ppos) (pow_nonneg hz _)

lemma ohm_pos (m : Bag) : 0 ≤ ohm m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact le_of_eq ohm_zero.symm
  obtain ⟨x, rfl⟩ := parts_surj m hm
  rw [ohm_parts]
  exact (cres_pos _).le

lemma batch_far (m : Bag) (t : Tree) (j : ℕ) :
    far (ohm (m+batch (t,j))) ≤ t.n := by
  have h : t.p ≤ ohm (m+batch (t,j)) := by
    rw [ohm_add, ohm_batch]
    apply le_add_of_nonneg_of_le (ohm_pos m)
    exact le_mul_of_one_le_left t.ppos.le (by simp [mult])
  have hp := t.ppos.trans_le h
  apply le_trans (far_le hp)
  apply le_trans ((inv_le_inv₀ hp t.ppos).mpr h)
  rw [t.inv_p]
  exact t.r_le

lemma extra_far (hz : 0 ≤ z) (N : ℕ) (t : Tree) :
    extra z N t far ≤ (t.n:ℝ) * extra z N t one := by
  rw [extra, extra, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pow_nonneg hz _) _)
  rw [leave, leave, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [one, mul_one, mul_comm (t.n:ℝ)]
  exact mul_le_mul_of_nonneg_left (batch_far m t _) (pow_nonneg hz _)

lemma geo_two_bound (h : x ≤ 1/2) : x^2 / (1-x) ≤ 2*x^2 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

lemma extra_sq (e : Edge z b) (N : ℕ) (t : Tree) :
    (t.n:ℝ)^2 * extra z N t one ≤ 8 * z^t.n := by
  apply le_trans (mul_le_mul_of_nonneg_left (extra_one e.z0 e.half N t) (sq_nonneg _))
  have h := mul_le_mul (geo_two_bound (tree_half e.z0 e.half t)) (e.w N)
    (W_nonneg e.z0 N) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hw := mul_le_mul_of_nonneg_right (sq_weight e.z0 e.half t.n) (pow_nonneg e.z0 t.n)
  linarith

lemma V_tail (e : Edge z b) (hN : 1 ≤ N) :
    Vraw z N far ≤ A z N id * Yraw z N low + 8 := by
  rw [V_eq z hN, far_one, mul_zero, zero_add]
  apply le_trans _ (add_le_add le_rfl
    (show 8*Fmass z N ≤ 8 from mul_le_of_le_one_right (by norm_num) (e.F N)))
  rw [Yraw, Fmass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [forest, mul_add]
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (root_far e.z0 N t) (pow_nonneg e.z0 _)) (Nat.cast_nonneg _))
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_left (extra_far e.z0 N t) (Nat.cast_nonneg _))
    rw [← mul_assoc, ← sq]
    exact extra_sq e N t

lemma Y_bound (e : Edge z b) (hN : 1 ≤ N)
    (ha : A z N id ≤ 121028/10^5)
    (hY : 14 * Y z b N one - Y z b N loss ≤ 644558/10^6)
    (hl : Y z b N one - Y z b N high ≤ 47/10^6) :
    Yraw z N id ≤ 644615/10^6*b + 8 := by
  rw [Y, Y, ← mul_div_assoc, ← sub_div, div_le_iff₀ e.pos] at hY
  rw [Y, Y, ← sub_div, div_le_iff₀ e.pos, ← Y_low] at hl
  have h := mul_le_mul_of_nonneg_left hl (A_nonneg e.z0 N)
  have hh := mul_le_mul_of_nonneg_right ha e.pos.le
  rw [Y_clip]
  linarith [V_tail e hN, e.pos]

lemma root_id (e : Edge z b) (N : ℕ) (t : Tree) :
    rootSum z N t id ≤ A z N id + t.p := by
  apply le_trans _ (add_le_add le_rfl (show Qmass z N * t.p ≤ t.p from
    mul_le_of_le_one_left t.ppos.le (e.q N)))
  simp only [A, Qmass, Finset.sum_mul, ← Finset.sum_add_distrib, id_eq, ← mul_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (pow_nonneg e.z0 _) (add_nonneg (cres_pos _).le t.ppos.le))

lemma Z_shift (z : ℝ) (N : ℕ) (a : ℝ) :
    Z z N (fun m => ohm m + a) = A z N id + a * W z N := by
  simp only [W, Z, mul_add, Finset.sum_add_distrib, mul_one, Finset.mul_sum]
  congr 1
  · rw [sum_bags]
    simp only [ohm_zero, mul_zero, zero_add, sz_parts, ohm_parts, A, id_eq]
  · exact Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma leave_id (e : Edge z b) (N : ℕ) (t : Tree) (j : ℕ) :
    leave z N (t,j+1) (fun m => id (ohm m)) ≤ A z N id + ((j:ℝ)+2)*t.p * 2 := by
  apply le_trans (leave_le e.z0 (f := fun m => id (ohm m)) ohm_pos N _)
  simp only [id_eq, ohm_add, ohm_batch, mult, Nat.cast_add, Nat.cast_one]
  rw [Z_shift]
  apply add_le_add_right
  rw [add_assoc, one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_left (e.w N) (mul_nonneg (by positivity) t.ppos.le)

lemma lin_two (hx : 0 ≤ x) (hu : x ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, ((j:ℝ)+2)*x^(j+2) ≤ 6*x^2 := by
  have h := mul_le_mul_of_nonneg_right (geom_linear hx hu n 2) (sq_nonneg x)
  norm_num at h
  simp only [Finset.sum_mul, mul_assoc, ← pow_add] at h
  exact h

lemma extra_id (e : Edge z b) (N : ℕ) (t : Tree) :
    extra z N t id ≤
      2*(z^t.n)^2 * A z N id + 6*(z^t.n)^2 * (t.p * 2) := by
  have hp := pow_nonneg e.z0 t.n
  have hu := tree_half e.z0 e.half t
  have hc := (geom_two hp (hu.trans_lt (by norm_num : (1:ℝ)/2 < 1)) (N-1)).trans
    (geo_two_bound hu)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hc (A_nonneg e.z0 N))
    (mul_le_mul_of_nonneg_right (lin_two hp hu (N-1)) (mul_nonneg t.ppos.le (by norm_num))))
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (leave_id e N t j) (pow_nonneg hp _))
  exact le_of_eq (by ring)

lemma mark_extra (e : Edge z b) (N : ℕ) (t : Tree) :
    (t.n:ℝ) * extra z N t id ≤ (2*A z N id + 24)*z^t.n := by
  apply le_trans (mul_le_mul_of_nonneg_left (extra_id e N t) (Nat.cast_nonneg _))
  have hp := pow_nonneg e.z0 t.n
  have h₁ := mul_le_mul_of_nonneg_right (lin_weight e.z0 e.half t.n)
    (mul_nonneg hp (A_nonneg e.z0 N))
  have h₂ := mul_le_mul_of_nonneg_right (sq_weight e.z0 e.half t.n) hp
  have h₃ := mul_le_mul_of_nonneg_right t.p_le
    (mul_nonneg (Nat.cast_nonneg t.n) (sq_nonneg (z^t.n)))
  linarith

lemma total_bound (e : Edge z b) (hN : 1 ≤ N) :
    total z N ≤ A z N id * b + 2*Yraw z N id + (2*A z N id + 24) := by
  have h : (∑ t ∈ trees N, (t.n:ℝ) * forest z N t id) ≤
      A z N id * Bmass z N + Yraw z N id + (2*A z N id + 24)*Fmass z N := by
    rw [Bmass, Yraw, Fmass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [forest, mul_add]
    apply add_le_add _ (mark_extra e N t)
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (root_id e N t) (pow_nonneg e.z0 _)) (Nat.cast_nonneg _))
    rw [id_eq]
    exact le_of_eq (by ring)
  rw [total_eq z hN]
  have h₁ := mul_le_mul_of_nonneg_left (e.upper N) (A_nonneg e.z0 N)
  have h₂ := mul_le_of_le_one_right (by linarith [A_nonneg e.z0 N] :
    0 ≤ 2*A z N id + 24) (e.F N)
  linarith

lemma verified_upper (v : verified) (e : Edge z b) :
    ∀ᶠ n in atTop, total z n ≤ 249951/10^5 * b + 43 := by
  obtain ⟨p, y, hp, hy, hv⟩ := v
  filter_upwards [static_bounds e hp hv, marked_bounds e hp hy hv, eventually_ge_atTop 5]
    with n hS hY hn
  have h₁ : 1 ≤ n := by omega
  have ha := A_bound e hn hS.1 hS.2
  have hm := Y_bound e h₁ ha hY.1 hY.2
  have ht := total_bound e h₁
  linarith [mul_le_mul_of_nonneg_right ha e.pos.le]

end

section
variable {N M K n : ℕ} {z b r : ℝ}

/- Returning to the mean in the statement. Each equivalence class occurs once. -/
noncomputable def layer (n : ℕ) := {x ∈ cset n | sizeC x = n}

noncomputable def fee (r : ℝ) (K : ℕ) :=
  ∑ x ∈ cset K, (sizeC x:ℝ)*r

lemma layer_eq (hn : n ≤ N) :
    {x ∈ cset N | sizeC x = n} = layer n := by
  ext x
  simp only [layer, mem_filter, mem_cset]
  omega

lemma layer_set (n : ℕ) : circuits n = (layer n : Set Circuit) := by
  ext x
  simp only [circuits, Set.mem_ofPred_eq, layer, mem_coe, mem_filter, mem_cset, size_out]
  omega

lemma mean_eq (n : ℕ) : meanResistance n =
    (∑ x ∈ layer n, res x) / (layer n).card := by
  rw [meanResistance, layer_set, Set.ncard_coe_finset, finsum_mem_coe_finset]
  simp only [res_out]

lemma sum_layer (h : r ≤ meanResistance n) :
    (∑ x ∈ layer n, (r - res x)) ≤ 0 := by
  rcases (layer n).eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty]
  have hc : (0:ℝ) < (layer n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
  rw [mean_eq, le_div_iff₀ hc] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

lemma sum_across (N : ℕ) (f : Circuit → ℝ) :
    (∑ x ∈ cset N, f x) = ∑ n ∈ range (N+1), ∑ x ∈ layer n, f x := by
  have h : ∀ x ∈ cset N, sizeC x ∈ range (N+1) := fun _ hx =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_cset.mp hx))
  rw [← Finset.sum_fiberwise_of_maps_to h f]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [layer_eq (Nat.le_of_lt_succ (mem_range.mp hn))]

lemma layer_cost (hz : 0 ≤ z) (hu : z ≤ 1) (hr : 0 ≤ r)
    (h : ∀ n ≥ K, r ≤ meanResistance n) (n : ℕ) :
    (∑ x ∈ layer n, z^sizeC x * ((sizeC x:ℝ) * (r - res x))) ≤
      ∑ x ∈ layer n, if sizeC x < K then (sizeC x:ℝ) * r else 0 := by
  by_cases hn : n < K
  · refine Finset.sum_le_sum fun x hx => ?_
    have he : sizeC x = n := (mem_filter.mp hx).2
    rw [whenTrue (he.trans_lt hn)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self r (cres_pos x).le)
        (Nat.cast_nonneg _)) (pow_nonneg hz _))
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hr) (pow_le_one₀ hz hu)
  · have hc := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hz n) (Nat.cast_nonneg n))
      (sum_layer (h n (le_of_not_gt hn)))
    rw [Finset.mul_sum] at hc
    apply le_trans _ (hc.trans (Finset.sum_nonneg (fun x _ => by split <;> positivity)))
    refine Finset.sum_le_sum fun x hx => ?_
    rw [(show sizeC x = n from (mem_filter.mp hx).2), mul_assoc]

lemma cost_le (e : Edge z b) (hr : 0 ≤ r) (h : ∀ n ≥ K, r ≤ meanResistance n)
    (N : ℕ) :
    (∑ x ∈ cset N, z^sizeC x * ((sizeC x:ℝ) * (r - res x))) ≤ fee r K := by
  have hc := Finset.sum_le_sum (s := range (N+1))
    (fun n _ => layer_cost e.z0 (e.half.trans (by norm_num)) hr h n)
  rw [← sum_across N (fun x => z^sizeC x * ((sizeC x:ℝ) * (r - res x))),
    ← sum_across N (fun x => if sizeC x < K then (sizeC x:ℝ) * r else 0),
    ← Finset.sum_filter] at hc
  apply le_trans hc
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_cset.mpr (le_of_lt (mem_filter.mp hx).2))
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) hr)

lemma size_total (z : ℝ) (hN : 1 ≤ N) :
    (∑ x ∈ cset N, (sizeC x:ℝ) * z^sizeC x) = 2*Bmass z N - z := by
  have h := sum_sizes hN (fun n => (n:ℝ)*z^n)
  rw [sum_bags, sz_zero] at h
  simp only [sz_parts, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul, pow_one] at h
  rw [Bmass]
  linarith

lemma total_lower (e : Edge z b) (hr : 0 ≤ r) (h : ∀ n ≥ K, r ≤ meanResistance n)
    (hN : 1 ≤ N) : r*(2*Bmass z N - z) - total z N ≤ fee r K := by
  rw [← size_total z hN, total, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply le_trans _ (cost_le e hr h N)
  refine Finset.sum_le_sum fun x hx => ?_
  exact le_of_eq (by ring)

/-! ## Contradiction to an eventual lower bound -/

lemma edge_lower (v : verified) (e : Edge z b)
    (hr : 0 ≤ r) (h : ∀ n ≥ K, r ≤ meanResistance n) :
    (2*r - 249951/10^5) * b ≤ fee r K + r + 43 := by
  have hs : r*(2*b - z) ≤ 249951/10^5 * b + 43 + fee r K := by
    apply le_of_tendsto (((e.lim.const_mul 2).sub_const z).const_mul r)
    filter_upwards [verified_upper v e, eventually_ge_atTop 1] with n hu hn
    linarith [total_lower e hr h hn]
  linarith [mul_le_of_le_one_right hr (e.half.trans (by norm_num : (1:ℝ)/2 ≤ 1))]

lemma no_lower (v : verified) (hr : 249951/200000 < r) :
    ¬ ∀ᶠ n in atTop, r ≤ meanResistance n := by
  intro h
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  have hp : 0 < r := by linarith
  have hd : 0 < 2*r - 249951/10^5 := by linarith
  have hc : 0 ≤ fee r K := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hp.le
  have ht : 0 < (fee r K + r + 43)/(2*r - 249951/10^5) := by positivity
  obtain ⟨z, b, e, hb⟩ := arbitrarily_large ht
  rw [div_lt_iff₀ hd, mul_comm b] at hb
  exact (not_lt_of_ge (edge_lower v e hp.le hK)) hb

lemma solved (v : verified) :
    ¬ Tendsto meanResistance atTop (𝓝 (5 / 4)) := by
  intro h
  apply no_lower v (show (249951:ℝ)/200000 < 12498/10000 by norm_num)
  exact h.eventually_const_le (by norm_num)

end

/-! ## Finite computations -/

/- The six checkpoints compress the nonzero entries in 56 bits each.
   These are witnesses only. Each equality is checked from the preceding state. -/
def startCol (x : ℕ) := (x % (1 <<< 56)) >>> 42

def unpack : ℕ → ℕ → ℕ
  | 0, x => x % (1 <<< 42)
  | d+1, x =>
    let k := 56 <<< d
    let r := x >>> k
    let l := x % (1 <<< k)
    let gap := (startCol r - startCol l) * 130
    unpack d l + (unpack d r <<< gap)

def concatWords : List ℕ → ℕ
  | [] => 0
  | x::xs => x + (concatWords xs <<< (56*64))
def p6 : ℕ := unpack 12 (concatWords [
  0x0350000011f734034c000010fa9a034800012e2a7d0344000031ebab034000000eaf2e033c00000ee3b203380000110d8c033400001111f80330000012120d032c00001914e6032800000dc3230324000010730e0320000029c218031c0000189d66031800000d563c03140000096be9031000001870f0030c00000cca4203080000094b6d030400000aadd90300000006919402fc000004bec402f8000068b48a02f4000005825402f00000066c3002ec000006c30502e8000006422402e4000009142502e0000005ca1802dc000004f08d02d80000118e0402d4000005eb1202d0000006cd3702cc0000052a9b02c80000047d2b02c4000004437402c0000002b21102bc00001abaf102b8000007784a02b40000022e1502b0000002b7a402ac0000026b0302a8000003406b02a400000234c002a00000049ce6029c0000035f520298000001b56f0294000002bb360290000001d0a0028c0000016c170288000000eed80284000009205c0280000001a037027c000000f98e0278000000eb720274000001254a0270000000c8c7026c000001ff030268000000c24a0264000000ebff0260000000a733025c000000811c02580000026f4d0000003bd02075,
  0x045000012a5975044c0000a48bfb04480000715a98044400025e42ee04400000e1c399043c000073d118043800012f130604340000c0525704300000a5f700042c00009ec3860428000067ee4f04240000752474042000005ff4a9041c00004b366d0418000e90c251041400004876d004100000519e07040c0000651919040800005953dd040400007995970400000084d5e403fc00004d8f3c03f800007ad93f03f400005ebead03f00000bdd35803ec000066b0f203e80000728e9903e400005d89d103e000004a172703dc0001ce814203d8000070a31203d400004b298803d000006356c603cc0000438f3003c80000b9927a03c4000042ff8b03c00000774cb503bc00003bb4af03b800003c415e03b400004f92d303b0000029940703ac00002f8be403a80000228ee303a4000427c9b003a0000059be96039c000020ae7c03980000298bb8039400002bc484039000002f4e89038c00002d411d0388000024ab8a03840000428fd0038000002772f9037c00002c7646037800002068ae037400008b18490370000037590d036c00001c3f6c0368000026052d036400003a83c30360000022a891035c000023e80003580000195558035400001c5c67,
  0x05500003d54016054c00016771a805480004218d4405440001ea6f6305400003707a3f053c0001b7a4a0053800024ee7f305340001f4290e0530000170736d052c000790f6ef0528000180d183052400027c4758052000031d40fc051c000200cafd0518000245178005140001a25986051000017c64ef050c0011ec5abb05080002d68f7a050400018740850500000173ab1a04fc0001b9c93204f8000368dc9604f400014f184c04f00001b4df3e04ec0006e9029f04e8000162eb5a04e400019aa22904e000021971ab04dc00036887fb04d800011f927004d4000146f37704d00001c2517804cc0001ea524904c800018c23a904c4000116ca8f04c00000e0d7f704bc00012090c704b80000ededcd04b40000c2d55c04b0003085b29704ac0000ca023104a80000ad5e9c04a40000bf93ce04a00000eb6a35049c00011e310304980000a7466504940001461cf904900000c3a95a048c00017ecd6c04880000a692720484000140b7c604800000f37eff047c0000c816660478000250235404740000f17a7204700000d1bba7046c00013a2d7a04680000e610f304640000a356c0046000057721c9045c00015e8ce104580000963ecb04540000b3f05b,
  0x065000029bd799064c000c65a82b06480004de0ea206440003197b0a0640000a0a8521063c0003660b4306380005593fb006340004d269ea06300004d3cc7a062c0003bd9e51062800028db2220624001789f1a7062000040245b4061c00049f744406180004e4ea840614000380cdd8061000090da56a060c0004e4b53c06080006003cb506040003a656a506000004a1e2ae05fc0002b74a7405f80001ffd4a705f4003eae2b3d05f00002c4748205ec000391a50d05e8000321ae6505e40003435cc005e00005818f2805dc0009320c5b05d8000304a9d305d40004ce0df605d00002db3ec605cc000281e82905c80016e9f85505c400025c241105c0000423d76405bc0005914b6105b8000334d18905b4000a10b22105b000020dbeee05ac000386c09b05a800056f428905a4000229638d05a0000500ae6d059c00024c7c090598000448086a059400029e7c8205900001bef5e9058c0002f38a7205880002473fe1058400024ee5180580000202d560057c00017a26e2057800a3d9d06e05740001ae70bc0570000167cf6c056c0001de7d4805680001a1e7fd05640002439c14056000025542b1055c00025f3ce305580001955c5905540001892146,
  0x07500005b2da99074c00043ae7a6074800c913f7ab074400048592b407400006b5760c073c00064f4dc607380007ca39f4073400084e51a70730000802a704072c000c7fc6dc072800088f1e34072400065e53e80720001c211148071c0005fd9f3a0718000de2adc307140005315c6207100006be475e070c000605626107080046c9238e070400072a942007000004d85e7006fc0005a4892406f8000b31f17d06f40010978b3606f0000696170606ec00066c35dc06e8001e8c171506e40004a349e406e000061903a806dc00085214fb06d8000617d2cd06d4000e8d04bc06d00004867e4a06cc00058c41a106c8000d65945f06c40004aa769506c0000c5be93306bc0005a3e30806b800055a27bb06b400042bcdd406b0000557dd8906ac0006e6c33e06a800050cdd3e06a40005977e7106a000041cd765069c0004658f1506980003a2a1fb06940002d302ed0690022d025ac5068c00030d847a06880002c8b56906840003722a3106800004121367067c00042c880506780004e393c5067400048df08b06700003fd1158066c000580f5150668000637852006640003e9bfff066000038b2739065c00035530780658000aa53aa70654000342e1a9,
  0x085000073b2265084c000a576ebe084800088f08480844000816badf08400007702cd5083c000661eed208380004f0e3a508340771d63f42083000040ffa1b082c0004c2fe9f08280005e176c808240007e24ab1082000066bcdb2081c00093625d1081800097f572b08140007b8820608100007cbb3ff080c000d9ff18d08080008f4773b080400097355040800000e8d856607fc00066c3b5007f8001132c05707f40008bded3b07f00006fdee9007ec0005a170cf07e8000987079407e40006162ae607e0001e8ddad107dc0007257c2a07d8000660a90907d40006a9019907d00024e3274a07cc00066335b707c8000a1d895b07c4000852a17107c00007645ca507bc0006b0df8407b8001ee75a7407b400054d6b0107b000087eac3107ac000bdaa5fc07a8000bf8e8e807a40007f821ad07a0000bbe3cd0079c0006edb0b407980008279f9d079400056a66c707900049b37999078c000532d7d1078800070d71a50784000e497d0d07800006fac7b7077c000dcd08c1077800087fd92f07740019bd312e07700006946f9a076c000cb64d780768001066bfee07640007afb39e07600008e85c65075c000942bde007580008e93182075400060ce5ba,
  0x0950000bda8ade094c000fe5ab160948000d1ecb5509440014af8f71094000131a1251093c000b70b2480938001276dcd10934000b6d5fae09300024d7fe78092c000b7b3d520928001399200a0924000d5478640920000aa442e8091c00575f8a2f0918000c366d440914000c3323dc091000123c56ac090c001f0f9a6b0908000b9415fc0904000fe0a4e60900000af65a2808fc000e0ce16108f800093a512408f400078db30a08f000f0bbc32308ec0008cd178a08e80007f205e108e4000d7aa3a408e0000b8fb18408dc001adbb20108d8000e5e6d0608d4003024b6f608d0000ab0dc8508cc000facb70908c8000bac9a4d08c4000cecb9c708c00060bfd23e08bc00080d050808b80009f0834e08b4000f30b32b08b0000b1cfae308ac0013c5e3cb08a8000efc81a408a4000860097b08a0002c1ecc6a089c0008d122e40898000941d0ad0894000cfee931089000083ed0f8088c00295b1daf08880007318730088400086decc4088000249e47c3087c000d4a8fdd08780007a42b110874000d7084e108700007ad1407086c00092d4cd40868000dabdbfd0864000e3eccab0860000baa225a085c000997db2108580008b0f0310854000f537653,
  0x0a500009d42ac10a4c000b79609d0a48000e0d5d260a4400091242ff0a40007606bcb00a3c000a71a4900a38000d8579c10a340018e1f0640a30000a04326a0a2c00141490f20a28000ccf9f0b0a24000ee58d7b0a20000e25fd9c0a1c000adb35c80a18005a5222d90a14000b208bec0a10000bb5d7520a0c000aaf16df0a08001874f0650a04001bccb9bd0a00000efaa09109fc001f12e12a09f8000b92c09c09f40012c556b909f0001c27f28609ec000c4275ab09e8000d179ada09e400131b163809e0000b7f50e309dc000b39ae2e09d800ed9e9cd209d400083a150609d0000a3fcb9509cc00092c02b709c80010db49ab09c40015cb1d6809c0001c6a659d09bc00115b7fe809b8002209bfbb09b4000ed9849d09b000139c3d0209ac000c564f8e09a8000b7604c609a4004e3172b809a0000b2b4af4099c00137503f00998001d2b6c500994000ed01bc80990002b9c4c2d098c000e45a6d20988000f2ce23609840014e6c2130980000cab0301097c0015d907ab09780012ebdb010974000ed6c3f40970000dedd685096c000a77ab2e0968000af74b52096400090a76e4096002905cd26c095c0005c9c2c10958000823181b09540009ecb5e1,
  0x0b500024e8a8980b4c00082a36dd0b48000d4a0ee80b4400265022ab0b40001d1409720b3c00094f4d0f0b38001884c0e90b340014826bb00b30000841cb040b2c001bfffd980b2800197086ef0b24000fada56a0b20000c286ba10b1c001240813a0b180012dd92250b14001134ee360b10000ea9c56d0b0c000e9d2af40b08000c13a7840b04000da682650b00000af955060afc000b0381b80af800092560b70af400070a1c560af01999f321df0aec0006cb4e770ae80006d2e1750ae400094c430a0ae00009f12b350adc000a6e9aba0ad8000cae2f510ad4000dee74950ad0000c6345560acc00104696740ac8000e311b570ac40012f25dd00ac00011ee1ba40abc000da83d110ab80010be48510ab400096a2a3c0ab000128eab750aac001a370d410aa8001557b7ff0aa400156432d30aa00009be763d0a9c00175cc21a0a98000c0def510a9400261e3bb30a90000bc3f3d80a8c0008f5947a0a8800341b7df00a84000a21b5940a800008cfd9d60a7c0015fadec20a78000fbfca140a74000ba0b4280a7000158a1b0d0a6c000949fcea0a68000d8900e40a64000c7ae5b30a60000b6207760a5c005aafa0990a58000c4326e90a54000dbcc134,
  0x0c50000973a4a30c4c031dc6f2900c480008e556140c44000c4bfe8a0c4000128872fb0c3c000ec665cd0c3800151949fe0c34001546696b0c30000dbff4560c2c0017c2ed670c280010e8c8fd0c24004d4dc5d90c20000c21995f0c1c00245b0c3f0c18000f2f52cc0c140098a7de030c10000c8d47840c0c0014cc85080c08000e1e86070c040026660e480c00001f2449a80bfc00143256aa0bf80018261f7b0bf4000bcd81760bf0000b64d9c90bec013c3e46530be8000b158e740be4000f06d3c80be00013d6e4050bdc00149745020bd8001f2d50260bd40017387dd10bd0000eadbf120bcc003710b3010bc8000d16aa220bc4001cc850350bc000196195790bbc0010bc9d480bb800859c2b200bb4000e58d8000bb0000cd27ca20bac00135c461d0ba8001081e3530ba4001f2422720ba0000ae68ece0b9c0019360c5e0b98000beeeb640b9400775351820b90000b4d82e50b8c000eb3c2e80b88000dc0db760b84000e77bad90b80000e330ee70b7c0073b80a5c0b7800096eb40c0b7400107e3eaa0b70001d504b490b6c000eff944a0b680022cb10280b64000aea39f80b60000ec4deca0b5c000e5b02f50b580014d0fee60b54000aa7352b,
  0x0d500033e0d0950d4c0021c51e3e0d48000c75c9e40d44000fc81eab0d40001fefb4430d3c0010d9faea0d38000fdca4670d34001485dbcd0d300012d5f2b10d2c001015d63e0d28000d36756d0d24000a0576850d200878b8efda0d1c000780f8230d180009914a030d14000ba787770d100012eb25e70d0c0011c4841d0d080010f00b0e0d0400119a26280d00001c5288390cfc001bf58b260cf800104e0a300cf4000b5b74a80cf000210d803d0cec0031da6b910ce80011d94e1f0ce4000aff804f0ce00033d31f700cdc001719b3eb0cd8000c1f78650cd4002f08b43d0cd00016ca28a00ccc001136eddc0cc800162ae0e40cc4000c67fa650cc00067e0d2790cbc0013060e610cb8001c80a5010cb4000b9dd03f0cb0002ee827c50cac001c85d3590ca800152c27c50ca400106cdf2d0ca000093826730c9c0121effc470c98000c21b35e0c940017894e160c90001c5df4480c8c000ba72bc40c880030e48bdd0c84000fb230a30c80000bf8d49d0c7c005c8f5e2c0c780012937e190c7400180283530c700026569ff00c6c000f4f55b30c6800157c42ec0c64001837eea70c600018efe31e0c5c000f45b2840c580010a90cdb0c54000efe0e1a,
  0x0e50001c071b130e4c001f26a4a10e48000ff0fe000e44004fd7a7100e40000e2b2a260e3c00165685a00e38000fe627380e3400178c22760e30001001c22f0e2c002bddd64b0e28001506d0050e24000f3bb12c0e2000149832100e1c001052824e0e180010369de60e14000c5dd9340e1003082135430e0c00083d0be00e08000a4dda920e040012f6f7180e00000e53cbfd0dfc0011b103290df8000c590ea10df4002377fdc10df00013494afb0dec000fa7a9ac0de800382dbe310de4000fcb22b40de0004ece78640ddc00174b619f0dd8001a4e832f0dd400157f08cb0dd0005c2f0c540dcc0010e9d92c0dc8001d693ece0dc400120aaea90dc00032c57e500dbc00179624a90db8000ff2b8460db400172a20240db0000eefcbe20dac00f52fe4d20da8000a058b4d0da400109010ea0da00014b257480d9c00188d458c0d980021bb22cc0d9400139330050d90004d0850010d8c0016b115e80d88001945f6330d84000ffa22ea0d800087e0b7010d7c00145e03300d7800195fc3fd0d74001992450a0d7000172461ab0d6c000c8626300d68003740d1e80d640015ddc3100d60001434a4430d5c002b1199850d58001d7c80b60d54000bf575c5,
  0x0f50001131664f0f4c002d74365a0f48000d4377620f44000e5f782f0f40001a964b3d0f3c000e902daa0f3800187229800f34000c703f4a0f300017338dba0f2c000ad40bca0f28000c77bc850f24011e03a30f0f200006964add0f1c0010056a010f18000faead100f14000a3fe4e00f10001b91360e0f0c00125bbc680f08000fda40490f04000fda67340f00000cf6cacf0efc00110b2c9d0ef800178318ff0ef4000f4aae1a0ef0000ad0d4580eec000b19492c0ee80187f40a330ee4000a507ea30ee0000f6b10d30edc0016b9925a0ed8000e5752680ed4000fcdfb010ed0003d74a5d10ecc000e6b88f30ec80011a31d1f0ec4000ac5dba70ec000234344460ebc00141272c10eb80016b02fc60eb400161b23170eb0001427b76f0eac000f0e2aed0ea8001f3e0f300ea4000feaf0260ea0000ee4ae930e9c000fccc7d10e98000a25b48f0e940126c9dd1a0e900008a13ecd0e8c000d02be8b0e880012c39d450e840014e966bf0e800010d12cec0e7c000f55f2e90e780032a892db0e740017638d120e70000cd4bd370e6c004fd690140e680010900ef30e640021678f9b0e60000ee3df570e5c000c320cbe0e58005382f1370e540013e4fbcf,
  0x1050000ad47abd104c000db9ab2f1048000bca3bcb104400100111231040000e9795e3103c000ce7fb071038000efe78c9103400131925cb1030001488361a102c0011a42618102800161684af1024000c07d2b810200016dbfc5b101c000ee4697d10180019308f8f101400165df54c101000138a0edc100c00157226691008001539d77610040023160ef91000001e3b1df20ffc000d41c7ff0ff800125ca0320ff4001406c9160ff000110898270fec00186a506c0fe800119d892d0fe4000a398fcc0fe000292a24860fdc000d3a36d20fd8000cea7d1b0fd40047bfac9e0fd0000a4429de0fcc00338ca6880fc8000eb893070fc4000962f0df0fc00037ca45590fbc0009409fff0fb8000efc62670fb400117488380fb0003b626e7c0fac0008974f500fa8001b677dc80fa4000a19263b0fa000637363d70f9c000d25ccd00f98000b0a39720f94001876c32a0f90000dd60f200f8c000b9750ff0f88008d2b0ea20f8400129d37280f800014a7aa1f0f7c000c5bbe3c0f78000a3d599d0f74000fe4263b0f700026697ce60f6c001508e3040f6800111c5aac0f6400183a566f0f600015cd39860f5c000d9a34f60f58001112ed870f5400130fc7c9,
  0x115000100879c8114c00084208431148000fa83c85114400528ee3df1140001288fed8113c000df08bf1113800140a2a211134000dd8ee0b1130000a03743e112c006a0c15ec11280012904e031124001de5d3a3112000063ba51e111c003614c4c71118000efc03ee1114000705faa411100010508484110c003b27b21d11080008a6ddb01104000ca9b24611000030c1c89910fc000ad287b110f8004532c3e010f4000cb6229510f0000c7956de10ec0038ae308910e800120d2e2610e4000d8961d410e0000c60c43710dc001990c49b10d8000748ebf710d40019ad509b10d0001a213e3610cc001a87605510c8001aac53d810c40008f3b34c10c000267f0c8310bc0013e5bf7410b80014089ead10b4001a5901e510b0001106252610ac0016ae553010a8000a6c277610a4001357f12f10a0000e98f72f109c0013081f1310980011bdaab210940010730e4610900010363a61108c000cb55aa610880011850eaf1084000bad35d21080000cf0c547107c000beda0001078000a5618381074000994606210700007f456bb106c0005b7e81d1068586780c6e0106400097cad17106000058db61c105c00079eeb5b105800097636c910540009feb406,
  0x1250000bbcfba1124c001552149612480017fb950012440012250f121240000cb9d86a123c0008baf765123801b34bb4631234000768b39d1230000b00ebe2122c000f327199122800114f3a3b1224001908ee1d12200014f0fe5f121c00158970221218001d07f7e01214000b8f1c4112100017cdb8c9120c001026f5ba12080039c587be1204000978522e12000013e9660511fc002c34d17c11f800163a5e7b11f4000f32c1f611f00010c7276d11ec0010a35e8f11e8000a71e38e11e4016f5d875411e00005b11fee11dc000d465b6c11d8000c318cb211d4001a21850911d0000bdaee8211cc0010b1116411c8001408b60c11c40018442f1911c000102d1f1011bc0014ec741011b8000dcb076e11b4000e7ed09111b0000c79f1bf11ac000b0cb51711a8016f843ec511a4000b8ae66c11a0000f0230e9119c000b7a38ab1198001d855e5011940036bde01d1190000c43169a118c000ce8e8801188001bf93da411840010990cd31180000bb0492b117c00354e516e117800088ecc121174000f35bada1170001303ca5e116c0019abee84116800101ebc011164001679dde011600008927931115c00316d007811580009cdf908115400112d2b9e,
  0x1350000c8fd754134c00e0ae52db134800089bab22134400149a3a8713400011270f2a133c0009c55d581338004ac908f91334001ef24e2d13300013b3eb1c132c0012c604a81328000e4e81ad13240170309e8b13200006d01ed6131c000cdba0bc131800103bb6931314000ea4c68c1310000f11d400130c0010defc211308002457faaf13040013571fa51300000dbf32a512fc006872961512f8000cad91e212f40019d9a41c12f0000d4c1c5012ec00413d568c12e8000a4623c512e4000dd8346412e00034cabbd812dc001d1df47c12d8001be5e5f312d4000aee131b12d000129ac13a12cc000aaf20bc12c8000e34a0c312c4000aced3a112c00415b65d3912bc00066ac70c12b800082764b012b4000943657a12b00010b7ee6212ac001338a67812a8000ed6051612a4000bf9833212a00018eaceb2129c00214c4fa31298000d91f7f012940014f3dac112900020d9094d128c000972e96d12880052bd24be12840011da37241280002637fd69127c00169ea2221278000f940095127400a457da6312700008cc1f7e126c000a72579c1268000b04394b12640019f340691260001ff9f5b1125c002aadbad4125800152e390b1254003435e920,
  0x1450000e6f9f8b144c004fb7c69d1448000dfa560814440016c698fc14400009024c15143c0013e12e551438000ff63d881434000a27f3f11430011eee893f142c0007a4ddf31428000d43c27e14240013d2906b1420001399e758141c000d39b98f1418002ebd0c8d1414000ce3b0e214100014c1487f140c0063e39994140800073ae74d14040011af4c7414000014ba2bae13fc000c3ffefe13f80008c70edf13f4002f992a9c13f0001143cd0513ec000a826a9813e8003404620113e4000c7d978913e00026fe4e6f13dc000fa2628613d80018b3599713d4000f4319f813d0000df0d23313cc001aeb225613c8000fffb1ad13c400144ab39513c00007f2558d13bc000da6a25213b8000b5a91dc13b4000766b05913b00a5236c5c913ac0004a7cab313a800067a491013a40008c8f34713a0000e1bfb80139c000a75ed7b139800103207071394001060883613900010e4a9a0138c0016da64171388001058506f13840006c72f3e13800015cba44a137c001139ec811378002adb0699137400100973ec1370002b1c67b6136c000b8103be136800152711111364000bcd08f51360003241f92a135c00111309ff13580012775848135400154d5ee3,
  0x1550005e1463ec154c000ca44f221548000cdb32b51544000f9f71001540000c3b9218153c0009fb10a31538008beccf1c153400082c22501530001aad34de152c00094c9570152800273de326152400089e19461520000cba64f3151c000e564a5615180005fd082f15140075194b451510000bf4f642150c000b270b931508002475dfe01504000e03d328150000096dcaa814fc0021f426c614f80014c9863814f400151dfe7814f0001b3b99da14ec000cf26b5314e8000a2773f714e4000cb05f8114e001441f798714dc000825a4de14d8000a60bc3314d40010e91cff14d0001a135cc914cc002661a68114c8000a04f87c14c4001f20f65414c0000cc2153414bc0009a3cc7414b8007481c66e14b4000c4c092914b0000c02102d14ac00175c1bdb14a8000713fc5714a4004844011114a0000d58d57e149c0020e3362b1498000b6d6a95149400144d86c41490000eee5860148c0009ab319a1488000abd2b9c148400063dcc00148003ae27ac5e147c0004bc5eac1478000a8b161f1474000ae179c81470000f862c90146c001a453fe51468001c705e3714640011e928c214600006d89f04145c003f1de9271458000cbbffa11454000a883365,
  0x165000096631aa164c001342d7e41648000a2cdbcc1644000bd7bed11640001cdb8776163c0010deb6ae163800289399a61634000fad611f1630000ed3fcc4162c000a2b2d461628001b41cc221624000e2d24c416200019a3e26e161c000a438e9816180014c891e416140015f110fd1610000bdc9d81160c000c82b1a3160800105b204f1604000b34dcf6160000156088c915fc000c9bc9c915f8000a50bdea15f4000b10c67315f0000bb01b1215ec00085a15d315e80006940e5615e4000543c7cd15e01b2bc4370715dc00064996b415d80003ad35f315d40005a6712215d0000ae7b9b715cc000822476d15c8000b07c51c15c4000aa722a315c0000ed3ed5715bc000d10071715b8000c91ec6f15b4000fce37bc15b000197d815215ac0008f7442d15a800116164ac15a4000c3e540215a000102c35ce159c001665487d1598001a0f63451594000f8299e315900006ebe8d2158c0017e62c6c15880038f31da31584001b3f7e1e1580000ad2c1b7157c0032ac21971578000e6355c815740007fdc3641570001073f1a4156c000af61d6e15680008f8196d156400386954cd1560000a3bd303155c001c702f431558000db97473155400095f6613,
  0x175000130f122e174c00126179be17480008c07e771744002f5a2d561740000dfb6ad0173c002d4492f91738000b08fd6d1734001e212bea1730000c1956ae172c000c9f0eb1172800db3139161724000621940f17200009950588171c001234a7781718000b05c142171400220bcb111710000d05b565170c0024c856bd1708001825079c1704000f7368e91700000cde69cd16fc0008c0c19516f8013a27e1c416f4000732856b16f00007f1a5c016ec000a175cac16e8000c1a336a16e40020be201a16e0000eb57c9616dc001c0d100a16d80012dcdc4816d4000e1cba8916d00039ab778016cc0007ff05ce16c8000d6af89616c4001999cb3c16c0001671a88a16bc000c75134d16b8000d36ccf416b400940ade8b16b00008ffcc1f16ac000dfa321116a8000ec19b3f16a4000e8284cc16a0001754a33b169c0013c21b0d16980014c031021694001042b9f51690000e0ee8f9168c00720598c41688000e11b78b1684001c14d9d61680000986376e167c0011508bee16780008908e431674000cebc96816700075e1e74e166c000945c20e16680017e70af81664000f32c3dd16600008dc669d165c003c710389165800072283561654001090508a,
  0x1850000ce71a11184c00449e19c3184800099980ec18440007417fb31840000808b1ed183c002d7b95a61838000d20c087183400052b2d771830000a95f88c182c0089b2ada418280007ccf7c11824000eaaec191820000b192177181c00112273fd1818000ad3372e1814000bd3da42181000092153d5180c005cd6053418080009b188f11804001195f0431800001c160ece17fc0003ecbba117f8002233020d17f4000bda6c3a17f0001fbd7b4a17ec000d011a8c17e8000c00441c17e40010b5591017e00007a8b51117dc0119504c5f17d80002eab02b17d400089ff3be17d0000a7b728e17cc00101637eb17c8000ca51ac917c4000a50c4fd17c000428cd6f117bc000f4dab9b17b8000ba9147617b40009b6e10317b00050880c5417ac0007aeb68517a8001098f23417a40011a42d6b17a00009eeb44a179c002e467ff61798000b38902c17940010bcf7c617900009f5a7dd178c00148baad317880019dd404a1784000d803feb1780000a844c9e177c000c7ee1c01778000b05c2231774000866843e177002fdda903a176c00090883d417680005839ebe17640008eca8051760000c7a18d0175c000d3db0281758000f4f21591754000d7c656f,
  0x195000104f8f79194c000c7dccc21948000d73b4e719440010b750ac194000044b65f4193c00cf8ca7a319380005e168f71934000acb7ffe19300004255363192c0016e618e7192800096e64611924000ddc1e1a19200010a9501e191c000e1c33f719180005026aed1914002b2e23911910000a8268c3190c0010f0daf4190800077ea35d1904000d1fde6f19000009f8797918fc002516f56b18f80008422b8318f40019d5b5a418f0000a5b854b18ec0021ed797418e8000bb64a2618e40008cb097f18e00019ff43ab18dc0003b767aa18d800096fc94318d40013de4b4018d0000eef7a8518cc000ba7a78818c8001619a10d18c4000aa92eb818c0000ff67acd18bc00085668cb18b80008dacf7e18b4000c151ef618b0000b3fc80618ac000626a6ee18a800092ea40518a40007aeee8e18a000063fefb7189c088c26dc98189800047fdf43189400045bec84189000070857f6188c0007fb621018880005908d391884000b1d4d421880000f222e34187c000f205dcb1878000f6cc49d1874000339f4ed1870000e612313186c000c73feb81868000f0a0f5e18640013105b9118600005922883185c000c8040cb18580007b4bc391854000f0f0f25,
  0x1a5000046244ee1a4c000977c8511a48000304c4561a440005a106801a400343c09ecc1a3c0004eb69991a380004967b141a34000331e61f1a300009006bb91a2c0004f8cd0d1a280007840e821a240005c707931a20000fa718af1a1c000f2e037e1a18000f225ab11a140007d4aaf41a10000319d9e21a0c000ed537b41a08000b394a9f1a04000e9c29f61a00000cf172fb19fc00064b84bc19f8000eadea8419f40008e4ca1e19f00008b3741619ec0007059da519e80004805e8d19e40082e2643119e00008abeaa119dc0005f7673d19d80021a5606b19d40005b194e919d00010122ef419cc00098ac5bc19c800037405c319c40052081f5c19c0000535d3a819bc000c66330f19b80009a70c9019b40009e73c3819b0000998066a19ac0044ffb92d19a800036bd8d619a4000a42dbc019a0000edf47e6199c0003781e5c1998000a5e387b1994000e2917bd1990000ee51ba7198c0008cd167419880004df4953198400dfa480701980000e0d7dc7197c0003b693381978000d3b5a2e1974000cf09c041970001395b0d3196c000ae02f3c1968000893be421964002b1894201960000da4006c195c000b2cccd919580020817a2d1954000808f0a7,
  0x1b500001eac9801b4c0006a477d71b480005a29ada1b440008dcafce1b400005e65b201b3c000a4d77c11b38000b120ae41b3400197b672f1b3000040ab9401b2c0005d1eeef1b2800089809f91b24000c7a42dd1b200006ecf5cc1b1c000578eb1f1b18000d344c641b140003e047111b10001b20f1381b0c00044cd6471b0800069b190c1b04007bcc21561b000007029ee31afc0006dff11c1af8000899a9021af400036199ac1af0000dcfdc091aec0005a2d5731ae8000601d0901ae4000699398e1ae00005cd0ab21adc00082789401ad80002ace07e1ad40054509a4b1ad0000385026e1acc000b91a6311ac800039d574c1ac4001258ce0a1ac00006f3e6791abc00091fc3491ab80025d177541ab4000acc44761ab000057be7491aac000d05e0741aa80002f7a0811aa4001fc4cc231aa0000e039c9a1a9c0005e4e3331a98001b5345f81a94000501897a1a90000747a6041a8c000c02e13f1a88000ad990291a84000de46d341a80002f8f8ef51a7c0003e44cd81a78000ac823901a74000c1967641a70000c8e6ed11a6c0004248a8f1a68000743ff841a640010f6adfe1a600005cca7ea1a5c000abbf1ea1a58000428a2cd1a54000b08e910,
  0x1c50000389d2d01c4c000b5476d41c480004826c081c4400033e13261c4000076570791c3c000473fe521c3800034e14061c3400074f15de1c3000055517361c2c00024a35701c280005c579461c240002a8bfd61c2003233a450d1c1c0001eafaf21c180001e8c8911c140004987ed21c100003dd42041c0c00050a98fd1c080004fcb1c51c0400049111971c00000fd6c3681bfc0005e8d6a01bf800030f41821bf40008989b391bf0000530eb621bec00031dfcac1be8000cd10f501be40004211b771be000084cdd641bdc0008c52c401bd800074aea001bd40015fee0631bd0000373878f1bcc0003827c2b1bc800067ed0501bc40002dcb6f11bc00019d260ca1bbc000352f3991bb80008986dca1bb40010def3561bb00003c2d2e41bac0009cc34531ba80004deb83a1ba400045ee9961ba0001013c2ff1b9c000b595c981b98000b3615601b9400055123281b900027300cfb1b8c0004982e7c1b8800037642b41b840007f1048f1b80000e55d7ac1b7c000c157a3e1b780003a2b6251b740008ef94b41b700005d93b201b6c00063755611b68000b69a2d31b64000307f58a1b60000828d3551b5c000395bea01b5800de967aee1b54000426fe9e,
  0x1d50000453f0671d4c0007aa4ebc1d4800038ab2ad1d4400047afaa71d40000e1dca721d3c0005e3cd901d380007e1c3e91d340002e060281d3000028c8fdb1d2c0004f1115d1d28005f3876d41d240001dc40c41d2000029e8e991d1c00076c562b1d180005bab31b1d1400022619e21d10000ef72d961d0c00063f3ae61d08000678c93d1d040002d4f1e21d00000797cdb01cfc000d903fff1cf800025723d71cf40001d6b7f41cf00028d8d4851cec0003e7626d1ce800066055da1ce40006795aa31ce00001e8fd741cdc001c9c0cb91cd800040eada61cd40005f3550f1cd0000746b7d41ccc0003c3d65a1cc800078b9c991cc400062017481cc00002880a9c1cbc00073ad5911cb80002706d931cb4001af45ce31cb0000a51669f1cac0005eeff151ca80003731f7b1ca400047cb3391ca0000b62b14f1c9c0004297de61c98000233b3ca1c94001075906a1c9000049dc5541c8c0002d1aa011c88002849fce01c840008aa9d991c800003bf2a741c7c000b985f3c1c780006a7b0371c7400024701b21c7000069e0a991c6c000719aeb31c680004b38af81c64000bfd78661c600003419f631c5c00063da99e1c58000aeef6c21c5400043a58b1,
  0x1e5000025ff3621e4c0002e220ee1e4800768ad9e81e440001a3a7541e400003a42ee11e3c0004d8ebfd1e380006c246181e34000353cf831e3000063057cf1e2c00033700b11e280001c4ffc71e240019817a701e200002d5d1c11e1c0006f911a21e180004c8610d1e140002779b441e100008b595e71e0c00036ec6011e080002d304301e0400051f8d2c1e000002bb0c4f1dfc0008de30f21df8000314cda31df40021e639361df00002d72d391dec0002d7e97e1de8000508c9511de400026b23af1de0000414f38e1ddc0002fd116a1dd80003222bd11dd4010e5cc9561dd0000200407c1dcc000267a9881dc800028c34a81dc4000436a2d91dc0000b7b95f01dbc000447ccf51db800035a27df1db4000662247e1db000055d06751dac000317339b1da80006d06b3e1da4000288a6771da0000d03f2b21d9c00099b081a1d98000293a19c1d94000493a8711d900003ff12131d8c0005ff30531d880001cbb7421d84001f3bb0ce1d80000252d0f21d7c0006b540a31d780002ece1e31d740005d212dc1d70000dc6808f1d6c0004e901351d68001738c74e1d640003ff5a0e1d600003a3f53c1d5c0005c0d5db1d5800061412af1d54000585c12c,
  0x1f50002020ac6e1f4c0004c197db1f4800046bed341f4400029423d71f4000108b8d7a1f3c00054d42a91f380002bf62311f34000a73b1f51f300002c85d3a1f2c00035878371f28000247b30b1f240003d2e7e81f200006f302eb1f1c0001f42d771f180008ecefe11f14002268db051f100003ff2f731f0c0002a1fe0a1f08000501ca051f0400032cb25c1f000004bac2d91efc0002825e331ef8000789e53d1ef400072981061ef00004a8c6c91eec000a85cf731ee80002da4ca11ee40005d8d4b01ee000020b9b791edc000b4a7f101ed80006f7a3bb1ed400051b5e581ed000021a4d6e1ecc0003b8e6d71ec80005b24eb51ec40004a8a59c1ec000520389d41ebc000507d59f1eb8000696cdb31eb40003c821781eb000026675071eac0002ce02f21ea8000384147f1ea400052670391ea0005b090cea1e9c0002711f0a1e98000289e08b1e940004a783741e9000036c59df1e8c0003ea382e1e8800046184181e8400076c679e1e800002db4bf81e7c0006ff0af81e780001f97d911e740007e730ec1e700003244e7d1e6c000a78ae001e680007e301201e6400032f80451e6000042c216d1e5c00042e01291e580003906c231e5400060ccc03,
  0x20500003355a8a204c00044735c120480003ff21e42044000b8b559d20400002431d11203c0009a1f6a920380001d0487b2034000651e5c320300002099e6e202c0004420e19202800063ff6ad202400048dde18202000026b69cc201c0005485a6c2018000b4a3f0a20140006a8d622201000036bf06e200c0005a5a38c20080007d28615200400024cb0ef2000000bac6f071ffc0002d54b081ff800066e68de1ff4000cde7fcb1ff00002fc433f1fec0002c676b81fe80006c343731fe4000d0294b11fe00001f9803f1fdc0003f43e751fd800025bcf4f1fd4000c383c891fd00005d0df4a1fcc0003b0e3d81fc80002e278081fc40002b9eb2e1fc0000da8932e1fbc00065b35261fb800020010911fb400025f8bdd1fb000062410561fac000ee65baa1fa800032fe0461fa40004cd063e1fa000062e23731f9c0003901f0a1f98001bc44d8f1f9400029968101f9000083fb1371f8c0002a3b9bc1f880002ae8fc11f840003b8a4e41f800002b55dcb1f7c00201a127f1f78000240fe221f7400022437ab1f700003a730081f6c00029f63a01f68000b0426ba1f640002c8a0421f6000279e01201f5c00026eea761f5800026b2fef1f54000275875a,
  0x2150000511aad3214c00023eb5ef214800049fd4ef21440002f5d16d214000030e7309213c00046424f42138000218278a213400042fd37e213000069005bd212c0004aabe08212800033c281521240003e7f45d212000033eb405211c0003d933fe211800037b80762114000378829221100002aab781210c000376949e2108000336520b21040002c43673210000034e4c2220fc00028e5abe20f8000234b84720f4000282bc9e20f00002c2388f20ec0001ef5b5320e800021d316c20e40001d86c7320e00001b7cd7c20dc000176a2ca20d800012f88a120d40000f0098820d127a4bfeaa920cc00072a00c620c80000e3c84f20c4000108d45420c0000150b24920bc0001aaa3d120b80001cec1d720b4000206c70920b000021c5ebb20ac00022d722620a800029f4ed220a4000277913920a00002eb5e4f209c00029ea4f62098000379d6a52094000314278420900004290263208c0001fcee5420880003c82c8c20840003296e3e20800003646c60207c0003e64e2920780003892802207400042c903220700002e07578206c0007daae10206800040d686720640003519f0620600002ece2c0205c0002da999820580003fb7ea920540003eba7f1,
  0x226000029affae225c001f0af2f82258000270785a2254000520991f22500004dbb0fb224c0002d0af19224800034313d72240000269d6d8223c0001fd53f22238001b5c1533223400024d555f2230000306382d222c000255cff722280002985fcf222400059648dc22200001950803221c0020a4555322180002df1c312214000291231b220c000388033f2208000614a9a22204000b258b9f220000030a3b6921fc00062fbc6d21f8000224ee9c21f400023f093c21f0000c81b03821ec00046a183f21e80002a4fbab21e40002475f1221e00003896cd721dc00033741d321d800024bd85021d0000a525dc721cc000294039721c8000481981721c4000c23517f21c000025932b321bc000536fad121b8000363873b21b4000249f50b21b0000903799b21ac00033760c121a80005adb38521a4000c2caa6e21a00001f36467219c000aace7b42198000418587721940002ad811d21900005777c06218c0002e74d672184000509ab1b218000033c34f6217c000570710a21780006554f512174000189d05a21700006a2918c216c0002b57d7f21680004203da021640002256f3a2160000948fac9215c000588b0bc21580004114be721540007122442,
  0x2384000200108e23800005c98b9323780002c0c3ac2374000425e990237000037da66b236c0002c87aa7236800035d6d5f23640001be617b235c00044733a723580001b931ca2354005655682923500001a47a22234c0001ba340e234800028dd0e5234000024d2335233c0003fa3a7f2338000191f54223340003ee8ebe23300001f4d9bf232c0002f2a71a2328004e27c54123200003260780231c0002cc30f323180001a500f32314000934d7462310000266ea3d230c0003a03ca923040003faccd723000003734e8622fc000c4d4ebc22f80003625e9d22f40004543c9922f00001e5650122ec000b2d08d122e800021df2a922e0000655aab122dc0003a6519122d80005bbe77322d4000243ef7a22d00002afc77c22cc000459492922c8000261e0af22c4000218929722bc00016c41f822b800270b6d1c22b400023ebbf722b00005ff99ed22ac00026009de22a8000603aa8022a40003ae72ff22a000025aaf3622980002f43b3822940002c2ccad2290000908bfa2228c00022b34932288000bce8e66228400064f726622800001923a99227c00026a099f227800052dd8e322740019233df0226c000253655f226800039818b3226400029605b1,
  0x24b80006b95cf624b40002692a4e24b0000595f6c124a80003536d7f24a40001b7b83124a00002193d62249c0004aeaad724980002e59cea2490000228663a248c0005c7f6c4248800027db65c24840001c771ce247c00028afb4d24780002f79c87247400d82265be24700001aec45424680001b5407e2464000266f9072460000217ad71245c0003b26a4124540001f1cf06245000024072cb244c0001cc197624480002653c3c2444001c170a6f243c000188524724380002b9ef65243400025f36ab24300005f5d8d5242800023b31c024240003ea69d1242000034dd99b241c000290fa4424180002021a5324100006569593240c00026fe6b624080003d3be0324040004c88d5f24000002c8a5da23f8000bbd061e23f40003563ab023f00003c1173023ec0002013c4f23e80007b9b48823e00004484def23dc000299314e23d80002d4daa823d400021b1d7b23d00002f1a28e23c8006137079c23c40001474f0323c00002443ec523bc0001ef282223b8000200e98423b000026af43923ac00049f84d223a80003aa41a223a4000205326a23a0000332ecb6239c00097b12842394000745d3d423900003b73f1f238c0003115bd2238800064e7d04,
  0x260400022b919c26000001ac6b1b25fc0019f8796125f40001b66b7f25f00001e3f6a325ec00020bddcd25e40003f07b0025e0000347a19225dc001316bf1725d400042e97df25d00001ba883925cc0001ae955a25c40009854d7d25c000037edcef25bc000218adda25b400027c947225b00006e1003725ac000207ad9925a40002dfadb825a00008b2650f259c0001f600b225940004de1129259000032bf293258c000250eb24258400023d4c9c258000015cfc5a257c00514c6c07257800015481dc25700002a00230256c0001b5e50d25680001d8672d256000030a89f5255c0002a9b34b2558000297c49e2550000c9320b3254c000303d6e625480002b12c5d25440002128181253c000418cda72538000794955325340003a1c865252c000256e7b325280001cb414a25240003ce031825200002644f0a251800031500f4251400176d33c62510000186132425080009ce01d42504000203cc70250000048427c724fc0004cb03be24f40001c0f59624f00001d6e24f24ec0002af159824e8001732312824e0000196f27724dc000232ac4c24d80003b85d7324d40001f056a924cc000410dc0d24c800026ae2c724c400028dc11224c0000308e7b3,
  0x2768000140d73d2764000138a1b72760022ecd4e5c2758000144ca2b2754000106ec00274c000144a88d27480001e92c0127400001bce670273c0001be922d273400024bf44e27300002ba7326272c00028520af27240002e57d36272000034dbe8027180001f0f6362714000229b8d227100002345ad227080002d89ae527040002cb102326fc00029013a426f800029aa35f26f0000238383926ec000314118926e800029ea48626e0000323434d26dc0002e888fc26d40004f17ee026d0000615d43926cc000212e88226c40001b554b226c00002231ead26b80001db7d2d26b4000245362b26b000030c12ee26a8000395f72f26a40002cb8db6269c0001e5b89d2698001d753bed26940001afc4ca268c00032ae20f26880002077769268400033a91e5267c00017d1271267800016b4f3f2670000c176be8266c000259882726680002faee5b2660000492ed9c265c000386831d26580001d5ab09265000028c97bb264c0001c6b0982648000eac200f26400002ecec0a263c0001b9560826340002a8b4c6263000038e8f0e262c0001d05c2a2624000436cc2226200003ae5da3261c00028037d42614000369dd9e2610000567598b260c0001d4274c,
  0x28e80002119e0d28e400021a988d28dc0001417f2c28d8000333411d28d00004a0a42e28cc0002671f7428c4000441395c28bc000186319228b80004f311a528b0000290229f28ac00018520cd28a40003b7b9a328a000015a4b6e2898000ac16e9928940001cd67d5288c0001d8b13f288800055ab76d28800002660aa6287c0002b5455928740001e8e64c287000029a036e286800032921db28600001c32302285c000a60f76e2854000373aa2128500001ef88a82848000216aeda28440001a9dfd2283c00023af9d7283800022959e62830000afc40f1282c000496999d2824000170c67928200003216e762818000127cf6828140002c9e5bc280c00018f7c9728080001f8bed828000002d20dca27fc0001f1b08527f80001c73efa27f000091db07927ec000385b56d27e400040ce4d527e000038b9dbd27d8000256eaaa27d40001e4647627cc00028f425d27c800029a4d8127c00003f5486927bc0002f6678427b40002a6a47f27b000018ed61127a800020bd1e127a40001c1ebf7279c00018a11b42798000b3bca5827940001f7d9a9278c000216f4f22788000275d4c6278000018c6c00277c00026d3a1e277400023d98812770000198ac3c,
  0x2a8800030de1212a800001a33ae32a780000f9fdcb2a740015ea5df32a6c0000f5ea5f2a6400028282132a600001f40cb72a5800023f30b92a5000093df20d2a4c000138fa392a440002da60322a3c000293d4ef2a3800014540592a3000012466a92a280010fb20362a2400017216742a1c00014ab4c42a14000226aea32a1000033a3f662a080001e06d8e2a04000141aee429fc00027934ed29f400029502a329f000027a0b8129e80001da6de629e00001ee427329dc0002dc54c029d400011aef0429cc0003a99ab829c8000240e66a29c0003d1d7cd429bc0000d5ca8429b4000165b9e729ac00021bd23129a80001611da129a00009a0c873299c00037bc19629940002d1f637298c0001d22fac29880001d43db8298000021c1530297c00019afe4f29740001bd7f7f296c0005fef11b29680002937b5e29600002895643295c0001ca715829540002312fe9294c0009699cea294800017a664d29400009b7badf293c0004c5636f293400013d2ed8292c0003bdb9eb29280002102d2e2920000252a84a291c00027e3709291400029e20a8291000015bb0c329080001567ecb2904002f128cfc28fc0001840e5728f4000126400c28f000019c336b,
  0x2c480001c10e3a2c4000019fc8c02c3800013552132c3000010a36bb2c28000291806e2c2400018b1d162c1c000178b7262c140001c456e02c0c0001d71c272c04000453d3fb2c000002435c732bf800014c06912bf0000134e1652be8000277a11d2be00001d918c82bdc00017144d82bd400018e36a02bcc0001440f182bc40000dc42d62bc000a4c6485e2bb800023717652bb00000d559352ba8000105044d2ba00000f1999d2b9c00011599112b9400020899aa2b8c0002d981642b840000f19d7c2b8000019a814f2b780003a9fc162b70000138c6512b6800025a749b2b640001a514de2b5c00032e07be2b540001c411782b4c00023b7b512b4800015947112b400001795daf2b380001f99bb02b300002ed86d32b2c00021c58a12b24000128e0f12b1c00045997b82b140000edfaa32b10001962fce12b08000132f3572b00000140416f2afc00032fc80c2af400039d1c1d2aec0001f0f13b2ae400017c54422ae0000189bd0c2ad800018f3b1e2ad00001b4a4882acc0009c4fdf22ac4000152edea2abc0001d60fa52ab80001a90fe82ab000046830cf2aa80001060b462aa0000399fbbe2a9c000215e19e2a94000326d4792a8c00043dcfa7,
  0x2e2c0001000ef82e240002ee75052e1c0001442cd02e14000382afad2e0c00017aab2b2e04000255e98d2dfc0000d5a9012df400011ee5082df000092cf9552de800025ed6fa2de00001097bda2dd80001025e8f2dd00001a33ad52dc80001c5c7062dc0000131b5732db80002ec606a2db00007039aec2da8000120c95a2da0000170d5752d980000e2435d2d9000013ed4ff2d88000265f0312d8000013eb7722d7800010ced372d7000013c23e82d6c0013852f862d6400015d9ac22d5c00015faf962d5400017322052d4c0001406e122d440001f723122d3c000186dcdd2d3400012e1ff92d2c0002815eca2d2400025c91942d2000011150622d1800042e28492d10000164e3b62d0800027760272d0000017fdd952cf80001b939072cf000019962e02ce80001d4d93f2ce0000763c0ca2cdc0000e30c002cd4000136e9f52ccc00014053b12cc40001bd24292cbc003d074c1b2cb40000d9883c2cac0001858b942ca800018b1ec82ca00000d93bd52c9800039938e42c900001293f502c88000184d4c22c800001400de62c7800019bdb9b2c7400041979712c6c000165f6682c6400026998d02c5c0000fd91c02c540004243abc2c500001e861ec,
  0x30400001412bab30380000e2139d302c0000b78f7130240001350b52301c00055b84253014000114388e300c0000f3ff1330040003010cff2ffc0000ba425f2ff0000154090b2fe800011e87aa2fe00001b5d7792fd80007124a3d2fd00000cfd0432fc80003ed95892fc00000ae6b8f2fb800036db0142fac00011098022fa40000ebeb3d2f9c0000fd3bbd2f940001960f8d2f8c0000c8998b2f84000418753c2f7c0000b158dc2f7400015d35752f6c00015593e52f640001cd6da92f5800011972642f500000d281872f480001db16d82f400001c42d392f380003a528ef2f300001336d682f280000e82b8e2f200000fe011f2f180000e78cbe2f100007c3031f2f0800014132c12f000000ec73dd2ef80001229b352ef00000dbb3542ee800012fe7fa2ee0002ea1c3ea2ed4000158ba7f2ecc0000d56ab92ec400018d63aa2ebc00033310162eb40001a85de32eac0000d6959f2ea40001352ee32e9c00025f5d4e2e940000f8b5a72e8c00036685e02e84000131b72c2e7c0001175dd42e74000177dbcc2e6c00012578d72e640001c031862e5c0000c622222e540001c96bea2e4c00161854982e440000ed58f72e3c0000ead0432e3400010998b6,
  0x328400039fe211327800118fb99c327000008f58c932680001469aae325c000090f2f132540000ef1aea324800009578e432400000a3082832380000e90e15322c0000ae4934322400022aaf64321c000146f9b83210000125264d32080000c657c2320000016c97a631f4000115fcd331ec0000c0487331e400010c0c2f31dc00018a712831d00000b1b62031c80000f654ce31c0000192d89631b40000d104dd31ac0000984aa731a4000322677931980000d72c9331900002423d2e31880000b9ad5731800000cee51931740000cfddb3316c000155c05e31640000c18f08315c0000b7d7c431500000b97dcb314800008fb71f314000009ea57d3138009d64e0b5312c000108eeb23124000074e2a3311c000097c9e031140000cfd17631080000b0887331000001671e4730f80000acfbab30f0000172376830e40000c2459e30dc0001812ab030d40000e32ba330cc0000d92dc830c400032b41b130b8000100190030b00000e707ac30a80001bc46e330a00000bd579d30980001fb3165308c00010e4da9308400016760ba307c00024ed0253074000150a8ce306c0000b650ad3060000144721630580008a5bf8430500000b39d9930480000d49e6c,
  0x350000110eaf4a34f400006b198034ec000087443634e00000d5577734d4000078460d34cc0000d3f46c34c0000080150834b800026c4fc234ac0000c56b9234a0000088a94f34980000a31930348c00009255ab34840000849cd734780007e8cb3d347000007a9a9534640000f9c3f6345c0000a05c28345000007fe30434440002ee90fa343c00007e4a073430000287883a34280000b70670341c0000a2d7aa3414000123adbd34080000b72d91340000018df87933f4000126c5cf33ec0000bbdf0433e000007e8c7e33d8000076598a33cc00078f8f8833c400007235fb33b80000929cb533b000024b4df033a40000c8cb88339c000104fda43390000098779f33880001677758337c0000d6562833740000c663a3336c00018a5cfb33600000a5486933580001e46a18334c0000d4e19f33440000d2888433380000a5e9d53330000078c3223324000366a077331c0000bb181d33140000986d663308000480454133000000e1728832f40000f2589232ec0000b5447732e40001bbc47132d8000091daca32d000009744b432c40002f3193432bc0000ad54b532b40000a9120e32a80000a434a632a0000162aea532940000afe56d328c00007e9595,
  0x37bc000061b3f237b40000c2c3b437a80000a7cf78379c0000965119379000007a91a0378400008d45be377800007b9108376c0000737f723764000087878a37580001011847374c00006a15c837400000c4bf14373400014a6cd53728000064c9d9372000011c4abe371400006c0d1d370800005a79c236fc0000fd0bb536f000006320df36e4000125be6a36dc00008a654936d00000ab138436c4000092611736b8000069235536b0000799b12036a400003fed233698000062ac0e368c00007704ab36800000c539c9367800005d167f366c000100bacf366000014cc81436540000c514fc364c00009232523640000079b8033634000077b2bb3628000061d2bc362000066daf133614000052b46c36080001532da5360000007bdae835f40000830dc035e80000a56bc335e00000835f6b35d40000e7e4e135c8000060f01935bc0000cb072035b40000b30d1835a80002b17e18359c0000a51cac359400007ec9de35880000c2c418357c000103266d357400026cc75c35680000fee753355c00008b6b7f355400008310a035480000c06ccc35400000d9c325353400012c96ac352800009ba38a352000008de4d23514000087cf8835080000faf792,
  0x3ac80001127bdc3abc0000e3af043ab000004e36b53aa40000877b6e3a98000065d5c43a8800006929d83a7c0000ed67333a7000006885d53a6400004be3843a58000073add63a48000115a0803a3c00004fdafe3a300000f16f5f3a24000219a3393a18000048ce283a0c00004f0ddf3a00000059dc2939f00001109f2b39e40001eb1a9839d800006193b339cc000069949339c00000529c0639b400007705d539a80000ff7813399c00005737473990000052c57a39840000839cb8397800005e159c396c00026715e8395c00005b0414395000005cdb4d39440000b73a7a39380000f2828e392c000043c90e392000004fd377391400007dd37d39080001ed7c3c38fc00006f0f0238f0000074e13638e4000091d84c38d8000047161938cc0000936fde38c000007a464d38b400008dfd7338a8000062e325389c0000839047389000008a0328388400005b15de387800006d9594386c00007a742238600000c3f95438540000577467384800005a62dc3840002bf077563834000042de83382800004fc269381c0000c141933810000053a217380400010c257237f80000a6332837ec0000630ee537e000005fbeb737d40000ada8c437c8000079bd11,
  0x3e3000003c2b7e3e200000a522b93e1000003350d13e0400003990e23df400004febac3de800005d84f53dd800007080d23dcc00004739be3dbc000035de823db00000382f673da000003f78143d94000038ffc73d84000c6fd22d3d74000034ec1a3d680000293a6e3d5800002b0b783d4c00004e83cb3d400004dd96453d300000339d5b3d24000032f7073d1400004884e53d080000408c623cf8000039bbd93cec00004724bf3cdc00005884a73cd000006f64bd3cc000003a04763cb400007f4df03ca800003e193b3c9800003465cc3c8c00010ac7693c7c00004ab5a83c700000b70c913c64000042d0353c5400004497af3c48000157b9da3c3800003ee7453c2c0000593b073c2000008b2ecc3c10000054af843c0400007560423bf800004767cb3be80001dfa6bc3bdc000051d2da3bd000004a75773bc0000052a8bd3bb40000362abd3ba800025d642d3b98000038f5613b8c0000be64f23b8000005d7b283b7400005f094b3b6400009643513b580000392a2b3b4c00009bca303b3c00006d10a43b3000006c737f3b240000754ce93b1800004bd2ed3b080004fbcde53afc00005c64bf3af000003ad2b63ae4000095cf8d3ad8000046bbfd,
  0x4200000022614d41f000002b2bdb41e000002aea8f41d0000024951641c000001bd03841b00000168d0b41a0000f64f6bd41900000312c664180000015a361417000001c958641600000226e634150000029be254140000024cc7c4130000034f3e44120000036b0bb41100000320a8a4100000047c6d140f00000224cf240e000002e984d40d00000418bf840c000003c6ff440b0000022fe7c40a0000046debf40940000d8cc5440840000384b8140740000331611406400004328fa4054000098c16240440000297195403400006918eb402800003775f34018000051a1ea40080000263e143ff8000063e51c3fe800005e5bd83fdc00002b84983fcc000044fa143fbc00003205e83fac00017539b93fa0000028bcf43f900000541f833f800000f915353f70000026aa933f6400003b54743f540000593a733f4400005de62a3f34000030f3b53f2800005c4eb73f1800004a6fdc3f080000489ed73efc0000a813b13eec00003709df3edc000035ff7e3ed00000670de63ec00001e1033d3eb000002cb0233ea400007cd9f63e9400002aea053e84000030f72a3e7800005d63ad3e6800007137e53e5800004b11213e4c000028bfb63e3c00006a7df9,
  0x4650000081b81c463c000010390346280000573e1d4618000013cfbb460400001ceae445f400001ec64d45e000001d1a7845d0000022a07d45bc000024d75845ac00001e281b459800001a278245880000132a144574000163aa354564000084ed4d4550000021087b45400000150083452c00001a9a0d451c000026784e450800001e3ef644f80000157bcd44e800012a092044d400001f3cc544c40000170ea444b0000042582b44a000003ff1dd4490000017e6c8447c000024d92d446c0000362ffe445c000028485444480000166cef443800009cdce844280000193d324414000035ee7b440400001ddbcd43f400002f697243e000004ff4b243d000001d1f5543c000002068cf43b000001c2baa439c000022b2a6438c00019ee2ca437c0000160a36436c00001f1465435800002cd59e434800007cb6a74338000047e32b432800001baccf4318000031891c43040000248fc542f400005b3f0242e40000256cca42d400001de95842c40000426b4342b40000315e8b42a00000246b3842900000358a704280000034398d427000001a5818426000005dffa04250000029f5c8424000004a5a164230000034483542200000223d3e421000003551b7,
  0x4b3800001188444b2400001a1a644b0c000010ba654af8000030f4824ae40000183b254ad000000a91e04abc00000efae04aa40000301cd04a90000027b1b24a7c000018f92c4a6800000b28c94a5400000f839e4a40000010464a4a2c0000181ded4a1400001a36e44a0000000ef8d349ec00001b597d49d800000eedfa49c4000039dc0549b00000136f47499c000010870b4988000011c9994974000010914a49600000113992494c0000111d5e493800000e357949240000164904491000000f8cf748fc00000f591948e8000380d45848d4000009365f48c000000fd09748ac0000164077489800000e622e488800006f4d15487400000db46648600000205ac8484c00000fe0ef483800001b18ab482400001bfec1481000000fab1148000000186f9647ec00001b31ed47d8000013b48147c4000021887447b000000f35f547a0000017fba4478c00006529f247780000170aed476400001b832e475400001a812247400000174330472c000050c8f3471c00001233804708000015108c46f4000031217446e4000016c35d46d00000226d2f46bc000019f73246ac00008a442e4698000013473646840000171bea4674000016685346600000108f96,
  0x50e0000006f56650c400000a88c250ac00000cde00509400000a4491507c000008af3750640000105249504c00000916555034000006a0c1501c00000c729e500400000f0ec44ff00000048dbc4fd8000019917b4fc000000b3a0d4fa800000678464f9000000dfdc54f7800000e006f4f6000000613f94f48000006c3024f30000027ac184f1c00000840744f040000077b7a4eec00000f60224ed4000007fa564ec00000ff46534ea8000005ac994e9000001120ac4e7800000751eb4e64000009b71b4e4c00000d69b54e34000009c0204e2000000919274e08000009cf124df000000ea3134ddc00000cb9624dc40000080cb74dac0000658cf64d9800000d61ee4d80000009d3454d6c000007c2864d5400001454ea4d3c00000b8fbf4d2800001016d74d1000000b185f4cfc00000f3f514ce400002a39674cd000000b7cd24cb8000019c63b4ca400000af63a4c9000002fa9a34c7800000ad2bb4c6400001098094c4c00000c3f034c3800000a572c4c2000003171b04c0c000008ba234bf80000680b2a4be0000009f3634bcc00000b06474bb80000256f674ba000000aa2974b8c000010ba114b7800000f67624b60000017fbc24b4c00001a1e5d,
  0x57700000175b6f575400000395d357380000029302571c00000e907757000000022c9e56e4000005baae56c8000003fb8a56ac000006886e56900000047fd856740000047bac56580000030cb6563c000006b821562000000d31dd5604000002a7ff55e800001e11d555cc0000030e0b55b4000003d478559800000b0a3f557c000003c157556000000780f155440000043a4e552c000009113b5510000004be0754f4000004c65654dc000006c78b54c000000453f454a400000e9f68548c00000441895470000004071954540000200dd4543c00000487a854200000056ea3540800000793bf53ec0000057a9453d0000004508853b8000005765a539c0000074262538400004af34f5368000004014c5350000007d27753380000080d2f531c000004b0ca53040000045fd852e8000005ca7652d0000009b00252b8000006075f529c00000756b8528400000f7abd526c000006a53352500000081631523800000867785220000006a38e52080000f04c5151ec000003fc6951d40000066b5b51bc000004c2f151a40000096487518800000a0d385170000005c0aa515800000690835140000007c01b512800002a583b5110000008c33e50f80000063ad6,
  0x5f2c00000159775f08000001d0235ee80000011de45ec80000017a3c5ea40000015eee5e840000017f805e64000003795c5e400000010c245e2000000923c05e0000000170ad5de000000134675dc00000058f8e5d9c00000129a95d7c000001d1585d5c000001aec25d3c00000308de5d1c00000155d65cfc00000234b35cdc000001a9655cbc0000020da85c9c00000b8b335c7c00000147cc5c5c000001b7fc5c3c0000033ffb5c1c000002dba85bfc00000279155be000000595365bc000000185955ba000000446ad5b80000002b8ec5b60000002cba85b4400000217be5b24000002bc7c5b040000037c975ae400000219a35ac800000846bd5aa8000001d1da5a8c000002b9495a6c00000219f85a4c00000233ed5a3000000341f35a100000032f9459f4000001af2759d4000009ac5d59b8000002449e5998000001e2aa597c0000472b32595c000001feec5940000001bc4c592400000400b35904000003235158e8000003357258c8000003ce2a58ac000002ae38589000000378f85874000003d7a5585400000394935838000002a134581c00000448815800000004637457e400000239b457c40000064df857a8000005c265578c0000027122,
  0x6864000000902b683c0000004f946814000000bdc867ec000000bfd667c40000005629679c000001230067740000008bce674c0000007d766724000000f82266fc000000ba4e66d80000008b8966b00000011b576688000000a64166600000004e6d663c0000029d9b6614000000aa6365ec000000715265c8000000d51265a00000008b786578000000b67465540000008940652c00000088b46508000003338264e0000005db4764bc000000b0d8649400000094af6470000000f421644c0000009b8264240000009b07640000000129e563dc000000aa4b63b8000001379f6390000000a3b8636c0000009b02634800000221316324000000eafe6300000000ae3462dc0000010fe862b8000000e65b6294000000ad38627000000cbc46624c000001368d6228000000a0256204000000e3d661e00000013f7d61bc000000bd716198000001d6426174000001c4cc6150000000cca661300000013cfb610c00000176c160e8000000d9e960c400000124c260a4000001d9ca60800000014a6d605c000001164a603c00000217f46018000000ec4a5ff8000001760a5fd400000139a55fb40000144c725f900000035c2a5f70000000deac5f4c00000125b3,
  0x739c00000012267368000000141e733800000041e773080000001c5b72d8000000e2e172a400000014a572740000002c307244000000168b721400000035d471e4000000288771b400000019b37184000000217671540000002582712400000023fc70f40000001b3370c40000003f0a70940000002c5c7068000001a33170380000001f9170080000004c4d6fdc0000004d176fac00000021b46f7c00000020956f500000003ec66f20000000309a6ef400000036506ec800000028966e9800000033796e6c000000e77e6e4000000026586e1000000031fe6de40000003b0a6db80000003a3e6d8c00000048c16d600000013af86d30000000293f6d0400000068da6cd80000002ee66cac000000841e6c8000000034376c540000004f4b6c2c0000006ce36c0000000052ec6bd4000000625d6ba80000004b436b7c0000004acc6b5400000076f16b2800000038f36afc00000050116ad4000000e2b46aa800000043ba6a800000003ed56a54000000610b6a2c0000003b8b6a00000005b24e69d80000004c0b69ac0000004b8869840000004c22695c000001d0dd69300000005175690800000074ac68e00000007f3568b80000007477688c0000006c90,
  0x81840000000422814400000003bb8108000000261680c8000000034a808c0000000413805000000007db801400000004217fd4000000047c7f98000000064a7f5c0000000d0a7f2000000005d87ee4000000135f7ea8000000044f7e6c00000005ae7e30000000085a7df800000006e47dbc00000010987d800000000a1c7d480000000e6c7d0c00000006907cd40000000ae87c9800000007be7c6000000009bd7c2400000009657bec000000060e7bb40000000a617b7c000000135c7b4400000006127b0c00000028757ad000000006cf7a9800000007907a6400000076c17a2c000000083379f4000000085279bc0000000e0679840000000be879500000000cc579180000000cd178e00000000e2478ac0000000ecf78740000001a4f78400000001036780800000019e377d4000000144c77a00000000ebd77680000000ff377340000001c1d77000000000d3a76cc00000037b076980000000e787664000000147576300000000db775fc000000811c75c80000000f1575940000000edc756000000046457530000000121974fc00000015e774c80000001adb7494000000110074640000002710743000000020ad7400000000186e73cc00000033ae,
  0x933c000000019f92e800000000479298000000006e924c000000009191fc000000005691ac00000002c6915c000000007a9110000000010d90c0000000005f907400000000c7902400000000868fd800000000a98f8c00000000ac8f4000000000ce8ef400000001738ea800000000d08e5c00000000fa8e1000000001708dc8000000011c8d7c00000000d08d30000000011b8ce800000000b68ca000000001a48c5400000003558c0c00000000dc8bc400000000dd8b7c00000000f38b3400000000d58aec00000001198aa400000009f18a5c00000000f38a14000000016689d0000000023c89880000000106894000000001b888fc000000019d88b800000001c5887000000001c9882c00000002b187e8000000018787a400000002ba8760000000014d871c00000009f186d800000004b786940000000249865000000001f2860c000000050a85cc00000003d5858800000001ef8544000000024d8504000000041384c4000000027384800000000289844000000003a1840000000005e683c0000000032c8380000000033983400000000721830000000011eb82c000000002548280000000048c8240000000036a820000000003c081c400000002eb,
  0xaa8c0000000003aa200000000004a9b80000000003a94c0000000005a8e00000000003a8780000000012a810000000000aa7a40000000003a73c0000000005a6d4000000000da6700000000009a6080000000006a5a00000000009a53c000000000aa4d80000000008a4740000000009a4100000000021a3ac0000000008a3480000000009a2e4000000000ca2800000000009a2200000000047a1c0000000000aa15c000000000ca0fc0000000011a09c000000000fa03c00000000109fe000000000199f80000000001e9f2000000000109ec400000000299e6400000000169e0800000000169dac00000000109d5000000000499cf400000000269c9800000000189c4000000000189be4000000001a9b8800000000229b3000000000c39ad8000000001a9a7c000000002f9a24000000001b99cc000000002d9974000000002d9920000000003b98c800000000229870000000003c981c000000003c97c400000000d397700000000039971c000000006996c4000000002d96700000000075961c000000005295c80000000053957800000000329524000000009c94d0000000007c94800000000041942c000000006e93dc0000000048938c0000000061,
  0xbc440000000001b9380000000001b6480000000001b4600000000002b3700000000002b2f80000000004b20c0000000001b1940000000001b1200000000001b0ac0000000002b0380000000002afc80000000001af540000000003aee00000000001ae700000000002ae000000000006ad900000000003ad200000000002acb00000000002ac440000000003abd4000000000fab680000000003aaf80000000002])

def p12 : ℕ := unpack 12 (concatWords [
  0x03500000083921034c0000080be003480000de392f0344000005941003400000065bfd033c00000689330338000006748c03340000070bd10330000007a90e032c00000af18403280000065ce3032400000794ec032000001710a9031c00000489130318000007437f0314000005d6e8031000000a5cf1030c0000058ea50308000003feb50304000003b0980300000002db7302fc000002342302f800003e9ad602f40000022feb02f0000002710602ec000002379e02e80000026da102e40000035bc902e000000287af02dc000001f4aa02d800000697f602d40000025c6d02d0000003669602cc000001a33702c8000001b8ac02c40000015d7302c0000000f37602bc000011cabd02b8000000a5dd02b4000000bf2402b0000000d46f02ac000000c13b02a8000001102302a4000000d2e002a00000020838029c0000008f260298000000c5bd0294000000f30d029000000096e7028c000000629202880000004c500284000004ff6302800000003db8027c000000443e02780000003f4e027400000055d802700000003f70026c000000927e02680000003fc802640000004b3a02600000002df2025c0000001ec902580000016db3000000061c161e,
  0x04500000c2bbc2044c00009ab636044800006dfd3804440001500cf7044000008a24cb043c000063cd34043800009f0dff043400006c587a0430000060a9b5042c00004dfa54042800004222920424000047f80b042000003c1633041c000034967b0418000ade47ae041400002f4c840410000032dffc040c0000378a7f0408000033f8a1040400003eaf98040000003e445803fc00002c020903f8000040ac2903f40000376c5203f000007285f203ec00002b1db303e800004a738803e40000347d6a03e000002bfb5003dc00010c801b03d8000023bc1303d4000031e00c03d000003f18aa03cc000036670203c8000067db1703c4000026955f03c0000040ad3103bc00001ed4ed03b8000020aac303b400002346ca03b00000170d4d03ac000019215403a8000013e92703a4000311279303a0000010f806039c00001228930398000013982303940000155459039000001440e4038c0000160eb2038800001174a303840000243c2c038000000f7b40037c00001881ad037800001109dc037400004e7cfc037000000cfe52036c000011afe60368000016fe5903640000206389036000000f335d035c0000117a51035800000c4c59035400000bb6e9,
  0x0550000222377f054c000117cd1405480002491afb054400015ddcef0540000254d0d8053c000124e70d05380001a5b71b05340001698a640530000126ca4d052c0004b751ad052800013dcc4705240001ce47cd0520000255e459051c000170b5dc051800018bcb2d051400013b9a89051000012e6972050c000c88ec3605080000f48fae05040001353380050000013febb504fc00018401e604f800024c497004f4000171cbff04f000019abb5304ec00047c87d604e80000e92c6104e400014403a804e00001719b6e04dc000204b17004d80000de269904d40000f273ed04d0000113aa5604cc000116278004c80000e436c604c40000b96d3e04c00000b3cfe904bc0000befdf604b80000a2c91604b4000092ded504b00026993bd704ac000071448a04a8000082eeaa04a4000088121b04a0000094f5d3049c0000a174580498000080897c04940000c1a4390490000066d1f8048c0000c5d22c0488000075fef404840000bdffd3048000009b1f58047c0000824ce9047800016e91a10474000082ec32047000009f8c85046c0000c81e450468000091150d0464000070b96c04600003a40e52045c00005fa8a40458000071f154045400008cacf8,
  0x065000029bd187064c0006f7cfca064800039f254a06440002dfc09806400007345458063c000287b12206380003d3f3c70634000421299106300003b9f312062c0003056c5d06280002a457240624000fca2c79062000035c5fe6061c0003a47bf4061800046012c3061400039df79c061000068a4974060c0003ead4bf060800042dc9dc060400031ce09c060000035a861b05fc0002cce7d805f800026f113f05f4002b7bdecf05f00002cd66fc05ec000309b48405e80002f8836605e400034ecda205e0000497226805dc0006d6ff0c05d800032b56de05d40004c2172205d0000368d21305cc0002dad68905c8000e73097605c40002a4c69805c000035f327b05bc0003d59ae905b800032943eb05b40005f5fa4905b0000216faaf05ac0002a8be7605a8000376608a05a40001de4db205a0000354ff4d059c00018c9a66059800029afe9005940001dac77b05900001bba755058c00021e147205880001c832fc05840001b56bff05800001980f24057c0001625a5205780088f514c50574000121ca9605700001492aa1056c0001665eee056800015fc800056400018fc48a05600001969b77055c000185faf105580001546df4055400013fee3e,
  0x07500006a16020074c0005b2da4c07480097fe854c07440005c3463107400007076af7073c00069e3ca20738000742e3b807340007cf8e240730000822b574072c000abc1d1b072800093f875a072400080c6161072000139f980b071c0008341a870718000d483429071400081359910710000812afe1070c000719f129070800318b997807040005392894070000061cfd5606fc00068a1c3f06f8000900a80606f4000acad65a06f00007a2ade106ec0006a9751306e80012f5ff0406e40004fdf74a06e00005ab398b06dc00068f400506d80005c24aad06d40008eb218d06d0000494246b06cc0004e5bf4c06c80008fa3f2b06c40003e69cde06c000078f9bb806bc00047676c806b800046f39e406b4000458482e06b00004d92ef806ac0005233c3306a8000477596206a4000451667f06a00003cd4faa069c0003e5997906980003817ae10694000337dc61069001e64b0187068c0002b5dc52068800030d77070684000343ab08068000036b06dd067c00037ffebd06780003ed02670674000396ac05067000036e5255066c0003f5258306680004360af3066400036e271b066000032e96eb065c000302bc6c0658000674208006540002af3b4b,
  0x085000084fa19b084c0009aafbd6084800081cb4e80844000831cc9a08400007fbaaf4083c000796d00908380006dac4cf083406bfb34b2408300005e40479082c0006ab645808280006f69a0c08240007a324c8082000071cd5f2081c000854820308180007f81e8a0814000780d668081000080e3171080c0009fbb8e0080800080024850804000869bd990800000ad99d7307fc0006c968c107f8000ac596d207f400083f839807f0000748ba8007ec0006c314f507e80007f441bc07e400067462de07e00014a1e06e07dc00056a867707d800065546ca07d400068c81b707d00015b27c6507cc000596d63c07c80007e3a8ee07c40007e0d03807c00007120b0b07bc00067de7dc07b80015b1fa9507b40005f940da07b000079a96a107ac0008f83f8607a8000b0f592a07a40007691a5f07a000090c0a82079c0006ea89320798000716463e079400062708ca07900034f5ac47078c00063af132078800071fac9c0784000a2cc72707800007e22f9c077c000bfb0538077800091522f507740013b0fdac0770000710198b076c000a34b1e70768000bbf2fba0764000748285707600007cc018b075c0007bf9c2907580007276d09075400069ea8f8,
  0x0950000ea80c2c094c000f36ee860948000f6499880944001123ec5b09400011c2a7c2093c000dd6153d09380012d5d1240934001007de880930001e11a935092c000e3ed16a09280016ad33b109240011cd83e50920000fc42f3b091c003c3c80f40918000fc3ee6a09140012e8c8c2091000170ef3b7090c001d7a8d8209080011abf95209040013a49aac09000010fc50c908fc000fdfbda008f8000dc0532808f4000d58416608f000a5f3ec0c08ec000d4fde9d08e8000c6bae9108e4000f1a08a208e0000eac5e6508dc0014bf44ae08d80010ab93e808d4001ccb963a08d0000f5a9c8908cc0011e4989d08c8000e1f96ad08c4000da447ad08c0003d397a9808bc0009d785c108b8000b7902d408b4000d9516e008b0000c49360508ac000f2bbeac08a8000eadecc908a40009eb970608a0001a1be2e6089c0009bb45a10898000aa5beed0894000b4765f90890000991824a088c001ac207980888000834aef608840009017b7508800015d358d8087c000a63ed1b08780008a62f650874000aec444108700009311281086c0009dd257b0868000cd63dff0864000bb4ea4808600009fca4b4085c00097f6ba3085800093829530854000afc5a2c,
  0x0a50000bdb69d00a4c000ce9f0d10a48000e8912a90a44000b9a33f40a40004355bf620a3c000b6a87b20a38000e0340f70a3400122df6f80a30000cfb25290a2c0012467f650a28000ddb5e560a24000f2dcf390a20000d9a46b30a1c000d245a170a1800435c03c80a14000c1b01b90a10000c8e9fcd0a0c000da2c4c10a08001417d4ee0a0400137950320a0000111de1a609fc001ba407fc09f8000e05353909f40011bc8be609f00014e46cfd09ec000de99b8e09e8000e30f9f009e4000fd2eb7209e0000d1e62cb09dc000d96c90709d800b5aa77d809d4000b45826909d0000d0ba97309cc000caabbe609c8000fc954b009c400136d793409c000152307f709bc00120b12f709b8001cb36e0809b400118e43f409b00014a80e5c09ac0012196de709a8000f2821aa09a4003a9cea1709a0000f13e2cc099c001218ed93099800175e2e2a09940011396ec40990001d39bf23098c000f568e550988000fc7d64009840011cf00df0980000e2a686c097c0011cd86d809780010526be70974000eaaa6970970000eeba643096c000d733ba30968000d35fcce0964000c8f54b80960021748c096095c000a7929530958000c0080a20954000ca5060b,
  0x0b5000209fcb300b4c000e62fb8c0b48001188c8970b44001c46069c0b400018631cdf0b3c000e5e76520b3800164ea1ba0b340013954c2f0b30000e8c0bbe0b2c0016c1e0d70b2800140511180b2400116988d10b20000f39d5db0b1c00125055a80b180012bc76180b14001110456c0b10000f4c39450b0c00104872f70b08000f1cd5250b040010106d6d0b00000e777fea0afc000e58ec520af8000db4585f0af4000cbff7b70af017fdc69c8d0aec000b1d8f210ae8000c7ddc0a0ae4000d7170e90ae0000d8eb9ab0adc000e2d676f0ad8000e16e5f50ad4000ef789290ad0000e5555d40acc0010c2642f0ac8000f1823010ac400107569710ac0000fd963700abc00104beb3d0ab8000f3e6d350ab4000d43d2190ab000125440580aac00142008930aa80011f941460aa40012ee81b00aa0000e9f3f3f0a9c001170a6540a98000ec71e5e0a94001bd184280a90000cd9af060a8c000d46e0d70a88001d05265e0a84000d5435bf0a80000d3941870a7c0013333fc60a780010ae85db0a74000dac69060a7000123239a50a6c000c3f5cbd0a68000e8240ce0a64000d7fa8e50a60000d0c466d0a5c003e18cc960a58000b8ad3140a54000d4cd9bb,
  0x0c5000154cab1a0c4c023c00ffd80c48001559dd890c440016bdb75e0c40001c073a4a0c3c0018705dac0c3800197ffd600c34001ad743800c3000160dfb9d0c2c001ebb299e0c280018c41b750c240035984a890c200018e155c90c1c0024fb313d0c1800180b1f410c14005250bbfc0c10001836839a0c0c001dffa92b0c08001d6d269a0c040025132ea70c000022dd19780bfc001986a24b0bf80019ae2e9d0bf40013c710060bf00014e966fe0bec00c232fd730be80014cdc7260be40015e4b4430be0001584e1240bdc001724611f0bd8001ae1a9970bd40019aab6eb0bd00016024a270bcc0024419f930bc800158aa2e80bc4001c2e19830bc00019322af50bbc001444b2280bb8004dfd32f90bb4000ed9a6060bb000128ac4870bac00144522240ba80013afa0570ba4001880e0c60ba0001247e23b0b9c001772ff920b980010baeef80b9400519799b20b90000ef00c940b8c00117df8200b880010a182e80b84001063f9360b80001104d1470b7c00433c5cbd0b78000d6527700b7400115523620b700015e0a0c50b6c0010d4b6380b68001981e8fb0b64001060c3460b6000125e80940b5c0012b40e190b58001471181e0b5400102dbea6,
  0x0d50002882d3ec0d4c001c6206d40d480015a0be8b0d4400176334570d40001e951ab80d3c001743d87f0d380017332efd0d340017de883e0d30001a3177480d2c0016b3446d0d28001533bd300d2400135770ee0d20075c7b27e80d1c0010d283c10d180013c361af0d140013ee9c9c0d10001a6d376d0d0c00160c4d800d080017ac2d750d04001a2740e00d00001a7df4e70cfc001c719f000cf8001a33b1500cf4001589a3a30cf000206225780cec002614e61e0ce80015a2719e0ce40016c4c3e60ce000283533510cdc001d0a88690cd800161a8fff0cd4002a46edad0cd0001e4db91b0ccc001ba3899c0cc8001f0f4c910cc400163b8d830cc0004e15cf310cbc001d6776fd0cb800203de2110cb4001f845ea50cb0002fb592550cac0022494b180ca8001edbd7710ca4001cee4d7e0ca000175128c40c9c00be81e7110c98001ae210a10c94002079ce850c900026b11d4a0c8c001cb8b7a80c880030aed5d70c8400271ab71f0c80001d74c90e0c7c004ce0a88b0c780020fb644b0c7400245c1ec80c700029a1ad320c6c001dd3a7900c68001e9163700c64001e485b2d0c60001e3958a10c5c0018f5ef780c58001a65ebfd0c540019a8c09f,
  0x0e50001b4ca5c40e4c001c5b4ede0e48001765fa150e440038c2ccea0e4000139d28070e3c0017bb47680e380018893b720e340017d0e84f0e3000143ae1c60e2c002187a1a00e280016ce237a0e2400142f1fd50e200019d45fcc0e1c0015cf26c50e18001762b14a0e1400133c24720e10026e47d8bf0e0c000fdb16100e08001282e4b50e04001853a4d80e0000144df2a40dfc0019193e9d0df800139f3e210df4002047da4c0df00016b483500dec0018d676fb0de8002bb843c40de400172a76990de00032ae33a50ddc001a6428620dd80021e692c70dd4001da82e700dd00044955c480dcc001b7c28580dc80022da786a0dc4001e3b97bf0dc0002d6763100dbc00228a5d420db800192824110db4001d9cc10b0db0001b0facef0dac00b7b9de900da800134398ba0da4001a24df5e0da0001b3b5d160d9c001dbe5c4f0d98001e5a60910d94001bf41d220d90003610f4cb0d8c001fb534a10d88001e6e18810d840018458b750d80005384bcca0d7c0019fa56e70d78001b94c0f30d740018b2b0770d70001c03956e0d6c00154154da0d6800286f454e0d640019707f7e0d600018997e480d5c00254ca7800d5800192e11ad0d5400142e096a,
  0x0f500018a070690f4c001f1fc2e90f480015083a310f4400126bcab00f40001b343fa80f3c001483cc290f3800159ca6070f34001508dd1c0f300018a1cf790f2c000fc4ad3f0f280013f330d50f2400c657e49d0f20000e35e3960f1c0014ebe3600f18001316c0890f14001005c1420f100019c028bc0f0c00159cba2e0f080015bc38440f040011aa56c20f0000142e9c1a0efc0014cb34ed0ef800182a68630ef40013cadb120ef0000fee81ed0eec001217a5040ee800db5f3b510ee40011d0d9cd0ee000151c5fa80edc00168f537e0ed80014ff98a50ed4001214cf190ed00028d485250ecc0014aa0b0b0ec80017b143290ec40013f0d3d80ec00022732cf40ebc00181dd0bc0eb80018b4c6990eb40018ecf8760eb0001701f66b0eac001509a5980ea8001adc2a0c0ea40013ac53400ea000141f29b70e9c0015495dce0e980012276b990e9400dbeeb4fc0e9000114df8f70e8c0014d5fd6a0e880015c1d9dc0e840018b44e730e8000166ecdc00e7c001537d4bc0e780026814be00e740019d559850e7000153578bb0e6c002ea21ef60e68001ca021f00e64001f9cbb020e6000172337b70e5c0015ffd22b0e5800434db9d00e54001c00a9d5,
  0x105000138b5ab4104c0014318efc10480013bf2b3110440014fa3d84104000159596ef103c00143181cd10380013aa39981034001683aa801030001701b594102c001645619310280016f84e2910240016e140e510200017e9756d101c0015d5f33110180017ef84e710140017989fd610100016b52162100c0019e1e0f610080018052fce1004001d607c741000001787507e0ffc0014c714c00ff8001b250bb00ff40016d25c3e0ff000153301830fec001741c6b40fe8001aede2980fe40011b286f90fe00023446ea70fdc0012646d640fd80017d734670fd4002df159130fd0001294e0dd0fcc00258495c30fc800131ede3d0fc400136e5bd00fc0002ce1c6b60fbc00111ca9170fb800162a66ad0fb40019b0ee7c0fb00023affcca0fac00121a86c60fa8001bf91bc30fa4001250aab80fa00047809b030f9c0012283d760f98001161da7c0f94001a2264d60f9000131268d70f8c0015daf4a30f8800437339e40f8400187fbc040f8000167f2ec10f7c001780830d0f780013b37ac10f74001810aec40f7000211207590f6c0018ccdc020f680013dd6f7a0f64001bbfccc60f6000177756630f5c001834f6640f5800156cbc560f5400180093b5,
  0x1150001ae5a6aa114c0011404e081148001d27e4d5114400430e4ba21140001a8456b6113c0018c225ed1138001782bc5211340018572a0a1130001439fe7c112c004240402f11280019b7d6951124001d580f1f1120000fccd315111c002dbb8c061118001a46c231111400107f11631110001a607a8d110c002b64d4ae110800105ec30c1104001907dbf21100002715a80510fc0016ffce2010f800306e3e9e10f4001495279610f0001705e46710ec0023507a7410e80015586f5b10e4001602a1b910e00017d7fee010dc001b8dd5a310d8000f41df9910d4001e15174410d0001a4cf9e210cc001d70b98410c8001d35fea310c4000f98096a10c00020c279a910bc001711090b10b80018066b8e10b4001cb561d210b000160e8baa10ac0018be8ff510a800100101c010a400198f76fd10a00015deee3c109c0017d27e2510980016814e1c1094001849da541090001625e17e108c001489735110880016859432108400142a34cc1080001472e64d107c001465158c10780013662d88107400130ab955107000124c72a8106c001171d8d1106855423ed19c1064000f511e3d10600011096fa0105c001205999910580012b8706b105400131dec84,
  0x125000178a542f124c00200135e71248001aa26c3a1244001964f36f12400017cb67c9123c001345dc8b123800efec35d61234001275195512300016d26d62122c00179226521228001c78d66d122400194b4fb212200019cd76c0121c001eac8b361218001ce05f11121400144caf5f1210001cfafa15120c001da278fa12080022b787f5120400148e305a1200001fe8449511fc002673239611f800174adc9511f4001bda95dc11f00014e9894011ec001854204911e8001980b6e311e400f8526fa711e000107c56bd11dc0019b5768b11d80012c38b8811d4001edb443911d000129416f011cc0014eafcc611c8001bfb7c7e11c400150df6bf11c0001ac49a5a11bc0018c39c0711b800131a5c3811b40019c4057711b00012c7260f11ac00160f341411a800c15fa28011a400182a7fd611a00013385ff1119c0016a4375311980019a9c2df11940029c75968119000125b5888118c00145146dd1188001f3b9573118400152ff75211800016e392eb117c002b84018b117800127158af11740019d6758911700018ebd6df116c001ecb910f116800183e81b91164001c86fe27116000128b1542115c002ad88f9311580012f4906b1154001abc0e28,
  0x13500015eed38b134c008c6ef3eb1348001ad1ecf81344002440f6b7134000234d412a133c0021a340221338003c54489c1334002af2bb951330002302159f132c0020e53acc1328001fb16e13132400c37fcabb1320000fd6d4e6131c001fae741a131800222892bf13140022df983913100026920b91130c0022cfc0a613080031af89951304002c3ee5371300002187eb4312fc004c01868612f800207877ab12f40028f0d44712f0001e59c47712ec003ba594ee12e8001a5100c712e4001f4d0d6e12e0002e243efb12dc002176b10812d80020b034f012d4001a9324f412d0001ba0cb8f12cc001c7245ec12c800199032b212c4001822192812c0029644bf6a12bc00149c09d612b80016f39cf212b4001780cd8812b0001debd13912ac001bc2671912a80018f4ac8f12a40018a9292a12a0001ef4e72f129c0021ded9ca12980018c7d8411294001b4805421290002a9442e2128c00179298eb12880037dce2ea1284001bfa5b7f12800024418f6b127c001eb1ab411278001b6a8050127400574d361212700018520c9d126c001848f71a1268001b475e54126400223d14cc1260003171f60a125c0025f82f421258001b9f9b481254002a17adfc,
  0x1450002c163847144c004a8c6bd81448002d4343e614440037a9247a1440002a1b09fa143c0035b187781438002cb475531434001abcebd6143000d2619be9142c0017a1342514280028b306b914240028f6e95f14200021eac109141c002ccd8d5f1418003750648f141400221ae7771410002ef9d888140c0058b3df4c14080016d6a21814040023ec874b1400002cceb2cb13fc0025a8b13313f80017a33f9013f400360e0e3f13f00023621a7e13ec0018f1f36f13e800320e082713e4001f51955e13e0002909b4bf13dc00205a6a9513d8002570788b13d400227a52f513d00019324a6b13cc0028b5722213c80022927ca513c40023b5edf313c00012786d5c13bc002118e80313b8001eaa175e13b4001d122a2713b007bebec49113ac000f1bd20e13a8001baec28d13a4001ac828a213a0002076160a139c0013e58d051398002025e2731394002380270f1390001f4a34b5138c00241cebb31388001fbed82713840016b15404138000223bfc18137c001ed37c1a1378002b81ee0d1374001e0edeaf1370003011700d136c0013d6d42e1368002137a8d31364001c8af4dd13600031807493135c00206aac7613580022942ef91354002292a8e4,
  0x1550004fbdf862154c001577e3c31548001536a62a1544001f9298b215400016d704ce153c001d0486411538005722668415340013399fe3153000279e7e48152c001621c8f01528002b25f7af1524001594526015200018e38ec9151c00227f1d6a151800125a6bdd1514005e82dee61510001678f209150c0017fdbc631508002cddd8221504001a811dd715000023af427b14fc0027ddafb214f80026a9a34c14f4001fdb4c4f14f0002a705e6214ec0017275df114e80015ebf54e14e400227bb39e14e000d6552d6d14dc001e0b24cc14d800167bae9114d400256d6a4814d00020ea017c14cc0030b6f08914c8001aa5a67514c40033c95ee214c000213c647e14bc0029e3849114b8005df4064f14b4002183aeed14b0001ccdcf8b14ac00308ec8d614a8001a1ce34614a40042c2cae114a0001bce548c149c002eb4c3091498001a79226814940027ec225214900023936a78148c001b6e893b14880022c80d3a148400179ec3cf14800266e9daed147c0016c93ce714780021d0d76c1474001c5a8a2a14700024cf5807146c002d098e7d1468002027ffb51464002b81f25c1460001c5b9f96145c0044a2184b1458002a76f32c1454001fdac6fb,
  0x16500015191d60164c00199e0f7b1648001535969516440016df71771640002168af9a163c001f7a854c16380023cc174716340016800b5a163000183618b3162c00157cf598162800251a28ad16240018723e6c1620001c184bf6161c001420f5301618001731291116140022723bf516100016276ae9160c001557286a1608001799312b160400160155f016000020899eca15fc00159e1d3e15f8001479fc4e15f400154c95b315f0001c23db2615ec0013b9c90315e80012f6c7bd15e40011f033af15e0195429d8f915dc000effc5e615d80011074fce15d4001257116d15d0001c5476fd15cc0013e4ca3615c8001532c27715c40014e1770015c0001dd5ecf415bc00177ef4de15b8001577963d15b400162ce6cc15b00023ac690c15ac001489e7fb15a80016fd755015a4001e1f438915a00019019d64159c001b2e9181159800237c53f31594001b502a2015900014181776158c001867a5331588002fa29b58158400229c16bf15800015294c76157c002cbb313415780017352694157400151086c315700024c277db156c0016b1ff42156800164f63ba15640034b172a41560001497f99e155c0025a435b5155800163376ec155400135c5c3e,
  0x1750001ab4f3b6174c001ab549b7174800163b3aad1744002a29708817400018ad9481173c0029a55e111738001821006217340022eafdfb17300018ea7454172c001a00e6fa1728007c50c85a1724001512240417200018688052171c0020f539651718001be9a8c117140024f404311710001bb308a7170c0024fafe881708001d94bf9417040017df67b817000017383f6116fc001593a53f16f800d3e0fad416f40012bd204d16f000159122dd16ec0016307cda16e80015e1fcc416e4002053d55716e00017c81a5a16dc001e27356616d8001986e05616d40018e19c3b16d00026391e7e16cc00168e439816c800199f1aca16c4001ea0fab916c0001a228fc416bc0016488af816b8001ea09ca316b4005606a29016b00013f206f416ac00162ce72416a80016c5b30a16a40017186c5c16a0001b6ba4b2169c001801e34c1698001acc01cd16940016967d171690001e4ffc6d168c004f1a1bc2168800147d62951684001a5a8455168000131e9879167c001657beec16780013bc6d2516740014cf2a4c1670004f79bcf5166c00141ca6381668001880899c16640016c9683316600013918b40165c00299898b7165800135fc4f416540022eb8201,
  0x185000153d8b1e184c00306dc5841848000be8af591844001284185b184000135947da183c0026b303bb183800170add0d1834000af407f31830001626f216182c0057468591182800132649a718240018df2b08182000178e649f181c001b81072e1818000e8ac98d18140016208c7418100017372646180c0048eb38c8180800169351101804001b9f820a1800002338668d17fc000ca9220717f80029b73b5f17f4001a2fb4e017f00024d30f9a17ec001a28a98e17e80019281e7f17e4001b39902817e00017c6485017dc00be37b0ae17d8000aa9121917d40018693ba317d0001a2f840d17cc001bd2761f17c8001e62cbe217c4001e4a5c7417c0003658d0d817bc00259e562c17b8001d78eb6617b4001c4c89bf17b0003c59db6917ac001925fd0017a8001de4ea9a17a4002177c5d817a0001bd6a8f4179c002d5c56581798001a25acfe1794002015a49f17900018369f61178c001d2dc6141788001e5326eb178400197641d31780001858cd00177c001b61be79177800169be3bf17740017adb0031770024120cc6c176c000bce747517680014610a0017640016aa8683176000186625a6175c00181bac3c1758001a3ef9e617540018b7c656,
  0x19500018797963194c000f0aa2f0194800174a5ebb19440016650968194000091b3df4193c007f6c39a019380011c4fe37193400137eb02519300008bc1750192c001981485719280013dbcb541924000d3dc86f1920001750370b191c0015254c5519180009bac2ae1914002396750619100012dde826190c0015bc31a21908000a2ba4b91904001456581d190000134c494e18fc001a7b7db818f80011df14c818f400172ee56418f0001308b0ef18ec0017a30ba418e800141a9fc818e4001260823e18e000186017e818dc00097bcfd418d80013fd2f1318d40017f221e018d00016b4322618cc000cdb129618c80019aa7f0f18c4001407aed218c00016c642ef18bc000b2558c018b80012d4bc4d18b40014a4f9fc18b000136a473b18ac000ab492be18a800133afe6718a400123fd09d18a00011fa5de9189c07c3d5399118980007b8d60318940010763f6d18900012382f18188c0012eb9a3e18880009d2acff18840013de409c18800015df7ec5187c00158d7cf21878001677b47d1874000977717418700016ada75d186c00149c05a31868001767890218640017ef158818600009ffaf15185c0015dc3ea81858001455241718540016fcff13,
  0x1a5000088647061a4c0011d428f91a48000735c0831a4400100eeebc1a4002b47feafd1a3c0006fe393b1a38000f33012d1a34000810b8761a300010e747391a2c00091fe6d51a280010bf78a71a240009391d411a200014aa93d81a1c001411aa5b1a18000d21bf971a14001162dad71a10000866e3141a0c00158343661a08001126fb7c1a04000e60cfb51a000012d9ca2319fc000a20107319f800158d5d2219f400131cd18919f0000b8f9b8219ec0011b8058019e8000961f88519e4005243a6d419e00012fddb4a19dc000b439c0319d80020f6d3f519d4000a8b8c0a19d000178472ed19cc0014112b3119c8000a2ed7dc19c4004113904519c0000a929c4219bc0016b107d419b800169af9f519b4000eea8b0419b000187d2d6d19ac00319ff7d119a80009af7c0e19a400185e6c7f19a0001903c897199c000a73d156199800168b9fb81994000edd317d19900017ae38a9198c0014e8218d1988000afa080c198400b01287331980001643d794197c000a2a6d91197800167187b2197400154b8a0a19700011291b14196c00141c421719680013fa41311964001d4aca3619600016a93ea1195c0014bb20b419580017b7c83d1954001423c8ee,
  0x1b5000069ee1651b4c000eb4e2231b48000855b64e1b44001055a3991b400009013eb01b3c00112086771b38000bdb17651b3400180130201b300007a95a941b2c0008eaf5cb1b280010a31e6c1b24000c251d7d1b20000fe7e14a1b1c0009283ec11b180013b37da81b1400086adacd1b100018ef338c1b0c0008dbd65f1b0800105212af1b0400433375971b00000f322a181afc000a5501ff1af800128894a61af4000973a4011af0001602415d1aec0009ad22861ae8000a6e70d61ae400118244631ae0000aa437fb1adc001216ba3e1ad800081409c71ad40044c0aa941ad0000896b7991acc00136242fd1ac8000a0f4b801ac400168e4f841ac0000a850d591abc00111e52aa1ab80019e1fd4b1ab400134b772a1ab00009c6abc31aac001418aa9b1aa800090ef62a1aa4001e756d431aa00014221d1c1a9c0009492ef31a98001afd8f751a940008f3b9331a90000f7f67371a8c000c6a0b561a8800120a918b1a84000d5f71561a8000238026cf1a7c0007ea06ff1a780010ec82d51a74000bd752d61a70001187c1881a6c000838f8a51a680010278b181a6400153e5c5a1a600009070d861a5c00124fed3d1a580008b2b6441a540011af22ca,
  0x1c500007d3d98c1c4c000f813f871c480007c0e7381c4400068b83b51c40000e63b4801c3c0006b1a7f81c380006b65cee1c34000e1738bc1c30000782282f1c2c00063ae63d1c28000d673ad91c240006630c271c20025eb5e6071c1c000562b04d1c180005bfe7ed1c14000c2722f71c10000796ee001c0c000726cbcb1c08000cd4143d1c040007ea11681c00000c08e3ba1bfc000d56f9921bf80006d612711bf4000f2f34141bf00007d017731bec0007801ee61be800116728c31be40007162cb31be0000a797e351bdc000f3395d71bd8000965cbb01bd4001511f4011bd000076f83911bcc0006f926911bc8000f7eb46e1bc40006f7c1b71bc0001b816d531bbc00074045291bb800095d44b71bb400139a5f191bb000070ca5a51bac000fa1c7c91ba800077815b51ba40007d249931ba00012aa23101b9c000cca867a1b98000f4e896d1b94000816ad7f1b90001dfc349e1b8c0007f45cbe1b880007186c931b84000ea949281b80000ce7ea891b7c000fb775091b78000763fd1c1b74000941f6c81b70000e4e05481b6c00095923a91b680010c636e11b6400070fcfc21b60000f14be511b5c00074d64e11b5800bd2829af1b540006f27c5a,
  0x1d500007d78d1b1d4c00138a5ed51d480008d1abb31d440009bf9a041d40000c5d3e9c1d3c000e48db401d38000a35457c1d3400077909001d300006933ea91d2c000dac1bf41d28003f4a0deb1d240005c8b5621d20000750a42f1d1c000e23b8ad1d1800091922a71d140006611afd1d10000bfade2d1d0c000ed631951d08000941758e1d0400081c39c41d00000f96cc261cfc000c1bb4b31cf800079ff1b31cf4000696b5c91cf00021f3cc181cec0008e002ce1ce80007bdf1aa1ce4000ea0ea221ce000072d4e881cdc001626288f1cd80007cecd2c1cd4000cc859851cd0000901e3b81ccc0007003a5b1cc8000f0de8aa1cc4000961ab5e1cc00006601b2e1cbc000f2660591cb80006675a261cb40016d633041cb0000b297c821cac000d65b1061ca800069b51841ca4000812edb01ca0000fe7aa241c9c0006f81cc21c9800063585ab1c94001254dca91c9000084f471e1c8c00064440421c88001e41f5ac1c84000a6dbce81c8000065bceb51c7c000fc586fe1c780008f012911c74000632e3dc1c70000e0c383a1c6c0009e645b71c68000753174b1c6400108c4c941c6000067c4b9a1c5c0009dde5391c58000f2799c01c5400071c10ee,
  0x1e5000072234f51e4c0006fece3f1e48004aed6f391e440004ed310e1e40000732cf631e3c000e36c3c31e380008bf98511e3400078fa01d1e3000095601b01e2c0007d28f601e280006e243241e24001846568a1e20000630a6851e1c000843cde81e180007ea61641e140006ef8f0b1e10000f85fbf41e0c0006e8d3581e0800062955171e0400089f51b11e0000065481c21dfc000f35eb561df80006efee471df4001598be5c1df0000612c68f1dec00073c4dde1de8000df78fca1de40006be2ad21de00006ac36e71ddc00067680ea1dd80006fb4a7b1dd400b275b52b1dd000054c4cb71dcc0006b278871dc800067c783d1dc4000755c1071dc0000fda1dd71dbc0007a201331db8000780db941db400073d861e1db0000e6410431dac0007cfc6d01da800075652b21da400081d020f1da0000c1d94b11d9c000fb0e4211d98000718696b1d940007b949f51d900007f08d101d8c000f93760c1d880005ab51431d840015aedc671d800006fc22c81d7c000f3bc0eb1d78000878338c1d7400083d2a3c1d70000c40fd501d6c000de1cecb1d680015525b841d6400071ec0421d6000083b20291d5c00094ea5681d5800106ee4111d5400099d32bd,
  0x1f5000143ea4c71f4c00076e0d631f4800078dcc101f440007376d2a1f4000127b9c141f3c0008577c721f380006789a8e1f34000a9b34f11f30000646e0cb1f2c000794ad641f280006273f911f2400070bea891f2000090265941f1c00063ac48c1f18000e5b1e521f14001947e3e11f1000072601371f0c0006582ffe1f080007ba082c1f040006d62d8a1f00000816a2ef1efc00068f565c1ef8000ebedb1f1ef400084da6f31ef0000752f5db1eec000aad11271ee80007262db61ee40007b5dbdd1ee0000686e62c1edc000bb6fa091ed8000e653e921ed40007bb47421ed0000611f2cf1ecc00072b732d1ec80008f9308e1ec4000797932d1ec0003529daa31ebc0007ce0b6a1eb8000cd2251c1eb40006d085dc1eb000066ac2b91eac0006d3442c1ea80006e611ea1ea40007c4f3aa1ea000418958641e9c000601bbc31e98000640a7a91e9400075b28c21e900006a261ea1e8c0006befb391e88000783a1611e84000e6311551e8000067aa7c31e7c0009271efc1e780006323c1e1e74000923c0eb1e700007468cd21e6c0010351dd91e68000aab2c161e640006da03cd1e600007ea40961e5c000890539f1e5800082128841e54000f20e95a,
  0x205000064d1c7d204c0006f3030220480006647efc2044000a14f3ef20400005e5018b203c00097aa32020380005b3feda20340007bef28320300006200467202c0006b6a52520280007a6077820240007ee7c8820200005cb3889201c000825c3662018000e282e8c2014000806ad57201000069ca7fd200c0007239c2420080009e028e92004000622e0312000000a4cd0241ffc000647ad011ff800083f50941ff40009bb41751ff00006872fa41fec0006728cb21fe8000805c2be1fe4000ad230451fe00005af6db11fdc000840d5a51fd80005d821c41fd4000b0beda01fd0000d1316941fcc0006952b021fc80006be06b81fc400060d1d431fc0000c5eb6661fbc00082ff3661fb80005f53d321fb4000656c2d51fb00007fdd5421fac000c2a57b41fa8000682f5df1fa400073d38651fa0000805abd41f9c0006062fcd1f98001b23af4b1f9400063827991f9000088e86351f8c00067f0f191f8800062850bc1f840006584cdb1f8000069022f21f7c0014c85a371f7800062525b91f740005e23a8d1f700006d9a4041f6c000688a90e1f68000ea8711b1f6400065966f31f600018d600131f5c0006c7dfc21f58000630f5201f5400063d3cc0,
  0x21500006c9e82c214c0006097ef621480006b6ef2121440006186c8421400006376e19213c0007032b3621380005a6b23c213400064d397621300007f40d0f212c000670206c2128000673f21521240006ad7c3721200005ed2c0e211c00066c3cb9211800060afc01211400066f384921100005e81ce3210c00064e4393210800060ccf8421040005f1afa62100000619c2ed20fc0005f3c0c420f8000591b8d020f400059d916020f00005f5de2720ec0005a64ca520e8000593ae9620e40005738c1220e0000546a67d20dc00057a05d120d80005182ad120d40004ee8ac520d1270d3957fa20cc000673094820c80004cfdb7020c40005038d3a20c000052f39ec20bc000579ce8420b8000588349220b400059937ea20b00005a108f020ac0005c82b3020a80005f55b7120a40005dd292220a0000639ccfc209c0005c8e01f2098000685a378209400062f1adb209000067c7b5a208c00058709e9208800065ea7982084000687bc9a20800006abab0b207c0006791d77207800068ab6ac207400069fc47a2070000636063e206c000807ea9d20680006a84803206400065b5b5b206000066b5500205c00062fe34420580006c0e6a620540006b75227,
  0x22600006417add225c0015e8b5ff22580005a3ee47225400067ed0ab22500006de8e70224c0005d8a99622480005d5f24922400005906b1e223c000524316922380014531073223400055a448a22300006451858222c00053bddec22280005b71c5622240007264457222000050b91e7221c00148bcb7d22180005ba4ae322140005c1dc4c220c0006665e2722080007a54cfd22040009821fda2200000626c02a21fc000757a04721f8000596d8d221f40005bfbf4421f0000adda31621ec000716877021e800064e7f0021e400056376ae21e00006d8805321dc0005b2c60721d8000678c96721d0000a0bf77321cc0006152e5c21c80006a0efe221c4000a694d5421c000059eadc121bc00072abf2e21b80006d5e2b121b40005ada4e921b0000a0dffc021ac0005f15eaa21a8000737172521a4000a36cd8c21a000052957b5219c000a2b6b0d2198000698690021940005a7178921900007350e8e218c0005ce2d51218400075d1a162180000649ba22217c00076ea79921780007aa4785217400054fae4e21700007c82eb5216c000595bc60216800077f42002164000577a08a21600008f32829215c000794ff3d21580006820653215400072981df,
  0x2384000524dae723800007a9e25b23780005d1968423740005df4c9a23700005d84eea236c0005b9784323680005b31770236400050f4645235c00068927a8235800050a3bf323540037924a6e235000049b2e74234c00053490dc23480005c9114523400005517c77233c0006589c2623380004ec8f9123340005f15ed2233000056e94d3232c0005a343b1232800346cb5c4232000057deb2b231c0005c16b762318000509717c23140008b16aeb23100005808afa230c0006490fcc23040006525e992300000663184222fc0008c0b9f422f800064a3a0722f40006e065c122f00005ace8be22ec000a140b0322e80005e67f5222e0000797a14022dc00063e89d722d8000721fdc622d400057981cf22d00005d6910422cc0006cb05be22c80005d7da7222c40005beabbc22bc0004def4aa22b800189fcb3022b400058b86bb22b00006d4f21f22ac0005f5b87422a800078047f022a4000618a93c22a00005d9aae422980005de5f272294000587ed4e2290000a1965df228c00054e65072288000b29553a228400072f23ad2280000535c1e2227c00066d8a40227800075a872d227400127c3755226c0006cd163c22680005ea8a0b226400060aff0b,
  0x24b8000755666024b4000541287b24b00006ce94a324a80005d625d224a400050a7d9224a000056b7ff8249c0006c34d9b249800059f1c222490000579f868248c0006d0b1c92488000528b0be248400053d0b52247c00056d7dfb2478000537a601247400a1a90cc824700004bd3f2024680004aabce72464000542bd6b24600004e4150d245c0005eaabe62454000530e1bf24500005202e33244c000519e59d24480005322a5824440014d5c94a243c0005031b14243800055ad4f12434000586e7c224300006c2ed81242800050e7071242400063b687324200005873cb7241c000584a2012418000507f8e1241000075233bb240c000593e0a924080005e0ee9824040006cdb18c240000059f9b1923f8000a56a7fe23f4000655a5f723f000061c8d3a23ec0005d8d61823e8000895c64b23e00006bb1d1b23dc0005a2284f23d800064a15a923d400058d3da623d00005c02a8e23c80042f75e3123c400046423f423c000059aec1223bc0005c9f00823b800057e714823b000066b446d23ac000753201523a80006f270d123a4000628ce6623a00006517a4f239c0009241726239400085e48dc23900006486407238c00060c34ec23880007e70014,
  0x260400052a044826000004973aae25fc0012ff787f25f400048ec2ab25f00004b4be4925ec0004d9c05925e400062b256425e0000548649725dc00118b06f525d40006c33f7325d000050423a425cc00052c9c3925c40009dfc59b25c0000592080e25bc0005aacd3f25b4000550eb4c25b00007a2f54c25ac0004ecc03325a400057736d825a00009161fc2259c0004eb2038259400061f40d725900005809052258c000520e6e225840004e5cc142580000492a678257c003664dc8d257800048a7a18257000053128bc256c0004f8bb21256800052f66fb25600005b85277255c00058ac3c125580005a0c85f2550000ab4f1f7254c000684bc9125480005e40f1e25440005f2a4d4253c0006af3daf2538000952902f25340006d6bcaf252c0007799fc22528000544c8b425240006eb9bd2252000060e25db251800061537f025140012c0c5d025100004e1d9602508000983fd8425040005853bc725000006e7320e24fc000758964524f40005534e6d24f0000572249a24ec0005ea8c2324e800120e961b24e00004d112f324dc000558076524d80005d6c31424d40005863bc424cc0006d43b8f24c8000513c02024c40005b67cf324c00005a7c770,
  0x276800038b819a2764000369781f276002063c444127580003193ce0275400036782e8274c000383d51b27480003d30e5a27400003c8c8ea273c0003ea0a0b273400043145c62730000445d770272c000408fd08272400044c80a227200004c2dfbe27180003f0494627140004273d902710000413b061270800048b2f2d270400048a39c426fc00044935d226f800043761f826f000046689da26ec0004c37fb026e80004505b5526e00004f9ff9b26dc00048629b526d400051e383c26d00005bf74a626cc00041f253126c400040ba7a026c00004a0196a26b800042827db26b400046d8afa26b00004c14e6226a800052b191626a400046fdee0269c00040328a2269800157b5cd326940003c21f6e268c0004a3b55926880004358a8426840004a64efd267c000401464226780003d5857e267000095f8217266c0004ac67ba26680004b90c8d2660000596a67e265c0005197469265800045ee446265000049ebd36264c000453b8982648000b67bb9926400004f3ea4a263c00045f3c2826340004d252a426300005448e61262c00048ddcd92624000569e39426200005d71d79261c0004e62c722614000582f8be261000061152c6260c000442b8c6,
  0x28e80003b092f628e400039c806a28dc00037e12d228d800040cf84e28d00004d7c98c28cc0003de5a6a28c40004818da528bc00038a4a5b28b8000589063728b0000403e70e28ac000366816c28a400048d84eb28a00003561d9028980007ea2a0c2894000395b2c8288c0003706fd228880005a81c0a28800003bbf1bb287c0003df358c28740003ad2c4128700003fef069286800044219b02860000376ee25285c00086626f5285400044fcb8f2850000397b8b028480003b0ed17284400035f0fa7283c0003f907ca28380003c9a403283000081e7a5e282c0004a26879282400037302f4282000040a3828281800035f26fa281400043f89e5280c00037f6cfc280800041c5d5c280000040d481a27fc0003fa042727f80003be669927f00008236bdc27ec0004d19c2927e40004a8d84e27e00004c274f327d80003dfe63c27d40003ca5e8627cc00042c9b4427c80003fd553127c0000511450227bc00043c7a6427b400040f655727b0000383e5e027a80003e67dc527a40003d93c76279c00038e3b9a279800082a70b527940003f6741e278c0003dfea3627880003fd92e827800003b18a27277c00040f4eb927740003f0dd0c27700003b2f44f,
  0x2a8800045cac592a80000352eb6c2a7800031e4ef72a7400102588a62a6c0003169f182a640003c156412a600003c427442a580003cdbef32a500007722f7f2a4c000384f5c42a44000480dd5d2a3c00046d62012a3800039c7f612a3000035dc00a2a28000bee76442a2400038152f32a1c00039228132a1400042742502a1000049905ad2a0800037b6fc02a04000368f64d29fc00040faa4629f40003cd369429f0000408756229e800037fb98829e00003b8d41729dc0003cf968a29d40003454fd029cc000477a91629c8000398773e29c0002ef28cee29bc0002eb461e29b4000338f64029ac000390f66b29a8000348b79e29a00007fed078299c00049d77ba29940003c5e451298c00037f457229880003683ee329800003986af3297c0003704e73297400037e75b8296c00056bfa7329680003e472ed296000041e61cd295c00037a931e29540003c3cfb6294c0007284bc9294800034ba73829400007c1a4c4293c00054c97f8293400038b8c70292c0004aa7cf729280003e1954a29200003fa5cc0291c0003e1ca0d29140003d133b02910000335db00290800034a0bb329040020b679cb28fc0003630fa828f400033d11b228f000035466f2,
  0x2c480002b71fd42c4000029639792c3800027528d72c3000027499082c2800033bad502c240002c8f0852c1c00029b874a2c140002d094d02c0c0002c0ac5e2c0400040cf7902c0000031e2c162bf80002a2fc822bf00002acbb042be8000340893b2be00002e3f9302bdc00029f99d72bd40002d00dd32bcc00029373692bc400026c73682bc000964062ba2bb80002cc2d482bb00002737bf62ba80002a44b2a2ba00002865fee2b9c0002d5107e2b9400032585602b8c00038325982b840002bc8e092b800003046d362b780003db10d12b700002ddf1db2b6800036fb9362b640002ff36112b5c0003b8c33c2b540002fc634c2b4c0003662d602b480002d7c0072b400002c467a02b3800030dfb422b300003c9a5dd2b2c00031588a02b240002b494a52b1c00045b569d2b1400029bf7f62b1000111af6552b080002cb2bb82b000002c844b62afc000425e51f2af40003f5cddb2aec00035634cb2ae40003292a392ae0000310ba022ad800032a44702ad000031ee1602acc0008378f0c2ac400030b522a2abc00035ed63c2ab800033866292ab00004d730792aa800034498502aa0000495f1e62a9c00039fc87e2a9400043932172a8c000434d759,
  0x2e2c0002235fe72e2400035d96fa2e1c000257ac0b2e140003a51d612e0c0002b4e96a2e0400032519312dfc0002540bbf2df400028faaee2df0000719647c2de800034d4e492de0000295cadf2dd80002f494212dd00002bd47432dc800031ac5172dc00002c2fc792db800039bbb722db00006332e912da80002803f4c2da00002b232122d9800027c0b6c2d9000028983b52d8800033475862d80000280aa5c2d7800028401072d7000028945e62d6c000fbc361e2d6400025d44702d5c00028767fe2d540002a240952d4c000295e8122d440002dc8e9f2d3c000292533a2d3400027842072d2c000310d9072d240002fc52d72d2000024eca8a2d180003e116a32d1000029f79b82d08000301e4ef2d000002bd1ea52cf80002b881232cf0000299c2f12ce80002b29fa72ce000061cde9c2cdc00023828b82cd4000280b8632ccc00025f759d2cc400029640312cbc002e377a712cb4000232b5db2cac00027f98eb2ca8000276f0d52ca000023dd64a2c980003a359642c90000262ef4e2c8800027db8492c800002749a3b2c7800028861072c7400040f3b402c6c00029471cf2c640002d95ce02c5c00025fdf162c540003c6e58f2c500002b22f01,
  0x304000020000e430380001b212a2302c0001ac7fa030240001e41c76301c00050874db30140001bf9b1b300c0001b7b62530040002ef016f2ffc00019904b92ff00001dffc472fe80001ce62342fe000021e6f9e2fd80005673e8c2fd00001c0e9b42fc8000343e3bc2fc00001acbd822fb800031dd6ab2fac0001cc8aa82fa40001d901962f9c0001dcfeef2f9400021460972f8c0001bae1fc2f8400039b7a2d2f7c0001a403a32f740001f376e72f6c000205f9472f6400024900f52f580001e53bbf2f500001cfc36b2f4800026677432f40000234c25b2f38000339cbd92f30000205304f2f280001dc8a742f200001f1a08e2f180001e8af632f100005f719c52f08000204ae832f000001d82f702ef800020b663a2ef00001e95c912ee80002137b5a2ee0002b4da5c42ed4000248c07e2ecc000201e2182ec400024c43f72ebc00036ae3c62eb4000233afe12eac00021139952ea40002380bc22e9c0002cc17542e9400020070062e8c00037b48ee2e84000233ea6b2e7c000217b49d2e74000256de462e6c0002206e3d2e6400027ae5d72e5c0001fda6ec2e5400025cc78d2e4c000f35e3bd2e4400020dc47a2e3c00023201fe2e34000233a9b0,
  0x32840002b22a673278000db807d532700001346628326800019d8fdb325c000148fa37325400017fdb6a324800014e88de324000016195da323800016d15e8322c000160a95c322400025fe45a321c0001b9505132100001ab8771320800015bb08b32000001be804c31f4000187e0c931ec00016f6d5831e400018f103c31dc0001c3cf4c31d0000166ea6931c800017c5ebd31c00001c2059131b400016c793931ac000151fdd131a400029cc72231980001700ffc3190000222b4ab318800016e1dd531800001765174317400017d7912316c0001ba42e931640001704092315c00016f37c7315000017741f4314800015fce2e3140000162f01531380095fe5b2f312c00017dc0a6312400015d0bcf311c00017957903114000183fd96310800018e91ea31000001daf43630f800018a1e4030f00001eb143130e4000192428f30dc0001eb543730d400019d2fdd30cc0001a0d6da30c40002c8782b30b80001be4cb230b00001b2d65a30a800022bcaa030a00001a1ec59309800021e8ef7308c0001dbb70730840001e9cffb307c0002a41eab3074000202d4ad306c0001a9fee930600001f8d9953058000646910830500001a7f4d330480001be1076,
  0x3500000d43474534f4000106150234ec0001199f9734e000013be2d234d400010a682a34cc000142e55634c0000111734034b8000229c0eb34ac00012f744534a0000116c39734980001239a55348c00011ee97a3484000116676134780005e0c8b4347000011bec2034640001576261345c00012e81313450000122ab65344400023d829b343c000123153e343000026e75c534280001508a34341c00015441cf3414000186f3843408000158c4f934000001ae90bf33f4000191b01b33ec00014493ae33e0000148230633d800011e910333cc00057176e833c400011ef72533b800012cbf2c33b0000238e5ba33a400013e11e0339c00015e500b339000013692bf33880001894bc1337c000162384e337400014bacf9336c00019a803b33600001498adf33580001ddc996334c00014c880333440001501ac63338000134be5e33300001306e7c332400029c4c42331c00013d398f331400012be96433080004939e40330000014fd6a332f4000152130032ec000148f50a32e40001c1fdb232d80001339df732d0000136c70332c4000283552e32bc0001416c2332b40001474db032a8000133256032a00001826bcd32940001525dbf328c0001309ec7,
  0x37bc0000c687a837b40000e96ee037a80000e3f88c379c0000dbb7df37900000cd882437840000e78ca337780000d47730376c0000c834f937640000dbf42f375800011e85cd374c0000c54cd337400000f4009a37340001384deb37280000c7c6073720000132940d37140000dabdcd37080000c5dd2836fc000137cc1236f00000d0385336e400013a902536dc0000f42a6336d00000f8deef36c40000ebcc1836b80000d29a4036b00005dd58c536a40000c145ee36980000dd0622368c0000e58f94368000011b0c9836780000f255e1366c0001470fcb36600001659057365400011ede7d364c000103af0836400000f634ce36340000f64ca236280000f55d1236200004a02fdd36140000e5aba93608000173fa9036000000fe16f635f400010aff3c35e8000128ced335e000011c079e35d4000158c32e35c80001308e2f35bc000146678235b4000130769735a800027714cd359c00012630763594000119278f358800013fab85357c00016ae5743574000229c57e3568000156f04d355c0001168568355400010e2a82354800012bd0fe354000013617ce3534000163f98f352800012a06e33520000126cc39351400011e43a3350800016323ad,
  0x3ac80000f5702d3abc0000df838e3ab00000951d3c3aa40000b2205a3a980000a765ae3a880000a55e4d3a7c0000e6ac533a700000af14203a640000a259bf3a580000b1d8603a48000109b39e3a3c00009632c33a300000f7c3283a240001a90f4b3a18000090a7483a0c00009c3f433a0000009c8cfc39f00000f55d7c39e40001b2156d39d80000a8ac4939cc0000ab651739c000009b2f7b39b40000b71a6539a80000f20ac4399c0000a34b6339900000a152bf39840000b7d1ae39780000a2cbec396c0002000d00395c0000a42fd739500000a191a639440000c9a0c439380000f07338392c000099913639200000a3d5a339140000b4025539080001a91b1838fc0000b3d4f938f00000b4a8e538e40000cf83ef38d80000a449b938cc0000c8a32038c00000c197ce38b40000c696b038a80000ba3a7b389c0000c63a6738900000c2da3b38840000b632a738780000b95aeb386c0000c6620e38600000f93d5b38540000b9aab438480000b1526e3840002901b75d383400009fa62438280000ac25c2381c0000f9aa4b38100000afa5d13804000110b4f337f80000daa25337ec0000bed4c837e00000c49fbc37d40000e6b60c37c80000c8ca54,
  0x3e3000006b7efc3e200000ad12093e100000678b733e0400006f7db53df400007926b33de8000080f3323dd800008306df3dcc000070021e3dbc00006ab4de3db000006781243da000006a1d463d94000067abbd3d84000bb69ec03d740000642ac03d68000064cd063d5800006312a93d4c0000761a6f3d400003d530193d3000006885b73d2400006af74e3d14000074c5693d080000704d443cf8000070fb453cec0000754c033cdc00007b1e743cd000008e12e13cc000006f5bd03cb4000094edda3ca8000078a9353c98000073b85f3c8c0000f080973c7c000083619a3c700000d512d83c64000080fc593c5400008111fd3c4800011591ee3c3800008001c03c2c00009bf5553c200000b55de93c100000982b713c040000a4b9003bf800008be5c33be800018ef5953bdc00008f80523bd000008dd7cc3bc000009a45433bb400008d8a7a3ba80001dd3f3a3b98000095f7f53b8c0000dad67c3b800000a4d0a13b740000a09fc43b640000b959413b5800008a42813b4c0000b8891d3b3c0000a4ce903b300000a5d6373b240000a4d86b3b1800009497403b0800040433163afc00009690683af000008c21363ae40000baa7c93ad800008b677e,
  0x420000003f4b9e41f000004408c441e000004258eb41d000003f81f441c000003b758041b000003965d141a0000e8672ad4190000043c28d418000003a3a41417000003ecb154160000042462a415000004652b7414000004371de413000004c717a412000004d3637411000004d1db24100000054494740f000004659ac40e000004a3ef840d0000056d33e40c000005546d740b0000047565540a0000060546340940000b1595d408400005567bc4074000051f82d406400005f287d40540000931d05404400004f23164034000071741240280000616d84401800006c2b124008000053f1c13ff8000073c7ba3fe8000070a07f3fdc000053c7ed3fcc00005fedc93fbc00005a8b413fac000148b3323fa0000052c9423f9000006859ef3f800000ca0b183f70000052db803f6400006007e93f5400007498ad3f4400007640eb3f3400006157483f2800007db5023f1800006ef9143f08000067f1083efc0000a63bde3eec00005e6e3f3edc00005f7a9d3ed0000077a9093ec00001670b363eb000005d83793ea400008496573e9400005c871f3e84000061ea103e780000818ba33e68000086848a3e58000073eb613e4c00006ad1fd3e3c000081a9b4,
  0x46500000708cb3463c00002a5a34462800005231e4461800002a4a454604000030e66645f4000030fdd345e000002ffbc245d0000032930245bc000031657145ac00002cb6a7459800002c86da45880000289db745740001201753456400006f416845500000306e4c454000002a3230452c00002cee1f451c000034c4c945080000311fcf44f800002e20d344e8000120cad944d4000035f9c144c400002f93b544b0000043f5ab44a000004940eb4490000031df11447c000037fb0c446c00004156f0445c0000386d82444800002eb026443800007f8c574428000030bde7441400003f7fa74404000034c5a743f400003cb49b43e000004f4c6743d0000035031d43c00000395e5b43b00000357d42439c0000390e1c438c00014581e8437c0000311deb436c000035dfe8435800003b2e21434800007aced4433800004e24e04328000034575243180000400af7430400003a0f8242f40000550c6e42e400003b119742d4000038fba942c400004e585842b400004177a942a000003ccbef4290000045526642800000466c694270000037960e4260000057569d4250000041cd524240000051153142300000473afc422000003e1c754210000047973b,
  0x4b38000019b6284b2400001d92444b0c000017cf344af800002bed104ae400001cde554ad0000014c0974abc0000183dfd4aa400002bf51d4a90000024fb5b4a7c00001c94364a68000015a0d04a540000182ae94a4000001889534a2c00001df9944a1400001f42814a000000195d3649ec00001ebaac49d8000018830549c4000039b9ff49b000001b06e6499c00001b54f5498800001ae971497400001afa64496000001a7257494c00001b2209493800001a20f2492400001d3a17491000001af26548fc00001acc3248e80003484f5548d40000179bb348c000001be3a748ac000020a7ce489800001b2c754888000061d9fd487400001b328d4860000024f59d484c00001ce47048380000219ffc4824000023839f481000001d660c4800000020f99147ec000024ac5847d800001f554d47c4000026d20c47b000001f6e5447a00000228dfb478c0000685471477800002366e84764000028b06547540000258c7b4740000023b3ab472c000045cb49471c00002391244708000027b0db46f40000369a5646e40000286cbf46d000002f242b46bc00002b16f346ac00007146414698000027d039468400002a5627467400002b1cf846600000284f54,
  0x50e000000afe2f50c400000d55e250ac00000e228e509400000d55b5507c00000c252350640000112afe504c00000d016f503400000bc139501c00000f1aab500400001008de4ff000000ab6e34fd800001829644fc000000ec25c4fa800000c8d394f90000010b8924f780000101de84f6000000c79724f4800000cfde74f3000002151464f1c00000d48fe4f0400000d6f624eec000013333e4ed400000e72384ec00000f3d0f74ea800000e1df54e900000145ddf4e7800000ebca94e6400001008c44e4c00001235b34e3400000fd4a54e2000000fc7344e0800000fe4e54df0000012885b4ddc000011810a4dc400000f42574dac0000543b504d98000012b9834d80000010f2784d6c0000101aef4d5400001841d54d3c00001294974d28000015dfdc4d10000012dca54cfc0000151a684ce40000269fb84cd00000139e954cb800001b2a634ca400001621fd4c9000002ec63a4c7800001498034c6400001779f84c4c000014c1e74c3800001368a64c2000002a5b554c0c000012fa044bf800005836714be000001329114bcc000013e6d84bb80000242ff14ba000001470c44b8c0000180d8d4b780000173b3d4b6000001b49c04b4c00001dcc0f,
  0x5770000017b59a575400000553c25738000004f921571c00000c582f5700000004e6cb56e4000007387956c8000006856856ac000008137c5690000006b8825674000006cb9d5658000005dddf563c000007e6fe562000000c08e95604000005d2d655e8000019b7ee55cc00000610fd55b4000006870b559800000bee20557c000006a3fa5560000008be9955440000070260552c00000942b755100000079a4354f40000077c6854dc0000089e2854c0000006bcc054a400000cf365548c000006e0db5470000006b789545400001af4eb543c000007065c5420000007b0b25408000008cfb453ec0000078b0853d000000738db53b8000007e516539c00000911c753840000481b5753680000073ba0535000000946485338000009797c531c0000083b035304000008351952e8000009049b52d000000ac6c552b8000008f61c529c00000a68bd528400000f06e6526c00000a05f1525000000ac2ed523800000b35cb522000000a015552080000e7cadd51ec0000091dac51d400000aea3851bc00000a163051a400000c6567518800000c9170517000000a1cc5515800000aae93514000000b320451280000235e1c511000000c359050f800000a9839,
  0x5f2c0000021da05f08000002668d5ee8000001e9be5ec800000228c55ea40000020eb45e8400000226045e64000003a2d55e40000001f16e5e20000007d9525e0000000253ff5de00000022d195dc00000054d6e5d9c0000022fad5d7c000002afcf5d5c000002be895d3c0000035eb95d1c00000291b45cfc000002f5175cdc000002a3045cbc000002eb395c9c000009a16a5c7c000002887a5c5c000002b8dc5c3c000003b89e5c1c0000036d465bfc0000033b335be000000528a65bc0000002a32c5ba00000045a965b800000034ea05b600000037ea75b440000031efe5b240000037ca25b04000003d4805ae40000031bc45ac8000008a2e35aa800000301a95a8c000003894f5a6c0000033d8c5a4c00000362fb5a300000040e465a10000003dc7c59f40000033bd959d4000008f19e59b8000003a41c59980000037540597c000043a0b9595c00000361b259400000036e5759240000051a12590400000443e158e80000043d5858c8000004af0a58ac00000454e7589000000482545874000004d13c5854000004d52258380000044bf8581c000005184758000000056b6857e4000004612357c4000006b3e557a80000067349578c000004c517,
  0x6864000000ae32683c0000008dac6814000000d48c67ec000000dba667c4000000a563679c0000011f3f6774000000c1d1674c000000c6d4672400000128ee66fc000000e44c66d8000000ca4b66b0000001268e6688000000d9de6660000000ab0c663c0000025a126614000000e49b65ec000000bf8865c8000001052a65a0000000d2006578000000ee4e6554000000d9b5652c000000d3626508000002bb0964e0000005cfe564bc000000f57c6494000000e22a647000000115af644c000000efc86424000000f4d56400000001443e63dc00000105b663b80000015ba063900000011004636c00000113176348000001ff3763240000013c616300000001343562dc0000015e9262b800000146cd62940000012942627000000bde15624c0000018e516228000001245662040000014c3c61e000000182f961bc000001493a6198000001e4386174000001ded06150000001550561300000019109610c000001b1e760e800000164d560c4000001915660a400000205016080000001aed4605c0000019d57603c00000269e060180000019e965ff8000001edc85fd4000001cffc5fb40000139e7f5f9000000327525f70000001ad3a5f4c000001e24e,
  0x739c0000001f36736800000020e7733800000041e87308000000254872d8000000de0872a4000000242072740000003185724400000024ae721400000036da71e4000000300a71b4000000276271840000002cdc71540000002f6a7124000000311e70f40000002c6e70c40000004b96709400000037a670680000019b33703800000031eb70080000004fd66fdc000000545b6fac0000003a416f7c0000003a436f500000004a3b6f2000000046506ef400000047316ec800000041106e9800000047a66e6c000000cb566e4000000043126e100000004f0d6de400000052a16db8000000536b6d8c00000059096d6000000126e46d3000000049a66d040000006e7e6cd80000004e546cac000000802e6c80000000567d6c5400000063b46c2c00000079ad6c000000006ae16bd4000000718f6ba800000063506b7c00000063456b5400000086ca6b280000005c656afc0000006b046ad4000000da326aa800000066746a8000000065b86a5400000078d16a2c00000065556a0000000574dc69d8000000702369ac00000072e56984000000765c695c000001e47c69300000007c8069080000008e9168e00000009fd168b80000009767688c00000097c7,
  0x8184000000054c814400000005748108000000249680c80000000558808c00000005f480500000000855801400000006317fd400000006ff7f98000000081b7f5c0000000f307f2000000007d27ee400000012117ea800000007d87e6c00000008837e300000000a1b7df8000000096a7dbc000000114e7d800000000bb47d480000000e937d0c00000009e47cd40000000c917c980000000a8e7c600000000b957c240000000b517bec00000009bf7bb40000000c347b7c00000013897b440000000aa37b0c00000029267ad00000000b2f7a980000000bf27a64000000729a7a2c0000000ccb79f40000000d7679bc000000112e79840000000ff779500000001146791800000011a778e0000000129878ac00000012fb78740000001c56784000000015da78080000001b5277d4000000186277a000000016eb776800000016e677340000001e817700000000148d76cc00000034ed7698000000173a76640000001b15763000000016e175fc0000007f6275c800000018f4759400000017de75600000003f9575300000001a7f74fc0000001cc074c800000020b074940000001c9774640000002aca743000000026e9740000000022ac73cc000000361d,
  0x933c00000001a192e8000000006f92980000000085924c00000000aa91fc000000007e91ac00000002c5915c000000009e9110000000013790c00000000099907400000000de902400000000c68fd800000000de8f8c00000000e58f4000000001028ef400000001918ea800000001128e5c000000011e8e1000000001938dc800000001468d7c00000001158d3000000001448ce800000001058ca000000001bc8c5400000003688c0c000000012c8bc400000001398b7c000000014e8b34000000014b8aec000000017a8aa400000009ab8a5c000000017d8a1400000001d089d00000000277898800000001988940000000020b88fc000000021588b8000000023f88700000000248882c00000002f487e8000000026387a4000000031e87600000000234871c0000000a5986d800000004d28694000000031f865000000002b3860c000000052985cc0000000427858800000002f4854400000003428504000000046184c400000003a98480000000039b8440000000043c8400000000062683c0000000041e83800000000444834000000007748300000000121e82c000000003e182800000000531824000000004a3820000000004f381c400000004a7,
  0xaa8c0000000004aa200000000005a9b80000000005a94c0000000006a8e00000000005a8780000000013a810000000000aa7a40000000005a73c0000000006a6d4000000000ea670000000000aa6080000000009a5a0000000000aa53c000000000ca4d8000000000aa474000000000ba4100000000022a3ac000000000ba348000000000ca2e4000000000fa280000000000ca2200000000047a1c0000000000fa15c0000000010a0fc0000000014a09c0000000014a03c00000000169fe0000000001c9f8000000000229f2000000000179ec400000000299e64000000001c9e08000000001c9dac00000000199d50000000004b9cf400000000299c98000000001f9c4000000000209be400000000259b8800000000299b3000000000c59ad800000000269a7c00000000369a24000000002999cc0000000034997400000000379920000000004698c8000000003698700000000046981c000000004b97c400000000e09770000000004d971c000000007196c400000000439670000000007b961c000000006095c8000000006195780000000055952400000000a394d000000000899480000000005e942c000000007b93dc000000006a938c000000007d,
  0xbc440000000001b9380000000001b6480000000001b5540000000001b4d80000000001b4600000000002b3e80000000001b3700000000002b2f80000000004b2800000000001b20c0000000001b1940000000001b1200000000001b0ac0000000002b0380000000003afc80000000002af540000000003aee00000000002ae700000000002ae000000000006ad900000000003ad200000000003acb00000000003ac440000000004abd40000000010ab680000000004aaf80000000003])

def p18 : ℕ := unpack 12 (concatWords [
  0x0350000008388f034c000008094d03480000de371e0344000005925903400000065a42033c00000687d80338000006726103340000070a720330000007a82b032c00000af0c203280000065cf9032400000793a003200000171113031c0000048956031800000744d30314000005d593031000000a5b2b030c0000058d550308000003fe1c0304000003b0370300000002daaf02fc000002338d02f800003e9a3b02f40000022f6102f0000002706002ec000002371102e80000026d4c02e40000035b7c02e0000002877f02dc000001f4a602d8000006980b02d40000025cb202d0000003662e02cc000001a2c602c8000001b83902c40000015d4002c0000000f34002bc000011ca8b02b8000000a5a602b4000000bf0202b0000000d42e02ac000000c11702a8000001100902a4000000d2cd02a0000002083d029c0000008f2b0298000000c5c80294000000f2e5029000000096c9028c000000628702880000004c3e0284000004ff5402800000003db2027c000000442e02780000003f4a027400000055d502700000003f67026c000000928202680000003fcb02640000004b3102600000002de4025c0000001ec702580000016db0000000061c1676,
  0x04500000c2d5b6044c00009a9f3b044800006dcbff044400014fd4a5044000008a1cca043c000063a0bd043800009ef865043400006c416104300000609995042c00004df37c042800004227a30424000047d944042000003c075e041c00003486700418000ade3887041400002f3c520410000032d080040c00003780b80408000033ee54040400003e9c87040000003e352d03fc00002bf61703f8000040a2f003f4000037651203f0000072805d03ec00002b1caa03e800004a720903e4000034711803e000002bfdd903dc00010c829303d8000023bf7d03d4000031e0d603d000003f27fc03cc0000365cdc03c8000067c9e803c400002688e503c0000040a1db03bc00001ecea203b8000020a47603b4000023412e03b00000170e9003ac000019164703a8000013e4d103a4000311220003a0000010f2fe039c00001222b70398000013958503940000154da403900000143ba8038c0000160ae00388000011724c038400002439a3038000000f7b62037c0000187ecc0378000011086c037400004e7e5f037000000cfebe036c000011b1c20368000017016403640000205c1d036000000f3071035c00001174f3035800000c4a4c035400000bb548,
  0x0550000221a51c054c0001175c8d0548000248c6d9054400015d8c3d05400002547ad2053c000124b36005380001a5ac380534000169133a0530000126b5e1052c0004b7347f052800013dbbd305240001cebb4b05200002555d17051c0001705bce051800018b8f9d051400013ba60d051000012e8aba050c000c89062705080000f4a43505040001353c3c05000001400e7104fc000184519804f800024c8e2704f4000172550004f0000199c4f504ec00047bfd9204e80000e8a50104e4000143a53d04e0000171865b04dc0002043ff804d80000ddde2d04d40000f244b104d0000113914b04cc000115e10a04c80000e427f704c40000b973d604c00000b3a73104bc0000beb13c04b80000a2a87104b4000092b51c04b000269909e404ac0000711f3604a8000082c5a504a4000087e4d804a0000094d3e4049c0000a176b7049800008051d704940000c16d1d0490000066a4c9048c0000c5b6360488000075d97704840000bde6e0048000009b1363047c000082314a047800016e87e80474000082ee6f047000009f8abe046c0000c800450468000090fdef0464000070cb6b04600003a40d60045c00005fb8ca0458000071ec2c045400008cd328,
  0x065000029aa85d064c0006f6ee8e064800039edcb606440002de56e70640000733a5ea063c0002870b8e06380003d4243f0634000420737506300003b8d089062c000304f9a106280002a435180624000fc9d176062000035c17ae061c0003a4c44706180004611059061400039cf26f0610000688de07060c0003ea49f2060800042d5daa060400031ccd93060000035b270005fc0002ccc9c505f800026f6aaa05f4002b7c080b05f00002cdea0105ec0003097ff705e80002f893b505e400034f203705e0000498140d05dc0006d7962905d800032dbd9105d40004c0a70305d0000366deff05cc0002d9d1ab05c8000e718e4805c40002a33b3805c000035e82ff05bc0003d5e56305b8000327943c05b40005f5236505b0000216194005ac0002a8bfdf05a800037576a105a40001de118205a00003544a5d059c00018c5af0059800029ad85105940001dad25705900001bbcac4058c00021d02f405880001c780fb05840001b5089a05800001979a18057c0001620a0705780088f48d1f057400012173210570000148c27d056c0001660709056800015f33e0056400018f694d05600001964cc3055c000185edd70558000153f6af055400013f68b0,
  0x07500006a176d2074c0005b3809507480097fefd8307440005c3aff50740000708b8d2073c00069e4d870738000741f5f107340007d031ec07300008237625072c000abd78070728000941eff0072400080cd37407200013a4f3ed071c000839706f0718000d46917f071400080cb8c0071000080e87b3070c0007188a1807080031865cbd07040005365504070000061926f106fc000687001106f80008ff61fa06f4000acc134f06f00007a0a18606ec0006a5761806e80012f4003d06e40004fb9c1c06e00005a9f77f06dc00069000f106d80005befd9706d40008ea1aae06d000049382a206cc0004e456fc06c80008f8e12406c40003e6346806c000078f0d4506bc000476516106b800047001bb06b4000459a99806b00004d5eab906ac000520dd2c06a8000475df4806a400044fdfde06a00003ccf85b069c0003e40c660698000380de610694000336daa1069001e64987d6068c0002b51bf6068800030c575b0684000342c25b0680000369e8bc067c00037f03b806780003eb87ce0674000395f69c067000036d797d066c0003f4b1c80668000435f0cf066400036db332066000032c94fd065c0003016c290658000672bbc406540002ae338b,
  0x085000084e5b0e084c0009a9afad0848000818eb290844000830733208400007f9fecc083c000793f36f08380006d8644c083406bfafc48408300005e30124082c0006a8d76308280006f3bae908240007a170aa082000071a080c081c000851cbc308180007f75203081400077d8aef081000080adefe080c0009f9556008080007fe2428080400086787950800000ad7f1d807fc0006c91bf207f8000ac762cb07f400083c00ea07f0000748626b07ec0006be4edd07e80007f09e9807e4000671ef2a07e000149da6a707dc000567f58307d8000653552407d4000689319807d00015afe12907cc00059581cc07c80007e2e68407c40007def6a707c000070ed87307bc00067c36ef07b80015b0467e07b40005f7e46607b0000799450b07ac0008f9b16607a8000b0de96f07a400076628e107a0000909826f079c0006e9146f0798000716b9990794000625fc0707900034f4c1c3078c00063ad618078800071e8bfd0784000a2d46fd07800007e37fcd077c000bfdb1880778000911f8b707740013aee31c077000070caacb076c000a3454310768000bbce1fd076400074793ad07600007cb676e075c0007bfdcea07580007291cad075400069f2585,
  0x0950000eaa665c094c000f3f3aab0948000f5f21d40944001121ee8c09400011c19a38093c000dd79b8309380012d69cd00934001009b8f70930001e135bcf092c000e459ffe09280016b45f4b09240011c7e1860920000fcd97a1091c003c43f4b10918000fce2ab309140012f51ced0910001725f001090c001d602adc09080011a125970904001391d52909000010f5bd9b08fc000fda2fd608f8000dbd17b608f4000d4e334408f000a5ecc99f08ec000d475d5d08e8000c64bafa08e4000f10df5208e0000ea56fe008dc0014bd42e008d80010a6cc4308d4001cd0092208d0000f61435c08cc0011d73c1308c8000e16eef008c4000d9fe4d408c0003d31b88708bc0009d4571808b8000b732ea908b4000d91f33f08b0000c49321d08ac000f2e5e9308a8000ea480ec08a40009e88dd708a0001a194b44089c0009b85c510898000aa7e4450894000b434993089000098cd92d088c001abecc10088800083381a5088400090069e508800015d2edd1087c000a64a4f108780008a4d8220874000aed3d960870000930ecc5086c0009e28e790868000ccd2d4e0864000baff4ba08600009f7f46a085c00097c8ce70858000933ca500854000af96cc9,
  0x0a50000bd9a7210a4c000ce2d9a70a48000e82635f0a44000b967b9e0a40004350cb570a3c000b685bac0a38000dfddb6e0a3400122d24390a30000cf969160a2c001241e1480a28000dd46ad90a24000f27f7f10a20000d9647c50a1c000d222c7e0a18004358e3090a14000c17d69c0a10000c8baa480a0c000d9f1fe30a08001417aea70a0400137c2ffa0a0000111c9c5709fc001ba221ea09f8000dfe611209f40011b7535409f00014dfed5d09ec000de4b8f009e8000e2ed67209e4000fd345ef09e0000d1f6c2509dc000d93f2a909d800b5a7bf5109d4000b44933e09d0000d0a16e909cc000caaff8609c8000fc6b69e09c400136e300509c0001523ae4009bc00120cc83f09b8001cb7ad3609b4001197c5c809b00014a1abb009ac001214162509a8000f26516909a4003a95535b09a0000f0be6c8099c0012151f3b09980017615dce0994001130492c0990001d36ef9e098c000f53f82b0988000fc65ffb09840011cf17180980000e2bd41e097c0011cdad8c097800105680940974000eaf30050970000eeb30f4096c000d71cd1f0968000d3890410964000c9077ee0960021747d9f6095c000a7befb00958000c012e9f0954000ca5be4e,
  0x0b5000208c2f650b4c000e56287e0b480011800afc0b44001c3c7e9f0b40001857af970b3c000e5982cf0b380016483a420b340013902f1a0b30000e80f2c60b2c0016bbaa720b28001400632e0b2400116783ac0b20000f37f3380b1c00124f05b00b180012b372300b1400110a4eaf0b10000f48401a0b0c00104761d40b08000f1b5e0e0b04001008cf160b00000e7425810afc000e54b6150af8000dae42a00af4000cbbe2ec0af017fdbdb63d0aec000b1dc63a0ae8000c78d8310ae4000d6d59770ae0000d88c34a0adc000e27d7150ad8000e1233210ad4000ef56ee80ad0000e4fe6600acc0010bb54b20ac8000f11e0300ac4001073715f0ac0000fdb9c6f0abc0010425d3c0ab8000f38ffe40ab4000d3c389d0ab000124e20400aac00141b08790aa80011f688240aa40012ea00340aa0000e9c5b8c0a9c00116b28850a98000ec4b4dc0a94001bcc7fca0a90000cdb4afe0a8c000d44d87e0a88001d06ad770a84000d57983f0a80000d30812f0a7c00132c9e100a780010b2886a0a74000da06e620a70001228fd3a0a6c000c3857150a68000e807f380a64000d77f5050a60000d040cb10a5c003e11ca4c0a58000b8500000a54000d4658aa,
  0x0c5000153dd3af0c4c023bf3342a0c4800154d0f410c440016ac575a0c40001bfca4e50c3c0018675abd0c38001967336f0c34001ac6464b0c30001600b8ad0c2c001eb316800c280018b644020c2400359582700c200018e3dec40c1c0024eace270c1800181107600c14005259f9dd0c1000183fdb7a0c0c001e0e77260c08001d565fca0c040024f786bc0c000022c84ef30bfc001977b0710bf80019a5ca110bf40013c290800bf00014dca29c0bec00c22bf5d00be80014c2a9580be40015ddcddb0be0001577cbf00bdc00171baca70bd8001ade7c630bd40019a8cc790bd0001606b1b10bcc0024447ace0bc8001587134d0bc4001c1fe7bf0bc0001922d88e0bbc00144212600bb8004df3e2810bb4000ed82b860bb00012840c4a0bac001440a90b0ba80013b14b0c0ba400188435360ba00012469f9c0b9c00176323500b980010b3ebff0b94005190a3640b90000eec407c0b8c001177fa670b8800109f99a40b84001066575a0b800010ff366c0b7c004337e5450b78000d676d9b0b7400115598520b700015e400270b6c0010cf9e640b6800198288550b6400106009690b60001267be370b5c0012af310e0b58001476cea80b540010396030,
  0x0d5000288e54510d4c001c6a30770d480015ab1f030d440017680fa40d40001e8de4610d3c00174290310d3800173132320d340017e011c40d30001a398a3a0d2c0016b323d50d28001538b1340d2400135880980d20075c77cdf20d1c0010db75c50d180013c509a20d140013f333830d10001a6ce43e0d0c0016103b610d080017a9b2720d04001a2fb2260d00001a80fc2f0cfc001c7e32580cf8001a42997e0cf4001580c6810cf000205cb3930cec00260d416c0ce80015a151180ce40016c0336d0ce00028377d5f0cdc001d1452110cd80016151b4b0cd4002a4ab9730cd0001e5ffc7f0ccc001b99755c0cc8001f0ac6180cc40016478d670cc0004e1d4afb0cbc001d73801e0cb800205a048e0cb4001f8ca61a0cb0002fa185230cac00224606ca0ca8001ee05a6e0ca4001d0981ca0ca00017586b610c9c00be95cf850c98001aff0e6b0c94002082c9a50c900026c968cd0c8c001cd5f6940c880031080a3f0c840026e75fd70c80001d51d24b0c7c004cb0fc610c780020e14bae0c7400244efa100c7000297fc8e70c6c001dc99d820c68001e7bb0a50c64001e3859120c60001e3802040c5c0018ffe1040c58001a50bfb00c54001994632c,
  0x0e50001b400e110e4c001c56f8ac0e4800175bdff50e440038b960170e40001396eafb0e3c0017b516590e3800188111460e340017cea6080e30001439925e0e2c00218583d30e280016d245c10e240014332af60e200019d346f80e1c0015c8cf1b0e18001762b0e70e1400133af2710e10026e3fb24e0e0c000fdd13810e0800127f24ae0e0400185117850e0000144ce77e0dfc00192168750df800139822e50df4002041069a0df00016b29e860dec0018d667230de8002bbb83080de400172699250de00032b564b70ddc001a73f1920dd80021e0e5330dd4001da9fd770dd000449f53410dcc001b86f9d90dc80022ee9a290dc4001e47a8540dc0002d4e30ad0dbc00227dcfba0db8001920d3e40db4001d98c42a0db0001b10103b0dac00b7aca0620da800133a6e710da4001a19494d0da0001b293bfb0d9c001db445c20d98001e5a426d0d94001bee57b80d900036175dd90d8c001fa883e00d88001e63a2ff0d8400184116b40d8000537efdef0d7c0019f186280d78001b9525550d740018b6dffd0d70001bfb4ee40d6c001541e5d50d6800286eaad30d640019768b1f0d60001897fabc0d5c00254dcbd10d580019302efb0d5400143163d8,
  0x0f50001896ac3d0f4c001f13e7ee0f480014fad8870f44001261b0510f40001b3026210f3c0014869b6a0f38001592ec820f340014f7f0d40f3000189160cc0f2c000fbca6e90f280013e8a2bd0f2400c64b6f810f20000e2e33cb0f1c0014e447d80f1800130d626b0f14000ffe92f60f100019b8c2ea0f0c001598ba2e0f080015b4354e0f040011a1d3cf0f000014209f300efc0014c416320ef800181fb4d70ef40013c4a5e40ef0000feb277b0eec00120fe3220ee800db56f31e0ee40011cf1a1b0ee000151804790edc001685e0450ed80014f73d130ed40012145dad0ed00028d180680ecc0014aed8ce0ec80017ad0ce10ec40013ebb0050ec00022742cf80ebc00180af5dd0eb80018ab9e350eb40018e2d4a40eb00016f7c4820eac0014ff954c0ea8001ad5fe210ea40013a90c530ea00014202fcc0e9c001541e85b0e980012241fab0e9400dbe849080e9000114a03ef0e8c0014d083700e880015c244430e840018aa59eb0e80001667e5230e7c001533a2e30e780026804b340e740019d837640e7000153850a60e6c002ea678980e68001ca7dd840e64001f978d730e6000171df2340e5c00160275570e5800434715bc0e54001bf27ca5,
  0x1050001381d74e104c001432aaa010480013b56cd610440014f24684104000158d2cb1103c00142c4bf410380013a13ce5103400167dbba110300016fe0000102c001646affc10280016f0ae1610240016daf42f10200017e216c4101c0015ca291410180017e88aad101400178b4b9c10100016af8292100c0019db09e91008001803c4591004001d5fb7a7100000178bc7c70ffc0014c6671e0ff8001b1511ca0ff40016c992bc0ff000152abf700fec00173a0d690fe8001adf3d0f0fe40011aa0a7c0fe000233b820b0fdc00125cd51b0fd80017cc65fd0fd4002de934420fd000129264190fcc00257db05c0fc800131f35730fc400136dc6bd0fc0002cd4a7bf0fbc0011170e3e0fb800162d12bb0fb40019a1af060fb00023a8db320fac0012164bc60fa8001bfd62320fa400124731ba0fa0004776bf410f9c0012246e1d0f9800116495450f94001a27a9d80f9000130ec3b50f8c0015d996ee0f880043762d130f84001881cd3c0f8000168855ba0f7c00179294670f7800139f20980f740018034e5b0f70002107b0080f6c0018cac17f0f680013ce9a4e0f64001bc455880f60001781c8cc0f5c00182558670f5800155ad4e00f540017ed1102,
  0x1150001b082b4d114c00113a42281148001d03433311440042fe4fa91140001a648020113c0018a78448113800177e8ba0113400184747601130001432f929112c00422dff9111280019acbd5f1124001d4d059d1120000fba07cf111c002db12b681118001a3bc317111400107f2ec91110001a4f265f110c002b646a3e11080010659cb711040018f1ad6e11000027081e4d10fc0016ef144c10f800305e9f3c10f4001493fd8310f00016fd8b8a10ec00234d36fd10e8001552389c10e400160493eb10e00017d5230510dc001b89277c10d8000f4041f010d4001e11613c10d0001a4d336b10cc001d7085ca10c8001d2a5aa910c4000f8fe50c10c00020b1d29710bc001708883510b80018034c2b10b4001cae6c0110b000160d9a3710ac0018bee25b10a8000fff7f6510a400198c319710a00015e0714d109c0017ccc5ca1098001679bb66109400183d09aa10900016204cb9108c00148676a5108800167d28c910840014259c3310800014721b31107c001457ba311078001360dcd4107400130688e81070001245cf89106c00116b4c80106855422a6b441064000f59b4c51060001104ac04105c0011ffa64210580012b2d76b10540013159516,
  0x125000177e5f85124c001ff5e8cd1248001a9ee12a1244001967492f12400017bd8f5a123c001341434e123800efe7b7351234001276509212300016c73719122c00178ec1f61228001c6ac6be12240019462b2612200019c82758121c001eac95031218001ce04c891214001455d0091210001cfc8694120c001dba24df12080022b0e9a4120400148264e21200001fea2f7b11fc00265deca211f800173ceeb211f4001bc2adf011f00014e2f75511ec001856a4ac11e8001971b29211e400f84a8b4511e0001075c79411dc0019b51c0911d80012baee5311d4001ed0db5411d0001293ed2711cc0014e879d811c8001bfd130011c4001513014211c0001ace538b11bc0018bbeb0f11b800131538f511b40019c0d2c211b00012c8840e11ac00160eb2c911a800c15ae04c11a40018310de011a00013376be0119c0016a3e3f011980019add66611940029d21f6911900012600c69118c00144f5a521188001f2ef47b118400152e644011800016e963b3117c002b86939e1178001275e9e311740019db177e11700018f52b50116c001ee2332b1168001834e16a1164001c76738a11600012939646115c002adff6ec11580012fc383f1154001ad7dcef,
  0x13500015e4df6a134c008c6716bf1348001adbaae9134400243e086d134000236be2bc133c00219402c71338003c365d8a1334002ae527b913300022f7239a132c0020f0aa4a1328001fc3ed26132400c38256191320000fedf9a3131c001fbbc65b131800223a3ce013140022edec4113100026aef9e5130c0022cdb57413080031fd62151304002c02a415130000215b903212fc004bda89e012f8002050a42912f40028d8f62b12f0001e4c702312ec003b7c371812e8001a3aa9ad12e4001f395aa412e0002e13cde612dc002167f84612d80020a288af12d4001a9cdecd12d0001ba2af7e12cc001c5b3c6412c800197dbfd112c400181340ea12c002962cdaef12bc0014a2697812b80016e9baf212b4001775601712b0001dddcb9a12ac001bc2790712a80018ecfbd312a4001896bcd712a0001edf7626129c0021d2acc712980018b78c591294001b3ff12b1290002a8be57b128c001794732612880037dba80b1284001c008e51128000243bb3e8127c001eaaea751278001b73732712740057610a1712700018673035126c0018433d2b1268001b4d49d9126400224eea8d1260003140d4e6125c0025e20f921258001b96ebad12540029fb2449,
  0x1450002c3ed55a144c004ac517f41448002de510661444003822a00a14400029b9b999143c00353a0a231438002c4a888a1434001aca1a3a143000d21179f1142c00179eb8401428002874f36d14240028af1b8514200021cd96a9141c002cb605b3141800377c7b74141400220313751410002e8a6e4c140c005891d24c14080016c6bfa614040023c464af1400002ccbd47c13fc00258807bc13f800179859be13f40035eff48613f000236a67bf13ec0018dd356513e80031ec94d813e4001f511b2013e0002902811613dc002065310c13d8002587ed5713d400228d28f413d0001920cc0a13cc00288c039a13c800227cca7d13c40023915cb013c0001276166b13bc0020f866c913b8001e9f851613b4001d00b58a13b007be9013b013ac000f2bc11813a8001ba1894013a4001ab9103713a000205ffca0139c0013daf46c13980020114420139400236979811390001f3a82df138c00241352761388001fbffd1913840016aa27f21380002216c7ef137c001eb24ee31378002b6356c51374001df5bda81370002ffb155b136c0013ce78441368002129b8131364001c71be4d13600031706c60135c002061e551135800228d5d36135400227842cb,
  0x1550004fb70b22154c001575daf4154800153d48ae1544001f8df0eb15400016cccd8e153c001d0cbc9f1538005728a0c7153400133e104215300027a7b187152c001641457c1528002b2d302a1524001593d48c15200018d9e851151c002281e4fb151800126767161514005e896bee151000167d5129150c001803cd5e1508002cfc62621504001aa7e61a15000023b40c5b14fc0027c9eab514f80026a4bee214f4001fcf257514f0002a6bc0c814ec001733e5ec14e8001602614e14e400228b55de14e000d653d7a214dc001e29478914d8001692e42c14d400257d9afa14d00020f634f214cc0030e9830114c8001ab600da14c40034213cbd14c000215ca0a914bc0029ac3be114b8005debc91a14b4002173ca0114b0001cb651af14ac0030a5960f14a8001a089c2314a40042b1cbc214a0001bddaf76149c002ec1bc9f1498001a8340781494002810c51e14900023d48540148c001b727d5314880022daf3fd14840017bd0c5014800266fd2aaa147c0016f1e82614780021eff0d71474001c7a25601470002502e7d2146c002d08344d1468002035ebc21464002b9fe2771460001c8b1472145c0044b5c0191458002aeb78fb1454001fd8ad4c,
  0x165000151efbe1164c00199fb075164800154c9bdf16440016dec46e1640002161341c163c001f74e37716380023caa8a11634001682dfed16300018326ae9162c0015878f95162800251ab047162400187150471620001c15f332161c00142afe3d161800173cbe4c16140022807482161000162ff605160c00156914bd160800179cb1871604001601f7d21600002093c0f415fc0015aceebe15f8001484524515f4001548b9b615f0001c2e4c6515ec0013be0bf515e80012fcbc4015e40011f94d3c15e0195420f9c315dc000f16dc6c15d8001112a29a15d400125cedf115d0001c5f503115cc0013ec477915c8001535987515c40014f04c8a15c0001dde8bbe15bc00177670c915b800157fc43e15b4001634be6315b00023c472d015ac001488b47015a8001705076215a4001e1e806615a0001904680f159c001b350665159800239912571594001b5119dc159000141a8929158c001866e9511588002fb95e3f15840022ac5135158000153c4e28157c002ce375fe157800176a07681574001505c89015700024bf2cec156c0016bc46711568001635bf36156400349ea2361560001492cb06155c0025ac6196155800162aa2e1155400135e0a5b,
  0x1750001aa4bdab174c001ab24b40174800163356a01744002a24f2de17400018a5f546173c0029a52eaa173800182797e017340022ef5e2d17300018e1e977172c001a043df61728007c5d2807172400152ab5fc172000186f7a52171c00210234f31718001bea327117140024de123c1710001ba71495170c0024e961571708001d8cff4717040017e021a7170000174030a416fc00158ebb8e16f800d3d5d81616f40012c0ec6516f000158cfc8416ec0016314a6a16e80015dcf2c316e400204eb02616e00017ca439116dc001e2ec91316d800198e9eeb16d40018ed25da16d0002649b12616cc001690b1ff16c800199b6c0b16c4001e9976d416c0001a1d378516bc00164f626316b8001ea5797316b400560cf92916b00013f85adc16ac00162dbf8616a80016cc561a16a40017265a8e16a0001b7a537c169c00180a37331698001acbae5c1694001693eac11690001e596eab168c004f1c5e011688001481f3671684001a6028551680001323ec82167c001667a79816780013be22ce16740014db53c81670004f8a2b43166c001425f7f616680018943a7516640016d885ed1660001398eb54165c0029a9b0561658001373642616540023070c41,
  0x185000153fbe31184c00306bb57b1848000be803391844001284db8f184000135a7797183c0026b7bd441838001717ef151834000af7687918300016230b50182c005748cb91182800132e355518240018ecd087182000179cb342181c001b7b65cd1818000e8975d118140016297dc01810001744e305180c0048f495e418080016a2914d1804001bb9d2c5180000235bcfcf17fc000cb23d0417f80029aede7217f4001a24e9eb17f00024d1a93517ec001a2c53c017e800193065c917e4001b58f2fe17e00017cf296e17dc00be45fc6617d8000ab3426b17d400187ea48517d0001a41123917cc001be48fb417c8001e7b303f17c4001e668b3f17c0003687ab6f17bc0025cf06bc17b8001d5fdd4217b4001c321ff817b0003c4a4eb717ac00190f6ac017a8001dcf73a117a4002185004317a0001bafa3f2179c002d4eea8d1798001a2920b11794002008a5d0179000183747ab178c001d23ea7d1788001e5451d6178400198daf901780001856e2b4177c001b4d164c17780016908bf917740017a62ed3177002410d36bd176c000bce568a176800145d3a2b17640016a2ca79176000185a11ae175c0018172d871758001a40ba1917540018a5beb4,
  0x1950001876c45e194c000f032ad5194800174223df1944001662b459194000092075d8193c007f6a428419380011c365a019340013795cbc19300008be214b192c0019800e4519280013e36b7c1924000d404aea192000174dec7f191c0015212ea719180009beaa711914002397d82419100012db7a25190c0015c333ea1908000a2fca481904001459ea5f1900001352f11f18fc001a7ca04b18f80011e2adab18f400173837bd18f000130f7d3e18ec0017a7b8f118e8001427f58618e400126e0a8518e000186bd53a18dc000982750218d80014017f3118d40017f929ad18d00016b4085318cc000cdb046918c80019a906a518c4001408b9ed18c00016c3282118bc000b25cd2a18b80012d9bfd918b40014adaccc18b000136a708618ac000ab8686f18a80013463ed518a4001241ab7218a00011fbf924189c07c3d155f718980007c1bdd0189400107c0661189000123b0783188c0012f1ef5218880009d6165e18840013dca21018800015e8b019187c00158f613d1878001676d6df187400097bf36518700016b782d4186c00149fcb1b186800177448791864001803cfae1860000a0bac23185c0015dc7c121858001453907a18540016f76af1,
  0x1a5000088a85541a4c0011d769981a48000734fe3c1a4400100dfc2b1a4002b47c647e1a3c0007031c7b1a38000f3637cd1a3400081105df1a300010e78e411a2c00092375801a280010bd88c81a2400093bb4f51a200014aac8df1a1c0014194c891a18000d27b93f1a140011618efb1a100008671b841a0c001581eb051a0800112505121a04000e6159e11a000012e1ea5e19fc000a1fc68819f800158e998519f4001320621d19f0000b91595419ec0011b949e219e8000967239819e400524ac6d419e00013091b4a19dc000b4d583c19d80020f8737519d4000a8e82c719d00017854ef419cc001422a3a219c8000a32df1019c400411cdf8819c0000a9b46a119bc0016bb694f19b80016a9901619b4000efe0bed19b0001882c99819ac003199410919a80009abffc219a4001867908d19a00018f74880199c000a737184199800168e52f51994000edc489e19900017bd29a0198c0014eccf4f1988000af975ea198400b00e071b1980001639b8ef197c000a26f4e21978001664bca2197400153f42a5197000111d9fa8196c00141ae48e19680013f6733d1964001d46e96619600016abd5a1195c0014bbc43019580017ba235e195400142c536e,
  0x1b500006a0d41e1b4c000eb89c441b480008580f521b4400105a5a561b4000090436a11b3c00112c91761b38000bd5e56e1b340018011f451b300007a63f861b2c0008ea63b81b280010a434331b24000c254da81b20000fe9237b1b1c0009283d4b1b180013b9e5291b14000870c0561b100018f9374a1b0c0008dee15f1b0800105921341b04004334dabe1b00000f41f2071afc000a5c538d1af800129ced061af40009745ca51af000160383581aec0009adb4711ae8000a6d893b1ae4001183b3631ae0000aa48f391adc00121b59d81ad80008156db11ad40044c7f5bb1ad000089da9821acc001371976d1ac8000a05a4591ac400167e05361ac0000a8392ac1abc00112187291ab80019e004ff1ab400134b08481ab00009c0b0c91aac00141085121aa800090a9fa61aa4001e79f5e81aa000141c798d1a9c000945db891a98001afa31ce1a940008f0ec3a1a90000f7d38081a8c000c6cf2af1a880012094ae91a84000d5e967f1a800023820a4d1a7c0007ee39a81a780010ed78261a74000bd838c91a7000118e02931a6c00083c23971a6800103006a71a64001542cc511a60000908cf8d1a5c00125119541a580008b1ab051a540011b18534,
  0x1c500007d1063c1c4c000f7ac0381c480007c0bf2c1c4400068b6a101c40000e62f8851c3c0006b1cc5b1c380006b365401c34000e18d2281c300007828dbd1c2c00063b7b211c28000d653a301c240006635e011c20025eac6c401c1c00056984571c180005c2b8ac1c14000c28c0eb1c10000796e16a1c0c00072705191c08000cd504151c040007e83eda1c00000c082b7b1bfc000d577e6d1bf80006d5e3d01bf4000f2f2c201bf00007d0812f1bec00077e6ed81be8001167d25a1be400071783d11be0000a7842191bdc000f36ba3c1bd80009694f181bd4001514c3b51bd0000774c33c1bcc0006f797831bc8000f80cc291bc40006f55fe71bc0001b7ad3101bbc00073e4c371bb800095bf0b81bb4001391fd9d1bb000070c07a21bac000fa08db01ba80007790d531ba40007d11ef81ba00012a938f71b9c000cc851dd1b98000f4e52871b94000819c9fc1b90001dfa6d6a1b8c0007f2a46d1b88000717ecc91b84000eac1c261b80000ce82add1b7c000fba3f6b1b78000764e3a91b740009498a071b70000e520baa1b6c000956a39f1b680010c4fae01b6400070f5eee1b60000f15dc6c1b5c00074f05bb1b5800bd272a081b540006f6969d,
  0x1d500007d8a2c51d4c001370cb111d480008d24abd1d440009a77a8c1d40000c54b81c1d3c000e3c1eb21d38000a27d8061d34000781f5d41d30000692d0781d2c000da84cad1d28003f3b1cf81d240005cc3f971d2000074f04d01d1c000e1e4c5f1d18000910e5231d1400065914671d10000bf84df21d0c000ece01531d08000940c5d41d0400081fd8bd1d00000f93593e1cfc000c1be3da1cf80007a89f9e1cf400069d330c1cf00021ed61a81cec0008d4beb71ce80007b9b1891ce4000e98fa911ce0000728b5781cdc00161ff53d1cd80007cc3bfc1cd4000cc5c5331cd00008fd58cb1ccc000701314e1cc8000f0a99971cc40009663a0b1cc0000665763f1cbc000f1b234d1cb8000664f7ee1cb40016d78dcd1cb0000b271f721cac000d64e6c71ca800069d977f1ca4000818bf0e1ca0000fe581301c9c0006f59d401c98000633dddc1c94001250ff931c9000084f0f361c8c00064867a91c88001e4556461c84000a6d4ec11c8000065f527b1c7c000fcb0f651c780008f26a491c74000636eaa01c70000e10792a1c6c0009e678981c6800075a611a1c64001089fa391c6000067c44981c5c0009d6ab861c58000f25a0cb1c5400071ca6bc,
  0x1e5000071fb32f1e4c000703af431e48004ae80fa41e440004f0c80f1e40000732aca21e3c000e3021d21e380008c050611e3400079065121e3000095e054a1e2c0007d28c111e280006dc22f41e24001844c5ea1e20000631b4df1e1c00084210d81e180007ee7bba1e140006f15e191e10000f88055d1e0c0006ece3b71e0800062c2cd91e040008a180ff1e00000657347e1dfc000f3fa0f81df80006f686221df40015a49db31df000061705ac1dec000740268c1de8000dfa9a011de40006bfe57f1de00006ade0af1ddc00067afacb1dd80007018ca71dd400b2750f911dd00005553de11dcc0006b9395d1dc800068311de1dc400075882be1dc0000fe3edd31dbc0007a72d021db8000787dd261db400074016e41db0000e7511d41dac0007d2d9831da800075a1c551da4000817d9831da0000c21ba491d9c000fb8c3e91d9800071a9c581d940007bb07f81d900007f8b89d1d8c000f99aaf91d880005b0a0981d840015b574871d8000070523691d7c000f59816b1d7800087728f41d7400083f5bf61d70000c3cca0b1d6c000df6950b1d6800155952781d6400072b37821d600008488a401d5c00095ef66e1d5800109b75391d540009a7f0c9,
  0x1f500014406ac21f4c000772e3a21f4800079320941f44000740227e1f4000127dd71a1f3c00085b07971f38000676ad381f34000a9bce8f1f30000645af761f2c0007932f3a1f28000627af391f2400070b423e1f200009035ef11f1c000642274a1f18000e5d9ee31f14001946d8001f1000072a8efc1f0c00065a2ca81f080007bf52181f040006d772a41f000008152fdb1efc00068e7fdf1ef8000ec0ffa31ef400085258b31ef00007575ce81eec000ab457581ee8000727cbb61ee40007b53a231ee00006896c6a1edc000bb656901ed8000e5c83b01ed40007bcfc581ed000061549af1ecc00072a32141ec80008f6a82b1ec4000796eca01ec000352897131ebc0007cee9fc1eb8000cd7ab2e1eb40006d2bc2a1eb000067112bd1eac0006d77c1d1ea80006e67d461ea40007c524591ea000418bceda1e9c0006080ccf1e9800064278631e9400075bd92a1e900006a53e251e8c0006c3d4c41e88000785e0b21e84000e667d811e8000067d72501e7c00092a02af1e7800063503921e74000928fbb31e7000074ee9511e6c00103ad1d01e68000ab1282b1e640006e3654c1e600007f7ceae1e5c00089e23e61e5800081dce191e54000f165532,
  0x205000064ebd2c204c0006f2d7b72048000665f30e2044000a16257e20400005e7a6a4203c00097cdc7c20380005b8d20620340007c18e882030000622c2fb202c0006bac77e20280007a7eda520240007ed70ef20200005cbdc47201c000824ed2c2018000e287ec42014000809744320100006a03624200c000725d65420080009e1551c20040006274a322000000a50c29b1ffc00064ad1c81ff8000844f2641ff40009bd54861ff000068cb9b41fec00067448e91fe800081308311fe4000ad125fa1fe00005afe19c1fdc00083cc61a1fd80005dd732d1fd4000b0cde061fd0000d1772a41fcc00069410581fc80006bbe6521fc400060d9ca11fc0000c5fa3471fbc0008307e061fb80005f56d221fb40006554b381fb00007fc963d1fac000c2e49831fa800068394981fa400073dcafa1fa000080560961f9c0006096f221f98001b1fba6c1f9400063c76761f9000089089a81f8c000680b7f61f88000628fb161f8400065b13371f800006925c6d1f7c0014c8a97e1f780006255b761f740005e4081b1f700006d925da1f6c00068adcd51f68000eae33621f6400065d46f91f600018d7a3521f5c0006cc6cb41f58000636442b1f5400063e16e3,
  0x21500006ccb88f214c00060c768221480006b9fe5c214400061ba3b9214000063adddf213c000705fbd721380005ac2d1d2134000651c2e421300007f52eb6212c00067050c121280006736ec121240006af6c9f21200005ef75a3211c00066e80df211800060dbe0221140006718de821100005eba166210c00064ecf382108000611593e21040005f32458210000061b62e420fc0005f546db20f8000594e31220f400059ef18920f00005f64fae20ec0005a907b620e8000596ebeb20e40005749aed20e000054862cf20dc00057d21df20d800051ae77820d40004f1a53820d1270d33095920cc00067a91b120c80004d4c87620c4000506f39520c0000531bb1520bc00057c4fc620b8000589788120b400059cac1620b00005a328a920ac0005c87d1820a80005f887b920a40005dfb84d20a000063b14e6209c0005ca61882098000687a0d020940006330795209000067df321208c000588caa120880006613d0d2084000688eaa120800006aac29d207c00067b0e49207800068bb5fe20740006a1ebce2070000638ed9b206c00080c383a20680006ae42c220640006602bfc206000066ad9fb205c00063007f720580006c1c67420540006b91be2,
  0x226000063c439c225c0015e83e9a22580005a203d02254000681216422500006dc2a9b224c0005dc4c2e22480005d7c0e92240000591edf9223c000525316122380014530e6c223400055ea1ec22300006458fc4222c00053c9d5e22280005b95a9a2224000727aa96222000050b96a5221c00148dda4822180005bd401322140005c2905a220c000667f37622080007aa08fc22040009836643220000062b821a21fc000759c4cd21f800059b205c21f40005c433bc21f0000ae3656021ec000716e4b521e800064f1efc21e400056599de21e00006d9b87f21dc0005ba5af121d8000677efe121d0000a0bfbd621cc000617909621c80006a2b30321c4000a6a62fe21c00005a28b4d21bc00072f4a2c21b80006d5a70e21b40005b0040e21b0000a0e66c021ac0005f535e221a8000735602321a4000a36ab3321a0000529416b219c000a2c376d219800069a92e821940005a8a46d2190000737f061218c0005cf2b87218400075fe148218000064cc29c217c0007715a8a21780007ab521c2174000552202821700007ca782c216c00059667752168000780f0f52164000579e7db21600008f3b0ef215c000797c2d12158000683345d215400072cb4a3,
  0x2384000526371723800007a976bf23780005d35d9c23740005e0747c23700005daa231236c0005bd00bc23680005b563f32364000510af5b235c00068afb30235800050e4ab323540037953785235000049e86cd234c000536a04c23480005ca85d223400005539b17233c00065c506223380004edb68b23340005f222ac233000056fd031232c0005a52759232800346bdfbd2320000581c272231c0005c490b2231800050df7db23140008b4aac623100005844204230c00064c211e23040006554ccb2300000668526d22fc0008c4f38422f8000651801322f40006e2206022f00005affb1e22ec000a17b79e22e80005e4b5ee22e0000799190222dc00063f6ed922d800072443e622d400057b5cd822d00005d8514822cc0006d0b28122c80005dcecd822c40005bdfe1022bc0004e1621e22b80018a2a59f22b400058fcec422b00006d9c00d22ac0005fc237322a800077fdff222a400061a3ec522a00005d9c3f122980005e3d78e229400058c13362290000a1ec226228c000553e5c52288000b30a059228400073614e2228000053d77a5227c000675f959227800075deaad227400127cb37b226c0006c9618022680005eadaad226400060eb33d,
  0x24b8000756225424b40005448c8224b00006d1ecc624a80005d9b4c624a400050e254924a00005709067249c0006c19061249800059c2ee0249000057936c8248c0006cfb0572488000529c63a248400053c8b6f247c00056f32bf24780005381182247400a1a7448924700004c0993324680004ac9cce2464000544e97024600004e4dc2a245c0005ece74b245400053205532450000522e4f4244c00051b536f24480005342e0324440014d83fd1243c000505644424380005594cba2434000586407124300006c1af1f242800050f9129242400063c2d2124200005887e88241c000585095f241800050900a92410000752fd47240c0005963ab824080005e2efc124040006cfa8ca24000005a26d4b23f8000a58c8b923f4000659421323f0000621803723ec0005e0d5f423e80008988fe423e00006ba487723dc0005a246d523d8000648d69123d400058f874a23d00005c5746c23c80042f7f27e23c4000469ac1523c000059f795a23bc0005cb2c2d23b800058035c823b000066f00b223ac0007566ef623a80006fb4f7523a4000624276323a000064d6fdf239c00092396ef239400085bdac92390000649d9a7238c00060b019e23880007e7b545,
  0x260400052e2e88260000049affaa25fc001302238725f4000491d37525f00004ba44ca25ec0004dc2c4225e400062db36525e000054eea7b25dc00118f21b425d40006cbaf5e25d0000508e89525cc00052bfd2525c40009e2314125c0000592b03625bc0005a9703c25b4000552d33025b00007a2735525ac0004ec436425a4000579906325a0000916cc3b259c0004ef07df25940006230e12259000058803c5258c000522c9d525840004e9094e2580000497080e257c003666cbf9257800048f043725700005352b59256c0004fc7e5f2568000534934125600005b97dc4255c00058e1f5725580005a459972550000ab89f25254c00068a030425480005ee11f725440005f37da4253c0006b636cf253800095ab4db25340006e2d1df252c00077edaf72528000548a37325240006e438b52520000607f5212518000614bfc725140012bd91f625100004df96ed250800098122612504000581de0025000006e6140124fc000756bc7e24f400055befc224f000056f4ea924ec0005e51b0b24e800120d0d9f24e00004d11e8324dc000557bb2424d80005d9da8c24d4000585d10b24cc0006d3e8aa24c800051484af24c40005b9887824c00005a7ab0c,
  0x276800038db3d0276400036c6ba3276002063bce3e275800031da2c72754000369af41274c00038613f127480003d49a2127400003cb6158273c0003ebc5e22734000434afde27300004484e73272c0004095f52272400044e805427200004c5961627180003f33df62714000428ab18271000041657d7270800048d53e1270400048bcdf626fc00044bce5c26f800043b4ed526f0000468141626ec0004c478c026e80004530f0026e00004fc2b7a26dc00048b43c326d4000521bc2e26d00005c5d6c226cc000424862626c400040e8fc426c000049fa1b426b800042a9c0f26b400046ccb5926b00004c2590426a800052bfa4e26a40004726702269c0004044f4b269800157ac65d26940003c5734b268c0004a58ec4268800043840c726840004a78355267c000402d20b26780003d93a5626700009625b61266c0004ae647226680004bc0d1d266000059af4c8265c00051b89e92658000460205e26500004a047fc264c0004561fae2648000b6a410026400004f69e8b263c0004629cb026340004d5cd042630000548e06b262c000493633b262400056ce56226200005d89e0e261c0004e7f7c326140005879999261000061300ca260c0004463567,
  0x28e80003b1f7c428e400039ef61a28dc00037ef55128d800040e691428d00004da133c28cc0003e0f3d728c400048415e828bc00038d445d28b8000589a44428b0000403d4dd28ac0003677eee28a400048e40a828a00003576f7a28980007eb962828940003979163288c000371615128880005aa244e28800003beae3f287c0003e2004b28740003b01c5e28700003ffc4c3286800044343c928600003797b06285c0008686d852854000450c5a32850000399bb8b28480003b3276f28440003612ace283c0003fa6f7728380003cbfa362830000820c932282c0004a5b12d28240003763218282000040daf1f281800036207b42814000442db5e280c00038368d0280800041ee199280000040f914227fc0003fb87dd27f80003c1a96127f0000823ff4a27ec0004d1ff8c27e40004aa4cec27e00004c2ae3b27d80003e26b3f27d40003cc1cd027cc00042e4f5e27c80003ff405827c0000512868f27bc00043ea73227b4000411db6727b0000387084c27a80003e893bd27a40003dbe946279c00039167ae279800082bcee827940003f88bbb278c0003e2a64f2788000400c5a127800003b5787d277c000410198027740003f2c48227700003b489d4,
  0x2a8800045f630f2a8000035623592a780003207cbb2a7400102880272a6c00031927e92a640003c4418c2a600003c5a6ac2a580003d0b5b92a5000077564462a4c00038764842a4400048702dc2a3c0004720c512a3800039b1f1a2a3000035ce5e92a28000beefbcb2a2400038046152a1c00039299e92a1400042890c72a100004987a732a0800037bdd1f2a0400036aa94629fc00041074fc29f40003cef3b829f0000408d6bb29e8000381675b29e00003bad3a629dc0003d0659f29d4000345323e29cc000477a10329c8000398afbe29c0002ef2195129bc0002ec1eee29b4000339a9e029ac000391bd9929a80003499b0b29a00007ffe667299c00049cb58d29940003c62859298c00037f618429880003693271298000039978ce297c0003717e63297400037f55f5296c00056e670d29680003e6d99f296000041f13b3295c00037b831329540003c6a0ff294c00072b65bb294800034eca3c29400007c489ff293c0005507b9f293400038ac6f5292c0004aa62f429280003e2d89629200003facd11291c0003e3968329140003d2431d29100003384201290800034b123829040020b815f328fc000365897b28f400033ebcc928f00003566494,
  0x2c480002b8ad192c40000297b38e2c38000276ea642c30000275ff702c2800033ce7b52c240002ca04462c1c00029c3b712c140002d1676e2c0c0002c219072c0400040e81ba2c0000031fc8062bf80002a4c8dd2bf00002af01d42be8000341b38c2be00002e494562bdc0002a118542bd40002d1491d2bcc0002957fa32bc400026eaec82bc000964190fe2bb80002cf4d5d2bb0000275c5d22ba80002a5c5432ba00002881e982b9c0002d6cd292b940003275b9d2b8c0003868b1a2b840002bc035a2b80000304a7ce2b780003dcc0dc2b700002de8cb72b68000370fa852b640003009b432b5c0003ba71592b540002feec492b4c000366a14a2b480002d8676c2b400002c4cdf32b3800030f3b692b300003caf5f92b2c000316f57a2b240002b4e1e52b1c00045c98df2b1400029d42682b1000111c99f72b080002ccfa2a2b000002c9c66c2afc000427314f2af40003f6b5942aec000359011d2ae400032ab2b92ae00003110c322ad800032af23d2ad00003212ae92acc000838ed7b2ac400030e322e2abc000360a3902ab800033b2cc52ab00004dacef32aa8000345a1712aa0000496e9eb2a9c0003a190202a94000439d6fd2a8c000437279b,
  0x2e2c000225de292e2400035ed20b2e1c000259bc652e140003a74a1a2e0c0002b665ac2e04000326c97d2dfc000257967c2df4000290fe4a2df000071c3f2c2de8000350ece12de000029a0b7a2dd80002f649522dd00002bfa20c2dc800031b44162dc00002bfd8b32db800039c26402db000063214912da8000280585e2da00002b1dc9f2d9800027b6e1b2d90000289a6652d8800033457462d80000283d6282d78000282f64c2d70000287e8d52d6c000fbc5b822d6400025d498a2d5c0002878c2b2d540002a2fba92d4c0002958de22d440002dca3582d3c000292a8002d340002795b242d2c0003111d742d240002fcd6152d20000250380b2d180003e2c5f22d100002a1782d2d08000302feaf2d000002be90c72cf80002b831b12cf0000299fbb12ce80002b32e722ce000061d3ddc2cdc000238d8022cd4000280dc0b2ccc00026057262cc4000296ffb92cbc002e380fe72cb400023476672cac00028053fd2ca8000277b3462ca000023eb7d72c980003a47bd92c9000026367902c8800027f1b582c80000275dbc72c7800028977512c74000410afe92c6c0002958e052c640002da0e8f2c5c00026074b32c540003c7c48c2c500002b34845,
  0x30400001ffb67230380001b2bfde302c0001aca7c330240001e4277c301c00050898b330140001c046a3300c0001b8123230040002eefa4a2ffc000199ce3e2ff00001e075532fe80001cf4b682fe000021f2edd2fd8000567e02a2fd00001c1acee2fc800034479692fc00001ad9cce2fb800031f028b2fac0001cdc8942fa40001d99b0a2f9c0001dd92f22f94000214e8cf2f8c0001bba34d2f8400039c1e622f7c0001a4f5f22f740001f42b1c2f6c000206ea692f6400024a8ca42f580001e6d1452f500001d0d7332f48000266fac02f4000023598782f3800033ab5ef2f3000020635882f280001dde9de2f200001f2d8c02f180001e971bb2f100005f801002f08000205d77a2f000001d9de402ef800020c78712ef00001eaee9d2ee80002156b3b2ee0002b4f07102ed400024ba3ec2ecc000203356f2ec400024c172d2ebc00036bb8992eb400023405d82eac000211b3df2ea4000239a1972e9c0002ccc3ce2e94000201b9242e8c00037cc2562e8400023509002e7c000218b64f2e7400025835de2e6c0002228c9a2e6400027c04372e5c0001ff2cbe2e5400025e3cff2e4c000f3760122e4400020fc97f2e3c0002335dd02e3400023553f2,
  0x32840002b2e0473278000db8cf103270000135a925326800019e77cf325c000149e4d23254000180a599324800014f577532400001624505323800016dbfda322c0001610fbc3224000260d240321c0001b9ba4432100001ab94a7320800015c04a632000001becaef31f4000188755631ec00016ff3e431e400018f854031dc0001c45b3031d00001675a6431c800017d0c0231c00001c2babc31b400016d50ce31ac000152b83131a400029d844c3198000171211d319000022360e2318800016edd4e318000017755c0317400017e7ddd316c0001bafbbc3164000170d2d1315c00016ffe083150000178040f3148000160d20c3140000163fc4131380095ff18ea312c00017f6ccc312400015e7db1311c00017a522a311400018518e2310800018f55f331000001db965930f800018b9f0b30f00001eb1eeb30e4000192733e30dc0001ebc6b330d400019e10e730cc0001a1dd5a30c40002c8d98330b80001bf336630b00001b3506e30a800022c2ad130a00001a3575d309800021f97e6308c0001dc650830840001eb1719307c0002a568cf30740002034133306c0001ab85a230600001fa2888305800064754e330500001a91d9330480001bebe24,
  0x3500000d4320c934f400010673b134ec00011a199134e000013bcf0834d400010a97a934cc0001435a0634c000011199c234b8000229e0cc34ac00012fcc0d34a000011779c43498000123d99c348c00011f5a273484000116de9034780005e15ef8347000011cc5463464000157f130345c00012f1b923450000123bda9344400023e5c16343c0001240806343000026f43893428000151b2f2341c0001544ed83414000187b5aa3408000158ff2534000001af48f433f400019293f233ec000145bdf633e0000148c76c33d800011efa5733cc000570e45e33c400011ee86c33b800012d153e33b0000238ff5033a400013e4214339c00015e80b83390000136bc6a3388000189c2cf337c000162abcb337400014d03f7336c00019acea03360000149c58933580001ddda09334c00014cb9ec33440001508a27333800013577433330000130b188332400029cb4bd331c00013dc4da331400012ca37c3308000494193e3300000150796132f4000152f37d32ec000149a3e032e40001c299b732d800013477cf32d0000137914732c4000283b40d32bc000141d3be32b4000147ef7132a8000133bb5232a0000183377132940001530b40328c000131897b,
  0x37bc0000c6cacc37b40000e9eef837a80000e488d3379c0000dc51e037900000ce2bd237840000e7bdf637780000d49b43376c0000c8a1ff37640000dc4e58375800011ebb52374c0000c5af9937400000f447223734000138ee9b37280000c8507b372000013383bb37140000db6a2637080000c6353636fc00013806aa36f00000d0a4df36e400013af5d636dc0000f48ede36d00000f8f1d736c40000ec31ed36b80000d32c5336b00005dd95ed36a40000c2153136980000dd8232368c0000e6763b368000011c02bf36780000f27ff5366c0001474b613660000166138d365400011f03dc364c000104667a36400000f7096536340000f742b236280000f5c53d36200004a0a30136140000e688de3608000174c8af36000000fe96fd35f400010bd76e35e8000129b9f335e000011cd31b35d400015a787235c8000131daaf35bc000145c00035b4000130161235a8000276e1de359c000125fdb03594000119522b358800014049d5357c00016a98d63574000229fb5035680001576ea6355c000116cd08355400010ea49a354800012c2b3c35400001370bca3534000164fc4e352800012ae0a83520000126f47a351400011e1c21350800016361f1,
  0x3ac80000f59f953abc0000dfb3743ab00000956d8e3aa40000b2859e3a980000a7a87e3a880000a5c51d3a7c0000e72d293a700000af5cb23a640000a2a4093a580000b216c43a48000109c6353a3c00009664ff3a300000f800f03a240001a955053a18000090f9933a0c00009c6f4d3a0000009cce3e39f00000f5caa939e40001b2946039d80000a9369639cc0000abae4439c000009b594139b40000b781d739a80000f2680a399c0000a39d6b39900000a1b12239840000b8181d39780000a31b83396c00020044c7395c0000a47d0a39500000a1e01939440000ca072039380000f0ed73392c000099ff8739200000a44e9d39140000b4626e39080001a9909d38fc0000b43df938f00000b532f338e40000cfe5c738d80000a4add038cc0000c8ff2338c00000c21c2838b40000c6c90a38a80000ba8984389c0000c6c9f238900000c382af38840000b6a85038780000b9cef9386c0000c6ff7038600000f9bee838540000ba04b138480000b1c47e3840002901b45638340000a0168b38280000ac97df381c0000f9f94f38100000b00e333804000110f8bf37f80000daf80337ec0000bf54e237e00000c4e41437d40000e70d2c37c80000c93c99,
  0x3e3000006b94083e200000ad2fd83e10000067862c3e0400006f926f3df400007956363de8000080e7ba3dd800008327cd3dcc000070387d3dbc00006ad9cf3db0000067b1303da000006a44633d94000067f2413d84000bb6e1e33d740000647dfa3d68000064e8773d5800006337b23d4c0000764d6c3d400003d54b083d30000068be3d3d2400006b31c23d14000074fa133d0800007090e93cf80000713ab53cec00007562eb3cdc00007b3e1f3cd000008e32103cc000006f8f963cb40000951f673ca8000078f7133c98000073e3c83c8c0000f0dce43c7c000083bfd63c700000d546a13c640000812f2d3c5400008170953c4800011602253c3800008082cd3c2c00009c7d043c200000b5ad6f3c1000009836983c040000a4e68c3bf800008c40333be800018f27773bdc00008fecb53bd000008e36873bc000009abcc93bb400008e09de3ba80001ddf3f33b98000095a0423b8c0000dadb453b800000a4ba8b3b740000a0a6913b640000b956323b5800008a6b6d3b4c0000b8ba4b3b3c0000a50a413b300000a65eab3b240000a4ed043b18000094c0523b08000404399c3afc0000969f6a3af000008c49873ae40000bae9983ad800008b7f4b,
  0x420000003f70c841f0000044261241e0000042776d41d000003fa78141c000003ba0a741b0000039861741a0000e8689c14190000043f859418000003a5ee4417000003eed0c41600000426e2241500000467af34140000043927d413000004c9da8412000004d482d411000004d3c524100000054737040f0000046835240e000004a5fe440d0000057055440c0000055790640b0000047922940a0000060745140940000b180254084000055762f40740000521506406400005f594540540000935226404400004f4edc4034000071b1564028000061b1f6401800006c3b744008000053ff7b3ff8000073d9a13fe8000070becf3fdc000053eb823fcc0000602dac3fbc00005aaaa83fac000148bded3fa0000052e50a3f90000068914e3f800000ca2d783f7000005312d13f6400006034563f54000074e4193f44000076a0503f3400006183163f2800007dca323f1800006f129a3f08000068023f3efc0000a674153eec00005ea4d23edc00005fbfbc3ed0000077e2da3ec000016755e23eb000005dbdef3ea4000084e8453e9400005cbc4c3e8400006247413e78000081dd9b3e68000086c5b83e5800007479533e4c00006b478a3e3c0000819f92,
  0x4650000070c691463c00002a46db46280000523576461800002a4f674604000030fa2745f4000030fc2545e0000030037545d00000329fea45bc00003170b745ac00002cd694459800002c93334588000028b63c4574000120255f456400006f5529455000003083c5454000002a50b9452c00002cf5c1451c000034dd4a45080000313a0444f800002e36a144e8000120fa1b44d40000361f1444c400002fa01f44b00000440c7844a00000494feb4490000031e4e9447c000037fef8446c0000416084445c00003873b4444800002ebefc443800007fa4d54428000030cd0e441400003f95974404000034d97c43f400003cd08843e000004f780243d0000035265f43c0000039726543b00000358f75439c0000391a7b438c0001459166437c00003137d6436c000035fda9435800003b495a434800007ae03d433800004e3c1f43280000346a1e4318000040246f430400003a2f4842f40000552e6f42e400003b2c7242d4000039211542c400004e6b0e42b40000419d8342a000003cefbb42900000457190428000004680cf4270000037b68942600000577e1d4250000041f4ae424000005135204230000047622b422000003e3c4f4210000047b5dc,
  0x4b38000019bbef4b2400001d9a764b0c000017da5f4af800002bf4d64ae400001ce98e4ad0000014cf6a4abc0000184e0a4aa400002c00404a9000002503264a7c00001ca0ec4a68000015ae574a540000183a1e4a400000189ba64a2c00001e07b04a1400001f57614a000000196ce749ec00001ec1b749d80000188e6749c4000039c7d249b000001b0ec3499c00001b5de4498800001af5c9497400001b0282496000001a7e79494c00001b32ac493800001a3003492400001d469b491000001b009448fc00001adcb648e80003485e7048d4000017b0c848c000001bf15148ac000020b3c3489800001b3a4f4888000061e513487400001b4214486000002507b8484c00001cf4b14838000021b41e48240000239907481000001d6c7c4800000021079247ec000024bc5f47d800001f656847c4000026e70e47b000001f81ba47a00000229367478c000068675447780000237c394764000028bbe547540000259ae64740000023c92e472c000045e101471c000023aef64708000027d35846f4000036a4c846e40000287a4246d000002f388746bc00002b3a5046ac0000715fce4698000027f0d6468400002a6741467400002b30dd466000002877e7,
  0x50e000000b025e50c400000d5a4a50ac00000e286f509400000d5a7b507c00000c2c4e50640000112e7e504c00000d07e6503400000bc9a0501c00000f1fc350040000100d4c4ff000000abdf04fd800001830eb4fc000000ecbf04fa800000c96624f90000010bba64f7800001025214f6000000c81734f4800000d07ca4f3000002158a84f1c00000d54584f0400000d7a174eec0000133d654ed400000e80874ec00000f3e45b4ea800000e1b734e9000001462c04e7800000ebf284e640000100d764e4c0000123b194e3400000fdd4c4e2000000fcda44e0800000fe8564df000001290174ddc00001184074dc400000f48f54dac00005441694d98000012c1d94d80000010f9134d6c00001025d74d5400001847254d3c000012a0b74d28000015e0b34d10000012e42a4cfc00001528c64ce4000026abd64cd0000013aac74cb800001b3c784ca400001635404c9000002ec2eb4c7800001497e34c640000177a5f4c4c000014c6da4c380000136eae4c2000002a68c84c0c000012fcde4bf800005839094be00000132dd24bcc000013f0194bb800002437294ba00000147abc4b8c00001814cf4b78000017448c4b6000001b59de4b4c00001dd7a8,
  0x5770000017b6cd575400000556975738000004fce0571c00000c5bbf5700000004ea6756e40000073cb956c80000068b4c56ac00000813e85690000006b8975674000006cd305658000005dfab563c000007ea36562000000c0d075604000005d65255e8000019b9e255cc000006133055b40000068aec559800000bf264557c000006a2a05560000008bfe0554400000703c2552c000009463255100000079d1354f40000077d9354dc0000089f5f54c0000006bf8b54a400000cf6ea548c000006e2d65470000006ba15545400001af85b543c0000070ab75420000007b30a5408000008d3a853ec0000078db553d00000073c7f53b8000007e918539c000009162553840000481f29536800000740d353500000094b8b53380000097f16531c00000840ea53040000083a1152e800000906e552d000000ac93c52b8000008fab7529c00000a6d0f528400000f0bdb526c00000a0b7e525000000ac96a523800000b3a90522000000a067452080000e7d1da51ec00000925ac51d400000aef1751bc00000a1afd51a400000c6718518800000c936c517000000a1fcd515800000ab3d2514000000b3645512800002363dd511000000c399650f800000a99aa,
  0x5f2c0000021f4f5f0800000266d75ee8000001e9ef5ec800000229385ea40000020f655e8400000226f05e64000003a4005e40000001f1f95e20000007da6b5e0000000254dd5de00000022dd15dc00000054e835d9c00000231035d7c000002b1505d5c000002bfde5d3c0000035f4c5d1c000002926c5cfc000002f5be5cdc000002a4085cbc000002ec3d5c9c000009a2395c7c00000289565c5c000002b9325c3c000003b99f5c1c0000036ed05bfc0000033ce85be000000529335bc0000002a4a45ba00000045c105b8000000350215b6000000380bc5b4400000321815b240000037d345b04000003d5a95ae40000031d1d5ac8000008a46f5aa800000303425a8c0000038b0f5a6c0000033f305a4c00000364a25a300000040fde5a10000003dde759f40000033dbf59d4000008f38359b8000003a64859980000037738597c000043a1fd595c00000363a85940000003706459240000051bc25904000004456758e80000043f7658c8000004b15258ac0000045782589000000484215874000004d4285854000004d6b458380000044d97581c00000519da58000000056df957e4000004635557c4000006b65057a80000067644578c000004c8d3,
  0x6864000000ae76683c0000008e0d6814000000d4df67ec000000dc0767c4000000a5b5679c0000011f936774000000c23f674c000000c7696724000001291e66fc000000e44b66d8000000ca9766b000000126dc6688000000da426660000000ab6e663c0000025a856614000000e49965ec000000bfb065c8000001056c65a0000000d25d6578000000eeca6554000000d9f6652c000000d3ab6508000002bb5c64e0000005d04164bc000000f5f16494000000e28e64700000011623644c000000f03e6424000000f55a640000000144da63dc000001064863b80000015c17639000000110ae636c00000113926348000001ffc663240000013d02630000000134d362dc0000015ef662b80000014753629400000129c1627000000bde5d624c0000018ec5622800000124d362040000014cc961e0000001839561bc00000149cc6198000001e4ef6174000001df8e61500000015588613000000191a1610c000001b27c60e800000165b960c400000191f760a400000205de6080000001afb1605c0000019e4b603c0000026ad160180000019ff25ff8000001ee975fd4000001d0865fb40000139f915f9000000328795f70000001ae785f4c000001e3a4,
  0x739c0000001f41736800000020f3733800000041f87308000000255472d8000000de1b72a400000024347274000000318f724400000024bf721400000036f071e4000000302371b4000000277471840000002cf171540000002f887124000000312d70f40000002c8270c40000004bad709400000037c470680000019b4c7038000000320570080000004ff96fdc00000054826fac0000003a656f7c0000003a616f500000004a446f2000000046666ef400000047416ec8000000413a6e9800000047b46e6c000000cb7c6e4000000043366e100000004f346de400000052ab6db8000000537e6d8c00000059376d6000000126f96d3000000049b86d040000006e966cd80000004e776cac000000805f6c8000000056a36c5400000063e36c2c00000079e26c000000006aff6bd400000071ac6ba800000063756b7c00000063776b5400000086f66b280000005c9e6afc0000006b346ad4000000da606aa8000000669c6a8000000065ea6a5400000079056a2c00000065876a00000005751769d8000000706269ac0000007329698400000076a2695c000001e4bc69300000007cc369080000008ed068e0000000a00e68b800000097a1688c00000097f9,
  0x8184000000054f814400000005778108000000249880c8000000055b808c00000005f780500000000858801400000006357fd400000007047f98000000081c7f5c0000000f337f2000000007d57ee400000012157ea800000007dc7e6c00000008837e300000000a1e7df8000000096e7dbc00000011527d800000000bb67d480000000e977d0c00000009e87cd40000000c957c980000000a907c600000000b997c240000000b557bec00000009c57bb40000000c3a7b7c000000138f7b440000000aa87b0c000000292a7ad00000000b367a980000000bf87a6400000072a27a2c0000000cd279f40000000d7d79bc000000113779840000000ffd7950000000114f791800000011ab78e0000000129d78ac000000130278740000001c60784000000015e078080000001b5e77d4000000186f77a000000016f8776800000016ea77340000001e877700000000149976cc00000034f97698000000174476640000001b18763000000016e975fc0000007f6e75c800000018fe759400000017e775600000003f9d75300000001a8974fc0000001ccb74c800000020bf74940000001ca974640000002ad9743000000026f7740000000022be73cc0000003626,
  0x933c00000001a192e8000000006f92980000000085924c00000000aa91fc000000007f91ac00000002c5915c000000009e9110000000013790c0000000009a907400000000de902400000000c78fd800000000df8f8c00000000e58f4000000001038ef400000001918ea800000001128e5c000000011e8e1000000001938dc800000001478d7c00000001168d3000000001448ce800000001068ca000000001bd8c5400000003688c0c000000012d8bc4000000013a8b7c000000014f8b34000000014c8aec000000017b8aa400000009ac8a5c000000017e8a1400000001d189d00000000278898800000001998940000000020c88fc000000021688b8000000024188700000000249882c00000002f587e8000000026487a4000000031e87600000000235871c0000000a5a86d800000004d286940000000320865000000002b5860c000000052a85cc0000000428858800000002f5854400000003438504000000046384c400000003aa8480000000039c8440000000043e8400000000062883c0000000042083800000000446834000000007758300000000122082c000000003e382800000000534824000000004a6820000000004f581c400000004a9,
  0xaa8c0000000004aa200000000005a9b80000000005a94c0000000006a8e00000000005a8780000000013a810000000000aa7a40000000005a73c0000000006a6d4000000000ea670000000000aa6080000000009a5a0000000000aa53c000000000ca4d8000000000aa474000000000ba4100000000022a3ac000000000ba348000000000ca2e4000000000fa280000000000ca2200000000047a1c0000000000fa15c0000000010a0fc0000000014a09c0000000014a03c00000000169fe0000000001c9f8000000000229f2000000000179ec400000000299e64000000001c9e08000000001c9dac00000000199d50000000004b9cf4000000002a9c98000000001f9c4000000000209be400000000259b8800000000299b3000000000c59ad800000000269a7c00000000369a24000000002999cc0000000034997400000000379920000000004698c8000000003698700000000047981c000000004b97c400000000e09770000000004d971c000000007196c400000000449670000000007b961c000000006095c8000000006295780000000055952400000000a394d0000000008a9480000000005e942c000000007c93dc000000006b938c000000007d,
  0xbc440000000001b9380000000001b6480000000001b5540000000001b4d80000000001b4600000000002b3e80000000001b3700000000002b2f80000000004b2800000000001b20c0000000001b1940000000001b1200000000001b0ac0000000002b0380000000003afc80000000002af540000000003aee00000000002ae700000000002ae000000000006ad900000000003ad200000000003acb00000000003ac440000000004abd40000000010ab680000000004aaf80000000003])

def y6 : ℕ := unpack 12 (concatWords [
  0x035000003742e5034c000036201d0348000031718f034400002d2365034000002bbb35033c000029a7d10338000025ba080334000025542b03300000257b63032c00002481370328000026bfa40324000025abd903200000211a25031c00001fde1e0318000022e5730314000023f4ef031000001f6a48030c00001bd1010308000017666c0304000013bada0300000012c46002fc000011069c02f800000f8c6002f400000eadcc02f000000da44102ec00000c8a2402e800000ca84902e400000c483502e000000d456902dc00000bdf1402d800000adc9702d400000b993d02d000000c055202cc00000a3a3702c8000008c42002c4000006fb3f02c0000006459e02bc000005c22202b8000005145202b4000004ce7402b0000004477202ac000004312702a8000004214e02a400000464af02a0000003cbf6029c000003a2b002980000040b71029400000370530290000002e263028c0000023cb1028800000205230284000001c2c5028000000199b7027c0000016e01027800000162e102740000015ba9027000000161a9026c0000012e2c02680000014b400264000001283a0260000000eccc025c000000b4ad0258000000a0970000000c4d59b2,
  0x045000033c292e044c000360d3da0448000314c95004440002d4b6de04400002dae7dd043c0002ac76f10438000258949204340002335ce204300001fcb1bd042c0001c8bf7204280001c3313d04240001bf0df104200001ab3f97041c0001944c07041800017c03fd041400016e7d780410000168e5f4040c00015f373104080001526bd5040400013be389040000012f5fd603fc000133734d03f800012b7cac03f400013bde4e03f000012dd9f703ec000127434b03e8000151e13d03e4000137be8203e000011d453f03dc00010f361b03d8000108c02603d40001196f9403d00001223d6103cc00013ad51b03c800010f074d03c400010199ec03c00000f9863703bc0000d20e4603b80000c06a9803b40000a9e39c03b00000a0dd7203ac00009c793a03a800009449d103a4000088eaef03a0000082528d039c00007e6da80398000078916b039400007339e9039000006ba1ab038c00006b2476038800006df43c038400006ad3dc038000006a7dd7037c000073d32003780000682baa037400005f3211037000005df89b036c00006454ae036800006a30a30364000061f999036000005a1621035c00005154610358000046800d035400003c936f,
  0x05500008c63ab6054c00087f87bc05480008ace16d05440008d18c170540000895b02c053c000870b5a10538000903c2850534000917d8510530000868b63b052c00085edcaf052800088e3497052400097750bf05200009a86954051c00093e0bdc05180008b6a5af051400081eef3605100007dae6fa050c0007d742ed05080007a13fee05040007dfd5da05000007ec399f04fc000866b33f04f80008a2876504f40008bf013204f0000964fae804ec00082d70d204e800074b9ee904e40007c3586504e000077c7e9904dc0006ffe73504d80006456fc304d4000621370204d00005a3a90404cc0005334a4704c80004dc22a004c40004d9cee104c00004af4ee204bc0004bc406304b800047f4db304b4000454ac7a04b00004368e0004ac0003e721ac04a80003e3de3304a40003dfc93104a00003c43888049c0003ae50cc049800039862b6049400036c70270490000339ba37048c00033e7b8d0488000344dbf8048400033beacc048000036a3443047c00034b6559047800032addb404740003469e2304700003a920e5046c000378b64b04680003414b6404640002ec87730460000305a958045c0002d9423804580002ec2be50454000314bf1f,
  0x0650001536f3c8064c00157d8eb0064800167efee60644001582381106400015dbdfbe063c0014a6b9740638001682acaa0634001712c6f106300016b9993d062c00155a51a806280014d3edbe062400159276b506200015f54aa9061c00164ec39d06180017d8ba9a06140018ac391106100017382618060c00181fd66e060800157e5d4e060400152ba7d10600001414c26705fc001421f34b05f80013b67b9705f400138630b505f000145f552005ec00136a11cf05e800140080ad05e4001546ecc805e00015b6d62005dc00174a4d7905d80015216af005d40017f29fb205d00017432d3005cc0014b8044105c80013a329b605c40013f3edcf05c000137275cb05bc001395c85d05b80013c9f1fd05b4001100450205b000103cd52305ac001020119305a8000fa378f905a4000e5f9cc405a0000df50ced059c000cda13dd0598000c62fef40594000c23ff9f0590000c90c744058c000c666db60588000c0779b30584000bdfdb430580000b867edb057c000b1c464c0578000afcfe650574000a31ab2a0570000a43db04056c000a1bfa550568000a22bc1b05640009ffc0a805600009bb56c0055c0009928a56055800095b91f0055400092ecff0,
  0x075000327402ae074c002e4ffb4c0748002e9f8e7d0744002dfeb16d074000314727f4073c002ddc480307380030243a3107340030c8af71073000309c6cc0072c0033743a4a07280034ee5aaa0724003757456207200034ffb37e071c003394e22b0718003aafdfd307140038c4d0b307100037847e27070c0032d0d80c07080032be543a0704002bfed8240700002eaf44e506fc002f80716406f800300088b306f400306c65d406f0002eaa0e6506ec002decc5e806e8002a299f0706e400283f75dd06e00026f2e4c206dc0027b93bde06d80026e80d5a06d400236edf2006d000227e036e06cc0021cae51406c80021699ded06c4001f47ba9a06c0001f07c59c06bc001ed795c406b8001d3e049b06b4001f4aeb9606b0001d702ac606ac001e59ea1706a8001ec792a106a4001d3590f606a0001c52cd3d069c001c6905ba0698001b9811760694001afb07c70690001b665c3b068c0018f99732068800197cd3960684001976f3ba06800018de340b067c00198b9473067800198c71d306740017d99d3206700018bf9ae4066c0017a6f85c0668001879adc3066400176569e806600016f0c8fb065c0016dfded2065800161cc24106540014ff4041,
  0x085000426ce9e8084c00432ab46b0848003bb8f2c40844003ffb04d10840003ef27141083c003e5400760838003ba01f3a0834003fb1835308300037a2ab8c082c003aabd11308280039b9cd110824003ad8935c08200038e220fe081c003b9179ac081800394a0b11081400372d9b1e0810003a87d2b6080c003b2fa63308080034d2c88c0804003ac9d1b40800003806fa5807fc0036d9211807f800371b3e2207f400369d0e2107f000354b79ba07ec00354fed9e07e8003512501507e40032db5d9907e00036f2637e07dc002f9bd5ac07d8003091a98d07d400330d032307d000339949a707cc002e2eaef307c80032b3003307c40034739d4407c000330cde5507bc0031c5ca6307b800319a86be07b40030dcaaf907b00031f713ab07ac00350e694d07a800377c18ce07a400346c401e07a00033bcb499079c003440f6b207980031e8a9050794002fde1b3a07900032760eaf078c0032421de4078800331dd1a90784003514de130780003722a8a7077c00382e2fb20778003b748a31077400390c15cb07700035ee5989076c00392e6f2e07680034ad728a07640034e88e5207600032d2b1b5075c0030e2b73f0758002ca9792c0754002f4028b8,
  0x0950006b66064d094c00632805c909480069dcb0b609440063938681094000679d26e4093c0064a5dc160938006e27a4fb0934006f13208409300074ac36df092c006531cbc309280078099f6109240076c22dc40920007438db5c091c00731ff5f50918006ed109ed09140072f655390910007a074073090c007e71494a09080078d344960904007d1333d1090000803dbd5108fc006e0a5fe908f8006557253408f4006ca3dbbf08f000698a837a08ec006a4160e808e80061e4b4ed08e4006c029a8808e0006a84731308dc006430a24b08d8006d2e27cb08d40066a5023808d0006860964708cc006adff67708c8006127716908c4006257963108c00062e517c408bc005500b87708b8005767ed7d08b400576fd31108b00058728e9e08ac00546b4b4208a8005bdb79c908a4004ed660a808a000513b4403089c004b83c7590898004fda3821089400485c3e3c0890004c84ff99088c004b40297a088800427b485208840045e363ce0880004680a0b3087c00446bdd29087800440480840874004338bfe208700043ac6bcf086c004583976d08680046b7b03208640044dbeae508600040a8ac85085c004333d639085800436997db085400415ddfc5,
  0x0a5000635d05d80a4c00628887da0a48006e4a25f30a44006172e0420a400065bc9b630a3c0060ebf6c30a38006c1731a10a3400649397870a300066ed47a90a2c006d2efe2d0a28006676f3450a24006db9f3a50a20006204c20e0a1c006a1016450a18006025bffa0a1400693ced6e0a10006016d0510a0c006c64e51a0a0800713676df0a040064987b1e0a000074ad622c09fc007272074109f8006e29edc909f4007367d8d209f00064bc25fc09ec006bd9587f09e8006b3b0a9f09e4006635dfca09e00064a9ce5f09dc0069c0dfca09d80073f111ed09d4006390584509d00067fdda9509cc00666b904509c80067c3884809c4007374082109c0006dc84fd609bc0072cf126909b8007bc950fc09b40071d453c909b00077b0ce2009ac008509d04e09a80070e2b68e09a40077ef1e5509a000775ce224099c00726a0dae09980078ff8bf00994007a2761f209900066e433fe098c00706cfb8d0988006f642c320984006a74dfcb09800069427074097c0066c8378f09780062e1ddd00974006441fa35097000653e161d096c006657197f0968006541d1f9096400645743930960006f22961a095c005da9fb590958006167979c0954006242128e,
  0x0b50008d8b11670b4c00797608c20b4800881231d30b4400893fcff70b40008a52602d0b3c0077ad19120b38008fa642790b34007903cea00b300081675aac0b2c0081ae88ae0b280083d9df850b2400843ca4610b20007761a5670b1c008080bc310b1800821b0ac20b14007a0725d30b100074d04a520b0c007ecf78b00b080078c198970b04007e0335630b000077aaef360afc00782f05160af8007591ba810af400738c55440af00085d5f32b0aec006a71f3a30ae800726effd60ae40074ab8a200ae00073373d650adc00752148fa0ad8006f9c2b740ad40074f6f9f70ad0006e995d020acc007ca941060ac80071dd43360ac4006ef5a8e50ac000702d9c120abc007a3a92200ab8006e358b730ab4006d3dc7ff0ab0007a6311690aac006f69baa00aa800751732040aa4006c9022ef0aa00078b774210a9c006a165a310a980072dd4baa0a9400766ba9ff0a900065d743170a8c006e5cf5390a8800741452250a84006738c4cc0a80006a37144e0a7c0073b49ae40a7800732c644e0a740064ad78f10a7000728da8720a6c00676359dc0a68006d655a0c0a6400667474260a60006a20028a0a5c00688db5340a580065e8fc940a54006610ea39,
  0x0c5000b321cf3f0c4c00d200588f0c4800b7b6e90a0c4400b8e65e980c4000d81a94d80c3c00bc0b0bd50c3800b6c294f60c3400c29b4fc80c3000aecd21750c2c00d71045430c2800bb5022910c2400c05c0da90c2000b8cfc61a0c1c00df0b12540c1800b803ccdf0c1400cc3a89b60c1000b61d334f0c0c00b778f36d0c0800cac464f00c0400c65c7fc20c0000d8994b670bfc00b5d42ce90bf800bc66c6040bf4009facc6270bf000b07bd5460bec00a352523a0be800ae84fcbd0be400afa6b4fd0be00099a7c4ca0bdc00a8c1afbf0bd8009ae90ccc0bd400b10018750bd000a9d318fd0bcc00aac5bceb0bc80096f0e4c00bc400a5416c050bc000acc059a00bbc009d478aa30bb800a2f79d6a0bb4007b0b15eb0bb00097a217dc0bac0095febf930ba80091d82fdb0ba40098c8fd4e0ba0008e34e6980b9c00974925130b98008980be070b94009162f8bf0b900085779e490b8c008b09b16f0b880085e343730b84008224f2f40b8000816933dd0b7c009b8ef1ac0b780077a47e6a0b74007fd3e3b00b7000825e71190b6c007d3b1e150b68008e4c63a20b64007dced2d00b6000820415e80b5c008c0d1a880b580085030d1d0b54007c9724e2,
  0x0d5000ca4259e60d4c00ad8061960d4800a75ed6e20d4400ad930f0a0d4000b662b0c80d3c00af87e9c40d3800ad710cbd0d3400afc4b17a0d3000cc32d0b50d2c00ae86fa210d2800ac3133a00d2400a33954210d2000dca6b9330d1c0099d9bc0b0d1800a9e7a2cc0d1400a4b29bf20d1000cca17b7e0d0c00a6d7659c0d0800ad1f7a980d0400c50389220d0000a6cc000c0cfc00b31126130cf800c636e31a0cf400a7471f2c0cf000c330e4430cec00b6a163110ce800a5c03a360ce400be3a26910ce000ac8134370cdc00caa089b90cd800ad728c1e0cd400ca17f0470cd000d18001320ccc00b7b03d910cc800d94127160cc400ae6426c60cc000d58b94940cbc00d12112210cb800baf41e190cb400d8cb33480cb000e3c0b4670cac00c9d6bb660ca800e06b2c940ca400d4d010410ca000b2723b600c9c00df400d6a0c9800ca89eee30c9400d51b76a70c9000dc5d80110c8c00b72df76e0c8800ec98c9840c8400dc63b0030c8000d05830ab0c7c010a9481750c7800e2574f6b0c7400ecf0fee20c7000f2b394200c6c00e7f90f840c6800dabba3850c6400d1648e9e0c6000d2d079110c5c00ba8eefe40c5800bf3bf6a50c5400c8670448,
  0x0e5000b14a8bc00e4c00b094a7a00e4800ae7f488f0e4400cd67cf840e4000a57cf5900e3c00abb789050e3800c96ff6630e34009d6310f70e3000a289bca10e2c00c4cf42e80e28009dbe82310e24009d8d39720e2000b9c9e74e0e1c00a41176d70e1800bda05b760e14009ebcf7660e1000cf0edf540e0c0090f1a72d0e08009ec8b7ec0e0400be7a55e40e0000a22575910dfc00c63ae2460df8009aed2e030df400c7bd7cd90df00099cf6dc80dec00c95ede260de800c6c171390de400ae49227c0de000c96834510ddc00ac2815860dd800dba188960dd400d54cce8b0dd000ac7e3c1c0dcc00d486707b0dc800d5dcb6ab0dc400b78efe7a0dc000ea6dd8da0dbc00e969d4650db800bd1ea4790db400d6191b0f0db000d095976e0dac00da4c79a70da800a36728d20da400cdcac32a0da000cfd2dd140d9c00cfdc594c0d9800b539b6370d9400d19e1a660d9000ce93c8c50d8c00d421b3fb0d8800d65ec9790d8400c5b64bc70d8000bccb71510d7c00c27cc54b0d7800c26605420d7400a2f696ab0d7000c45bc6590d6c00b4d2efcd0d6800b85de18d0d6400b8fb0c260d6000b373927a0d5c00b1f7bfd80d5800b2c4a6650d5400a96d8cd2,
  0x0f5000b15c94260f4c009f1e15b10f4800b105b1350f44008f87bba70f4000b64857240f3c00a81873670f38008b700ba40f3400acb671620f3000b82c07b80f2c0086c4b2580f2800adc4b1220f2400ae3aa3bc0f200083b354580f1c00ab17c1be0f18009fbc8c870f1400871385920f1000b2e8c2590f0c00aa79bd8c0f08009e7ff3b00f04008718e4130f0000a9e995810efc00a1ffc0140ef800a7f50da80ef4009e30e7b20ef000842fd2b40eec009d0195dd0ee800b7adf9920ee4009c3d15da0ee000a7c586a50edc00a2b6ad8a0ed800abcadd360ed4007e2f9a670ed000add2f1a20ecc00a44aebe80ec800b4b32fba0ec400a41419c40ec000a51aeb980ebc00b1c0827d0eb800a74a3b900eb400a95131440eb000a84b21c10eac00ab463a860ea800a33c4f370ea4009e547bb80ea0009fc593d80e9c00a98317d00e98009df013950e9400a5d27bbb0e90009c18c9660e8c00ab87c9840e8800a3311ca00e8400bc11f95a0e8000ad534e0f0e7c00a434d2e00e7800aa85c07f0e7400ae0d88c40e7000aa01a3e30e6c00ac990a790e6800d3c485ae0e6400b814eb060e6000b11f16db0e5c00abd8b2fd0e5800ad2c4ec30e5400d2d13d64,
  0x105000a8186754104c00a91f12ba104800a79fec95104400a7c12195104000ac39f188103c00a53385391038009c879abb103400a8b54054103000a947e21a102c00ac89ef1f102800a67369a5102400c1c14ee6102000a842e66b101c00a70b44cd1018009d1c1a22101400a9a4082c101000a346e49a100c00c6ebc332100800a43f9e74100400b09ed2d31000009756e8000ffc00a61b4a650ff800d054790a0ff400973ce7d30ff000a4cd18760fec009a8896dc0fe800cf4ec3f00fe400960dbb790fe000aba862320fdc00968ffb620fd800cd2fc5b00fd400a63812090fd000a1ab302b0fcc00c524fa850fc800949686ef0fc400a1674e700fc000c334a0ed0fbc00926f0ab80fb800aa3ac6140fb400c0f1007e0fb000a3333f7e0fac009ea3894e0fa800bda9a9c70fa40097d595550fa000bffacc710f9c009d3b5db20f9800908ac7830f9400bfd4a5e00f900090fd52c00f8c00b6e5c6ff0f8800a539df1c0f8400b73242100f8000987680260f7c00b645b8960f7800939bcb6a0f7400b77ce0780f70009b879bb80f6c00ba65ff1f0f68008f2bd10f0f6400c26a582f0f60009075cf0b0f5c00ba6b7c0b0f5800957cc99c0f5400ba09ed6f,
  0x115000c663b97c114c008836283a114800cbc70dfc1144009bb43480114000c53479d7113c00c4b66c26113800980cf48a113400c512fe5d113000af8bfb4e112c00cfc51a15112800c40a3222112400c56a5a6f11200087043ad6111c00c6d9492b111800ccd6009e11140088c3fe76111000caaea65f110c00da8967f811080088429219110400cba81032110000b2f24b0910fc00c5003cb010f800b98f60c510f400aded2ecf10f000c2eb1bb310ec00b436f8f910e8009b53cd9310e400b7ecf58c10e000c50e6cf410dc00b3d71eda10d800823bf12b10d400d5ebcf1010d000afe800c310cc00c233298a10c800b4b3135510c4008185d40c10c000c8814a5010bc00aedbb01810b800aab1809610b400cb67317110b000afaf030510ac00b03a4c0e10a8008288fe3210a400bec8c71510a000ae835899109c00af52304a109800b043c135109400bf407c8f109000ad904a9c108c00a9de7386108800b0bb044f108400aa63768e108000a9d7db00107c00aa7871ed107800a840f2ba107400a78869ba107000a540126c106c00a2e6200f106800e69f4c731064008d96ba38106000a22132b7105c00a51abefa105800a68e3159105400a72080b5,
  0x125000c4f55f3f124c00f8d00781124800c2de16f4124400b9c1b0b0124000bdd71200123c00a451c3dc1238010ee85bc8123400a135ccaa123000b921e5ea122c00b95db30e122800e428dac3122400abfb6d44122000b9e55403121c00e93e1fa4121800b7e91007121400a0951e81121000c211b1d7120c00e753b2e6120800a77e3d36120400a0ff1772120000e38cbcfe11fc00c5147dad11f800a4b351e511f400e45cdcf511f0009e1fe46811ec00bc389da111e800d9faf50811e400b0b9692311e000963a88fd11dc00dcc109ca11d8009a886e2b11d400e1d3b59c11d0009ade814511cc009e58d13911c800dc6964db11c40097ea97ea11c000d4373c5911bc00997fc62a11b800981459de11b400d222491f11b00098053a5511ac00bfc7672911a800ac1f627411a400cff259b411a0009711512e119c00c034f9c71198009778c7b1119400ca78a951119000931dc75c118c009899ed11118800d747df331184009b25ef04118000c0ddce7c117c00c87df34111780096cc0e97117400c3a85418117000a0060f6e116c00c89179841168009da777ea116400c8e4df3511600097adf5ef115c00e4375fd311580098a8a848115400ca2ac84b,
  0x135000a7f50226134c01298c66a5134800e3efbb1a13440103e93cf5134000fb8ee4ed133c00f6e604c41338010c6b76db13340114821d7e133001061dd03a132c00fc168601132800f12b84a013240110eb053d1320007febe179131c00f2bf7855131800f6b9b122131400fb8f448e131000fffdf5d1130c00d8a3e4a813080118720331130401057a4136130000f2f851ef12fc010f87264612f800f991f28c12f40118a8735212f000e34c726012ec0114e5e68a12e800de14cc6e12e400fea0c3ea12e000f5ae396f12dc00f27da14d12d800e117579112d400e0a0ef4712d000cc65f1be12cc00e379cd3b12c800ccf251ee12c400c8ed9a6d12c0015056155112bc00ba8d987012b800c5568e0612b400c6f740f512b000e74df4c012ac00d292501112a800c4dc383712a400c693c20d12a000e142b093129c00d3c81b7e129800c5ce0987129400c721121e1290011e2461d8128c00c6f11a9f128800d8f3e4be128400cac10a4d128000ce537085127c00d8bfd9d0127800cf3f76181274011ad614af127000c3cb02cc126c00b5a049e6126800c778e9ed126400d3b916c71260010fbd034f125c00d43b4f63125800bf071642125400df94b884,
  0x145001197207f8144c01137800ac1448011f5da34b1444012626bf31144000d1d19f61143c012dd2f0051438011c0b2dcf143400b9ae6b41143001d9f03510142c00b17c179c14280124bc88e2142401131f2d2b142000d6086e2e141c013922e61c14180147d1ac4c141400d76bb5d514100141212e3d140c018553d6f1140800bac397fe14040114193b7c1400015381104d13fc012096966613f800bc0e5eed13f4014886eacc13f00116282ae313ec00bf06a2cc13e801181ee4ee13e401000c630313e000de44ff9313dc00fe54a9ab13d80100a99e3913d400fd2733ec13d000af714e1813cc010a9fabff13c80103be8fbf13c4010808b19e13c000957af5d313bc0102a4bad813b800faa9d87f13b400f8587d1e13b00162dc2afd13ac0088a3794d13a800f2afb75013a400e3a31f6c13a00104542755139c009d1850e3139800fc7ad5ec1394010e2454c5139000f1c3b221138c0102f37cd1138800f9a103b8138400b383679d138000ed524cbf137c00edc6f24013780106911184137400ea13c4bf1370012b9b9568136c009c4749fc136800f087886b136400ea61753613600112e7aa63135c00f787faf6135800f98bcbac135400fcb8dcbe,
  0x15500122d95e66154c00a461e230154800a2926299154400ef9b2cd1154000ac119087153c00ee966647153800b1e59fee153400974e897e1530010df46f4d152c00a8df695b152800ff3a6002152400a4525d32152000b82c631a151c0105e8585d151800964f318c151401201b7c04151000a5314c90150c00b485d8fd150801152fb83e150400ad62302e15000105510efb14fc00cbd4efc914f8010b46d2ee14f400cc4b79fc14f0011ec788e314ec00abcf45fd14e800a9b27a3314e401054f0d7814e000ebf69fde14dc00f479e8e814d800ab08cbee14d4010baccd0e14d000c483931914cc011603125b14c800b13243a414c40129b5dbb114c000c4edd55914bc01192990aa14b800f86450c314b400fb70c31414b000c586dabb14ac014748c4f714a800c4ddb3c814a40135b9e37c14a000cd52d767149c01367f873e149800b995b83114940124359da81490010414a814148c00be8b186814880104e5a8f7148400b719da90148001418075a6147c00b6b9c017147801002be010147400ca4fb9e1147001053927e6146c011720fbfc146800b830529814640119069869146000c2f2aba9145c0134a39e5514580113689126145400b5cf8599,
  0x165000a1112b64164c00a5a702631648009e2260b1164400a3155126164000ad4aa8da163c00ed98cfc5163800b3e0d14e163400a0c8a02d163000a68117f9162c00a6e47bca162800fbfdf49b162400ae133d6d162000aed25167161c00a28d81d71618009f7b2e08161400fd848397161000a9de75aa160c009ff93828160800a42282df160400a8529532160000f1b383c215fc00a799213415f8009edcd4b815f400a2b587c015f000e7a8dcfc15ec00a02218c015e8009e2ab73515e4009ab5199b15e0013692115c15dc0085371e2115d80098c8cfc815d4009ded0bdc15d000eddff84415cc00a210cd4a15c800a5f91f9d15c400a589e6aa15c000eb13043015bc00aabcfcc615b800a3c9852e15b400a02fd58d15b000feacc53715ac009cc23e3415a800a4d6dcd615a400ed55561f15a000ae9deec3159c00a746cf71159800f250ac29159400b8bc5fcf1590009ca1b18f158c0097c09b0c158800fb69a72e158400c737d0a2158000a1892e54157c00f6c7deb5157800a6b3d26e1574009fdd3db6157000ff84320e156c00a3073e4f156800a2812751156400fb6d2acc156000a19312dc155c00f5039816155800a45165811554009e611ee4,
  0x175000be80b739174c00c20c4334174800b70470db174400d46dac24174000b77cf252173c00c858da18173800bceceb36173400c93da1d7173000c0d96967172c00c7ca6054172800d30fb9de172400ae6321b3172000b780ddfa171c00d1ae6da5171800bdc799c9171400c63def1d171000d0ab4c66170c00cfb80ce2170800c6cd1afc170400ba4e8ab8170000b6e9b1df16fc00af5183bc16f801202560a516f400a317f1bd16f000b484468d16ec00b39e68a416e800ae4f4c9516e400bbf657ce16e000b40e37d716dc00b52062a316d800ae2b2c0a16d400bda20cae16d000ac21993d16cc00abd83bce16c800b57cf6e216c400bcb0dd6d16c000b435cf2316bc00b2bf5bc916b800fb86aac116b400b0252e1516b000a467904516ac00a93d497d16a800acc2720516a400a88d247416a000a992283a169c00a40ba834169800aa11b0ec169400a2a40af6169000f6f65ea7168c00ad440a971688009da07c18168400a70153091680009c7a4959167c00a34349771678009b1461ea167400a3be6d26167000eb968aa2166c00a23cad9b1668009dba2e9b166400a1d8ce7c1660009ae97495165c00a4002d581658009a13a0c8165400f50afd0a,
  0x1850009f19a4b5184c00add23ec21848005635a9331844009a448ff4184000a122c139183c00a7122e96183800acbcf06a18340051bbe35b183000ab784019182c00baeefa4c1828009c3f38da182400b1a8df0f182000ada3ad00181c00b6d631591818005f8352fe181400ac0bf959181000b56b5d5c180c00b632b40a180800ae48ab89180400b9a893d3180000c48ef5af17fc005644878917f800c886379817f400bd436df517f000ce70ad6817ec00c456bc2417e800ba624e6a17e400c0843c4f17e000b668ce4217dc00c86d96be17d800562dbbb317d400ba71868617d000bdd8c86e17cc00bb74fb4417c800c4cf6d5117c400c21340ad17c000dc9d174c17bc00d39e893b17b800bc31761717b400c5b338cf17b00094ae34ed17ac00befa133717a800cb3bb4e717a400e1f380b117a000ca76d59d179c00ee2294a0179800ce07b710179400e424ed14179000c2b33785178c00c6698080178800c1f0df55178400be157c76178000b98e2b1e177c00c496dc89177800b2200a8e177400c0e56131177000d6c99c74176c00578d1999176800b21d87a3176400bc60f21c176000bd49396b175c00b949cbcb175800bff9f1bf175400bda35f75,
  0x195000a2575318194c005be2c74f194800ab1bef9d194400a58b496c1940004b3015a2193c00aee06f7c19380098d97eaa1934009b8c5e6e193000494967bc192c00a5655b6f1928009e9f2a6e1924004f56c14d1920009e8df627191c00a0ca1b4719180050dea8551914009d111482191000987b48ec190c009dd21ff91908004aff715a19040095645daf1900009e7b8e8d18fc004c2ed89918f80095483d1c18f4009532f84b18f00096b02b0a18ec004d60091518e8009a4e8acd18e400943f3e4118e00097717e9418dc0047b3a9ad18d8009889ef2b18d4009564b2ea18d0009999eafd18cc004d91648f18c800a114fd0318c400993204c918c000a2ba3e9018bc0052361dac18b8009952689718b4009f72843e18b00093ea31b318ac00545263ec18a8009ab4a15718a40096d076a418a000992ed0fb189c00bd03153f18980042117a21189400946104c51890009b7bf9ac188c009e32c7051888004d9e801a1884009be9a691188000a365ba79187c009fa45fd21878009eb46d5d1874005134ddbb187000a4464f7c186c009a74c61e186800a83caba3186400a3b1056f1860004c5b8f02185c00a26d3720185800a00aed90185400a356a266,
  0x1a500044c5112e1a4c008c22714b1a48003cd0892e1a4400888f861a1a40009f65e46f1a3c00399950b41a38008770fa5e1a3400448ccc0f1a3000888544151a2c004870d37b1a280087367bcf1a240046d91cdb1a200092ab96811a1c008d7ceb011a180049ce0e2c1a1400897429111a100047c889ca1a0c0092a021681a080087ff90f71a04004bc1be271a00008c13557319fc004b83b4f819f8008efe4d7f19f400971dad9319f0004c28356a19ec009191102819e8004c47649819e4009f38049c19e000927d881a19dc0050c29e8b19d800a3b9164719d4004e589c8719d000a34d327819cc009a5e35fb19c8004ffa9e5619c4009bc2328319c00050ea93c419bc00a1133b2219b8009d1860eb19b4005a21bac419b000a1dde97619ac00b8e0528119a8004b9dbdc219a400b1abd45819a000a9f521bf199c005387057e199800abb55b1b19940056f7e70f199000a68d4097198c009d9dc04d198800528b0ec6198400a58722481980009c4499f4197c00527d10b5197800a55f236a1974009cf0f2fe1970005fd8e819196c009d7f7d3b196800a3b1a6e819640064a72888196000a3ee2a1d195c00a39c7c8b195800589818591954009dcb9743,
  0x1b50003b7b8f9e1b4c007b7e0f301b48003f7233c71b44007f28e4cd1b40004177effa1b3c007e6cb3c61b38004254977e1b340084afcb991b30003ef49fb21b2c003f28f9491b28008562022a1b240044dcb10b1b200082479e6b1b1c0044f3a5d01b180084a3e5541b1400425efd931b1000878ce0b41b0c00439815461b080084b25d0b1b04004ec4e2071b00007b54bfa21afc00479fbf2d1af80087a163fe1af40045943e971af0008fdaf7021aec0046d9e11c1ae8004adfb6a11ae4008b21bcc71ae000497537e41adc00882511601ad80042ad217e1ad4008fd187df1ad00044aab82f1acc008a8155941ac8004915bcdc1ac400910554cd1ac000481474c51abc0084d5a8fd1ab80055e8961d1ab4008c794be21ab00047c84f791aac0093241ba81aa8004889c76c1aa400882aea861aa00092b09cc91a9c00461cc9be1a9800955f46a51a94004690de461a900082fb23921a8c004586183b1a88008e37d2f71a84004c159d921a80008568dac91a7c004431e1721a780086a71eb41a740042bad9cc1a7000853348b31a6c0042ad193e1a6800850702331a6400884d88e61a600044d451421a5c008995d9a61a580044e9316a1a5400867839fd,
  0x1c50004051525e1c4c0073056b211c48003e27efa01c4400378fc9811c400075f8d6151c3c003537423a1c380037c3088b1c34007599289e1c3000398362651c2c0036f03ce61c28007490be7b1c24003843d1281c2000973fef6a1c1c0032d09b331c1800354f84821c14006d13447b1c10003f616f371c0c0037a822371c0800705d5c461c04003f09a4451c00003c201f531bfc00735ba8311bf80038865f1c1bf4007a831a601bf00038c7896a1bec003cac3d261be8007f42de4c1be40039a6262f1be0003b8046d71bdc007820e4e81bd800426c75f51bd4007d33cd761bd0003c54ce4d1bcc003a6a16861bc8007e4404c91bc4003a9bc1cf1bc00077c4df5b1bbc003c72299f1bb8003e646ca51bb4008277b1701bb0003a6fed861bac007815b6851ba8003a34fe081ba4003f2271611ba000771cd6681b9c0050ff0bf41b980077177c6c1b94003e8bd67c1b90007abe58b81b8c003e08c1ff1b88003c99a1e01b8400756fc84c1b800046c059dc1b7c0076348c961b78003c7c5a1b1b74003f733e751b7000762404dc1b6c0041d91fa31b68007d607cd11b64003cd9e4171b60007b653ba21b5c003d3bbf5a1b58008b7e0d061b54003a773976,
  0x1d500034aeb0fe1d4c0079b0c4101d48003e9c4b6e1d44003df491be1d400039ed4ee51d3c006e3e5c471d380041cdee1e1d34003ba7f3401d300035daab291d2c0070525c2b1d280074f1177f1d240032e2bc001d20003c2f740c1d1c007004fd3e1d1800411642321d140034b767401d10003cf347b51d0c0074b41d9a1d08003f363afe1d04003e9866061d000077fa386b1cfc004636c8b81cf8003d7dd4fd1cf400379f365c1cf0007f4341d51cec0042fcb2961ce8003671f81f1ce40076cd10351ce0003e1b8faf1cdc0057d1a75f1cd8003f8bf31a1cd4006d2e39901cd00040cf12b81ccc0038daae861cc8007a3801a91cc40046705c6b1cc0003712ca2b1cbc007af1c5df1cb80038d147ab1cb4003f20699f1cb00045e3bfa61cac007460e95d1ca80037a9b0ae1ca4003f876b2f1ca000776a8d211c9c0038476b651c98003648f04b1c940078d7a1a11c90004085c8961c8c0036974bf21c8800777113aa1c8400440f8c481c800034f868e01c7c00776f300f1c78003f003f661c74003613030d1c700073fc1eae1c6c0036947c401c680038e0d1601c640077022e811c600035e7f62f1c5c0042d93a6f1c580071490e831c5400353757e8,
  0x1e500039d09ae11e4c0038be27e21e48004eb0ab5f1e44002cfb82ba1e4000398b40ce1e3c0073d6db061e380039e4a0571e34003b72e4b31e30004268efc21e2c003c5b789a1e2800390959b01e240082a585781e2000353b6d521e1c003a087d441e18003dfdfc141e14003adf3f651e100079ec9ad61e0c0039b6bed51e080034c4489f1e04003e5f7b171e000036d7589e1dfc00772eb23f1df80039a9da9c1df400396619671df000329077521dec0039f3a34c1de800718e335d1de40038e6701b1de0003471d3f81ddc003642b0471dd8003996ad461dd40087be38921dd0003027a5861dcc0039259a011dc80036fe38401dc4003902c20a1dc0006fd65d521dbc0039a219071db8003c4986fa1db40033016d991db0007498c10f1dac003ce2b2101da80032ac1afa1da4003b9d6bd31da0003cdf95dd1d9c0073db13ae1d980039eee0fc1d9400360081bb1d90003ca5366c1d8c007600d33e1d880031c87c731d84004803e8051d8000383646e71d7c0072d1e9db1d78003a6f0f9b1d740035901af61d70003d4a9c0c1d6c006e7b339d1d68005640f7cd1d64003555cc061d60003cf0d39f1d5c003dbe06b01d58007360ce871d54003d468039,
  0x1f50003b46aa851f4c00354c438a1f480038a6f1a61f44003877ead51f4000692ad8471f3c003aaf76e91f380034a5907a1f34003b4f0e671f3000340433f81f2c003bd65d881f2800343fb3771f240036b66ae81f20003dc91c6b1f1c0034b5da5a1f18006ac3a12c1f140043b2134d1f100037014c101f0c00350bdfdf1f080036cc1caa1f040036008f041f00003bd6dab01efc003604b9d51ef80070f88a071ef4003a4e94b21ef00035c7c70d1eec003ab53ec81ee8003852f2551ee40035e959301ee00036cbd31d1edc003eedd4b41ed80070ace94e1ed40039b745e41ed0003425ca6d1ecc003931a84c1ec8003ee88c4f1ec4003b6319051ec0003c0597101ebc003adafc081eb8006b0aa7b91eb40036c1ce0f1eb0003806881f1eac0037dda7b21ea800375198111ea400388685081ea0007ccc5c1d1e9c00348a49291e980035c01fc21e940038791f091e900036c0fa491e8c0034d2a6cb1e88003a37824d1e8400712dfdff1e80003621c6591e7c003df034711e7800341fc6151e74003a4702bb1e70003993e0111e6c00714936e21e68003fbab9881e640036689b3d1e60003a67319a1e5c003c06564f1e580039c746f21e5400725e05b2,
  0x20500032700c9c204c003398f3a9204800324e768620440038b6b0a0204000324e16ed203c0037269f2720380031eab7e820340034c5451020300033ca5cb0202c0030d30c5020280033ce66f9202400386a9b082020003041b2a4201c003a13b48d20180065e68e7e201400361c1df52010003570e144200c00309252802008003c112cb720040034b911f320000037a8d6171ffc00343603a81ff800377823b41ff400322e25351ff00034dcdcfb1fec0033a983aa1fe80036d7137b1fe40036527e841fe00030fcc7d41fdc0039a48bf81fd80031e42a3e1fd400372afab91fd000691f73781fcc0033f750b71fc80035dfe3db1fc40031aaebcb1fc00039fa08eb1fbc00377c5fc11fb8003244bd301fb4003571c1951fb00035b375de1fac00382b70bb1fa80033d118ee1fa40035f226b41fa00038e85dc31f9c0031da33371f98007b905d101f94003579a4491f90003571bcbb1f8c0036e03b9b1f880033e49a4b1f8400331f17ff1f800037a738561f7c003788bede1f78003573c7d41f7400335370f81f70003605e8be1f6c0037a8506b1f68006bd0a4cf1f64003486dda01f6000367337a31f5c003814c1581f5800336e91461f5400332b8d7f,
  0x215000317a5cf7214c0032dec02f214800315c092221440030aed75b21400031bded0f213c0034dece442138002f7cfdba2134002f846e0c213000346e8906212c0030469b7f21280032951285212400330fb50f2120002ff32218211c0031c1488421180030abb23b21140032e45b1d21100031b1f300210c003177979821080031c5e0e021040030f41db9210000310fe4ae20fc0031f30c2720f8002f9c690820f4002f9da01820f0003189995520ec003145724020e80030744b8e20e4002fe1776620e0002ef2851d20dc00318a357020d8002f10942220d4002e8d1cb520d0004fcfe14420cc002bfc9c8e20c8002e2f06d720c4002f25de4020c0002fcc100d20bc003173327420b8003104d3d420b4003137c44f20b000317c1c0320ac0031c9f11b20a800328d83ea20a40031e6832b20a00033a09a58209c0030881a8520980034b4fe87209400334cddcd209000327a0b1f208c002f2e909220880032d437ef2084003499b01c20800033c033c1207c003300ec61207800337077ef20740033f5f71d207000322efda4206c0035a4593920680034b9f6a62064003247e517206000328b3963205c0030f23bd6205800353095bf20540033e4bcfa,
  0x2260002f6da75b225c0030358c182258002de0179e2254002b98cc63225000305ebb8f224c002f389e442248002dcfafe52240002e3e3b5f223c002bd3343d2238003fb599152234002ce66ffb223000302e1611222c002bb98b5d2228002f551dbc2224003164fa7a2220002b69dad2221c003207bcdc2218002e119c602214002df27237220c0030f70cb02208003230f44d2204002dfdc4732200003052245421fc00322c321121f8002e5346aa21f4002f47c6e321f000324409d421ec003048e64b21e80031bc582a21e4002c6e3b1021e00032b5b8b421dc002c9891fb21d800321b87a521d0003671b19f21cc003129696121c8002f285bc321c400310b0bcc21c0002ece2cf321bc002fc92adf21b8003281e24921b4002f8eac7f21b00036862e2c21ac002f2aed2f21a8003058b80521a4003235451c21a0002d03ef5a219c00379c3c5a219800315c1a202194002f04493e21900031933cdd218c002e97a8f521840032e7f03521800032478c0c217c0031da8b05217800333fdcbb2174002dde7f3b217000330e2c01216c002dfa1f0b216800369f37232164002e6905c921600033936221215c00348c89e42158003129e9af2154003025af88,
  0x2384002c005df223800033e9c8672378002f799abc2374002cb49ab92370002e1aa128236c002d16ce222368002d0d1d4a2364002b5286ed235c002fb260632358002ba66b652354003278e2ed23500028ac32fc234c002be96c012348002e1694892340002c07a418233c00300ac3332338002a27eeef2334002c1721d52330002e52fd66232c002d177af7232800332ca9682320002c4f38cb231c002d8ffaca2318002bbd9aee2314003093fc3e2310002c16b561230c002df32c852304002eea2f67230000316c635322fc002b2b2d0922f8002faf45c522f4002f0fc7c822f0002dc182fa22ec002ec992b622e8002e0222a122e0002fadfab022dc002ef131c522d80030b9fe1a22d4002d31870122d0002d54fb9a22cc0031e9a52c22c8002da7507522c4002e2b113c22bc002aaee0a322b80035015e3c22b4002d851f3f22b0002c45965422ac002f2e392f22a8002f58ca1b22a4002e37dce422a0002ed72e282298002e7bc4d02294002c52ef8122900037cc05a3228c002c16935c228800302411242284002faef9ec2280002bc0fc2f227c00302912f82278002fac8f1b2274002c427ec8226c0030b99d862268002d2d5d742264002fc8ce96,
  0x24b8002e916ebb24b4002a3f98d624b0002c34a55924a8002b9a50b124a4002912de2d24a0002b546a06249c002c5e6edf2498002a3104c92490002c0d7037248c002af20416248800296155cc2484002c2a10fe247c002b122cd02478002a0118e9247400361c09b824700028b60788246800288a9c1f2464002b00e8a924600029366c69245c002ccf99e22454002aa24eae2450002a202234244c002acb2af224480029e005b62444003127abe8243c002a2e95bf2438002a16f49c2434002d00ced92430002c530c392428002a610f492424002dfb54c12420002ac16186241c002c4b044e2418002a8eb5b52410002e2727a1240c002ced9a612408002a76fa7b2404002eaa7c422400002cb3432523f8002e45600123f4002e56084d23f0002cff593e23ec002dde333123e80030367bfd23e0002d38710d23dc002c17a6b723d8002fefa7d923d4002dbd3b5123d0002ce3a2e623c8003815782123c40026cd113923c0002d3f60df23bc002e247ca223b8002b58ba5023b0002fccf20523ac003068166e23a8003121b5f223a4002d69c04d23a0002ee449b5239c00300e3658239400323b85422390002f7833c0238c002e73d85523880033b34d7f,
  0x26040026b759712600002478abe925fc00267d4ec425f40024a228f325f000252154d625ec0025a9eca225e40027fd37d225e000255139de25dc0026aaa0c925d4002a5beb3d25d0002498f3dd25cc00269beb1725c4002b9761ec25c00026b388ad25bc00293b64af25b400280f8f5425b0002ae3135125ac0026e46b4a25a40029c7ad5c25a0002c456414259c00273b6d22259400273494802590002908b862258c002606272f25840026214897258000262e957c257c003005525725780026340eaa25700027438837256c00271e212325680028f65761256000283d9976255c0028cbb07b25580028b5e1c2255000295d4144254c002b82134725480029a368f42544002940580d253c002979ff4925380031143e442534002c519d7d252c002df912cc25280026cfb5432524002b868ecc2520002ac6d5f02518002b2b2098251400391648b025100027eefea82508002d1560d32504002b2a4fa52500002d56cada24fc003284cb9224f4002aa7244824f0002a57c6ee24ec002d29860624e8003872532924e0002953ab1424dc002bf6999124d8002cbdcf0724d4002cd3eb5f24cc0031d5ae0d24c8002977648624c4002d73cff424c0002a131e52,
  0x2768001e6aeecd2764001dd47ac9276000291767722758001b81b26c2754001e36248d274c001e9ba3562748001f3a479b2740001f2a6cb0273c0020139d9b27340020b4e420273000206c4e40272c001edbebb6272400204b44bf27200021a0b0522718001fcdb1c52714002013b905271000206c20da27080021b568db27040020f1799626fc002069d66026f8001fc069f426f00021a53a1626ec0022457bbf26e80020634e2e26e00022e7e89926dc0021fb93ea26d4001f6200d326d00022d59cf526cc002050fe0726c400209331fb26c000228ab2e726b800208b224026b40021583dd526b00021ce1aeb26a800219df9fc26a40020dd0e8e269c0020dc326726980029fe17352694002021cfc0268c0021cf6d08268800221b5b1f268400222b22c1267c0021b14baa26780020def697267000233a2caa266c0023d6d920266800227853d426600022d57b3c265c0023d2d33326580022ef563b26500023a263f2264c00234af8cf26480025ea1f7326400023190801263c0023e09e4026340024a2dede26300024c7386e262c002391f1df26240023968a6726200026c2888e261c0024e44e9e26140026b44e332610002671a94e260c0022c6dcaf,
  0x28e8001c987ecb28e4001bfd81f728dc001c8a194e28d8001b54b44928d0001d5012e828cc001cbf7b2328c4001ca65e5928bc001bfd0ae328b8001df47d5128b0001d72e38828ac001c7faac228a4001cdf62eb28a0001c478d8e2898001c36e6f92894001cd8361a288c001bc49ed52888001e5008672880001c670e15287c001c7d0ca72874001c582efb2870001c9696e62868001d7cdccf2860001c579706285c001d86f08d2854001dc225762850001c8402662848001c649b682844001bc908ce283c001e1e06232838001d41b5d02830001e5edf70282c001d6f2ebe2824001c58922a2820001d03e4a92818001c832afd2814001e6637a7280c001c1cc3bc2808001e233f232800001d60ca9f27fc001e55600e27f8001c70b0aa27f0001ed29d3527ec001ef4a6c627e4001cee017d27e0001fa3694c27d8001e294bf827d4001d9154f027cc001f3573ef27c8001dba1f3827c0002043e54027bc001f49b5d727b4001ef09f2f27b0001d8edaca27a8001e83c99427a4001f18aab8279c001d724b212798001ec2a9432794001ea828c9278c001f34b7712788001e0fd8242780001e618db0277c001e7243f62774001e25050d2770001eb2aa14,
  0x2a88001a53385a2a80001964b9892a7800193764d42a74001b6990d02a6c00197b4b7e2a640019d9a1792a60001add98732a58001aeba4512a50001aec5fa02a4c001a218a532a44001cf5522d2a3c001aff95222a38001a99ad812a30001a2d6a392a28001f924aed2a24001b29eabf2a1c001bb283152a14001d90f9e92a10001df8263d2a08001b2ad8942a04001bfb28cf29fc001d8eb89929f4001ad3b95629f0001c665cd529e8001b145bcc29e0001b2b582529dc001acfe07629d4001aeaba9a29cc001c61f94529c8001a9fd89c29c0001d6bccd029bc0019d75deb29b4001af2fc6729ac001c03de8929a8001b12cb4a29a0001c93f4db299c001cbd52ba2994001b8d6f7a298c001c20c2c72988001be74e962980001bdb9b97297c001c2771042974001c96964f296c001bcca9ac2968001c67a70b2960001cd2f1ff295c001bcede862954001c9a7cc8294c001d4536082948001b05c4e12940001d2c1fe2293c001c89ba5a2934001b8d752d292c001df97c782928001d94dfe72920001db77815291c001d2b1ff42914001cdc17102910001b156d6a2908001b916f412904001ef0724028fc001b49293e28f4001bdd75c628f0001b6a9d9f,
  0x2c48001473013d2c400013f265132c380013d979012c30001432fdde2c280014bc59952c240014ab91d62c1c00140ef0722c1400151a79f02c0c0014d5b3102c0400154817612c0000154ae46f2bf800154cedad2bf000154162882be800159559712be000155b319f2bdc0014dfb7702bd40015e2c5dd2bcc00154430f62bc40014dd28072bc00018ff87b12bb800138bc6842bb000152d205c2ba80015c035fa2ba0001506eb752b9c00165b0d8a2b940016798a642b8c00169ed27a2b840015b4e66e2b8000168d3c572b780016c22b272b700016af9b742b680017aea3cd2b640016b364502b5c0018105e762b5400163f0b432b4c0017e4957b2b4800168cbc3d2b4000164a58332b380017227aad2b3000175a32042b2c00171488b22b2400162375aa2b1c0017a04a0c2b140016393e322b100018f96c162b080016dce6332b000016afec642afc00188639d82af40016ff70aa2aec001917c1802ae40017c40d1b2ae000180441ca2ad800190532512ad000187ca9642acc0019b20cdc2ac4001892c85c2abc0018ce9e4a2ab80017c9b2a12ab0001b46139f2aa80019060d1d2aa0001a5eae602a9c001ad8c5c52a94001b5a351e2a8c001a10dcbb,
  0x2e2c00113ca2252e2400118237052e1c001156a6452e1400122993712e0c001209d3732e040012c2e4112dfc00123b1bd72df4001261e3de2df000123ddc2f2de80013d19f1b2de000129b0e452dd8001339d2fc2dd00011f2899c2dc800139ae9ae2dc00012d602222db8001434cb532db000174626b82da800130860592da00013d8dcf42d980013bd69da2d9000138136ce2d8800158f7e8b2d800012f7a7992d7800135e5a892d7000139ac5c42d6c0016654e202d640012b0f2012d5c00142d35f52d540013bdd5492d4c00143194242d4400150361802d3c001391b0432d340014383b4e2d2c0013d70c5d2d24001447d79a2d200013412f7d2d1800147c83e52d100013dcba502d0800135d68ce2d000014795e472cf800140ed5a52cf00013b886ed2ce80013aaac712ce00013418c5f2cdc0012f257b12cd400144ba8f82ccc00133b13402cc400135bf7402cbc0016f165052cb40012ae26c72cac00135a88072ca800139bc16b2ca0001376d8e72c9800141ba9192c900013a6a53e2c88001396780e2c800013f1f55c2c780013808e2a2c74001459a6212c6c0013b6ab1d2c640013c894e52c5c00140b24f82c54001420354c2c500013b0c72b,
  0x3040000ea5336d3038000d91ff2a302c000dba0abb3024000e04f4db301c000dc053553014000db1222d300c000dd08a733004000f4a19af2ffc000d9846032ff0000de09ab22fe8000e01f8be2fe0000e320b1b2fd8000e6e5a352fd0000e01c8252fc8000e9755812fc0000e4b61de2fb8000e84bd582fac000e0984052fa4000e64e4892f9c000eafe5ff2f94000ed8c9982f8c000e57783a2f84000f7f5c5b2f7c000dea4a502f74000eb9e1912f6c000eef0c462f64000ee7324d2f58000ead81a82f50000ea94cec2f48000f4d323d2f40000f3624be2f38000f3177e52f30000f5e1a872f28000ec23d832f20000f3c25642f18000f3f29d32f10000fdaffa22f08000f7712b32f00000f178e342ef8000fd914b92ef0000f4bbd592ee8000fae34832ee000102ce5162ed4001045dd1b2ecc000f89fca72ec4000fc8c77c2ebc0011703a122eb4000f9d20012eac0010952e972ea40010d69add2e9c00114d22a22e940010210f782e8c001161b7f22e840010a8ffbc2e7c001054109c2e740010df40582e6c0010cccf072e6400109037992e5c00106e4fd52e5400107a1cf22e4c001231b6cf2e440010a600cc2e3c00112ec4242e3400115a47b3,
  0x3284000a5ec06d3278000b3d23b73270000a1743f53268000a766f77325c000a7e871b3254000add68533248000aa551503240000ad97e063238000ad6f706322c000af653233224000ace2b1e321c000b1a47893210000b7832663208000ac6447d3200000bc9e8a131f4000b40616d31ec000b3e3b7b31e4000bb627aa31dc000b227f3031d0000b7ab4b331c8000b6dee6431c0000bb403b831b4000b44e36831ac000b142fed31a4000be371d63198000b4a17b83190000ba1c8583188000b6bb7ce3180000bd8ae2a3174000b8ba8d2316c000be0ce493164000badae0a315c000bba11b53150000c04309a3148000bc5ae3b3140000bbff8ed3138000d8cfdc4312c000b516eb53124000be291d8311c000c162ad43114000bffe7493108000c482c8c3100000cc0ed7230f8000c7c845830f0000cd42f6730e4000c52897730dc000cd7287b30d4000cd8352030cc000cff6b8630c4000cdbb2cd30b8000d3e7a8030b0000d15b7c030a8000d8b42d930a0000d3717ab3098000cf05fa0308c000ddb73af3084000d87c40a307c000d339e213074000dc8327f306c000d8c527f3060000d88db1c3058000e9ca4853050000d6d901c3048000dc88658,
  0x35000009578ff234f400088baa8534ec0008c89e4034e00008d680f634d40008a885a334cc00090927a434c00008c4ddb334b80008ebd0e834ac0009107e4e34a00008e6417434980008d7c6a4348c000905698d3484000915ff1e347800092b649c347000091ea1e0346400093c6ab8345c00093cc28b34500009585aef3444000961ddeb343c00091829bb343000099af4f53428000961d5cd341c00098ec91134140009f98f4734080009a1a59a34000009ef3c3433f4000a42e9b533ec000989692b33e00009a805eb33d8000927ed4333cc000a0b918d33c4000950e39333b8000987cd0e33b0000ab1864a33a400098854be339c0009bb19d533900009c08bde3388000987de68337c000a64125d33740009e82d0c336c0009d87e8333600009fe83d73358000a924185334c0009f24f9b3344000a2187ef33380009bc87563330000a0a84343324000a66bd99331c0009da072633140009dc70153308000a0ec4c233000009eac60232f40009ff5b1d32ec000a0ffa9232e4000a35a5cf32d8000a05fca832d0000a1251c132c4000a2287b532bc000a1ec45f32b4000a6f100732a8000a09579732a0000a0fa63a3294000a66a056328c000a1965b4,
  0x37bc0006350bd737b400064e8f8937a80006342b71379c000651c377379000063501b7378400066ea46237780006502776376c000633552637640006789adf37580006a8369e374c00064db09337400006708a263734000693ad1a3728000656b4d73720000699f5b537140006b26841370800066cdd1836fc0006f3273236f000069e509436e40006f3d9b836dc0006e8d0a636d00006eadb7f36c4000707917836b80006cf2c5436b00007f3f07b36a40006b1f3cf369800070ac1d2368c0006f0d1ed36800007661fd43678000752f91b366c00079507f136600007b7f66e36540007a87099364c0007d30958364000078c49bf363400076db9803628000797fc1336200007ea4ce7361400077ca5a736080007e757e13600000795c13435f40007deb95a35e8000811554335e00007f073a435d4000874a48635c8000847b5c635bc000829061a35b4000843c24635a80009658f28359c00085ecd5c35940008787c2535880008fb8cf8357c000950787c357400085f609835680008c150a7355c0008ac083d3554000885d126354800088bdf4535400008962fb6353400087b439c352800088fd0b53520000899a0503514000874c8da35080008ccd75c,
  0x3ac80004b44fa83abc0004b2707b3ab00004b8c0f83aa40004ad01873a980004cf91803a880004d9468b3a7c0004dbcf603a700004d898fe3a640004e0c3ca3a580004f3357b3a48000501bb603a3c0004cb16b33a300004ecb4553a240004d225b83a180004b4946b3a0c0004f4b61b3a000004e3ea8e39f00004dc63cb39e4000516175339d80004f7df8239cc0004f301ff39c00004e8be5a39b400050d87c539a80004e28dcd399c0005067c4139900005085d9b398400052274bf39780004f7b8df396c00053ee8a0395c000500568f395000050c7e5e3944000526458a3938000532ef1b392c000504f62539200005231c26391400052f2847390800055d926a38fc00053f864d38f000055ea1b838e400056851c738d800055346d538cc000583906b38c00005912c6338b400057a08ef38a80005acc184389c0005c3f1e83890000587d0e43884000592761538780005a2b2ff386c0005c05d3838600005a482c238540005b583a23848000597059f3840000668de97383400056c3c3e38280005b734d6381c000621787938100005bdb50b38040005f9497837f80005f098d637ec000606167337e0000623e4a337d40006106a1037c80006113b06,
  0x3e3000031377f33e20000358005e3e1000031bf3523e04000338e2f43df40003541f543de800036afa323dd80003242eb53dcc00035344ea3dbc00035860103db000033d7f353da000033ea6953d94000341035d3d84000364ecf13d74000328213b3d6800034d50f33d5800034501373d4c0003587f103d4000038791733d3000035587ca3d24000366431e3d1400037bb5133d0800037180d93cf80003839a3f3cec000377ca303cdc00038b5aaf3cd00003b027703cc000038911e73cb40003a6c6b73ca80003b1886e3c980003bbc3493c8c0003bf44933c7c0003de1c3e3c700003f57bef3c640003f2ad703c540003ed03613c48000409aa613c380003dd5bf53c2c00042525e13c2000042db1ca3c10000431c5db3c04000453e8ce3bf800042e37753be800045c57143bdc00043097ca3bd0000437049c3bc000043f269c3bb400043598643ba80004b2622c3b9800044a643d3b8c0004b379f83b8000048a1bd83b74000499de0c3b640004aceb5c3b58000483857b3b4c00048ac9d73b3c0004a0d72c3b3000047afe6a3b2400048433993b18000483643a3b080004b906c13afc000495f5ac3af00004a2b6293ae400049f1d543ad8000476952d,
  0x42000001ec56e041f00001fac6aa41e00001f3bb2a41d00001f9599341c00001edf6b841b00001ed927541a0000225d11441900001e7621f41800001fca47c417000020936a24160000213660d415000021bd5b441400002142dfb413000022443594120000227e65041100002305221410000023019dc40f000023025b040e000023479b740d000024e0bbb40c0000247690040b00002423ed340a000024ceb8a409400025771d24084000259aeae4074000268149340640002776e484054000262caee404400026953bd4034000274e0754028000288b99e401800029fc40f4008000292c7433ff80002a3d9af3fe80002a878453fdc00029a46cd3fcc00029f226a3fbc0002a21a083fac0002aab9093fa00002a5c4313f900002a6fd423f800002cb468f3f700002a728803f640002bf81333f540002be06473f440002dafdcb3f340002cfa8783f280002f496353f18000301d5783f080002e5406a3efc0002e4adbe3eec0002d646be3edc0002d877013ed00002e1ea3d3ec00002f7c1253eb00002e83ec23ea40002e9f1053e940002e20fba3e840002f400373e78000304d8d83e680002fce8503e58000319aca73e4c00030792533e3c000306fdf6,
  0x465000014c3f10463c00013a230d462800015954234618000144ab3646040001591be145f4000159db6445e0000155ed3245d0000159af9145bc00015916a745ac00014d632345980001505428458800014abef645740001599f734564000151d21945500001570de7454000015565b4452c000156b608451c000165e89d45080001663e5144f800016b139e44e8000176a81e44d4000175f4b444c400017279ec44b00001771c7244a000018eff58449000017ba927447c00018d74b3446c0001984a0f445c000191f974444800017c7fbb443800018ebf4a442800018b615b441400018f0a3a4404000191f58943f4000197166043e000019c9a4143d0000192c41043c00001a485c143b000019ddd86439c0001a58609438c0001b7d7f3437c0001a03b3c436c0001a5206443580001a70f3343480001aa177343380001b44ef043280001a9c48443180001b4f4a643040001bb0e2a42f40001bdc18442e40001bb8c3842d40001c1a4ad42c40001c33e4e42b40001c2c46b42a00001cd221f42900001d5ae6b42800001d6e1c742700001ce25da42600001de42b942500001d505cc42400001d8e5f742300001ead35042200001e06f5842100001eb6ca1,
  0x4b380000ae5c104b240000b2cde04b0c0000a9fc284af80000ae6f864ae40000ae396d4ad00000aa69414abc0000afd5ec4aa40000b04b164a900000b69d174a7c0000b091ed4a680000b0e0c24a540000b526894a400000b515234a2c0000b581364a140000ba65a64a000000b84ca049ec0000b998d949d80000bc0ab749c40000c4a8c949b00000bface4499c0000c8ef4749880000c93ea749740000cbc47449600000c8d7df494c0000d158e849380000d007f149240000cfa9bc49100000cf961148fc0000d155d148e80000e035a248d40000cda65148c00000d7fe1248ac0000dbe28048980000de7fb748880000e3898948740000decadc48600000e5bb78484c0000e5d57348380000e7ca8e48240000e94a2648100000e7372848000000eca7f947ec0000f7a2e447d80000f1565a47c40000f4718e47b00000f97b7947a00000fbda56478c0000ffb2704778000102b92e476400010f2642475400010f643e47400001075aba472c000113ff9c471c0001115d9b470800011bc08146f4000127f72846e4000127601146d000013011de46bc00012695eb46ac0001362a174698000128ff4646840001369942467400013b2d8e4660000135aa32,
  0x50e00000534beb50c4000056be2650ac0000557d90509400005730a4507c000057d22850640000576d30504c000059145a503400005a77c0501c00005c81d7500400005dc8624ff0000059e55b4fd800005ecef04fc000005ef4264fa800005f1dbc4f90000063b7304f780000651e4c4f600000637dd54f4800006484f14f300000677dfd4f1c0000642c004f040000682d024eec000068f6444ed40000697e4f4ec000007146b64ea800006b24344e90000075ac194e7800007209494e6400007566394e4c000077dc494e34000075bcd24e2000007809dc4e0800007769c84df0000078429e4ddc000078b8484dc40000786dfb4dac00007de6ca4d9800007fa10d4d80000080d2684d6c00008264df4d5400008300554d3c0000870aa54d2800008a672f4d1000008dec364cfc00008ce2064ce400008e5e024cd000008e37d04cb800009190754ca40000979f8b4c9000009ce7644c78000099a3124c640000a226494c4c00009bb5a24c3800009a5b574c2000009a214c4c0c00009918bb4bf800009e27604be000009ca2cb4bcc00009db0754bb80000a389c74ba00000a1fb654b8c0000a69aba4b780000a7d03b4b600000aa1d5a4b4c0000a8d87b,
  0x57700000258e825754000026534157380000264da9571c00002728345700000026cd9956e40000285c4156c800002a2a6d56ac00002c07fc569000002bae8d567400002e8ce8565800002d9396563c00002d487a562000002ce8f2560400002cedc055e800002f4ce355cc00002ec4b455b400002f576f559800003043be557c000030cf395560000032dd685544000032da0e552c000034077455100000346fd754f4000035007b54dc000035cd4a54c0000033e8d454a40000342735548c000033f661547000003461045454000035e993543c00003547185420000037269454080000371bd053ec000036a5ae53d0000038642453b80000393749539c0000397d2f538400003a85f65368000039d75d535000003bbd94533800003cb744531c00003dd1f5530400003e3ea452e8000040b47c52d0000041c37052b80000409c9e529c00004279ae52840000444f1d526c000044a2645250000045b7b05238000047250f5220000048c0a8520800004b126c51ec0000486ee751d400004ceaa551bc00004c680f51a4000050c0e3518800004fc539517000004fc9a1515800004f8f89514000004f9c165128000051018f5110000051ad9f50f8000051eac2,
  0x5f2c00000e25ea5f0800000e4dc75ee800000e327b5ec800000f0e8e5ea400000eda155e8400000f18895e6400000f285e5e4000000f49c35e2000000fd01f5e0000001032285de0000010aeb55dc0000010d84d5d9c000010f7c95d7c000011d5be5d5c00001224a15d3c000013265c5d1c00001323005cfc0000138ce45cdc00001357dd5cbc000012e73e5c9c000013b2c75c7c000013dd975c5c000014404f5c3c000014aed95c1c000014fb9b5bfc00001534845be0000015bfb35bc00000150b655ba000001541735b8000001589375b60000015c7425b4400001619755b240000166d505b04000016d2db5ae4000016af3a5ac800001765ef5aa800001760675a8c000017bd435a6c0000182e745a4c0000188d095a30000018c35c5a10000019a66659f4000019db2f59d400001a7fd359b800001a4f7a599800001b0812597c00001cbfee595c00001b3d94594000001c2e04592400001ce295590400001db4f358e800001d798e58c800001eacf758ac00001ebfbf589000001f0620587400001fd01e585400001fec25583800002050c1581c000021065c5800000021fa2c57e4000021edc257c4000022f40457a80000239a7c578c0000246b12,
  0x68640000042674683c0000043209681400000463ba67ec0000048a8967c4000004b54d679c000004d8f56774000004ce08674c0000050566672400000519e866fc0000056b3866d8000005687b66b00000056f666688000005606666600000055553663c000005ab1c6614000005bcc065ec000005b78665c8000005fd7865a0000006040b6578000006226b65540000063909652c000006446b65080000063e2d64e0000006570e64bc00000685f8649400000699bf6470000006dd09644c000006cee964240000070d44640000000739ce63dc0000074b4863b8000007ac8b6390000007d4c5636c000007f3b86348000008106d632400000824a163000000089a7a62dc000008c36a62b8000008e2f76294000008dc486270000009109f624c000008f49b622800000935b76204000009820d61e0000009a8b961bc000009b4886198000009f3fb6174000009e74c615000000a0d4c613000000a6bcb610c00000a7d3160e800000a8a7c60c400000ac63b60a400000b0689608000000b0948605c00000b7364603c00000bbabc601800000bff485ff800000c5dce5fd400000c80e55fb400000ce18f5f9000000c99705f7000000d07855f4c00000d653a,
  0x739c000000f03c7368000000f4f57338000000fb2c7308000001021272d800000109d672a40000010f11727400000117fb7244000001143272140000011e2471e40000011f0471b4000001259571840000012daa715400000135367124000001450470f40000014bd970c4000001569a7094000001596570680000016bcb703800000172b470080000017b306fdc00000183cb6fac00000194d96f7c0000019d196f50000001ba4a6f20000001bffe6ef4000001cb286ec8000001d1516e98000001e0f76e6c000001e5eb6e40000001ee146e100000020ee16de40000021edf6db80000022df96d8c000002241b6d6000000238576d3000000238be6d04000002456b6cd800000251cd6cac00000266286c8000000271656c54000002809c6c2c00000283e36c0000000297206bd4000002a3066ba8000002ac116b7c000002a7a56b54000002b8146b28000002c0966afc000002d5ea6ad4000002e8506aa8000002f4b36a8000000307ac6a5400000312886a2c0000031da26a000000033abd69d8000003376f69ac0000035be469840000036b98695c000003908869300000039d246908000003a8d568e0000003c03f68b8000003d084688c00000404ac,
  0x818400000023aa814400000024398108000000264e80c80000002759808c00000029ae80500000002a4480140000002b7d7fd40000002e517f9800000031447f5c00000033167f20000000333f7ee400000035147ea800000037837e6c0000003adb7e300000003c187df80000003cfe7dbc00000040287d8000000042217d48000000425b7d0c00000044c47cd400000046b27c9800000047c87c6000000048e97c24000000498f7bec0000004a387bb40000004b7e7b7c0000004e2d7b44000000513a7b0c00000055177ad000000056bc7a98000000591c7a640000005c8c7a2c0000005f5779f400000063df79bc000000670079840000006ac779500000006d317918000000739f78e000000077a778ac000000784278740000007d8c784000000084de780800000086e377d400000089bf77a000000090e57768000000983277340000009a82770000000096cd76cc0000009d1276980000009ea47664000000a7b87630000000ab1c75fc000000b14b75c8000000b3be7594000000b62c7560000000b9ef7530000000be6874fc000000c68874c8000000cc337494000000d1d37464000000d7f47430000000dbfd7400000000e50a73cc000000ed58,
  0x933c000000031e92e8000000033792980000000354924c000000037891fc000000039b91ac00000003ca915c00000003fb9110000000043890c000000004709074000000049e902400000004ef8fd800000005598f8c00000005948f4000000005a48ef400000006218ea800000006658e5c000000066c8e1000000006ad8dc800000006f18d7c00000007298d3000000007778ce800000007698ca000000007b78c5400000007d08c0c00000008188bc4000000088c8b7c00000009048b3400000009828aec00000009cb8aa40000000a2c8a5c0000000aa88a140000000b5689d00000000b7f89880000000bcd89400000000c8588fc0000000d2588b80000000da588700000000e63882c0000000ea487e80000000f9387a4000000107787600000001082871c000000110886d800000011d7869400000012a8865000000012f2860c00000013cd85cc00000014628588000000150285440000001662850400000016d984c4000000184e848000000018f8844000000018d7840000000019c883c00000001ae683800000001bf383400000001ca583000000001cc282c00000001db682800000001e7d82400000001fe7820000000020df81c40000002230,
  0xaa8c000000001daa20000000001fa9b80000000021a94c0000000023a8e00000000026a8780000000029a810000000002aa7a4000000002da73c000000002fa6d40000000032a6700000000037a608000000003aa5a0000000003fa53c0000000040a4d80000000044a4740000000048a410000000004ba3ac000000004da3480000000051a2e40000000055a280000000005ba2200000000061a1c00000000066a15c000000006fa0fc0000000074a09c000000007fa03c000000008a9fe0000000008e9f8000000000969f2000000000a39ec400000000a59e6400000000ad9e0800000000b59dac00000000bc9d5000000000bf9cf400000000c89c9800000000d09c4000000000dd9be400000000ed9b8800000000f99b3000000001049ad800000001169a7c000000011f9a24000000012c99cc000000013d9974000000014b9920000000015f98c8000000017a9870000000018a981c00000001a797c400000001bf977000000001ce971c00000001dc96c400000001ed9670000000020c961c000000022c95c800000002419578000000025f9524000000028194d00000000282948000000002a2942c00000002c493dc00000002e5938c0000000300,
  0xc1000000000001c0780000000001bff00000000001bf680000000001bee00000000001be580000000001bdd00000000001bd4c0000000001bcc80000000002bc440000000002bbc00000000002bb3c0000000002babc0000000002ba380000000002b9b80000000003b9380000000003b8bc0000000003b83c0000000004b7c00000000004b7400000000004b6c40000000005b6480000000005b5cc0000000005b5540000000006b4d80000000006b4600000000006b3e80000000007b3700000000007b2f80000000008b2800000000009b20c000000000ab194000000000ab120000000000cb0ac000000000db038000000000dafc8000000000eaf54000000000faee00000000010ae700000000011ae000000000011ad900000000012ad200000000013acb00000000015ac440000000017abd40000000018ab68000000001aaaf8000000001b])

def y12 : ℕ := unpack 12 (concatWords [
  0x035000003765dd034c0000345ade03480000302486034400002c553b034000002a9a38033c000028ce6b03380000247dfd03340000245c170330000024ec45032c000023ec870328000026abd60324000024ef5703200000212072031c00002021420318000023650703140000239249031000001e40f1030c00001b17e10308000016f16a0304000013743603000000126fc402fc000010a5eb02f800000f28dc02f400000e59a102f000000d42f302ec00000c37eb02e800000c6cb402e400000c163f02e000000d2a3002dc00000bcac302d800000aee6f02d400000bac6802d000000be11102cc000009fbba02c80000087a6402c4000006db0c02c0000006352302bc00000596a302b8000004faa302b4000004b59602b000000421fd02ac0000041cc802a8000004118202a4000004596e02a0000003c7b2029c000003a9b502980000040c5a02940000035cdb0290000002c88d028c000002354f0288000001f9d70284000001b8f302800000019172027c00000161a802780000015c40027400000157c502700000015d1d026c0000012fe50268000001510b02640000011d620260000000e550025c000000b33f02580000009bad0000000c4d7261,
  0x045000034b2dc4044c000373ebf104480002eb7a0304440002b59ba604400002c9335b043c0002974d3804380002458868043400022763e904300001f2e074042c0001c1de5004280001c2a86704240001b6c573042000019ed7e1041c00018a34b8041800017520270414000165411b041000015f351b040c0001576988040800014e061d040400012f62a40400000125b2f203fc00012ccb6503f8000124ce4303f40001374d4403f000012879fd03ec000125f9a003e800015108d903e4000130f2e003e000011bbf9603dc00011018c203d800010c28a703d40001186ae503d0000129001103cc00013b64d203c80001050e1603c40000f8365303c00000f21a9a03bc0000ce1c2103b80000bc730303b40000a5cf4603b00000a10f6703ac00009816e703a8000090ad4303a40000860aea03a000007f0656039c00007ba8cf03980000768ccb039400006f10f803900000687a71038c000068837d038800006c6fe20384000068d2d8038000006a6ba3037c00007228660378000066ca95037400005f9fb5037000005eb4a1036c0000653f78036800006cee52036400005d9946036000005790f8035c00004e52920358000044f20f035400003b762c,
  0x055000086f6aeb054c00083ceae3054800086fbc2905440008a158d10540000853f910053c00085170ef05380008f2567505340008d8ffc6053000084e0646052c000846fdeb05280008833cc005240009a166220520000972afa2051c000911180f051800087ef70a0514000813ee1c05100007f2f00f050c0007cd69e105080007bb0a6605040007e3848905000007ff9a0f04fc00089a695d04f80008a48e9504f40009655b8004f00008b5cf5004ec0007dac5df04e8000723b6f504e4000770613a04e0000773ca0a04dc0006a5042904d8000617016204d40005ff823104d0000589ff5b04cc000513ab6204c80004cb78a304c40004df0f5f04c00004af863f04bc000492d29004b8000457c6d304b4000439839004b0000417f04a04ac0003dcdfa004a80003ca8b4504a40003c7fe6f04a00003a99477049c0003a173be04980003883ac80494000343b9b20490000321d11c048c000329d155048800032e4793048400032ca15404800003610315047c000335df4e0478000324bc0f047400034477f004700003a559ca046c00036b5b9d046800032efd1004640002f162d304600003019a4e045c0002e16dab04580002f0265c0454000320aa74,
  0x06500014aa9cdb064c0014ce9b880648001623bf3106440014d981d3064000153a492a063c001459afff0638001645352d06340016d1ef85063000162b822d062c0014d067f106280014bc33480624001556bff506200015b37f52061c001666a6470618001896051406140017e36acc06100016955592060c0017a4fb980608001536539006040014e71efb0600001428b23405fc00143a27b605f80013e4d85905f40013924e0a05f00014798a1705ec001378b83405e8001433268c05e400154af44d05e000165808ab05dc00171decc505d80016c0888e05d4001831f15a05d00015a50d1e05cc001423db6c05c8001303264205c4001311e65c05c00012ccef4305bc001378d2cd05b80012ee21a805b40010711c9505b0000fbb81c205ac00100097e405a8000f04393905a4000e22b47f05a0000da5bf01059c000ca9f42b0598000c3bb54c0594000c2ade1f0590000c953594058c000c1c5e480588000bc632c60584000b6041090580000b3aba10057c000aeacbb70578000aa26fcf0574000a20c3dc0570000a096fbf056c0009ca7cd205680009f0e36805640009ba8a79056000097f93dc055c0009861b7a0558000923b2fc05540008d62846,
  0x075000322fb717074c002ed58d650748002eb1d8650744002e77280d07400031386bc4073c002eed0c420738002fc6f6d6073400311ebe7c07300030d12287072c00339a40e507280036e11956072400365e8c5b072000373aeead071c0037d059cc0718003a435a79071400391b4f1e07100032342bbd070c0031749bf1070800302d9cab0704002ba06d7f0700002d0ba65606fc002d08655706f8002ebd1f2d06f4002f860df206f0002eee453706ec002ac8c62f06e80028a367db06e40027506d4806e00025b2f25b06dc002769367206d8002582ac1606d40022c4280e06d00021cfd99a06cc00216de11b06c80020824e2f06c4001eb5a4af06c0001e844d3206bc001ec2df6506b8001d830d2406b4001f2233ef06b0001db6657a06ac001d1ba42306a8001dffe28306a4001c0d71bd06a0001b8543d4069c001b8c7b600698001b1607ca0694001a7fd0ad0690001a593505068c0018f1952006880018fa259506840018e840ac068000182beb2d067c0018de9a9206780018a28beb067400177ce3b00670001826c40e066c001729407606680018750fe406640016e4c4ba06600016077ab3065c00160b44dc0658001554971f0654001457e9fb,
  0x085000411fa499084c0040dcd3790848003a7d3e4b0844003e27ea1c0840003d9885e7083c003cdcff7b0838003b236f910834003c59b4240830003808da24082c0039d15a6b082800386949820824003942a7110820003800a721081c0039a2352f08180037a073bc081400362a4a41081000393bc684080c00386f3320080800348155600804003914a49f080000369c337607fc003610e63107f800369d18a207f400359b7b1207f00034f16e8c07ec00341eae8607e800324e4ecd07e4003185785607e00033daf61307dc002e9ce39707d8002f06cdec07d400316d3da607d0003151371707cc002db420d907c80031e04d1f07c400338c73a907c000314ba40707bc00303fd75f07b8003068a4be07b4003038119a07b0003113f09407ac0034c1c8b807a8003722579707a400332229f307a000326c8e4a079c0032beb15c079800319719e30794002f74c8ef07900031dbbcd1078c003207ebad078800329141f907840034be725e07800037e9f260077c003a2538870778003953aad407740038166dc40770003449e97d076c0038e62adb07680032d5c74a07640034210b1107600031d13197075c0030b988bb0758002d2144170754003008690b,
  0x0950006c7966c0094c00637001d10948006c09418909440060c668d009400068d5d184093c0065298bd60938006d78760209340071cff1a10930007207682d092c0068aca3a90928007cb0747109240076ab8c720920007403fd5a091c0075e32ad409180074c11fc40914007d405cd3091000823a3a22090c0079fb388a0908007820c43709040073eb93f709000075f65b7008fc0067c65f2a08f80066204f1208f4006bd2300408f0006330579008ec0066ec2c1d08e8005f2da55808e40065303c0608e0006656414308dc0060ae6ed008d80069bd1a8508d4006544154708d0006a72603808cc0069eae7fb08c8005b219def08c4005bebf36d08c0005ee64e7808bc005429a80208b80053ec5f0f08b400542dcb3208b00056e2725008ac00550e4c4808a8005894b9a808a4004cd5824608a0004f746c49089c00499340110898004f4b2e790894004795b1400890004aabc2e1088c0048bc5b9f08880040c5b7b608840045e55e0508800044e48d10087c00443f3ab10878004437d946087400437aebbf0870004508d057086c00444d14060868004748363e08640040b43d450860004088fb41085c004133316c085800426812180854003daeb4f9,
  0x0a5000619a28aa0a4c00604596980a48006a75ccd00a44005faed57c0a40005fca10a70a3c00606b772e0a38006952cfed0a340062cbc1c20a3000654806cc0a2c006c080ca00a280063ce3fa00a24006908eb140a20005ee122220a1c0067854db00a18005d65bf8f0a1400689502aa0a10005e2bb9cc0a0c006aab2fe30a08006e8e02cf0a040065131dae0a00007441b8f209fc0070b9a4c709f8006cc3775f09f400706aa63409f00061cde3d809ec0068bbb8b109e800686eab4e09e400648e085109e0006587854009dc00684b7c5109d80070e6459609d400644dc0bc09d00066a3319809cc006709cf3209c800663c389209c40072fd80fb09c0006cf3280609bc0073bd7ada09b8007cbe668609b4007567d51c09b00079dd38c409ac007f6e704b09a8006f2c24c909a400764030ec09a00074359591099c006e52689c09980078b6b5cf099400758e7ee70990006578e673098c006d87dcbb0988006e5f1af209840068eef7660980006937058f097c0066257c3809780063bc2ff9097400666c9ac3097000664c9b42096c00669334a6096800644c18a6096400651bbe840960006d0efb90095c0060ff9fc4095800623cb3d7095400637a6ba6,
  0x0b50008ceff0b40b4c007ba85c9d0b480088d64b420b44007a2a18160b400089a59bfc0b3c0076b29b050b380089b802660b340076c12c6e0b3000801912c30b2c00773ab6590b280080f01d540b240080768d480b200071dfd3930b1c007f5fae7b0b18007f0a08f00b1400776331490b10006f4885ea0b0c007d1084b40b0800777624db0b04007a505f4e0b0000761cfc370afc0075c702d30af800742383f70af40073b112170af0007a0041b80aec006c4022600ae80071f7b0a50ae4007230e9960ae00071c002350adc007285d08d0ad8006cd5b0980ad40071c72fc60ad0006d3c45980acc00794abc4e0ac8006f6f3bef0ac4006b870bf80ac0006ba2f6340abc00780ff5100ab8006c3293a00ab4006baf3fe60ab00076bcf8740aac00692079ea0aa800722ebd290aa4006bd8d6070aa0007754d7420a9c00659a4f510a9800715d7e4b0a940072e94e3b0a900063237d6d0a8c006f3a88cb0a880070ac23a40a8400691b509f0a80006bf689bf0a7c006edee51c0a780070b22de80a740061e009b80a70006a8575ef0a6c006540c2a10a68006977aa0a0a640064ba19d30a60006597a74e0a5c006267de8e0a580063ecff320a5400613a4bd7,
  0x0c5000b3bf3fa60c4c00ba7a9f1b0c4800b8219c390c4400b4dd88100c4000d2135fd80c3c00b56189780c3800ae6faf300c3400b2a45d490c3000aaaa1a450c2c00cffb60b50c2800b1ae47b70c2400b97275ef0c2000ba4946aa0c1c00d3195cf70c1800b356fb4f0c1400c8f9c6150c1000bc126e5c0c0c00b93123bf0c0800d57148e60c0400b885f42b0c0000c884d7080bfc00a5d85eeb0bf800b1088bf20bf4009e5f17570bf000ae8a49190bec009a35e3fb0be800aaac9c280be400ab39cd050be0009194c0390bdc00a3f433960bd80094158d7c0bd400b0c33cee0bd000a67fd1a80bcc00aa6b47540bc8009b4b377c0bc4009eef78da0bc000a13182510bbc009a7e55ac0bb8009b7b246f0bb4007b79dcc30bb0009649ab090bac0090d5e5460ba80091eabb7a0ba40093d8f93a0ba000928acde40b9c009143bcbf0b9800869a36770b94008a90853e0b90008483cb420b8c0086b96f710b88008248218a0b840082944d0f0b80008126a35e0b7c00941afb6b0b78007996661f0b74008015e0de0b700082bcc7ed0b6c007bf85a350b68008ef3f5f60b64007e1299590b60008608d22a0b5c008e6f59640b58007d9d2bbb0b54008090453d,
  0x0d5000cb626eee0d4c00b07de1d80d4800af3a03620d4400b2f7f0730d4000b2d6e2ef0d3c00b0dcad7b0d3800ae5eee720d3400ac619ca50d3000cc4c51740d2c00ae2805740d2800afd085ea0d2400a79ac0c40d2000d185d9ee0d1c00a1f4b9f00d1800ae1ca25f0d1400a78a1c4b0d1000cb4812370d0c00ab8561b20d0800abe0e3940d0400c908be7c0d0000aa6f0e530cfc00af2dd1950cf800cbcdc47b0cf400ad8a700e0cf000c6cd2e6f0cec00a9de9ba40ce800a8eaec120ce400c26768540ce000ac9384190cdc00cafae70b0cd800af9ef3fe0cd400c77bed760cd000d6b4ce160ccc00ba60c9ac0cc800d4f9bced0cc400b205b09f0cc000d6b999180cbc00d628b1f10cb800c316c4b30cb400ef64cd5e0cb000dfa36f510cac00c0ce8faa0ca800dc4358f70ca400d829cede0ca000bdc97abb0c9c00de272a300c9800d892fd630c9400e1016ce70c9000e8cd3c870c8c00d104a3c40c8800f08ac9b50c8400f673d2990c8000e6433e610c7c00e48ed8150c7800e4498a2e0c7400e25202b10c7000d4070ad30c6c00daf5748f0c6800c574be420c6400c68ca5810c6000c4efe0040c5c00bea727750c5800bea751700c5400c54246e4,
  0x0e5000aa160dbc0e4c00abb969aa0e4800ae6a4cc50e4400c5b968db0e4000a1fce1540e3c00a541faae0e3800c61d467d0e340098420c3b0e3000a04517fc0e2c00c0731d200e28009c0939950e2400a06859a90e2000bab657ae0e1c00a234235a0e1800bc6d7de90e14009eeef1690e1000c4c00a660e0c0094fb1ae10e08009f100ce00e0400bc42a5cd0e0000a14c689c0dfc00c5283ba00df8009cd718e50df400c2f8d7d30df0009aea0a4a0dec00c77e69ba0de800c4e60c810de400add0b4590de000c8eebb020ddc00afccdab40dd800deb0c73f0dd400d31cb83f0dd000adea68d50dcc00dbdbe0b50dc800e39af2590dc400bfd2b3f80dc000e75529e20dbc00df03f2ad0db800b35060d60db400cdb431f60db000d39073dd0dac00d3ff1c340da800a451ed2c0da400ca1c5f020da000c85177180d9c00c838e5dc0d9800af1858c20d9400cf05f20e0d9000d0294e680d8c00d4a767200d8800cb1a13e30d8400c1e3e8160d8000b8b2307e0d7c00bcd4d0540d7800becbbd8f0d7400a2ed2d510d7000c0a897580d6c00b4a03aaf0d6800b462d42e0d6400b74920480d6000b4e610330d5c00b03146f00d5800b1c162980d5400ac5d7ce3,
  0x0f5000b14df6680f4c00883b03800f4800af4f4eac0f4400898b36940f4000aec28fdd0f3c00a38b055d0f380089278d250f3400aa2b71870f3000ac1086340f2c00839b05310f2800a9a9ff520f24009de431590f200082f2b1ef0f1c00a64f88770f18009c4caa360f1400844f74da0f1000a82147a70f0c00a6af49a00f08009d1c5d390f0400832901df0f0000a6190da90efc009c04bbf20ef800a39c51200ef4009aed3a540ef000825eebe70eec009a65fba00ee800a64211040ee4009c5ed8280ee000a6e19f040edc009e1f66460ed800a7ec01d40ed4007d408b620ed000a91e2fd40ecc00a5f9bfce0ec800af4ca83e0ec400a4aee74f0ec000a25784f70ebc00ae66b3350eb800a2e83b7e0eb400a0eca7a50eb000a22d44c20eac00a6fb45c40ea8009bea8d570ea4009a88e9cf0ea0009c72325f0e9c00a6730d0e0e98009dc872b30e94009d28512c0e90009d79d1220e8c00a8ff080b0e8800a0b760480e8400b87f61330e8000a9f330860e7c00a27641e70e7800a6627c370e7400aa2a182d0e7000ab9151830e6c00ab2e88e10e6800da9881e20e6400b264daaf0e6000ad771cfe0e5c00aef46ff80e5800aaa7df8f0e5400cefedd1f,
  0x105000a5cc11c4104c00a5846b6b104800a721045c104400a40b1d4e104000a7ec1179103c00a3bf7d7110380098e2d720103400a40a1ae3103000a507b455102c00a802bb46102800a3c31fa0102400bf855436102000a7920d5c101c00a444c7bd10180096416ee1101400a3c48b74101000a2e73bc1100c00bd028c45100800a3e4af2f100400a19f75f110000098dca7ba0ffc00a49251ae0ff800cd07a19e0ff400941b826d0ff000a53affe70fec00958de7bc0fe800ce5693070fe400931305110fe000a69ec6db0fdc00929760500fd800c9803a850fd400932ba4b00fd0009fffe5bf0fcc00bc3fc6400fc80094f425e70fc400a3e26e5c0fc000bfdf49830fbc0092f165a30fb800a67700950fb400be6a57c30fb000967547f90fac009eeadc390fa800b9ed8b0c0fa4009427e9490fa000b95012bc0f9c009c832bc10f9800905cfed80f9400b7b642b10f9000914b96fe0f8c00ba075dd50f88009c35c6480f8400bce1f1ac0f800092294f9d0f7c00be02e5f20f780094f652ab0f7400ba9919380f70008f4cb2a00f6c00b9391fc20f68009013c0ae0f6400b87f034d0f600092da699c0f5c00bba9b2440f58008d7e59f70f5400b4df27b9,
  0x115000cd8d8789114c008e65eb5e114800cae7bafd1144009fff7a23114000c83ab503113c00c68b58e611380099f5ae7f113400c7640419113000b31f45e3112c00986583bd112800c6563f58112400c7afefb511200087569907111c00c61a0463111800c8a0a3fb1114008cc5284a111000c9c774a4110c00c6b21f4811080087601423110400c7f812d2110000b236a65410fc00c176b95410f80097a5b64d10f400af88206e10f000c183153c10ec00b19072a210e80096fefa3010e400b0b32dd810e000c290927010dc00b1dfce7f10d8008466130610d400c20dc89910d000b1d6e18210cc00bef6ff7f10c800b0b0159d10c4008375a22e10c000bd1c6fa410bc00aafda11410b800ac92392810b400bc98744610b000ad41d8fd10ac00adc1825d10a800832692a910a400baf7291510a000ad6fd383109c00ad1b14fc109800aa9dcda5109400ba60f6a8109000abb1faad108c00a931030c108800a9b3a8a7108400aa7e380f108000a9a0472c107c00a8577281107800a83613c6107400a7f59f6e107000a70241f2106c00a67b4bb3106800bb843d5510640090b5a22b106000a62050f4105c00a66120c0105800a6471fee105400a6673f0a,
  0x125000c0c3511b124c00f0deb339124800bc5a712f124400bb5bceb7124000bb2c6824123c00a5c60d29123800fbecfc5a123400a3b3ffb5123000b982d13f122c00b6dcc8ec122800e308686c122400a0158c07122000b58bf776121c00e90fa41d121800b807498c121400a487768b121000ba72abd0120c00eb0e7262120800a3ad5e5d120400a6fb11dc120000eaf4ff7311fc00b5e1eff811f800a180d5ba11f400e406b65811f0009b4c202d11ec00b26590a911e800dbd9d70411e4009cdbc01511e0009926d81211dc00d988eef411d80099b9b34311d400d7ac6bb511d0009897205f11cc0099cfca8111c800d849172911c40097a1c16b11c000d91e058e11bc009a342aec11b80098c52c4111b400d4d1d9ec11b00095bce10311ac00c430ca9d11a800940f47a011a400d63336d311a00097de0103119c00c2c2d7ad11980097f0236e119400c822508c1190009969a533118c009b36d406118800d6ad14b911840098e93633118000c707b7b0117c00c694b1681178009bd5acf0117400ca54d0d41170009cde7016116c00ceee0b39116800a014b5cb116400ce23fb491160009d689646115c00cb5f8f351158009bff6e19115400cda43036,
  0x1350009f1e2f19134c010d1ebd98134800edfd4400134400f8ea592013400100f3c42b133c0102666465133800fb8544eb1334010236610e133000f772492c132c00f6358765132800f566952e132400fcf5d0ef132000869c7802131c00fbefdc9d131800fd5eafc613140105444eb11310010b01a309130c00ea6ce65d13080112ffb5f7130401147eca791300010417de0612fc00e2f5f7ff12f8010020a05d12f401013bd55b12f000e2d1175e12ec00f4db839012e800d6c1862812e400f1cc045c12e000cf6fc65912dc00e650fc8112d800cc12492612d400e07226dd12d000cd15238e12cc00e3d627ea12c800c9fd1f7912c400c712d3f512c0012d84a3a012bc00c1c50a7612b800c58139da12b400c6f38af612b000dd956b1212ac00c90e46cf12a800c5349c7412a400c34fb8a812a000d7b5dad5129c00c47e82f6129800c23954ff129400c30c26c712900113b579dc128c00c8d5f888128800c83e94d2128400cc79dd0b128000cf796758127c00cc54248f127800cc0eca87127401167db69a127000ce635bc6126c00b69cc50d126800d0b9046f126400d53facf31260011cf18099125c00c899c4e3125800b3a8f7d7125400c534104b,
  0x1450014ad4a21f144c00cddc347214480156992c221444016691c175144000d9a18a93143c0159ff42981438013d455442143400cfd245dd1430013bb6238b142c00cacc80311428013ceb4069142401219f2449142000c871cd96141c014ab2d20e141801272cce3f141400d3e90d1b1410013e8490aa140c011c08b267140800c14a7a211404011303aefa1400012f4bcd9513fc0114894cf513f800bd439a6013f40107f4c48f13f0010c6a7c8813ec00b9333d1613e8010383257813e4010193e95113e000b3308ab513dc010064f94813d8010763f35013d4010694722113d000b4257e3a13cc0102ddcdfc13c80105c2ff4813c401000ba6bd13c0009b000e7513bc010191bd1213b800feda982613b401002f044113b0010601069f13ac0091fbdc4e13a800fcb4e40c13a400e623e5f813a00101970e14139c0099c6844d139800fbf62db813940102b25224139000ec01e497138c00feb99504138800e9803c32138400b1a9bb54138000e83a376f137c00e7e086f2137800f6a85bdf137400e5f72e58137000fbef4cc2136c009684c84f136800ee7ded44136400e744bdbc136001048c2f72135c00ed3895c4135800f582608a135400ef0ae2a1,
  0x155000f463e58f154c00ab7bad4c154800a7134a5e154400fa5c72ed154000abb168ec153c00fbce1210153800ae2fd82a1534009bf5bc0115300106b31c3c152c00b6c8d3da1528010910c7f7152400a66b97a4152000bba821d7151c010cc84a9a151800a1657d2515140109c3224a151000adffd07c150c00bf1048af15080119b4aa0f150400b7d1769b15000117f2bd0214fc00c61c949c14f8011039d14114f400bd66cbb614f0012102d79414ec00aeb939fe14e800af9d278714e40114caf80714e000d096729214dc010de1837014d800b651f5fa14d4011a4c442c14d000c0a058e814cc012c8368cc14c800c8be288a14c4013804112c14c000d6811b1414bc013ec739c414b800d56581eb14b40113db5a9f14b000ccd99c2c14ac013f847dad14a800cf2d184414a4011c3f43fc14a000cc37a947149c012db4e889149800b46fcd6014940127c4393614900117846133148c00cbb8f1521488011c98c02e148400c9f7ab07148001197697f0147c00d11151a81478011b2638fd147400d5e0fa011470011e09a717146c0125fca668146800bdf0062714640130b29d41146000df0c7aff145c013c111cec145801476dd325145400cf86297a,
  0x165000ad8dbea7164c00a7d4c1f8164800a93f9676164400ae004cd6164000a94845ec163c00f728a1fd163800ac00fe95163400a6d10c44163000a631e57a162c00af6fd88a16280100a7d2ca162400abd9b764162000a1fc311a161c00a79a8e75161800a2692c96161401005a05dd161000ad0ac992160c00a351db46160800a5dbd32f160400ade296ba160000f22d58c915fc00af84aad215f800a56163ee15f400a631282715f000f3dea5e515ec00a628b0c015e800a67c525215e400a55d44ce15e0010d8ce50a15dc008fbb05a515d800a58f0de415d400a739b5d815d000f8dc3f1e15cc00a8bbe3c815c800ac369ee415c400a7f6499215c000f5044f8915bc00ae3512ce15b800a7a5543515b400a169c97b15b001036dc0bb15ac00a24d0b7115a800ae87cb9b15a400f986cdf115a000ae381fa9159c00a1fbae7b159800ff506b5c159400b84e6507159000a5f2b85c158c009f803fd5158801015454f3158400b45c85ce158000a8913e86157c010163f8e3157800af630ba1157400aac10323157001087b6c1a156c00a9856713156800abddee4915640105142f0a156000a88a4a5b155c00fbb3661f155800a7e8b3a2155400a662245f,
  0x175000b9ec443f174c00b59bc2db174800b9460866174400c0fc9411174000b4cc27e4173c00c2bd8304173800bfd602f9173400cb3a719b173000c05c9b57172c00c3d3175b172800cc78df92172400b94c6504172000c0f62e0b171c00d522bf34171800cc06a75b171400c1b9ac46171000cf475307170c00bf6df3c4170800b9f4b9de170400b8679193170000b502fccc16fc00b32debc316f8011708db6016f400a70f6b4916f000b5810edd16ec00b56e0a6d16e800aef2ee3b16e400ada9061e16e000b447761416dc00b680744d16d800b095c78916d400bc52257616d000aff93d9b16cc00b5e6437416c800bc6fe2d716c400b587921f16c000ad6be05316bc00b337237916b80100b4ba0916b400a993e92616b000a8256a1216ac00a7ed120616a800acbd8dc016a400ab5cbccc16a000add901f8169c00ad04c69e169800abdbb15b169400a5731bde169000fcb52417168c00a7a3963d168800a130458e168400a7b656971680009fce56f9167c00a88915ea167800a01874aa167400a7ebc59b167000f0f8115f166c00a6b39c4b166800a2818fea166400a9df21cf166000a3ab8cdc165c00a337f1e6165800a61d3986165401050caa83,
  0x185000a4f214c8184c00a1e84ef9184800578abc53184400a128857c184000a630772a183c00a9845234183800ad80f23818340054ad1e22183000adff98e6182c00b0f58b6d182800a482d32d182400b6e5b930182000b876e82d181c00b7de676e1818005adbd46c181400afab0e91181000bd8ff377180c00b769cfc4180800b64002cd180400c01c7e19180000cf1d456017fc0060640c9b17f800cb1d954e17f400c7faddf617f000c6236f1617ec00caa3ff0f17e800b92820ff17e400c8f02fb017e000c32c2dc117dc00bec29f4317d8005f1675ae17d400c7212b7917d000c9cd817517cc00c82b5c6c17c800d375708017c400d89958bb17c000daf0a0cb17bc00eb2f024b17b800d6f32c3d17b400d94ff72817b00068ec3c5017ac00cfd920b117a800cc826e3117a400e032ef1717a000cc53c665179c00c9710bc4179800c774d12a179400d46fdfaf179000c24e0e26178c00c2205834178800b3d0a49e178400c5d5df04178000c199dbd3177c00c3923a56177800b3d50d70177400c5b7730c177000c0b51125176c00578fee57176800b8cf9e74176400bd64be49176000bcfadcb0175c00b75fb96a175800bc710165175400bdb9484b,
  0x195000a92bce77194c0057999010194800a80751651944009dd5aaa11940004e151e27193c00a886e0a91938009c2c73bc1934009c2596e61930004a75e26a192c009d1da353192800a1dfdccd19240051399320192000a127e149191c009e97385c1918005034a7f01914009a94e5bb191000972e5b41190c009bbd0b431908004ce83c05190400987baf9b190000a16c6a3c18fc004aa56b7218f80099344de318f400985e77b118f000990e57b418ec004e67c4c818e8009b1567c518e4009be1a6ad18e0009ade585418dc004ce802f718d800a08df88218d4009e388fec18d0009cb50b6718cc004da350d918c8009f057a5118c4009f1544e418c0009f9b8c5d18bc0053d7df5618b8009cd1538418b400a1cecc5718b00096ee619d18ac005427a58a18a800a02e601018a4009cc48af718a000a0a9b1a8189c00a7bdde5d18980045a4058a1894009db2e18c189000a1a3248f188c00a1c116f81888004fff341d1884009f479c51188000a46559f0187c00a2c6c7401878009e36dfc518740054a89644187000a6dc5636186c009fb41336186800a605aefb186400a9fef35d1860004e758cb8185c00a8d6ffd7185800a85c23a2185400a7c86826,
  0x1a500046d2ae521a4c008f7e211b1a48003f58723a1a44008e9babd31a4000922b85061a3c003a1787d71a38008f2a52721a340046c113c41a30008b297e4b1a2c00489c2f2e1a28008a5c1a271a24004930c5121a2000919460ed1a1c008cd5a8131a180049771ebc1a14008d417a381a100049ffa0f01a0c008ffcc1081a08008b013e191a04004b02e96a1a00008f0d829519fc0049b700b019f80090e0b3a419f4009be495e219f0004cb41f0a19ec009516c0e219e8004d6c1f1c19e4009a0b346719e00098ad22ee19dc0053e76bff19d800a66757d619d40050349d4019d000a377b33f19cc00a03419f119c800551d434719c4009fea8b7119c000558cdbce19bc00a495e79f19b800a8c3acdc19b4005a55a62919b000b1ed9e8519ac00b2120b6d19a80050f6713d19a400b5b94bcd19a000a4f2fb68199c0053861c2d199800aaa8c70f1994004fcaf8b6199000a891fd7e198c00a53c43dd198800564b1461198400a5408ab41980009d47dd72197c005589692e197800a1ea09b51974009ea3061f19700054bc1333196c009fd4a8a2196800a4b01a6519640052d6b528196000a81e3ea1195c00a332d17f19580058780c5e195400a5c4fbf3,
  0x1b50003e70b7d11b4c007ed1f3831b480040c9d1db1b4400800fce821b4000418343ca1b3c0083d9a4771b380040d237ac1b340082b003c21b3000419513f91b2c004083a6651b280085a4ccb81b2400419986511b200084e51d4f1b1c00430559581b180086bc72661b14004410a4121b10008ae2cf861b0c0045f189a91b080088c434951b04004915393b1b0000813d7b181afc0049179d231af8009119cb901af4004a5be3ed1af000918822201aec0048083abd1ae8004af249ab1ae4008e54b7d41ae000485726ee1adc009011dd561ad8004732be8c1ad400880475951ad0004886f9161acc0090175b5c1ac8004a6cc3021ac4009066efb91ac0004a78c09a1abc008a190e651ab8004891f0751ab400954937c91ab00048129d401aac0090a2c7801aa80049f751f51aa40085d2edfe1aa000910b03b01a9c0046962b5c1a98008ee9c4ff1a94004785d46e1a9000834680491a8c00451c46391a88008c578d741a84004513ba381a8000842f42231a7c0045527d941a78008874c9ee1a7400448af8d31a700082ae382b1a6c004463ded81a68008a81aa311a64008680c62f1a6000471dbca51a5c008d0386f61a580047b1a6221a540086b555e0,
  0x1c50004117cde01c4c00724e377d1c48003eb487d21c440039596a161c400077e2c3a11c3c0036d99cf11c380038379f9e1c340077c4bf7b1c30003a12c1941c2c00389ef9c41c2800786964a81c240039e70de71c20007b45400f1c1c0035819dc61c1800387bfd1b1c140071db1e011c10004191d67f1c0c0038a143071c080073ce8b661c04003f885afa1c00003aef487f1bfc0074aebf7a1bf8003a5d2fdb1bf4007c2acb221bf0003986834f1bec003c7d6f771be8007eaea7d91be4003b3f4eed1be0003bbecb241bdc0079a225dd1bd80043f0ab341bd400799fd5141bd0003da214cd1bcc003c585d7a1bc8007f57726f1bc4003c7f20e61bc0007844d64e1bbc003d4d0ada1bb8003c09cb7a1bb4007ecd93771bb0003c25c66b1bac007aaf34ba1ba8003b3f05871ba4003f20d0811ba00076d243d71b9c00455225361b980076e5f1661b94003faab5931b90007a0d4db21b8c003c793d4f1b88003c887cc71b8400787138e91b8000440245fa1b7c00790a45941b78003c957df01b74003f0e0d001b70007af676d21b6c00407de8661b68007b8998bc1b64003e2bcebe1b60007bcfacc81b5c003e787ef61b5800858fd5491b54003d738145,
  0x1d50003ad063811d4c007d0473541d480044f03dc31d4400416198091d40003d39ac561d3c007752b7ff1d3800422da4911d340041413d9e1d300038da4a8c1d2c007921a6b31d28004082001e1d24003801d23c1d20004129d5971d1c00776c27431d180041d51ce91d140037c139a01d1000403329df1d0c0078f84fa51d08003acd92491d040042ec24c81d00007c0824361cfc00387a23d71cf80042595fd81cf4003b55a0461cf0007daa443b1cec00440fd7251ce800375243251ce40078c9edf91ce000415b635c1cdc003824812a1cd800411adc831cd4006f294f031cd0003f7b8a001ccc00399e08bb1cc80077a38b671cc400402d6df71cc00037f2543f1cbc00787ed6ae1cb8003902d7981cb4003ee838191cb00036ea05561cac00763df3d91ca8003824f0231ca4003ff80c211ca00075acd91a1c9c00393756971c980037f69dd71c9400754922d41c9000407b54891c8c0037e232271c8800779f199e1c84003822c4ad1c80003745c5261c7c0078d2af2d1c7800405e4f691c7400387316801c7000783ec2f41c6c0037655ae11c68003a3fbf491c6400790fbbc21c600037ebafc31c5c0040abb7161c580071c128081c54003733b481,
  0x1e50003d762bc51e4c003d0fa8811e48003e23f1721e440030316ba41e40003d9d01421e3c00798f424e1e38003beeb0301e34003e243f041e30003e162d541e2c003e2156dc1e28003bd5c5791e24007b963c861e20003620e16f1e1c003a1f42411e18003cb4bcd41e14003c2a1e311e100077b2e7cc1e0c003afbc9111e0800354b0f4f1e04003d59a66c1e00003933769f1dfc0077b2ef421df8003ae9e82b1df4003c60ed1b1df000342473c71dec003d64e98e1de8007788c50d1de4003b701f7b1de00036c5128a1ddc00393ae59c1dd8003d3714db1dd4007a6426cf1dd000339fd6221dcc003da561161dc8003b45ea021dc4003c6592ab1dc00074d79d621dbc003ca9402a1db8003e16315e1db40035669a7b1db0007c5d75541dac0040814b161da80034fda9d41da4003dc3ed621da00040b624b41d9c00741cdc611d98003f04c1cb1d9400358996b31d90004039c04e1d8c00801d2ee21d88003594b6511d840042531a161d80003dd59a651d7c007e9a37181d78003e3190441d74003a4a5f161d70004189d7701d6c007b7933791d68003f1f33731d64003a55ebc31d600043545b9c1d5c00443b2d311d58008138a3bf1d540044f8c214,
  0x1f50003c3eefd41f4c003560b2941f4800371e5ffa1f44003cd05f201f40006ff6c2241f3c003b89ded21f380037077a3f1f34003885c8151f3000360ec4371f2c003da5869c1f280036cd3c071f240036ff14dd1f20003d1bd36c1f1c00380c19211f180070354e571f14003902858a1f1000387cfc001f0c00374929d61f0800384f00511f040038d2bfdc1f00003cc164b11efc00389f56981ef800719fdde31ef4003dfbf3341ef0003651b5921eec00393d0cd91ee8003a3d5e021ee40039ac37101ee000397557d31edc003cfa12971ed8007364e0ed1ed4003912dbac1ed00036df09cd1ecc003a8c92eb1ec8003a20469f1ec4003c5d260b1ec000399ab3ef1ebc00397e456a1eb8006dd4456c1eb400379558e31eb00039d23bcd1eac0039f526fb1ea80038a31f0e1ea4003872430e1ea000775a0a1b1e9c00375e46d11e9800388d9ccc1e94003ad2b59a1e9000394577ce1e8c0036399ac71e88003ae368871e840073da6a4f1e800038e51a231e7c003c68c36c1e7800377610021e74003ba61ba91e70003d3d44b51e6c007852f2c41e68003b7e95341e64003b201bbe1e60003f21a3021e5c003fabe4b71e58003cc775451e54007a8000cb,
  0x2050003462129a204c0032c9ce5420480034b4939e20440036a9284920400034fda030203c00342eecca203800351a2abc20340036deba1820300036c23cf1202c003237eeec20280036c71c15202400378289e1202000323b4d19201c0038c294c320180069ec7f9f201400371174bb20100037d47741200c0031867729200800365146b3200400373e6b49200000346baf2a1ffc00369e5ccc1ff80039dcc8a91ff40032d6c7f61ff00037cdc7271fec003519557c1fe80038462d671fe40038b694991fe0003368ce5b1fdc003900bcde1fd80033f2b2111fd40038bceb041fd0006cfb6d091fcc0034ce6e041fc80038400b391fc400344b972b1fc0003bc361b41fbc00381748631fb800354025601fb400383c158b1fb0003543d9d51fac003a665fe31fa80034d5441b1fa40035054f961fa000391a51061f9c00342641321f98006f480fc41f94003847f5121f9000350189e41f8c0039c170371f8800356164461f8400343a2dd11f800039a893081f7c00364bbb631f780037c900a41f740035a082de1f700035b1ff6a1f6c0039222e711f68006ec796581f6400376253311f600034c7acae1f5c003b82994e1f5800368206071f540035a82ead,
  0x21500031cc65f9214c00351767aa214800331a0f2e21440031c6c7c7214000322d955f213c003664333721380031d3f5712134003103e5fb2130003452905a212c0031540d622128003443eef1212400342e25d62120003107368e211c0031cdc58721180032012b3621140034a3c78e2110003402395b210c003272498e21080033b5966621040032b080432100003224090820fc0033bba30b20f800322d97c820f40031826c3120f000331a4e4a20ec0033ffb5c920e800331b618120e4003229f5f920e00031c45e4520dc0034d7ecff20d800328bba2420d4003296089120d00039e188a920cc002c4496bf20c80032b82d9a20c40032e6ab6120c00032ef6b7620bc00343fc5ff20b800338d6e2420b400333640a020b00033e1691420ac003391b6c920a80033e3858520a40033fe225720a00035818dc7209c0032bd4fa920980035cd6d79209400348dd0e62090003346d564208c00316700c620880034873f79208400360283e120800035c41191207c00341aee09207800345eeb7c2074003554d69a20700032caf6db206c003496785620680035a0c976206400353315d720600034bb3769205c00323e8326205800379cc966205400367bfa2a,
  0x22600031c991e0225c00307955f7225800311f526a2254002d14668e22500031a702f8224c0031ac0f282248002fde1b1b22400030ed1a77223c002df17ed522380032003df02234002fefdac3223000329349df222c002e1facd622280031c76250222400333306dc2220002df9a24b221c0032a9ad03221800304778812214003072bcc3220c00318d6e94220800341fca652204002ebcc502220000333a2ba721fc002fe8165021f80030fe571521f40032371d6021f0003534b6f521ec002eeb5a6721e800348ad99021e4002eb3097c21e0003429134d21dc002f43a7ef21d8003550d54c21d0002f5e949521cc0034afb5e221c8002f1dfe1e21c40033430a7b21c000318724ab21bc0032a120db21b80032f0065221b40032ff420321b000321d24a321ac0032b6c29d21a80031bf042d21a40032e5fbe121a0002f2eba5c219c0035e8f41b2198002f7cf860219400311e40d021900032f6af14218c003136e1932184003298f03b2180003326f976217c0033966d3821780033efee8721740030cd71802170003395e230216c002fa5196c21680036f7bb9c216400305e78b821600030e875ad215c00360daa672158002f3b368121540031d26e5c,
  0x2384002d3edb2f2380003157491f2378002f7269a22374002cfc56132370002deee6d9236c002ddb4a212368002f0f499c2364002cfac775235c002fd1013e2358002d8a17dd235400311c7f7d2350002a573664234c002e16b9962348002ffce46b2340002d8355bf233c00311355ed2338002c7b96a12334002d68919c2330003037d4af232c002db90d3c2328002f0d474e2320002df7e998231c002f5898042318002eaf41f223140031a500b82310002ea6c0db230c002fa4d9962304002fd411ef23000032463aff22fc002d1c167422f8003117654222f40030d5f95922f0003126c4a722ec0030dce32622e80030bafab822e000304ff5c722dc002e8537e322d8003144967322d4003003cd8322d0002e55b23722cc0033a91c3a22c800305ac31322c4003151b63822bc002d8d77eb22b800310f4ab622b4003117e56822b0002e5126d222ac00322332e422a8003073749c22a4002f42095f22a000315d9ea622980031324d9a2294002e7d2197229000323db8f7228c002e811c542288003299304422840032df51ff2280002f9325e1227c0033c0067f227800324ddc522274002dcbf5b1226c0031adbc6d2268002f953ead2264003268d11d,
  0x24b8002d89f66a24b4002b86bed424b0002a86270b24a8002d04eeb924a4002bd67c4624a0002d8969f6249c002cfe04cb2498002aa7e5842490002dab0c26248c002b20990a2488002aef97bd2484002dd8add0247c002b631e4a2478002b8776e62474002f3833db2470002a3b4cd12468002af453662464002b9fc84b2460002a8b3122245c002df3f0192454002c13840c2450002b5c8f02244c002c9baaea2448002b705a1f2444002e5e575d243c002c3a4f302438002b89f7e52434002eb2697b2430002c3282152428002b782ece2424002c4c31502420002bb93bc4241c002dd9c3362418002c4fd1e42410002d70c685240c002e19478d2408002b7e7dd62404002e6ee5342400002df78c8e23f8002e9ef8d323f4002ecffc2723f0002ec1520e23ec0031370b1623e80030f5cbe123e0002f9b236223dc002d269a1223d800309473ca23d4002f450dd323d0002fbba73b23c8003175c45423c40029d593b823c0002ffcbe5423bc0030b6109923b8002e67bd2723b00032917d1c23ac0031b9c8b723a80032fdde9c23a40030068d4623a00031d252b8239c002e7cd1c023940031c428e02390002ea6af29238c002f267c9e2388003109428a,
  0x2604002866b4ea260000278186a825fc00265ad72f25f40027d439b525f00027d3b8fd25ec002831987125e40027ebcdf925e00028af7c2f25dc002a6cb01725d4002bdd7da625d00028bb002b25cc002a7b23ae25c4002aebc38f25c00029d9290925bc002b3f02a825b40028a446c025b0002a78329025ac0028a6784225a4002bfec49125a0002880a972259c0028da5962259400288e7cf32590002ca7b18f258c0028a66f372584002912a1b425800029df1e1b257c0029a7d84f2578002a2b2f462570002a64d445256c0029e85ebf2568002c077e8a2560002abea7a0255c002b7ae1492558002becb6962550002bf8f5c7254c002dd9fa552548002ddc3c032544002d4f0659253c002f1f18de2538002deb62022534002ebac4a3252c00325e62682528002bf900e8252400303f737e2520002df274ba2518002eb939b22514002d4f28f62510002b3fd4672508002f27c03a2504002d71fe5d2500002ae0b0d024fc003097620b24f4002e21c6c024f0002b47c9b124ec002e086e9124e8002e3c9fe324e0002afc6cee24dc002cb2afe024d8002b74e99e24d4002d67791d24cc002eba3d8924c8002a96bf5324c4002d38d5e224c0002b1acd86,
  0x27680020a1557e2764002046ec8a27600022fa29a52758001d8a002f27540020a55505274c0020c780c627480021169909274000210a34ca273c0021b4519927340021113c87273000222c0d8b272c002069ec3a272400216d556527200021f104d527180021f48d732714002158f88d27100022284d3027080022925aee27040021cdce0126fc0021d9607726f800218d30d626f000229c65fb26ec0023d5360326e80021d0907326e0002256d6fe26dc00239e376726d40020c180b626d0002470664126cc002291be9326c40022eadff126c00023ec36ea26b8002241822426b400234d6c6d26b00023ee4afb26a800233aa1ba26a4002297b52b269c0022d77df926980025433fd9269400220f9883268c0022b9261b2688002415749026840023d2ada5267c00235159fa2678002332598d267000247d303e266c0024db265f2668002314051c266000252edca7265c0025a61407265800248f79fb26500024b1abb0264c00255e2dac264800251587d626400022edbf18263c00265b5adb2634002613c926263000268486ea262c00261b70d0262400267112da2620002859941c261c00263c16c0261400267a0c3e26100028152368260c0024b7bdbe,
  0x28e8001d41347928e4001d31bb6028dc001df5103a28d8001bfbf95928d0001ed5ec1928cc001d3bbcce28c4001e41854228bc001dfe7ccd28b8001e326f8e28b0001df6307828ac001df0b14828a4001c7feb6828a0001dd507272898001ccba5062894001e3d413c288c001c4bdbee2888001eaa00fb2880001d784fef287c001dd48e2b2874001e3423ab2870001d9b01cf2868001e3566352860001dc0cdb6285c001e2bd2ac2854001e5156632850001e0195512848001df4721d2844001d600087283c001edb51c22838001d948f3e2830001e2ad66e282c001f0aae3c2824001dd198322820001e7f92b42818001e4140d72814001fb3b2b5280c001dda53a82808001fa3f8cd2800001f3af2a027fc001feba40a27f8001eb7c27327f0001f85227927ec001f7479e827e4001e3f2d0027e000204997b027d8001fbebb9327d4001e7ea50927cc001fe63ea727c8001ef8b72f27c0001fd348f027bc001fb5461b27b400202935a427b0001f2a23ee27a8001f95f5f827a40020a195c9279c001f23cfcd2798001fdd17772794001fac69b6278c00209180c32788001fee80e12780002067af96277c001fdb109727740020624575277000204bd85e,
  0x2a88001b6cdb642a80001ab8c93e2a78001b3d9bc22a74001bd7416f2a6c001bec30c42a64001ae9d4332a60001b8e00592a58001c9165b72a50001c2337822a4c001ccaa7152a44001daf70662a3c001d40f24c2a38001d8b5a0c2a30001c806c2e2a28001cb3792a2a24001cf6d4232a1c001ce19fa32a14001d6f821a2a10001cc10bd22a08001c114b6f2a04001c85f97e29fc001cbd170729f4001b97e41929f0001cf34d0e29e8001b3a849329e0001cbc919a29dc001c2189ea29d4001c58f73829cc001c4b422029c8001b7a195329c0001c54688829bc001b68b86a29b4001bb132d429ac001c685b5a29a8001c04b8b129a0001c58ee2b299c001c3c4ca42994001b6cbd98298c001c01c1b72988001c7206722980001c5c1fc0297c001cb3a4d42974001c8cbc58296c001c340c172968001d5b95022960001de52326295c001c1996702954001d7c67af294c001ddef8832948001cac6e1e2940001e9c0d7e293c001de1d7222934001dcd0fa6292c001e4a48162928001e1d469c2920001dc029b5291c001d61d65b2914001cda59892910001ca3a2602908001cdcb7e22904001e8d8a7528fc001c26549b28f4001d449ba828f0001c6cb404,
  0x2c4800143f4a612c400014bdd1742c380014e9ca182c3000155d55a62c28001561a77b2c2400155525112c1c0014b426c72c1400158d5cc52c0c00159fbac52c0400159d39782c000015d00e802bf800161800bf2bf000163c85712be800163be5502be000167bc2b82bdc0015783bbb2bd400163f89072bcc00165b93372bc400164adf7d2bc000177657a22bb80014fc6a2a2bb00016c0ca662ba80016fc092d2ba00016613dcb2b9c0017bdccf62b9400172c75b62b8c0017fb601d2b8400173dc8822b8000177c314c2b78001704360a2b700017c8826a2b6800180a47d52b6400173c8d142b5c001802f99d2b540017567a1b2b4c0017db8fab2b480017c02fcd2b4000172b21e32b380017ca35942b3000173b3b632b2c0018352e152b24001706592f2b1c00186cc2262b140017580e512b100018aa916b2b08001804f61f2b000017c69f1e2afc0019445f132af40017cb741c2aec0019f369472ae400190b17a82ae0001907e0c52ad800194e3ba82ad000191b595b2acc001a0a83732ac4001a13be802abc00199d12e42ab8001997c10f2ab0001c1a5ccf2aa8001b6874332aa0001ad0fbbd2a9c001b8179f82a94001b5569872a8c001ac37d6f,
  0x2e2c001262c2e92e2400126430ef2e1c00126fdc362e1400135d1dd42e0c001384f87f2e0400134490de2dfc0013dfeaa82df40013b2c3482df00013d9ab972de80013ac4ebf2de000147e15fe2dd80014d818d32dd00014602b412dc8001567474e2dc000145770802db80014f30f8b2db000145cccd82da8001406d75c2da000144aaa5d2d980014701e5f2d9000139672702d880014c81b152d80001420b8582d7800142100b72d7000141dc8312d6c00142af9f22d6400135fc4412d5c0014a8e79b2d5400135d41572d4c001457a7a42d4400141909b02d3c0013e56d552d34001456d6bb2d2c0013f051d12d2400146dcd222d200013b122f62d18001431a0292d100014d9f1262d08001462c44f2d0000150a86742cf800143346892cf00013eccdb62ce80014837c422ce00013b510832cdc0013b998df2cd40014b862f72ccc0013f793642cc40013ce775f2cbc00156e7aac2cb40013e8cb392cac00142b92ac2ca8001412b2c42ca000143d436b2c980014a2d2ba2c900014261a112c8800143582c92c800014c7d00c2c78001427316e2c74001461521b2c6c00141e219f2c6400146c8ce92c5c0014f83f522c5400148ae7072c50001463358d,
  0x3040000eba51e03038000def6928302c000e4ded3e3024000e620e05301c000e06ff823014000e2bc6d3300c000df954533004000e8b1bc92ffc000e201b4e2ff0000e4cacea2fe8000e86e5ea2fe0000eb1e3402fd8000eba92502fd0000ebc16302fc8000ea971f62fc0000edec9142fb8000ebe53872fac000eb276552fa4000eee17212f9c000f294ac32f94000f3942c02f8c000f10af892f84000f1484a32f7c000e7d48472f74000f338bb32f6c000f64a0812f64000f7e41452f58000f5f4d8b2f50000f8695dc2f48000fc1b1bc2f40000fc0b4922f38000f32ecd02f300010101a7c2f28000f7a42bd2f20000fe8b9fc2f180010189b7d2f10000f9b23152f08001036371b2f00000fd8841b2ef800107371772ef000101381f12ee80010a7e9d62ee00010e6d75c2ed40010fddfb32ecc0010c2daa42ec40010ede5582ebc0011309d492eb40010a7458e2eac00116e31232ea40011296a352e9c00112a864e2e940010f56b2b2e8c0011f9e1852e84001103605d2e7c0010f4bc5b2e740011378e022e6c0011c399552e64001174ac322e5c001176596e2e5400117439662e4c0011a3ef802e440011e048ba2e3c00124cdc072e340012125668,
  0x3284000aa774213278000b31a0d23270000ab9fae63268000b23afdd325c000b23f9853254000b3c299f3248000b3029403240000b5fa6903238000b669a92322c000b6b8ee53224000b32c49e321c000b86a13d3210000b90ec593208000b25de063200000be503af31f4000bac4cc131ec000b9ac24431e4000bb2c0f431dc000b76be1a31d0000bc0cb8431c8000b9c90f631c0000bf9f7bd31b4000baa730831ac000b78565831a4000c156b3a3198000bc2fc463190000bd8c1253188000bf18e3c3180000c3392f23174000c21740b316c000c54621a3164000c2ba5ab315c000c2874fc3150000c6866543148000c5c19d53140000c7778203138000d0b569c312c000bdbc5e93124000cc16734311c000cce0bc93114000cbe11ee3108000d1c2d013100000d372b8b30f8000d3df7c930f0000d254c2830e4000cdc471830dc000d18b23d30d4000d43ed4f30cc000d90230030c4000d20407130b8000dc481f630b0000d62310530a8000d95254d30a0000de632353098000d88b96d308c000e3061e43084000e034b97307c000df700b73074000dd84d6d306c000e76a7733060000e0c24023058000edacfbe3050000e32ac2b3048000e352803,
  0x3500000919ded934f40008fe508534ec0008f7758734e00008ec6ff034d40008ec3d1534cc00091da96934c00008f08caa34b80008f18b1434ac0008f5768234a00009369e1e349800091c67cb348c00093d365a34840009586f7f347800090637643470000989c1ce34640009a98948345c00096eb2e934500009ab86f934440009c41d60343c00099752f93430000a28f91234280009f50205341c000a0492ad3414000a54446034080009feffd63400000a46e1fd33f40009e4bca333ec0009f802b733e0000a2c5a1933d80009bd8e9133cc000a4efbaa33c40009df161f33b80009fd705433b00009e8673133a40009d3405b339c000a0c8c643390000a26b6b533880009b133e7337c000a7b9e1a3374000a5a95d5336c000a3144be3360000a7650733358000a31a759334c000a2eddb63344000a66c06933380009e3d7873330000a653c1b3324000a277c24331c000a3109953314000a1e4b903308000a5673cf3300000a34952132f4000a64398c32ec000a5005c432e4000a7baaa532d8000a83791132d0000a7aa57232c4000a58254332bc000a6172a132b4000acf2b9e32a8000a75081732a0000a7ea4df3294000addc92a328c000ab0ac7e,
  0x37bc00066a470a37b400066c126437a800065166ba379c0006a3c92c3790000685332937840006931bea3778000698d7eb376c0006824d4737640006b12f1437580006983b07374c00069f5c6e374000068750b037340006c123ab37280006b693b437200006e51ab537140006ff149637080006cade0936fc000713eec136f0000700cc2036e400073c646436dc00073acb3e36d00007336f7c36c400072b7e2436b80007209eb136b000079ace9c36a400073a6f84369800075fd7e7368c0007714c8a36800007ce7f4a36780007eb0a61366c0007cd652036600007ecc21d36540007cb4605364c0007f39b3236400007e2642d36340007d2ac67362800081a85aa36200007f598c8361400081c70673608000813b0d536000007f05e1635f400087becfd35e800087e6a6735e00008b6bb4435d40008a26c2c35c800090dc64735bc0008e0438135b40008ca785d35a80008943a43359c0008ceca6835940008c8916935880008ff3bc6357c0008f1fad43574000870ba2335680008e60ccc355c00089d62e335540008b150a035480008b9f51835400008c2044c35340008f62d5935280008f7c4d63520000906658f35140008e20e0935080008edb6da,
  0x3ac80004b380eb3abc0004cbd5a53ab00004d32c533aa40004d521e13a980004ffaf8b3a880004f8e1a43a7c00050e67b53a7000050b587d3a6400052bd7e63a580005091a2e3a4800050460ef3a3c0004f06b743a3000050211553a240004f88f4d3a180004ed105c3a0c00051602523a0000050553ae39f0000506587239e400053b34e739d800052d5d0c39cc00052fb05c39c000051ebc4d39b4000529e5a039a800051a5e4f399c00054244db3990000545c1ee398400054a693e397800053352b5396c00055be057395c00052723c439500005382135394400054e252139380005709a7b392c0005461226392000056b3b79391400056786703908000580ef2c38fc00057ed96238f00005a3e6db38e400059b130d38d80005a0bf8538cc0005b6ace938c00005c9555b38b40005b1957c38a80005ce435e389c0005ed0f3138900005d11f0138840005dce3de38780005f435f7386c0005e2b10738600005f99019385400060ac2dd38480005f7e2d4384000063f73f638340005cac487382800061439a2381c000623d41538100006109be3380400064982da37f800062ad87837ec0006476e6437e0000662363137d400063d65b237c8000653fe88,
  0x3e30000349c2173e2000033bc9d93e1000034c16ed3e04000359ac113df4000360e9313de800035871423dd800034065cd3dcc00035d456c3dbc00035aa80a3db000034f02d33da0000359b51d3d9400035472683d840003751e2c3d7400035938bc3d68000377635d3d5800036c6b723d4c00037834f73d4000038855d03d3000038042973d2400038d60813d1400039306eb3d080003930d273cf80003a55ed73cec00039adb5c3cdc0003a8f7573cd00003a694a83cc00003b357f93cb40003c8fcb43ca80003cfaf853c980003df0e543c8c0003d4e2873c7c00040b191b3c700004247e663c6400040384453c5400040f6c563c48000430fed73c3800041e06d63c2c00046de1ec3c20000463d7573c1000045f7be93c0400046bf7693bf80004580c2a3be8000472de313bdc0004564e7a3bd000046cf6053bc000047f7e483bb40004a008353ba80004cd7a613b980004a0413c3b8c0004acc6593b800004a391063b740004a8d0b23b6400049e9c403b5800049712533b4c000488cb213b3c0004a8d8e93b300004a676813b240004b699cc3b180004b51e333b080004a6f1ea3afc0004a965923af00004c7c0f33ae40004a8ff603ad80004992063,
  0x42000001ff67ba41f000020a3e3141e000020246d741d0000208400741c0000207150e41b000020cc61241a000022052d3419000020416cb418000021ab323417000022307b44160000228989741500002311b7e414000022a60d3413000023861d9412000023fbe3b4110000237428841000002477dea40f0000246f67040e000024b798640d0000253463e40c0000265940d40b000025e349f40a00002655fa3409400027373d94084000277f77a4074000276f3c7406400027e8803405400027fb75740440002856e584034000298b61c40280002ae62a140180002b09e4e40080002affec33ff80002a5531a3fe80002afb7dc3fdc0002ad41673fcc0002b79e853fbc0002bc14a63fac0002b9a1873fa00002b480ad3f900002bc75323f800002d3075b3f700002c69cca3f640002d583003f540002e4d1893f440002fa5add3f3400030791663f2800030a51bd3f1800030bcc873f080002ee6aac3efc0002f7d1643eec0002f500c53edc0002f21e173ed000030829973ec0000307cb573eb000031936be3ea400030893da3e9400030563d83e84000327eb0a3e7800032ff4a73e680003303c453e58000335f42c3e4c000347cd1d3e3c000347a588,
  0x4650000157bf66463c0001527f7f4628000155177f4618000153cc584604000160447d45f400015d8beb45e0000156533e45d00001596a8a45bc000157779f45ac00015918a0459800015d42e545880001596bac457400015dcf35456400015aa13c45500001686c2d45400001624efe452c0001621124451c00016fd5ec4508000173ee7844f800017c669e44e800017d4f4444d400018a875f44c4000186563044b000018d422144a000018e1cd04490000195388f447c0001943d76446c0001929f5d445c00018d16eb444800018c1cdc4438000195209d4428000191640044140001965dd944040001a114ff43f400019d348643e00001ac809943d00001a94c2543c00001b505c843b00001b2f325439c0001afcfc5438c0001b431f0437c0001ae925d436c0001b52d3a43580001b8968543480001b77d7443380001bcb18643280001b6671c43180001c264b943040001c59c7342f40001d1088f42e40001cdefbc42d40001d1b4a042c40001d39f8f42b40001d24ca442a00001e028de42900001e8c92d42800001e0bb4942700001e29b5242600001eccdc142500001ebff3042400001edef4342300001f62fc542200001fa69e542100001fb1c2b,
  0x4b380000b2c5214b240000b467bb4b0c0000b033de4af80000b2ea044ae40000b27b394ad00000b178244abc0000b7607f4aa40000b787214a900000bb77d54a7c0000b7453f4a680000b7afe84a540000bb8eb04a400000becbe64a2c0000bf50b04a140000c18afc4a000000c227d949ec0000c48a1749d80000c5cd9549c40000c784de49b00000c9cd92499c0000cf2bb749880000cf2e0d49740000cf060249600000cf64dd494c0000d628b849380000d6193249240000d5bc7d49100000d97e1148fc0000dafd9e48e80000e1ab6b48d40000db369648c00000e383ef48ac0000e4b82d48980000e5bafb48880000e9e6d748740000e7c29e48600000ef02d6484c0000ee15eb48380000f018b548240000f4d04048100000f2850a48000000f6500147ec0000f7b71947d80000fcb14447c400010056d547b0000103553647a00001053f6c478c00010816b2477800010fd8b447640001159fd6475400011512e547400001145602472c00011dd7dc471c0001215f7d470800012d390946f4000133a78a46e40001317f2646d000013615a446bc000135247f46ac0001407d83469800013d2ff6468400014442ba4674000145c30f46600001505661,
  0x50e0000055d8c350c4000057675b50ac000058cf14509400005aca51507c000059dc65506400005a78e6504c00005bdf16503400005e4831501c00006064e9500400005fe9e84ff000005e9c7d4fd8000061f9d44fc000006338374fa80000654d894f90000066f2b44f78000067bc9b4f600000673c314f48000068e3534f3000006ae67d4f1c000069a2ae4f0400006df4134eec00006ead204ed400007365f24ec0000075a8e74ea8000073bcc64e9000007743334e780000774a364e64000078f62e4e4c00007912314e3400007836214e2000007b38494e0800007a965f4df0000079fafe4ddc00007e6c814dc400007d822d4dac0000800f8e4d980000821e524d80000086a2d44d6c00008650b44d540000870c6e4d3c00008c55cb4d2800008f49944d1000009020284cfc000090aac94ce400009526824cd0000094a43b4cb800009abd0d4ca40000a123004c900000a1854b4c7800009f29214c6400009f4bcf4c4c00009d84094c3800009d04384c2000009d56304c0c00009edbb04bf800009f81434be00000a073cb4bcc0000a1ed0f4bb80000a6661d4ba00000a7240f4b8c0000a9e0104b780000ad54ee4b600000aeaf1f4b4c0000b1f205,
  0x5770000026f12357540000275f4957380000283933571c000028a76557000000293b0f56e400002aa39a56c800002cadfc56ac00002da729569000002d9bd7567400002e94c6565800002e6c98563c00002df962562000002e7d2f560400002fa4dd55e80000304c0b55cc0000306efe55b4000031abe75598000031d8ee557c000032618b5560000032d70a55440000347566552c0000350fa855100000360f6654f4000035e6cf54dc000035c4cb54c0000034b30354a4000035d6d8548c000035aa4b5470000035f8ad54540000371243543c000037a83c5420000038f36a5408000038d8d953ec000038746053d0000039f2c753b800003b6cac539c00003b9937538400003c44cc536800003cdf01535000003e2204533800003fca10531c000040a35f530400004221ad52e8000042e45a52d0000042b83a52b80000435798529c000044cbcf5284000046ac6e526c000047208b52500000486ec8523800004acc76522000004b528f520800004d825d51ec00004d7a1851d400005062c251bc00005179c951a4000051748d518800005117255170000050e0195158000052017f51400000525af951280000533a21511000005461fb50f80000541760,
  0x5f2c00000ec9f55f0800000ecbfa5ee800000ee5d05ec800000f1fa25ea400000f30c75e8400000f60ed5e6400000fb10a5e4000000fe24a5e2000001050e05e00000010e12f5de0000011155f5dc000001157f45d9c000011b19e5d7c00001281335d5c0000135ef45d3c0000134f535d1c000013a6125cfc000013bc7f5cdc000013b5ec5cbc000013b7015c9c0000141aa85c7c00001460f55c5c00001493545c3c000014ff855c1c0000158f215bfc00001605315be000001633a65bc000001596945ba000001609b95b8000001657f35b60000016dd245b4400001733145b2400001765495b0400001751f65ae4000017cc655ac80000180ff15aa800001838a55a8c000018a3a35a6c00001907115a4c00001975d75a30000019cc535a1000001a6b9159f400001acd8959d400001b393f59b800001b92f7599800001c7a8d597c00001d2218595c00001c7676594000001d68fa592400001df682590400001e699658e800001ecb6558c800001f9b2058ac000020141f5890000020358f5874000020bec15854000021a15c583800002171fc581c000022265d5800000022b60357e4000023a32957c40000245bc457a8000024cf81578c0000263f70,
  0x68640000044bce683c00000462f06814000004906a67ec000004c20567c4000004ec08679c000004f5eb677400000509b2674c0000054ac86724000005725b66fc000005677a66d8000005816566b00000058c7e66880000058a6666600000059ffc663c000005db8d6614000005dc0665ec000005e90a65c800000609f165a00000062bc3657800000657b86554000006696d652c000006619665080000066b7d64e00000068bb864bc000006bfcb6494000006e009647000000707ad644c000007133964240000075d0b640000000777b663dc000007b00a63b8000007e7e8639000000825ad636c00000845ca6348000008614763240000088d9c6300000008ef2662dc000008fb7d62b800000916346294000009247362700000094c2a624c0000093d5662280000097bc56204000009c43f61e0000009ec5761bc00000a2924619800000a24f5617400000a52d2615000000a7639613000000aaa5e610c00000add2160e800000afc8460c400000b352060a400000b5d0f608000000ba283605c00000bde4c603c00000c3129601800000ca8175ff800000cebfc5fd400000cee195fb400000d3f715f9000000d4c395f7000000dc1c55f4c00000e2ac0,
  0x739c000000f5f27368000000fc2b733800000103807308000001080a72d8000001127a72a40000011bf072740000011cd672440000011d7b7214000001279271e40000012b2f71b40000013380718400000138bd715400000143a1712400000150e770f40000015a1d70c40000015e2b7094000001699470680000017ace70380000017f8a70080000018c296fdc00000197d36fac000001aa756f7c000001ba616f50000001bf236f20000001caf66ef4000001d0f36ec8000001e3636e98000001f1d66e6c000001f4ad6e4000000207f46e1000000224b36de4000002280f6db8000002311a6d8c00000236e06d6000000249246d30000002469a6d0400000250fd6cd800000262c46cac00000277ad6c800000028eb46c5400000292386c2c0000029ea26c00000002ad216bd4000002bc916ba8000002b9ca6b7c000002c20a6b54000002d0246b28000002da9f6afc000002f80d6ad400000300006aa80000030e146a8000000322576a540000032b9d6a2c0000033a2c6a00000003527169d8000003615a69ac0000037c17698400000394af695c000003b3406930000003c2046908000003cf1668e0000003e49668b8000003fa37688c0000041c47,
  0x818400000024a3814400000025d58108000000276280c80000002968808c0000002b0180500000002c0c80140000002dbb7fd4000000311f7f9800000032a97f5c00000033fe7f2000000034ed7ee4000000372c7ea80000003a837e6c0000003b737e300000003d1b7df80000003f757dbc000000424c7d8000000042ba7d48000000446a7d0c00000047597cd400000049447c9800000049537c600000004afe7c240000004b4d7bec0000004d5f7bb40000004ebc7b7c00000051807b4400000054cb7b0c000000574d7ad000000059c87a980000005ca67a64000000607e7a2c000000638779f4000000679479bc0000006b4779840000006ef1795000000072127918000000782f78e000000079d878ac0000007bfa787400000082b4784000000088f178080000008c0777d400000090e077a000000099c677680000009b5077340000009c7677000000009c8476cc000000a3087698000000a8047664000000a9cd7630000000af3375fc000000b52075c8000000bae47594000000bb777560000000bf337530000000c38f74fc000000cbff74c8000000d24c7494000000db6e7464000000e0317430000000e5ed7400000000f05a73cc000000f2e6,
  0x933c000000033592e8000000035492980000000372924c000000039991fc00000003bd91ac00000003eb915c00000004229110000000046a90c000000004a3907400000004d1902400000005348fd8000000057b8f8c00000005b78f4000000005f18ef400000006558ea8000000066e8e5c00000006988e1000000006ef8dc800000007238d7c00000007638d30000000078f8ce800000007a58ca000000007f68c54000000081f8c0c00000008798bc400000008f18b7c00000009598b3400000009d08aec0000000a298aa40000000a908a5c0000000b368a140000000ba189d00000000bd489880000000c3889400000000cd888fc0000000d9488b80000000e4f88700000000ed3882c0000000f7087e8000000107d87a400000010cf8760000000111e871c00000011df86d80000001241869400000012d68650000000138f860c000000146b85cc00000014f5858800000015c485440000001713850400000017c784c4000000194f8480000000195e844000000019b584000000001a9a83c00000001bcc83800000001cf383400000001d4f83000000001dbf82c00000001f0282800000001ffd824000000020f28200000000224481c4000000235b,
  0xaa8c000000001eaa200000000020a9b80000000023a94c0000000025a8e00000000028a878000000002aa810000000002ca7a4000000002ea73c0000000030a6d40000000034a6700000000039a608000000003da5a00000000040a53c0000000042a4d80000000047a474000000004ba410000000004da3ac0000000050a3480000000054a2e40000000058a280000000005ea2200000000064a1c0000000006ca15c0000000073a0fc000000007aa09c0000000085a03c000000008d9fe000000000929f80000000009d9f2000000000a59ec400000000ab9e6400000000b29e0800000000b89dac00000000c29d5000000000c69cf400000000cf9c9800000000d99c4000000000e69be400000000f69b8800000001019b3000000001119ad8000000011e9a7c00000001299a24000000013899cc0000000146997400000001569920000000016f98c8000000018c9870000000019d981c00000001bb97c400000001cf977000000001d9971c00000001e696c400000001fc9670000000021e961c000000023995c800000002549578000000027f9524000000028994d00000000298948000000002b9942c00000002db93dc0000000304938c0000000321,
  0xc18c0000000001c1000000000001c0780000000001bff00000000001bf680000000001bee00000000001be580000000001bdd00000000001bd4c0000000001bcc80000000002bc440000000002bbc00000000002bb3c0000000002babc0000000002ba380000000003b9b80000000003b9380000000003b8bc0000000004b83c0000000004b7c00000000004b7400000000004b6c40000000005b6480000000005b5cc0000000005b5540000000006b4d80000000006b4600000000006b3e80000000007b3700000000007b2f80000000008b2800000000009b20c000000000ab194000000000bb120000000000cb0ac000000000db038000000000eafc8000000000faf54000000000faee00000000011ae700000000011ae000000000012ad900000000013ad200000000014acb00000000016ac440000000018abd40000000019ab68000000001baaf8000000001c])

def y18 : ℕ := unpack 12 (concatWords [
  0x0350000037656a034c000034595203480000302343034400002c5423034000002a992c033c000028cd9f03380000247caa03340000245b530330000024ebba032c000023ec1a0328000026abef0324000024ee97032000002120bb031c000020216c031800002365e60314000023914c031000001e3ffc030c00001b17050308000016f1030304000013740303000000126f4202fc000010a58c02f800000f287f02f400000e594802f000000d428b02ec00000c379802e800000c6c7c02e400000c161002e000000d2a1502dc00000bcac502d800000aee7c02d400000bac9a02d000000be0c702cc000009fb7302c80000087a1e02c4000006daec02c0000006350002bc000005968902b8000004fa7702b4000004b58502b000000421d002ac0000041cb902a8000004117102a4000004596202a0000003c7b4029c000003a9bf02980000040c5a02940000035cbd0290000002c870028c000002354b0288000001f9d10284000001b8eb0280000001916a027c000001619a02780000015c3a027400000157c102700000015d21026c0000012fe80268000001511002640000011d580260000000e544025c000000b33d02580000009ba90000000c4d71f9,
  0x045000034b4186044c000373d74904480002eb5ca204440002b5789b04400002c9319f043c000297306004380002457d36043400022754b604300001f2d632042c0001c1db1a04280001c2adfc04240001b6aeda042000019ece94041c00018a2ab3041800017516a4041400016537ce041000015f2b40040c000157647b040800014dff4d040400012f56db0400000125a9dc03fc00012cc41803f8000124c92a03f400013748bc03f0000128772c03ec000125f94c03e8000151075403e4000130ebe203e000011bc1e903dc0001101a3603d800010c2a9b03d40001186bcc03d0000129096b03cc00013b5d9603c8000105030603c40000f82fcb03c00000f2136f03bc0000ce181e03b80000bc6f1f03b40000a5cc3703b00000a10f5303ac00009810a803a8000090aab203a4000086076b03a000007f0372039c00007ba50c03980000768b4c039400006f0cc10390000068773f038c000068813d038800006c6e780384000068d177038000006a6bc4037c00007226990378000066c9e9037400005fa0a4037000005eb4d1036c000065409f036800006cf018036400005d948203600000578f81035c00004e4f3a0358000044f0d7035400003b7533,
  0x055000086f160c054c00083ca85d054800086f8aa005440008a126e10540000853c88c053c00085154cf05380008f24c9205340008d8b938053000084dfb25052c000846f017052800088333a505240009a1aba60520000972564b051c000910e579051800087eda210514000813fa4605100007f303a2050c0007cd7c6505080007bb15ed05040007e385a405000007ffb47204fc00089a97a804f80008a4c74604f40009658e4104f00008b5472704ec0007da6e2e04e80007235aa204e4000770328204e0000773ba4804dc0006a4c0d404d8000616d8dc04d40005ff646104d0000589f0de04cc0005137f3604c80004cb720204c40004df0fd404c00004af677d04bc000492a6bb04b8000457b5c504b4000439677004b0000417d59e04ac0003dcc4d604a80003ca743404a40003c7e03204a00003a98327049c0003a17614049800038815f00494000343982f0490000321b58f048c000329c22c048800032e307e048400032c92b40480000360fab5047c000335d11c0478000324b59704740003447b4d04700003a5594a046c00036b46c6046800032ef16a04640002f16f4b04600003019b4f045c0002e178d704580002f020730454000320c03d,
  0x06500014a9f1ca064c0014ce1c670648001623a90006440014d88f740640001539ed03063c00145949790638001645703a06340016d16359063000162ad305062c0014d0388506280014bc187a06240015568e5206200015b35b01061c001666d05a061800189695a206140017e2cc6906100016947442060c0017a4bdb20608001536130606040014e7244d0600001429283905fc00143a0a6e05f80013e5196105f400139261c405f0001479eff205ec0013786f1405e80014333bfa05e400154b27b605e00016587da505dc00171eafc205d80016c2042505d40018307ce805d00015a40ed105cc001423178b05c8001302407f05c4001310f2bd05c00012cc99ff05bc0013791e9905b80012ed07eb05b400107098d505b0000fbaff3005ac001000925205a8000f03b3e105a4000e229e9105a0000da53dbf059c000ca9ce340598000c3bae540594000c2ae18e0590000c952162058c000c1bafbb0588000bc5de160584000b600ab90580000b3a7524057c000aea8f260578000aa229be0574000a207da20570000a093619056c0009ca517c05680009f07bfe05640009ba55df056000097f7094055c000986097e05580009236aa305540008d5ce75,
  0x07500032302f43074c002ed5dd3c0748002eb221410744002e77511c0740003139a766073c002eecca1f0738002fc61d61073400311f42f907300030d16664072c00339b616307280036e20d8c07240036600594072000373e1665071c0037d3dbaf0718003a40dad70714003917654e0710003231d227070c0031732a7e070800302ade330704002b9e548d0700002d093b2d06fc002d06b14d06f8002ebc93d806f4002f87159906f0002eec8bac06ec002ac6a05106e80028a2300906e400274ee4ca06e00025b2684a06dc002769a1e806d8002580ac5a06d40022c3880506d00021cf92cf06cc00216cc14406c8002081893106c4001eb5753706c0001e84103806bc001ec2b2df06b8001d83a8ed06b4001f2331c506b0001db3d36d06ac001d1a0f6106a8001dff1abf06a4001c0cb91c06a0001b85154b069c001b8b7c590698001b1596760694001a7f43530690001a5862df068c0018f0f32706880018f970b906840018e7b802068000182b4ece067c0018ddde3606780018a1b59d067400177c700d06700018265425066c001729154e0668001874e97b06640016e4b66d0660001605f448065c00160a748c0658001553c15e0654001457432b,
  0x085000411ec4d5084c0040dbdca90848003a7aee1c0844003e2753be0840003d96f697083c003cdb78630838003b2215d60834003c58160108300038078a87082c0039cfb1ce0828003867af6c0824003941918408200037fec09f081c0039a112b8081800379f9c0308140036281f5e0810003939cffe080c00386e074e080800347fe0460804003913a7d5080000369b72cd07fc003610cdff07f800369e6d4807f4003598ca0e07f00034f1810307ec00341b577607e800324c241f07e4003183a39107e00033d8ae0c07dc002e9b2c1e07d8002f05d55b07d400316b17b007d000314ff0a407cc002db306c007c80031e02f9907c400338aee1207c0003149d62407bc00303f0c4907b800306785d007b4003037437d07b0003113444707ac0034c2d73707a8003721507b07a40033203a8b07a000326b0a88079c0032be0d14079800319772f00794002f740dfe07900031db2cda078c003207e0520788003290b18907840034bee28107800037ead2a7077c003a26c0910778003951b85d0774003814b5300770003447ffd9076c0038e5f2e607680032d4893a0764003420df2907600031d1118f075c0030b9c1520758002d226fc9075400300859aa,
  0x0950006c7bb7d2094c006374c49b0948006c05c2da09440060c4258909400068d56f44093c00652a73430938006d79a46709340071d03a6f0930007209dab8092c0068b09e3c0928007cb3e36209240076a87767092000740c3c33091c0075e7757109180074c6dd0f0914007d482a1a09100082426aea090c0079ea8ecc090800781d518509040073df67d409000075f3216608fc0067c316ad08f800661b7e9008f4006bcd3bca08f000632b741108ec0066e75d2808e8005f2908ef08e400652ad58108e000665268cb08dc0060ae158e08d80069bae93208d4006548407708d0006a76362b08cc0069e060a508c8005b1cc62008c4005be9a50908c0005ee1f54308bc005427a2ff08b80053e85d9908b400542c660108b00056e2fb9708ac00550f4b0608a800588ea73e08a4004cd3b82508a0004f730eb5089c00499180670898004f4c93f908940047925ab00890004aa96511088c0048ba785508880040c5908908840045e48e7108800044e4644f087c00443fffe7087800443661d6087400437bd40f0870004508eaf3086c00444fd3c30868004741a48308640040b1041d0860004085e4d2085c004132539508580042652c590854003dad55fd,
  0x0a50006198b8ee0a4c006040e1b10a48006a7214260a44005face6e20a40005fc768740a3c00606995f20a3800694fe17a0a340062cbc2e70a30006546b07e0a2c006c048e120a280063ca0ed30a24006905adb90a20005edf489c0a1c006783b0170a18005d64223a0a14006892fee60a10005e29dfbc0a0c006aa951270a08006e8e7f2e0a040065156a4b0a000074402d3009fc0070b8742809f8006cbe759a09f4007067860809f00061cbbe8909ec0068b90ae009e800686dc86709e400648eb22809e0006587af0209dc006849d2e009d80070e51d2a09d400644c8e3b09d00066a2b20009cc006709b7ac09c800663b038c09c40072fdf88109c0006cf3c3b809bc0073be42bd09b8007cc1b94809b400756e944e09b00079d74f7f09ac007f6bf2f609a8006f2a0a1809a400763ae28709a00074313026099c006e5032c409980078b8a8480994007589e10a09900065772c87098c006d86bec00988006e5e5fbb09840068ef50220980006938246b097c006625ad6509780063bf05a5097400666f1c04097000664b9d30096c006692fdda096800644e793b096400651bf0200960006d0f7152095c0061004fb9095800623d4929095400637a9c23,
  0x0b50008ce1800c0b4c007ba11c1b0b480088cf1c040b44007a24002e0b4000899e5c090b3c0076b117a60b380089b5faaa0b340076bc44500b30008013732a0b2c00773702190b280080eed7a80b2400807507da0b200071df334d0b1c007f5e8cb40b18007f0329f10b1400775fa9930b10006f47db690b0c007d0f8e730b08007774fc350b04007a4a359d0b0000761af9d00afc0075c4769a0af800741ff14a0af40073aee4d80af00079fc938f0aec006c3d98070ae80071f4caf60ae400722f7cc50ae00071bad5540adc0072829f6e0ad8006cd371350ad40071c5ac800ad0006d3965010acc007945729c0ac8006f6c781f0ac4006b86632f0ac0006ba4703b0abc007807e17b0ab8006c3020d80ab4006bab24e10ab00076b83b7b0aac00691e41e50aa800722d0be20aa4006bd6047d0aa0007752cbae0a9c00659852fa0a9800715bb63a0a940072e771a60a90006324907e0a8c006f394a430a880070ae48700a8400691a27750a80006bf1b9a80a7c006edb074e0a780070b7ba870a740061d4fcf50a70006a80cec30a6c00653bd8eb0a6800697784970a640064b3f9a30a6000659313d40a5c00626376b80a580063e9174e0a5400613717a4,
  0x0c5000b3b4b7c60c4c00ba7126ef0c4800b81850a60c4400b4d3cbf20c4000d20f31910c3c00b558f7490c3800ae6056390c3400b29b8e750c3000aaa391ed0c2c00cff7713a0c2800b1a6a4270c2400b971a0430c2000ba4b1fbd0c1c00d310d9b00c1800b35c755f0c1400c903a4e30c1000bc1282330c0c00b93efe360c0800d55a93f60c0400b876575e0c0000c878665d0bfc00a5d0e6a10bf800b10406fe0bf4009e5932bd0bf000ae84c6060bec009a318ebe0be800aaa625940be400ab34e46f0be000918cce4d0bdc00a3f02b950bd80094145cf80bd400b0c23d6c0bd000a68472890bcc00aa6aceff0bc8009b47afa40bc4009ee717ac0bc000a12859ec0bbc009a7c97d70bb8009b77828a0bb4007b77672a0bb000964554090bac0090d3baa40ba80091ed76350ba40093dac4a10ba0009287e8cb0b9c009137ffd20b980086982edc0b94008a8c12210b90008481dd710b8c0086b5b05a0b8800824870290b840082951e730b80008123825d0b7c009419fff10b780079966b040b740080161db60b700082be40c80b6c007bf4c9c10b68008ef5387a0b64007e12db480b6000860ba2650b5c008e6f54800b58007da1cfc60b540080931984,
  0x0d5000cb6b1a000d4c00b08309b40d4800af3db3f10d4400b2fab3850d4000b2d17bdf0d3c00b0dbf35d0d3800ae5f2e010d3400ac63ae960d3000cc532cb40d2c00ae25a29c0d2800afd40d7e0d2400a79c13930d2000d186b6350d1c00a1f665280d1800ae1ddf600d1400a78c50d60d1000cb49d14c0d0c00ab86792b0d0800abdfdb470d0400c90d90cb0d0000aa73f6ae0cfc00af38b5700cf800cbcfc2de0cf400ad83c63b0cf000c6cb11da0cec00a9d8a6310ce800a8e92c9c0ce400c26531880ce000ac97a5c80cdc00caff82670cd800af9da1fe0cd400c77c8ff70cd000d6c1c3540ccc00ba58195a0cc800d4f850d30cc400b20c6ff80cc000d6bfe7340cbc00d6302d490cb800c32ba9ad0cb400ef63a5580cb000df96250b0cac00c0ccae340ca800dc4c462f0ca400d83f54320ca000bdcc57470c9c00de33f7870c9800d8a45e4b0c9400e104d8f10c9000e8dfdaea0c8c00d119dcf90c8800f0d21eef0c8400f62f48790c8000e62808f40c7c00e46f63820c7800e441b0c30c7400e245f0750c7000d3f53a300c6c00daf224d90c6800c5691de30c6400c681b8dd0c6000c4f2a4fd0c5c00beb1d0750c5800be89e3f40c5400c53b86f5,
  0x0e5000aa0e927c0e4c00abb6997a0e4800ae636e130e4400c5b5882b0e4000a1f912100e3c00a53f0d7d0e3800c619752b0e3400984046010e3000a0452ded0e2c00c0723bb10e28009c0ce6010e2400a06976e90e2000bab458510e1c00a2305bc40e1800bc6e86310e14009eee548b0e1000c4bcd3d70e0c0094f9ab620e08009f0dc46f0e0400bc41b3900e0000a14cb2750dfc00c52cba360df8009cd3665d0df400c2f3ba930df0009ae9c6b60dec00c77ef2080de800c4e865c50de400adce7f850de000c8f394080ddc00afd9883c0dd800dea907500dd400d321c5ed0dd000adf02c100dcc00dbe21b310dc800e3a9547b0dc400bfd42db20dc000e743bec20dbc00defe76580db800b34dabe10db400cdb480d90db000d38b43530dac00d3f62fd00da800a44a38e80da400ca177b750da000c8464cd30d9c00c832a5b10d9800af1923ae0d9400cf037f5a0d9000d02c9d420d8c00d49f1bd40d8800cb160a7e0d8400c1e147cb0d8000b8ae77a10d7c00bcd0c29f0d7800beccb19f0d7400a2ef47a50d7000c0a447f40d6c00b4a16af40d6800b46277e30d6400b74e17190d6000b4e4d54a0d5c00b03226580d5800b1c3e5530d5400ac5f764e,
  0x0f5000b14347e60f4c008834c8b60f4800af45cbb60f44008987634f0f4000aec3e3b70f3c00a38cb8900f3800891b715a0f3400aa1f04460f3000ac095fc80f2c00839685320f2800a9a20f2d0f24009ddd81f50f200082ed93c90f1c00a649bcdc0f18009c483df70f1400844a9ee40f1000a81ec2ee0f0c00a6ac5d4d0f08009d184fe30f0400832056f70f0000a6109d620efc009c012bc10ef800a397402c0ef4009aea124a0ef000825ce6770eec009a607be40ee800a63f102a0ee4009c5c7e570ee000a6de4e610edc009e19658f0ed800a7e84f3b0ed4007d40d08a0ed000a91da93e0ecc00a5fd73d60ec800af47fff50ec400a4ac422c0ec000a255ded60ebc00ae5b1a690eb800a2e234e70eb400a0e837240eb000a226cb3a0eac00a6f5385f0ea8009be85c710ea4009a8763f50ea0009c735ef10e9c00a66ccb760e98009dc6c17a0e94009d2514b80e90009d7699f20e8c00a8fbb0cb0e8800a0b816990e8400b87922e90e8000a9efc8ef0e7c00a2741db60e7800a66305e10e7400aa2c7cce0e7000ab938d520e6c00ab321d660e6800da9ca69b0e6400b26085fd0e6000ad7549d20e5c00aef647cd0e5800aaa090640e5400cef57cfe,
  0x105000a5c81672104c00a5868f40104800a71783a5104400a405bb68104000a7e90a0d103c00a3b94e9810380098e09b01103400a405fccf103000a50881c5102c00a80385d7102800a3bb2826102400bf83a843102000a78af4d3101c00a43ed66e101800963ae127101400a3be9e02101000a2e3038d100c00bd01afd2100800a3e48b64100400a1a1350910000098dd08610ffc00a491457d0ff800ccf99bc30ff40094136f960ff000a53551500fec00958ac80a0fe800ce4f325c0fe400930ed78b0fe000a69be7410fdc00928fd5c70fd800c9783b1f0fd4009328722d0fd0009ffd77f70fcc00bc3deba90fc80094f3660a0fc400a3dfc9ac0fc000bfd93a0b0fbc0092ec95990fb800a67b40210fb400be6154b40fb0009673bba30fac009ee703bf0fa800b9f0f2770fa400942056870fa000b94d40ea0f9c009c8281560f9800905eaa100f9400b7b9d6f40f90009148e9770f8c00ba066b5b0f88009c3934f80f8400bce449620f800092335c9a0f7c00be0616300f780094e59e160f7400ba96c8690f70008f4249d90f6c00b935a4580f6800900bd3dd0f6400b889b53e0f600092dd3c7d0f5c00bb97d9480f58008d73490f0f5400b4d9d9e6,
  0x115000cda49b79114c008e503814114800cac6ec5c1144009ff46c9e114000c82aadd5113c00c68019d311380099f8632f113400c750d090113000b316ea33112c00985e16cf112800c64ce7da112400c7a5cd08112000874e89d0111c00c6137d5a111800c89c521b1114008cc5339f111000c9c1e986110c00c6b57492110800876c0d21110400c7dedd01110000b22b554a10fc00c17300ce10f800979ecce010f400af83d57010f000c17e296210ec00b18f8bfb10e80096fcb3cb10e400b0b810e910e000c28b474610dc00b1dfce4a10d8008461729a10d400c20c0eee10d000b1db494810cc00bef3f5c310c800b0a3f80c10c4008371091510c000bd13dff010bc00aaf920a910b800ac8ed9fd10b400bc9741fb10b000ad43d30010ac00adbeb4ea10a80083252b1810a400baf5b86a10a000ad787f2c109c00ad0bdf19109800aa95cb16109400ba5af2cd109000abb044fd108c00a92e6fbe108800a9ae750b108400aa7c7884108000a9a057b9107c00a84d62c7107800a83448fe107400a7f38da3107000a6fdd2de106c00a676efd1106800bb7e802f10640090b3c51e106000a61cd1a8105c00a65bd14c105800a6447c51105400a6610e3f,
  0x125000c0b9aacb124c00f0d9be88124800bc5bd6d2124400bb594104124000bb2474b3123c00a5c447f5123800fbed1467123400a3b56810123000b978354c122c00b6dcb19e122800e2fd3a32122400a0131f4a122000b5887789121c00e9141d27121800b806649d121400a490bdf4121000ba7304c4120c00eb17ec50120800a3a91574120400a6f47b01120000eaf0760f11fc00b5cf862d11f800a17a393411f400e3f9be5011f0009b4967f011ec00b26cd31e11e800dbcd5d7f11e4009cd766e211e00099232b5111dc00d98a1d8311d80099b1fb5411d400d7aa450911d00098954c4111cc0099cfa12b11c800d84d39a811c40097a66bdb11c000d920957c11bc009a2d5cae11b80098c1f31e11b400d4d3d2d011b00095bdbb2111ac00c42e4b9e11a800940f801111a400d635c43811a00097deb6f6119c00c2c18e4111980097f27986119400c834e3431190009961b65f118c009b30b34f118800d6a4f4bf11840098ec03ba118000c708699a117c00c69888c31178009bd5137f117400ca59380c1170009ce69f19116c00cefe24a4116800a0042374116400ce2138421160009d708fa5115c00cb6811611158009c04323c115400cdb2d278,
  0x1350009f1caca3134c010d1fd002134800ee019c7e134400f8eb26b7134001010890b2133c0102598287133800fb71254a1334010230197c133000f773b373132c00f642e0d8132800f56eaa07132400fd008d1513200086a7b8f3131c00fc006f28131800fd5c545b131401054c03e51310010b115b67130c00ea6fe361130801134cd4671304011422ce811300010401631312fc00e2dc893f12f8010007946912f401013e8db012f000e2bd96b612ec00f4c29fd812e800d6b5881212e400f1c0c89312e000cf6adca612dc00e645212d12d800cc0fd60012d400e076804012d000cd12462c12cc00e3c1f5a512c800c9f4c7af12c400c70cdacd12c0012d7bff9812bc00c1c1f8b112b800c578d2de12b400c6ecb63c12b000dd91291212ac00c914984e12a800c527eeb512a400c343254f12a000d7a74e2b129c00c478c19c129800c22fe3e9129400c308c50612900113b2b6c5128c00c8d8d5c6128800c83cff94128400cc818708128000cf7343c2127c00cc53a22f127800cc18a1e6127401168e32f6127000ce674f52126c00b6947300126800d0bd2dd5126400d54b8a241260011cccb620125c00c88a2f84125800b3a83c6d125400c523226a,
  0x1450014b1240d3144c00ce1049b514480156efa6db14440166a47c37144000d93dcddd143c0159ce20f71438013d1802dd143400cfc66dd11430013b84b172142c00caadf1511428013cbd5df8142401217e3713142000c867f4bc141c014ab74ac814180127536fcc141400d3bdd5551410013e562bb7140c011bf201b6140800c13d7ab114040112ed60511400012f5d5b9013fc01146605ad13f800bd3b120a13f40107e938fe13f0010c728b4513ec00b918c4a313e801037621a713e4010194519213e000b333e85d13dc01006a12d513d8010779c29813d40106aeffa013d000b3ef290413cc0102bc931c13c80105b3ae5c13c400fffb183b13c0009afebe9213bc0101820c2b13b800fedaede113b401001c6fa213b00105f1cee913ac0091f7f5ff13a800fca6de0e13a400e61d3b0213a00101881848139c0099c2c894139800fbe2839413940102a62b53139000ebfcac98138c00feb93499138800e9803557138400b1a5a6b3138000e81ba7b2137c00e7cc27f6137800f69300be137400e5e87b28137000fbe7ca39136c00968116f8136800ee719337136400e73b8a53136001047f9d11135c00ed39ff5b135800f5795528135400eefc0829,
  0x155000f46055b0154c00ab79efc6154800a7190e69154400fa52ea44154000abb180ee153c00fbd2e030153800ae38a5ea1534009bf60cf415300106c3c8bf152c00b6d8f50c15280109113f3b152400a665b4c7152000bba2e01c151c010cd3363e151800a167856915140109c4d734151000ae05198b150c00bf1342f415080119cd6488150400b7e95d6f15000117f273a414fc00c608561514f801103295b714f400bd62d8f714f0012107327f14ec00aec32abd14e800afaf457814e40114ce3b2214e000d09ff10e14dc010dec9b1e14d800b66a39f114d4011a4751ee14d000c0adeae814cc012cb0fdd214c800c8bc361414c401383fc77a14c000d67a50bf14bc013eb8aa7c14b800d5520c4d14b40113c3748414b000ccd642a214ac013f923a6114a800cf23cf2014a4011c3da55514a000cc42a0b4149c012dcaf9fe149800b4763ea814940127e6e96b14900117ae4ec5148c00cbac92251488011caf923a148400ca0a1f7414800119884e43147c00d12287be1478011b354dd2147400d5fa2fbc1470011e27ae4b146c0125f66fcc146800bdf2449214640130cadc2b146000df2377f8145c013c29077514580147af8c12145400cf6f6036,
  0x165000ad8f6510164c00a7db4469164800a9513944164400adf4ef80164000a942ea81163c00f72346b3163800abffbf25163400a6d6250f163000a630f252162c00af71b51a16280100b01d92162400abd8f7d2162000a1fe9f16161c00a7a0a59b161800a26fd69216140100658f0e161000ad138046160c00a35c01a6160800a5d7029a160400ade2c4ac160000f235dfc415fc00af8c1e6915f800a5673ac115f400a62f10b215f000f3e4eb7715ec00a62e114315e800a680617c15e400a56214b815e0010d91b22b15dc008fc1f96215d800a593543e15d400a73b22de15d000f8e2d09715cc00a8befa6d15c800ac3c66b615c400a80362e215c000f500f30315bc00ae3323d915b800a7a7bc3715b400a1722bef15b001037a2bf515ac00a24c3feb15a800ae8c14ba15a400f9840f5115a000ae3af666159c00a2022699159800ff68ffee159400b8448f88159000a5f4441c158c009f87450f1588010166eccd158400b46bcc03158000a89d3829157c01017bafc6157800af917c24157400aaa0293a15700108680c13156c00a9916b1a156800abc9edca156401051033d8156000a887f9b9155c00fbb80329155800a7de6803155400a6609918,
  0x175000b9e26521174c00b59abb34174800b94080f7174400c0fdb21f174000b4c5e5cd173c00c2bfc5e5173800bfdb946a173400cb3d3c14173000c056b0fa172c00c3db0558172800cc833ed5172400b95a0099172000c0f5167f171c00d52f570f171800cbfeee9f171400c1ac6bad171000cf45246e170c00bf644744170800b9f15762170400b8670e01170000b50aba2416fc00b325357316f801170788f316f400a70e673716f000b57fffeb16ec00b570068a16e800aeed8f9716e400ada967cb16e000b448d10716dc00b685625316d800b09c82bd16d400bc5c9dd516d000afff7ca616cc00b5e8dab516c800bc6abc8e16c400b58348fc16c000ad6b110616bc00b33dca3816b80100b6a00716b400a999d24816b000a829285916ac00a7ec4fbc16a800acc3cfde16a400ab66fa2b16a000ade15557169c00ad0a146c169800abd84286169400a57318d8169000fcbacf8e168c00a7a51597168800a133ac83168400a7bb036e1680009fd3ffd3167c00a8910b40167800a01a1fb6167400a7f59195167000f1033f5e166c00a6bb1712166800a29182b8166400a9e1db90166000a3b3a4f7165c00a341a1b6165800a626f3b116540105184be0,
  0x185000a4efd5a8184c00a1e67cd7184800578aa6c5184400a127940a184000a632fdb9183c00a9885acf183800ad8c606f18340054acacea183000adfd1ca7182c00b0f9ae84182800a485288d182400b6f0520a182000b87f63a5181c00b7d7981c1818005adcf080181400afb2ab76181000bd96d41e180c00b77085a3180800b64ad699180400c0317362180000cf37463417fc0060601c4417f800cb134c6117f400c7f41ebe17f000c6236c4d17ec00caa85a4617e800b93156c017e400c905685417e000c332c4fb17dc00becc07d717d8005f1bca1517d400c7339d0e17d000c9d1bff717cc00c836705517c800d387be2317c400d8a5ee7e17c000db1945fe17bc00eb445fdb17b800d6d310fb17b400d93c9f9e17b00068e22e9c17ac00cfc4017c17a800cc7edbbf17a400e04a4b4d17a000cc32e5f0179c00c967fd41179800c77fded1179400d460d236179000c24eee3a178c00c219d253178800b3d7e46c178400c5de869d178000c18d818d177c00c3833924177800b3d10745177400c5b3dc15177000c0ab264b176c00578d6d54176800b8cbff20176400bd5eaa8a176000bcf46c6b175c00b7618c3e175800bc70cba6175400bdaaca1f,
  0x195000a928d5f5194c005794f9df194800a8037adc1944009dd770b81940004e180942193c00a886cd941938009c29ac671934009c238a221930004a78289f192c009d1c3b9d192800a1e581e0192400513ae9c5192000a125b9ac191c009e969a2319180050370d3b1914009a9481c7191000972d83c1190c009bc23f911908004cea5860190400987e6cf6190000a171832818fc004aa492ed18f8009937878418f4009865cc4c18f0009912ecbe18ec004e6b2c3118e8009b203eb618e4009be65b2618e0009ae525d218dc004ceaf0e818d800a0915c4418d4009e3c72c318d0009cb11be918cc004da2c10918c8009f054a2418c4009f1401c318c0009f9b553018bc0053d9bbf318b8009cd53dfb18b400a1d48f1218b00096ed51b718ac00542c2dc218a800a035290b18a4009cc3934f18a000a0ac804e189c00a7bef58e18980045a580c41894009db5803e189000a1a43585188c00a1c783641888004fff6cea1884009f465039188000a46accef187c00a2c84bc11878009e38a7c818740054aab4aa187000a6e0becf186c009fbae14b186800a60f7ab9186400aa0c4a891860004e7ce9d1185c00a8cfebf9185800a85aa97a185400a7c7b9da,
  0x1a500046d591271a4c008f7d6d781a48003f5923a21a44008e9c84a31a4000922b0b8d1a3c003a18b9a41a38008f2a21531a340046c207101a30008b296d861a2c00489fad4e1a28008a5a3b221a240049339f171a2000919492871a1c008cde42191a18004977f9081a14008d3f24851a10004a00d1581a0c008ffb4d9d1a08008aff75251a04004b047ac51a00008f11caa119fc0049b7c75d19f80090e056b119f4009be8431119f0004cb5be2319ec0095172ea219e8004d70bf9119e4009a1044e919e00098b31fdc19dc0053efcfc519d800a664a97d19d4005036fcfc19d000a37a192f19cc00a03f99af19c800551fc46319c4009feff16f19c00055916c4f19bc00a49d957e19b800a8ceee2d19b4005a633b1819b000b1e83f0d19ac00b21021b319a80050f4762719a400b5bda55919a000a4e844f2199c0053875f5c199800aaad265b1994004fcbd2d3199000a89a6d7a198c00a53a2ae91988005651df6a198400a5350a7a1980009d3c844a197c00558690ed197800a1e68f471974009e9921ca19700054b964dc196c009fd16a3c196800a4acff4a19640052d6ddfe196000a81d13de195c00a3360407195800587a47fb195400a5c85744,
  0x1b50003e71b7fb1b4c007ed486781b480040cb75501b4400801245941b40004186519a1b3c0083de36121b380040d0bd3f1b340082adedc41b3000419365b91b2c004083a3941b280085a65e4f1b240041992dfc1b200084e6ef8c1b1c004306c1c71b180086c1bac91b1400441565261b10008ae890801b0c0045f2d00b1b080088c9c9591b0400491917de1b000081467f5d1afc00491ce8fa1af8009127796d1af4004a5af7e41af000918562ff1aec004806ff2a1ae8004af0d6951ae4008e543ce11ae000485a49e31adc009011d9ef1ad800473703cc1ad400880b6b4e1ad000488b6ddd1acc009015b04e1ac8004a65dfdc1ac4009060b82a1ac0004a797d6c1abc008a1925591ab800489209cb1ab400954602111ab000480e21401aac00909e669d1aa80049f5c5c21aa40085d6b28b1aa00091069d061a9c0046950f151a98008ee77a281a9400478370301a90008347477e1a8c00451ecf681a88008c560f801a84004514d40b1a80008431765a1a7c00455414f51a78008874717c1a7400448c74fc1a700082b300b91a6c004464e3501a68008a864f0e1a640086847e131a6000471c5ce51a5c008d01865f1a580047b2137d1a540086b88c24,
  0x1c5000411738161c4c00724bf0e11c48003eb4b22b1c4400395a0fe21c400077e45a971c3c0036d783001c38003836b5bd1c340077c6b1461c30003a14f5191c2c00389c5c9c1c2800786840b41c240039e6a7531c20007b44b5cd1c1c003582d1071c1800387c24a81c140071db3e591c10004190e3881c0c0038a1bdfe1c080073cf769e1c04003f8680261c00003aeea8891bfc0074b160341bf8003a5c8e2a1bf4007c29f78e1bf0003985cc6b1bec003c7d291e1be8007eae977c1be4003b40f1ee1be0003bbe8e821bdc0079a4c9c21bd80043f497cd1bd40079a26ce71bd0003da4ed141bcc003c55e4a81bc8007f582ebb1bc4003c7b84f61bc0007840b10e1bbc003d4c38211bb8003c08398e1bb4007ec8df0b1bb0003c248b921bac007ab0466d1ba8003b3f08181ba4003f1f696e1ba00076d233e81b9c004551e0631b980076e6ddc61b94003fada2151b90007a0a8f331b8c003c7876c51b88003c88ea7a1b84007873070e1b8000440291621b7c00790c42741b78003c9937c61b74003f1367931b70007af5d45a1b6c00407b2f711b68007b873fc91b64003e2c3ac81b60007bd1843b1b5c003e7a8a471b58008591a1651b54003d747dac,
  0x1d50003acb16dd1d4c007ce98cb91d480044f16b321d4400415500f11d40003d38e3421d3c007749feef1d3800422ce4291d3400414931341d300038d2359c1d2c00791920791d2800407e62d51d240037ff80491d200041251c571d1c00776b600a1d180041cbe6041d140037bf07821d1000402f9db61d0c0078f47d201d08003acf5d9e1d040042eebc2c1d00007c0b99981cfc00387e800c1cf800425d11e61cf4003b5965951cf0007d9ed29c1cec00440a183d1ce800374f2c721ce40078cadedf1ce0004154dda61cdc00382316291cd800411898e01cd4006f27269a1cd0003f79b41b1ccc00399f84921cc80077a534d91cc4004031765a1cc00037f5a8681cbc007874043b1cb80039025caf1cb4003ee773a81cb00036eb04441cac00763cd0441ca8003826f4ef1ca4003ffcaa081ca00075a71e871c9c0039354a621c980037f662581c94007548b3c91c9000407c73a31c8c0037e587491c8800779f78c21c84003825ac0f1c8000374780011c7c0078d4ffac1c7800405fb40b1c74003874bdb01c70007841c4f91c6c003769188a1c68003a47befb1c6400790150f81c600037e98a1b1c5c0040a8aa161c580071bca28c1c5400373379a7,
  0x1e50003d76e1321e4c003d0ec8361e48003e219d361e440030313ddf1e40003d9bf8cd1e3c00798bacb01e38003bef6f011e34003e2606461e30003e1b77bf1e2c003e1f83831e28003bd3d2921e24007b9533f71e2000362184d01e1c003a20410c1e18003cb93b071e14003c2a0d181e100077b607df1e0c003b0015ee1e0800354c1eb11e04003d5b587d1e000039357da81dfc0077bce4331df8003aee702f1df4003c65c9c71df000342991eb1dec003d61e9341de800778acbf31de4003b72e9c61de00036c867061ddc00393d00ac1dd8003d3ba4e31dd4007a67d4761dd00033a27f0a1dcc003da81f901dc8003b4952441dc4003c67949d1dc00074dc777a1dbc003cae0af81db8003e1a8e591db400356c97a61db0007c62e4d01dac00408201301da80034fbf76e1da4003dc444b91da00040b5e3c81d9c0074247f6e1d98003f0577c01d9400358b83301d9000404023911d8c00801ebc831d8800359a4abb1d84004258653f1d80003ddca9a71d7c007ea88e1b1d78003e2b54e91d74003a4b205d1d7000418df6ef1d6c007b8a18a81d68003f2909bb1d64003a5d417b1d6000435bd1131d5c004447a0471d5800815e6db81d540044e44c17,
  0x1f50003c41c8051f4c003564f2671f48003723ab4c1f44003cd4acc61f40006ff5d2d51f3c003b8c31251f38003704cb121f340038850ae21f3000360d1fa91f2c003da49ccb1f280036cda28e1f2400370077ea1f20003d1e10ce1f1c0038115ea61f180070346fcd1f140039031be11f1000387e28541f0c00374ae79b1f08003854caf81f040038ce6cb41f00003cc05f7c1efc00389f62be1ef80071a3734e1ef4003dfecb791ef000365564c01eec0039409d131ee8003a3d84c41ee40039abe8ad1ee0003976e03b1edc003cf71def1ed8007360a8ab1ed4003914c6511ed00036df2e7e1ecc003a8beb661ec8003a1eacae1ec4003c5e1ced1ec000399a9c481ebc00397f35631eb8006dd804711eb4003798e0cb1eb00039d5ac531eac0039f6108a1ea80038a244fe1ea40038737c281ea000775e32b31e9c00376012431e9800388e07af1e94003ad3ce321e90003947053e1e8c00363f81851e88003ae1e4c61e840073db98431e800038e6b94b1e7c003c6c1f011e78003777ef601e74003ba9a4a31e70003d45c05c1e6c007853943a1e68003b85523e1e64003b25a7ac1e60003f29691d1e5c003fb18c601e58003cc084131e54007a7d0dea,
  0x2050003462f06d204c0032c9d36620480034b5935320440036aa72aa20400034ff147b203c003430a6c7203800351dfc2820340036de933920300036c4a384202c00323a085420280036c587172024003781c6f4202000323cb0f4201c0038c216f820180069eeb98f2014003715533c20100037d64a61200c003187417d2008003653318820040037411ce6200000346ec06d1ffc0036a010731ff80039df1d811ff40032da224e1ff00037cf53601fec00351ef50d1fe800384e72231fe40038afb5f41fe000336820d01fdc0038ff92051fd80033f28f4d1fd40038ba58d41fd0006d0073121fcc0034cc7d331fc800383f11b71fc400344d24d81fc0003bc3bb141fbc003818f29e1fb800353efdce1fb400383c96831fb00035448b231fac003a67e8861fa80034d500781fa4003504c4051fa0003919fd371f9c00342828da1f98006f47eeef1f9400384908211f900035022be21f8c0039c20a201f8800356202061f8400343c90721f800039a978131f7c00364b8a7e1f780037c8811e1f740035a16f471f700035b3d31a1f6c00392362201f68006ecc53d41f6400376442301f600034c9d2821f5c003b84f1aa1f58003685c5601f540035a71d57,
  0x21500031ce11c2214c003519293c214800331b8dec21440031c971e0214000323048c2213c003666d17b21380031d9776b21340031057f19213000344ef085212c003153817e212800344463cc212400342f20c62120003107f45f211c0031cf1de42118003203725621140034a55fb1211000340414f5210c0032739abb21080033b84db621040032b0ba2b21000032250dc220fc0033bcf73f20f800322e96b620f4003184216420f000331ada3f20ec003401c87520e800331e821c20e40032296de820e00031c5f02d20dc0034d9ba3620d800328ce9a820d40032978af920d00039e2961820cc002c46a21c20c80032b9e76f20c40032e7a9ff20c00032f12b3c20bc00344082da20b800338e4c5720b40033398d0b20b00033e146cd20ac0033925a3a20a80033e5a88f20a40033feea4e20a0003583019b209c0032beb2fe20980035cf6a6e20940034903453209000334656ea208c0031683c8320880034883fd52084003602b28b20800035c49939207c00341b9037207800345fb8aa2074003557113020700032cd6384206c003499e83b20680035a4f1f8206400353373c820600034ba36c7205c00323e24c9205800379df95d205400367ddfe4,
  0x22600031c7033d225c00307a7eb7225800311e04712254002d15b26722500031a6e639224c0031af50b02248002fdcf8e722400030ece9ac223c002df2cf242238003201a77c2234002ff0cf8622300032928724222c002e2074e522280031c9923e2224003332fd132220002dfa0d57221c0032ab37d1221800304a1df122140030728944220c00318f782d2208003422feb32204002ebef1ed220000333d310421fc002fe9cf1821f80030fff82221f400323b24e821f0003536490b21ec002eebbd8821e800348b232b21e4002eb41f8221e000342ca06e21dc002f476ee221d800354ddfab21d0002f5e049821cc0034b1b35621c8002f1fd95421c4003343faf021c000318962e721bc0032a5191221b80032ef420221b40032ff764121b000321fbcd321ac0032b728d221a80031bd0aff21a40032e71e3021a0002f2d987e219c0035e99bd52198002f7e8d53219400311ef82021900032f97738218c0031370d01218400329bd0a621800033287502217c003396bce021780033f178d021740030cf200121700033980365216c002fa5633621680036f9f7e9216400305fb48021600030e8aed7215c00360ee6e32158002f3cb63421540031d4a5ee,
  0x2384002d3f5c20238000315771732378002f73f2be2374002cfd8b5f2370002df080be236c002dddad392368002f0ffc3a2364002cfbf156235c002fd3f6b92358002d8cd02c235400311df2de2350002a59419d234c002e1685272348002ffd72c32340002d849db1233c003116d10d2338002c7c35772334002d686fda2330003038a83a232c002dba84d72328002f0e82852320002df9ab54231c002f5a5d072318002eb22d7823140031a719882310002ea987c8230c002fa5d05f2304002fd6bc5f230000324a23a622fc002d1fc67c22f800311a9c8e22f40030d5cf9322f0003128ddf622ec0030dd395d22e80030bab90822e000304fe14722dc002e860fc422d8003146a09522d40030052c6a22d0002e56fe5a22cc0033ad7a4d22c800305ca3a422c40031515c8722bc002d8fe91922b800311191b122b400311acb6a22b0002e544b7e22ac0032263c9e22a8003071480222a4002f430a2122a000315fe5682298003137dc2d2294002e7f2a28229000324346ae228c002e8446a0228800329d163922840032e3d70c2280002f968cd6227c0033c999f32278003247baf22274002dcb438a226c0031a9781f2268002f95260c226400326b3d49,
  0x24b8002d8b587924b4002b88f14624b0002a8885b924a8002d06d96624a4002bd898a724a0002d8c8e39249c002cfa20052498002aa5b1ae2490002daac173248c002b20deaf2488002af0bbdc2484002dd86f1b247c002b64079a2478002b87c8da2474002f38cdfb2470002a3c65932468002af55d1a2464002ba120342460002a8c2544245c002df507512454002c141dd52450002b5dd833244c002c9d2f812448002b71fbdf2444002e607a7a243c002c3966032438002b88a8cc2434002eb1e6092430002c3258972428002b799e9c2424002c4c186d2420002bb9fdcc241c002dd9c3072418002c50c7492410002d71ee13240c002e1addb12408002b7fc4d82404002e7185702400002df8793523f8002ea0cf6823f4002ed347c623f0002ec487bc23ec00313b5c5623e80030f6ee5223e0002f9915c823dc002d26cd4d23d8003095876f23d4002f47be4523d0002fbd7db223c80031777da423c40029d8567823c0002ffee5d423bc0030b5c1e023b8002e68a9dc23b000329395db23ac0031bd7f8723a80033009ed223a4003003749723a00031d0bfd0239c002e7c412723940031c2eb292390002ea8a9a9238c002f261a79238800310a4a54,
  0x260400286981b626000027824b5225fc00265bd38e25f40027d6efb225f00027d7d72325ec00283256b025e40027edc01825e00028b4a48f25dc002a6efe4c25d4002be4cfdc25d00028bac66e25cc002a7d430725c4002ae9f53025c00029d8671c25bc002b3dd7e425b40028a4b86125b0002a7867f825ac0028a7032d25a4002c00b0b725a0002882c4aa259c0028dc6d6f2594002891be822590002cab903c258c0028a6ca2f25840029155f4a25800029e13864257c0029aa25bd2578002a2cf1442570002a670669256c0029ec32412568002c096f912560002abedcde255c002b7da2dc2558002bee3b5a2550002bfb7239254c002dde43e32548002de1e4512544002d4e93f0253c002f25e3742538002df24c6d2534002ec61c61252c00325bd5192528002bf67b6b2524003039f16a2520002df0da0c2518002eb663d12514002d4d19462510002b3d75132508002f254ad92504002d708f322500002ae219f024fc003098929c24f4002e2912c524f0002b41171d24ec002e06f09e24e8002e3b9d2624e0002afbf04024dc002cb3cc0a24d8002b7805aa24d4002d6601e124cc002eba3b1724c8002a972c6524c4002d3ae24324c0002b1a1459,
  0x27680020a2cf0127640020484faa27600022fb52c22758001d8b5a8427540020a69215274c0020c8dc1e2748002117895c274000210b9ca2273c0021b5f0c727340021139676273000222ca77d272c00206a81af272400216e9d9127200021f2d3a527180021f5fa35271400215aa609271000222a0cf22708002293965727040021cecbb626fc0021daea2926f800218fd9b626f000229c8ad426ec0023d6770c26e80021d2ebfa26e0002258d91126dc0023a1bbd626d40020c3a7d226d00024743c6226cc0022951f6e26c40022e9addc26c00023ec17a426b800224270fc26b400234d9ea726b00023efd5f626a800233b5cea26a4002298ed8a269c0022d7a27a2698002543fe852694002210b70a268c0022ba5c1f2688002416e8db26840023d33ffc267c0023533c402678002334983a267000247edb74266c0024dc1a4726680023176d5e26600025313308265c0025a698d0265800248fe25526500024b344cf264c00256009eb2648002516fe5e26400022ef5ec9263c00265db0dc26340026164dc026300026878244262c00261ea699262400267353ba2620002858de76261c00263eb823261400267d665d2610002814e91a260c0024b9f9c2,
  0x28e8001d42616e28e4001d33271628dc001df5291028d8001bfcafb628d0001ed7c7eb28cc001d3de0c728c4001e42ea7128bc001e001a8c28b8001e32e1a428b0001df5983028ac001df0ef4828a4001c80f26828a0001dd5a23e2898001cccd3252894001e3eacde288c001c4c1a752888001eab94b12880001d7a1c77287c001dd679fd2874001e35d79c2870001d9b46692868001e3699aa2860001dc258ae285c001e2cb5d82854001e5256402850001e02eabf2848001df65c172844001d60eaf5283c001edc7efb2838001d9633272830001e2cc6f7282c001f0cba252824001dd3df062820001e815bf02818001e435a4b2814001fb56e07280c001ddc6fc62808001fa550062800001f3bbe6e27fc001fed881227f8001eba0f6927f0001f84952327ec001f747ff027e4001e3fd04f27e000204a3c7f27d8001fbfe73a27d4001e7ffbd427cc001fe7283127c8001efa464b27c0001fd40c4227bc001fb6bc9a27b400202b445727b0001f2bbba227a8001f9777e727a40020a3c2f3279c001f25027f2798001fdda8822794001fae244d278c00209376942788001ff07b12278000206a032e277c001fdaf85b2774002063b59d277000204d68c2,
  0x2a88001b6e721a2a80001abacae92a78001b3f543d2a74001bd9273e2a6c001bed98542a64001aeb8ddc2a60001b8ed81d2a58001c9339842a50001c25aa862a4c001ccc4d3e2a44001db3b60d2a3c001d427c152a38001d897f9b2a30001c808abe2a28001cb380c52a24001cf5c08f2a1c001ce2610d2a14001d70844d2a10001cc090892a08001c1120302a04001c8740c729fc001cbe02be29f4001b99248729f0001cf386f429e8001b3b8cb129e0001cbd522129dc001c218fba29d4001c58c06029cc001c4bafe529c8001b79fe7729c0001c545e6729bc001b68e28e29b4001bb1c71029ac001c68d0b429a8001c05b2ca29a0001c597424299c001c3bfc242994001b6cc71a298c001c01f0452988001c72bce72980001c5cee58297c001cb470d32974001c8dcfeb296c001c359f7f2968001d5ce2f22960001de5704e295c001c1a8c8d2954001d7e69e5294c001de1468f2948001cadf7412940001e9dc122293c001de539952934001dcb74d3292c001e4a21ef2928001e1e03ed2920001dc124ef291c001d630e1d2914001cdad1622910001ca4da052908001cddb6162904001e8ecf3d28fc001c27987028f4001d4582d428f0001c6dcdc5,
  0x2c4800144051b22c400014beed862c380014ead6e32c3000155e00c42c28001562a8072c24001555ab0e2c1c0014b485242c1400158e0d822c0c0015a0b3242c0400159e50b22c000015d1401f2bf800161917982bf000163deadb2be800163c8ebc2be000167c25a42bdc00157954512bd400164090b02bcc00165d0a942bc400164c1af92bc0001777c7cf2bb80014fdffed2bb00016c1e83f2ba80016fcb1432ba00016622ed82b9c0017bebb512b9400172e124b2b8c0017fcb1d22b8400173d78f42b8000177cb4a72b7800170562ab2b700017c880632b6800180b940f2b6400173d87752b5c00180485202b5400175756742b4c0017dbc1fc2b480017c077482b4000172b89c42b380017cae9502b3000173c06342b2c001835c1f82b2400170687d82b1c00186de4a12b14001758eea42b100018ac043d2b08001805c0ed2b000017c76dc32afc00194507322af40017cc31722aec0019f56fed2ae400190bb3aa2ae0001907eedc2ad800194ec4c92ad000191d24a52acc001a0b9f992ac4001a159cf72abc00199df4912ab8001999af722ab0001c1cfdbc2aa8001b68c15a2aa0001ad101412a9c001b82be092a94001b562d302a8c001ac546f3,
  0x2e2c001263dd1f2e24001264ed362e1c0012713fcd2e1400135e563a2e0c001385b4b12e04001345f2b92dfc0013e20b3c2df40013b363c92df00013dc58672de80013aea4b92de000148189f02dd80014d787382dd000146084942dc8001567208f2dc0001456549e2db80014f2495d2db000145c391c2da8001406c90d2da000144a33842d9800146fe3ee2d90001396d3072d880014c8e6802d8000142305d02d7800141f055f2d7000141d9e8c2d6c00142afc992d6400135fb1a72d5c0014a913702d5400135e13b12d4c0014571e8d2d4400141959892d3c0013e5bdcb2d3400145766dd2d2c0013f070fb2d2400146e50972d200013b21a122d18001432fd942d100014db157e2d080014632d312d0000150b61372cf8001432a8572cf00013ece1a32ce8001483bb492ce00013b5994f2cdc0013ba42de2cd40014b86cac2ccc0013f82a562cc40013cf04ec2cbc00156f4a882cb40013e97cce2cac00142bf2e62ca800141334ee2ca000143defd42c980014a36bc82c9000142682b32c88001436517c2c800014c8d0b62c7800142813d12c7400146224882c6c00141e9b7f2c6400146cf3af2c5c0014f898682c5400148b7f662c50001463f672,
  0x3040000eba3bf23038000defbd90302c000e4e3c483024000e623c90301c000e072bfb3014000e2c020a300c000df981923004000e8b46532ffc000e2062092ff0000e4d078a2fe8000e877fb12fe0000eb2457e2fd8000ebb21c42fd0000ebc807a2fc8000ea9f73b2fc0000edf587b2fb8000ebf5cc72fac000eb30d352fa4000eee4a272f9c000f2998fa2f94000f39c26a2f8c000f112ba42f84000f14f7af2f7c000e7db3d12f74000f3419d02f6c000f65579f2f64000f7f4e352f58000f6046c82f50000f8746032f48000fc1b4462f40000fc14d6c2f38000f33aa102f30001010c66a2f28000f7b348b2f20000fe961d92f18001018fb082f10000f9be4e12f08001036f8692f00000fd994032ef80010741db42ef000101468142ee80010a973332ee00010e7c9892ed40010fff9cc2ecc0010c2f5562ec40010ee07d92ebc001130a7962eb40010a7644a2eac00116ec0eb2ea400112a58b62e9c00112b2dc42e940010f674ca2e8c0011faa18e2e840011044d952e7c0010f5515b2e740011389a062e6c0011c4c8132e64001175564b2e5c001177a3222e5400117508dc2e4c0011a505052e440011e16def2e3c00124db7502e34001213c826,
  0x3284000aa7f8d83278000b3239d53270000abaabdc3268000b242ac9325c000b247d683254000b3ca80a3248000b309dce3240000b600f7e3238000b66e331322c000b6c04293224000b335841321c000b86aea93210000b90fa573208000b2603233200000be5418431f4000bacb62031ec000b9b0c3231e4000bb31ed031dc000b77350831d0000bc1152b31c8000b9d040331c0000bfa836331b4000bab048b31ac000b78cba631a4000c15fb5a3198000bc390203190000bd916a53188000bf213303180000c3446a53174000c220ed3316c000c54d1353164000c2c0104315c000c28f5903150000c69043e3148000c5cbe2c3140000c781ec63138000d0c27ea312c000bdca7723124000cc24ed4311c000cce86fd3114000cbe94d03108000d1c88fd3100000d37d49a30f8000d3e882630f0000d25490f30e4000cdc7d0130dc000d18ff8030d4000d448c2930cc000d90bf2d30c4000d20a43d30b8000dc4f63630b0000d626d9230a8000d95941430a0000de703db3098000d8981ea308c000e30a2d33084000e0441cf307c000df7ccba3074000dd8b116306c000e77a2fd3060000e0cf0673058000edb43f73050000e3342c33048000e34ff4f,
  0x3500000919d44e34f40008fe837834ec0008f7ad3434e00008ec6ed534d40008ec72d234cc00091dfc7934c00008f0afda34b80008f1a6d734ac0008f5c52934a0000936fa0f349800091c9548348c00093d9d6d3484000958b82f3478000906ae21347000098a464534640009a9def2345c00096f3e5434500009ac20a134440009c4b8e0343c000997cd6c3430000a296c3634280009f5ea27341c000a047ead3414000a549f4434080009ff1b973400000a478fea33f40009e5695033ec0009f8f25233e0000a2c340e33d80009bd84c733cc000a4eb16d33c40009df368133b80009fd754a33b00009e880c133a40009d345f9339c000a0ca2043390000a26e5be33880009b19e23337c000a7c21313374000a5b92b2336c000a31157e3360000a7697973358000a31a482334c000a2efcb43344000a67250c33380009e45e2d3330000a6549bd3324000a27d3b2331c000a316b453314000a1ead1c3308000a56d2983300000a34fda132f4000a64c92e32ec000a507cb832e4000a7c021e32d8000a84078f32d0000a7b262532c4000a58328b32bc000a61b3a232b4000acf916832a8000a75971c32a0000a7f23f53294000ade3eb4328c000ab1382e,
  0x37bc00066a747e37b400066c670f37a8000651d216379c0006a43d68379000068559ea3784000693465a3778000698eb42376c000682abf637640006b144593758000698605f374c00069faacc37400006878c9337340006c1941e37280006b6ea0537200006e5b2a837140006ff6a5537080006caed9836fc0007140b1d36f0000701050d36e400073cca4c36dc00073b08d836d0000733782636c400072bc41e36b8000720fc1036b000079b10f736a400073ad72236980007601fbf368c000771db3f36800007cf39a236780007eb06fc366c0007cd601036600007ed2e1336540007cb7093364c0007f43cff36400007e2e34136340007d32fdc362800081ac17536200007f5fc6e361400081cf1de36080008142cd836000007f094fd35f400087c72ff35e800087f1d4835e00008b74edf35d40008a392f335c800090e30aa35bc0008df82a235b40008ca528735a800089413d2359c0008ceb8b635940008c8dcb335880008ff9b16357c0008f1e2e43574000870d4b335680008e65c45355c00089d9c0435540008b19cb635480008ba40bb35400008c2bd1c35340008f6b52c35280008f8391a35200009064b1e35140008e222bb35080008edb14e,
  0x3ac80004b3a5573abc0004cbfe603ab00004d35ded3aa40004d563043a980004ffdc063a880004f921243a7c00050eb9453a7000050b875e3a6400052c01743a580005093d283a480005046bba3a3c0004f08e713a30000502376b3a240004f8c6dc3a180004ed3e963a0c000516211a3a00000505818f39f0000506a8b039e400053b895239d800052dba0e39cc00052fc20d39c000051ee13f39b400052a213039a800051a96bf399c0005426faf3990000545f994398400054aa913397800053380df396c00055bfdf1395c000527598d3950000538575d394400054e668e3938000570e43b392c0005465c83392000056b87783914000567cbb5390800058140f138fc00057f122838f00005a4527638e400059b3e1b38d80005a0f49638cc0005b6ef8938c00005c99c0338b40005b1b01d38a80005ce8222389c0005ed7d2f38900005d1825638840005dd1ceb38780005f48639386c0005e324b638600005f9f2d9385400060adc9b38480005f810c4384000063f8e2238340005cafee738280006146edb381c0006240b9c3810000610d0b43804000649a82637f800062b1ecb37ec000647b90e37e0000662644437d400063db67d37c8000654365f,
  0x3e30000349d2ed3e2000033bd2d63e1000034c14973e04000359c1c43df400036107913de800035872183dd80003407a963dcc00035d68c23dbc00035ac3d73db000034f20673da0000359d1033d94000354a7b03d8400037548a23d7400035957613d6800037771cf3d5800036c8da43d4c00037852f43d400003886a2e3d3000038061843d2400038d824e3d14000393298f3d08000393442b3cf80003a576713cec00039aee2e3cdc0003a9048a3cd00003a6af4c3cc00003b373af3cb40003c920ab3ca80003cfe8453c980003df2e163c8c0003d51f913c7c00040b530d3c70000424957c3c64000403b1ec3c5400040fabab3c480004314d353c3800041e4be83c2c00046e2eb73c2000046411a13c1000045f6db63c0400046c18e93bf8000458435c3be800047314803bdc00045691ba3bd000046d35f73bc000047fc1483bb40004a04ec73ba80004cddcfc3b980004a005223b8c0004acb3db3b800004a3876f3b740004a8dc4e3b6400049e9f603b5800049732003b4c000488ebf83b3c0004a90f853b300004a6cc343b240004b695883b180004b53a0f3b080004a6eed03afc0004a976ad3af00004c7dbad3ae40004a92ed43ad80004992a75,
  0x42000001ff7d4e41f000020a50d841e00002025c8441d0000208599c41c00002072d9841b000020cda9f41a00002206b0041900002042df0418000021ac89c41700002231f504160000228b2ad415000023133bf414000022a7907413000023874a2412000023fcc22411000023758ff41000002479a7040f00002470d9640e000024b8f8b40d000025369e740c0000265b83a40b000025e497440a0000265760540940002738a5f40840002780587407400027701fb406400027ea76c405400027fdd80404400028588524034000298dbb240280002ae8f5140180002b0a62e40080002b0007d3ff80002a5622e3fe80002afcb3a3fdc0002ad59553fcc0002b7cd063fbc0002bc20fe3fac0002b9a7143fa00002b495813f900002bc9d4f3f800002d31e8c3f700002c6c02a3f640002d59bbd3f540002e5042b3f440002faa2093f34000307a11f3f2800030a4f1c3f1800030be31f3f080002ee7b8a3efc0002f7fb643eec0002f5225d3edc0002f24a8e3ed000030851913ec0000307fc663eb000031957bb3ea4000308cb3a3e940003057ebc3e840003282b073e780003302be63e6800033068ed3e5800033655283e4c000347f88d3e3c0003478f0e,
  0x4650000157de16463c00015273be462800015514d54618000153d0f84604000160567745f400015d88a345e0000156551645d000015974b245bc000157838045ac0001592a75459800015d49bf45880001597cba457400015dd83d456400015aaea24550000168788445400001626260452c000162144a451c00016fe65f450800017401b244f800017c759844e800017d708544d400018a961444c40001865bf844b000018d507544a000018e259344900001953882447c00019444dc446c000192a57e445c00018d1de9444800018c24d44438000195317a44280001916e8744140001966b3644040001a121f643f400019d4a4243e00001ac9c2343d00001a95ce743c00001b5128343b00001b2fe2d439c0001afd913438c0001b43ede437c0001ae9f43436c0001b5404f43580001b8a7ee43480001b7885043380001bcc06843280001b672dc43180001c275f043040001c5b17a42f40001d11ec342e40001cdffd842d40001d1cc1042c40001d3adf042b40001d2647842a00001e03e1142900001e8dff342800001e0c42342700001e2b07142600001ece8e742500001ec148942400001ee03bb42300001f64f9f42200001fa7b6542100001fb2d81,
  0x4b380000b2c7504b240000b46ea54b0c0000b03a734af80000b2ef684ae40000b2833b4ad00000b181d54abc0000b76a374aa40000b78df44a900000bb7c894a7c0000b74dfd4a680000b7b7924a540000bb995f4a400000bed78e4a2c0000bf59714a140000c199d14a000000c22d4b49ec0000c48d9749d80000c5d4f049c40000c78d0e49b00000c9d2fe499c0000cf324549880000cf35af49740000cf0bec49600000cf6ca0494c0000d633aa49380000d6231949240000d5c3f549100000d9878048fc0000db099348e80000e1b66d48d40000db406848c00000e38ba748ac0000e4bfec48980000e5c4be48880000e9ede848740000e7cc1148600000ef0d17484c0000ee21eb48380000f0287248240000f4d90f48100000f288da48000000f6595747ec0000f7c1cd47d80000fcbcac47c40001005fe347b0000103628747a000010543a0478c0001082314477800010fe5814764000115a56c47540001151d8047400001146396472c00011de6ae471c00012171f3470800012d4d8a46f4000133ad3146e4000131883746d0000136243346bc0001353b9f46ac0001409183469800013d3fa646840001444c084674000145d1b74660000150715a,
  0x50e0000055db9650c40000576a2050ac000058d2fe509400005acd53507c000059e108506400005a7b4c504c00005be30f503400005e4dd7501c00006067bc500400005fecb84ff000005ea0c64fd8000061febe4fc00000633e674fa800006552d44f90000066f47c4f78000067c1c24f6000006741ca4f48000068e9704f3000006aec154f1c000069a96a4f0400006dfabb4eec00006eb40e4ed40000736ee94ec0000075b3a74ea8000073bab04e9000007744bb4e780000774c304e64000078fa284e4c00007915c64e340000783bb44e2000007b3ad74e0800007a99c34df0000079feae4ddc00007e6e714dc400007d87104dac000080134d4d9800008224314d80000086a6d84d6c00008656314d54000087102d4d3c00008c5d364d2800008f4a8f4d1000009025994cfc000090b4094ce40000952e8e4cd0000094abc24cb800009ac7c24ca40000a12fd94c900000a181354c7800009f27f14c6400009f4d8a4c4c00009d876c4c3800009d089c4c2000009d5e7a4c0c00009edd094bf800009f82444be00000a076fd4bcc0000a1f3ff4bb80000a66ae54ba00000a72a5a4b8c0000a9e4bd4b780000ad5b0e4b600000aebb124b4c0000b1f842,
  0x5770000026f1c75754000027616057380000283b74571c000028a9ee57000000293d2156e400002aa5fc56c800002cb1d956ac00002da708569000002d9ba0567400002e9608565800002e6e11563c00002dfb8b562000002e7fff560400002fa69e55e80000304d5155cc000030705155b4000031ae875598000031daf6557c00003260f75560000032d7885544000034767f552c00003512375510000036111e54f4000035e75254dc000035c5ad54c0000034b50754a4000035d8dc548c000035ab795470000035fa825454000037148f543c000037aaed5420000038f4cb5408000038db6b53ec000038761053d0000039f55053b800003b6f31539c00003b9c04538400003c4785536800003ce204535000003e25a1533800003fcd4a531c000040a73f5304000042243052e8000042e5b952d0000042b9f052b80000435a94529c000044ceae5284000046afc8526c0000472420525000004872c3523800004acf2f522000004b5683520800004d86c651ec00004d7eaa51d400005065f951bc0000517bfa51a400005175df518800005118485170000050e1f95158000052047e51400000525e7351280000533e325110000054633150f80000541892,
  0x5f2c00000ecb205f0800000ecbf35ee800000ee5e65ec800000f1ff25ea400000f314e5e8400000f61965e6400000fb19d5e4000000fe2ad5e20000010518f5e00000010e19c5de000001115f65dc000001158af5d9c000011b2755d7c000012824c5d5c0000135f8a5d3c0000134fd05d1c000013a67a5cfc000013bce05cdc000013b68a5cbc000013b79f5c9c0000141b305c7c00001461765c5c000014938f5c3c00001500445c1c000015902e5bfc000016063f5be000001634135bc000001597785ba00000160aae5b8000001658f45b60000016de815b44000017346e5b2400001765bd5b0400001752995ae4000017cd305ac8000018110f5aa800001839a65a8c000018a4c25a6c000019080a5a4c00001976f25a30000019cd3f5a1000001a6c8759f400001acec659d400001b3a8059b800001b943f599800001c7bcb597c00001d230e595c00001c778e594000001d6a27592400001df79d590400001e6aa758e800001eccb458c800001f9cb558ac0000201584589000002036fb5874000020c0965854000021a1ec58380000217330581c000022274f5800000022b7ae57e4000023a46c57c40000245d5457a8000024d186578c00002641b2,
  0x68640000044bfa683c000004632f681400000490a067ec000004c23f67c4000004ec3b679c000004f629677400000509f4674c0000054b296724000005726566fc000005678466d8000005819966b00000058cb066880000058aa06660000005a037663c000005dbd66614000005dbff65ec000005e92165c80000060a2465a00000062c036578000006580565540000066991652c00000661c365080000066bb564e00000068bf164bc000006c01c6494000006e04264700000070801644c000007137f64240000075d596400000007781e63dc000007b06263b8000007e83463900000082619636c000008460f634800000861a863240000088dfa6300000008ef8462dc000008fbcb62b80000091681629400000924c362700000094c5d624c0000093d9662280000097c156204000009c49661e0000009ecc261bc00000a297e619800000a2573617400000a5338615000000a7693613000000aaab6610c00000add8660e800000afd1b60c400000b357c60a400000b5daa608000000ba301605c00000bdeee603c00000c31c4601800000ca8ec5ff800000cec6d5fd400000cee875fb400000d40235f9000000d4cf45f7000000dc28c5f4c00000e2b82,
  0x739c000000f5f97368000000fc347338000001038a7308000001081272d8000001128772a40000011bfb72740000011cde72440000011d86721400000127a071e40000012b3d71b4000001338b718400000138ca715400000143b4712400000150f070f40000015a2970c40000015e3b709400000169a770680000017adc70380000017f9c70080000018c406fdc00000197ed6fac000001aa8b6f7c000001ba6e6f50000001bf2b6f20000001cb026ef4000001d0fd6ec8000001e37a6e98000001f1e16e6c000001f4c66e4000000208086e1000000224ca6de400000228176db800000231276d8c00000236fd6d6000000249306d3000000246a46d04000002510d6cd800000262da6cac00000277d06c800000028ec96c5400000292566c2c0000029ec46c00000002ad326bd4000002bca26ba8000002b9e36b7c000002c22d6b54000002d03e6b28000002dac36afc000002f82a6ad4000003001d6aa80000030e2d6a80000003227a6a540000032bbc6a2c0000033a4c6a00000003529a69d8000003617e69ac0000037c44698400000394da695c000003b36b6930000003c2296908000003cf4168e0000003e4b568b8000003fa60688c0000041c63,
  0x818400000024a5814400000025d78108000000276480c8000000296a808c0000002b0380500000002c0e80140000002dbd7fd400000031217f9800000032aa7f5c00000034007f2000000034f07ee4000000372e7ea80000003a857e6c0000003b747e300000003d1d7df80000003f777dbc000000424e7d8000000042bc7d48000000446d7d0c000000475b7cd400000049467c9800000049557c600000004b007c240000004b4f7bec0000004d627bb40000004ec07b7c00000051847b4400000054ce7b0c00000057507ad000000059cc7a980000005caa7a6400000060837a2c000000638b79f4000000679979bc0000006b4d79840000006ef5795000000072177918000000783178e000000079dc78ac0000007bff787400000082ba784000000088f578080000008c0f77d400000090e977a000000099cc77680000009b5377340000009c7b77000000009c8c76cc000000a3107698000000a8087664000000a9cf7630000000af3875fc000000b52975c8000000bae97594000000bb7d7560000000bf387530000000c39574fc000000cc0774c8000000d2567494000000db797464000000e03b7430000000e5f67400000000f06673cc000000f2ec,
  0x933c000000033592e8000000035492980000000372924c000000039991fc00000003bd91ac00000003ec915c00000004229110000000046a90c000000004a4907400000004d2902400000005348fd8000000057b8f8c00000005b78f4000000005f18ef400000006558ea8000000066e8e5c00000006988e1000000006ef8dc800000007238d7c00000007638d3000000007908ce800000007a58ca000000007f68c5400000008208c0c00000008798bc400000008f18b7c00000009598b3400000009d08aec0000000a2a8aa40000000a918a5c0000000b368a140000000ba189d00000000bd589880000000c3989400000000cd888fc0000000d9588b80000000e5088700000000ed4882c0000000f7187e8000000107e87a400000010cf8760000000111f871c00000011e086d80000001241869400000012d686500000001390860c000000146c85cc00000014f6858800000015c485440000001714850400000017c884c400000019508480000000195f844000000019b684000000001a9b83c00000001bcd83800000001cf483400000001d5083000000001dc182c00000001f0382800000001fff824000000020f38200000000224581c4000000235d,
  0xaa8c000000001eaa200000000020a9b80000000023a94c0000000025a8e00000000028a878000000002aa810000000002ca7a4000000002ea73c0000000030a6d40000000034a6700000000039a608000000003da5a00000000040a53c0000000042a4d80000000047a474000000004ba410000000004da3ac0000000050a3480000000054a2e40000000058a280000000005ea2200000000064a1c0000000006ca15c0000000073a0fc000000007aa09c0000000085a03c000000008d9fe000000000929f80000000009d9f2000000000a59ec400000000ab9e6400000000b29e0800000000b89dac00000000c29d5000000000c69cf400000000cf9c9800000000d99c4000000000e69be400000000f69b8800000001019b3000000001119ad8000000011e9a7c00000001299a24000000013899cc0000000146997400000001569920000000016f98c8000000018c9870000000019d981c00000001bb97c400000001cf977000000001da971c00000001e696c400000001fc9670000000021e961c000000023995c800000002549578000000027f9524000000028994d00000000298948000000002b9942c00000002dc93dc0000000304938c0000000321,
  0xc18c0000000001c1000000000001c0780000000001bff00000000001bf680000000001bee00000000001be580000000001bdd00000000001bd4c0000000001bcc80000000002bc440000000002bbc00000000002bb3c0000000002babc0000000002ba380000000003b9b80000000003b9380000000003b8bc0000000004b83c0000000004b7c00000000004b7400000000004b6c40000000005b6480000000005b5cc0000000005b5540000000006b4d80000000006b4600000000006b3e80000000007b3700000000007b2f80000000008b2800000000009b20c000000000ab194000000000bb120000000000cb0ac000000000db038000000000eafc8000000000faf54000000000faee00000000011ae700000000011ae000000000012ad900000000013ad200000000014acb00000000016ac440000000018abd40000000019ab68000000001baaf8000000001c])

set_option maxHeartbeats 60000000 in
lemma cp6 : six stepP beta0 = p6 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cp12 : six stepP p6 = p12 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cp18 : six stepP p12 = p18 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cy6 : six (stepY p18) (den-1) = y6 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cy12 : six (stepY p18) y6 = y12 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cy18 : six (stepY p18) y12 = y18 := by
  decide +kernel

set_option maxHeartbeats 60000000 in
lemma cv : values p18 y18 := by
  decide +kernel

lemma numerical : verified := certify cp6 cp12 cp18 cy6 cy12 cy18 cv

end CircuitMean

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_07261_c2.main) :=
  CircuitMean.solved CircuitMean.numerical
