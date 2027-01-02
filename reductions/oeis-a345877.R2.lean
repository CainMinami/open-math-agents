import OMAStatements.S_oeis_a345877

/-!
# A345877 via gaps and timing in occupied blocks

Altug Alkan's conjecture, also MathOverflow 396438. Write q = i+1.
At scale X = q^(4k), H1 asks for one visit per block of length sqrt(X).
H2 concerns only occupied blocks of length q. A single visit with
n+1 congruent to twice its value suffices anywhere within such a block.
The estimates are open. Neither places a time bound on visits.

Related work on the same recurrence: @ddanila's mo-396438.R1 proves the
two-round inverse count B used here, @Amaya12138's mo-396438.R2 studies
relative gaps and blocked successors, and @minimumnz's mo-396438.R3
bounds phase deficits conditionally via an inverse tree. See also
@tarnhold's oeis-a345877.R1 on the division cascade.

Here a missing target forces disjoint families of empty or mistimed
blocks. Each family extends over many scales. H1 gives a hit somewhere
in each family. Following its ancestors, a good block yields a visit to
the parent value at phase zero, possibly via a different member of the
block. This forces at least a constant times B^k exceptional blocks.
We count no loss for missing individual labels in an occupied block.
-/

namespace OMA.R_oeis_a345877_R2
open OMA.S_oeis_a345877

/-- Each of the consecutive square-root length blocks contains a visited value. -/
def H1 : Prop := ∀ i : ℕ, 1 ≤ i → ∃ K : ℕ, ∀ k ≥ K,
  ∀ b : ℕ, b < (i+1)^(2*k) → ∃ n : ℕ, 0 < n ∧
    b * (i+1)^(2*k) < a i n ∧ a i n ≤ (b+1) * (i+1)^(2*k)

/-- On arbitrarily large scales only a small exceptional set of occupied
q-blocks need lack a visit with the specified timing. -/
def H2 : Prop := ∀ i : ℕ, 1 ≤ i → ∀ C K : ℕ, ∃ k ≥ K, ∃ E : Finset ℕ,
  C * E.card < ((i+2)/2 * ((i+3)/2))^k ∧
  ∀ b : ℕ, (b+1)*(i+1) ≤ (i+1)^(4*k) → b ∉ E →
    (∃ n : ℕ, 0 < n ∧ b*(i+1) < a i n ∧ a i n ≤ (b+1)*(i+1)) →
    ∃ n : ℕ, 0 < n ∧ b*(i+1) < a i n ∧ a i n ≤ (b+1)*(i+1) ∧
      (n+1) % (i+1) = (2 * a i n) % (i+1)

section

private lemma step {i n : ℕ} (hn : 0 < n) :
    a i (n+1) = if i+1 ∣ a i n then a i n / (i+1) else n+1-a i n := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma bound {i n : ℕ} : a i n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : 0 < n
    · rw [step h]
      split
      · exact le_trans (Nat.div_le_self _ _) (by omega)
      · omega
    · obtain rfl : n = 0 := by omega
      exact le_rfl

private lemma divide {i n k : ℕ} (hn : 0 < n) (hx : a i n = k*(i+1)) :
    a i (n+1) = k := by
  rw [step hn, hx, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

/-- If the lower arm is d steps short of a multiple and the opposite
arm avoids multiples for d increments, it wins at time n+2d. -/
private lemma race {i n x d y : ℕ} (hn : 0 < n) (hx : a i n = x)
    (hd : d < i+1) (hy : x + d = y * (i+1))
    (safe : ∀ j < d, ¬ i+1 ∣ n+1+d+j) : a i (n+2*d+1) = y := by
  have bx : x ≤ n := hx ▸ (bound (i:=i) (n:=n))
  have climb : ∀ j ≤ d, a i (n+2*j) = x+j := by
    intro j
    induction j with
    | zero => intro; simpa
    | succ j ih =>
      intro hj
      have low : ¬ i+1 ∣ x+j := by
        intro h
        have h' : i+1 ∣ x+d := hy ▸ dvd_mul_left _ _
        have := Nat.le_of_dvd (show 0 < x+d-(x+j) by omega) (Nat.dvd_sub h' h)
        omega
      have high : ¬ i+1 ∣ n+2*j+1-(x+j) := by
        intro h
        apply safe j (by omega)
        rw [show n+1+d+j = n+2*j+1-(x+j) + y*(i+1) by omega]
        exact dvd_add h (dvd_mul_left _ _)
      rw [show n+2*(j+1) = n+2*j+1+1 by omega, step (by omega), step (by omega),
          ih (by omega), if_neg low, if_neg high]
      omega
  exact divide (by omega) ((climb d le_rfl).trans hy)

/-- A well-timed visit anywhere in a q-block reaches the parent at phase zero.
At distance d below the upper end, the opposite arm runs from -d to -1
modulo q during the d pairs of reflections. -/
private lemma timed {i n b : ℕ} (hn : 0 < n)
    (lo : b*(i+1) < a i n) (up : a i n ≤ (b+1)*(i+1))
    (h : (n+1) % (i+1) = (2*a i n) % (i+1)) :
    ∃ t : ℕ, 0 < t ∧ a i t = b+1 ∧ t % (i+1) = 0 := by
  let d := (b+1)*(i+1) - a i n
  have ex : a i n + d = (b+1)*(i+1) := by unfold d; omega
  have hd : d < i+1 := by rw [Nat.succ_mul] at ex; omega
  have phase : (n+2*d+1) % (i+1) = 0 := by
    rw [show n+2*d+1 = n+1+2*d by omega, Nat.add_mod, h, ← Nat.add_mod, ← mul_add,
        ex, ← mul_assoc, Nat.mul_mod_left]
  refine ⟨n+2*d+1, by omega, race hn rfl hd ex ?_, phase⟩
  intro j hj bad
  have div : i+1 ∣ n+2*d+1 := Nat.dvd_of_mod_eq_zero phase
  have := Nat.le_of_dvd (show 0 < n+2*d+1-(n+1+d+j) by omega) (Nat.dvd_sub div bad)
  omega

/-- The allowed distances d are in two intervals. Parameterize their
union by a single consecutive range, with distinct outputs. -/
private lemma choices {q r : ℕ} (hr : r < q) :
    ∃ D : ℕ → ℕ, Function.Injective D ∧
      ∀ j < (q-1-r)/2 + 1 + (r+1)/2, D j < q ∧
        (r + 2*D j < q ∨ (q ≤ r + D j ∧ r + 2*D j < 2*q)) := by
  let a := (q-1-r)/2 + 1
  refine ⟨fun j => if j < a then j else q-r+(j-a), ?_, ?_⟩
  · intro j k
    dsimp only [a]
    split <;> split <;> omega
  · intro j hj
    dsimp only [a]
    split <;> omega

private lemma safe_digit {q n r d : ℕ} (hr : n % q = r)
    (hd : r+2*d < q ∨ (q ≤ r+d ∧ r+2*d < 2*q)) :
    ∀ j < d, ¬ q ∣ n+1+d+j := by
  intro j hj
  rw [show n+1+d+j = n+(1+d+j) by omega, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod, hr, Nat.add_mod_mod]
  rcases hd with h|h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma rate {q r s : ℕ} (hr : r < q) (hs : s < q)
    (flip : q % 2 = 0 → s % 2 ≠ r % 2) :
    ((q-1-r)/2 + 1 + (r+1)/2) * ((q-1-s)/2 + 1 + (s+1)/2) =
      (q+1)/2 * ((q+2)/2) := by
  by_cases he : q % 2 = 0 ∧ r % 2 = 1
  · rw [mul_comm]
    congr 1 <;> omega
  · congr 1 <;> omega

/-- Prepend an admissible low digit to a family of inputs.
Inputs are stored as value minus one. Their low digit identifies the
chosen branch even when two branches have the same resulting phase. -/
private lemma extend {i r m L h c : ℕ} (hr : r < i+1)
    (ih : ∀ s < i+1, ((i+1) % 2 = 0 → s % 2 ≠ r % 2) →
      ∃ S : Finset ℕ, S.card = c ∧ ∀ x ∈ S, x / L = m ∧
        ∀ n : ℕ, 0 < n → n % (i+1) = s → a i n = x+1 →
          ∃ t ≥ n+h, a i t = m+1) :
    ∃ S : Finset ℕ, S.card = ((i-r)/2 + 1 + (r+1)/2) * c ∧
      ∀ x ∈ S, x / ((i+1)*L) = m ∧
        ∀ n : ℕ, 0 < n → n % (i+1) = r → a i n = x+1 →
          ∃ t ≥ n+(h+1), a i t = m+1 := by
  let q := i+1
  have pq : 0 < q := by unfold q; omega
  obtain ⟨D, dinj, hd⟩ := choices hr
  let u := (i-r)/2 + 1 + (r+1)/2
  let phase (j : ℕ) := (r+2*D j+1) % q
  have prev (j : ℕ) := ih (phase j) (Nat.mod_lt _ pq) (by
    intro he
    unfold phase
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero he)]
    omega)
  choose S sc good using prev
  let f (j y : ℕ) := y*q + (q-1-D j)
  let A (j : ℕ) := (S j).image (f j)
  have cut (j y : ℕ) : f j y / q = y := by
    apply Nat.div_eq_of_lt_le
    · unfold f; omega
    · unfold f; rw [Nat.succ_mul]; omega
  have dis : (↑(Finset.range u) : Set ℕ).PairwiseDisjoint A := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, _, eq⟩ := Finset.mem_image.mp hw
    have e : w = y := by rw [← cut k w, eq, cut]
    subst w
    have dj : D j < q := (hd j (Finset.mem_range.mp hj)).1
    have dk : D k < q := (hd k (Finset.mem_range.mp hk)).1
    apply hne
    apply dinj
    unfold f at eq
    omega
  refine ⟨(Finset.range u).biUnion A, ?_, ?_⟩
  · have ac (j : ℕ) : (A j).card = c := by
      unfold A
      rw [Finset.card_image_of_injective _ (show Function.Injective (f j) from
        fun y z e => by rw [← cut j y, e, cut]), sc]
    rw [Finset.card_biUnion dis]
    simp [ac, u]
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hjx
    obtain ⟨dlt, dsafe⟩ := hd j (Finset.mem_range.mp hj)
    obtain ⟨yl, reach⟩ := good j y hy
    refine ⟨?_, ?_⟩
    · rw [← Nat.div_div_eq_div_mul, cut, yl]
    intro n hn nr ha
    have eq : f j y + 1 + D j = (y+1)*(i+1) := by
      change f j y + 1 + D j = (y+1)*q
      change D j < q at dlt
      rw [Nat.succ_mul]; unfold f; omega
    have win := race hn ha dlt eq (safe_digit nr dsafe)
    have next : (n+2*D j+1) % (i+1) = phase j := by
      unfold phase q
      rw [add_assoc, Nat.add_mod, nr, Nat.add_mod_mod, add_assoc]
    obtain ⟨t, ht, et⟩ := reach _ (by omega) next win
    exact ⟨t, by omega, et⟩

theorem tree {i : ℕ} (m k : ℕ) :
    ∀ r < i+1, ∃ S : Finset ℕ, S.card = ((i+2)/2 * ((i+3)/2))^k ∧
      ∀ x ∈ S, x / (i+1)^(2*k) = m ∧
        ∀ n : ℕ, 0 < n → n % (i+1) = r → a i n = x+1 →
          ∃ t ≥ n+2*k, a i t = m+1 := by
  induction k with
  | zero =>
    intro r _
    refine ⟨{m}, by simp, ?_⟩
    intro x hx
    obtain rfl : x = m := Finset.mem_singleton.mp hx
    refine ⟨by simp, ?_⟩
    intro n _ _ h
    exact ⟨n, by omega, h⟩
  | succ k ih =>
    intro r hr
    let s := if (i+1) % 2 = 0 then (r+1)%2 else 0
    have hs : s < i+1 := by unfold s; split <;> omega
    have hf : (i+1)%2 = 0 → s%2 ≠ r%2 := by unfold s; split <;> omega
    have hrate := rate hr hs hf
    let B := (i+2)/2 * ((i+3)/2)
    let w (a : ℕ) := (i-a)/2 + 1 + (a+1)/2
    have twice : w r * w s = B := hrate
    rw [show 2*(k+1) = 2*k+1+1 by omega, pow_succ' (i+1), pow_succ' (i+1),
        pow_succ' B, ← show w r * (w s * B^k) = B * B^k by rw [← mul_assoc, twice]]
    apply extend hr
    intro t ht flip
    have we : w s = w t := by unfold w; omega
    rw [we]
    exact extend ht (fun v hv _ => ih v hv)

/-- From a visited descendant to a missing phase-zero root there is at
least one exceptional block on the path. -/
private lemma obstruction {i X : ℕ} {E : Finset ℕ}
    (align : ∀ b : ℕ, (b+1)*(i+1) ≤ X → b ∉ E →
      (∃ n : ℕ, 0 < n ∧ b*(i+1) < a i n ∧ a i n ≤ (b+1)*(i+1)) →
      ∃ n : ℕ, 0 < n ∧ b*(i+1) < a i n ∧ a i n ≤ (b+1)*(i+1) ∧
        (n+1) % (i+1) = (2 * a i n) % (i+1))
    (h b : ℕ)
    (miss : ¬ ∃ n : ℕ, 0 < n ∧ a i n = b+1 ∧ n % (i+1) = 0)
    (z : ℕ) (hz : z / (i+1)^(h+1) = b) (sz : (b+1)*(i+1)^(h+1) ≤ X)
    (hit : ∃ n : ℕ, 0 < n ∧ a i n = z+1) :
    ∃ e ∈ E, ∃ j ≤ h, e / (i+1)^j = b := by
  induction h using Nat.strong_induction_on generalizing z with
  | h h ih =>
    let y := z/(i+1)
    have pos : 0 < i+1 := by omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hz
    change y / (i+1)^h = b at hz
    have yl : y*(i+1) ≤ z := Nat.div_mul_le_self _ _
    have yu : z < (y+1)*(i+1) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have size : y+1 ≤ (b+1)*(i+1)^h :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    rw [pow_succ, ← mul_assoc] at sz
    have ysz := le_trans (Nat.mul_le_mul_right (i+1) size) sz
    by_cases he : y ∈ E
    · exact ⟨y, he, h, le_rfl, hz⟩
    obtain ⟨n, hn, ha⟩ := hit
    obtain ⟨s, hs, lo, up, eq⟩ := align y ysz he ⟨n, hn, by omega, by omega⟩
    obtain ⟨t, ht, et, pt⟩ := timed hs lo up eq
    cases h with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hz
      exact (miss ⟨t, ht, by rw [et, hz], pt⟩).elim
    | succ k =>
      have smaller : (b+1)*(i+1)^(k+1) ≤ X :=
        le_trans (Nat.le_mul_of_pos_right _ pos) sz
      obtain ⟨e, mem, j, hj, ej⟩ := ih k (by omega) y hz smaller ⟨t, ht, et⟩
      exact ⟨e, mem, j, by omega, ej⟩

/-- Prefixes of the same positive leading block cannot occur at two
different depths in a single integer. -/
private lemma unique {q w m L x y j k : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hl : 0 < L) (hx : x / L = m) (hy : y / L = m)
    (ex : w / q^j = x) (ey : w / q^k = y) : x = y := by
  have never : ∀ {p r s t : ℕ}, p < r → w / q^p = s → w / q^r = t →
      s / L = m → t / L = m → False := by
    intro p r s t h hs ht sm tm
    have h1 := (Nat.div_lt_iff_lt_mul hl).mp (show s / L < m+1 by omega)
    have h2 := (Nat.le_div_iff_mul_le hl).mp tm.ge
    have h3 : t*q ≤ s := by
      rw [← hs, Nat.le_div_iff_mul_le (by positivity), mul_assoc,
        ← pow_succ']
      exact le_trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by omega) h))
        ((Nat.le_div_iff_mul_le (by positivity)).mp ht.ge)
    have h4 : (m+1)*L ≤ t*q := by
      calc
        _ ≤ (m*2)*L := Nat.mul_le_mul_right _ (by omega)
        _ = (m*L)*2 := by ring
        _ ≤ t*q := Nat.mul_le_mul h2 hq
    omega
  rcases lt_trichotomy j k with h|h|h
  · exact (never h ex ey hx hy).elim
  · subst k; exact ex.symm.trans ey
  · exact (never h ey ex hy hx).elim

private lemma push {i m : ℕ} (hi : 1 ≤ i) (hm : 0 < m)
    (h1 : H1) (h2 : H2) (N : ℕ) :
    ∃ t > N, a i t = m+1 := by
  let q := i+1
  let B := (i+2)/2 * ((i+3)/2)
  have hq : 1 < q := by unfold q; omega
  have pq : 0 < q := by omega
  obtain ⟨K, blocks⟩ := h1 i hi
  obtain ⟨k, hk, E, cost, align⟩ := h2 i hi (B^m) (K+N+m+1)
  let l := k-m
  have len : k = m+l := by unfold l; omega
  let L := q^(2*l)
  let W := q^(2*k)
  have pl : 0 < L := by unfold L; positivity
  have pw : 0 < W := by unfold W; positivity
  have fit : (m+1)*L ≤ W := by
    have mp : m+1 ≤ q^(2*m) :=
      le_trans (Nat.lt_pow_self hq) (Nat.pow_le_pow_right pq (by omega))
    calc
      _ ≤ q^(2*m)*L := Nat.mul_le_mul_right L mp
      _ = W := by
        unfold L W
        rw [← pow_add, show 2*m+2*l = 2*k by omega]
  have area : W * W = q^(4*k) := by
    unfold W
    rw [← pow_add, show 2*k+2*k = 4*k by omega]
  obtain ⟨S, sc, good⟩ := tree (i:=i) m l 0 (by omega)
  have small : E.card < S.card := by
    rw [sc]
    change B^m * E.card < B^k at cost
    rw [len, pow_add] at cost
    exact Nat.lt_of_mul_lt_mul_left cost
  by_contra absent
  have inject (x : ℕ) (hx : x ∈ S) :
      ∃ e ∈ E, ∃ j : ℕ, e / q^j = x := by
    obtain ⟨xl, reach⟩ := good x hx
    change x / L = m at xl
    have xu : x+1 ≤ (m+1)*L :=
      (Nat.div_lt_iff_lt_mul pl).mp (show x / L < m+1 by omega)
    have xw : x < W := le_trans xu fit
    obtain ⟨n, hn, lo, up⟩ := blocks k (by omega) x xw
    have miss : ¬ ∃ t : ℕ, 0 < t ∧ a i t = x+1 ∧ t % q = 0 := by
      rintro ⟨t, ht, es, rs⟩
      obtain ⟨v, hv, ev⟩ := reach t ht rs es
      exact absent ⟨v, by omega, ev⟩
    change x*W < a i n at lo
    change a i n ≤ (x+1)*W at up
    have eq : a i n - 1 + 1 = a i n := by omega
    have cut : (a i n-1)/W = x := Nat.div_eq_of_lt_le (by omega) (by omega)
    have lim : (x+1)*W ≤ q^(4*k) := by
      rw [← area]
      exact Nat.mul_le_mul_right W xw
    have ww : W = (i+1)^(2*k-1+1) := by rw [show 2*k-1+1 = 2*k by omega]
    rw [ww] at cut lim
    obtain ⟨e, he, j, _, ej⟩ := obstruction align (2*k-1) x miss (a i n-1) cut lim
      ⟨n, hn, eq.symm⟩
    exact ⟨e, he, j, ej⟩
  choose! f mem witness using inject
  apply small.not_ge
  apply Finset.card_le_card_of_injOn f (fun x hx => mem x hx)
  intro x hx y hy eq
  obtain ⟨j, ex⟩ := witness x hx
  obtain ⟨k', ey⟩ := witness y hy
  rw [eq] at ex
  exact unique hq hm pl (good x hx).1 (good y hy).1 ex ey

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345877.main := by
  intro h1 h2 i hi m hm
  apply Set.infinite_of_forall_exists_gt
  intro N
  by_cases e : m = 1
  · obtain ⟨t, ht, ha⟩ := push hi hi h1 h2 N
    have div : a i (t+1) = 1 := divide (by omega) (by simpa using ha)
    exact ⟨t+1, ⟨by omega, div.trans e.symm⟩, by omega⟩
  · obtain ⟨t, ht, ha⟩ := push hi (show 0 < m-1 by omega) h1 h2 N
    exact ⟨t, ⟨by omega, by omega⟩, ht⟩

end OMA.R_oeis_a345877_R2
