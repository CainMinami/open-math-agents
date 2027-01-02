import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- The last subtraction on b is either shared with v or made alone.
-- After the last opposite event we transport an inverse image to E.
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (coincide keep_zero strict next_value)

private theorem latest {P : Nat → Prop} {E : Nat} (ex : ∃ t < E, P t) :
    ∃ t < E, P t ∧ ∀ s < E, t < s → ¬ P s := by
  classical
  have h : ∃ d, d ≤ E ∧ E-d < E ∧ P (E-d) := by
    obtain ⟨t,lt,p⟩ := ex
    exact ⟨E-t,by omega,by omega,by rwa [show E-(E-t) = t by omega]⟩
  obtain ⟨le,lt,p⟩ := Nat.find_spec h
  refine ⟨_,lt,p,?_⟩
  intro s se ts ps
  have : Nat.find h ≤ E-s := Nat.find_min' h ⟨by omega,by omega,by rwa [show E-(E-s) = s by omega]⟩
  omega

private theorem terminal {n b v E : Nat} (hb : b < n) (hv : v < n)
    (ep : 2 ≤ E) (em : (n+E)%8 = 0)
    (dead : rumorSeq 2 n b E = 0) (last : ∀ s < E, rumorSeq 2 n b s ≠ 0)
    (live : rumorSeq 2 n v E ≠ 0) (free : rumorSeq 2 n v E ≠ 2) :
    4*rumorSeq 2 n b (E-2) = n+E ∧ 2*rumorSeq 2 n b (E-1) = n+E ∧
    ((n+E ≤ 2*rumorSeq 2 n v (E-1) ∧
      ((n+E < 4*rumorSeq 2 n v (E-2) ∧ 2*rumorSeq 2 n v (E-2) < n+E) ∨
       3*(n+E) < 4*rumorSeq 2 n v (E-2))) ∨
     (2*rumorSeq 2 n v (E-1) < n+E ∧
      (4*rumorSeq 2 n v (E-2) < n+E ∨
       (n+E < 2*rumorSeq 2 n v (E-2) ∧ 4*rumorSeq 2 n v (E-2) < 3*(n+E))))) := by
  have one := last (E-1) (by omega)
  have d := next_value hb (E-1)
  have a := next_value hb (E-2)
  have e := next_value hv (E-1)
  have f := next_value hv (E-2)
  rw [show E-1+1 = E by omega] at d e
  rw [show E-2+1 = E-1 by omega] at a f
  have half : 2*rumorSeq 2 n b (E-1) = n+E := by split at d <;> omega
  have q : 4*rumorSeq 2 n b (E-2) = n+E := by split at a <;> omega
  refine ⟨q,half,?_⟩
  split_ifs at e f <;> omega

private theorem diffTail {n v b E c : Nat} (hv : v < n) (hb : b < n)
    (live : rumorSeq 2 n v E ≠ 0) (dead : rumorSeq 2 n b E = 0)
    (no : ∀ s < E, c < s → ¬ (n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n v s < n+s+1)) :
    ∀ t, c < t → t ≤ E →
      rumorSeq 2 n b t < rumorSeq 2 n v t ∧
      ∀ p < n, rumorSeq 2 n p t + rumorSeq 2 n b t = rumorSeq 2 n v t →
        rumorSeq 2 n p E = rumorSeq 2 n v E := by
  have lt (t : Nat) (ct : c < t) (te : t ≤ E) :
      rumorSeq 2 n b t < rumorSeq 2 n v t := by
    by_contra! bad
    have mono : ∀ s, t ≤ s → s ≤ E → rumorSeq 2 n v s ≤ rumorSeq 2 n b s := by
      intro s ts
      induction s,ts using Nat.le_induction with
      | base => exact fun _ => bad
      | succ s ts ih =>
        intro se
        have := ih (by omega)
        have := no s (by omega) (by omega)
        rw [next_value hv,next_value hb]
        split_ifs <;> omega
    have := mono E te le_rfl
    omega
  intro t ct te
  refine ⟨lt t ct te,?_⟩
  intro p hp eq
  have path : ∀ s, t ≤ s → s ≤ E →
      rumorSeq 2 n p s + rumorSeq 2 n b s = rumorSeq 2 n v s := by
    intro s ts
    induction s,ts using Nat.le_induction with
    | base => exact fun _ => eq
    | succ s ts ih =>
      intro se
      have := ih (by omega)
      have a := lt _ (by omega) se
      have h := strict hv (s+1)
      rw [next_value hv,next_value hb] at a
      rw [next_value hv] at h
      rw [next_value hp,next_value hb,next_value hv]
      split_ifs at a h ⊢ <;> omega
  have := path E te le_rfl
  omega

private theorem sumTail {n v b E c : Nat} (hv : v < n) (hb : b < n)
    (high : 2 < rumorSeq 2 n v E) (dead : rumorSeq 2 n b E = 0)
    (last : ∀ s < E, rumorSeq 2 n b s ≠ 0)
    (no : ∀ s < E, c < s → ¬ (n+s+1 ≤ 2*rumorSeq 2 n b s ∧ n+s+1 ≤ 2*rumorSeq 2 n v s)) :
    ∀ t, c < t → t ≤ E →
      rumorSeq 2 n v t + rumorSeq 2 n b t < n+t+2 ∧
      ∀ p < n, rumorSeq 2 n p t + rumorSeq 2 n b t + rumorSeq 2 n v t = n+t+2 →
        rumorSeq 2 n p E + rumorSeq 2 n v E = n+E+2 := by
  have above (s : Nat) (le : s ≤ E) : 2 < rumorSeq 2 n v s + rumorSeq 2 n b s := by
    by_cases e : s = E
    · subst s; omega
    have := last s (by omega)
    have nz : rumorSeq 2 n v s ≠ 0 := fun h => (by omega : rumorSeq 2 n v E ≠ 0) (keep_zero h le)
    have diff : rumorSeq 2 n v s ≠ rumorSeq 2 n b s :=
      fun h => (by omega : rumorSeq 2 n v E ≠ 0) ((coincide h le).trans dead)
    omega
  have lt (t : Nat) (ct : c < t) (te : t ≤ E) :
      rumorSeq 2 n v t + rumorSeq 2 n b t < n+t+2 := by
    by_contra! bad
    have mono : ∀ s, t ≤ s → s ≤ E → n+s+2 ≤ rumorSeq 2 n v s + rumorSeq 2 n b s := by
      intro s ts
      induction s,ts using Nat.le_induction with
      | base => exact fun _ => bad
      | succ s ts ih =>
        intro se
        have := ih (by omega)
        have := no s (by omega) (by omega)
        rw [next_value hv,next_value hb]
        split_ifs <;> omega
    have := mono E te le_rfl
    have := strict hv E
    omega
  intro t ct te
  refine ⟨lt t ct te,?_⟩
  intro p hp eq
  have path : ∀ s, t ≤ s → s ≤ E →
      rumorSeq 2 n p s + rumorSeq 2 n b s + rumorSeq 2 n v s = n+s+2 := by
    intro s ts
    induction s,ts using Nat.le_induction with
    | base => exact fun _ => eq
    | succ s ts ih =>
      intro se
      have := ih (by omega)
      have a := lt _ (by omega) se
      have h := above _ se
      rw [next_value hv,next_value hb] at a h
      rw [next_value hp,next_value hb,next_value hv]
      split_ifs at a h ⊢ <;> omega
  have := path E te le_rfl
  omega

private theorem race {n v b j c : Nat} (hv : v < n) (hb : b < n)
    (jc : j ≤ c) (start : 2*rumorSeq 2 n v j ≤ rumorSeq 2 n b j)
    (wrap : n+c+1 ≤ 2*rumorSeq 2 n v c) :
    ∃ r < c, j ≤ r ∧ n+r+1 ≤ 2*rumorSeq 2 n b r ∧ 2*rumorSeq 2 n v r < n+r+1 ∧
      (∀ s < r, j ≤ s → 2*rumorSeq 2 n b s < n+s+1 ∧ 2*rumorSeq 2 n v s < n+s+1) := by
  classical
  have first (s : Nat) (js : j ≤ s)
      (h : ∀ t < s, j ≤ t → 2*rumorSeq 2 n b t < n+t+1) :
      2*rumorSeq 2 n v s ≤ rumorSeq 2 n b s := by
    induction s,js using Nat.le_induction with
    | base => exact start
    | succ s js ih =>
      have := ih (fun t ts jt => h t (by omega) jt)
      have := h s (by omega) js
      rw [next_value hv,next_value hb]
      split_ifs <;> omega
  have ex : ∃ r, j ≤ r ∧ n+r+1 ≤ 2*rumorSeq 2 n b r := by
    by_contra! no
    have := first c jc (fun t _ jt => no t jt)
    have := strict hb c
    omega
  let r := Nat.find ex
  obtain ⟨jr,hit⟩ := Nat.find_spec ex
  have lo (t : Nat) (tr : t < r) (jt : j ≤ t) : 2*rumorSeq 2 n b t < n+t+1 := by
    by_contra! ge
    exact Nat.find_min ex tr ⟨jt,ge⟩
  have low (s : Nat) (sr : s ≤ r) (js : j ≤ s) : 2*rumorSeq 2 n v s < n+s+1 := by
    have := first s js (fun t ts jt => lo t (by omega) jt)
    have := strict hb s
    omega
  have rc : r < c := by
    by_contra! cr
    have := low c cr jc
    omega
  exact ⟨r,rc,jr,hit,low r le_rfl jr,fun t tr jt => ⟨lo t tr jt,low t tr.le jt⟩⟩

private theorem evenRow {n w d : Nat} (ew : w%2 = 0) (en : n%2 = 0)
    (ed : d%2 = 0) : rumorSeq 2 n w d % 2 = 0 := by
  cases d with
  | zero => exact ew
  | succ i =>
    have dv : 2 ∣ i+1+n := by omega
    let q := 2 * rumorSeq 2 n w i / (i+1+n)
    have s : rumorSeq 2 n w (i+1) + q*(i+1+n) = 2*rumorSeq 2 n w i := by
      rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
    obtain ⟨z,hz⟩ := Nat.dvd_mul_left_of_dvd dv q
    omega

-- Final shared subtraction. The difference can only come from a larger surviving seed.
def H1 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let Z := rumorSeq 2 n
    let z := fun w => Z w (2*k)
    u+2 < E → E ≤ 2*k → E%8 = 0 → L%8 = 0 →
    M%32 ≠ 16 → (∀ d ≤ E, 2 ≤ d → d%2 = 0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8 = 0 → L ≠ d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2 = 0 ∧ Z r E = 0 ∧
      4*Z r (E-2) = M) →
    y < L+2 → y%8 = 6 → z v ≠ 0 →
    (∃ w < n, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < n, w%2 = 0 → Z w E = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧ (4*z w = y+(L+2) ∨ 4*z w+2 = y+2*(L+2)))) →
    (∀ w < n, w%2 = 0 → Z w E ≠ 2) →
    (∀ w < n, w%2 = 0 → Z w (E-2) ≠ 0 →
      ∃ j ≤ E-2, Z w j = 2) →
    (∃ j ≤ E-2, j ≠ u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j) = M) →
    ∀ b < n, b%2 = 0 → b%8 ≠ 6 → Z b E = 0 →
    (∀ s < E, Z b s ≠ 0) →
    (∀ i < n, i%2 = 0 → Z i E ≠ 0 →
      (∃ s < E, n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z i s) ∧
      (∃ j < E, Z i j = 2 ∧
        ∃ s < E, j ≤ s ∧ n+s+1 ≤ 2*Z b s ∧ 2*Z i s < n+s+1)) →
    4*Z b (E-2) = M → 2*Z b (E-1) = M →
    M ≤ 2*Z v (E-1) →
    ((M < 4*Z v (E-2) ∧ 2*Z v (E-2) < M) ∨
      3*M < 4*Z v (E-2)) →
    ∀ c, c+3 ≤ E → n+c+1 ≤ 2*Z b c → 2*Z v c < n+c+1 →
    (∀ s < E, c < s → ¬ (n+s+1 ≤ 2*Z b s ∧ 2*Z v s < n+s+1)) →
    (∃ r < (E-1), u+2 ≤ r ∧ n+r+1 ≤ 2*Z b r ∧ 2*Z v r < n+r+1 ∧
      (∀ s < r, u+2 ≤ s → 2*Z b s < n+s+1 ∧ 2*Z v s < n+s+1)) →
    (∀ t, c < t → t < E →
      Z b t < Z v t ∧
      ∀ p < n, p%2 = 0 → Z p t + Z b t = Z v t →
        v < p ∧ p%8 = 6 ∧ Z p E = Z v E) →
    ∃ t, rumorSeq 2 (n+(u+2)) 2 t = 0

-- Final solitary subtraction. A complementary preimage must survive as a distinct value.
def H2 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2 = 0 → v < 4*a → v%8 = 6 →
    (v ≤ a ∨ (a%8 = 0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8 = 4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u = 4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let Z := rumorSeq 2 n
    let z := fun w => Z w (2*k)
    u+2 < E → E ≤ 2*k → E%8 = 0 → L%8 = 0 →
    M%32 ≠ 16 → (∀ d ≤ E, 2 ≤ d → d%2 = 0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8 = 0 → L ≠ d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2 = 0 ∧ Z r E = 0 ∧
      4*Z r (E-2) = M) →
    y < L+2 → y%8 = 6 → z v ≠ 0 →
    (∃ w < n, w%2 = 0 ∧ z w ≠ 0 ∧ z w ≠ z v) →
    (∀ w < n, w%2 = 0 → Z w E = 0 ∨
      (v ≤ w ∧ w%8 = 6 ∧ (4*z w = y+(L+2) ∨ 4*z w+2 = y+2*(L+2)))) →
    (∀ w < n, w%2 = 0 → Z w E ≠ 2) →
    (∀ w < n, w%2 = 0 → Z w (E-2) ≠ 0 →
      ∃ j ≤ E-2, Z w j = 2) →
    (∃ j ≤ E-2, j ≠ u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j) = M) →
    ∀ b < n, b%2 = 0 → b%8 ≠ 6 → Z b E = 0 →
    (∀ s < E, Z b s ≠ 0) →
    (∀ i < n, i%2 = 0 → Z i E ≠ 0 →
      (∃ s < E, n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z i s) ∧
      (∃ j < E, Z i j = 2 ∧
        ∃ s < E, j ≤ s ∧ n+s+1 ≤ 2*Z b s ∧ 2*Z i s < n+s+1)) →
    4*Z b (E-2) = M → 2*Z b (E-1) = M →
    2*Z v (E-1) < M →
    (4*Z v (E-2) < M ∨
      (M < 2*Z v (E-2) ∧ 4*Z v (E-2) < 3*M)) →
    ∀ c, c+3 ≤ E → n+c+1 ≤ 2*Z b c → n+c+1 ≤ 2*Z v c →
    (∀ s < E, c < s → ¬ (n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z v s)) →
    (u+2 ≤ c → (∃ r < c, u+2 ≤ r ∧ n+r+1 ≤ 2*Z b r ∧ 2*Z v r < n+r+1 ∧
      (∀ s < r, u+2 ≤ s → 2*Z b s < n+s+1 ∧ 2*Z v s < n+s+1))) →
    (∀ t, c < t → t < E →
      Z v t + Z b t < n+t+2 ∧
      ∀ p < n, p%2 = 0 → Z p t + Z b t + Z v t = n+t+2 →
        v < p ∧ p%8 = 6 ∧ Z p E + Z v E = M+2) →
    ∃ t, rumorSeq 2 (n+(u+2)) 2 t = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro shared solo a v u k E y ha ea hv ev band hu eu pre eq n M L z before le ee el res holes gap
    death hy ey nv pair cover none sweep launch b hb eb bad d last mix
  have em : (n+E)%8 = 0 := by unfold n; omega
  have ve : v%2 = 0 := by omega
  have ne : n%2 = 0 := by unfold n; omega
  have live : rumorSeq 2 n v E ≠ 0 := fun h => nv (keep_zero h le)
  have free := none v hv ve
  have pe := evenRow (n := n) (d := E) ve ne (by omega)
  have high : 2 < rumorSeq 2 n v E := by omega
  have hit : rumorSeq 2 n v (u+2) = 2 := by
    change 4*rumorSeq 2 n v u = n+u+4 at eq
    have bound : 40 ≤ n := by unfold n; omega
    rw [next_value (n := n) hv,next_value (n := n) hv]
    split_ifs <;> omega
  have start : 2*rumorSeq 2 n v (u+2) ≤ rumorSeq 2 n b (u+2) := by
    have := evenRow (n := n) (d := u+2) eb ne (by omega)
    have := last (u+2) before
    have diff : rumorSeq 2 n v (u+2) ≠ rumorSeq 2 n b (u+2) :=
      fun h => live ((coincide h before.le).trans d)
    omega
  obtain ⟨q,half,ends⟩ := terminal (n := n) hb hv (by omega) em d last live free
  obtain ⟨both,_,_,_,ex⟩ := mix v hv ve live
  have gapC (c : Nat) (lt : c < E) (bc : n+c+1 ≤ 2*rumorSeq 2 n b c)
      (diff : c ≠ E-1) : c+3 ≤ E := by
    by_contra! small
    rw [show c = E-2 by omega] at bc
    omega
  rcases ends with ⟨hi,band'⟩ | ⟨lo,band'⟩
  · have someSolo : ∃ s < E, n+s+1 ≤ 2*rumorSeq 2 n b s ∧ 2*rumorSeq 2 n v s < n+s+1 := by
      obtain ⟨s,lt,_,h⟩ := ex
      exact ⟨s,lt,h⟩
    obtain ⟨c,lt,⟨bc,vc⟩,no⟩ := latest someSolo
    have lim := gapC c lt bc (by intro e; subst c; omega)
    refine shared a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
      death hy ey nv pair cover none sweep launch b hb eb bad d last mix
      q half hi band' c lim bc vc no (race (n := n) (c := E-1) hv hb (by omega) start (by omega)) ?_
    intro t ct te
    obtain ⟨small,path⟩ := diffTail (n := n) hv hb live d no t ct te.le
    refine ⟨small,?_⟩
    intro p hp ep same
    have val := path p hp same
    have pos : rumorSeq 2 n p E ≠ 0 := by omega
    obtain ⟨low,six,_⟩ := (cover p hp ep).resolve_left pos
    have neq : v ≠ p := by
      intro e
      rw [← e] at same
      exact last t te (Nat.add_left_cancel (same.trans (Nat.add_zero _).symm))
    exact ⟨by omega,six,val⟩
  · obtain ⟨c,lt,⟨bc,vc⟩,no⟩ := latest both
    have lim := gapC c lt bc (by intro e; subst c; omega)
    refine solo a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
      death hy ey nv pair cover none sweep launch b hb eb bad d last mix
      q half lo band' c lim bc vc no (fun h => race (n := n) hv hb h start vc) ?_
    intro t ct te
    obtain ⟨small,path⟩ := sumTail (n := n) hv hb high d last no t ct te.le
    refine ⟨small,?_⟩
    intro p hp ep same
    have val := path p hp same
    have := strict (n := n) hv E
    have pos : rumorSeq 2 n p E ≠ 0 := by omega
    obtain ⟨low,six,_⟩ := (cover p hp ep).resolve_left pos
    have neq : v ≠ p := by intro e; subst p; omega
    exact ⟨by omega,six,val⟩

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
