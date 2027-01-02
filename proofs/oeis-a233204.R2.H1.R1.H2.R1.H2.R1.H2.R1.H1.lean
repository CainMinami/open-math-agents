import OMAReductions.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Credit: @PythonProgrammer77 for the rank, Lucas and interval checks and shared certificate data.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec5adda08518f8b8db0fc828f162b77401321965/proofs/oeis-a233204.R2.H1.R1.H2.R1.H1.lean
-- Source: https://oeis.org/A233204

/-!
The residue test is performed on the certified prime of rank n-2.
The scan consumes a byte exactly when that test succeeds. The 299 bytes
in increasing n order encode exponents, including 157 at n = 1660.
The database contains only the large primes used here and their dependencies.
The earlier interval proof reaches 1660. There are 192 new qualifying indices
above that bound, ending at or before 2424.
-/
namespace SparseWitness

private def pc (n : ℕ) : Bool :=
  if 256 < n ∧ n < 257*257 then decide (n.Coprime (Nat.factorial 256))
  else if 1000 < n ∧ n < 1001*1001 then decide (n.Coprime (Nat.factorial 1000))
  else decide n.Prime

private theorem pc_iff (n : ℕ) : pc n = true ↔ n.Prime := by
  unfold pc
  split
  · rename_i h
    rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro hmin
      by_contra hnp
      have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have big := Nat.mul_self_le_mul_self (show 257 ≤ n.minFac by omega)
      rw [sq] at small
      omega
    · intro hp
      rw [hp.minFac_eq]
      exact h.1
  · split
    · rename_i h
      rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have big := Nat.mul_self_le_mul_self (show 1001 ≤ n.minFac by omega)
        rw [sq] at small
        omega
      · intro hp
        rw [hp.minFac_eq]
        exact h.1
    · exact decide_eq_true_iff

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a232465.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @jmillertasirio for gc, gc_eq and the gap counting idea.
private def gc (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => gc a g + if pc (a + g) then 1 else 0

private theorem gc_eq (a : ℕ) : ∀ g, Nat.count (fun k => Nat.Prime (a + k)) g = gc a g := by
  intro g
  induction g with
  | zero => simp [gc]
  | succ g ih =>
    rw [Nat.count_succ, ih, gc]
    have e : (pc (a + g) = true) ↔ Nat.Prime (a + g) := pc_iff _
    by_cases h : Nat.Prime (a + g) <;> simp [h, e]

private def chain : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, a, w =>
    let b := w % 65536
    decide (a ≤ b) && pc b && (gc a (b-a) == 0) &&
      chain f (b+1) (w >>> 16)

private theorem chain_sound (f a w c : ℕ) (hc : Nat.count Nat.Prime a = c)
    (h : chain f a w = true) (i : ℕ) (hi : i < f) :
    ((w >>> (16*i)) % 65536).Prime ∧ Nat.count Nat.Prime ((w >>> (16*i)) % 65536) = c+i := by
  induction f generalizing a w c i with
  | zero => omega
  | succ f ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, pc_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨hab, hp⟩, hg⟩, ht⟩ := h
    have hb : Nat.count Nat.Prime (w % 65536) = c := by
      calc
        _ = Nat.count Nat.Prime (a + (w % 65536 - a)) := by rw [Nat.add_sub_of_le hab]
        _ = c := by rw [Nat.count_add, gc_eq, hg, hc, add_zero]
    cases i with
    | zero =>
      simpa only [add_zero, mul_zero, Nat.shiftRight_zero] using And.intro hp hb
    | succ i =>
      have hc' : Nat.count Nat.Prime (w % 65536 + 1) = c+1 := by
        rw [Nat.count_succ, hb, if_pos hp]
      rw [show c + i.succ = c+1+i by omega, show 16*i.succ = 16+16*i by omega, Nat.shiftRight_add]
      exact ih _ _ _ hc' ht i (by omega)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a233150.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @loris-olsem (PR #383746) for mp, mp_eq, Row, good, valid and their
-- soundness lemmas. Adapted to twenty-two base-256 digits and the rank table's small-prime check.
def mp (n a e : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => ((mp n a (e/256) k)^256 * a^(e%256)) % n

theorem mp_eq (n a e k : ℕ) : e < 256 ^ k → (mp n a e k : ZMod n) = (a : ZMod n) ^ e := by
 induction k generalizing e with
 | zero =>
   intro h
   have he : e = 0 := by omega
   simp [mp,he]
 | succ k ih =>
   intro h
   rw [pow_succ] at h
   rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (e/256) (by omega), Nat.cast_pow, ← pow_mul, ← pow_add]
   congr 1
   omega

abbrev Row := ℕ × ℕ × List ℕ

private def known (l : List Row) (q : ℕ) : Bool :=
  if q < 1000000 then pc q else l.any fun r => decide (r.1 = q)

private theorem known_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1)
    {q : ℕ} (h : known l q = true) : q.Prime := by
  unfold known at h
  split at h
  · exact (pc_iff q).mp h
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact hl r hr

def good (l : List Row) (n a : ℕ) (f : List ℕ) : Bool :=
 decide (1 < n) && decide (n < 256^22) && decide (f.prod = n-1) && decide (mp n a (n-1) 22 = 1) &&
 f.all fun q => known l q && decide (mp n a ((n-1)/q) 22 % n ≠ 1)

theorem good_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1) {n a : ℕ} {f : List ℕ} (h : good l n a f = true) : n.Prime := by
 simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
 obtain ⟨⟨⟨⟨hn,hb⟩,hf⟩,ha⟩,hall⟩ := h
 apply lucas_primality n (a : ZMod n)
 · rw [← mp_eq n a (n-1) 22 (by omega), ha, Nat.cast_one]
 intro q hq hd
 rw [← hf] at hd
 have hm : q ∈ f := by
   clear hf ha
   induction f with
   | nil => simp [hq.ne_one] at hd
   | cons b bs ih =>
     rw [List.prod_cons, hq.dvd_mul] at hd
     rcases hd with d|d
     · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (known_ok hl (hall b (by simp)).1)).mp d))
     · exact List.mem_cons.mpr (.inr (ih (fun x hx => hall x (by simp [hx])) d))
 have ht := (hall q hm).2
 rw [← mp_eq n a ((n-1)/q) 22 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
 intro he
 have : NeZero n := ⟨by omega⟩
 apply ht
 simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he

def valid : List Row → Bool
| [] => true
| (n,a,f)::l => good l n a f && valid l

theorem valid_ok (l : List Row) (h : valid l = true) : ∀ r ∈ l, Nat.Prime r.1 := by
 induction l with
 | nil => simp
 | cons r l ih =>
   obtain ⟨n,a,f⟩ := r
   rw [valid, Bool.and_eq_true] at h
   intro r hr
   rcases List.mem_cons.mp hr with rfl|hr
   · exact good_ok (ih h.2) h.1
   · exact ih h.2 r hr

private def db : List Row := [
  (2298759387816843927469620781258623654541324898533379, 2, [2, 13, 1013, 4943268063794324263, 17656172388731850168484068487]),
  (17656172388731850168484068487, 3, [2, 3, 7, 420385056874567861154382583]),
  (420385056874567861154382583, 3, [2, 3, 17, 3058229, 1347649939301881429]),
  (143331561740693405699, 2, [2, 17, 103, 40928487076154599]),
  (4943268063794324263, 3, [2, 3, 7703, 106955473274359]),
  (1347649939301881429, 2, [2, 2, 3, 3, 61, 613683943215793]),
  (40928487076154599, 3, [2, 3, 17047, 400153370839]),
  (23989144694816771, 2, [2, 5, 7, 23, 23, 647829994459]),
  (7409059103768579, 2, [2, 17, 17, 37, 823, 3571, 117881]),
  (613683943215793, 5, [2, 2, 2, 2, 3, 613, 13537, 1540709]),
  (106955473274359, 3, [2, 3, 17825912212393]),
  (35392678002691, 2, [2, 3, 5, 1179755933423]),
  (17825912212393, 5, [2, 2, 2, 3, 3, 457, 6311, 85843]),
  (2417663934467, 11, [2, 11, 43, 1697, 1505993]),
  (1224803876867, 2, [2, 12589, 48645797]),
  (1179755933423, 5, [2, 11, 521, 102927581]),
  (647829994459, 3, [2, 3, 107971665743]),
  (400153370839, 3, [2, 3, 13, 5077, 1010473]),
  (208389799939, 2, [2, 3, 797, 43577959]),
  (107971665743, 5, [2, 41, 9857, 133583]),
  (11147411459, 2, [2, 31, 149, 1206691]),
  (10950803459, 2, [2, 7, 21851, 35797]),
  (9170321411, 2, [2, 5, 917032141]),
  (9000452099, 2, [2, 11, 409111459]),
  (7965507587, 2, [2, 1063, 3746711]),
  (6942097411, 2, [2, 3, 5, 53, 131, 33329]),
  (6202851331, 10, [2, 3, 5, 13, 691, 23017]),
  (5438701571, 10, [2, 5, 3229, 168433]),
  (5328338947, 2, [2, 3, 7, 113, 1122701]),
  (3467902979, 2, [2, 31, 89, 157, 4003]),
  (3147563011, 12, [2, 3, 5, 19433, 5399]),
  (917032141, 2, [2, 2, 3, 3, 5, 83, 61381]),
  (765526019, 2, [2, 3793, 100913]),
  (563314691, 2, [2, 5, 2857, 19717]),
  (525369347, 2, [2, 1151, 228223]),
  (409111459, 2, [2, 3, 7, 19, 512671]),
  (253902851, 2, [2, 5, 5, 5078057]),
  (250658819, 2, [2, 3823, 32783]),
  (174505987, 2, [2, 3, 3, 17, 37, 15413]),
  (166739971, 2, [2, 3, 5, 5557999]),
  (157147139, 2, [2, 19, 373, 11087]),
  (147120131, 6, [2, 5, 14712013]),
  (127459331, 2, [2, 5, 23, 554171]),
  (108273667, 2, [2, 3, 19, 83, 11443]),
  (102927581, 3, [2, 2, 5, 7, 107, 6871]),
  (94855171, 2, [2, 3, 5, 1699, 1861]),
  (86585347, 3, [2, 3, 3, 113, 42569]),
  (80293891, 2, [2, 3, 5, 17, 313, 503]),
  (77713411, 2, [2, 3, 5, 211, 12277]),
  (58052611, 2, [2, 3, 3, 5, 7, 11, 8377]),
  (57954307, 2, [2, 3, 9659051]),
  (48645797, 2, [2, 2, 12161449]),
  (43577959, 3, [2, 3, 2593, 2801]),
  (37615619, 2, [2, 499, 37691]),
  (36468739, 2, [2, 3, 3, 3, 675347]),
  (33929219, 2, [2, 2683, 6323]),
  (31676419, 10, [2, 3, 3, 197, 8933]),
  (31361027, 2, [2, 31, 505823]),
  (30783491, 2, [2, 5, 751, 4099]),
  (29968387, 3, [2, 3, 7, 713533]),
  (28346371, 2, [2, 3, 5, 13, 13, 5591]),
  (21423107, 2, [2, 10711553]),
  (17337347, 5, [2, 13, 666821]),
  (15125507, 2, [2, 11, 687523]),
  (15100931, 2, [2, 5, 13, 17, 6833]),
  (14712013, 15, [2, 2, 3, 3, 7, 79, 739]),
  (12448771, 3, [2, 3, 5, 414959]),
  (12258307, 5, [2, 3, 3, 19, 73, 491]),
  (12161449, 14, [2, 2, 2, 3, 3, 3, 13, 61, 71]),
  (10711553, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 20921]),
  (10567171, 2, [2, 3, 3, 5, 117413]),
  (10279939, 2, [2, 3, 907, 1889]),
  (9956867, 2, [2, 17, 292849]),
  (9867779, 2, [2, 4933889]),
  (9659051, 2, [2, 5, 5, 193181]),
  (8027651, 2, [2, 5, 5, 160553]),
  (7376387, 2, [2, 3688193]),
  (7149059, 2, [2, 7, 113, 4519]),
  (7105027, 2, [2, 3, 1184171]),
  (7003651, 3, [2, 3, 5, 5, 46691]),
  (6751747, 2, [2, 3, 3, 375097]),
  (6708739, 2, [2, 3, 1118123]),
  (5999107, 2, [2, 3, 37, 61, 443]),
  (5557999, 6, [2, 3, 149, 6217]),
  (5444867, 2, [2, 7, 29, 13411]),
  (5421571, 3, [2, 3, 5, 7, 11, 2347]),
  (5355011, 2, [2, 5, 37, 41, 353]),
  (5110019, 2, [2, 2555009]),
  (5078057, 3, [2, 2, 2, 634757]),
  (5053187, 2, [2, 31, 149, 547]),
  (4933889, 3, [2, 2, 2, 2, 2, 2, 2, 2, 19273]),
  (4905731, 2, [2, 5, 490573]),
  (4411139, 2, [2, 47, 167, 281]),
  (4185347, 2, [2, 11, 190243]),
  (4181251, 2, [2, 3, 5, 5, 5, 5, 5, 223]),
  (4073731, 2, [2, 3, 5, 251, 541]),
  (4001027, 2, [2, 41, 59, 827]),
  (3884291, 2, [2, 5, 163, 2383]),
  (3865859, 2, [2, 173, 11173]),
  (3847939, 2, [2, 3, 307, 2089]),
  (3746711, 13, [2, 5, 11, 34061]),
  (3688193, 3, [2, 2, 2, 2, 2, 2, 2, 2, 14407]),
  (3484931, 2, [2, 5, 29, 61, 197]),
  (3156227, 2, [2, 1213, 1301]),
  (3058229, 2, [2, 2, 197, 3881]),
  (2761987, 2, [2, 3, 349, 1319]),
  (2729347, 5, [2, 3, 454891]),
  (2629507, 2, [2, 3, 11, 39841]),
  (2583811, 12, [2, 3, 3, 5, 19, 1511]),
  (2562691, 2, [2, 3, 5, 13, 6571]),
  (2555009, 3, [2, 2, 2, 2, 2, 2, 2, 19961]),
  (2505859, 2, [2, 3, 417643]),
  (2496899, 2, [2, 1248449]),
  (2441347, 5, [2, 3, 67, 6073]),
  (2382979, 2, [2, 3, 13, 137, 223]),
  (2293891, 3, [2, 3, 5, 76463]),
  (2270339, 2, [2, 7, 257, 631]),
  (2229379, 2, [2, 3, 43, 8641]),
  (2148739, 2, [2, 3, 37, 9679]),
  (2129027, 2, [2, 19, 179, 313]),
  (1979779, 7, [2, 3, 181, 1823]),
  (1899907, 2, [2, 3, 29, 61, 179]),
  (1704067, 22, [2, 3, 7, 13, 3121]),
  (1657987, 11, [2, 3, 11, 25121]),
  (1584259, 2, [2, 3, 13, 19, 1069]),
  (1540709, 2, [2, 2, 13, 29629]),
  (1505993, 3, [2, 2, 2, 188249]),
  (1484419, 2, [2, 3, 13, 19031]),
  (1312579, 7, [2, 3, 3, 3, 109, 223]),
  (1284739, 7, [2, 3, 7, 13, 13, 181]),
  (1283011, 2, [2, 3, 5, 42767]),
  (1275779, 2, [2, 7, 91127]),
  (1248449, 3, [2, 2, 2, 2, 2, 2, 19507]),
  (1242947, 2, [2, 621473]),
  (1240387, 2, [2, 3, 7, 7, 4219]),
  (1206691, 10, [2, 3, 5, 19, 29, 73]),
  (1195459, 2, [2, 3, 11, 59, 307]),
  (1184171, 2, [2, 5, 13, 9109]),
  (1150531, 2, [2, 3, 5, 38351]),
  (1122701, 2, [2, 2, 5, 5, 103, 109]),
  (1118123, 2, [2, 23, 109, 223]),
  (1112131, 10, [2, 3, 3, 3, 3, 5, 1373]),
  (1088707, 5, [2, 3, 421, 431]),
  (1010473, 5, [2, 2, 2, 3, 71, 593]),
  (1007939, 2, [2, 503969])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem db_ok : valid db = true := by decide +kernel

private def table : ℕ := 0x545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem ranks : chain 2423 0 table = true := by decide +kernel

private def atRank (i : ℕ) : ℕ := (table >>> (16*i)) % 65536

private lemma rank_spec (i : ℕ) (hi : i < 2423) :
    (atRank i).Prime ∧ Nat.count Nat.Prime (atRank i) = i := by
  simpa only [zero_add, atRank] using
    chain_sound 2423 0 table 0 (Nat.count_zero Nat.Prime) ranks i hi


private theorem nth_eq (i : ℕ) (hi : i < 2423) :
    Nat.nth Nat.Prime i = atRank i := by
  obtain ⟨hp,hc⟩ := rank_spec i hi
  simpa only [hc] using Nat.nth_count hp

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, w => w == 0
  | f+1, n, w =>
    if atRank (n-2) % 5 = 1 then
      let k := w % 256
      decide (0 < k ∧ 2*k < n) &&
        known db (2^k * atRank (n-k-1) + 3) &&
        scan f (n+1) (w >>> 8)
    else scan f (n+1) w

private theorem extract (n : ℕ) (hu : n ≤ 2424) (hr : atRank (n-2) % 5 = 1)
    (f start w : ℕ) (h : scan f start w = true) (lo : start ≤ n) (hi : n < start+f) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
      (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime := by
  induction f generalizing start w with
  | zero => omega
  | succ f ih =>
    rw [scan] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hk, hlt⟩, hp⟩, rest⟩ := h
      rcases eq_or_lt_of_le lo with he | he
      · subst start
        refine ⟨w % 256,n-w%256,hk,by omega,by omega,?_⟩
        rw [nth_eq _ (by omega)]
        exact known_ok (valid_ok db db_ok) hp
      · exact ih _ _ rest (by omega) (by omega)
    · rename_i hmiss
      have ne : start ≠ n := by rintro rfl; exact hmiss hr
      exact ih _ _ h (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certify : scan 1212 1213 0x0303030307080c0302020502130a04051203090402070602020205050403040206070203080303020302080c07020703020903060602090d08020307040c0405030406070203020202021a0b05020404031b03020205030d060407020b020302070213030502070306130f08020305060a030504030207031f02070b04030503350808020505020f0404020508020205060904080d0e040b04070203050e0b04130408080b030803050402070a030a05030b0303020209060302040c0c0206039d0902090b0527030602090302080206031312070d09020903030706020302030303060218020205050607080403050a050312030a0504130403041009030d070202020402020629030402050402060814030e020209060209020203130e04050408020a07070202020202 = true := by decide +kernel

theorem residue_interval (n : ℕ) (lo : 1212 < n) (hi : n ≤ 2424)
    (h : Nat.nth Nat.Prime (n-2) % 5 = 1) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
      (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime := by
  rw [nth_eq _ (by omega)] at h
  exact extract n hi h _ _ _ certify lo (by omega)

end SparseWitness

theorem OMA.solution : OMA.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact SparseWitness.residue_interval
