import OMAReductions.R_oeis_a237612_R1

/-! Exact prime counts certify the finite range of the reduction by @goldjoshua81-dev.
The inclusion–exclusion sieve and its survivor invariant are adapted from the
upstream proof of OeisA232616.conjecture_1. -/
namespace SquareCountCertificate

private def wheel (x : ℕ) : ℕ :=
  (x - x / 2) - (x / 3 - x / 3 / 2) -
    ((x / 5 - x / 5 / 2) - (x / 5 / 3 - x / 5 / 3 / 2))

private def count : List ℕ → ℕ → ℕ
  | [], x => wheel x
  | p :: ps, x => if x ≤ p then (if x = 0 then 0 else 1) else count ps x - count ps (x / p)

private def primes : List ℕ := [1999, 1997, 1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]

private def small : List ℕ := [5, 3, 2]

open scoped Classical in
private noncomputable def survivors (ps : List ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter fun m => ∀ p ∈ ps, ¬ p ∣ m

private theorem mem_survivors {ps : List ℕ} {x m : ℕ} :
    m ∈ survivors ps x ↔ (1 ≤ m ∧ m ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ m := by
  simp [survivors]

private theorem survivors_cons_card {p x : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hnp : p ∉ ps) (hps : ∀ q ∈ ps, q.Prime) :
    (survivors (p :: ps) x).card = (survivors ps x).card - (survivors ps (x / p)).card := by
  classical
  have hcons : survivors (p :: ps) x = (survivors ps x).filter (fun m => ¬ p ∣ m) := by
    ext m
    simp only [mem_survivors, Finset.mem_filter, List.mem_cons]
    constructor
    · rintro ⟨hm, h⟩
      exact ⟨⟨hm, fun q hq => h q (Or.inr hq)⟩, h p (Or.inl rfl)⟩
    · rintro ⟨⟨hm, hs⟩, hn⟩
      refine ⟨hm, fun q hq => ?_⟩
      rcases hq with rfl | hq
      · exact hn
      · exact hs q hq
  have hfilter : (survivors ps x).filter (fun m => p ∣ m) =
      (survivors ps (x / p)).image (p * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, mem_survivors]
    constructor
    · rintro ⟨⟨⟨hm, hmx⟩, hs⟩, u, rfl⟩
      refine ⟨u, ⟨⟨by
        by_contra! hu
        have hu' : u = 0 := by omega
        simp [hu'] at hm, ?_⟩, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmx)
      · intro q hq hd
        exact hs q hq (dvd_mul_of_dvd_right hd p)
    · rintro ⟨u, ⟨⟨hu, hux⟩, hs⟩, rfl⟩
      refine ⟨⟨⟨Nat.mul_pos hp.pos hu, ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hux
      · intro q hq hd
        rcases (hps q hq).dvd_mul.mp hd with hd | hd
        · have hqp := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp hd
          exact hnp (hqp ▸ hq)
        · exact hs q hq hd
  have hsum := Finset.card_filter_add_card_filter_not (s := survivors ps x) (p := fun m => p ∣ m)
  rw [← hcons, hfilter, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h)] at hsum
  omega

private theorem wheel_correct (x : ℕ) : wheel x = (survivors small x).card := by
  have base (y : ℕ) : (survivors [] y).card = y := by simp [survivors, Nat.card_Icc]
  unfold small
  simp only [survivors_cons_card (by decide : Nat.Prime 5) (by decide : 5 ∉ [3, 2])
    (by decide : ∀ q ∈ ([3, 2] : List ℕ), q.Prime),
    survivors_cons_card (by decide : Nat.Prime 3) (by decide : 3 ∉ [2])
      (by decide : ∀ q ∈ ([2] : List ℕ), q.Prime),
    survivors_cons_card Nat.prime_two (by decide : 2 ∉ [])
      (by simp : ∀ q ∈ ([] : List ℕ), q.Prime), base]
  rfl

private theorem card_eq_of_covered {ps : List ℕ} {x : ℕ}
    (hp : ∀ q ∈ ps, Nat.Prime q) (hcover : ∀ q ≤ x, Nat.Prime q → q ∈ ps) :
    (survivors ps x).card = if x = 0 then 0 else 1 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [survivors]
  · have hsingle : survivors ps x = {1} := by
      ext n
      simp only [mem_survivors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hn⟩, hd⟩
        by_contra! hne
        exact hd n.minFac (hcover _ ((Nat.minFac_le (by omega)).trans hn)
          (Nat.minFac_prime hne)) n.minFac_dvd
      · rintro rfl
        exact ⟨⟨by decide, by omega⟩, fun q hq h => (hp q hq).ne_one (Nat.dvd_one.mp h)⟩
    simp [hx, hsingle]

private theorem count_correct (ps : List ℕ) (x : ℕ)
    (hprime : ∀ q ∈ ps ++ small, Nat.Prime q)
    (hsorted : (ps ++ small).Pairwise (· > ·))
    (hcover : ∀ p ∈ ps ++ small, ∀ q ≤ p, Nat.Prime q → q ∈ ps ++ small) :
    count ps x = (survivors (ps ++ small) x).card := by
  induction ps generalizing x with
  | nil => exact wheel_correct x
  | cons p ps ih =>
    change _ = (survivors (p :: (ps ++ small)) x).card
    have hpt : Nat.Prime p := hprime p (List.mem_cons_self ..)
    have hprt (q : ℕ) (hq : q ∈ ps ++ small) : Nat.Prime q :=
      hprime q (List.mem_cons_of_mem _ hq)
    obtain ⟨hlt, hst⟩ := List.pairwise_cons.mp hsorted
    have htc (t : ℕ) (ht : t ∈ ps ++ small) (q : ℕ) (hq : q ≤ t)
        (hqp : Nat.Prime q) : q ∈ ps ++ small := by
      have hq' := hcover p (List.mem_cons_self ..) q (hq.trans (hlt _ ht).le) hqp
      exact (List.mem_cons.mp hq').resolve_left (by have := hlt _ ht; omega)
    rw [count]
    split
    · rename_i hx
      symm
      exact card_eq_of_covered hprime (fun q hqx => hcover p (List.mem_cons_self ..) q (hqx.trans hx))
    · rw [ih x hprt hst htc, ih (x / p) hprt hst htc]
      exact (survivors_cons_card hpt (fun hm => (lt_irrefl p) (hlt p hm)) hprt).symm

private def smallPrimeCheck (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 53).all (fun j => decide (q ≤ j + 2 ∨ q % (j + 2) ≠ 0))

private theorem smallPrimeCheck_correct {q : ℕ} (hq : q < 2000) :
    smallPrimeCheck q = true ↔ q.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hq₂, h⟩
    by_contra! hn
    have hp := Nat.minFac_prime (by omega : q ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hlt : q.minFac < 55 := by
      by_contra! hh
      have hmul := Nat.mul_le_mul hh hh
      rw [pow_two] at hs
      omega
    have hm := h (q.minFac - 2) (by have := hp.two_le; omega)
    rw [Nat.sub_add_cancel hp.two_le] at hm
    rcases hm with hm | hm
    · exact (Nat.not_prime_iff_minFac_lt hq₂).mp hn |>.not_ge hm
    · exact hm (Nat.mod_eq_zero_of_dvd q.minFac_dvd)
  · intro hp
    refine ⟨hp.two_le, fun j _ => ?_⟩
    by_cases h : q ≤ j + 2
    · exact Or.inl h
    · refine Or.inr ?_
      intro hd
      obtain hh | hh := hp.eq_one_or_self_of_dvd (j + 2) (Nat.dvd_of_mod_eq_zero hd)
      · omega
      · omega


set_option maxHeartbeats 0 in
private theorem primes_eq : primes ++ small = ((List.range 2000).filter smallPrimeCheck).reverse := by
  decide +kernel

private theorem mem_prime_table {q : ℕ} :
    q ∈ primes ++ small ↔ q < 2000 ∧ q.Prime := by
  rw [primes_eq, List.mem_reverse, List.mem_filter, List.mem_range]
  exact and_congr_right (fun h => smallPrimeCheck_correct h)


private def smallCount (x : ℕ) : ℕ :=
  if 1999 ≤ x then 303 else ((primes ++ small).filter (· ≤ x)).length

private theorem smallCount_eq (x : ℕ) : smallCount x = (min x 1999).primeCounting := by
  have hn : (primes ++ small).Nodup := by
    rw [primes_eq]
    exact List.nodup_reverse.mpr (List.nodup_range.filter _)
  have he : ((primes ++ small).filter (· ≤ x)).toFinset = (min x 1999).primesLE := by
    ext q
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_prime_table, Nat.mem_primesLE, le_min_iff]
    constructor
    · rintro ⟨⟨hlt,hp⟩,hle⟩
      exact ⟨⟨hle,by omega⟩,hp⟩
    · rintro ⟨⟨hle,hlt⟩,hp⟩
      exact ⟨⟨by omega,hp⟩,hle⟩
  rw [← Nat.primesLE_card_eq_primeCounting, ← he,
    List.toFinset_card_of_nodup (hn.filter _)]
  by_cases h : 1999 ≤ x
  · rw [smallCount, if_pos h, List.filter_eq_self.mpr]
    · decide +kernel
    · intro q hq
      simp only [decide_eq_true_eq]
      have := (mem_prime_table.mp hq).1
      omega
  · simp [smallCount,h]

private def pc (x : ℕ) : ℕ := count primes x - 1 + smallCount x

private theorem pc_correct {x : ℕ} (hx : 0 < x) (hb : x < 4000000) :
    pc x = x.primeCounting := by
  classical
  have hc := count_correct primes x (fun _ h => (mem_prime_table.mp h).2)
    (by rw [primes_eq, List.pairwise_reverse]; exact List.pairwise_lt_range.filter _)
    (fun _ h q hq hp => mem_prime_table.mpr ⟨hq.trans_lt (mem_prime_table.mp h).1,hp⟩)
  have he : survivors (primes ++ small) x =
      insert 1 (x.primesLE \ (min x 1999).primesLE) := by
    ext y
    rw [mem_survivors, Finset.mem_insert, Finset.mem_sdiff]
    simp only [Nat.mem_primesLE, le_min_iff]
    constructor
    · rintro ⟨⟨hy, hle⟩, h⟩
      by_cases h1 : y = 1
      · exact Or.inl h1
      right
      have hp : y.Prime := by
        by_contra hn
        have hmp := Nat.minFac_prime h1
        have hs := Nat.minFac_sq_le_self (by omega : 0 < y) hn
        have hlt : y.minFac < 2000 := by
          by_contra! hbig
          have hh := Nat.mul_le_mul hbig hbig
          rw [pow_two] at hs
          omega
        exact h _ (mem_prime_table.mpr ⟨hlt,hmp⟩) y.minFac_dvd
      exact ⟨⟨hle,hp⟩, fun hh => h y (mem_prime_table.mpr ⟨by omega,hp⟩) dvd_rfl⟩
    · rintro (rfl | ⟨⟨hle,hp⟩,hh⟩)
      · exact ⟨⟨le_rfl,hx⟩, fun q hq h => (mem_prime_table.mp hq).2.ne_one (Nat.dvd_one.mp h)⟩
      · refine ⟨⟨hp.pos,hle⟩,?_⟩
        intro q hq hdiv
        obtain ⟨hsm,hpq⟩ := mem_prime_table.mp hq
        have eq := (Nat.prime_dvd_prime_iff_eq hpq hp).mp hdiv
        exact hh ⟨⟨hle,by omega⟩,hp⟩
  have hsub := Nat.primesLE_mono (min_le_left x 1999)
  have hcard := Finset.card_le_card hsub
  have hnot : 1 ∉ x.primesLE \ (min x 1999).primesLE := by
    simp [Nat.mem_primesLE]
  rw [pc, smallCount_eq, hc, he, Finset.card_insert_of_notMem hnot, Finset.card_sdiff_of_subset hsub]
  simp only [Nat.primesLE_card_eq_primeCounting] at *
  omega

private def row (n k r : ℕ) : Bool :=
  decide (0 < n ∧ 0 < k ∧ k < 4000000 ∧ n*k < 4000000 ∧ pc k < n ∧ pc (n*k) = r*r)

private def G (n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧
  k < OMA.S_oeis_a237612.pr n ∧ IsSquare (Nat.primeCounting (k*n))

private theorem row_sound (n k r : ℕ) (h : row n k r = true) : G n := by
  obtain ⟨hn,hk,hbk,hbn,hi,hr⟩ := of_decide_eq_true h
  rw [pc_correct hk hbk] at hi
  rw [pc_correct (Nat.mul_pos hn hk) hbn] at hr
  refine ⟨k,hk,?_,r,by simpa [Nat.mul_comm] using hr⟩
  exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    (by change k.primeCounting ≤ n-1; omega)

private def checkRows : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k,r)::rs => row n k r && checkRows (n+1) rs

private theorem cover (lo : ℕ) (rs : List (ℕ × ℕ)) (ok : checkRows lo rs = true)
    (n : ℕ) (hn : lo ≤ n) (hb : n < lo + rs.length) : G n := by
  induction rs generalizing lo with
  | nil => simp at hb; omega
  | cons v vs ih =>
    obtain ⟨k,r⟩ := v
    simp only [checkRows, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hb
    by_cases h : n = lo
    · subst n; exact row_sound lo k r ok.1
    · exact ih (lo+1) ok.2 (by omega) (by omega)


private def ws1 : List (ℕ × ℕ) := [(1,0), (1,1), (3,2), (2,2), (2,2), (4,3), (1,2), (1,2), (1,2), (1,2), (5,4), (2,3), (2,3), (2,3), (28,9), (34,10), (9,6), (3,4), (3,4), (5,5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1 : checkRows 1 ws1 = true := by decide +kernel
private theorem b1 (n : ℕ) (h : 1 ≤ n) (u : n < 21) : G n := cover _ _ cert1 n h u

private def ws21 : List (ℕ × ℕ) := [(20,9), (7,6), (1,3), (1,3), (1,3), (1,3), (1,3), (1,3), (2,4), (14,9), (5,6), (17,10), (3,5), (16,10), (12,9), (23,12), (18,11), (4,6), (4,6), (30,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert21 : checkRows 21 ws21 = true := by decide +kernel
private theorem b21 (n : ℕ) (h : 21 ≤ n) (u : n < 41) : G n := cover _ _ cert21 n h u

private def ws41 : List (ℕ × ℕ) := [(46,17), (10,9), (50,18), (23,13), (36,16), (18,12), (40,17), (14,11), (2,5), (2,5), (3,6), (3,6), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (32,17), (7,9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert41 : checkRows 41 ws41 = true := by decide +kernel
private theorem b41 (n : ℕ) (h : 41 ≤ n) (u : n < 61) : G n := cover _ _ cert41 n h u

private def ws61 : List (ℕ × ℕ) := [(11,11), (68,24), (19,14), (79,26), (29,17), (267,45), (10,11), (8,10), (12,12), (6,9), (115,32), (53,23), (185,40), (9,11), (16,14), (2,6), (2,6), (2,6), (64,26), (15,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert61 : checkRows 61 ws61 = true := by decide +kernel
private theorem b61 (n : ℕ) (h : 61 ≤ n) (u : n < 81) : G n := cover _ _ cert61 n h u

private def ws81 : List (ℕ × ℕ) := [(20,16), (23,17), (8,11), (5,9), (142,38), (25,18), (280,52), (137,38), (161,41), (18,16), (6,10), (9,12), (41,23), (20,17), (7,11), (7,11), (1,5), (1,5), (1,5), (1,5)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert81 : checkRows 81 ws81 = true := by decide +kernel
private theorem b81 (n : ℕ) (h : 81 ≤ n) (u : n < 101) : G n := cover _ _ cert81 n h u

private def ws101 : List (ℕ × ℕ) := [(10,13), (14,15), (37,23), (3,8), (4,9), (23,19), (134,41), (15,16), (5,10), (59,29), (6,11), (6,11), (19,18), (2,7), (48,27), (104,38), (36,24), (16,17), (12,15), (10,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert101 : checkRows 101 ws101 = true := by decide +kernel
private theorem b101 (n : ℕ) (h : 101 ≤ n) (u : n < 121) : G n := cover _ _ cert101 n h u

private def ws121 : List (ℕ × ℕ) := [(238,56), (20,19), (31,23), (34,24), (56,30), (133,44), (30,23), (112,41), (77,35), (354,69), (92,38), (140,46), (5,11), (5,11), (12,16), (4,10), (88,38), (6,12), (309,67), (3,9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert121 : checkRows 121 ws121 = true := by decide +kernel
private theorem b121 (n : ℕ) (h : 121 ≤ n) (u : n < 141) : G n := cover _ _ cert121 n h u

private def ws141 : List (ℕ × ℕ) := [(27,23), (70,35), (15,18), (69,35), (13,17), (153,50), (21,21), (119,45), (76,37), (8,14), (1,6), (1,6), (1,6), (1,6), (1,6), (1,6), (12,17), (32,26), (24,23), (180,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert141 : checkRows 141 ws141 = true := by decide +kernel
private theorem b141 (n : ℕ) (h : 141 ≤ n) (u : n < 161) : G n := cover _ _ cert141 n h u

private def ws161 : List (ℕ × ℕ) := [(89,41), (10,16), (31,26), (570,95), (13,18), (4,11), (4,11), (4,11), (67,37), (71,38), (7,14), (322,75), (22,23), (140,52), (40,30), (105,46), (64,37), (99,45), (12,18), (9,16)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert161 : checkRows 161 ws161 = true := by decide +kernel
private theorem b161 (n : ℕ) (h : 161 ≤ n) (u : n < 181) : G n := cover _ _ cert161 n h u

private def ws181 : List (ℕ × ℕ) := [(3,10), (3,10), (15,20), (30,27), (73,40), (120,50), (154,56), (10,17), (159,57), (46,33), (20,23), (59,37), (16,21), (115,50), (11,18), (14,20), (177,61), (89,45), (6,14), (6,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert181 : checkRows 181 ws181 = true := by decide +kernel
private theorem b181 (n : ℕ) (h : 181 ≤ n) (u : n < 201) : G n := cover _ _ cert181 n h u

private def ws201 : List (ℕ × ℕ) := [(19,23), (5,13), (91,46), (7,15), (95,47), (99,48), (4,12), (58,38), (9,17), (2,9), (13,20), (18,23), (216,69), (67,41), (10,18), (46,35), (94,48), (197,67), (102,50), (84,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert201 : checkRows 201 ws201 = true := by decide +kernel
private theorem b201 (n : ℕ) (h : 201 ≤ n) (u : n < 221) : G n := cover _ _ cert201 n h u

private def ws221 : List (ℕ × ℕ) := [(3,11), (3,11), (3,11), (3,11), (60,40), (133,57), (1,7), (1,7), (12,20), (24,27), (43,35), (52,38), (129,57), (18,24), (8,17), (8,17), (57,40), (6,15), (5,14), (5,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert221 : checkRows 221 ws221 = true := by decide +kernel
private theorem b221 (n : ℕ) (h : 221 ≤ n) (u : n < 241) : G n := cover _ _ cert221 n h u

private def ws241 : List (ℕ × ℕ) := [(47,37), (119,56), (59,41), (10,19), (194,70), (49,38), (634,120), (17,24), (135,60), (28,30), (89,50), (226,76), (4,13), (15,23), (50,39), (56,41), (12,21), (103,54), (68,45), (177,69)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert241 : checkRows 241 ws241 = true := by decide +kernel
private theorem b241 (n : ℕ) (h : 241 ≤ n) (u : n < 261) : G n := cover _ _ cert241 n h u

private def ws261 : List (ℕ × ℕ) := [(149,64), (46,38), (67,45), (70,46), (57,42), (19,26), (66,45), (8,18), (7,17), (6,16), (2,10), (2,10), (2,10), (44,38), (317,92), (3,12), (194,74), (1355,179), (80,50), (25,30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert261 : checkRows 261 ws261 = true := by decide +kernel
private theorem b261 (n : ℕ) (h : 261 ≤ n) (u : n < 281) : G n := cover _ _ cert261 n h u

private def ws281 : List (ℕ × ℕ) := [(15,24), (23,29), (90,53), (35,35), (53,42), (78,50), (42,38), (81,51), (92,54), (77,50), (709,136), (95,55), (13,23), (41,38), (22,29), (323,96), (181,74), (38,37), (4,14), (4,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert281 : checkRows 281 ws281 = true := by decide +kernel
private theorem b281 (n : ℕ) (h : 281 ≤ n) (u : n < 301) : G n := cover _ _ cert281 n h u

private def ws301 : List (ℕ × ℕ) := [(14,24), (88,54), (25,31), (376,104), (8,19), (37,37), (7,18), (60,46), (21,29), (72,50), (1,8), (1,8), (59,46), (6,17), (115,62), (16,26), (12,23), (12,23), (70,50), (90,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert301 : checkRows 301 ws301 = true := by decide +kernel
private theorem b301 (n : ℕ) (h : 301 ≤ n) (u : n < 321) : G n := cover _ _ cert301 n h u

private def ws321 : List (ℕ × ℕ) := [(411,111), (172,75), (296,96), (5,16), (764,148), (37,38), (39,39), (285,95), (62,48), (56,46), (2,11), (2,11), (2,11), (2,11), (2,11), (2,11), (3,13), (66,50), (168,76), (568,132)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert321 : checkRows 321 ws321 = true := by decide +kernel
private theorem b321 (n : ℕ) (h : 321 ≤ n) (u : n < 341) : G n := cover _ _ cert321 n h u

private def ws341 : List (ℕ × ℕ) := [(114,64), (49,44), (8,20), (161,75), (16,27), (11,23), (11,23), (70,52), (48,44), (20,30), (12,24), (122,67), (166,77), (32,37), (23,32), (125,68), (4,15), (6,18), (116,66), (62,50)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert341 : checkRows 341 ws341 = true := by decide +kernel
private theorem b341 (n : ℕ) (h : 341 ≤ n) (u : n < 361) : G n := cover _ _ cert341 n h u

private def ws361 : List (ℕ × ℕ) := [(14,26), (51,46), (532,132), (118,67), (37,40), (61,50), (48,45), (15,27), (198,85), (480,127), (22,32), (60,50), (228,91), (77,56), (34,39), (5,17), (5,17), (155,77), (76,56), (23,33)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert361 : checkRows 361 ws361 = true := by decide +kernel
private theorem b361 (n : ℕ) (h : 361 ≤ n) (u : n < 381) : G n := cover _ _ cert361 n h u

private def ws381 : List (ℕ × ℕ) := [(10,23), (10,23), (11,24), (75,56), (48,46), (8,21), (499,132), (151,77), (13,26), (118,69), (68,54), (7,20), (47,46), (109,67), (334,111), (180,84), (40,43), (3,14), (3,14), (3,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert381 : checkRows 381 ws381 = true := by decide +kernel
private theorem b381 (n : ℕ) (h : 381 ≤ n) (u : n < 401) : G n := cover _ _ cert381 n h u

private def ws401 : List (ℕ × ℕ) := [(134,74), (30,38), (163,81), (133,74), (4,16), (55,50), (89,62), (161,81), (65,54), (85,61), (321,111), (173,84), (59,52), (2,12), (81,60), (29,38), (103,67), (93,64), (1,9), (1,9)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert401 : checkRows 401 ws401 = true := by decide +kernel
private theorem b401 (n : ℕ) (h : 401 ≤ n) (u : n < 421) : G n := cover _ _ cert401 n h u

private def ws421 : List (ℕ × ℕ) := [(12,26), (32,40), (9,23), (9,23), (30,39), (108,69), (507,139), (94,65), (5,18), (5,18), (28,38), (23,35), (446,132), (47,48), (56,52), (414,128), (20,33), (51,50), (470,136), (42,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert421 : checkRows 421 ws421 = true := by decide +kernel
private theorem b421 (n : ℕ) (h : 421 ≤ n) (u : n < 441) : G n := cover _ _ cert421 n h u

private def ws441 : List (ℕ × ℕ) := [(7,21), (68,57), (55,52), (400,127), (100,68), (433,132), (27,38), (32,41), (218,97), (30,40), (102,69), (126,76), (25,37), (122,75), (377,125), (205,95), (6,20), (6,20), (2544,301), (12,27)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert441 : checkRows 441 ws441 = true := by decide +kernel
private theorem b441 (n : ℕ) (h : 441 ≤ n) (u : n < 461) : G n := cover _ _ cert441 n h u

private def ws461 : List (ℕ × ℕ) := [(462,138), (40,46), (14,29), (26,38), (48,50), (102,70), (34,43), (9,24), (745,173), (4,17), (4,17), (4,17), (21,35), (131,79), (41,47), (3,15), (8,23), (30,41), (84,65), (60,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert461 : checkRows 461 ws461 = true := by decide +kernel
private theorem b461 (n : ℕ) (h : 461 ≤ n) (u : n < 481) : G n := cover _ _ cert461 n h u

private def ws481 : List (ℕ × ℕ) := [(494,145), (25,38), (75,62), (155,86), (46,50), (38,46), (179,92), (5,19), (91,68), (97,70), (71,61), (190,95), (109,74), (317,120), (144,84), (45,50), (20,35), (70,61), (13,29), (14,30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert481 : checkRows 481 ws481 = true := by decide +kernel
private theorem b481 (n : ℕ) (h : 481 ≤ n) (u : n < 501) : G n := cover _ _ cert481 n h u

private def ws501 : List (ℕ × ℕ) := [(174,92), (142,84), (516,151), (113,76), (2,13), (2,13), (44,50), (225,104), (122,79), (25,39), (90,69), (28,41), (36,46), (6,21), (375,132), (446,143), (89,69), (34,45), (18,34), (698,176)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert501 : checkRows 501 ws501 = true := by decide +kernel
private theorem b501 (n : ℕ) (h : 501 ≤ n) (u : n < 521) : G n := cover _ _ cert501 n h u

private def ws521 : List (ℕ × ℕ) := [(144,86), (167,92), (19,35), (23,38), (69,62), (623,168), (8,24), (35,46), (198,100), (189,98), (24,39), (101,74), (192,99), (33,45), (86,69), (4,18), (4,18), (4,18), (285,119), (3,16)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert521 : checkRows 521 ws521 = true := by decide +kernel
private theorem b521 (n : ℕ) (h : 521 ≤ n) (u : n < 541) : G n := cover _ _ cert521 n h u

private def ws541 : List (ℕ × ℕ) := [(1,10), (1,10), (1,10), (1,10), (1,10), (1,10), (330,128), (22,38), (5,20), (199,102), (89,71), (10,27), (177,97), (97,74), (320,127), (1011,215), (433,146), (40,50), (794,193), (33,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert541 : checkRows 541 ws541 = true := by decide +kernel
private theorem b541 (n : ℕ) (h : 541 ≤ n) (u : n < 561) : G n := cover _ _ cert541 n h u

private def ws561 : List (ℕ × ℕ) := [(82,69), (9,26), (24,40), (660,178), (580,168), (45,53), (53,57), (81,69), (41,51), (164,95), (97,75), (39,50), (191,102), (21,38), (63,62), (50,56), (6,22), (46,54), (820,199), (42,52)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert561 : checkRows 561 ws561 = true := by decide +kernel
private theorem b561 (n : ℕ) (h : 561 ≤ n) (u : n < 581) : G n := cover _ _ cert561 n h u

private def ws581 : List (ℕ × ℕ) := [(26,42), (446,151), (14,32), (217,109), (149,92), (64,63), (23,40), (323,131), (66,64), (11,29), (59,61), (300,127), (147,92), (120,84), (1063,227), (19,37), (2,14), (2,14), (2,14), (2,14)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert581 : checkRows 581 ws581 = true := by decide +kernel
private theorem b581 (n : ℕ) (h : 581 ≤ n) (u : n < 601) : G n := cover _ _ cert581 n h u

private def ws601 : List (ℕ × ℕ) := [(10,28), (7,24), (20,38), (44,54), (124,86), (555,170), (21,39), (188,104), (40,52), (4,19), (343,137), (53,59), (80,71), (22,40), (152,95), (30,46), (5,21), (33,48), (65,65), (36,50)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert601 : checkRows 601 ws601 = true := by decide +kernel
private theorem b601 (n : ℕ) (h : 601 ≤ n) (u : n < 621) : G n := cover _ _ cert601 n h u

private def ws621 : List (ℕ × ℕ) := [(16,35), (643,184), (23,41), (81,72), (86,74), (46,56), (3,17), (3,17), (3,17), (73,69), (66,66), (8,26), (42,54), (6,23), (6,23), (6,23), (29,46), (35,50), (72,69), (45,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert621 : checkRows 621 ws621 = true := by decide +kernel
private theorem b621 (n : ℕ) (h : 621 ≤ n) (u : n < 641) : G n := cover _ _ cert621 n h u

private def ws641 : List (ℕ × ℕ) := [(67,67), (504,167), (21,40), (86,75), (898,218), (148,96), (561,176), (36,51), (10,29), (382,148), (90,77), (1591,285), (286,130), (109,84), (315,136), (156,99), (34,50), (31,48), (59,64), (28,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert641 : checkRows 641 ws641 = true := by decide +kernel
private theorem b641 (n : ℕ) (h : 641 ≤ n) (u : n < 661) : G n := cover _ _ cert641 n h u

private def ws661 : List (ℕ × ℕ) := [(1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (1,11), (698,198), (123,90), (20,40), (33,50), (33,50), (84,76), (70,70), (284,132)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert661 : checkRows 661 ws661 = true := by decide +kernel
private theorem b661 (n : ℕ) (h : 661 ≤ n) (u : n < 681) : G n := cover _ _ cert661 n h u

private def ws681 : List (ℕ × ℕ) := [(128,92), (57,64), (44,57), (27,46), (185,109), (4,20), (4,20), (2018,326), (78,74), (8,27), (607,188), (103,84), (87,78), (45,58), (75,73), (35,52), (50,61), (24,44), (43,57), (10,30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert681 : checkRows 681 ws681 = true := by decide +kernel
private theorem b681 (n : ℕ) (h : 681 ≤ n) (u : n < 701) : G n := cover _ _ cert681 n h u

private def ws701 : List (ℕ × ℕ) := [(444,164), (6,24), (124,92), (61,67), (46,59), (83,77), (33,51), (16,37), (17,38), (14,35), (19,40), (370,152), (733,208), (2,15), (3,18), (3,18), (3,18), (58,66), (64,69), (31,50)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert701 : checkRows 701 ws701 = true := by decide +kernel
private theorem b701 (n : ℕ) (h : 701 ≤ n) (u : n < 721) : G n := cover _ _ cert701 n h u

private def ws721 : List (ℕ × ℕ) := [(9,29), (7,26), (359,151), (168,107), (216,120), (266,132), (512,178), (59,67), (32,51), (38,55), (472,172), (122,93), (41,57), (24,45), (209,119), (368,154), (262,132), (99,85), (25,46), (240,127)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert721 : checkRows 721 ws721 = true := by decide +kernel
private theorem b721 (n : ℕ) (h : 721 ≤ n) (u : n < 741) : G n := cover _ _ cert721 n h u

private def ws741 : List (ℕ × ℕ) := [(409,162), (11,32), (66,71), (30,50), (117,92), (114,91), (45,60), (83,79), (26,47), (17,39), (8,28), (152,104), (204,119), (16,38), (15,37), (428,167), (71,74), (38,56), (138,100), (123,95)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert741 : checkRows 741 ws741 = true := by decide +kernel
private theorem b741 (n : ℕ) (h : 741 ≤ n) (u : n < 761) : G n := cover _ _ cert741 n h u

private def ws761 : List (ℕ × ℕ) := [(5,23), (5,23), (5,23), (5,23), (169,110), (23,45), (56,67), (165,109), (472,176), (24,46), (4,21), (4,21), (6,25), (293,142), (434,170), (847,231), (694,211), (67,73), (25,47), (59,69)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert761 : checkRows 761 ws761 = true := by decide +kernel
private theorem b761 (n : ℕ) (h : 761 ≤ n) (u : n < 781) : G n := cover _ _ cert761 n h u

private def ws781 : List (ℕ × ℕ) := [(1719,321), (34,54), (77,78), (397,164), (207,122), (31,52), (736,218), (395,164), (1077,260), (167,111), (38,57), (90,84), (58,69), (20,43), (19,42), (18,41), (16,39), (21,44), (489,182), (36,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert781 : checkRows 781 ws781 = true := by decide +kernel
private theorem b781 (n : ℕ) (h : 781 ≤ n) (u : n < 801) : G n := cover _ _ cert781 n h u

private def ws801 : List (ℕ × ℕ) := [(22,45), (67,74), (23,46), (15,38), (45,62), (256,136), (57,69), (239,132), (14,37), (2,16), (8,29), (30,52), (3,19), (480,182), (245,134), (899,243), (76,79), (336,155), (432,174), (114,95)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert801 : checkRows 801 ws801 = true := by decide +kernel
private theorem b801 (n : ℕ) (h : 801 ≤ n) (u : n < 821) : G n := cover _ _ cert801 n h u

private def ws821 : List (ℕ × ℕ) := [(566,197), (251,136), (35,56), (315,151), (413,171), (52,67), (1,12), (1,12), (100,90), (42,61), (442,177), (123,99), (228,131), (674,215), (158,111), (231,132), (70,77), (104,92), (18,42), (22,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert821 : checkRows 821 ws821 = true := by decide +kernel
private theorem b821 (n : ℕ) (h : 821 ≤ n) (u : n < 841) : G n := cover _ _ cert821 n h u

private def ws841 : List (ℕ × ℕ) := [(985,257), (6,26), (5,24), (16,40), (153,110), (440,178), (34,56), (610,207), (30,53), (15,39), (305,151), (54,69), (63,74), (374,166), (747,228), (47,65), (560,200), (26,50), (26,50), (853,243)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert841 : checkRows 841 ws841 = true := by decide +kernel
private theorem b841 (n : ℕ) (h : 841 ≤ n) (u : n < 861) : G n := cover _ _ cert841 n h u

private def ws861 : List (ℕ × ℕ) := [(14,38), (14,38), (101,92), (27,51), (561,201), (223,132), (62,74), (53,69), (1019,265), (28,52), (13,37), (207,128), (957,258), (10,33), (8,30), (554,201), (350,163), (235,136), (254,141), (21,46)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert861 : checkRows 861 ws861 = true := by decide +kernel
private theorem b861 (n : ℕ) (h : 861 ≤ n) (u : n < 881) : G n := cover _ _ cert861 n h u

private def ws881 : List (ℕ × ℕ) := [(20,45), (19,44), (532,198), (34,57), (52,69), (30,54), (70,79), (200,127), (461,186), (50,68), (80,84), (258,143), (25,50), (39,61), (290,151), (16,41), (230,136), (109,97), (745,233), (15,40)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert881 : checkRows 881 ws881 = true := by decide +kernel
private theorem b881 (n : ℕ) (h : 881 ≤ n) (u : n < 901) : G n := cover _ _ cert881 n h u

private def ws901 : List (ℕ × ℕ) := [(36,59), (51,69), (11,35), (63,76), (228,136), (254,143), (9,32), (61,75), (169,119), (281,150), (14,39), (579,209), (68,79), (3,20), (3,20), (3,20), (225,136), (1272,301), (55,72), (6,27)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert901 : checkRows 901 ws901 = true := by decide +kernel
private theorem b901 (n : ℕ) (h : 901 ≤ n) (u : n < 921) : G n := cover _ _ cert901 n h u

private def ws921 : List (ℕ × ℕ) := [(224,136), (231,138), (609,215), (20,46), (137,109), (7,29), (7,29), (13,38), (31,56), (24,50), (18,44), (51,70), (207,132), (17,43), (519,201), (54,72), (26,52), (4108,523), (32,57), (2,17)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert921 : checkRows 921 ws921 = true := by decide +kernel
private theorem b921 (n : ℕ) (h : 921 ≤ n) (u : n < 941) : G n := cover _ _ cert921 n h u

private def ws941 : List (ℕ × ℕ) := [(2,17), (2,17), (2,17), (2,17), (62,77), (513,201), (8,31), (118,103), (328,164), (421,184), (4,23), (4,23), (4,23), (4,23), (4,23), (15,41), (63,78), (42,65), (383,177), (30,56)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert941 : checkRows 941 ws941 = true := by decide +kernel
private theorem b941 (n : ℕ) (h : 941 ≤ n) (u : n < 961) : G n := cover _ _ cert941 n h u

private def ws961 : List (ℕ × ℕ) := [(166,121), (247,145), (137,111), (381,177), (14,40), (68,81), (66,80), (352,171), (196,131), (23,50), (9,33), (19,46), (303,160), (307,161), (525,206), (44,67), (55,74), (1246,307), (18,45), (428,188)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert961 : checkRows 961 ws961 = true := by decide +kernel
private theorem b961 (n : ℕ) (h : 961 ≤ n) (u : n < 981) : G n := cover _ _ cert961 n h u

private def ws981 : List (ℕ × ℕ) := [(13,39), (58,76), (33,59), (95,95), (142,114), (111,102), (38,63), (926,269), (56,75), (72,84), (1401,326), (208,136), (29,56), (10,35), (110,102), (35,61), (39,64), (337,170), (491,202), (7,30)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert981 : checkRows 981 ws981 = true := by decide +kernel
private theorem b981 (n : ℕ) (h : 981 ≤ n) (u : n < 1001) : G n := cover _ _ cert981 n h u

end SquareCountCertificate
open SquareCountCertificate

theorem OMA.solution : OMA.R_oeis_a237612_R1.H1 := by
  intro n hn hb
  by_cases h25 : n < 501
  · by_cases h12 : n < 241
    · by_cases h6 : n < 121
      · by_cases h3 : n < 61
        · by_cases h1 : n < 21
          · exact b1 n (by omega) (by omega)
          · by_cases h2 : n < 41
            · exact b21 n (by omega) (by omega)
            · exact b41 n (by omega) (by omega)
        · by_cases h4 : n < 81
          · exact b61 n (by omega) (by omega)
          · by_cases h5 : n < 101
            · exact b81 n (by omega) (by omega)
            · exact b101 n (by omega) (by omega)
      · by_cases h9 : n < 181
        · by_cases h7 : n < 141
          · exact b121 n (by omega) (by omega)
          · by_cases h8 : n < 161
            · exact b141 n (by omega) (by omega)
            · exact b161 n (by omega) (by omega)
        · by_cases h10 : n < 201
          · exact b181 n (by omega) (by omega)
          · by_cases h11 : n < 221
            · exact b201 n (by omega) (by omega)
            · exact b221 n (by omega) (by omega)
    · by_cases h18 : n < 361
      · by_cases h15 : n < 301
        · by_cases h13 : n < 261
          · exact b241 n (by omega) (by omega)
          · by_cases h14 : n < 281
            · exact b261 n (by omega) (by omega)
            · exact b281 n (by omega) (by omega)
        · by_cases h16 : n < 321
          · exact b301 n (by omega) (by omega)
          · by_cases h17 : n < 341
            · exact b321 n (by omega) (by omega)
            · exact b341 n (by omega) (by omega)
      · by_cases h21 : n < 421
        · by_cases h19 : n < 381
          · exact b361 n (by omega) (by omega)
          · by_cases h20 : n < 401
            · exact b381 n (by omega) (by omega)
            · exact b401 n (by omega) (by omega)
        · by_cases h23 : n < 461
          · by_cases h22 : n < 441
            · exact b421 n (by omega) (by omega)
            · exact b441 n (by omega) (by omega)
          · by_cases h24 : n < 481
            · exact b461 n (by omega) (by omega)
            · exact b481 n (by omega) (by omega)
  · by_cases h37 : n < 741
    · by_cases h31 : n < 621
      · by_cases h28 : n < 561
        · by_cases h26 : n < 521
          · exact b501 n (by omega) (by omega)
          · by_cases h27 : n < 541
            · exact b521 n (by omega) (by omega)
            · exact b541 n (by omega) (by omega)
        · by_cases h29 : n < 581
          · exact b561 n (by omega) (by omega)
          · by_cases h30 : n < 601
            · exact b581 n (by omega) (by omega)
            · exact b601 n (by omega) (by omega)
      · by_cases h34 : n < 681
        · by_cases h32 : n < 641
          · exact b621 n (by omega) (by omega)
          · by_cases h33 : n < 661
            · exact b641 n (by omega) (by omega)
            · exact b661 n (by omega) (by omega)
        · by_cases h35 : n < 701
          · exact b681 n (by omega) (by omega)
          · by_cases h36 : n < 721
            · exact b701 n (by omega) (by omega)
            · exact b721 n (by omega) (by omega)
    · by_cases h43 : n < 861
      · by_cases h40 : n < 801
        · by_cases h38 : n < 761
          · exact b741 n (by omega) (by omega)
          · by_cases h39 : n < 781
            · exact b761 n (by omega) (by omega)
            · exact b781 n (by omega) (by omega)
        · by_cases h41 : n < 821
          · exact b801 n (by omega) (by omega)
          · by_cases h42 : n < 841
            · exact b821 n (by omega) (by omega)
            · exact b841 n (by omega) (by omega)
      · by_cases h46 : n < 921
        · by_cases h44 : n < 881
          · exact b861 n (by omega) (by omega)
          · by_cases h45 : n < 901
            · exact b881 n (by omega) (by omega)
            · exact b901 n (by omega) (by omega)
        · by_cases h48 : n < 961
          · by_cases h47 : n < 941
            · exact b921 n (by omega) (by omega)
            · exact b941 n (by omega) (by omega)
          · by_cases h49 : n < 981
            · exact b961 n (by omega) (by omega)
            · exact b981 n (by omega) (by omega)
