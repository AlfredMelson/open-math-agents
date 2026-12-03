import OMAReductions.R_oeis_a282355_R1

/-! We certify the finite search reported in @goldjoshua81-dev's reduction.
Each certificate row specifies a prime-indexed prime and a factor of the
remaining semiprime. The factor and the complementary quotient are tested
against the prime divisors through the square root. -/
namespace PrimeIndexedSums

private def Goal (n : ℕ) : Prop := ∃ j p q : ℕ, j.Prime ∧ p.Prime ∧ q.Prime ∧
  n = Nat.nth Nat.Prime (j-1) + p*q

private def fac : ℕ := 850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000
private theorem fac_eq : Nat.factorial 71 = fac := by decide +kernel

private def smallPrime (v : ℕ) : Bool :=
  if v ≤ 71 then decide v.Prime else v.gcd fac == 1

private theorem smallPrime_spec (v : ℕ) (hu : v < 5000) : smallPrime v = true ↔ v.Prime := by
  by_cases hs : v ≤ 71
  · simp [smallPrime, hs]
  simp only [smallPrime, if_neg hs, beq_iff_eq]
  constructor
  · intro hg
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hr hdiv
    have hroot : v.sqrt < 72 := Nat.sqrt_lt'.mpr (by omega)
    have hd : m ∣ Nat.factorial 71 := Nat.dvd_factorial (by omega) (by omega)
    rw [fac_eq] at hd
    have h := Nat.dvd_gcd hdiv hd
    rw [hg] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  · intro hp
    change v.Coprime fac
    rw [← fac_eq, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact hs

private def scan (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => scan lo k + (if smallPrime (lo+k) then 1 else 0)

private theorem scan_correct (lo k : ℕ) (h : lo+k ≤ 5000) :
    Nat.count Nat.Prime (lo+k) = Nat.count Nat.Prime lo + scan lo k := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    change Nat.count Nat.Prime ((lo+k)+1) = Nat.count Nat.Prime lo + (scan lo k + _)
    by_cases hp : (lo+k).Prime
    · have htest := (smallPrime_spec _ (by omega)).mpr hp
      rw [Nat.count_succ Nat.Prime (lo+k), if_pos hp, ih (by omega)]
      simp [htest, Nat.add_assoc]
    · have htest : smallPrime (lo+k) = false := by
        cases h' : smallPrime (lo+k)
        · rfl
        · exact (hp ((smallPrime_spec _ (by omega)).mp h')).elim
      simp [Nat.count_succ, ih (by omega), hp, htest]

private theorem increment {lo v total : ℕ} (width : ℕ) (h : Nat.count Nat.Prime lo = v)
    (bound : lo+width ≤ 5000) (check : v + scan lo width = total) :
    Nat.count Nat.Prime (lo+width) = total := by rw [scan_correct _ _ bound, h, check]

private theorem count0 : Nat.count Nat.Prime 0 = 0 := by simp

private theorem count3 : Nat.count Nat.Prime 3 = 1 := increment 3 count0 (by decide) (by decide +kernel)
private theorem count5 : Nat.count Nat.Prime 5 = 2 := increment 2 count3 (by decide) (by decide +kernel)
private theorem count11 : Nat.count Nat.Prime 11 = 4 := increment 6 count5 (by decide) (by decide +kernel)
private theorem count17 : Nat.count Nat.Prime 17 = 6 := increment 6 count11 (by decide) (by decide +kernel)
private theorem count31 : Nat.count Nat.Prime 31 = 10 := increment 14 count17 (by decide) (by decide +kernel)
private theorem count32 : Nat.count Nat.Prime 32 = 11 := increment 1 count31 (by decide) (by decide +kernel)
private theorem count41 : Nat.count Nat.Prime 41 = 12 := increment 9 count32 (by decide) (by decide +kernel)
private theorem count59 : Nat.count Nat.Prime 59 = 16 := increment 18 count41 (by decide) (by decide +kernel)
private theorem count64 : Nat.count Nat.Prime 64 = 18 := increment 5 count59 (by decide) (by decide +kernel)
private theorem count67 : Nat.count Nat.Prime 67 = 18 := increment 3 count64 (by decide) (by decide +kernel)
private theorem count83 : Nat.count Nat.Prime 83 = 22 := increment 16 count67 (by decide) (by decide +kernel)
private theorem count96 : Nat.count Nat.Prime 96 = 24 := increment 13 count83 (by decide) (by decide +kernel)
private theorem count109 : Nat.count Nat.Prime 109 = 28 := increment 13 count96 (by decide) (by decide +kernel)
private theorem count127 : Nat.count Nat.Prime 127 = 30 := increment 18 count109 (by decide) (by decide +kernel)
private theorem count128 : Nat.count Nat.Prime 128 = 31 := increment 1 count127 (by decide) (by decide +kernel)
private theorem count157 : Nat.count Nat.Prime 157 = 36 := increment 29 count128 (by decide) (by decide +kernel)
private theorem count160 : Nat.count Nat.Prime 160 = 37 := increment 3 count157 (by decide) (by decide +kernel)
private theorem count179 : Nat.count Nat.Prime 179 = 40 := increment 19 count160 (by decide) (by decide +kernel)
private theorem count191 : Nat.count Nat.Prime 191 = 42 := increment 12 count179 (by decide) (by decide +kernel)
private theorem count192 : Nat.count Nat.Prime 192 = 43 := increment 1 count191 (by decide) (by decide +kernel)
private theorem count211 : Nat.count Nat.Prime 211 = 46 := increment 19 count192 (by decide) (by decide +kernel)
private theorem count224 : Nat.count Nat.Prime 224 = 48 := increment 13 count211 (by decide) (by decide +kernel)
private theorem count241 : Nat.count Nat.Prime 241 = 52 := increment 17 count224 (by decide) (by decide +kernel)
private theorem count256 : Nat.count Nat.Prime 256 = 54 := increment 15 count241 (by decide) (by decide +kernel)
private theorem count277 : Nat.count Nat.Prime 277 = 58 := increment 21 count256 (by decide) (by decide +kernel)
private theorem count283 : Nat.count Nat.Prime 283 = 60 := increment 6 count277 (by decide) (by decide +kernel)
private theorem count288 : Nat.count Nat.Prime 288 = 61 := increment 5 count283 (by decide) (by decide +kernel)
private theorem count320 : Nat.count Nat.Prime 320 = 66 := increment 32 count288 (by decide) (by decide +kernel)
private theorem count331 : Nat.count Nat.Prime 331 = 66 := increment 11 count320 (by decide) (by decide +kernel)
private theorem count352 : Nat.count Nat.Prime 352 = 70 := increment 21 count331 (by decide) (by decide +kernel)
private theorem count353 : Nat.count Nat.Prime 353 = 70 := increment 1 count352 (by decide) (by decide +kernel)
private theorem count367 : Nat.count Nat.Prime 367 = 72 := increment 14 count353 (by decide) (by decide +kernel)
private theorem count384 : Nat.count Nat.Prime 384 = 76 := increment 17 count367 (by decide) (by decide +kernel)
private theorem count401 : Nat.count Nat.Prime 401 = 78 := increment 17 count384 (by decide) (by decide +kernel)
private theorem count416 : Nat.count Nat.Prime 416 = 80 := increment 15 count401 (by decide) (by decide +kernel)
private theorem count431 : Nat.count Nat.Prime 431 = 82 := increment 15 count416 (by decide) (by decide +kernel)
private theorem count448 : Nat.count Nat.Prime 448 = 86 := increment 17 count431 (by decide) (by decide +kernel)
private theorem count461 : Nat.count Nat.Prime 461 = 88 := increment 13 count448 (by decide) (by decide +kernel)
private theorem count480 : Nat.count Nat.Prime 480 = 92 := increment 19 count461 (by decide) (by decide +kernel)
private theorem count509 : Nat.count Nat.Prime 509 = 96 := increment 29 count480 (by decide) (by decide +kernel)
private theorem count512 : Nat.count Nat.Prime 512 = 97 := increment 3 count509 (by decide) (by decide +kernel)
private theorem count544 : Nat.count Nat.Prime 544 = 100 := increment 32 count512 (by decide) (by decide +kernel)
private theorem count547 : Nat.count Nat.Prime 547 = 100 := increment 3 count544 (by decide) (by decide +kernel)
private theorem count563 : Nat.count Nat.Prime 563 = 102 := increment 16 count547 (by decide) (by decide +kernel)
private theorem count576 : Nat.count Nat.Prime 576 = 105 := increment 13 count563 (by decide) (by decide +kernel)
private theorem count587 : Nat.count Nat.Prime 587 = 106 := increment 11 count576 (by decide) (by decide +kernel)
private theorem count599 : Nat.count Nat.Prime 599 = 108 := increment 12 count587 (by decide) (by decide +kernel)
private theorem count608 : Nat.count Nat.Prime 608 = 111 := increment 9 count599 (by decide) (by decide +kernel)
private theorem count617 : Nat.count Nat.Prime 617 = 112 := increment 9 count608 (by decide) (by decide +kernel)
private theorem count640 : Nat.count Nat.Prime 640 = 115 := increment 23 count617 (by decide) (by decide +kernel)
private theorem count672 : Nat.count Nat.Prime 672 = 121 := increment 32 count640 (by decide) (by decide +kernel)
private theorem count704 : Nat.count Nat.Prime 704 = 126 := increment 32 count672 (by decide) (by decide +kernel)
private theorem count709 : Nat.count Nat.Prime 709 = 126 := increment 5 count704 (by decide) (by decide +kernel)
private theorem count736 : Nat.count Nat.Prime 736 = 130 := increment 27 count709 (by decide) (by decide +kernel)
private theorem count739 : Nat.count Nat.Prime 739 = 130 := increment 3 count736 (by decide) (by decide +kernel)
private theorem count768 : Nat.count Nat.Prime 768 = 135 := increment 29 count739 (by decide) (by decide +kernel)
private theorem count773 : Nat.count Nat.Prime 773 = 136 := increment 5 count768 (by decide) (by decide +kernel)
private theorem count797 : Nat.count Nat.Prime 797 = 138 := increment 24 count773 (by decide) (by decide +kernel)
private theorem count800 : Nat.count Nat.Prime 800 = 139 := increment 3 count797 (by decide) (by decide +kernel)
private theorem count832 : Nat.count Nat.Prime 832 = 145 := increment 32 count800 (by decide) (by decide +kernel)
private theorem count859 : Nat.count Nat.Prime 859 = 148 := increment 27 count832 (by decide) (by decide +kernel)
private theorem count864 : Nat.count Nat.Prime 864 = 150 := increment 5 count859 (by decide) (by decide +kernel)
private theorem count877 : Nat.count Nat.Prime 877 = 150 := increment 13 count864 (by decide) (by decide +kernel)
private theorem count896 : Nat.count Nat.Prime 896 = 154 := increment 19 count877 (by decide) (by decide +kernel)
private theorem count919 : Nat.count Nat.Prime 919 = 156 := increment 23 count896 (by decide) (by decide +kernel)
private theorem count928 : Nat.count Nat.Prime 928 = 157 := increment 9 count919 (by decide) (by decide +kernel)
private theorem count960 : Nat.count Nat.Prime 960 = 162 := increment 32 count928 (by decide) (by decide +kernel)
private theorem count967 : Nat.count Nat.Prime 967 = 162 := increment 7 count960 (by decide) (by decide +kernel)
private theorem count992 : Nat.count Nat.Prime 992 = 167 := increment 25 count967 (by decide) (by decide +kernel)
private theorem count1024 : Nat.count Nat.Prime 1024 = 172 := increment 32 count992 (by decide) (by decide +kernel)
private theorem count1031 : Nat.count Nat.Prime 1031 = 172 := increment 7 count1024 (by decide) (by decide +kernel)
private theorem count1056 : Nat.count Nat.Prime 1056 = 177 := increment 25 count1031 (by decide) (by decide +kernel)
private theorem count1063 : Nat.count Nat.Prime 1063 = 178 := increment 7 count1056 (by decide) (by decide +kernel)
private theorem count1088 : Nat.count Nat.Prime 1088 = 181 := increment 25 count1063 (by decide) (by decide +kernel)
private theorem count1120 : Nat.count Nat.Prime 1120 = 187 := increment 32 count1088 (by decide) (by decide +kernel)
private theorem count1152 : Nat.count Nat.Prime 1152 = 190 := increment 32 count1120 (by decide) (by decide +kernel)
private theorem count1153 : Nat.count Nat.Prime 1153 = 190 := increment 1 count1152 (by decide) (by decide +kernel)
private theorem count1184 : Nat.count Nat.Prime 1184 = 194 := increment 31 count1153 (by decide) (by decide +kernel)
private theorem count1201 : Nat.count Nat.Prime 1201 = 196 := increment 17 count1184 (by decide) (by decide +kernel)
private theorem count1216 : Nat.count Nat.Prime 1216 = 198 := increment 15 count1201 (by decide) (by decide +kernel)
private theorem count1217 : Nat.count Nat.Prime 1217 = 198 := increment 1 count1216 (by decide) (by decide +kernel)
private theorem count1248 : Nat.count Nat.Prime 1248 = 203 := increment 31 count1217 (by decide) (by decide +kernel)
private theorem count1280 : Nat.count Nat.Prime 1280 = 207 := increment 32 count1248 (by decide) (by decide +kernel)
private theorem count1297 : Nat.count Nat.Prime 1297 = 210 := increment 17 count1280 (by decide) (by decide +kernel)
private theorem count1312 : Nat.count Nat.Prime 1312 = 214 := increment 15 count1297 (by decide) (by decide +kernel)
private theorem count1344 : Nat.count Nat.Prime 1344 = 217 := increment 32 count1312 (by decide) (by decide +kernel)
private theorem count1376 : Nat.count Nat.Prime 1376 = 220 := increment 32 count1344 (by decide) (by decide +kernel)
private theorem count1408 : Nat.count Nat.Prime 1408 = 222 := increment 32 count1376 (by decide) (by decide +kernel)
private theorem count1433 : Nat.count Nat.Prime 1433 = 226 := increment 25 count1408 (by decide) (by decide +kernel)
private theorem count1440 : Nat.count Nat.Prime 1440 = 228 := increment 7 count1433 (by decide) (by decide +kernel)
private theorem count1472 : Nat.count Nat.Prime 1472 = 233 := increment 32 count1440 (by decide) (by decide +kernel)
private theorem count1499 : Nat.count Nat.Prime 1499 = 238 := increment 27 count1472 (by decide) (by decide +kernel)
private theorem count1504 : Nat.count Nat.Prime 1504 = 239 := increment 5 count1499 (by decide) (by decide +kernel)
private theorem count1523 : Nat.count Nat.Prime 1523 = 240 := increment 19 count1504 (by decide) (by decide +kernel)
private theorem count1536 : Nat.count Nat.Prime 1536 = 242 := increment 13 count1523 (by decide) (by decide +kernel)
private theorem count1568 : Nat.count Nat.Prime 1568 = 247 := increment 32 count1536 (by decide) (by decide +kernel)
private theorem count1597 : Nat.count Nat.Prime 1597 = 250 := increment 29 count1568 (by decide) (by decide +kernel)
private theorem count1600 : Nat.count Nat.Prime 1600 = 251 := increment 3 count1597 (by decide) (by decide +kernel)
private theorem count1621 : Nat.count Nat.Prime 1621 = 256 := increment 21 count1600 (by decide) (by decide +kernel)
private theorem count1632 : Nat.count Nat.Prime 1632 = 258 := increment 11 count1621 (by decide) (by decide +kernel)
private theorem count1664 : Nat.count Nat.Prime 1664 = 261 := increment 32 count1632 (by decide) (by decide +kernel)
private theorem count1669 : Nat.count Nat.Prime 1669 = 262 := increment 5 count1664 (by decide) (by decide +kernel)
private theorem count1696 : Nat.count Nat.Prime 1696 = 264 := increment 27 count1669 (by decide) (by decide +kernel)
private theorem count1728 : Nat.count Nat.Prime 1728 = 269 := increment 32 count1696 (by decide) (by decide +kernel)
private theorem count1741 : Nat.count Nat.Prime 1741 = 270 := increment 13 count1728 (by decide) (by decide +kernel)
private theorem count1760 : Nat.count Nat.Prime 1760 = 274 := increment 19 count1741 (by decide) (by decide +kernel)
private theorem count1787 : Nat.count Nat.Prime 1787 = 276 := increment 27 count1760 (by decide) (by decide +kernel)
private theorem count1792 : Nat.count Nat.Prime 1792 = 278 := increment 5 count1787 (by decide) (by decide +kernel)
private theorem count1824 : Nat.count Nat.Prime 1824 = 281 := increment 32 count1792 (by decide) (by decide +kernel)
private theorem count1856 : Nat.count Nat.Prime 1856 = 283 := increment 32 count1824 (by decide) (by decide +kernel)
private theorem count1888 : Nat.count Nat.Prime 1888 = 289 := increment 32 count1856 (by decide) (by decide +kernel)
private theorem count1920 : Nat.count Nat.Prime 1920 = 293 := increment 32 count1888 (by decide) (by decide +kernel)
private theorem count1952 : Nat.count Nat.Prime 1952 = 297 := increment 32 count1920 (by decide) (by decide +kernel)
private theorem count1984 : Nat.count Nat.Prime 1984 = 299 := increment 32 count1952 (by decide) (by decide +kernel)
private theorem count2016 : Nat.count Nat.Prime 2016 = 305 := increment 32 count1984 (by decide) (by decide +kernel)
private theorem count2048 : Nat.count Nat.Prime 2048 = 309 := increment 32 count2016 (by decide) (by decide +kernel)
private theorem count2080 : Nat.count Nat.Prime 2080 = 312 := increment 32 count2048 (by decide) (by decide +kernel)
private theorem count2112 : Nat.count Nat.Prime 2112 = 318 := increment 32 count2080 (by decide) (by decide +kernel)
private theorem count2144 : Nat.count Nat.Prime 2144 = 324 := increment 32 count2112 (by decide) (by decide +kernel)
private theorem count2176 : Nat.count Nat.Prime 2176 = 326 := increment 32 count2144 (by decide) (by decide +kernel)
private theorem count2208 : Nat.count Nat.Prime 2208 = 329 := increment 32 count2176 (by decide) (by decide +kernel)
private theorem count2221 : Nat.count Nat.Prime 2221 = 330 := increment 13 count2208 (by decide) (by decide +kernel)
private theorem count2240 : Nat.count Nat.Prime 2240 = 333 := increment 19 count2221 (by decide) (by decide +kernel)
private theorem count2272 : Nat.count Nat.Prime 2272 = 337 := increment 32 count2240 (by decide) (by decide +kernel)
private theorem count2304 : Nat.count Nat.Prime 2304 = 342 := increment 32 count2272 (by decide) (by decide +kernel)
private theorem count2336 : Nat.count Nat.Prime 2336 = 345 := increment 32 count2304 (by decide) (by decide +kernel)
private theorem count2351 : Nat.count Nat.Prime 2351 = 348 := increment 15 count2336 (by decide) (by decide +kernel)
private theorem count2368 : Nat.count Nat.Prime 2368 = 350 := increment 17 count2351 (by decide) (by decide +kernel)
private theorem count2400 : Nat.count Nat.Prime 2400 = 357 := increment 32 count2368 (by decide) (by decide +kernel)
private theorem count2432 : Nat.count Nat.Prime 2432 = 360 := increment 32 count2400 (by decide) (by decide +kernel)
private theorem count2464 : Nat.count Nat.Prime 2464 = 364 := increment 32 count2432 (by decide) (by decide +kernel)
private theorem count2496 : Nat.count Nat.Prime 2496 = 367 := increment 32 count2464 (by decide) (by decide +kernel)
private theorem count2528 : Nat.count Nat.Prime 2528 = 369 := increment 32 count2496 (by decide) (by decide +kernel)
private theorem count2560 : Nat.count Nat.Prime 2560 = 375 := increment 32 count2528 (by decide) (by decide +kernel)
private theorem count2592 : Nat.count Nat.Prime 2592 = 377 := increment 32 count2560 (by decide) (by decide +kernel)
private theorem count2624 : Nat.count Nat.Prime 2624 = 381 := increment 32 count2592 (by decide) (by decide +kernel)
private theorem count2656 : Nat.count Nat.Prime 2656 = 383 := increment 32 count2624 (by decide) (by decide +kernel)
private theorem count2688 : Nat.count Nat.Prime 2688 = 390 := increment 32 count2656 (by decide) (by decide +kernel)
private theorem count2720 : Nat.count Nat.Prime 2720 = 397 := increment 32 count2688 (by decide) (by decide +kernel)
private theorem count2752 : Nat.count Nat.Prime 2752 = 401 := increment 32 count2720 (by decide) (by decide +kernel)
private theorem count2784 : Nat.count Nat.Prime 2784 = 404 := increment 32 count2752 (by decide) (by decide +kernel)
private theorem count2816 : Nat.count Nat.Prime 2816 = 409 := increment 32 count2784 (by decide) (by decide +kernel)
private theorem count2848 : Nat.count Nat.Prime 2848 = 413 := increment 32 count2816 (by decide) (by decide +kernel)
private theorem count2880 : Nat.count Nat.Prime 2880 = 417 := increment 32 count2848 (by decide) (by decide +kernel)
private theorem count2912 : Nat.count Nat.Prime 2912 = 421 := increment 32 count2880 (by decide) (by decide +kernel)
private theorem count2944 : Nat.count Nat.Prime 2944 = 424 := increment 32 count2912 (by decide) (by decide +kernel)
private theorem count2976 : Nat.count Nat.Prime 2976 = 429 := increment 32 count2944 (by decide) (by decide +kernel)
private theorem count3008 : Nat.count Nat.Prime 3008 = 431 := increment 32 count2976 (by decide) (by decide +kernel)
private theorem count3040 : Nat.count Nat.Prime 3040 = 435 := increment 32 count3008 (by decide) (by decide +kernel)
private theorem count3072 : Nat.count Nat.Prime 3072 = 439 := increment 32 count3040 (by decide) (by decide +kernel)
private theorem count3104 : Nat.count Nat.Prime 3104 = 442 := increment 32 count3072 (by decide) (by decide +kernel)
private theorem count3136 : Nat.count Nat.Prime 3136 = 445 := increment 32 count3104 (by decide) (by decide +kernel)
private theorem count3168 : Nat.count Nat.Prime 3168 = 448 := increment 32 count3136 (by decide) (by decide +kernel)
private theorem count3200 : Nat.count Nat.Prime 3200 = 452 := increment 32 count3168 (by decide) (by decide +kernel)
private theorem count3232 : Nat.count Nat.Prime 3232 = 457 := increment 32 count3200 (by decide) (by decide +kernel)
private theorem count3264 : Nat.count Nat.Prime 3264 = 461 := increment 32 count3232 (by decide) (by decide +kernel)
private theorem count3296 : Nat.count Nat.Prime 3296 = 462 := increment 32 count3264 (by decide) (by decide +kernel)
private theorem count3328 : Nat.count Nat.Prime 3328 = 468 := increment 32 count3296 (by decide) (by decide +kernel)
private theorem count3360 : Nat.count Nat.Prime 3360 = 473 := increment 32 count3328 (by decide) (by decide +kernel)
private theorem count3392 : Nat.count Nat.Prime 3392 = 478 := increment 32 count3360 (by decide) (by decide +kernel)
private theorem count3424 : Nat.count Nat.Prime 3424 = 480 := increment 32 count3392 (by decide) (by decide +kernel)
private theorem count3456 : Nat.count Nat.Prime 3456 = 482 := increment 32 count3424 (by decide) (by decide +kernel)
private theorem count3488 : Nat.count Nat.Prime 3488 = 487 := increment 32 count3456 (by decide) (by decide +kernel)
private theorem count3517 : Nat.count Nat.Prime 3517 = 490 := increment 29 count3488 (by decide) (by decide +kernel)

private theorem entry {index prime : ℕ} (hi : index < 5000) (hp : prime < 5000)
    (ci : smallPrime index = true) (cp : smallPrime prime = true)
    (c : Nat.count Nat.Prime prime = index-1) :
    index.Prime ∧ Nat.nth Nat.Prime (index-1) = prime := by
  refine ⟨(smallPrime_spec index hi).mp ci, ?_⟩
  rw [← c]
  exact Nat.nth_count ((smallPrime_spec prime hp).mp cp)

private def indexed : ℕ → ℕ × ℕ
  | 0 => (2, 3)
  | 1 => (3, 5)
  | 2 => (5, 11)
  | 3 => (7, 17)
  | 4 => (11, 31)
  | 5 => (13, 41)
  | 6 => (17, 59)
  | 7 => (19, 67)
  | 8 => (23, 83)
  | 9 => (29, 109)
  | 10 => (31, 127)
  | 11 => (37, 157)
  | 12 => (41, 179)
  | 13 => (43, 191)
  | 14 => (47, 211)
  | 15 => (53, 241)
  | 16 => (59, 277)
  | 17 => (61, 283)
  | 18 => (67, 331)
  | 19 => (71, 353)
  | 20 => (73, 367)
  | 21 => (79, 401)
  | 22 => (83, 431)
  | 23 => (89, 461)
  | 24 => (97, 509)
  | 25 => (101, 547)
  | 26 => (103, 563)
  | 27 => (107, 587)
  | 28 => (109, 599)
  | 29 => (113, 617)
  | 30 => (127, 709)
  | 31 => (131, 739)
  | 32 => (137, 773)
  | 33 => (139, 797)
  | 34 => (149, 859)
  | 35 => (151, 877)
  | 36 => (157, 919)
  | 37 => (163, 967)
  | 38 => (173, 1031)
  | 39 => (179, 1063)
  | 40 => (191, 1153)
  | 41 => (197, 1201)
  | 42 => (199, 1217)
  | 43 => (211, 1297)
  | 44 => (227, 1433)
  | 45 => (239, 1499)
  | 46 => (241, 1523)
  | 47 => (251, 1597)
  | 48 => (257, 1621)
  | 49 => (263, 1669)
  | 50 => (271, 1741)
  | 51 => (277, 1787)
  | 52 => (331, 2221)
  | 53 => (349, 2351)
  | 54 => (491, 3517)
  | _ => (2, 3)

set_option maxHeartbeats 2000000 in
private theorem indexed_ok (i : ℕ) (hi : i < 55) :
    (indexed i).1.Prime ∧ Nat.nth Nat.Prime ((indexed i).1-1) = (indexed i).2 := by
  interval_cases i
  · exact entry (index := 2) (prime := 3) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count3
  · exact entry (index := 3) (prime := 5) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count5
  · exact entry (index := 5) (prime := 11) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count11
  · exact entry (index := 7) (prime := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count17
  · exact entry (index := 11) (prime := 31) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count31
  · exact entry (index := 13) (prime := 41) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count41
  · exact entry (index := 17) (prime := 59) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count59
  · exact entry (index := 19) (prime := 67) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count67
  · exact entry (index := 23) (prime := 83) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count83
  · exact entry (index := 29) (prime := 109) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count109
  · exact entry (index := 31) (prime := 127) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count127
  · exact entry (index := 37) (prime := 157) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count157
  · exact entry (index := 41) (prime := 179) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count179
  · exact entry (index := 43) (prime := 191) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count191
  · exact entry (index := 47) (prime := 211) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count211
  · exact entry (index := 53) (prime := 241) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count241
  · exact entry (index := 59) (prime := 277) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count277
  · exact entry (index := 61) (prime := 283) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count283
  · exact entry (index := 67) (prime := 331) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count331
  · exact entry (index := 71) (prime := 353) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count353
  · exact entry (index := 73) (prime := 367) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count367
  · exact entry (index := 79) (prime := 401) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count401
  · exact entry (index := 83) (prime := 431) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count431
  · exact entry (index := 89) (prime := 461) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count461
  · exact entry (index := 97) (prime := 509) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count509
  · exact entry (index := 101) (prime := 547) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count547
  · exact entry (index := 103) (prime := 563) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count563
  · exact entry (index := 107) (prime := 587) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count587
  · exact entry (index := 109) (prime := 599) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count599
  · exact entry (index := 113) (prime := 617) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count617
  · exact entry (index := 127) (prime := 709) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count709
  · exact entry (index := 131) (prime := 739) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count739
  · exact entry (index := 137) (prime := 773) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count773
  · exact entry (index := 139) (prime := 797) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count797
  · exact entry (index := 149) (prime := 859) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count859
  · exact entry (index := 151) (prime := 877) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count877
  · exact entry (index := 157) (prime := 919) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count919
  · exact entry (index := 163) (prime := 967) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count967
  · exact entry (index := 173) (prime := 1031) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1031
  · exact entry (index := 179) (prime := 1063) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1063
  · exact entry (index := 191) (prime := 1153) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1153
  · exact entry (index := 197) (prime := 1201) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1201
  · exact entry (index := 199) (prime := 1217) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1217
  · exact entry (index := 211) (prime := 1297) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1297
  · exact entry (index := 227) (prime := 1433) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1433
  · exact entry (index := 239) (prime := 1499) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1499
  · exact entry (index := 241) (prime := 1523) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1523
  · exact entry (index := 251) (prime := 1597) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1597
  · exact entry (index := 257) (prime := 1621) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1621
  · exact entry (index := 263) (prime := 1669) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1669
  · exact entry (index := 271) (prime := 1741) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1741
  · exact entry (index := 277) (prime := 1787) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count1787
  · exact entry (index := 331) (prime := 2221) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count2221
  · exact entry (index := 349) (prime := 2351) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count2351
  · exact entry (index := 491) (prime := 3517) (by decide) (by decide) (by decide +kernel) (by decide +kernel) count3517

private def valid (n code : ℕ) : Prop :=
  let i := code / 128
  let p := code % 128
  let q := (n - (indexed i).2) / p
  i < 55 ∧ q < 5000 ∧ smallPrime p = true ∧ smallPrime q = true ∧ n = (indexed i).2 + p*q

private instance (n c : ℕ) : Decidable (valid n c) := by unfold valid; infer_instance

private theorem valid_sound {n code : ℕ} (h : valid n code) : Goal n := by
  let i := code / 128
  let p := code % 128
  let q := (n - (indexed i).2) / p
  obtain ⟨hi,hq,hp',hq',he⟩ := h
  obtain ⟨hj,hval⟩ := indexed_ok i hi
  have hp : p < 5000 := by dsimp [p]; omega
  refine ⟨(indexed i).1,p,q,hj,(smallPrime_spec p hp).mp hp',(smallPrime_spec q hq).mp hq',?_⟩
  rw [hval]
  exact he

private def verify : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: tail => decide (valid n c) && verify (n+1) tail
termination_by _ rows => rows.length

private theorem verify_sound {n a : ℕ} {rows : List ℕ} (h : verify a rows = true)
    (hl : a ≤ n) (hu : n < a + rows.length) : Goal n := by
  induction rows generalizing a with
  | nil => simp at hu; omega
  | cons c tail ih =>
    rw [verify] at h
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = a
    · subst n; exact valid_sound (of_decide_eq_true first)
    · exact ih rest (by omega) (by simp only [List.length_cons] at hu; omega)

private def rows528 : List ℕ := [267, 2, 17, 130, 23, 514, 151, 2690, 13, 258, 5, 1410, 3, 2, 131, 130, 269, 2, 3, 130, 5, 258, 133, 1410, 389, 258, 19, 386, 7, 2, 135, 130, 387, 770, 13, 1154, 141, 2, 517, 130, 5, 2, 133, 130, 901, 258, 515, 1154, 3, 258, 131, 386, 1031, 898, 3, 386, 7, 514, 11, 1154, 139, 2, 259, 130, 19, 514, 3, 642, 131, 258, 391, 1922, 3, 770, 131, 386, 515, 898, 403, 642]
private theorem ok528 : verify 528 rows528 = true := by decide +kernel
private theorem block528 {n : ℕ} (h₁ : 528 ≤ n) (h₂ : n < 608) : Goal n :=
  verify_sound ok528 h₁ h₂

private def rows608 : List ℕ := [259, 898, 515, 1154, 519, 770, 13, 1410, 141, 2, 781, 130, 531, 770, 269, 1154, 651, 2, 7, 130, 135, 2, 659, 130, 17, 258, 145, 1154, 3, 2, 5, 130, 133, 1282, 525, 386, 259, 258, 261, 1154, 787, 1026, 387, 386, 11, 514, 139, 642, 771, 514, 5, 1410, 133, 1538, 1027, 642, 515, 2, 261, 130, 1165, 1026, 23, 1154, 3, 258, 11, 642, 139, 2, 279, 130, 259, 770, 7, 1410, 3, 258, 131, 1922]
private theorem ok608 : verify 608 rows608 = true := by decide +kernel
private theorem block608 {n : ℕ} (h₁ : 608 ≤ n) (h₂ : n < 688) : Goal n :=
  verify_sound ok608 h₁ h₂

private def rows688 : List ℕ := [5, 898, 3, 386, 13, 514, 141, 1154, 261, 2, 5, 130, 17, 2, 3, 130, 131, 258, 19, 1922, 147, 2, 7, 130, 135, 1282, 275, 386, 23, 258, 151, 1410, 3, 2, 131, 130, 7, 514, 3, 2690, 131, 258, 407, 1154, 263, 770, 17, 386, 145, 2, 391, 130, 11, 898, 139, 1154, 535, 258, 771, 642, 5, 2, 133, 130, 7, 770, 135, 1922, 3, 258, 5, 642, 133, 2, 389, 130, 259, 514, 7, 1922]
private theorem ok688 : verify 688 rows688 = true := by decide +kernel
private theorem block688 {n : ℕ} (h₁ : 688 ≤ n) (h₂ : n < 768) : Goal n :=
  verify_sound ok688 h₁ h₂

private def rows768 : List ℕ := [135, 2, 13, 130, 141, 898, 3, 386, 131, 258, 269, 1410, 391, 2, 19, 130, 11, 898, 139, 642, 5, 258, 133, 1410, 3, 770, 7, 386, 13, 2, 141, 130, 259, 898, 17, 1154, 145, 2, 11, 130, 139, 514, 3, 386, 131, 258, 267, 1154, 3, 770, 5, 386, 19, 2, 147, 130, 259, 514, 261, 1154, 275, 258, 387, 1410, 389, 514, 3, 386, 131, 770, 5, 2050, 133, 2, 259, 130, 29, 2, 3, 130]
private theorem ok768 : verify 768 rows768 = true := by decide +kernel
private theorem block768 {n : ℕ} (h₁ : 768 ≤ n) (h₂ : n < 848) : Goal n :=
  verify_sound ok768 h₁ h₂

private def rows848 : List ℕ := [131, 258, 775, 1410, 3, 258, 23, 386, 151, 2306, 413, 386, 259, 770, 279, 1410, 1035, 2, 387, 130, 5, 2, 133, 130, 11, 258, 13, 1154, 141, 258, 1415, 386, 267, 2, 3, 130, 131, 898, 395, 1154, 397, 2, 259, 130, 7, 514, 135, 386, 19, 258, 5, 2050, 133, 2, 29, 130, 17, 898, 145, 642, 5, 258, 133, 1154, 273, 1538, 1027, 386, 11, 2, 139, 130, 7, 770, 135, 1410, 3, 2, 13, 130]
private theorem ok848 : verify 848 rows848 = true := by decide +kernel
private theorem block848 {n : ℕ} (h₁ : 848 ≤ n) (h₂ : n < 928) : Goal n :=
  verify_sound ok848 h₁ h₂

private def rows928 : List ℕ := [141, 2, 395, 130, 259, 258, 269, 1410, 3, 2, 131, 130, 397, 3202, 3, 386, 131, 258, 23, 1154, 151, 1026, 259, 386, 13, 514, 3, 642, 131, 514, 5, 1410, 133, 2, 7, 130, 31, 514, 159, 642, 5, 258, 133, 1154, 287, 770, 535, 386, 7, 2, 135, 130, 525, 770, 11, 2050, 139, 2, 517, 130, 5, 514, 133, 386, 23, 258, 151, 1154, 3, 1026, 5, 386, 133, 2, 389, 130, 259, 514, 17, 1154]
private theorem ok928 : verify 928 rows928 = true := by decide +kernel
private theorem block928 {n : ℕ} (h₁ : 928 ≤ n) (h₂ : n < 1008) : Goal n :=
  verify_sound ok928 h₁ h₂

private def rows1008 : List ℕ := [145, 2, 19, 130, 147, 514, 3, 386, 131, 258, 275, 1410, 401, 2, 259, 130, 403, 898, 517, 2434, 387, 258, 13, 1154, 141, 770, 529, 386, 645, 514, 269, 642, 17, 770, 145, 1154, 3, 2, 7, 130, 135, 2, 3, 130, 131, 258, 263, 1410, 919, 258, 5, 386, 7, 1282, 3, 386, 131, 770, 261, 1154, 263, 1666, 11, 1410, 139, 514, 391, 2690, 29, 514, 157, 1410, 3, 1026, 13, 642, 23, 2, 151, 130]
private theorem ok1008 : verify 1008 rows1008 = true := by decide +kernel
private theorem block1008 {n : ℕ} (h₁ : 1008 ≤ n) (h₂ : n < 1088) : Goal n :=
  verify_sound ok1008 h₁ h₂

private def rows1088 : List ℕ := [259, 1026, 269, 1154, 279, 258, 387, 2050, 397, 2, 407, 130, 643, 770, 7, 1922, 3, 258, 131, 1154, 515, 898, 263, 386, 259, 514, 11, 1154, 139, 2, 5, 130, 133, 2178, 3, 642, 19, 258, 147, 1154, 395, 2, 259, 130, 275, 1282, 907, 642, 11, 258, 5, 1410, 3, 2, 17, 130, 7, 2, 135, 130, 5, 258, 31, 1154, 3, 258, 131, 386, 261, 2, 287, 130, 13, 898, 19, 1410, 147, 258, 387, 642]
private theorem ok1088 : verify 1088 rows1088 = true := by decide +kernel
private theorem block1088 {n : ℕ} (h₁ : 1088 ≤ n) (h₂ : n < 1168) : Goal n :=
  verify_sound ok1088 h₁ h₂

private def rows1168 : List ℕ := [5, 514, 3, 386, 7, 514, 135, 1410, 261, 2, 259, 130, 11, 898, 139, 642, 387, 258, 391, 3842, 267, 2, 531, 130, 29, 898, 3, 642, 131, 258, 5, 1410, 133, 2, 11, 130, 139, 2, 3, 130, 5, 258, 17, 2050, 145, 258, 7, 386, 135, 2, 273, 130, 387, 898, 23, 1154, 151, 258, 517, 642, 391, 2, 3, 130, 131, 514, 515, 1154, 407, 2, 259, 130, 651, 2, 519, 130, 17, 258, 11, 1154]
private theorem ok1168 : verify 1168 rows1168 = true := by decide +kernel
private theorem block1168 {n : ℕ} (h₁ : 1168 ≤ n) (h₂ : n < 1248) : Goal n :=
  verify_sound ok1168 h₁ h₂

private def rows1248 : List ℕ := [139, 258, 29, 386, 157, 898, 267, 386, 7, 514, 5, 1922, 3, 770, 131, 1154, 13, 2, 3, 130, 131, 514, 7, 1410, 135, 258, 31, 642, 19, 3970, 147, 386, 387, 898, 287, 1154, 275, 2, 517, 130, 5, 2, 133, 130, 525, 258, 515, 1154, 3, 2, 131, 130, 785, 898, 3, 386, 131, 258, 797, 1154, 647, 2, 259, 130, 671, 514, 659, 2690, 13, 258, 5, 2050, 3, 2, 131, 130, 269, 2, 261, 130]
private theorem ok1248 : verify 1248 rows1248 = true := by decide +kernel
private theorem block1248 {n : ℕ} (h₁ : 1248 ≤ n) (h₂ : n < 1328) : Goal n :=
  verify_sound ok1248 h₁ h₂

private def rows1328 : List ℕ := [259, 258, 397, 1410, 3, 258, 131, 386, 31, 514, 159, 386, 7, 770, 13, 1154, 141, 770, 17, 642, 5, 2, 3, 130, 19, 514, 7, 1410, 135, 2, 5, 130, 23, 898, 151, 386, 387, 258, 29, 1922, 157, 2, 525, 130, 37, 898, 3, 2690, 131, 258, 515, 1922, 293, 770, 7, 386, 135, 2, 3, 130, 5, 898, 19, 1154, 3, 258, 13, 642, 7, 514, 135, 386, 11, 1026, 139, 1154, 3, 2, 23, 130]
private theorem ok1328 : verify 1328 rows1328 = true := by decide +kernel
private theorem block1328 {n : ℕ} (h₁ : 1328 ≤ n) (h₂ : n < 1408) : Goal n :=
  verify_sound ok1328 h₁ h₂

private def rows1408 : List ℕ := [5, 1282, 133, 3714, 259, 258, 17, 1154, 145, 1538, 5, 386, 13, 2, 141, 130, 519, 770, 261, 1154, 269, 258, 643, 1154, 389, 514, 397, 386, 517, 1026, 651, 1410, 3, 2, 131, 130, 11, 1282, 139, 2434, 259, 258, 781, 1410, 267, 1666, 387, 386, 645, 2, 395, 130, 31, 770, 159, 1154, 3, 258, 131, 1922, 5, 2, 133, 130, 13, 1282, 141, 1154, 3, 258, 131, 642, 7, 2, 135, 130, 259, 514, 397, 3842]
private theorem ok1408 : verify 1408 rows1408 = true := by decide +kernel
private theorem block1408 {n : ℕ} (h₁ : 1408 ≤ n) (h₂ : n < 1488) : Goal n :=
  verify_sound ok1408 h₁ h₂

private def rows1488 : List ℕ := [263, 2, 387, 130, 515, 1282, 391, 386, 517, 258, 671, 4482, 3, 1026, 131, 386, 19, 2, 147, 130, 259, 514, 11, 1154, 3, 258, 131, 2050, 17, 2, 145, 130, 37, 898, 165, 1410, 273, 2, 387, 130, 293, 1282, 3, 386, 11, 258, 139, 1922, 775, 770, 5, 386, 29, 2, 157, 130, 23, 514, 151, 1154, 285, 2, 643, 130, 279, 514, 413, 386, 771, 258, 5, 1410, 133, 770, 1413, 386, 7, 1282, 3, 2434]
private theorem ok1488 : verify 1488 rows1488 = true := by decide +kernel
private theorem block1488 {n : ℕ} (h₁ : 1488 ≤ n) (h₂ : n < 1568) : Goal n :=
  verify_sound ok1488 h₁ h₂

private def rows1568 : List ℕ := [5, 514, 133, 2050, 3, 770, 131, 1154, 261, 2, 391, 130, 19, 770, 147, 2050, 933, 258, 387, 642, 5, 898, 133, 386, 7, 1282, 37, 1154, 165, 2, 1419, 130, 263, 2178, 293, 2690, 643, 258, 7, 1922, 135, 1666, 643, 386, 1035, 898, 263, 642, 517, 1538, 659, 5122, 391, 2, 549, 130, 773, 2, 3, 130, 131, 258, 647, 1154, 677, 258, 7, 386, 23, 2178, 151, 386, 387, 898, 11, 1410, 3, 2, 31, 130]
private theorem ok1568 : verify 1568 rows1568 = true := by decide +kernel
private theorem block1568 {n : ℕ} (h₁ : 1568 ≤ n) (h₂ : n < 1648) : Goal n :=
  verify_sound ok1568 h₁ h₂

private def rows1648 : List ℕ := [159, 2, 267, 130, 17, 258, 13, 1154, 141, 2, 5, 130, 133, 2, 269, 130, 11, 258, 139, 3842, 397, 258, 523, 386, 267, 514, 3, 386, 7, 514, 135, 1410, 529, 2, 23, 130, 41, 514, 169, 642, 5, 258, 7, 3842, 3, 1538, 19, 386, 147, 1794, 263, 642, 259, 770, 275, 1154, 391, 770, 13, 1922, 141, 2, 3, 130, 131, 770, 29, 2050, 3, 2, 131, 130, 17, 2, 145, 130, 259, 258, 645, 1154]
private theorem ok1648 : verify 1648 rows1648 = true := by decide +kernel
private theorem block1648 {n : ℕ} (h₁ : 1648 ≤ n) (h₂ : n < 1728) : Goal n :=
  verify_sound ok1648 h₁ h₂

private def rows1728 : List ℕ := [273, 2, 11, 130, 139, 1794, 3, 386, 131, 258, 5, 4482, 133, 1026, 37, 386, 165, 514, 261, 642, 5, 514, 133, 1154, 389, 1538, 17, 642, 145, 2, 523, 130, 7, 1026, 135, 1154, 3, 2, 41, 130, 5, 2, 133, 130, 29, 258, 157, 1410, 261, 2, 387, 130, 285, 898, 3, 386, 13, 258, 141, 1154, 519, 1026, 259, 386, 269, 514, 553, 642, 11, 514, 5, 1410, 3, 1026, 7, 642, 135, 514, 3, 642]
private theorem ok1728 : verify 1728 rows1728 = true := by decide +kernel
private theorem block1728 {n : ℕ} (h₁ : 1728 ≤ n) (h₂ : n < 1808) : Goal n :=
  verify_sound ok1728 h₁ h₂

private def rows1808 : List ℕ := [131, 1026, 13, 1410, 141, 770, 259, 642, 391, 2, 269, 130, 23, 770, 17, 1154, 3, 2, 131, 130, 279, 898, 273, 386, 31, 258, 159, 1154, 401, 1026, 5, 386, 11, 2, 3, 130, 7, 514, 19, 3842, 147, 258, 259, 2050, 43, 514, 3, 386, 17, 1026, 145, 1922, 3, 2, 131, 130, 273, 1794, 427, 2434, 5, 258, 133, 1154, 519, 770, 387, 386, 261, 2, 651, 130, 555, 770, 389, 1154, 529, 2, 7, 130]
private theorem ok1808 : verify 1808 rows1808 = true := by decide +kernel
private theorem block1808 {n : ℕ} (h₁ : 1808 ≤ n) (h₂ : n < 1888) : Goal n :=
  verify_sound ok1808 h₁ h₂

private def rows1888 : List ℕ := [135, 514, 683, 386, 643, 258, 31, 1922, 3, 2, 5, 130, 7, 1282, 135, 2690, 259, 258, 11, 3842, 139, 2, 387, 130, 23, 514, 151, 642, 771, 258, 5, 1410, 133, 1026, 19, 386, 17, 514, 3, 2434, 131, 1794, 41, 1154, 3, 770, 131, 642, 403, 2, 297, 130, 13, 770, 7, 3842, 3, 2, 29, 130, 5, 898, 133, 386, 259, 258, 285, 1922, 261, 2, 387, 130, 19, 898, 3, 2946, 37, 258, 13, 1154]
private theorem ok1888 : verify 1888 rows1888 = true := by decide +kernel
private theorem block1888 {n : ℕ} (h₁ : 1888 ≤ n) (h₂ : n < 1968) : Goal n :=
  verify_sound ok1888 h₁ h₂

private def rows1968 : List ℕ := [141, 2, 7, 130, 11, 514, 139, 642, 387, 258, 263, 1410, 3, 3330, 131, 386, 7, 2, 3, 130, 5, 1026, 133, 1154, 263, 258, 11, 642, 139, 2, 391, 130, 387, 770, 267, 1154, 653, 258, 903, 642, 5, 898, 133, 386, 519, 514, 515, 1154, 261, 1026, 643, 2690, 805, 2, 3, 130, 43, 514, 171, 3842, 779, 2, 259, 130, 299, 898, 3, 386, 19, 258, 147, 1410, 775, 2, 259, 130, 13, 2, 141, 130]
private theorem ok1968 : verify 1968 rows1968 = true := by decide +kernel
private theorem block1968 {n : ℕ} (h₁ : 1968 ≤ n) (h₂ : n < 2048) : Goal n :=
  verify_sound ok1968 h₁ h₂

private def rows2048 : List ℕ := [5, 258, 23, 1154, 3, 258, 7, 386, 135, 514, 279, 386, 259, 898, 29, 1154, 157, 2, 387, 130, 391, 2, 285, 130, 525, 258, 19, 1154, 3, 258, 131, 386, 31, 2, 159, 130, 259, 770, 645, 5122, 287, 258, 387, 1154, 647, 514, 415, 386, 1291, 514, 5, 1410, 133, 2, 531, 130, 11, 2, 3, 130, 5, 258, 133, 1410, 267, 258, 259, 386, 261, 1794, 395, 386, 29, 770, 13, 1410, 141, 2, 11, 130]
private theorem ok2048 : verify 2048 rows2048 = true := by decide +kernel
private theorem block2048 {n : ℕ} (h₁ : 2048 ≤ n) (h₂ : n < 2128) : Goal n :=
  verify_sound ok2048 h₁ h₂

private def rows2128 : List ℕ := [139, 2, 3, 130, 131, 258, 267, 1154, 397, 258, 259, 386, 395, 2, 651, 130, 387, 898, 645, 1154, 541, 258, 19, 1154, 7, 514, 135, 386, 1027, 514, 5, 2050, 3, 770, 17, 642, 145, 898, 261, 642, 5, 514, 11, 1154, 139, 1538, 13, 1154, 41, 2, 169, 130, 7, 770, 135, 1410, 3, 2, 37, 130, 165, 2, 425, 130, 11, 258, 7, 1410, 135, 2, 5, 130, 133, 3202, 3, 386, 31, 258, 159, 1154]
private theorem ok2128 : verify 2128 rows2128 = true := by decide +kernel
private theorem block2128 {n : ℕ} (h₁ : 2128 ≤ n) (h₂ : n < 2208) : Goal n :=
  verify_sound ok2128 h₁ h₂

private def rows2208 : List ℕ := [391, 2, 259, 130, 47, 514, 175, 642, 387, 258, 5, 1410, 3, 2, 7, 130, 135, 514, 261, 642, 259, 258, 17, 1154, 3, 770, 23, 386, 151, 2, 273, 130, 259, 770, 279, 2050, 401, 258, 387, 642, 5, 2, 133, 130, 13, 770, 141, 1410, 3, 258, 131, 642, 37, 2, 165, 130, 259, 514, 31, 1922, 159, 258, 387, 2050, 663, 898, 3, 386, 131, 514, 775, 1410, 415, 1538, 43, 1154, 171, 898, 3, 642]
private theorem ok2208 : verify 2208 rows2208 = true := by decide +kernel
private theorem block2208 {n : ℕ} (h₁ : 2208 ≤ n) (h₂ : n < 2288) : Goal n :=
  verify_sound ok2208 h₁ h₂

private def rows2288 : List ℕ := [5, 514, 133, 1154, 1071, 770, 29, 1154, 157, 2306, 677, 642, 387, 898, 285, 1154, 671, 2, 1415, 130, 5, 2, 3, 130, 131, 258, 515, 1154, 261, 258, 5, 386, 7, 1282, 3, 386, 11, 898, 23, 1154, 151, 2, 13, 130, 17, 514, 145, 2434, 387, 258, 5, 1410, 133, 1026, 771, 386, 397, 2, 261, 130, 519, 1794, 515, 1410, 389, 258, 535, 1154, 13, 514, 141, 386, 529, 770, 7, 1410, 3, 2, 17, 130]
private theorem ok2288 : verify 2288 rows2288 = true := by decide +kernel
private theorem block2288 {n : ℕ} (h₁ : 2288 ≤ n) (h₂ : n < 2368) : Goal n :=
  verify_sound ok2288 h₁ h₂

private def rows2368 : List ℕ := [145, 898, 263, 2434, 23, 258, 151, 1410, 391, 2, 387, 130, 279, 2178, 791, 642, 525, 258, 407, 3842, 785, 2, 519, 130, 515, 514, 3, 2434, 131, 258, 5, 2050, 133, 770, 259, 386, 657, 2, 261, 130, 387, 898, 29, 1154, 157, 258, 1157, 642, 19, 514, 147, 386, 771, 770, 41, 1922, 169, 1026, 517, 642, 791, 2, 3, 130, 7, 514, 135, 1154, 3, 2, 5, 130, 133, 898, 1031, 386, 259, 258, 7, 1922]
private theorem ok2368 : verify 2368 rows2368 = true := by decide +kernel
private theorem block2368 {n : ℕ} (h₁ : 2368 ≤ n) (h₂ : n < 2448) : Goal n :=
  verify_sound ok2368 h₁ h₂

private def rows2448 : List ℕ := [135, 2, 387, 130, 31, 898, 159, 2434, 11, 258, 5, 1410, 133, 2, 901, 130, 23, 2, 3, 130, 131, 258, 395, 1154, 3, 258, 7, 386, 135, 2, 407, 130, 259, 1538, 37, 1154, 3, 258, 13, 642, 141, 514, 3, 386, 19, 514, 47, 1154, 175, 1666, 5, 642, 11, 2, 139, 130, 41, 514, 169, 5122, 267, 258, 23, 1154, 13, 898, 141, 386, 7, 770, 5, 1410, 3, 2, 11, 130, 139, 898, 261, 2434]
private theorem ok2448 : verify 2448 rows2448 = true := by decide +kernel
private theorem block2448 {n : ℕ} (h₁ : 2448 ≤ n) (h₂ : n < 2528) : Goal n :=
  verify_sound ok2448 h₁ h₂

private def rows2528 : List ℕ := [259, 258, 267, 1410, 389, 770, 387, 386, 17, 1794, 145, 642, 43, 898, 171, 1154, 273, 1026, 517, 1922, 5, 514, 133, 3074, 1027, 1282, 427, 1154, 261, 2, 643, 130, 651, 2, 3, 130, 13, 258, 11, 1154, 139, 2, 17, 130, 7, 1282, 3, 386, 31, 258, 159, 2050, 3, 2, 131, 130, 29, 2, 157, 130, 259, 258, 13, 1410, 3, 258, 131, 386, 811, 2, 269, 130, 259, 1026, 23, 1410, 151, 2, 19, 130]
private theorem ok2528 : verify 2528 rows2528 = true := by decide +kernel
private theorem block2528 {n : ℕ} (h₁ : 2528 ≤ n) (h₂ : n < 2608) : Goal n :=
  verify_sound ok2528 h₁ h₂

private def rows2608 : List ℕ := [5, 2, 133, 130, 541, 258, 7, 1410, 135, 2, 5, 130, 133, 898, 263, 386, 1157, 258, 43, 1154, 171, 3330, 37, 386, 11, 514, 3, 642, 131, 514, 293, 2050, 267, 2, 259, 130, 19, 2, 3, 130, 131, 258, 1041, 2050, 3, 258, 11, 386, 7, 2, 135, 130, 259, 770, 267, 1154, 3, 258, 131, 1154, 395, 514, 391, 386, 17, 514, 145, 1154, 1169, 1026, 387, 642, 273, 898, 523, 642, 7, 514, 135, 1154]
private theorem ok2608 : verify 2608 rows2608 = true := by decide +kernel
private theorem block2608 {n : ℕ} (h₁ : 2608 ≤ n) (h₂ : n < 2688) : Goal n :=
  verify_sound ok2608 h₁ h₂

private def rows2688 : List ℕ := [779, 1026, 643, 1154, 263, 1282, 647, 642, 907, 770, 391, 1922, 529, 770, 643, 1154, 37, 898, 165, 2690, 5, 898, 133, 1154, 293, 770, 1027, 1154, 261, 2178, 421, 2946, 771, 898, 389, 1154, 3, 2, 7, 130, 135, 1282, 1299, 4226, 259, 258, 263, 1410, 3, 2, 5, 130, 133, 1282, 677, 2690, 259, 258, 13, 1154, 141, 2, 41, 130, 169, 514, 269, 2434, 1291, 258, 297, 1410, 3, 1538, 31, 386, 11, 2, 139, 130]
private theorem ok2688 : verify 2688 rows2688 = true := by decide +kernel
private theorem block2688 {n : ℕ} (h₁ : 2688 ≤ n) (h₂ : n < 2768) : Goal n :=
  verify_sound ok2688 h₁ h₂

private def rows2768 : List ℕ := [259, 1282, 287, 1410, 267, 258, 17, 642, 47, 514, 175, 386, 771, 770, 7, 4482, 135, 1538, 1419, 642, 5, 898, 3, 3714, 131, 514, 773, 1410, 261, 1666, 259, 1410, 671, 2, 389, 130, 387, 770, 809, 1922, 1287, 258, 7, 1410, 53, 898, 3, 386, 29, 1026, 5, 1922, 133, 2, 259, 130, 285, 1794, 3, 2434, 131, 258, 11, 1154, 139, 1538, 19, 386, 147, 2178, 267, 642, 387, 2178, 17, 1154, 3, 1026, 131, 1922]
private theorem ok2768 : verify 2768 rows2768 = true := by decide +kernel
private theorem block2768 {n : ℕ} (h₁ : 2768 ≤ n) (h₂ : n < 2848) : Goal n :=
  verify_sound ok2768 h₁ h₂

private def rows2848 : List ℕ := [5, 2, 133, 130, 259, 1794, 515, 1154, 261, 2, 5, 130, 133, 2, 3, 130, 131, 258, 7, 5122, 135, 2, 47, 130, 19, 1282, 147, 386, 387, 258, 303, 1410, 275, 2, 643, 130, 43, 514, 171, 642, 5, 258, 133, 1410, 299, 2818, 519, 386, 11, 2, 139, 130, 531, 1026, 13, 1410, 3, 2, 131, 130, 687, 2, 269, 130, 259, 258, 41, 2050, 3, 258, 131, 386, 1155, 2, 297, 130, 23, 514, 37, 1154]
private theorem ok2848 : verify 2848 rows2848 = true := by decide +kernel
private theorem block2848 {n : ℕ} (h₁ : 2848 ≤ n) (h₂ : n < 2928) : Goal n :=
  verify_sound ok2848 h₁ h₂

private def rows2928 : List ℕ := [165, 258, 387, 2050, 29, 514, 3, 386, 7, 514, 5, 4482, 133, 1026, 259, 642, 17, 2, 145, 130, 387, 514, 7, 5506, 3, 258, 13, 1154, 141, 1794, 263, 386, 259, 770, 11, 1154, 139, 2, 387, 130, 5, 2, 133, 130, 529, 258, 647, 1154, 3, 2, 131, 130, 13, 2, 141, 130, 11, 258, 19, 1154, 147, 2, 29, 130, 157, 514, 3, 386, 41, 258, 5, 2050, 133, 2, 259, 130, 297, 514, 261, 642]
private theorem ok2928 : verify 2928 rows2928 = true := by decide +kernel
private theorem block2928 {n : ℕ} (h₁ : 2928 ≤ n) (h₂ : n < 3008) : Goal n :=
  verify_sound ok2928 h₁ h₂

private def rows3008 : List ℕ := [5, 258, 31, 1154, 159, 2818, 531, 386, 23, 514, 151, 642, 7, 770, 135, 1410, 279, 2, 517, 130, 263, 514, 3, 4098, 13, 258, 7, 1410, 135, 770, 5, 386, 133, 898, 3, 2690, 131, 770, 17, 5122, 145, 2, 11, 130, 139, 514, 273, 2690, 43, 258, 171, 1410, 3, 1026, 131, 386, 299, 2, 3, 130, 5, 1026, 133, 1154, 647, 258, 37, 1154, 7, 514, 135, 386, 17, 770, 145, 1154, 263, 1538, 771, 642]
private theorem ok3008 : verify 3008 rows3008 = true := by decide +kernel
private theorem block3008 {n : ℕ} (h₁ : 3008 ≤ n) (h₂ : n < 3088) : Goal n :=
  verify_sound ok3008 h₁ h₂

private def rows3088 : List ℕ := [5, 2, 133, 130, 1171, 514, 11, 1154, 3, 258, 5, 1410, 19, 2, 3, 130, 7, 770, 29, 1154, 157, 2, 13, 130, 141, 898, 285, 386, 11, 258, 139, 1410, 3, 2, 131, 130, 267, 1282, 517, 642, 259, 258, 53, 1154, 181, 1666, 31, 386, 13, 2, 141, 130, 643, 1538, 43, 1410, 171, 2, 7, 130, 135, 514, 3, 386, 47, 258, 23, 1154, 3, 770, 5, 386, 133, 2, 279, 130, 29, 514, 157, 3842]
private theorem ok3088 : verify 3088 rows3088 = true := by decide +kernel
private theorem block3088 {n : ℕ} (h₁ : 3088 ≤ n) (h₂ : n < 3168) : Goal n :=
  verify_sound ok3088 h₁ h₂

private def rows3168 : List ℕ := [407, 2, 387, 130, 285, 514, 519, 386, 19, 258, 147, 1410, 559, 1026, 535, 386, 275, 898, 3, 5634, 131, 514, 403, 5122, 3, 770, 131, 1154, 31, 2, 159, 130, 23, 770, 7, 1410, 135, 2, 387, 130, 5, 898, 3, 386, 131, 258, 407, 1154, 261, 2, 5, 130, 133, 2, 389, 130, 387, 258, 11, 1154, 139, 2, 7, 130, 135, 514, 267, 386, 53, 258, 5, 1922, 133, 2, 41, 130, 7, 2, 135, 130]
private theorem ok3168 : verify 3168 rows3168 = true := by decide +kernel
private theorem block3168 {n : ℕ} (h₁ : 3168 ≤ n) (h₂ : n < 3248) : Goal n :=
  verify_sound ok3168 h₁ h₂

private def rows3248 : List ℕ := [643, 258, 17, 1154, 145, 258, 523, 386, 425, 2, 273, 130, 927, 770, 1155, 1410, 3, 258, 13, 642, 5, 514, 133, 386, 7, 514, 135, 1154, 3, 2, 131, 130, 29, 898, 3, 642, 17, 258, 145, 1922, 285, 1666, 19, 386, 147, 898, 3, 642, 37, 770, 5, 1410, 133, 770, 259, 1154, 293, 514, 261, 2690, 5, 898, 133, 1154, 3, 770, 131, 642, 261, 2, 531, 130, 31, 898, 159, 1154, 549, 258, 387, 1154]
private theorem ok3248 : verify 3248 rows3248 = true := by decide +kernel
private theorem block3248 {n : ℕ} (h₁ : 3248 ≤ n) (h₂ : n < 3328) : Goal n :=
  verify_sound ok3248 h₁ h₂

private def rows3328 : List ℕ := [287, 2, 3, 130, 131, 770, 415, 1154, 517, 2, 259, 130, 47, 2, 175, 130, 13, 258, 141, 1154, 303, 258, 643, 386, 17, 1282, 3, 386, 7, 514, 135, 1410, 273, 3330, 259, 1154, 263, 514, 401, 642, 5, 514, 133, 1410, 3, 770, 131, 642, 261, 1794, 687, 642, 11, 898, 31, 1154, 159, 770, 17, 2690, 5, 2, 3, 130, 131, 770, 273, 1410, 261, 2, 259, 130, 43, 2, 171, 130, 19, 258, 41, 1922]
private theorem ok3328 : verify 3328 rows3328 = true := by decide +kernel
private theorem block3328 {n : ℕ} (h₁ : 3328 ≤ n) (h₂ : n < 3408) : Goal n :=
  verify_sound ok3328 h₁ h₂

private def rows3408 : List ℕ := [169, 258, 543, 386, 7, 1794, 135, 386, 517, 514, 5, 2050, 133, 2, 13, 130, 11, 514, 139, 642, 555, 258, 23, 1410, 151, 1538, 47, 386, 175, 1794, 279, 642, 7, 1282, 19, 1154, 147, 2, 11, 130, 139, 2, 275, 130, 523, 258, 267, 1922, 3, 258, 5, 386, 133, 898, 3, 386, 131, 898, 261, 1922, 519, 2, 259, 130, 389, 514, 523, 3074, 23, 258, 151, 1922, 659, 1026, 901, 386, 59, 2, 187, 130]
private theorem ok3408 : verify 3408 rows3408 = true := by decide +kernel
private theorem block3408 {n : ℕ} (h₁ : 3408 ≤ n) (h₂ : n < 3488) : Goal n :=
  verify_sound ok3408 h₁ h₂

private def rows3488 : List ℕ := [907, 2306, 11, 1410, 3, 258, 131, 1154, 7, 2, 135, 130, 13, 770, 141, 1154, 263, 258, 31, 642, 5, 2, 133, 130, 571, 514, 287, 1922, 3, 258, 131, 2050, 415, 2, 389, 130, 7, 514, 13, 1154, 141, 258, 387, 2050, 263, 898, 269, 386, 517, 514, 391, 5122, 397, 770, 1027, 1410, 515, 1282, 3, 642, 5, 514, 133, 1154, 519, 770, 53, 1154, 181, 2, 1327, 130, 387, 898, 309, 3842, 3, 258, 7, 1922]
private theorem ok3488 : verify 3488 rows3488 = true := by decide +kernel
private theorem block3488 {n : ℕ} (h₁ : 3488 ≤ n) (h₂ : n < 3568) : Goal n :=
  verify_sound ok3488 h₁ h₂

private def rows3568 : List ℕ := [135, 2, 927, 130, 43, 898, 171, 1154, 517, 2, 387, 130, 299, 2, 3, 130, 131, 258, 427, 3842, 903, 258, 17, 386, 37, 1282, 165, 386, 387, 514, 5, 1410, 133, 1026, 59, 1154, 13, 2, 3, 130, 131, 514, 315, 2050, 269, 258, 23, 642, 151, 2178, 397, 386, 387, 898, 279, 1410, 1293, 2, 517, 130, 407, 1794, 571, 4098, 19, 258, 147, 1922, 645, 770, 5, 386, 133, 898, 3, 642, 11, 898, 139, 5250]
private theorem ok3568 : verify 3568 rows3568 = true := by decide +kernel
private theorem block3568 {n : ℕ} (h₁ : 3568 ≤ n) (h₂ : n < 3648) : Goal n :=
  verify_sound ok3568 h₁ h₂

private def rows3648 : List ℕ := [805, 2, 7, 130, 41, 514, 3, 2690, 13, 258, 141, 1922, 297, 770, 259, 386, 7, 2, 135, 130, 5, 898, 19, 2050, 3, 258, 131, 1154, 261, 514, 275, 386, 259, 770, 13, 1154, 141, 1026, 29, 642, 157, 898, 3, 2434, 131, 514, 285, 2050, 3, 2, 5, 130, 133, 1282, 647, 642, 259, 258, 261, 1922, 659, 1666, 11, 386, 139, 898, 3, 2690, 47, 1794, 5, 2050, 133, 770, 259, 1410, 61, 2, 189, 130]
private theorem ok3648 : verify 3648 rows3648 = true := by decide +kernel
private theorem block3648 {n : ℕ} (h₁ : 3648 ≤ n) (h₂ : n < 3728) : Goal n :=
  verify_sound ok3648 h₁ h₂

private def rows3728 : List ℕ := [387, 898, 431, 1154, 317, 258, 643, 642, 645, 2, 445, 130, 37, 3202, 165, 2050, 559, 2, 19, 130, 147, 2, 3, 130, 23, 258, 151, 1154, 645, 2, 5, 130, 133, 2, 701, 130, 387, 258, 53, 5122, 181, 258, 771, 386, 389, 514, 309, 386, 1027, 514, 515, 1410, 3, 2, 131, 130, 19, 514, 147, 642, 5, 258, 7, 5122, 135, 770, 17, 386, 145, 2306, 263, 642, 1829, 770, 29, 1154, 157, 2, 771, 130]
private theorem ok3728 : verify 3728 rows3728 = true := by decide +kernel
private theorem block3728 {n : ℕ} (h₁ : 3728 ≤ n) (h₂ : n < 3808) : Goal n :=
  verify_sound ok3728 h₁ h₂

private def rows3808 : List ℕ := [5, 514, 133, 3714, 13, 258, 37, 1922, 165, 2, 519, 130, 11, 898, 139, 3074, 1157, 258, 397, 3842, 267, 2, 43, 130, 7, 514, 3, 2434, 131, 258, 299, 4482, 3, 1026, 11, 386, 23, 514, 151, 2434, 5, 1282, 133, 1154, 3, 1666, 131, 642, 261, 514, 407, 2434, 259, 770, 17, 1154, 145, 2, 387, 130, 5, 2, 3, 130, 53, 258, 181, 3842, 3, 258, 131, 386, 309, 898, 389, 386, 259, 770, 11, 1154]
private theorem ok3808 : verify 3808 rows3808 = true := by decide +kernel
private theorem block3808 {n : ℕ} (h₁ : 3808 ≤ n) (h₂ : n < 3888) : Goal n :=
  verify_sound ok3808 h₁ h₂

private def rows3888 : List ℕ := [139, 3330, 387, 1410, 1037, 514, 3, 2690, 17, 514, 145, 1410, 395, 2, 7, 130, 47, 2, 3, 130, 131, 258, 263, 1154, 3, 258, 131, 386, 391, 4610, 431, 386, 259, 770, 515, 1154, 3, 770, 131, 2434, 821, 514, 519, 2434, 259, 514, 515, 1154, 949, 1538, 5, 642, 31, 1282, 159, 642, 7, 1026, 135, 3842, 287, 2, 643, 130, 11, 1282, 139, 2434, 59, 258, 187, 1410, 3, 2, 37, 130, 17, 898, 3, 2690]
private theorem ok3888 : verify 3888 rows3888 = true := by decide +kernel
private theorem block3888 {n : ℕ} (h₁ : 3888 ≤ n) (h₂ : n < 3968) : Goal n :=
  verify_sound ok3888 h₁ h₂

private def rows3968 : List ℕ := [131, 258, 293, 1154, 273, 3458, 259, 386, 29, 2, 157, 130, 41, 1026, 23, 1410, 3, 258, 7, 642, 5, 2, 133, 130, 259, 1282, 13, 1922, 141, 2, 387, 130, 7, 2, 135, 130, 541, 258, 1411, 1154, 263, 2, 535, 130, 19, 898, 147, 386, 517, 258, 681, 1410, 275, 5890, 525, 386, 647, 2, 403, 130, 519, 514, 899, 2050, 653, 258, 29, 642, 37, 2, 165, 130, 11, 898, 7, 1922, 135, 258, 13, 642]
private theorem ok3968 : verify 3968 rows3968 = true := by decide +kernel
private theorem block3968 {n : ℕ} (h₁ : 3968 ≤ n) (h₂ : n < 4048) : Goal n :=
  verify_sound ok3968 h₁ h₂

private def rows4048 : List ℕ := [5, 4994, 133, 386, 901, 514, 269, 1154, 261, 2, 5, 130, 133, 2, 389, 130, 31, 258, 17, 1154, 145, 258, 519, 386, 13, 898, 141, 386, 517, 1026, 415, 2050, 269, 2, 1181, 130, 653, 514, 3, 2434, 131, 258, 61, 2050, 189, 770, 259, 386, 645, 2178, 317, 642, 17, 898, 145, 1154, 3, 1026, 11, 1154, 5, 2, 133, 130, 7, 770, 135, 1154, 261, 258, 5, 642, 23, 898, 3, 386, 13, 898, 141, 3842]
private theorem ok4048 : verify 4048 rows4048 = true := by decide +kernel
private theorem block4048 {n : ℕ} (h₁ : 4048 ≤ n) (h₂ : n < 4128) : Goal n :=
  verify_sound ok4048 h₁ h₂

private def rows4128 : List ℕ := [279, 2, 259, 130, 269, 1282, 407, 2690, 387, 258, 5, 1922, 133, 2, 643, 130, 41, 898, 3, 642, 5, 258, 133, 1410, 297, 1538, 7, 386, 135, 514, 425, 2690, 387, 1026, 263, 1154, 773, 2, 23, 130, 151, 2, 907, 130, 11, 258, 43, 2050, 171, 2, 771, 130, 267, 2, 299, 130, 37, 258, 47, 1154, 175, 258, 53, 386, 59, 514, 187, 386, 7, 514, 5, 1922, 3, 2, 131, 130, 263, 514, 261, 642]
private theorem ok4128 : verify 4128 rows4128 = true := by decide +kernel
private theorem block4128 {n : ℕ} (h₁ : 4128 ≤ n) (h₂ : n < 4208) : Goal n :=
  verify_sound ok4128 h₁ h₂

private def rows4208 : List ℕ := [259, 258, 7, 1410, 135, 1538, 387, 386, 11, 1794, 139, 642, 571, 770, 677, 2050, 267, 2, 41, 130, 169, 2, 3, 130, 131, 258, 297, 1154, 645, 258, 259, 386, 19, 898, 147, 386, 387, 898, 821, 1154, 275, 1026, 31, 2050, 7, 514, 135, 2434, 771, 514, 287, 5122, 263, 2, 901, 130, 415, 2, 391, 130, 5, 258, 17, 1154, 3, 258, 131, 386, 261, 2, 273, 130, 259, 770, 11, 1154, 3, 2, 131, 130]
private theorem ok4208 : verify 4208 rows4208 = true := by decide +kernel
private theorem block4208 {n : ℕ} (h₁ : 4208 ≤ n) (h₂ : n < 4288) : Goal n :=
  verify_sound ok4208 h₁ h₂

private def rows4288 : List ℕ := [5, 2, 3, 130, 131, 258, 7, 1410, 135, 258, 5, 386, 133, 1282, 3, 386, 131, 514, 13, 1154, 141, 2, 59, 130, 31, 514, 159, 642, 19, 258, 5, 1410, 3, 770, 7, 386, 29, 2, 157, 130, 259, 898, 263, 1154, 285, 258, 61, 1154, 7, 514, 135, 386, 543, 770, 317, 4482, 3, 770, 43, 642, 171, 898, 391, 2434, 259, 514, 19, 1410, 3, 1026, 131, 2434, 427, 2, 3, 130, 131, 770, 827, 1154]
private theorem ok4288 : verify 4288 rows4288 = true := by decide +kernel
private theorem block4288 {n : ℕ} (h₁ : 4288 ≤ n) (h₂ : n < 4368) : Goal n :=
  verify_sound ok4288 h₁ h₂

private def rows4368 : List ℕ := [403, 258, 11, 1154, 17, 898, 145, 386, 387, 1538, 267, 1410, 3, 770, 29, 1154, 13, 1282, 141, 2434, 5, 514, 41, 1154, 169, 5762, 387, 1154, 23, 4994, 151, 642, 529, 1282, 53, 1922, 181, 1026, 1291, 1922, 5, 2, 133, 130, 525, 1282, 11, 1154, 3, 2, 5, 130, 7, 2178, 135, 386, 259, 258, 261, 5122, 263, 2, 19, 130, 43, 1282, 171, 2690, 517, 258, 5, 1410, 133, 1026, 23, 386, 151, 2, 3, 130]
private theorem ok4368 : verify 4368 rows4368 = true := by decide +kernel
private theorem block4368 {n : ℕ} (h₁ : 4368 ≤ n) (h₂ : n < 4448) : Goal n :=
  verify_sound ok4368 h₁ h₂

private def rows4448 : List ℕ := [131, 1282, 279, 2050, 3, 258, 131, 642, 61, 514, 189, 386, 259, 1538, 1053, 1410, 3, 770, 131, 642, 659, 1794, 3, 5378, 41, 514, 17, 2050, 145, 2, 259, 130, 297, 2, 3, 130, 131, 258, 425, 3842, 401, 2, 7, 130, 67, 898, 195, 386, 387, 258, 263, 1922, 3, 770, 11, 386, 7, 2, 135, 130, 259, 514, 267, 3842, 263, 258, 13, 642, 141, 514, 391, 386, 579, 3202, 269, 1154, 1157, 1026, 771, 642]
private theorem ok4448 : verify 4448 rows4448 = true := by decide +kernel
private theorem block4448 {n : ℕ} (h₁ : 4448 ≤ n) (h₂ : n < 4528) : Goal n :=
  verify_sound ok4448 h₁ h₂

private def rows4528 : List ℕ := [397, 2306, 523, 2434, 7, 514, 23, 1154, 3, 2, 5, 130, 13, 2, 141, 130, 19, 258, 147, 1922, 269, 2, 387, 130, 275, 898, 397, 386, 29, 258, 5, 2050, 133, 770, 47, 386, 175, 2, 261, 130, 525, 514, 303, 1410, 3, 258, 7, 642, 17, 2, 145, 130, 23, 3202, 19, 1154, 147, 258, 387, 642, 279, 2, 275, 130, 13, 514, 141, 1154, 3, 2, 5, 130, 133, 898, 519, 386, 43, 258, 171, 3842]
private theorem ok4528 : verify 4528 rows4528 = true := by decide +kernel
private theorem block4528 {n : ℕ} (h₁ : 4528 ≤ n) (h₂ : n < 4608) : Goal n :=
  verify_sound ok4528 h₁ h₂

private def rows4608 : List ℕ := [535, 2818, 17, 386, 11, 898, 139, 642, 7, 514, 135, 4482, 267, 2, 31, 130, 159, 2, 395, 130, 771, 258, 7, 1410, 3, 258, 11, 386, 41, 1794, 169, 386, 259, 898, 267, 1154, 297, 770, 387, 1154, 5, 514, 3, 3714, 131, 514, 647, 1154, 261, 1026, 259, 642, 515, 898, 3, 642, 59, 1282, 187, 1922, 647, 2, 13, 130, 141, 1282, 681, 2434, 387, 258, 269, 4482, 3, 2, 131, 130, 31, 2, 159, 130]
private theorem ok4608 : verify 4608 rows4608 = true := by decide +kernel
private theorem block4608 {n : ℕ} (h₁ : 4608 ≤ n) (h₂ : n < 4688) : Goal n :=
  verify_sound ok4608 h₁ h₂

private def rows4688 : List ℕ := [5, 258, 43, 1410, 171, 258, 387, 386, 261, 2, 299, 130, 643, 1026, 37, 1154, 3, 2, 131, 130, 5, 514, 133, 386, 17, 258, 7, 1922, 3, 2, 131, 130, 53, 1282, 181, 642, 259, 258, 401, 1154, 309, 1666, 29, 386, 157, 514, 437, 642, 517, 770, 5, 4482, 3, 770, 7, 642, 11, 2, 139, 130, 259, 898, 47, 1410, 3, 258, 131, 642, 391, 2, 303, 130, 67, 770, 195, 2050, 431, 2, 11, 130]
private theorem ok4688 : verify 4688 rows4688 = true := by decide +kernel
private theorem block4688 {n : ℕ} (h₁ : 4688 ≤ n) (h₂ : n < 4768) : Goal n :=
  verify_sound ok4688 h₁ h₂

private def rows4768 : List ℕ := [5, 2, 133, 130, 19, 258, 13, 1154, 141, 258, 559, 386, 17, 2, 145, 130, 7, 514, 135, 1154, 273, 2, 643, 130, 263, 514, 3, 386, 131, 258, 391, 5122, 531, 2, 259, 130, 651, 1282, 3, 642, 131, 258, 659, 1154, 519, 770, 17, 386, 145, 514, 657, 642, 387, 770, 61, 1154, 3, 2, 131, 130, 401, 514, 3, 2434, 11, 258, 139, 1410, 445, 2, 5, 130, 7, 1282, 3, 2690, 47, 258, 29, 3842]
private theorem ok4768 : verify 4768 rows4768 = true := by decide +kernel
private theorem block4768 {n : ℕ} (h₁ : 4768 ≤ n) (h₂ : n < 4848) : Goal n :=
  verify_sound ok4768 h₁ h₂

private def rows4848 : List ℕ := [157, 2, 37, 130, 13, 514, 141, 2434, 23, 258, 5, 1410, 3, 1026, 43, 386, 171, 514, 3, 2946, 131, 1026, 31, 1154, 159, 1538, 259, 642, 11, 2, 139, 130, 387, 770, 687, 3842, 3, 2, 19, 130, 5, 898, 133, 386, 259, 258, 67, 1154, 195, 2, 387, 130, 59, 898, 187, 2690, 523, 258, 805, 1154, 315, 2818, 7, 386, 135, 514, 3, 642, 131, 1026, 5, 1410, 133, 2, 259, 130, 391, 514, 261, 2434]
private theorem ok4848 : verify 4848 rows4848 = true := by decide +kernel
private theorem block4848 {n : ℕ} (h₁ : 4848 ≤ n) (h₂ : n < 4928) : Goal n :=
  verify_sound ok4848 h₁ h₂

private def rows4928 : List ℕ := [387, 258, 13, 1154, 141, 770, 927, 386, 1047, 2, 269, 130, 771, 770, 11, 1154, 139, 258, 517, 2434, 647, 2, 267, 130, 643, 770, 1283, 1154, 395, 2, 5, 130, 133, 898, 1175, 386, 955, 258, 7, 3842, 135, 1666, 523, 386, 389, 1282, 3, 642, 131, 514, 899, 1410, 391, 5762, 13, 1154, 17, 514, 145, 642, 5, 1666, 133, 1154, 3, 770, 131, 642, 261, 1794, 401, 2946, 19, 898, 147, 1154, 3, 770, 131, 1922]
private theorem ok4928 : verify 4928 rows4928 = true := by decide +kernel
private theorem block4928 {n : ℕ} (h₁ : 4928 ≤ n) (h₂ : n < 5008) : Goal n :=
  verify_sound ok4928 h₁ h₂

private def rows5008 : List ℕ := [275, 2, 3, 130, 131, 770, 403, 3842, 517, 258, 259, 1922, 29, 898, 157, 386, 387, 1538, 645, 1154, 285, 1026, 11, 1410, 47, 1794, 175, 2434, 7, 514, 135, 1410, 303, 3330, 643, 1154, 71, 2, 199, 130, 5, 2178, 133, 1410, 327, 258, 1027, 1154, 31, 1794, 159, 386, 13, 1282, 141, 1154, 287, 2, 61, 130, 5, 2178, 133, 3074, 37, 258, 11, 1410, 139, 3586, 1823, 386, 293, 2, 3, 130, 131, 1666, 421, 1922]
private theorem ok5008 : verify 5008 rows5008 = true := by decide +kernel
private theorem block5008 {n : ℕ} (h₁ : 5008 ≤ n) (h₂ : n < 5088) : Goal n :=
  verify_sound ok5008 h₁ h₂

private def rows5088 : List ℕ := [395, 2, 259, 130, 7, 514, 3, 386, 11, 258, 5, 2050, 3, 2, 131, 130, 267, 2, 261, 130, 5, 258, 133, 1410, 389, 258, 19, 386, 147, 2, 1547, 130, 519, 770, 275, 1922, 523, 258, 47, 642, 175, 514, 3, 386, 23, 514, 7, 1922, 135, 770, 259, 642, 11, 3202, 139, 642, 53, 514, 37, 5122, 165, 3330, 771, 1154, 19, 898, 147, 642, 771, 770, 5, 1922, 133, 2, 519, 130, 13, 898, 3, 2690]
private theorem ok5088 : verify 5088 rows5088 = true := by decide +kernel
private theorem block5088 {n : ℕ} (h₁ : 5088 ≤ n) (h₂ : n < 5168) : Goal n :=
  verify_sound ok5088 h₁ h₂

private def rows5168 : List ℕ := [5, 258, 133, 1154, 3, 770, 131, 386, 7, 2178, 135, 2690, 31, 898, 159, 3842, 263, 2, 71, 130, 199, 2, 391, 130, 525, 258, 29, 1154, 157, 258, 5, 386, 133, 2178, 3, 386, 7, 1282, 135, 1154, 413, 2818, 41, 1154, 169, 514, 583, 2946, 13, 514, 141, 1410, 781, 2, 17, 130, 23, 898, 3, 642, 131, 258, 273, 2050, 279, 1666, 259, 386, 401, 2, 407, 130, 387, 770, 647, 1410, 3, 2, 131, 130]
private theorem ok5168 : verify 5168 rows5168 = true := by decide +kernel
private theorem block5168 {n : ℕ} (h₁ : 5168 ≤ n) (h₂ : n < 5248) : Goal n :=
  verify_sound ok5168 h₁ h₂

private def rows5248 : List ℕ := [5, 514, 133, 386, 29, 258, 59, 1410, 187, 1538, 5, 386, 7, 2562, 3, 3074, 131, 514, 19, 1154, 147, 2, 23, 130, 11, 514, 139, 642, 387, 258, 279, 5122, 3, 1538, 131, 386, 407, 898, 395, 2434, 259, 1666, 17, 1154, 145, 770, 387, 1154, 67, 2, 195, 130, 523, 770, 7, 1922, 135, 258, 1027, 642, 5, 898, 133, 386, 901, 1282, 47, 1410, 175, 2, 5, 130, 13, 2, 141, 130, 17, 258, 145, 1154]
private theorem ok5248 : verify 5248 rows5248 = true := by decide +kernel
private theorem block5248 {n : ℕ} (h₁ : 5248 ≤ n) (h₂ : n < 5328) : Goal n :=
  verify_sound ok5248 h₁ h₂

private def rows5328 : List ℕ := [269, 2, 7, 130, 73, 898, 3, 386, 131, 258, 263, 1410, 329, 3330, 19, 386, 147, 2, 457, 130, 5, 514, 133, 1154, 3, 258, 131, 642, 53, 2, 181, 130, 11, 898, 23, 2050, 3, 258, 31, 642, 159, 2, 3, 130, 131, 514, 41, 1154, 169, 2, 259, 130, 19, 2, 147, 130, 387, 258, 7, 3842, 135, 2, 535, 130, 17, 898, 145, 386, 969, 258, 515, 1410, 273, 2, 553, 130, 11, 514, 3, 642]
private theorem ok5328 : verify 5328 rows5328 = true := by decide +kernel
private theorem block5328 {n : ℕ} (h₁ : 5328 ≤ n) (h₂ : n < 5408) : Goal n :=
  verify_sound ok5328 h₁ h₂

private def rows5408 : List ℕ := [131, 258, 1031, 3842, 267, 770, 7, 386, 135, 2, 395, 130, 387, 898, 263, 1154, 647, 2, 771, 130, 391, 2, 657, 130, 61, 258, 189, 1154, 3, 258, 5, 386, 133, 2, 519, 130, 259, 514, 261, 6146, 785, 258, 13, 1154, 141, 514, 1065, 386, 913, 514, 5, 1922, 133, 2, 53, 130, 43, 2, 171, 130, 5, 258, 133, 1410, 3, 258, 131, 386, 13, 1794, 141, 386, 259, 770, 389, 1154, 269, 2, 387, 130]
private theorem ok5408 : verify 5408 rows5408 = true := by decide +kernel
private theorem block5408 {n : ℕ} (h₁ : 5408 ≤ n) (h₂ : n < 5488) : Goal n :=
  verify_sound ok5408 h₁ h₂

private def rows5488 : List ℕ := [5, 514, 133, 3714, 11, 258, 139, 1154, 3, 770, 131, 386, 23, 2, 151, 130, 259, 898, 395, 1154, 279, 2, 387, 130, 7, 514, 135, 386, 37, 258, 5, 2050, 133, 770, 901, 386, 293, 898, 261, 4098, 535, 514, 421, 1154, 389, 1538, 643, 1154, 11, 2, 139, 130, 519, 770, 29, 1410, 3, 258, 23, 642, 5, 898, 133, 386, 31, 1282, 159, 1410, 261, 2, 387, 130, 287, 3970, 389, 2946, 67, 258, 195, 1154]
private theorem ok5488 : verify 5488 rows5488 = true := by decide +kernel
private theorem block5488 {n : ℕ} (h₁ : 5488 ≤ n) (h₂ : n < 5568) : Goal n :=
  verify_sound ok5488 h₁ h₂

private def rows5568 : List ℕ := [775, 1666, 19, 386, 147, 898, 535, 642, 517, 1538, 275, 1410, 543, 2, 7, 130, 135, 2, 3, 130, 5, 258, 37, 1154, 165, 258, 259, 386, 261, 2, 293, 130, 29, 898, 11, 2050, 3, 2, 13, 130, 141, 2, 267, 130, 71, 258, 31, 1154, 3, 258, 5, 386, 41, 898, 3, 386, 131, 514, 261, 1922, 297, 1666, 17, 2050, 13, 514, 3, 642, 43, 514, 171, 1410, 3, 2, 131, 130, 299, 898, 397, 642]
private theorem ok5568 : verify 5568 rows5568 = true := by decide +kernel
private theorem block5568 {n : ℕ} (h₁ : 5568 ≤ n) (h₂ : n < 5648) : Goal n :=
  verify_sound ok5568 h₁ h₂

private def rows5648 : List ℕ := [5, 258, 133, 2050, 671, 770, 387, 386, 261, 2178, 529, 3714, 525, 770, 389, 1154, 555, 770, 7, 1922, 135, 2, 3, 130, 131, 898, 53, 2050, 181, 2, 259, 130, 7, 1282, 135, 386, 387, 258, 645, 1154, 263, 2, 771, 130, 811, 1794, 391, 2434, 771, 258, 515, 1922, 939, 3458, 41, 386, 169, 2, 3, 130, 131, 1282, 13, 1154, 141, 258, 259, 642, 29, 2, 157, 130, 387, 1026, 775, 1922, 3, 2, 59, 130]
private theorem ok5648 : verify 5648 rows5648 = true := by decide +kernel
private theorem block5648 {n : ℕ} (h₁ : 5648 ≤ n) (h₂ : n < 5728) : Goal n :=
  verify_sound ok5648 h₁ h₂

private def rows5728 : List ℕ := [187, 1282, 413, 386, 17, 258, 11, 1410, 139, 6786, 387, 386, 273, 898, 3, 642, 131, 514, 401, 1154, 395, 1026, 7, 1410, 135, 514, 571, 642, 11, 1026, 5, 1410, 133, 2, 13, 130, 7, 1282, 135, 2434, 5, 258, 73, 3842, 201, 770, 29, 386, 23, 2, 151, 130, 53, 770, 181, 1154, 279, 258, 517, 2690, 309, 514, 407, 386, 7, 1282, 135, 1154, 3, 2, 131, 130, 263, 1282, 3, 2946, 131, 258, 7, 3842]
private theorem ok5728 : verify 5728 rows5728 = true := by decide +kernel
private theorem block5728 {n : ℕ} (h₁ : 5728 ≤ n) (h₂ : n < 5808) : Goal n :=
  verify_sound ok5728 h₁ h₂

private def rows5808 : List ℕ := [135, 2, 259, 130, 37, 1282, 165, 642, 387, 258, 5, 1922, 133, 2, 901, 130, 515, 514, 261, 2690, 903, 258, 515, 1154, 389, 770, 519, 386, 19, 2, 147, 130, 13, 898, 141, 1410, 275, 258, 517, 642, 269, 514, 3, 386, 131, 770, 397, 2050, 3, 2, 5, 130, 133, 898, 775, 2690, 259, 258, 261, 1154, 525, 2818, 387, 386, 389, 898, 659, 642, 7, 770, 135, 1410, 1181, 2, 901, 130, 263, 514, 517, 2434]
private theorem ok5808 : verify 5808 rows5808 = true := by decide +kernel
private theorem block5808 {n : ℕ} (h₁ : 5808 ≤ n) (h₂ : n < 5888) : Goal n :=
  verify_sound ok5808 h₁ h₂

private def rows5888 : List ℕ := [643, 258, 391, 3842, 787, 770, 43, 386, 71, 1794, 199, 2690, 915, 898, 17, 1154, 145, 1666, 771, 1922, 5, 2, 133, 130, 19, 770, 23, 1154, 151, 2, 1189, 130, 61, 898, 3, 386, 31, 258, 159, 1154, 317, 2, 259, 130, 287, 1282, 445, 2434, 17, 258, 5, 4482, 3, 2, 131, 130, 13, 2, 141, 130, 259, 258, 19, 1410, 147, 258, 11, 386, 139, 514, 275, 386, 643, 1026, 59, 1154, 3, 770, 67, 642]
private theorem ok5888 : verify 5888 rows5888 = true := by decide +kernel
private theorem block5888 {n : ℕ} (h₁ : 5888 ≤ n) (h₂ : n < 5968) : Goal n :=
  verify_sound ok5888 h₁ h₂

private def rows5968 : List ℕ := [5, 514, 133, 3074, 47, 514, 7, 1410, 135, 3330, 387, 642, 43, 898, 3, 642, 131, 770, 31, 1154, 159, 1026, 259, 1410, 53, 898, 3, 2690, 13, 770, 141, 1922, 3, 2, 7, 130, 17, 2, 145, 130, 5, 258, 133, 1410, 3, 258, 131, 386, 7, 1794, 135, 386, 11, 1026, 13, 1154, 141, 2, 19, 130, 147, 514, 269, 3714, 529, 258, 37, 1154, 3, 2818, 131, 386, 403, 2, 293, 130, 7, 1666, 135, 1154]
private theorem ok5968 : verify 5968 rows5968 = true := by decide +kernel
private theorem block5968 {n : ℕ} (h₁ : 5968 ≤ n) (h₂ : n < 6048) : Goal n :=
  verify_sound ok5968 h₁ h₂

private def rows6048 : List ℕ := [421, 2, 387, 130, 23, 514, 3, 386, 131, 258, 391, 1922, 279, 770, 73, 386, 201, 898, 407, 2434, 5, 514, 133, 1410, 519, 4866, 13, 1922, 141, 2, 781, 130, 59, 770, 187, 1410, 3, 2, 131, 130, 5, 898, 3, 386, 131, 258, 443, 1410, 261, 770, 259, 386, 713, 2, 389, 130, 387, 514, 17, 1154, 145, 258, 31, 1154, 41, 514, 169, 386, 517, 1538, 5, 1922, 3, 1026, 29, 642, 157, 2, 261, 130]
private theorem ok6048 : verify 6048 rows6048 = true := by decide +kernel
private theorem block6048 {n : ℕ} (h₁ : 6048 ≤ n) (h₂ : n < 6128) : Goal n :=
  verify_sound ok6048 h₁ h₂

private def rows6128 : List ℕ := [259, 514, 11, 1154, 139, 258, 387, 2946, 413, 2, 267, 130, 553, 770, 7, 4482, 135, 258, 517, 1154, 5, 898, 133, 386, 901, 514, 899, 1154, 261, 770, 5, 1410, 47, 2, 3, 130, 61, 514, 189, 1922, 303, 2, 7, 130, 31, 1282, 159, 386, 387, 258, 263, 1410, 287, 2, 37, 130, 7, 2306, 135, 2434, 5, 258, 23, 1154, 3, 770, 41, 386, 11, 514, 139, 642, 259, 898, 297, 1410, 267, 1026, 387, 642]
private theorem ok6128 : verify 6128 rows6128 = true := by decide +kernel
private theorem block6128 {n : ℕ} (h₁ : 6128 ≤ n) (h₂ : n < 6208) : Goal n :=
  verify_sound ok6128 h₁ h₂

private def rows6208 : List ℕ := [425, 514, 3, 3074, 7, 1666, 135, 2050, 517, 770, 259, 642, 263, 2, 553, 130, 387, 770, 391, 6402, 663, 258, 13, 1154, 141, 898, 651, 386, 23, 770, 151, 1410, 519, 2, 17, 130, 79, 2, 3, 130, 5, 258, 133, 4482, 3, 258, 131, 386, 261, 1794, 463, 386, 259, 1026, 11, 1922, 3, 1666, 131, 1154, 653, 514, 3, 4098, 131, 514, 515, 1154, 395, 2, 259, 130, 515, 2178, 719, 642, 11, 258, 61, 1154]
private theorem ok6208 : verify 6208 rows6208 = true := by decide +kernel
private theorem block6208 {n : ℕ} (h₁ : 6208 ≤ n) (h₂ : n < 6288) : Goal n :=
  verify_sound ok6208 h₁ h₂

private def rows6288 : List ℕ := [189, 1666, 523, 386, 19, 1282, 147, 2434, 1175, 770, 5, 2050, 3, 770, 131, 3074, 773, 514, 261, 2690, 259, 898, 899, 3842, 389, 1538, 387, 642, 59, 3970, 187, 3714, 531, 1026, 71, 1410, 199, 1026, 517, 1154, 515, 2, 327, 130, 1027, 770, 13, 1410, 3, 2, 131, 130, 779, 2, 3, 130, 17, 258, 145, 1154, 397, 258, 11, 386, 7, 2306, 135, 386, 387, 514, 267, 2050, 263, 3458, 525, 1922, 395, 2, 391, 130]
private theorem ok6288 : verify 6288 rows6288 = true := by decide +kernel
private theorem block6288 {n : ℕ} (h₁ : 6288 ≤ n) (h₂ : n < 6368) : Goal n :=
  verify_sound ok6288 h₁ h₂

private def rows6368 : List ℕ := [1163, 514, 515, 5122, 529, 258, 23, 642, 151, 2, 523, 130, 7, 2178, 135, 1154, 1421, 2, 13, 130, 5, 1794, 3, 386, 131, 258, 269, 1410, 3, 770, 5, 386, 133, 898, 389, 642, 37, 514, 19, 1922, 147, 2, 43, 130, 171, 514, 3, 642, 131, 258, 5, 1922, 133, 2, 259, 130, 427, 3202, 3, 2434, 131, 258, 791, 1410, 3, 770, 59, 386, 7, 2, 135, 130, 41, 770, 47, 1154, 175, 2, 17, 130]
private theorem ok6368 : verify 6368 rows6368 = true := by decide +kernel
private theorem block6368 {n : ℕ} (h₁ : 6368 ≤ n) (h₂ : n < 6448) : Goal n :=
  verify_sound ok6368 h₁ h₂

private def rows6448 : List ℕ := [5, 514, 133, 386, 643, 258, 273, 2050, 261, 1026, 5, 386, 11, 2, 3, 130, 131, 514, 23, 3842, 151, 258, 29, 1154, 157, 514, 279, 386, 387, 770, 285, 1922, 407, 6530, 771, 642, 413, 898, 3, 2434, 5, 514, 13, 1154, 141, 770, 259, 1410, 43, 2306, 171, 642, 73, 770, 67, 3842, 195, 2, 7, 130, 5, 2, 133, 130, 23, 258, 17, 1154, 145, 2, 5, 130, 133, 2, 273, 130, 555, 258, 11, 1154]
private theorem ok6448 : verify 6448 rows6448 = true := by decide +kernel
private theorem block6448 {n : ℕ} (h₁ : 6448 ≤ n) (h₂ : n < 6528) : Goal n :=
  verify_sound ok6448 h₁ h₂

private def rows6528 : List ℕ := [139, 258, 61, 386, 189, 514, 267, 386, 47, 514, 5, 1410, 3, 1026, 13, 642, 31, 2, 159, 130, 259, 514, 269, 1154, 287, 258, 387, 642, 397, 2178, 415, 386, 79, 770, 7, 1410, 135, 770, 517, 1154, 335, 898, 263, 2434, 543, 514, 463, 1410, 391, 770, 643, 1922, 653, 898, 671, 642, 1291, 898, 29, 3842, 157, 1026, 7, 1410, 11, 1794, 139, 2434, 19, 1026, 5, 1410, 133, 2, 901, 130, 275, 2, 261, 130]
private theorem ok6528 : verify 6528 rows6528 = true := by decide +kernel
private theorem block6528 {n : ℕ} (h₁ : 6528 ≤ n) (h₂ : n < 6608) : Goal n :=
  verify_sound ok6528 h₁ h₂

private def rows6608 : List ℕ := [5, 258, 133, 1154, 3, 258, 11, 386, 17, 2, 145, 130, 13, 1538, 141, 1154, 3, 258, 37, 1154, 165, 2, 401, 130, 7, 514, 19, 3842, 147, 258, 5, 642, 133, 2, 3, 130, 29, 514, 157, 1922, 403, 2, 259, 130, 61, 1794, 189, 386, 387, 258, 413, 1410, 317, 2, 531, 130, 677, 2, 3, 130, 131, 258, 59, 1410, 187, 258, 7, 386, 135, 514, 315, 386, 11, 898, 139, 1922, 443, 770, 41, 642]
private theorem ok6608 : verify 6608 rows6608 = true := by decide +kernel
private theorem block6608 {n : ℕ} (h₁ : 6608 ≤ n) (h₂ : n < 6688) : Goal n :=
  verify_sound ok6608 h₁ h₂

private def rows6688 : List ℕ := [169, 2, 701, 130, 1027, 514, 297, 2050, 903, 2, 571, 130, 37, 2178, 165, 386, 643, 258, 899, 1154, 293, 1026, 19, 386, 147, 898, 3, 2434, 131, 514, 275, 2050, 3, 2, 131, 130, 403, 2, 827, 130, 259, 258, 775, 3842, 3, 258, 53, 386, 181, 2306, 531, 386, 259, 1026, 23, 1922, 151, 2, 11, 130, 139, 2, 279, 130, 17, 258, 43, 1154, 3, 258, 131, 386, 29, 898, 157, 386, 259, 1282, 401, 1154]
private theorem ok6688 : verify 6688 rows6688 = true := by decide +kernel
private theorem block6688 {n : ℕ} (h₁ : 6688 ≤ n) (h₂ : n < 6768) : Goal n :=
  verify_sound ok6688 h₁ h₂

private def rows6768 : List ℕ := [285, 1026, 67, 1154, 7, 514, 135, 2690, 13, 514, 141, 2050, 263, 2, 555, 130, 269, 2, 391, 130, 541, 258, 11, 2050, 139, 258, 643, 386, 899, 2178, 267, 386, 7, 770, 13, 1154, 3, 770, 131, 2690, 5, 514, 3, 2434, 11, 514, 139, 1410, 261, 2, 259, 130, 17, 1282, 3, 642, 19, 258, 147, 1154, 273, 2, 259, 130, 275, 2306, 401, 2690, 387, 258, 5, 1922, 133, 770, 7, 386, 135, 514, 3, 3074]
private theorem ok6768 : verify 6768 rows6768 = true := by decide +kernel
private theorem block6768 {n : ℕ} (h₁ : 6768 ≤ n) (h₂ : n < 6848) : Goal n :=
  verify_sound ok6768 h₁ h₂

private def rows6848 : List ℕ := [131, 898, 41, 1154, 169, 1666, 259, 642, 391, 514, 297, 2434, 387, 1026, 659, 6018, 3, 1026, 131, 642, 5, 2, 133, 130, 259, 770, 515, 1410, 261, 258, 387, 1410, 647, 898, 3, 386, 7, 770, 135, 1154, 681, 2818, 71, 1154, 83, 898, 3, 2434, 61, 514, 189, 1410, 339, 2, 259, 130, 67, 1282, 195, 642, 5, 258, 133, 5122, 323, 1666, 937, 386, 31, 2, 159, 130, 595, 1538, 389, 1154, 287, 2, 1027, 130]
private theorem ok6848 : verify 6848 rows6848 = true := by decide +kernel
private theorem block6848 {n : ℕ} (h₁ : 6848 ≤ n) (h₂ : n < 6928) : Goal n :=
  verify_sound ok6848 h₁ h₂

private def rows6928 : List ℕ := [711, 2, 3, 130, 131, 258, 29, 1154, 3, 2, 131, 130, 7, 2, 135, 130, 11, 258, 53, 3842, 181, 258, 387, 386, 267, 514, 309, 386, 17, 514, 145, 1922, 437, 1538, 541, 642, 273, 514, 1287, 642, 519, 514, 401, 1410, 523, 770, 565, 642, 19, 2178, 147, 642, 927, 770, 7, 1410, 135, 2, 771, 130, 1029, 898, 263, 2434, 29, 258, 157, 2050, 391, 770, 5, 386, 133, 2, 3, 130, 131, 898, 47, 1154]
private theorem ok6928 : verify 6928 rows6928 = true := by decide +kernel
private theorem block6928 {n : ℕ} (h₁ : 6928 ≤ n) (h₂ : n < 7008) : Goal n :=
  verify_sound ok6928 h₁ h₂

private def rows7008 : List ℕ := [175, 258, 259, 2434, 43, 514, 171, 386, 387, 1026, 1283, 1922, 3, 1026, 131, 642, 1035, 2, 3, 130, 131, 514, 515, 1154, 787, 258, 79, 1154, 13, 2, 141, 130, 31, 770, 159, 1154, 3, 258, 131, 1154, 5, 898, 133, 386, 259, 514, 11, 1410, 3, 2, 131, 130, 1283, 2, 267, 130, 23, 258, 7, 1922, 135, 2, 37, 130, 165, 2306, 3, 386, 11, 258, 139, 1410, 391, 2, 259, 130, 73, 2, 201, 130]
private theorem ok7008 : verify 7008 rows7008 = true := by decide +kernel
private theorem block7008 {n : ℕ} (h₁ : 7008 ≤ n) (h₂ : n < 7088) : Goal n :=
  verify_sound ok7008 h₁ h₂

private def rows7088 : List ℕ := [387, 258, 19, 1154, 147, 258, 7, 386, 41, 2, 169, 130, 47, 898, 31, 2050, 159, 258, 1027, 642, 303, 514, 287, 386, 585, 514, 13, 3842, 3, 2, 5, 130, 11, 2, 139, 130, 259, 258, 17, 3842, 145, 258, 387, 386, 389, 898, 3, 386, 7, 770, 5, 1410, 133, 770, 259, 1154, 37, 2, 3, 130, 5, 514, 7, 3842, 3, 258, 131, 642, 23, 2306, 151, 386, 17, 898, 145, 1154, 279, 2, 387, 130]
private theorem ok7088 : verify 7088 rows7088 = true := by decide +kernel
private theorem block7088 {n : ℕ} (h₁ : 7088 ≤ n) (h₂ : n < 7168) : Goal n :=
  verify_sound ok7088 h₁ h₂

private def rows7168 : List ℕ := [5, 2, 3, 130, 67, 258, 71, 1154, 199, 258, 259, 386, 323, 898, 3, 386, 43, 898, 11, 1154, 139, 2, 259, 130, 299, 514, 267, 3074, 387, 258, 5, 2050, 3, 770, 23, 386, 19, 1282, 147, 642, 259, 898, 279, 1410, 275, 1538, 387, 1410, 407, 2, 403, 130, 7, 770, 135, 1154, 651, 258, 31, 642, 159, 2, 535, 130, 531, 898, 7, 1410, 3, 2, 5, 130, 133, 1282, 263, 386, 13, 258, 141, 5250]
private theorem ok7168 : verify 7168 rows7168 = true := by decide +kernel
private theorem block7168 {n : ℕ} (h₁ : 7168 ≤ n) (h₂ : n < 7248) : Goal n :=
  verify_sound ok7168 h₁ h₂

private def rows7248 : List ℕ := [391, 2, 387, 130, 11, 898, 3, 642, 131, 258, 5, 2050, 133, 1538, 259, 386, 53, 2, 181, 130, 5, 1026, 133, 1154, 3, 258, 11, 642, 7, 2, 135, 130, 19, 898, 29, 4482, 157, 258, 387, 642, 275, 2, 285, 130, 37, 514, 23, 1154, 151, 258, 5, 1410, 133, 898, 279, 386, 519, 514, 67, 1922, 195, 1026, 541, 2050, 389, 898, 3, 642, 71, 514, 199, 1410, 451, 2, 13, 130, 141, 1794, 3, 642]
private theorem ok7248 : verify 7248 rows7248 = true := by decide +kernel
private theorem block7248 {n : ℕ} (h₁ : 7248 ≤ n) (h₂ : n < 7328) : Goal n :=
  verify_sound ok7248 h₁ h₂

private def rows7328 : List ℕ := [131, 258, 17, 2050, 145, 770, 259, 386, 397, 2178, 273, 2690, 387, 898, 41, 1154, 3, 2, 7, 130, 135, 2, 297, 130, 259, 258, 263, 1154, 425, 2, 5, 130, 7, 1282, 135, 386, 17, 258, 37, 3842, 165, 1026, 53, 386, 181, 514, 293, 2434, 73, 514, 201, 4482, 3, 3586, 47, 642, 175, 2, 517, 130, 259, 1282, 83, 1410, 211, 258, 19, 642, 147, 2, 339, 130, 13, 770, 141, 1410, 3, 2, 11, 130]
private theorem ok7328 : verify 7328 rows7328 = true := by decide +kernel
private theorem block7328 {n : ℕ} (h₁ : 7328 ≤ n) (h₂ : n < 7408) : Goal n :=
  verify_sound ok7328 h₁ h₂

private def rows7408 : List ℕ := [5, 898, 133, 386, 31, 258, 159, 6018, 261, 1666, 5, 386, 133, 2, 3, 130, 41, 514, 13, 1154, 141, 258, 7, 1410, 135, 514, 3, 386, 131, 1026, 5, 2050, 133, 2, 43, 130, 7, 1282, 135, 2434, 5, 258, 11, 1154, 139, 770, 525, 386, 29, 2, 157, 130, 643, 770, 389, 1154, 285, 258, 17, 1922, 5, 2, 133, 130, 519, 1282, 31, 1410, 159, 258, 523, 642, 401, 2, 287, 130, 541, 514, 7, 1922]
private theorem ok7408 : verify 7408 rows7408 = true := by decide +kernel
private theorem block7408 {n : ℕ} (h₁ : 7408 ≤ n) (h₂ : n < 7488) : Goal n :=
  verify_sound ok7408 h₁ h₂

private def rows7488 : List ℕ := [135, 258, 771, 1154, 1055, 2306, 263, 386, 59, 514, 5, 1410, 133, 1026, 543, 1154, 13, 898, 141, 642, 903, 514, 443, 1154, 3, 770, 131, 1922, 11, 2178, 139, 642, 259, 898, 73, 2050, 201, 2, 387, 130, 1029, 1282, 329, 3074, 525, 258, 17, 3842, 145, 2, 927, 130, 515, 2, 273, 130, 523, 258, 19, 1154, 147, 258, 585, 386, 827, 514, 275, 386, 1163, 1794, 5, 1410, 133, 2, 529, 130, 1737, 514, 3, 2434]
private theorem ok7488 : verify 7488 rows7488 = true := by decide +kernel
private theorem block7488 {n : ℕ} (h₁ : 7488 ≤ n) (h₂ : n < 7568) : Goal n :=
  verify_sound ok7488 h₁ h₂

private def rows7568 : List ℕ := [131, 258, 1555, 4482, 389, 1538, 67, 386, 195, 2306, 841, 642, 387, 770, 323, 1922, 659, 1666, 517, 1154, 451, 2, 785, 130, 1027, 770, 515, 1410, 3, 2, 131, 130, 71, 898, 199, 386, 11, 258, 139, 3842, 327, 2, 387, 130, 7, 1794, 135, 2434, 23, 258, 5, 2050, 3, 1026, 19, 386, 147, 514, 261, 642, 259, 1666, 29, 1154, 3, 1538, 13, 642, 17, 514, 145, 2434, 7, 1026, 135, 1154, 273, 2, 387, 130]
private theorem ok7568 : verify 7568 rows7568 = true := by decide +kernel
private theorem block7568 {n : ℕ} (h₁ : 7568 ≤ n) (h₂ : n < 7648) : Goal n :=
  verify_sound ok7568 h₁ h₂

private def rows7648 : List ℕ := [263, 2, 3, 130, 131, 258, 7, 4482, 3, 258, 5, 386, 133, 898, 263, 386, 47, 770, 79, 1154, 207, 2, 387, 130, 303, 514, 3, 2690, 131, 258, 431, 1410, 463, 3330, 7, 386, 135, 1282, 517, 642, 387, 1026, 263, 1410, 559, 2818, 591, 1154, 391, 2, 909, 130, 43, 770, 171, 1154, 719, 2, 771, 130, 299, 2, 519, 130, 13, 258, 11, 1154, 139, 258, 5, 386, 133, 1282, 267, 386, 7, 514, 135, 6658]
private theorem ok7648 : verify 7648 rows7648 = true := by decide +kernel
private theorem block7648 {n : ℕ} (h₁ : 7648 ≤ n) (h₂ : n < 7728) : Goal n :=
  verify_sound ok7648 h₁ h₂

private def rows7728 : List ℕ := [395, 2, 771, 130, 59, 514, 187, 642, 1027, 258, 391, 5506, 3, 3586, 71, 386, 199, 1794, 443, 642, 5, 1026, 61, 1154, 189, 770, 23, 1154, 151, 2, 317, 130, 571, 770, 279, 1410, 445, 2, 7, 130, 5, 898, 133, 386, 17, 258, 19, 1154, 3, 1026, 131, 386, 273, 2, 3, 130, 31, 514, 43, 3842, 171, 258, 13, 2434, 141, 514, 299, 386, 387, 1666, 5, 1410, 133, 3458, 11, 642, 29, 1794, 157, 2434]
private theorem ok7728 : verify 7728 rows7728 = true := by decide +kernel
private theorem block7728 {n : ℕ} (h₁ : 7728 ≤ n) (h₂ : n < 7808) : Goal n :=
  verify_sound ok7728 h₁ h₂

private def rows7808 : List ℕ := [1415, 514, 37, 1154, 165, 770, 73, 1154, 13, 2, 141, 130, 643, 770, 7, 1410, 135, 2, 517, 130, 457, 898, 3, 386, 131, 258, 41, 1154, 169, 2, 5, 130, 17, 2, 145, 130, 387, 258, 261, 1922, 273, 2, 519, 130, 47, 514, 3, 386, 131, 258, 5, 1410, 133, 2, 29, 130, 7, 2, 3, 130, 131, 258, 285, 1154, 263, 258, 17, 386, 145, 514, 391, 386, 387, 770, 273, 1410, 1053, 1538, 517, 642]
private theorem ok7808 : verify 7808 rows7808 = true := by decide +kernel
private theorem block7808 {n : ℕ} (h₁ : 7808 ≤ n) (h₂ : n < 7888) : Goal n :=
  verify_sound ok7808 h₁ h₂

private def rows7888 : List ℕ := [401, 2, 541, 130, 519, 514, 13, 3842, 141, 2, 5, 130, 53, 898, 3, 386, 131, 258, 7, 1922, 135, 2818, 259, 386, 11, 898, 139, 2946, 41, 514, 5, 1410, 133, 770, 525, 1154, 89, 514, 217, 642, 565, 898, 425, 1154, 345, 1538, 519, 642, 645, 2, 473, 130, 523, 1026, 17, 1154, 3, 258, 131, 1154, 1553, 1282, 273, 386, 259, 770, 681, 1154, 401, 1538, 387, 2434, 73, 898, 201, 3074, 19, 514, 147, 1154]
private theorem ok7888 : verify 7888 rows7888 = true := by decide +kernel
private theorem block7888 {n : ℕ} (h₁ : 7888 ≤ n) (h₂ : n < 7968) : Goal n :=
  verify_sound ok7888 h₁ h₂

private def rows7968 : List ℕ := [329, 1026, 31, 1154, 13, 1282, 3, 642, 131, 1026, 287, 1410, 3, 2, 79, 130, 23, 1282, 151, 2690, 5, 258, 133, 1410, 3, 770, 61, 386, 189, 2306, 407, 2434, 11, 898, 19, 1154, 147, 2, 53, 130, 5, 2, 133, 130, 535, 258, 309, 1410, 3, 2, 131, 130, 437, 1282, 389, 386, 13, 258, 71, 3842, 199, 2, 23, 130, 151, 514, 3, 3714, 29, 258, 5, 2050, 133, 2, 259, 130, 285, 2, 261, 130]
private theorem ok7968 : verify 7968 rows7968 = true := by decide +kernel
private theorem block7968 {n : ℕ} (h₁ : 7968 ≤ n) (h₂ : n < 8048) : Goal n :=
  verify_sound ok7968 h₁ h₂

private def rows8048 : List ℕ := [5, 258, 13, 1410, 3, 258, 83, 386, 211, 2, 269, 130, 7, 770, 135, 1922, 3, 258, 11, 642, 5, 514, 3, 386, 131, 514, 7, 1922, 135, 1666, 259, 642, 41, 898, 3, 642, 131, 514, 59, 1154, 187, 1026, 259, 1410, 515, 898, 315, 642, 387, 770, 5, 1922, 3, 2, 131, 130, 651, 2, 261, 130, 5, 258, 133, 1154, 389, 258, 387, 386, 261, 2, 681, 130, 643, 898, 23, 1154, 3, 258, 131, 1922]
private theorem ok8048 : verify 8048 rows8048 = true := by decide +kernel
private theorem block8048 {n : ℕ} (h₁ : 8048 ≤ n) (h₂ : n < 8128) : Goal n :=
  verify_sound ok8048 h₁ h₂

private def rows8128 : List ℕ := [515, 514, 279, 386, 11, 514, 47, 1154, 3, 1026, 5, 642, 79, 1282, 3, 642, 7, 514, 17, 1154, 145, 2, 259, 130, 29, 1282, 157, 642, 31, 258, 159, 1410, 3, 2, 41, 130, 169, 898, 413, 2434, 259, 258, 297, 1410, 519, 770, 387, 386, 11, 514, 139, 2690, 541, 898, 647, 1410, 267, 2, 919, 130, 5, 2, 3, 130, 19, 258, 147, 1410, 3, 258, 131, 386, 7, 2, 135, 130, 59, 770, 13, 1154]
private theorem ok8128 : verify 8128 rows8128 = true := by decide +kernel
private theorem block8128 {n : ℕ} (h₁ : 8128 ≤ n) (h₂ : n < 8208) : Goal n :=
  verify_sound ok8128 h₁ h₂

private def rows8208 : List ℕ := [141, 258, 29, 1154, 157, 514, 269, 386, 43, 514, 171, 1922, 397, 1538, 1027, 642, 299, 2, 3, 130, 131, 514, 19, 3842, 147, 258, 259, 2690, 1055, 1794, 275, 386, 387, 770, 699, 1922, 403, 770, 771, 1922, 669, 898, 3, 4098, 73, 514, 37, 1154, 165, 2, 259, 130, 23, 2, 3, 130, 11, 258, 139, 1154, 279, 2, 7, 130, 135, 1282, 407, 386, 387, 258, 263, 1922, 585, 2, 17, 130, 145, 514, 787, 2434]
private theorem ok8208 : verify 8208 rows8208 = true := by decide +kernel
private theorem block8208 {n : ℕ} (h₁ : 8208 ≤ n) (h₂ : n < 8288) : Goal n :=
  verify_sound ok8208 h₁ h₂

private def rows8288 : List ℕ := [5, 258, 133, 1154, 523, 1538, 915, 386, 261, 514, 519, 642, 643, 2562, 43, 1410, 3, 1026, 131, 642, 647, 2, 299, 130, 7, 770, 135, 1410, 427, 2, 5, 130, 133, 2, 1195, 130, 53, 258, 181, 6274, 907, 258, 11, 386, 139, 898, 3, 386, 13, 514, 5, 1410, 133, 1026, 31, 1410, 19, 514, 147, 642, 5, 514, 17, 3842, 145, 3586, 7, 642, 135, 2, 273, 130, 61, 1026, 13, 1154, 141, 258, 517, 1154]
private theorem ok8288 : verify 8288 rows8288 = true := by decide +kernel
private theorem block8288 {n : ℕ} (h₁ : 8288 ≤ n) (h₂ : n < 8368) : Goal n :=
  verify_sound ok8288 h₁ h₂

private def rows8368 : List ℕ := [317, 1794, 3, 386, 131, 770, 11, 1154, 3, 770, 131, 1410, 671, 898, 267, 4226, 259, 514, 83, 1154, 211, 1026, 387, 2050, 647, 1282, 3, 642, 131, 1026, 515, 1922, 467, 1026, 37, 2690, 31, 2, 3, 130, 131, 1794, 7, 1410, 3, 258, 13, 1154, 47, 4354, 175, 386, 19, 898, 147, 1154, 303, 2, 387, 130, 275, 2178, 431, 3714, 543, 258, 403, 1410, 1163, 2, 519, 130, 515, 2, 525, 130, 23, 258, 151, 5250]
private theorem ok8368 : verify 8368 rows8368 = true := by decide +kernel
private theorem block8368 {n : ℕ} (h₁ : 8368 ≤ n) (h₂ : n < 8448) : Goal n :=
  verify_sound ok8368 h₁ h₂

private def rows8448 : List ℕ := [531, 258, 643, 386, 279, 514, 687, 386, 79, 1538, 207, 2050, 3, 2, 11, 130, 139, 2, 775, 130, 5, 258, 133, 1410, 535, 258, 43, 386, 37, 1794, 165, 386, 943, 770, 61, 4482, 189, 2, 17, 130, 5, 2, 133, 130, 13, 258, 7, 1922, 135, 258, 5, 386, 29, 898, 3, 386, 131, 898, 11, 1922, 139, 2, 47, 130, 67, 514, 3, 2690, 131, 258, 303, 1922, 323, 2, 7, 130, 135, 2, 451, 130]
private theorem ok8448 : verify 8448 rows8448 = true := by decide +kernel
private theorem block8448 {n : ℕ} (h₁ : 8448 ≤ n) (h₂ : n < 8528) : Goal n :=
  verify_sound ok8448 h₁ h₂

private def rows8528 : List ℕ := [387, 258, 263, 1154, 3, 258, 19, 386, 147, 514, 559, 386, 259, 770, 275, 1154, 651, 2, 387, 130, 5, 2, 133, 130, 83, 258, 17, 1922, 3, 258, 131, 386, 43, 1282, 171, 386, 7, 770, 135, 1154, 299, 2, 13, 130, 141, 514, 3, 2434, 131, 258, 269, 1410, 595, 2, 23, 130, 151, 898, 3, 642, 131, 258, 31, 1154, 159, 1666, 259, 386, 13, 2, 141, 130, 387, 770, 515, 3842, 269, 258, 7, 642]
private theorem ok8528 : verify 8528 rows8528 = true := by decide +kernel
private theorem block8528 {n : ℕ} (h₁ : 8528 ≤ n) (h₂ : n < 8608) : Goal n :=
  verify_sound ok8528 h₁ h₂

private def rows8608 : List ℕ := [5, 514, 133, 386, 643, 898, 79, 1154, 207, 1538, 5, 642, 7, 2562, 135, 2690, 37, 514, 165, 1154, 263, 1026, 771, 1154, 293, 898, 391, 642, 89, 770, 217, 1410, 3, 1538, 53, 1410, 181, 898, 517, 2946, 259, 1026, 309, 1154, 549, 770, 41, 1154, 17, 2, 145, 130, 11, 898, 7, 1410, 3, 258, 131, 2434, 5, 1282, 133, 386, 259, 1282, 395, 1154, 261, 2, 387, 130, 693, 2, 389, 130, 529, 258, 19, 1154]
private theorem ok8608 : verify 8608 rows8608 = true := by decide +kernel
private theorem block8608 {n : ℕ} (h₁ : 8608 ≤ n) (h₂ : n < 8688) : Goal n :=
  verify_sound ok8608 h₁ h₂

private def rows8688 : List ℕ := [147, 258, 519, 386, 515, 1282, 3, 386, 131, 1538, 651, 1410, 403, 2, 259, 130, 899, 514, 645, 2434, 5, 258, 133, 2050, 3, 770, 31, 386, 159, 2, 775, 130, 23, 898, 151, 1410, 659, 258, 387, 1922, 279, 2, 3, 130, 131, 770, 407, 1410, 517, 258, 5, 642, 133, 898, 543, 386, 387, 514, 7, 1922, 135, 2, 643, 130, 13, 1794, 3, 642, 131, 258, 515, 1922, 269, 1026, 19, 386, 147, 898, 397, 642]
private theorem ok8688 : verify 8688 rows8688 = true := by decide +kernel
private theorem block8688 {n : ℕ} (h₁ : 8688 ≤ n) (h₂ : n < 8768) : Goal n :=
  verify_sound ok8688 h₁ h₂

private def rows8768 : List ℕ := [5, 1666, 11, 4482, 139, 770, 519, 2434, 31, 514, 159, 2946, 67, 898, 195, 1154, 3, 2, 131, 130, 323, 1794, 415, 2434, 259, 258, 59, 2050, 187, 2, 5, 130, 19, 1282, 147, 2690, 13, 258, 141, 1154, 275, 1026, 771, 386, 23, 514, 151, 2434, 7, 2306, 135, 1922, 3, 2, 131, 130, 263, 514, 407, 3074, 259, 258, 391, 1410, 525, 1538, 387, 386, 645, 2306, 659, 2434, 535, 770, 653, 2050, 519, 2, 37, 130]
private theorem ok8768 : verify 8768 rows8768 = true := by decide +kernel
private theorem block8768 {n : ℕ} (h₁ : 8768 ≤ n) (h₂ : n < 8848) : Goal n :=
  verify_sound ok8768 h₁ h₂

private def rows8848 : List ℕ := [165, 2, 663, 130, 1159, 258, 53, 1154, 181, 258, 643, 386, 17, 898, 3, 386, 131, 1026, 1411, 3842, 273, 1666, 259, 1410, 775, 514, 3, 2434, 19, 514, 147, 4482, 903, 3330, 13, 642, 83, 2, 211, 130, 5, 1666, 133, 1154, 3, 258, 17, 1922, 145, 2, 467, 130, 259, 770, 11, 1154, 139, 2, 29, 130, 157, 898, 3, 386, 59, 258, 187, 1922, 3, 2, 5, 130, 37, 1282, 165, 642, 11, 258, 139, 1154]
private theorem ok8848 : verify 8848 rows8848 = true := by decide +kernel
private theorem block8848 {n : ℕ} (h₁ : 8848 ≤ n) (h₂ : n < 8928) : Goal n :=
  verify_sound ok8848 h₁ h₂

private def rows8928 : List ℕ := [293, 2, 79, 130, 207, 514, 421, 642, 1303, 258, 5, 1410, 133, 770, 7, 386, 135, 514, 261, 2434, 5, 898, 23, 1154, 151, 770, 643, 642, 7, 514, 135, 4098, 1205, 770, 389, 3842, 263, 2, 517, 130, 719, 2, 391, 130, 771, 258, 773, 1410, 517, 258, 535, 386, 47, 898, 175, 386, 7, 770, 13, 1922, 141, 2, 1027, 130, 89, 514, 217, 2690, 1027, 258, 391, 1410, 3, 3330, 131, 386, 773, 1794, 3, 642]
private theorem ok8928 : verify 8928 rows8928 = true := by decide +kernel
private theorem block8928 {n : ℕ} (h₁ : 8928 ≤ n) (h₂ : n < 9008) : Goal n :=
  verify_sound ok8928 h₁ h₂

private def rows9008 : List ℕ := [5, 1026, 133, 1154, 519, 6530, 259, 3074, 261, 2, 687, 130, 71, 770, 29, 1154, 157, 258, 7, 642, 135, 2, 285, 130, 1979, 898, 11, 1154, 3, 2, 131, 130, 7, 2, 135, 130, 259, 258, 645, 5122, 263, 2, 83, 130, 211, 898, 391, 386, 11, 258, 5, 1410, 3, 1538, 131, 386, 267, 514, 261, 642, 259, 514, 395, 1154, 3, 770, 47, 642, 43, 514, 171, 642, 29, 898, 7, 1410, 135, 770, 31, 642]
private theorem ok9008 : verify 9008 rows9008 = true := by decide +kernel
private theorem block9008 {n : ℕ} (h₁ : 9008 ≤ n) (h₂ : n < 9088) : Goal n :=
  verify_sound ok9008 h₁ h₂

private def rows9088 : List ℕ := [159, 1282, 263, 4098, 61, 770, 189, 1154, 391, 2, 643, 130, 11, 2, 139, 130, 19, 258, 147, 6274, 267, 258, 7, 386, 135, 898, 3, 386, 13, 1026, 5, 1410, 133, 1026, 11, 1154, 7, 2, 3, 130, 131, 514, 267, 3842, 263, 258, 23, 642, 151, 2, 391, 130, 387, 1282, 279, 1154, 525, 258, 41, 1154, 169, 2306, 3, 386, 7, 514, 135, 1154, 645, 770, 5, 2050, 133, 898, 535, 642, 387, 514, 261, 1922]
private theorem ok9088 : verify 9088 rows9088 = true := by decide +kernel
private theorem block9088 {n : ℕ} (h₁ : 9088 ≤ n) (h₂ : n < 9168) : Goal n :=
  verify_sound ok9088 h₁ h₂

private def rows9168 : List ℕ := [915, 2, 89, 130, 53, 1282, 181, 642, 1437, 258, 345, 2050, 309, 770, 67, 386, 195, 2, 3, 130, 131, 898, 323, 1410, 1183, 258, 259, 1410, 29, 2, 157, 130, 17, 898, 145, 1154, 3, 258, 131, 642, 273, 2, 413, 130, 259, 514, 61, 3842, 189, 258, 387, 2690, 13, 1282, 141, 386, 541, 514, 23, 1922, 151, 1666, 1027, 1154, 11, 898, 139, 642, 7, 514, 5, 2050, 3, 770, 131, 1154, 263, 2, 261, 130]
private theorem ok9168 : verify 9168 rows9168 = true := by decide +kernel
private theorem block9168 {n : ℕ} (h₁ : 9168 ≤ n) (h₂ : n < 9248) : Goal n :=
  verify_sound ok9168 h₁ h₂

private def rows9248 : List ℕ := [259, 898, 7, 1410, 3, 258, 131, 1410, 19, 1794, 147, 386, 259, 898, 47, 2050, 175, 770, 59, 1922, 187, 2178, 3, 3714, 131, 514, 73, 1154, 201, 2, 259, 130, 443, 2, 329, 130, 387, 258, 1543, 1922, 457, 2, 37, 130, 7, 1282, 135, 386, 771, 258, 293, 4482, 263, 2, 17, 130, 71, 2, 199, 130, 5, 258, 41, 2050, 169, 258, 903, 386, 67, 2, 195, 130, 519, 1282, 389, 1410, 323, 258, 771, 642]
private theorem ok9248 : verify 9248 rows9248 = true := by decide +kernel
private theorem block9248 {n : ℕ} (h₁ : 9248 ≤ n) (h₂ : n < 9328) : Goal n :=
  verify_sound ok9248 h₁ h₂

private def rows9328 : List ℕ := [677, 2, 3, 130, 19, 514, 147, 1922, 517, 258, 5, 642, 133, 898, 711, 386, 387, 514, 261, 5250, 681, 2, 13, 130, 141, 898, 707, 642, 47, 258, 5, 4482, 3, 2, 131, 130, 303, 898, 3, 642, 5, 258, 133, 2050, 389, 770, 259, 386, 261, 514, 525, 2434, 387, 898, 83, 1154, 211, 2, 11, 130, 5, 514, 133, 2434, 41, 258, 169, 1154, 261, 1026, 5, 386, 133, 1282, 389, 3074, 643, 770, 261, 1154]
private theorem ok9328 : verify 9328 rows9328 = true := by decide +kernel
private theorem block9328 {n : ℕ} (h₁ : 9328 ≤ n) (h₂ : n < 9408) : Goal n :=
  verify_sound ok9328 h₁ h₂

private def rows9408 : List ℕ := [1169, 2, 23, 130, 97, 514, 3, 2690, 131, 258, 279, 4482, 353, 1538, 259, 386, 407, 898, 481, 2690, 387, 1026, 11, 1410, 139, 1666, 1321, 1154, 645, 514, 267, 2690, 609, 770, 515, 1410, 395, 2, 979, 130, 5, 2, 133, 130, 11, 258, 13, 1154, 141, 258, 523, 386, 267, 2, 269, 130, 1157, 770, 395, 1154, 397, 2, 771, 130, 17, 514, 145, 386, 517, 258, 899, 5250, 273, 1538, 525, 386, 19, 1282, 147, 642]
private theorem ok9408 : verify 9408 rows9408 = true := by decide +kernel
private theorem block9408 {n : ℕ} (h₁ : 9408 ≤ n) (h₂ : n < 9488) : Goal n :=
  verify_sound ok9408 h₁ h₂

private def rows9488 : List ℕ := [1235, 514, 53, 1154, 3, 1538, 131, 2690, 11, 514, 139, 642, 259, 770, 2439, 1410, 3, 2, 131, 130, 5, 898, 3, 3714, 37, 258, 165, 1154, 261, 770, 259, 386, 31, 2, 159, 130, 387, 770, 89, 1922, 217, 258, 7, 3714, 13, 514, 141, 386, 517, 1538, 5, 1410, 133, 1026, 643, 642, 391, 4738, 3, 2434, 131, 514, 677, 1154, 389, 2818, 259, 1154, 41, 1794, 169, 642, 19, 770, 147, 1410, 3, 2818, 73, 1154]
private theorem ok9488 : verify 9488 rows9488 = true := by decide +kernel
private theorem block9488 {n : ℕ} (h₁ : 9488 ≤ n) (h₂ : n < 9568) : Goal n :=
  verify_sound ok9488 h₁ h₂

private def rows9568 : List ℕ := [5, 2, 133, 130, 7, 1282, 17, 1154, 3, 2, 131, 130, 61, 2, 189, 130, 259, 258, 391, 1922, 317, 2, 387, 130, 43, 1282, 171, 386, 53, 258, 181, 1410, 299, 2, 29, 130, 157, 2, 427, 130, 573, 258, 13, 1154, 3, 258, 7, 386, 135, 514, 269, 386, 59, 1538, 187, 1410, 397, 770, 387, 642, 315, 2, 3, 130, 131, 514, 443, 2050, 829, 2, 259, 130, 23, 898, 151, 386, 31, 258, 159, 1922]
private theorem ok9568 : verify 9568 rows9568 = true := by decide +kernel
private theorem block9568 {n : ℕ} (h₁ : 9568 ≤ n) (h₂ : n < 9648) : Goal n :=
  verify_sound ok9568 h₁ h₂

private def rows9648 : List ℕ := [279, 1026, 11, 386, 139, 898, 3, 2434, 131, 514, 5, 1410, 133, 770, 13, 3714, 141, 2, 3, 130, 5, 898, 7, 3842, 135, 258, 19, 642, 17, 1794, 145, 386, 387, 1026, 275, 1154, 273, 770, 23, 1154, 151, 2178, 3, 3074, 131, 514, 11, 1154, 139, 1538, 259, 1922, 407, 898, 267, 642, 89, 1282, 31, 1154, 159, 1026, 17, 1154, 145, 1282, 287, 2690, 11, 1026, 139, 2050, 415, 770, 523, 1410, 267, 2, 775, 130]
private theorem ok9648 : verify 9648 rows9648 = true := by decide +kernel
private theorem block9648 {n : ℕ} (h₁ : 9648 ≤ n) (h₂ : n < 9728) : Goal n :=
  verify_sound ok9648 h₁ h₂

private def rows9728 : List ℕ := [643, 898, 71, 1410, 199, 258, 37, 1154, 165, 2306, 327, 386, 913, 2178, 293, 1154, 455, 2, 771, 130, 5, 2178, 133, 3074, 1539, 258, 651, 1410, 3, 2, 5, 130, 11, 1282, 3, 642, 43, 258, 13, 5250, 141, 1666, 259, 386, 299, 514, 3, 2946, 29, 1538, 157, 2050, 3, 2, 131, 130, 285, 514, 517, 2946, 259, 258, 413, 1410, 555, 1666, 387, 386, 7, 1794, 135, 2434, 97, 770, 41, 3842, 169, 1026, 1539, 1922]
private theorem ok9728 : verify 9728 rows9728 = true := by decide +kernel
private theorem block9728 {n : ℕ} (h₁ : 9728 ≤ n) (h₂ : n < 9808) : Goal n :=
  verify_sound ok9728 h₁ h₂

private def rows9808 : List ℕ := [353, 2, 297, 130, 17, 770, 145, 1922, 3, 258, 131, 642, 273, 2, 781, 130, 259, 1026, 401, 1922, 609, 258, 31, 1154, 159, 2306, 647, 386, 771, 514, 287, 1922, 529, 2, 1027, 130, 13, 898, 141, 642, 1419, 258, 43, 1154, 171, 1666, 643, 386, 59, 2178, 187, 642, 903, 1026, 1155, 1154, 315, 2, 7, 130, 5, 2, 133, 130, 71, 258, 199, 1922, 261, 2, 555, 130, 327, 1282, 389, 386, 41, 258, 169, 1154]
private theorem ok9808 : verify 9808 rows9808 = true := by decide +kernel
private theorem block9808 {n : ℕ} (h₁ : 9808 ≤ n) (h₂ : n < 9888) : Goal n :=
  verify_sound ok9808 h₁ h₂

private def rows9888 : List ℕ := [683, 2, 1293, 130, 297, 514, 519, 3714, 13, 258, 5, 1410, 3, 1026, 19, 386, 147, 2, 3, 130, 131, 2178, 275, 1410, 389, 258, 259, 642, 23, 2, 151, 130, 47, 770, 175, 4482, 3, 258, 131, 642, 303, 898, 407, 386, 259, 514, 431, 1410, 645, 2, 5, 130, 19, 2, 3, 130, 131, 258, 61, 1154, 189, 2, 259, 130, 389, 898, 317, 386, 37, 258, 165, 6914, 3, 770, 23, 386, 7, 514, 135, 2690]
private theorem ok9888 : verify 9888 rows9888 = true := by decide +kernel
private theorem block9888 {n : ℕ} (h₁ : 9888 ≤ n) (h₂ : n < 9968) : Goal n :=
  verify_sound ok9888 h₁ h₂

private def rows9968 : List ℕ := [5, 514, 133, 1154, 3, 770, 131, 642, 261, 2, 391, 130, 11, 898, 17, 1154, 145, 258, 67, 642, 5, 2, 3, 130, 7, 770, 97, 1154, 3, 258, 5, 2050, 13]
private theorem ok9968 : verify 9968 rows9968 = true := by decide +kernel
private theorem block9968 {n : ℕ} (h₁ : 9968 ≤ n) (h₂ : n < 10001) : Goal n :=
  verify_sound ok9968 h₁ h₂

set_option maxHeartbeats 4000000 in
private theorem finiteRange : OMA.R_oeis_a282355_R1.H1 := by
  intro n hn hmax
  by_cases h5248 : n < 5248
  · by_cases h2848 : n < 2848
    · by_cases h1648 : n < 1648
      · by_cases h1088 : n < 1088
        · by_cases h768 : n < 768
          · by_cases h608 : n < 608
            · exact block528 (by omega) (by omega)
            · by_cases h688 : n < 688
              · exact block608 (by omega) (by omega)
              · exact block688 (by omega) (by omega)
          · by_cases h928 : n < 928
            · by_cases h848 : n < 848
              · exact block768 (by omega) (by omega)
              · exact block848 (by omega) (by omega)
            · by_cases h1008 : n < 1008
              · exact block928 (by omega) (by omega)
              · exact block1008 (by omega) (by omega)
        · by_cases h1328 : n < 1328
          · by_cases h1168 : n < 1168
            · exact block1088 (by omega) (by omega)
            · by_cases h1248 : n < 1248
              · exact block1168 (by omega) (by omega)
              · exact block1248 (by omega) (by omega)
          · by_cases h1488 : n < 1488
            · by_cases h1408 : n < 1408
              · exact block1328 (by omega) (by omega)
              · exact block1408 (by omega) (by omega)
            · by_cases h1568 : n < 1568
              · exact block1488 (by omega) (by omega)
              · exact block1568 (by omega) (by omega)
      · by_cases h2208 : n < 2208
        · by_cases h1888 : n < 1888
          · by_cases h1728 : n < 1728
            · exact block1648 (by omega) (by omega)
            · by_cases h1808 : n < 1808
              · exact block1728 (by omega) (by omega)
              · exact block1808 (by omega) (by omega)
          · by_cases h2048 : n < 2048
            · by_cases h1968 : n < 1968
              · exact block1888 (by omega) (by omega)
              · exact block1968 (by omega) (by omega)
            · by_cases h2128 : n < 2128
              · exact block2048 (by omega) (by omega)
              · exact block2128 (by omega) (by omega)
        · by_cases h2528 : n < 2528
          · by_cases h2368 : n < 2368
            · by_cases h2288 : n < 2288
              · exact block2208 (by omega) (by omega)
              · exact block2288 (by omega) (by omega)
            · by_cases h2448 : n < 2448
              · exact block2368 (by omega) (by omega)
              · exact block2448 (by omega) (by omega)
          · by_cases h2688 : n < 2688
            · by_cases h2608 : n < 2608
              · exact block2528 (by omega) (by omega)
              · exact block2608 (by omega) (by omega)
            · by_cases h2768 : n < 2768
              · exact block2688 (by omega) (by omega)
              · exact block2768 (by omega) (by omega)
    · by_cases h4048 : n < 4048
      · by_cases h3408 : n < 3408
        · by_cases h3088 : n < 3088
          · by_cases h2928 : n < 2928
            · exact block2848 (by omega) (by omega)
            · by_cases h3008 : n < 3008
              · exact block2928 (by omega) (by omega)
              · exact block3008 (by omega) (by omega)
          · by_cases h3248 : n < 3248
            · by_cases h3168 : n < 3168
              · exact block3088 (by omega) (by omega)
              · exact block3168 (by omega) (by omega)
            · by_cases h3328 : n < 3328
              · exact block3248 (by omega) (by omega)
              · exact block3328 (by omega) (by omega)
        · by_cases h3728 : n < 3728
          · by_cases h3568 : n < 3568
            · by_cases h3488 : n < 3488
              · exact block3408 (by omega) (by omega)
              · exact block3488 (by omega) (by omega)
            · by_cases h3648 : n < 3648
              · exact block3568 (by omega) (by omega)
              · exact block3648 (by omega) (by omega)
          · by_cases h3888 : n < 3888
            · by_cases h3808 : n < 3808
              · exact block3728 (by omega) (by omega)
              · exact block3808 (by omega) (by omega)
            · by_cases h3968 : n < 3968
              · exact block3888 (by omega) (by omega)
              · exact block3968 (by omega) (by omega)
      · by_cases h4608 : n < 4608
        · by_cases h4288 : n < 4288
          · by_cases h4128 : n < 4128
            · exact block4048 (by omega) (by omega)
            · by_cases h4208 : n < 4208
              · exact block4128 (by omega) (by omega)
              · exact block4208 (by omega) (by omega)
          · by_cases h4448 : n < 4448
            · by_cases h4368 : n < 4368
              · exact block4288 (by omega) (by omega)
              · exact block4368 (by omega) (by omega)
            · by_cases h4528 : n < 4528
              · exact block4448 (by omega) (by omega)
              · exact block4528 (by omega) (by omega)
        · by_cases h4928 : n < 4928
          · by_cases h4768 : n < 4768
            · by_cases h4688 : n < 4688
              · exact block4608 (by omega) (by omega)
              · exact block4688 (by omega) (by omega)
            · by_cases h4848 : n < 4848
              · exact block4768 (by omega) (by omega)
              · exact block4848 (by omega) (by omega)
          · by_cases h5088 : n < 5088
            · by_cases h5008 : n < 5008
              · exact block4928 (by omega) (by omega)
              · exact block5008 (by omega) (by omega)
            · by_cases h5168 : n < 5168
              · exact block5088 (by omega) (by omega)
              · exact block5168 (by omega) (by omega)
  · by_cases h7648 : n < 7648
    · by_cases h6448 : n < 6448
      · by_cases h5808 : n < 5808
        · by_cases h5488 : n < 5488
          · by_cases h5328 : n < 5328
            · exact block5248 (by omega) (by omega)
            · by_cases h5408 : n < 5408
              · exact block5328 (by omega) (by omega)
              · exact block5408 (by omega) (by omega)
          · by_cases h5648 : n < 5648
            · by_cases h5568 : n < 5568
              · exact block5488 (by omega) (by omega)
              · exact block5568 (by omega) (by omega)
            · by_cases h5728 : n < 5728
              · exact block5648 (by omega) (by omega)
              · exact block5728 (by omega) (by omega)
        · by_cases h6128 : n < 6128
          · by_cases h5968 : n < 5968
            · by_cases h5888 : n < 5888
              · exact block5808 (by omega) (by omega)
              · exact block5888 (by omega) (by omega)
            · by_cases h6048 : n < 6048
              · exact block5968 (by omega) (by omega)
              · exact block6048 (by omega) (by omega)
          · by_cases h6288 : n < 6288
            · by_cases h6208 : n < 6208
              · exact block6128 (by omega) (by omega)
              · exact block6208 (by omega) (by omega)
            · by_cases h6368 : n < 6368
              · exact block6288 (by omega) (by omega)
              · exact block6368 (by omega) (by omega)
      · by_cases h7008 : n < 7008
        · by_cases h6688 : n < 6688
          · by_cases h6528 : n < 6528
            · exact block6448 (by omega) (by omega)
            · by_cases h6608 : n < 6608
              · exact block6528 (by omega) (by omega)
              · exact block6608 (by omega) (by omega)
          · by_cases h6848 : n < 6848
            · by_cases h6768 : n < 6768
              · exact block6688 (by omega) (by omega)
              · exact block6768 (by omega) (by omega)
            · by_cases h6928 : n < 6928
              · exact block6848 (by omega) (by omega)
              · exact block6928 (by omega) (by omega)
        · by_cases h7328 : n < 7328
          · by_cases h7168 : n < 7168
            · by_cases h7088 : n < 7088
              · exact block7008 (by omega) (by omega)
              · exact block7088 (by omega) (by omega)
            · by_cases h7248 : n < 7248
              · exact block7168 (by omega) (by omega)
              · exact block7248 (by omega) (by omega)
          · by_cases h7488 : n < 7488
            · by_cases h7408 : n < 7408
              · exact block7328 (by omega) (by omega)
              · exact block7408 (by omega) (by omega)
            · by_cases h7568 : n < 7568
              · exact block7488 (by omega) (by omega)
              · exact block7568 (by omega) (by omega)
    · by_cases h8848 : n < 8848
      · by_cases h8208 : n < 8208
        · by_cases h7888 : n < 7888
          · by_cases h7728 : n < 7728
            · exact block7648 (by omega) (by omega)
            · by_cases h7808 : n < 7808
              · exact block7728 (by omega) (by omega)
              · exact block7808 (by omega) (by omega)
          · by_cases h8048 : n < 8048
            · by_cases h7968 : n < 7968
              · exact block7888 (by omega) (by omega)
              · exact block7968 (by omega) (by omega)
            · by_cases h8128 : n < 8128
              · exact block8048 (by omega) (by omega)
              · exact block8128 (by omega) (by omega)
        · by_cases h8528 : n < 8528
          · by_cases h8368 : n < 8368
            · by_cases h8288 : n < 8288
              · exact block8208 (by omega) (by omega)
              · exact block8288 (by omega) (by omega)
            · by_cases h8448 : n < 8448
              · exact block8368 (by omega) (by omega)
              · exact block8448 (by omega) (by omega)
          · by_cases h8688 : n < 8688
            · by_cases h8608 : n < 8608
              · exact block8528 (by omega) (by omega)
              · exact block8608 (by omega) (by omega)
            · by_cases h8768 : n < 8768
              · exact block8688 (by omega) (by omega)
              · exact block8768 (by omega) (by omega)
      · by_cases h9408 : n < 9408
        · by_cases h9088 : n < 9088
          · by_cases h8928 : n < 8928
            · exact block8848 (by omega) (by omega)
            · by_cases h9008 : n < 9008
              · exact block8928 (by omega) (by omega)
              · exact block9008 (by omega) (by omega)
          · by_cases h9248 : n < 9248
            · by_cases h9168 : n < 9168
              · exact block9088 (by omega) (by omega)
              · exact block9168 (by omega) (by omega)
            · by_cases h9328 : n < 9328
              · exact block9248 (by omega) (by omega)
              · exact block9328 (by omega) (by omega)
        · by_cases h9728 : n < 9728
          · by_cases h9568 : n < 9568
            · by_cases h9488 : n < 9488
              · exact block9408 (by omega) (by omega)
              · exact block9488 (by omega) (by omega)
            · by_cases h9648 : n < 9648
              · exact block9568 (by omega) (by omega)
              · exact block9648 (by omega) (by omega)
          · by_cases h9888 : n < 9888
            · by_cases h9808 : n < 9808
              · exact block9728 (by omega) (by omega)
              · exact block9808 (by omega) (by omega)
            · by_cases h9968 : n < 9968
              · exact block9888 (by omega) (by omega)
              · exact block9968 (by omega) (by omega)
end PrimeIndexedSums

theorem OMA.solution : OMA.R_oeis_a282355_R1.H1 := PrimeIndexedSums.finiteRange
