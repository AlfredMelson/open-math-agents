import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

/-! The 23-present, 17-absent case of reduction #51022. The two support
cases and the large binary factor approach are discussed in desk notes #277118
and #305493. The finite enumeration uses the support bounds of #42246.
The extra factor of two in the order argument follows NinthGrowth.extra_two
from reduction a7eb7fa09c. -/

/-! Finite support checker after removing the large binary root in the fixed-exponent-five branch.
The prime-support frontier is adapted from @aroth01 (#42246). The upper and lower abundance
tests use different constants because the magnitude of the removed root is not fixed. -/
namespace FrontierTrial

def trial (v : ℕ) : Bool :=
  if Nat.blt 47 v then Nat.blt 1 (Nat.gcd v 307444891294245705)
  else [3,5,7,11,13,17,19,23,29,31,37,41,43,47].any (fun q => v%q == 0 && Nat.blt q v)

theorem trial_prime {p : ℕ} (hp : p.Prime) : trial p = false := by
  unfold trial
  split
  next h =>
    have large : 47 < p := Nat.blt_eq.mp h
    have hnd : ¬ p ∣ 307444891294245705 := by
      rw [show (307444891294245705 : ℕ) = 3*5*7*11*13*17*19*23*29*31*37*41*43*47 by decide]
      intro hd
      simp only [hp.dvd_mul,or_assoc] at hd
      rcases hd with h3 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47
      · exact (Nat.not_le_of_lt (by omega : 3<p)) (Nat.le_of_dvd (by decide : 0<3) h3)
      · exact (Nat.not_le_of_lt (by omega : 5<p)) (Nat.le_of_dvd (by decide : 0<5) h5)
      · exact (Nat.not_le_of_lt (by omega : 7<p)) (Nat.le_of_dvd (by decide : 0<7) h7)
      · exact (Nat.not_le_of_lt (by omega : 11<p)) (Nat.le_of_dvd (by decide : 0<11) h11)
      · exact (Nat.not_le_of_lt (by omega : 13<p)) (Nat.le_of_dvd (by decide : 0<13) h13)
      · exact (Nat.not_le_of_lt (by omega : 17<p)) (Nat.le_of_dvd (by decide : 0<17) h17)
      · exact (Nat.not_le_of_lt (by omega : 19<p)) (Nat.le_of_dvd (by decide : 0<19) h19)
      · exact (Nat.not_le_of_lt (by omega : 23<p)) (Nat.le_of_dvd (by decide : 0<23) h23)
      · exact (Nat.not_le_of_lt (by omega : 29<p)) (Nat.le_of_dvd (by decide : 0<29) h29)
      · exact (Nat.not_le_of_lt (by omega : 31<p)) (Nat.le_of_dvd (by decide : 0<31) h31)
      · exact (Nat.not_le_of_lt (by omega : 37<p)) (Nat.le_of_dvd (by decide : 0<37) h37)
      · exact (Nat.not_le_of_lt (by omega : 41<p)) (Nat.le_of_dvd (by decide : 0<41) h41)
      · exact (Nat.not_le_of_lt (by omega : 43<p)) (Nat.le_of_dvd (by decide : 0<43) h43)
      · exact (Nat.not_le_of_lt (by omega : 47<p)) (Nat.le_of_dvd (by decide : 0<47) h47)
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).gcd_eq_one]
    decide
  next =>
    rw [List.any_eq_false]
    intro q hq hc
    have lower : ∀ q ∈ [3,5,7,11,13,17,19,23,29,31,37,41,43,47], 1 < q := by decide
    have hq1 := lower q hq
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega

end FrontierTrial

namespace OMA.FiveLargeRootFrontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  FrontierTrial.trial v ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (F.cap + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S F.cap

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 17169973579350260 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 17099604835172352 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) ≤ 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) * ∏ p ∈ P, (1 + 1 / (p : ℚ))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨FrontierTrial.trial_prime hp, ?_⟩
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < F.cap + 1 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : F.cap + 1 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact (not_lt_of_ge E) key

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 17169973579350260 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 17099604835172352 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 17169973579350260 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 17099604835172352 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 17169973579350260 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 17099604835172352 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    apply le_remaining _ hledB
    by_contra hbad
    exact hledB ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad))).trans (dvd_mul_right _ _))
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (17169973579350260 / 17099604835172352) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (17169973579350260 / 17099604835172352) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

end OMA.FiveLargeRootFrontier

namespace OMA.FiveLargeRootFrontier

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def multi (holes : List (List ℕ × ℕ)) (Y : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        dead X Y q || lowOkA O S Pi q ||
          multi holes Y f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        multi holes Y f X (2*N-1) O S Pi)

theorem multi_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      multi holes Y f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [multi] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold multi at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with (((hf|hu)|hl)|hhole)|both
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact multi_sound C holes Y hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · simp [live] at no
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine multi_sound C holes Y hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem multi_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : multi holes Y f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  multi_sound C holes Y hh f X N _ _ _ rfl rfl rfl chk

end OMA.FiveLargeRootFrontier

/-! The binary prime in the fixed exponent-five branch. The order lift follows `NinthGrowth.extra_two`. -/
namespace FiftyOneRootFloor

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

theorem extra_two {x a k : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hk : 2 ≤ k)
    (ha : 2^k ∣ a) (hroot : x ∣ 2^a+1) : 2^(k+2) ∣ x-1 := by
  let : Fact x.Prime := ⟨hx⟩
  obtain ⟨t,rfl⟩ := ha
  have hbase : (2 : ZMod x)^(2^k*t) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^(2^k*t)+1) x).mpr hroot
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hfirst : ((2 : ZMod x)^t)^(2^k) = -1 := by rw [←pow_mul,mul_comm t]; exact hbase
  have hd := dyadic_order hx2 hfirst
  have he : (8 : ℕ) ∣ x-1 :=
    (show (2:ℕ)^3 ∣ 2^(k+1) from pow_dvd_pow _ (by omega)).trans hd
  have hp2 := hx.two_le
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff hx2).mpr (Or.inl (by omega))
  have hv' : v^2 = (2 : ZMod x) := by simpa [pow_two] using hv.symm
  apply dyadic_order (k:=k+1) (w:=v^t) hx2
  rw [←pow_mul,show t*2^(k+1) = 2*(2^k*t) by rw [pow_succ]; ring,pow_mul,hv']
  exact hbase

theorem lifted {m q : ℕ} (hm : 2^33 ∣ m) (hq : q.Prime) (lo : 2^34+1 ≤ q) (seed : q ∣ 2^m+1) : 2^35 ∣ q-1 :=
  extra_two (k:=33) hq (by omega) (by decide) hm seed

theorem candidates {m q : ℕ} (hm : 2^33 ∣ m) (hq : q.Prime) (lo : 2^34+1 ≤ q)
    (h3 : 3 ∣ q+1) (seed : q ∣ 2^m+1) :
    q ∈ ([2027224563713,2748779069441,4294967296001,5119601016833,5841155522561,6150393167873,6768868458497,7799660609537,8624294330369,10479720202241,10685878632449,12025908428801,12232066859009,16561393893377,17076789968897,18519898980353,18726057410561,19035295055873,19756849561601,20581483282433,22643067584513,22746146799617,23364622090241,24807731101697,25632364822529,26456998543361,27281632264193,27384711479297,27797028339713,28930899705857,32332513804289,33466385170433,34187939676161,34703335751681,35012573396993,35424890257409,36455682408449,36661840838657,37177236914177,37486474559489,37589553774593,38723425140737,40785009442817,41197326303233,42846593744897,42949672960001,45732811767809,50474455662593,50577534877697,51608327028737,54185307406337,54803782696961,55525337202689,56040733278209,56556129353729,56865366999041,58926951301121,60163901882369,60266981097473,62328565399553,62534723829761,64493228916737,65008624992257,65936337928193,69234872811521] : List ℕ).toFinset ∨ 4096*2^34 ≤ q := by
  by_cases high : 4096*2^34 ≤ q
  · exact Or.inr high
  left
  rw [List.mem_toFinset]
  let targets : List ℕ := [2027224563713,2748779069441,4294967296001,5119601016833,5841155522561,6150393167873,6768868458497,7799660609537,8624294330369,10479720202241,10685878632449,12025908428801,12232066859009,16561393893377,17076789968897,18519898980353,18726057410561,19035295055873,19756849561601,20581483282433,22643067584513,22746146799617,23364622090241,24807731101697,25632364822529,26456998543361,27281632264193,27384711479297,27797028339713,28930899705857,32332513804289,33466385170433,34187939676161,34703335751681,35012573396993,35424890257409,36455682408449,36661840838657,37177236914177,37486474559489,37589553774593,38723425140737,40785009442817,41197326303233,42846593744897,42949672960001,45732811767809,50474455662593,50577534877697,51608327028737,54185307406337,54803782696961,55525337202689,56040733278209,56556129353729,56865366999041,58926951301121,60163901882369,60266981097473,62328565399553,62534723829761,64493228916737,65008624992257,65936337928193,69234872811521]
  change q ∈ targets
  obtain ⟨k,hk⟩ := lifted hm hq lo seed
  have qeq : q = 2^35*k+1 := by rw [←hk,Nat.sub_add_cancel hq.pos]
  let j := k/3
  have mod := Nat.mod_eq_zero_of_dvd h3
  rw [qeq, Nat.add_assoc, Nat.add_mod, Nat.mul_mod] at mod
  norm_num at mod
  have cert3 : ∀ r : Fin 3, (2*r.val%3 + 2)%3=0 → r.val=2 := by decide
  have reduced : (2*(k%3)%3 + 2)%3 = 0 := by
    simpa only [Nat.mul_mod_mod, Nat.mod_add_mod] using mod
  have rem := cert3 ⟨k%3,Nat.mod_lt k (by decide)⟩ reduced
  change k%3=2 at rem
  have rep : k=3*j+2 := by rw [←rem,Nat.add_comm]; exact (Nat.mod_add_div k 3).symm
  have eq : q = 2^34*(6*j+4)+1 := by rw [qeq,rep]; ring
  have jlim : j < 682 := by
    by_contra! large
    have b : 4096 ≤ 6*j+4 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 large) 4
    apply high
    rw [eq, Nat.mul_comm 4096 (2^34)]
    exact (Nat.mul_le_mul_left (2^34) b).trans (Nat.le_succ _)
  let ds : Array ℕ := #[17,7,5,13,166609,19,47,5,7,25247,257,37,5,29,43,7,13,5,11,0,131,108587,5,59,19,14747,0,5,23,7,31,35603,5,107,17,109,7,5,811,2213,11,0,5,7,283,77369,383,5,37,0,7,11,5,47,139,13,0,5,2659,0,17737,31,5,41113,7,0,89,5,13,53,71,7,5,11,23,0,83,5,7,173,57689,13,5,0,11,7,1867,5,309031,5303,199,463807,5,103,13,11,73,5,41,7,19,0,5,0,1229,2399,7,5,61,478207,66361,151,5,7,97,101,0,5,0,17,7,15809,5,31,4673,179,127,5,11,29,259429,661,5,13,7,211,17,5,19,11,107,7,5,23,109,2467,13,5,7,172441,11,131,5,17,31,7,4073,5,29,13,0,11,5,28559,157,0,23,5,1171,7,17,3631,5,349,4603,53,7,5,761,0,41,0,5,7,0,13,43,5,7727,23,7,0,5,139,11,19,37,5,13,0,59,293,5,4643,7,11,67,5,4547,430277,1249,7,5,467,19,1287173,11,5,7,0,0,17,5,1051,13,7,0,5,53,43,61,79,5,19,3943,23,607,5,11,7,0,47,5,491,89,29,7,5,0,11,13,227,5,7,311,17,0,5,23,59,7,1237,5,13,0,0,561797,5,113,0,37,11,5,67,7,4493,13,5,31,5867,0,7,5,71,683,3371,359,5,7,13,19,61,5,11,1553,7,119689,5,708493,103,163,44267,5,29,11,197,17,5,97,7,79,263,5,0,247547,11,7,5,59,41911,677,157,5,7,0,83,11,5,13,7237,7,0,5,89,53,47,0,5,149,0,17,13,5,0,7,431,211,5,11,409,23,7,5,0,13,0,1439,5,7,11,0,29,5,0,0,7,19,5,577,32779,11,31,5,23,17,0,620603,5,5447669,7,13,11,5,9001,4507,19,7,5,73,79,29,17,5,7,6397,0,23,5,563,0,7,43,5,11,19,97,13,5,17,2699,9181,1559,5,61,7,0,0,5,37,13,591863,7,5,19,311027,11,41,5,7,47,46771,3607,5,31,3137,7,11,5,1609,5577997,53,449,5,0,43,13,2741,5,29,7,6414073,331,5,10069,62057,37,7,5,11,17,229,19,5,7,31,23,4523,5,79,11,7,13,5,115343,61,4080239,17,5,157,137,11,4463,5,179,7,1962409,5477,5,23,0,0,7,5,17,113,31,71,5,7,19,0,719,5,849763,9733,7,29,5,41,6143,13,23,5,11,3947,105227,371389,5,19,7,738937,2352557,5,13,11,0,7,5,3833,37,43,0,5,7,23,11,13,5,0,251,7,67,5,0,17,4679,11,5,0,13,313,0,5,6553,7,167,19,5,1019,1660727,829,7,5,1123,29,311,37,5,7,379,47,0,5,43,83,7,401,5,17,11,23,31259,5,0,0,1487,138793,5,13,7,11,463,5,29,19,17,7,5,173,53,89,11,5,7,0,15937,0,5,67,503,7,1741,5,19,13,2917,43,5,55849,31,101,1493,5,11,7,0,23,5,1181,17,0,7,5,15973,11,157,149,5,7,0,13,453377,5,10979,941,7,17,5,421,23,31,19,5,13,25343,1667,11,5,6196079,7,4799,787,5,17,47,3469,7,5,1307,653,19,0,5,7,4831,67,619,5,11,13,7,31]
  have sieve : ∀ i : Fin 682, let p := 2^34*(6*i.val+4)+1; let d := ds[i.val]!;
      (2≤d ∧ d<p ∧ d∣p) ∨ p∈targets := by decide +kernel
  have hg := sieve ⟨j,jlim⟩
  change (2 ≤ ds[j]! ∧ ds[j]! < 2^34*(6*j+4)+1 ∧ ds[j]! ∣ 2^34*(6*j+4)+1) ∨ 2^34*(6*j+4)+1∈targets at hg
  rw [←eq] at hg
  rcases hg with h | h
  · exact ((Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1) hq).elim
  · exact h

end FiftyOneRootFloor

namespace FiftyOneSmallRoots
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

/-- Lucas certificate with all reductions on concrete exponents performed by the
bounded modular-power evaluator of the support checker. -/
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) (lim : p < 256^8) :
    let power := OMA.FiveLargeRootFrontier.powMod p 8 a
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  let _ : OMA.FiveLargeRootFrontier.Cfg := ⟨4, fun _ => true, fun _ _ => false⟩
  have natural {e : ℕ} (le : e ≤ p-1) : power e = a^e % p :=
    OMA.FiveLargeRootFrontier.powMod_eq p 8 a e (lt_of_le_of_lt le ((Nat.sub_le p 1).trans_lt lim))
  have cast_power {e : ℕ} (le : e ≤ p-1) : (power e : ZMod p) = (a : ZMod p)^e := by
    rw [natural le, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (le_refl (p-1))).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have le := Nat.div_le_self (p-1) q
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power le, h, Nat.cast_one]
    have hlt : power ((p-1)/q) < p := by rw [natural le]; exact Nat.mod_lt _ (by omega)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
private theorem prime118589 : Nat.Prime 118589 := by
  apply prime_of_cert 118589 2 [2, 2, 23, 1289] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime196201 : Nat.Prime 196201 := by
  apply prime_of_cert 196201 7 [2, 2, 2, 3, 3, 5, 5, 109] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime226397 : Nat.Prime 226397 := by
  apply prime_of_cert 226397 2 [2, 2, 56599] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime302833 : Nat.Prime 302833 := by
  apply prime_of_cert 302833 5 [2, 2, 2, 2, 3, 3, 3, 701] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime367841 : Nat.Prime 367841 := by
  apply prime_of_cert 367841 3 [2, 2, 2, 2, 2, 5, 11, 11, 19] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime528947 : Nat.Prime 528947 := by
  apply prime_of_cert 528947 2 [2, 11, 24043] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime569603 : Nat.Prime 569603 := by
  apply prime_of_cert 569603 5 [2, 11, 17, 1523] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime648293 : Nat.Prime 648293 := by
  apply prime_of_cert 648293 2 [2, 2, 41, 59, 67] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime855419 : Nat.Prime 855419 := by
  apply prime_of_cert 855419 2 [2, 19, 22511] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime1111333 : Nat.Prime 1111333 := by
  apply prime_of_cert 1111333 5 [2, 2, 3, 37, 2503] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime1177207 : Nat.Prime 1177207 := by
  apply prime_of_cert 1177207 3 [2, 3, 196201] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime196201
set_option maxRecDepth 12000 in
private theorem prime1296587 : Nat.Prime 1296587 := by
  apply prime_of_cert 1296587 2 [2, 648293] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num1
  · exact prime648293
set_option maxRecDepth 12000 in
private theorem prime1386283 : Nat.Prime 1386283 := by
  apply prime_of_cert 1386283 2 [2, 3, 17, 13591] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime1659451 : Nat.Prime 1659451 := by
  apply prime_of_cert 1659451 2 [2, 3, 5, 5, 13, 23, 37] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime4163699 : Nat.Prime 4163699 := by
  apply prime_of_cert 4163699 2 [2, 7, 11, 19, 1423] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime8902657 : Nat.Prime 8902657 := by
  apply prime_of_cert 8902657 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 23] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime35610629 : Nat.Prime 35610629 := by
  apply prime_of_cert 35610629 2 [2, 2, 8902657] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime8902657
set_option maxRecDepth 12000 in
private theorem prime71221259 : Nat.Prime 71221259 := by
  apply prime_of_cert 71221259 2 [2, 35610629] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num1
  · exact prime35610629
set_option maxRecDepth 12000 in
private theorem prime112795393 : Nat.Prime 112795393 := by
  apply prime_of_cert 112795393 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 227, 647] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime220698103 : Nat.Prime 220698103 := by
  apply prime_of_cert 220698103 5 [2, 3, 43, 855419] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime855419
set_option maxRecDepth 12000 in
private theorem prime676772359 : Nat.Prime 676772359 := by
  apply prime_of_cert 676772359 3 [2, 3, 112795393] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime112795393
set_option maxRecDepth 12000 in
private theorem prime684919943 : Nat.Prime 684919943 := by
  apply prime_of_cert 684919943 5 [2, 7, 7, 19, 367841] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime367841
set_option maxRecDepth 12000 in
private theorem prime733868243 : Nat.Prime 733868243 := by
  apply prime_of_cert 733868243 2 [2, 283, 1296587] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime1296587
set_option maxRecDepth 12000 in
private theorem prime2136637771 : Nat.Prime 2136637771 := by
  apply prime_of_cert 2136637771 3 [2, 3, 5, 71221259] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime71221259
set_option maxRecDepth 12000 in
private theorem prime4855358267 : Nat.Prime 4855358267 := by
  apply prime_of_cert 4855358267 2 [2, 11, 220698103] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime220698103
set_option maxRecDepth 12000 in
private theorem prime12366186031 : Nat.Prime 12366186031 := by
  apply prime_of_cert 12366186031 3 [2, 3, 3, 3, 5, 11, 4163699] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime4163699
set_option maxRecDepth 12000 in
private theorem prime188576692739 : Nat.Prime 188576692739 := by
  apply prime_of_cert 188576692739 2 [2, 7, 8117, 1659451] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime1659451
set_option maxRecDepth 12000 in
private theorem prime282036185771 : Nat.Prime 282036185771 := by
  apply prime_of_cert 282036185771 2 [2, 5, 47, 67, 1801, 4973] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime290295738263 : Nat.Prime 290295738263 := by
  apply prime_of_cert 290295738263 5 [2, 131, 997, 1111333] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime1111333
set_option maxRecDepth 12000 in
private theorem prime548550209033 : Nat.Prime 548550209033 := by
  apply prime_of_cert 548550209033 3 [2, 2, 2, 7, 53, 157, 1177207] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime1177207
set_option maxRecDepth 12000 in
private theorem prime1057516391993 : Nat.Prime 1057516391993 := by
  apply prime_of_cert 1057516391993 3 [2, 2, 2, 193, 684919943] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime684919943
set_option maxRecDepth 12000 in
private theorem prime1128144743083 : Nat.Prime 1128144743083 := by
  apply prime_of_cert 1128144743083 3 [2, 3, 3, 7, 229, 2729, 14327] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
set_option maxRecDepth 12000 in
private theorem prime1132916928967 : Nat.Prime 1132916928967 := by
  apply prime_of_cert 1132916928967 3 [2, 3, 3, 3, 31, 676772359] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime676772359
set_option maxRecDepth 12000 in
private theorem prime1699375393451 : Nat.Prime 1699375393451 := by
  apply prime_of_cert 1699375393451 6 [2, 5, 5, 7, 4855358267] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime4855358267
set_option maxRecDepth 12000 in
private theorem prime3086649830059 : Nat.Prime 3086649830059 := by
  apply prime_of_cert 3086649830059 3 [2, 3, 701, 733868243] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime733868243
set_option maxRecDepth 12000 in
private theorem prime4134621850283 : Nat.Prime 4134621850283 := by
  apply prime_of_cert 4134621850283 2 [2, 7, 11, 118589, 226397] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime118589
  · exact prime226397
set_option maxRecDepth 12000 in
private theorem prime6797501573803 : Nat.Prime 6797501573803 := by
  apply prime_of_cert 6797501573803 2 [2, 3, 1132916928967] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime1132916928967
set_option maxRecDepth 12000 in
private theorem prime9030884567723 : Nat.Prime 9030884567723 := by
  apply prime_of_cert 9030884567723 2 [2, 223, 38281, 528947] (by decide) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime528947

private theorem ternary_cap {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P)
    (E : (2^a+1)*(1+3^5)*(∏p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    ¬3^6 ∣ ∏p∈P,(p+1) := by
  intro budget
  have rhs := (Dvd.dvd.mul_left budget ((2^a+1)*(1+3^5)))
  rw [E] at rhs
  have exp : 3^5*3 ∣ 3^5*(2^(a+1)*∏p∈P,p) := by
    rw [show 3^5*(2^(a+1)*∏p∈P,p)=2^(a+1)*3^5*(∏p∈P,p) by ring]
    exact rhs
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) exp
  rcases Nat.prime_three.dvd_mul.mp hd with h | h
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  · obtain ⟨q,hm,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hm).1).mp dv) ▸ hm)

private structure Law (P : Finset ℕ) : Prop where
  step {p c : ℕ} : p∈P → c.Prime → c≠2 → c≠3 → c∣p+1 → c∈P
  collision {p q c : ℕ} : p∈P → q∈P → c.Prime → c≠2 → c≠3 →
    c∣p+1 → c∣q+1 → p≠q → False
  square {p c : ℕ} : p∈P → c.Prime → c≠2 → c≠3 → c*c∣p+1 → False
  reserved {p : ℕ} : p∈P → 61∣p+1 → False
  no17 : 17∉P
  budget (B : Finset ℕ) : (∀p∈B,p∈P) → 3^6∣∏p∈B,(p+1) → False
  fixed : ∀p∈({5,7,11,13,19,23,31,61}:Finset ℕ), p∈P

private theorem impossible118 {P : Finset ℕ} (L : Law P) (hq : 2027224563713∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible160 {P : Finset ℕ} (L : Law P) (hq : 2748779069441∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible250 {P : Finset ℕ} (L : Law P) (hq : 4294967296001∈P) : False := by
  have h347 : 347∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h29 : 29∈P := L.step h347 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {4294967296001, 23, 11, 5, 347, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h347
    · exact h29
  · decide +kernel

private theorem impossible298 {P : Finset ℕ} (L : Law P) (hq : 5119601016833∈P) : False := by
  have h12366186031 : 12366186031∈P := L.step hq prime12366186031 (by decide) (by decide) (by decide)
  have h29 : 29∈P := L.step h12366186031 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {5119601016833, 23, 11, 5, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h29
  · decide +kernel

private theorem impossible340 {P : Finset ℕ} (L : Law P) (hq : 5841155522561∈P) : False := by
  have h2609 : 2609∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {5841155522561, 23, 11, 5, 2609}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h2609
  · decide +kernel

private theorem impossible358 {P : Finset ℕ} (L : Law P) (hq : 6150393167873∈P) : False := by
  have h11159 : 11159∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {6150393167873, 23, 11, 5, 11159}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h11159
  · decide +kernel

private theorem impossible394 {P : Finset ℕ} (L : Law P) (hq : 6768868458497∈P) : False := by
  have h1128144743083 : 1128144743083∈P := L.step hq prime1128144743083 (by decide) (by decide) (by decide)
  have h282036185771 : 282036185771∈P := L.step h1128144743083 prime282036185771 (by decide) (by decide) (by decide)
  have h2136637771 : 2136637771∈P := L.step h282036185771 prime2136637771 (by decide) (by decide) (by decide)
  have h131 : 131∈P := L.step h2136637771 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=11) h131 h282036185771 (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible454 {P : Finset ℕ} (L : Law P) (hq : 7799660609537∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible502 {P : Finset ℕ} (L : Law P) (hq : 8624294330369∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible610 {P : Finset ℕ} (L : Law P) (hq : 10479720202241∈P) : False := by
  have h41 : 41∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h41 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible622 {P : Finset ℕ} (L : Law P) (hq : 10685878632449∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible700 {P : Finset ℕ} (L : Law P) (hq : 12025908428801∈P) : False := by
  have h431 : 431∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {12025908428801, 23, 11, 431}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact h431
  · decide +kernel

private theorem impossible712 {P : Finset ℕ} (L : Law P) (hq : 12232066859009∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible964 {P : Finset ℕ} (L : Law P) (hq : 16561393893377∈P) : False := by
  apply L.budget {16561393893377, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
  · decide +kernel

private theorem impossible994 {P : Finset ℕ} (L : Law P) (hq : 17076789968897∈P) : False := by
  have h17 : 17∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.no17 h17

private theorem impossible1078 {P : Finset ℕ} (L : Law P) (hq : 18519898980353∈P) : False := by
  have h3086649830059 : 3086649830059∈P := L.step hq prime3086649830059 (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h3086649830059 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1090 {P : Finset ℕ} (L : Law P) (hq : 18726057410561∈P) : False := by
  have h1459 : 1459∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h1459 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1108 {P : Finset ℕ} (L : Law P) (hq : 19035295055873∈P) : False := by
  have h1057516391993 : 1057516391993∈P := L.step hq prime1057516391993 (by decide) (by decide) (by decide)
  apply L.budget {19035295055873, 23, 11, 5, 1057516391993}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h1057516391993
  · decide +kernel

private theorem impossible1150 {P : Finset ℕ} (L : Law P) (hq : 19756849561601∈P) : False := by
  have h179 : 179∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {19756849561601, 23, 11, 5, 179}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h179
  · decide +kernel

private theorem impossible1198 {P : Finset ℕ} (L : Law P) (hq : 20581483282433∈P) : False := by
  have h17 : 17∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.no17 h17

private theorem impossible1318 {P : Finset ℕ} (L : Law P) (hq : 22643067584513∈P) : False := by
  have h290295738263 : 290295738263∈P := L.step hq prime290295738263 (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h290295738263 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1324 {P : Finset ℕ} (L : Law P) (hq : 22746146799617∈P) : False := by
  have h29 : 29∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {22746146799617, 23, 11, 5, 29}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h29
  · decide +kernel

private theorem impossible1360 {P : Finset ℕ} (L : Law P) (hq : 23364622090241∈P) : False := by
  exact L.collision (c:=31) (L.fixed 61 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1444 {P : Finset ℕ} (L : Law P) (hq : 24807731101697∈P) : False := by
  have h4134621850283 : 4134621850283∈P := L.step hq prime4134621850283 (by decide) (by decide) (by decide)
  have h449 : 449∈P := L.step h4134621850283 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {24807731101697, 23, 11, 5, 449}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h449
  · decide +kernel

private theorem impossible1492 {P : Finset ℕ} (L : Law P) (hq : 25632364822529∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1540 {P : Finset ℕ} (L : Law P) (hq : 26456998543361∈P) : False := by
  have h9241 : 9241∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h4621 : 4621∈P := L.step h9241 (by norm_num1) (by decide) (by decide) (by decide)
  have h2311 : 2311∈P := L.step h4621 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.square (c:=17) h2311 (by norm_num1) (by decide) (by decide) (by decide)

private theorem impossible1588 {P : Finset ℕ} (L : Law P) (hq : 27281632264193∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1594 {P : Finset ℕ} (L : Law P) (hq : 27384711479297∈P) : False := by
  have h41 : 41∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {27384711479297, 23, 11, 5, 41}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h41
  · decide +kernel

private theorem impossible1618 {P : Finset ℕ} (L : Law P) (hq : 27797028339713∈P) : False := by
  have h2179 : 2179∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h2179 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1684 {P : Finset ℕ} (L : Law P) (hq : 28930899705857∈P) : False := by
  have h53 : 53∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {28930899705857, 23, 53}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact h53
  · decide +kernel

private theorem impossible1882 {P : Finset ℕ} (L : Law P) (hq : 32332513804289∈P) : False := by
  apply L.budget {32332513804289, 23, 11}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
  · decide +kernel

private theorem impossible1948 {P : Finset ℕ} (L : Law P) (hq : 33466385170433∈P) : False := by
  have h569603 : 569603∈P := L.step hq prime569603 (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h569603 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible1990 {P : Finset ℕ} (L : Law P) (hq : 34187939676161∈P) : False := by
  apply L.budget {34187939676161, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
  · decide +kernel

private theorem impossible2020 {P : Finset ℕ} (L : Law P) (hq : 34703335751681∈P) : False := by
  have h29 : 29∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h29 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2038 {P : Finset ℕ} (L : Law P) (hq : 35012573396993∈P) : False := by
  have h96911 : 96911∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {35012573396993, 23, 11, 5, 96911}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h96911
  · decide +kernel

private theorem impossible2062 {P : Finset ℕ} (L : Law P) (hq : 35424890257409∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2122 {P : Finset ℕ} (L : Law P) (hq : 36455682408449∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2134 {P : Finset ℕ} (L : Law P) (hq : 36661840838657∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2164 {P : Finset ℕ} (L : Law P) (hq : 37177236914177∈P) : False := by
  have h659 : 659∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h659 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2182 {P : Finset ℕ} (L : Law P) (hq : 37486474559489∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2188 {P : Finset ℕ} (L : Law P) (hq : 37589553774593∈P) : False := by
  have h1223 : 1223∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {37589553774593, 23, 11, 1223}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact h1223
  · decide +kernel

private theorem impossible2254 {P : Finset ℕ} (L : Law P) (hq : 38723425140737∈P) : False := by
  have h271 : 271∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h17 : 17∈P := L.step h271 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.no17 h17

private theorem impossible2374 {P : Finset ℕ} (L : Law P) (hq : 40785009442817∈P) : False := by
  have h6797501573803 : 6797501573803∈P := L.step hq prime6797501573803 (by decide) (by decide) (by decide)
  have h1699375393451 : 1699375393451∈P := L.step h6797501573803 prime1699375393451 (by decide) (by decide) (by decide)
  have h40009 : 40009∈P := L.step h1699375393451 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h40009 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2398 {P : Finset ℕ} (L : Law P) (hq : 41197326303233∈P) : False := by
  have h2819 : 2819∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h2819 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2494 {P : Finset ℕ} (L : Law P) (hq : 42846593744897∈P) : False := by
  have h677 : 677∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {42846593744897, 23, 11, 5, 677}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h677
  · decide +kernel

private theorem impossible2500 {P : Finset ℕ} (L : Law P) (hq : 42949672960001∈P) : False := by
  have h1386283 : 1386283∈P := L.step hq prime1386283 (by decide) (by decide) (by decide)
  have h113 : 113∈P := L.step h1386283 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=19) h113 hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2662 {P : Finset ℕ} (L : Law P) (hq : 45732811767809∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2938 {P : Finset ℕ} (L : Law P) (hq : 50474455662593∈P) : False := by
  have h79 : 79∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h79 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible2944 {P : Finset ℕ} (L : Law P) (hq : 50577534877697∈P) : False := by
  have h2347 : 2347∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h587 : 587∈P := L.step h2347 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {50577534877697, 23, 11, 5, 587}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h587
  · decide +kernel

private theorem impossible3004 {P : Finset ℕ} (L : Law P) (hq : 51608327028737∈P) : False := by
  have h101 : 101∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h17 : 17∈P := L.step h101 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.no17 h17

private theorem impossible3154 {P : Finset ℕ} (L : Law P) (hq : 54185307406337∈P) : False := by
  have h9030884567723 : 9030884567723∈P := L.step hq prime9030884567723 (by decide) (by decide) (by decide)
  apply L.budget {54185307406337, 23, 11, 9030884567723}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact h9030884567723
  · decide +kernel

private theorem impossible3190 {P : Finset ℕ} (L : Law P) (hq : 54803782696961∈P) : False := by
  have h3557 : 3557∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h593 : 593∈P := L.step h3557 (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {54803782696961, 23, 11, 593}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact h593
  · decide +kernel

private theorem impossible3232 {P : Finset ℕ} (L : Law P) (hq : 55525337202689∈P) : False := by
  apply L.budget {55525337202689, 23, 11, 5}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
  · decide +kernel

private theorem impossible3262 {P : Finset ℕ} (L : Law P) (hq : 56040733278209∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3292 {P : Finset ℕ} (L : Law P) (hq : 56556129353729∈P) : False := by
  exact L.collision (c:=5) (L.fixed 19 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3310 {P : Finset ℕ} (L : Law P) (hq : 56865366999041∈P) : False := by
  exact L.collision (c:=7) (L.fixed 13 (by decide)) hq (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3430 {P : Finset ℕ} (L : Law P) (hq : 58926951301121∈P) : False := by
  have h302833 : 302833∈P := L.step hq prime302833 (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h302833 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3502 {P : Finset ℕ} (L : Law P) (hq : 60163901882369∈P) : False := by
  apply L.budget {60163901882369, 23}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
  · decide +kernel

private theorem impossible3508 {P : Finset ℕ} (L : Law P) (hq : 60266981097473∈P) : False := by
  have h11353 : 11353∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h11353 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3628 {P : Finset ℕ} (L : Law P) (hq : 62328565399553∈P) : False := by
  have h66697 : 66697∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  have h33349 : 33349∈P := L.step h66697 (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=5) h33349 (L.fixed 19 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3640 {P : Finset ℕ} (L : Law P) (hq : 62534723829761∈P) : False := by
  have h548550209033 : 548550209033∈P := L.step hq prime548550209033 (by decide) (by decide) (by decide)
  apply L.budget {62534723829761, 23, 11, 5, 548550209033}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h548550209033
  · decide +kernel

private theorem impossible3754 {P : Finset ℕ} (L : Law P) (hq : 64493228916737∈P) : False := by
  have h188576692739 : 188576692739∈P := L.step hq prime188576692739 (by decide) (by decide) (by decide)
  apply L.budget {64493228916737, 23, 11, 188576692739}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact h188576692739
  · decide +kernel

private theorem impossible3784 {P : Finset ℕ} (L : Law P) (hq : 65008624992257∈P) : False := by
  have h31079 : 31079∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h31079 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem impossible3838 {P : Finset ℕ} (L : Law P) (hq : 65936337928193∈P) : False := by
  have h557 : 557∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  apply L.budget {65936337928193, 23, 11, 5, 557}
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hq
    · exact (L.fixed 23 (by decide))
    · exact (L.fixed 11 (by decide))
    · exact (L.fixed 5 (by decide))
    · exact h557
  · decide +kernel

private theorem impossible4030 {P : Finset ℕ} (L : Law P) (hq : 69234872811521∈P) : False := by
  have h3359 : 3359∈P := L.step hq (by norm_num1) (by decide) (by decide) (by decide)
  exact L.collision (c:=7) h3359 (L.fixed 13 (by decide)) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem eliminate {a q : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (h17 : 17∉P)
    (fixed : ∀p∈({5,7,11,13,19,23,31,61}:Finset ℕ), p∈P)
    (E : (2^a+1)*(1+3^5)*(∏p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) (hq : q∈P) :
    q∉([2027224563713, 2748779069441, 4294967296001, 5119601016833, 5841155522561, 6150393167873, 6768868458497, 7799660609537, 8624294330369, 10479720202241, 10685878632449, 12025908428801, 12232066859009, 16561393893377, 17076789968897, 18519898980353, 18726057410561, 19035295055873, 19756849561601, 20581483282433, 22643067584513, 22746146799617, 23364622090241, 24807731101697, 25632364822529, 26456998543361, 27281632264193, 27384711479297, 27797028339713, 28930899705857, 32332513804289, 33466385170433, 34187939676161, 34703335751681, 35012573396993, 35424890257409, 36455682408449, 36661840838657, 37177236914177, 37486474559489, 37589553774593, 38723425140737, 40785009442817, 41197326303233, 42846593744897, 42949672960001, 45732811767809, 50474455662593, 50577534877697, 51608327028737, 54185307406337, 54803782696961, 55525337202689, 56040733278209, 56556129353729, 56865366999041, 58926951301121, 60163901882369, 60266981097473, 62328565399553, 62534723829761, 64493228916737, 65008624992257, 65936337928193, 69234872811521] : List ℕ).toFinset := by
  obtain ⟨s1,_,s3,_,_,s6,_,kfree⟩ := facts hp (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have excl {p : ℕ} (h : p≠3) : p∉({3}:Finset ℕ) := fun m => h (Finset.mem_singleton.mp m)
  have L : Law P := {
    step := fun {p c} h hc h2 h3 hd => s1 c hc h2 (excl h3) p h hd
    collision := fun {p q c} h1 h2 hc c2 c3 d1 d2 ne =>
      ne (s3 c hc c2 (excl c3) p h1 q h2 d1 d2)
    square := fun {p c} h hc h2 h3 => s6 c hc h2 (excl h3) p h
    reserved := fun {p} h => kfree 61 (by decide) (by decide) (by decide) (by decide) p h
    no17 := h17
    budget := fun B sub h => ternary_cap hp h3 E
      (h.trans (Finset.prod_dvd_prod_of_subset B P (fun p:ℕ => p+1) sub))
    fixed := fixed }
  intro hc; rw [List.mem_toFinset] at hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact impossible118 L hq
  · exact impossible160 L hq
  · exact impossible250 L hq
  · exact impossible298 L hq
  · exact impossible340 L hq
  · exact impossible358 L hq
  · exact impossible394 L hq
  · exact impossible454 L hq
  · exact impossible502 L hq
  · exact impossible610 L hq
  · exact impossible622 L hq
  · exact impossible700 L hq
  · exact impossible712 L hq
  · exact impossible964 L hq
  · exact impossible994 L hq
  · exact impossible1078 L hq
  · exact impossible1090 L hq
  · exact impossible1108 L hq
  · exact impossible1150 L hq
  · exact impossible1198 L hq
  · exact impossible1318 L hq
  · exact impossible1324 L hq
  · exact impossible1360 L hq
  · exact impossible1444 L hq
  · exact impossible1492 L hq
  · exact impossible1540 L hq
  · exact impossible1588 L hq
  · exact impossible1594 L hq
  · exact impossible1618 L hq
  · exact impossible1684 L hq
  · exact impossible1882 L hq
  · exact impossible1948 L hq
  · exact impossible1990 L hq
  · exact impossible2020 L hq
  · exact impossible2038 L hq
  · exact impossible2062 L hq
  · exact impossible2122 L hq
  · exact impossible2134 L hq
  · exact impossible2164 L hq
  · exact impossible2182 L hq
  · exact impossible2188 L hq
  · exact impossible2254 L hq
  · exact impossible2374 L hq
  · exact impossible2398 L hq
  · exact impossible2494 L hq
  · exact impossible2500 L hq
  · exact impossible2662 L hq
  · exact impossible2938 L hq
  · exact impossible2944 L hq
  · exact impossible3004 L hq
  · exact impossible3154 L hq
  · exact impossible3190 L hq
  · exact impossible3232 L hq
  · exact impossible3262 L hq
  · exact impossible3292 L hq
  · exact impossible3310 L hq
  · exact impossible3430 L hq
  · exact impossible3502 L hq
  · exact impossible3508 L hq
  · exact impossible3628 L hq
  · exact impossible3640 L hq
  · exact impossible3754 L hq
  · exact impossible3784 L hq
  · exact impossible3838 L hq
  · exact impossible4030 L hq
end FiftyOneSmallRoots

namespace ZeroBudgetRoot
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem ordinary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=5) :
    let P := (n.primeFactors.erase 2).erase 3
    (∀ p ∈ P, p.Prime ∧ p≠2) ∧ 3∉P ∧
    (∀ q : ℕ, q.Prime → q≠2 → q≠3 → (q∈P ↔ q∣n)) ∧
    (2^(padicValNat 2 n)+1)*(1+3^5)*(∏ p∈P,(p+1)) =
      2^(padicValNat 2 n+1)*3^5*(∏ p∈P,p) := by
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun hh =>
      h3 ((hu r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have eq : (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by ext p; simp [and_comm]
  rw [eq] at hp E
  refine ⟨hp, Finset.notMem_erase _ _, ?_, E⟩
  intro q hq q2 q3
  simp [Nat.mem_primeFactors,hq,hn0,q2,q3]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
theorem frontier {a R : ℕ} {P : Finset ℕ} (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (h3 : 3∉P) (hr : R∈P) (large : 2^46≤R) (modR : R%3=2)
    (bin : R∣2^a+1)
    (E : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    let T := P.erase R
    (∀p∈T,p.Prime ∧ p≠2) ∧ 3∉T ∧
    (2^a+1)*244*(∏p∈T,(p+1)) ≤ 2^(a+1)*243*(∏p∈T,p) ∧
    (2 : ℚ) ≤ (1+1/(2:ℚ)^a)*(244*(2^46+1)/(243*(2:ℚ)^46))*(∏p∈T,(1+1/(p:ℚ))) ∧
    (¬3^5 ∣ ∏p∈T,(p+1)) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈T, c∣p+1 → c∈T) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀p∈T, ∀q∈T, c∣p+1 → c∣q+1 → p=q) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀p∈T, ¬c*c∣p+1) ∧
    (∀p∈T,¬61∣p+1) := by
  let T := P.erase R
  have sub : T ⊆ P := Finset.erase_subset _ _
  have hpT (p : ℕ) (h : p∈T) := hp p (sub h)
  have pos : 0<R := by omega
  have n3 : ∀ {p : ℕ}, p≠3 → p∉({3}:Finset ℕ) := fun h eq => h (Finset.mem_singleton.mp eq)
  obtain ⟨s1,_,s3,binfree,_,s6,_,kernelFree⟩ := facts hp (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have free := binfree R (hp R hr).1 (hp R hr).2 (n3 (fun h => h3 (h ▸ hr))) bin
  have eq : (R+1)*((2^a+1)*244*(∏p∈T,(p+1))) = R*(2^(a+1)*243*(∏p∈T,p)) := by
    have e := E
    rw [←Finset.mul_prod_erase P (fun p : ℕ => p+1) hr, ←Finset.mul_prod_erase P (fun p : ℕ => p) hr] at e
    change (2^a+1)*244*((R+1)*(∏p∈T,(p+1))) = 2^(a+1)*243*(R*(∏p∈T,p)) at e
    linear_combination e
  have lower : (2^a+1)*244*(∏p∈T,(p+1)) ≤ 2^(a+1)*243*(∏p∈T,p) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ (R+1)*((2^a+1)*244*(∏p∈T,(p+1))) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := eq
  refine ⟨hpT,fun h => h3 (sub h),lower,?_,?_,?_,?_,?_,?_⟩
  · have er : ((R:ℚ)+1)*(((2:ℚ)^a+1)*244*(∏p∈T,((p:ℚ)+1))) =
        R*((2:ℚ)^(a+1)*243*(∏p∈T,(p:ℚ))) := by
      have cast := congrArg (Nat.cast : ℕ → ℚ) eq
      push_cast at cast
      exact cast
    have pp : 0 < ∏p∈T,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast (hpT p h).1.pos
    have wt : (∏p∈T,(1+1/(p:ℚ))) = (∏p∈T,((p:ℚ)+1))/(∏p∈T,(p:ℚ)) := by
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p h
      have : (0:ℚ)<p := by exact_mod_cast (hpT p h).1.pos
      field_simp
    have rpos : (0:ℚ)<R := by exact_mod_cast pos
    have pe : (2:ℚ) = (1+1/(2:ℚ)^a)*(244/243)*(((R:ℚ)+1)/R)*(∏p∈T,(1+1/(p:ℚ))) := by
      rw [wt]
      rw [pow_succ] at er
      field_simp
      linarith
    have LR : (2:ℚ)^46 ≤ R := by exact_mod_cast (show 2^46≤R by omega)
    have cap : ((R:ℚ)+1)/R ≤ ((2:ℚ)^46+1)/2^46 :=
      (div_le_div_iff₀ rpos (by norm_num)).mpr (by nlinarith only [LR])
    have a0 : 0 ≤ 1+1/(2:ℚ)^a := by positivity
    have t0 : 0 ≤ ∏p∈T,(1+1/(p:ℚ)) := Finset.prod_nonneg fun p h => by positivity
    calc
      _ = _ := pe
      _ ≤ (1+1/(2:ℚ)^a)*(244/243)*(((2:ℚ)^46+1)/2^46)*(∏p∈T,(1+1/(p:ℚ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (mul_nonneg a0 (by norm_num))) t0
      _ = _ := by ring
  · intro hT
    have next : 3∣R+1 := by omega
    have budget : 3^6 ∣ ∏p∈P,(p+1) := by
      rw [←Finset.mul_prod_erase P (fun p : ℕ => p+1) hr]
      have hd : (3:ℕ)*3^5 ∣ (R+1)*(∏p∈T,(p+1)) := Nat.mul_dvd_mul next hT
      exact hd
    have rhs := (Dvd.dvd.mul_left budget ((2^a+1)*(1+3^5)))
    rw [E] at rhs
    have exp : 3^5*3 ∣ 3^5*(2^(a+1)*∏p∈P,p) := by
      rw [show 3^5*(2^(a+1)*∏p∈P,p)=2^(a+1)*3^5*(∏p∈P,p) by ring]
      exact rhs
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) exp
    rcases Nat.prime_three.dvd_mul.mp d with h | h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · obtain ⟨q,hm,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hm).1).mp hd) ▸ hm)
  · intro c hc h2 hc3 p hh hd
    apply Finset.mem_erase.mpr
    refine ⟨?_, s1 c hc h2 (n3 hc3) p (sub hh) hd⟩
    rintro rfl
    exact free p (sub hh) hd
  · exact fun c hc h2 h3' p hh q hq => s3 c hc h2 (n3 h3') p (sub hh) q (sub hq)
  · exact fun c hc h2 h3' p hh => s6 c hc h2 (n3 h3') p (sub hh)
  · exact fun p hh => kernelFree 61 (by decide) (by decide) (by decide) (by decide) p (sub hh)

end ZeroBudgetRoot

namespace OMA.FiveLargeRootFrontier.TwoBudget37

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]
def yInitial : List ℕ := [3,17]
def x27 : List ℕ := [131071, 8191, 1471, 1117, 191, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c27 : multi [] yInitial 1000 x27 131072 (opens x27) (succProd x27) x27.prod = true := by decide +kernel

theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c27

def x1926 : List ℕ := [8191, 367, 257, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1926 : multi [] yInitial 1000 x1926 8192 (opens x1926) (succProd x1926) x1926.prod = true := by decide +kernel

theorem d1926 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1926 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c1926

def x1272 : List ℕ := [367, 257, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1272 : multi [(x1926,8192)] yInitial 1000 x1272 2937 (opens x1272) (succProd x1272) x1272.prod = true := by decide +kernel

theorem d1272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1272 yInitial 2937 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d1926 C) _ _ _ c1272

def x4460 : List ℕ := [4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4460 : multi [] yInitial 1000 x4460 16777085 (opens x4460) (succProd x4460) x4460.prod = true := by decide +kernel

theorem d4460 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4460 yInitial 16777085 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c4460

def x4205 : List ℕ := [131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4205 : multi [(x4460,16777085)] yInitial 1000 x4205 524285 (opens x4205) (succProd x4205) x4205.prod = true := by decide +kernel

theorem d4205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4205 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4460 C) _ _ _ c4205

def x3651 : List ℕ := [9343, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3651 : multi [(x4205,524285)] yInitial 1000 x3651 74745 (opens x3651) (succProd x3651) x3651.prod = true := by decide +kernel

theorem d3651 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3651 yInitial 74745 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4205 C) _ _ _ c3651

def x6847 : List ℕ := [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6847 : multi [] yInitial 1000 x6847 16777089 (opens x6847) (succProd x6847) x6847.prod = true := by decide +kernel

theorem d6847 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6847 yInitial 16777089 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c6847

def x6658 : List ℕ := [16381, 8191, 733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6658 : multi [(x6847,16777089)] yInitial 1000 x6658 16382 (opens x6658) (succProd x6658) x6658.prod = true := by decide +kernel

theorem d6658 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6658 yInitial 16382 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d6847 C) _ _ _ c6658

def x2976 : List ℕ := [733, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2976 : multi [(x3651,74745), (x6658,16382)] yInitial 1000 x2976 2933 (opens x2976) (succProd x2976) x2976.prod = true := by decide +kernel

theorem d2976 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2976 yInitial 2933 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d3651 C
    · exact d6658 C) _ _ _ c2976

def x8674 : List ℕ := [1663, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c8674 : multi [] yInitial 1000 x8674 3327 (opens x8674) (succProd x8674) x8674.prod = true := by decide +kernel

theorem d8674 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8674 yInitial 3327 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c8674

def x9472 : List ℕ := [7591, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c9472 : multi [] yInitial 1000 x9472 7592 (opens x9472) (succProd x9472) x9472.prod = true := by decide +kernel

theorem d9472 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9472 yInitial 7592 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c9472

def x10779 : List ℕ := [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c10779 : multi [] yInitial 1000 x10779 65525 (opens x10779) (succProd x10779) x10779.prod = true := by decide +kernel

theorem d10779 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10779 yInitial 65525 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c10779

def x11880 : List ℕ := [24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c11880 : multi [] yInitial 1000 x11880 24482 (opens x11880) (succProd x11880) x11880.prod = true := by decide +kernel

theorem d11880 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11880 yInitial 24482 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c11880

def x10215 : List ℕ := [8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c10215 : multi [(x10779,65525), (x11880,24482)] yInitial 1000 x10215 8192 (opens x10215) (succProd x10215) x10215.prod = true := by decide +kernel

theorem d10215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10215 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d10779 C
    · exact d11880 C) _ _ _ c10215

def x13262 : List ℕ := [12241, 11743, 9343, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c13262 : multi [] yInitial 1000 x13262 97929 (opens x13262) (succProd x13262) x13262.prod = true := by decide +kernel

theorem d13262 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13262 yInitial 97929 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c13262

def x15000 : List ℕ := [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c15000 : multi [] yInitial 1000 x15000 50213 (opens x15000) (succProd x15000) x15000.prod = true := by decide +kernel

theorem d15000 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15000 yInitial 50213 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c15000

def x14324 : List ℕ := [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c14324 : multi [(x15000,50213)] yInitial 1000 x14324 8192 (opens x14324) (succProd x14324) x14324.prod = true := by decide +kernel

theorem d14324 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14324 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d15000 C) _ _ _ c14324

def x16755 : List ℕ := [12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c16755 : multi [] yInitial 1000 x16755 12242 (opens x16755) (succProd x16755) x16755.prod = true := by decide +kernel

theorem d16755 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16755 yInitial 12242 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c16755

def x17986 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17986 : multi [] yInitial 1000 x17986 12534735 (opens x17986) (succProd x17986) x17986.prod = true := by decide +kernel

theorem d17986 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17986 yInitial 12534735 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c17986

def x17823 : List ℕ := [16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17823 : multi [(x17986,12534735)] yInitial 1000 x17823 65525 (opens x17823) (succProd x17823) x17823.prod = true := by decide +kernel

theorem d17823 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17823 yInitial 65525 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d17986 C) _ _ _ c17823

def x14322 : List ℕ := [6121, 3061, 1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c14322 : multi [(x14324,8192), (x16755,12242), (x17823,65525)] yInitial 1000 x14322 6122 (opens x14322) (succProd x14322) x14322.prod = true := by decide +kernel

theorem d14322 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14322 yInitial 6122 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d14324 C
    · exact d16755 C
    · exact d17823 C) _ _ _ c14322

def x8592 : List ℕ := [1531, 383, 367, 73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c8592 : multi [(x8674,3327), (x9472,7592), (x10215,8192), (x13262,97929), (x14322,6122)] yInitial 1000 x8592 1532 (opens x8592) (succProd x8592) x8592.prod = true := by decide +kernel

theorem d8592 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8592 yInitial 1532 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d8674 C
    · exact d9472 C
    · exact d10215 C
    · exact d13262 C
    · exact d14322 C) _ _ _ c8592

def x11 : List ℕ := [73, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c11 : multi [(x27,131072), (x1272,2937), (x2976,2933), (x8592,1532)] yInitial 1000 x11 147 (opens x11) (succProd x11) x11.prod = true := by decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 yInitial 147 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d27 C
    · exact d1272 C
    · exact d2976 C
    · exact d8592 C) _ _ _ c11

def x20853 : List ℕ := [3181, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c20853 : multi [] yInitial 1000 x20853 101793 (opens x20853) (succProd x20853) x20853.prod = true := by decide +kernel

theorem d20853 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20853 yInitial 101793 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c20853

def x22247 : List ℕ := [7621, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c22247 : multi [] yInitial 1000 x22247 121937 (opens x22247) (succProd x22247) x22247.prod = true := by decide +kernel

theorem d22247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22247 yInitial 121937 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c22247

def x24232 : List ℕ := [131071, 108631, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c24232 : multi [] yInitial 1000 x24232 524285 (opens x24232) (succProd x24232) x24232.prod = true := by decide +kernel

theorem d24232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24232 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c24232

def x24223 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c24223 : multi [(x24232,524285)] yInitial 1000 x24223 108632 (opens x24223) (succProd x24223) x24223.prod = true := by decide +kernel

theorem d24223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24223 yInitial 108632 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d24232 C) _ _ _ c24223

def x26681 : List ℕ := [131071, 121951, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c26681 : multi [] yInitial 1000 x26681 524285 (opens x26681) (succProd x26681) x26681.prod = true := by decide +kernel

theorem d26681 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26681 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c26681

def x28266 : List ℕ := [121951, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c28266 : multi [] yInitial 1000 x28266 243903 (opens x28266) (succProd x28266) x28266.prod = true := by decide +kernel

theorem d28266 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28266 yInitial 243903 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c28266

def x29172 : List ℕ := [524287, 132071, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29172 : multi [] yInitial 1000 x29172 524288 (opens x29172) (succProd x29172) x29172.prod = true := by decide +kernel

theorem d29172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29172 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c29172

def x31368 : List ℕ := [195071, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c31368 : multi [] yInitial 1000 x31368 390143 (opens x31368) (succProd x31368) x31368.prod = true := by decide +kernel

theorem d31368 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31368 yInitial 390143 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c31368

def x33254 : List ℕ := [1048573, 524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c33254 : multi [] yInitial 1000 x33254 1048574 (opens x33254) (succProd x33254) x33254.prod = true := by decide +kernel

theorem d33254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33254 yInitial 1048574 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c33254

def x32487 : List ℕ := [196583, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c32487 : multi [(x33254,1048574)] yInitial 1000 x32487 196584 (opens x32487) (succProd x32487) x32487.prod = true := by decide +kernel

theorem d32487 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32487 yInitial 196584 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d33254 C) _ _ _ c32487

def x34781 : List ℕ := [16777183, 524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34781 : multi [] yInitial 1000 x34781 16777184 (opens x34781) (succProd x34781) x34781.prod = true := by decide +kernel

theorem d34781 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34781 yInitial 16777184 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c34781

def x34501 : List ℕ := [262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34501 : multi [(x34781,16777184)] yInitial 1000 x34501 524223 (opens x34501) (succProd x34501) x34501.prod = true := by decide +kernel

theorem d34501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34501 yInitial 524223 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d34781 C) _ _ _ c34501

def x36591 : List ℕ := [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c36591 : multi [] yInitial 1000 x36591 4193789 (opens x36591) (succProd x36591) x36591.prod = true := by decide +kernel

theorem d36591 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36591 yInitial 4193789 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c36591

def x36156 : List ℕ := [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c36156 : multi [(x36591,4193789)] yInitial 1000 x36156 372872 (opens x36156) (succProd x36156) x36156.prod = true := by decide +kernel

theorem d36156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36156 yInitial 372872 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d36591 C) _ _ _ c36156

def x38042 : List ℕ := [1048447, 524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c38042 : multi [] yInitial 1000 x38042 1048448 (opens x38042) (succProd x38042) x38042.prod = true := by decide +kernel

theorem d38042 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38042 yInitial 1048448 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c38042

def x39963 : List ℕ := [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c39963 : multi [] yInitial 1000 x39963 1048574 (opens x39963) (succProd x39963) x39963.prod = true := by decide +kernel

theorem d39963 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39963 yInitial 1048574 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c39963

def x39164 : List ℕ := [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c39164 : multi [(x39963,1048574)] yInitial 1000 x39164 524288 (opens x39164) (succProd x39164) x39164.prod = true := by decide +kernel

theorem d39164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39164 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d39963 C) _ _ _ c39164

def x34239 : List ℕ := [210943, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c34239 : multi [(x34501,524223), (x36156,372872), (x38042,1048448), (x39164,524288)] yInitial 1000 x34239 210944 (opens x34239) (succProd x34239) x34239.prod = true := by decide +kernel

theorem d34239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34239 yInitial 210944 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d34501 C
    · exact d36156 C
    · exact d38042 C
    · exact d39164 C) _ _ _ c34239

def x41713 : List ℕ := [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41713 : multi [] yInitial 1000 x41713 2097149 (opens x41713) (succProd x41713) x41713.prod = true := by decide +kernel

theorem d41713 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41713 yInitial 2097149 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c41713

def x41459 : List ℕ := [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41459 : multi [(x41713,2097149)] yInitial 1000 x41459 372872 (opens x41459) (succProd x41459) x41459.prod = true := by decide +kernel

theorem d41459 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41459 yInitial 372872 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d41713 C) _ _ _ c41459

def x44169 : List ℕ := [524287, 407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c44169 : multi [] yInitial 1000 x44169 524288 (opens x44169) (succProd x44169) x44169.prod = true := by decide +kernel

theorem d44169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44169 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c44169

def x45354 : List ℕ := [786431, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c45354 : multi [] yInitial 1000 x45354 786432 (opens x45354) (succProd x45354) x45354.prod = true := by decide +kernel

theorem d45354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45354 yInitial 786432 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c45354

def x46145 : List ℕ := [1397761, 1209631, 1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c46145 : multi [] yInitial 1000 x46145 1397762 (opens x46145) (succProd x46145) x46145.prod = true := by decide +kernel

theorem d46145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46145 yInitial 1397762 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c46145

def x45066 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c45066 : multi [(x45354,786432), (x46145,1397762)] yInitial 1000 x45066 524288 (opens x45066) (succProd x45066) x45066.prod = true := by decide +kernel

theorem d45066 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45066 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d45354 C
    · exact d46145 C) _ _ _ c45066

def x47683 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c47683 : multi [] yInitial 1000 x47683 524223 (opens x47683) (succProd x47683) x47683.prod = true := by decide +kernel

theorem d47683 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47683 yInitial 524223 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c47683

def x41458 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c41458 : multi [(x41459,372872), (x44169,524288), (x45066,524288), (x47683,524223)] yInitial 1000 x41458 262112 (opens x41458) (succProd x41458) x41458.prod = true := by decide +kernel

theorem d41458 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41458 yInitial 262112 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d41459 C
    · exact d44169 C
    · exact d45066 C
    · exact d47683 C) _ _ _ c41458

def x48415 : List ℕ := [745741, 524287, 407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48415 : multi [] yInitial 1000 x48415 745742 (opens x48415) (succProd x48415) x48415.prod = true := by decide +kernel

theorem d48415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48415 yInitial 745742 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c48415

def x48412 : List ℕ := [372871, 131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48412 : multi [(x48415,745742)] yInitial 1000 x48412 372872 (opens x48412) (succProd x48412) x48412.prod = true := by decide +kernel

theorem d48412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48412 yInitial 372872 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d48415 C) _ _ _ c48412

def x48411 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c48411 : multi [(x48412,372872)] yInitial 1000 x48411 262143 (opens x48411) (succProd x48411) x48411.prod = true := by decide +kernel

theorem d48411 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48411 yInitial 262143 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d48412 C) _ _ _ c48411

def x29122 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29122 : multi [(x29172,524288), (x31368,390143), (x32487,196584), (x34239,210944), (x41458,262112), (x48411,262143)] yInitial 1000 x29122 131072 (opens x29122) (succProd x29122) x29122.prod = true := by decide +kernel

theorem d29122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29122 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d29172 C
    · exact d31368 C
    · exact d32487 C
    · exact d34239 C
    · exact d41458 C
    · exact d48411 C) _ _ _ c29122

def x52190 : List ℕ := [210943, 8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c52190 : multi [] yInitial 1000 x52190 210944 (opens x52190) (succProd x52190) x52190.prod = true := by decide +kernel

theorem d52190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52190 yInitial 210944 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c52190

def x29121 : List ℕ := [8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c29121 : multi [(x29122,131072), (x52190,210944)] yInitial 1000 x29121 131057 (opens x29121) (succProd x29121) x29121.prod = true := by decide +kernel

theorem d29121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29121 yInitial 131057 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d29122 C
    · exact d52190 C) _ _ _ c29121

def x23081 : List ℕ := [8191, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c23081 : multi [(x24223,108632), (x26681,524285), (x28266,243903), (x29121,131057)] yInitial 1000 x23081 65529 (opens x23081) (succProd x23081) x23081.prod = true := by decide +kernel

theorem d23081 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23081 yInitial 65529 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d24223 C
    · exact d26681 C
    · exact d28266 C
    · exact d29121 C) _ _ _ c23081

def x54953 : List ℕ := [75181, 37591, 11743, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c54953 : multi [] yInitial 1000 x54953 75182 (opens x54953) (succProd x54953) x54953.prod = true := by decide +kernel

theorem d54953 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54953 yInitial 75182 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c54953

def x54409 : List ℕ := [11743, 5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c54409 : multi [(x54953,75182)] yInitial 1000 x54409 23487 (opens x54409) (succProd x54409) x54409.prod = true := by decide +kernel

theorem d54409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54409 yInitial 23487 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d54953 C) _ _ _ c54409

def x22235 : List ℕ := [5503, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c22235 : multi [(x22247,121937), (x23081,65529), (x54409,23487)] yInitial 1000 x22235 5504 (opens x22235) (succProd x22235) x22235.prod = true := by decide +kernel

theorem d22235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22235 yInitial 5504 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22247 C
    · exact d23081 C
    · exact d54409 C) _ _ _ c22235

def x56929 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c56929 : multi [] yInitial 1000 x56929 16775153 (opens x56929) (succProd x56929) x56929.prod = true := by decide +kernel

theorem d56929 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56929 yInitial 16775153 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c56929

def x57828 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c57828 : multi [] yInitial 1000 x57828 16777169 (opens x57828) (succProd x57828) x57828.prod = true := by decide +kernel

theorem d57828 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57828 yInitial 16777169 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c57828

def x59263 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c59263 : multi [] yInitial 1000 x59263 3145215 (opens x59263) (succProd x59263) x59263.prod = true := by decide +kernel

theorem d59263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59263 yInitial 3145215 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c59263

def x58780 : List ℕ := [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c58780 : multi [(x59263,3145215)] yInitial 1000 x58780 1048575 (opens x58780) (succProd x58780) x58780.prod = true := by decide +kernel

theorem d58780 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58780 yInitial 1048575 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d59263 C) _ _ _ c58780

def x56915 : List ℕ := [131071, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c56915 : multi [(x56929,16775153), (x57828,16777169), (x58780,1048575)] yInitial 1000 x56915 524285 (opens x56915) (succProd x56915) x56915.prod = true := by decide +kernel

theorem d56915 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56915 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d56929 C
    · exact d57828 C
    · exact d58780 C) _ _ _ c56915

def x61414 : List ℕ := [210943, 37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c61414 : multi [] yInitial 1000 x61414 210944 (opens x61414) (succProd x61414) x61414.prod = true := by decide +kernel

theorem d61414 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61414 yInitial 210944 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c61414

def x56743 : List ℕ := [37591, 8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c56743 : multi [(x56915,524285), (x61414,210944)] yInitial 1000 x56743 75183 (opens x56743) (succProd x56743) x56743.prod = true := by decide +kernel

theorem d56743 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56743 yInitial 75183 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d56915 C
    · exact d61414 C) _ _ _ c56743

def x62819 : List ℕ := [8191, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c62819 : multi [] yInitial 1000 x62819 65529 (opens x62819) (succProd x62819) x62819.prod = true := by decide +kernel

theorem d62819 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62819 yInitial 65529 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c62819

def x63558 : List ℕ := [131071, 24571, 9397, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c63558 : multi [] yInitial 1000 x63558 262143 (opens x63558) (succProd x63558) x63558.prod = true := by decide +kernel

theorem d63558 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63558 yInitial 262143 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c63558

def x65554 : List ℕ := [524287, 131071, 49141, 24571, 11743, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c65554 : multi [] yInitial 1000 x65554 524288 (opens x65554) (succProd x65554) x65554.prod = true := by decide +kernel

theorem d65554 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65554 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c65554

def x64702 : List ℕ := [131071, 49141, 24571, 11743, 6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c64702 : multi [(x65554,524288)] yInitial 1000 x64702 131072 (opens x64702) (succProd x64702) x64702.prod = true := by decide +kernel

theorem d64702 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64702 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d65554 C) _ _ _ c64702

def x66746 : List ℕ := [6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c66746 : multi [] yInitial 1000 x66746 12287 (opens x66746) (succProd x66746) x66746.prod = true := by decide +kernel

theorem d66746 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66746 yInitial 12287 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c66746

def x56570 : List ℕ := [6143, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c56570 : multi [(x56743,75183), (x62819,65529), (x63558,262143), (x64702,131072), (x66746,12287)] yInitial 1000 x56570 6144 (opens x56570) (succProd x56570) x56570.prod = true := by decide +kernel

theorem d56570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56570 yInitial 6144 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d56743 C
    · exact d62819 C
    · exact d63558 C
    · exact d64702 C
    · exact d66746 C) _ _ _ c56570

def x67574 : List ℕ := [26161, 8191, 7103, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c67574 : multi [] yInitial 1000 x67574 26162 (opens x67574) (succProd x67574) x67574.prod = true := by decide +kernel

theorem d67574 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67574 yInitial 26162 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c67574

def x68510 : List ℕ := [56821, 28411, 8191, 7103, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c68510 : multi [] yInitial 1000 x68510 227285 (opens x68510) (succProd x68510) x68510.prod = true := by decide +kernel

theorem d68510 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68510 yInitial 227285 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c68510

def x69547 : List ℕ := [210943, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c69547 : multi [] yInitial 1000 x69547 210944 (opens x69547) (succProd x69547) x69547.prod = true := by decide +kernel

theorem d69547 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69547 yInitial 210944 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c69547

def x69545 : List ℕ := [28411, 8191, 7103, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c69545 : multi [(x69547,210944)] yInitial 1000 x69545 113645 (opens x69545) (succProd x69545) x69545.prod = true := by decide +kernel

theorem d69545 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69545 yInitial 113645 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d69547 C) _ _ _ c69545

def x71958 : List ℕ := [15241, 8191, 7621, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c71958 : multi [] yInitial 1000 x71958 487713 (opens x71958) (succProd x71958) x71958.prod = true := by decide +kernel

theorem d71958 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71958 yInitial 487713 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c71958

def x73013 : List ℕ := [131071, 16381, 8191, 7621, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c73013 : multi [] yInitial 1000 x73013 16777089 (opens x73013) (succProd x73013) x73013.prod = true := by decide +kernel

theorem d73013 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73013 yInitial 16777089 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c73013

def x74404 : List ℕ := [243871, 16381, 8191, 7621, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c74404 : multi [] yInitial 1000 x74404 243872 (opens x74404) (succProd x74404) x74404.prod = true := by decide +kernel

theorem d74404 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74404 yInitial 243872 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c74404

def x72923 : List ℕ := [16381, 8191, 7621, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c72923 : multi [(x73013,16777089), (x74404,243872)] yInitial 1000 x72923 131049 (opens x72923) (succProd x72923) x72923.prod = true := by decide +kernel

theorem d72923 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72923 yInitial 131049 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d73013 C
    · exact d74404 C) _ _ _ c72923

def x76545 : List ℕ := [131071, 13183, 8807, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c76545 : multi [] yInitial 1000 x76545 524285 (opens x76545) (succProd x76545) x76545.prod = true := by decide +kernel

theorem d76545 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76545 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c76545

def x78324 : List ℕ := [210943, 131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c78324 : multi [] yInitial 1000 x78324 210944 (opens x78324) (succProd x78324) x78324.prod = true := by decide +kernel

theorem d78324 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78324 yInitial 210944 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c78324

def x78323 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c78323 : multi [(x78324,210944)] yInitial 1000 x78323 131072 (opens x78323) (succProd x78323) x78323.prod = true := by decide +kernel

theorem d78323 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78323 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d78324 C) _ _ _ c78323

def x76502 : List ℕ := [8807, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c76502 : multi [(x76545,524285), (x78323,131072)] yInitial 1000 x76502 8808 (opens x76502) (succProd x76502) x76502.prod = true := by decide +kernel

theorem d76502 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76502 yInitial 8808 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d76545 C
    · exact d78323 C) _ _ _ c76502

def x80147 : List ℕ := [131071, 11743, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c80147 : multi [] yInitial 1000 x80147 1048569 (opens x80147) (succProd x80147) x80147.prod = true := by decide +kernel

theorem d80147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80147 yInitial 1048569 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c80147

def x80920 : List ℕ := [11743, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c80920 : multi [] yInitial 1000 x80920 187889 (opens x80920) (succProd x80920) x80920.prod = true := by decide +kernel

theorem d80920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80920 yInitial 187889 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c80920

def x84156 : List ℕ := [524221, 262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c84156 : multi [] yInitial 1000 x84156 524222 (opens x84156) (succProd x84156) x84156.prod = true := by decide +kernel

theorem d84156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84156 yInitial 524222 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c84156

def x83422 : List ℕ := [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c83422 : multi [(x84156,524222)] yInitial 1000 x83422 262112 (opens x83422) (succProd x83422) x83422.prod = true := by decide +kernel

theorem d83422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83422 yInitial 262112 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d84156 C) _ _ _ c83422

def x82936 : List ℕ := [131071, 13183, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c82936 : multi [(x83422,262112)] yInitial 1000 x82936 131072 (opens x82936) (succProd x82936) x82936.prod = true := by decide +kernel

theorem d82936 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82936 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d83422 C) _ _ _ c82936

def x86467 : List ℕ := [131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c86467 : multi [] yInitial 1000 x86467 524285 (opens x86467) (succProd x86467) x86467.prod = true := by decide +kernel

theorem d86467 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86467 yInitial 524285 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c86467

def x87349 : List ℕ := [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c87349 : multi [] yInitial 1000 x87349 300687 (opens x87349) (succProd x87349) x87349.prod = true := by decide +kernel

theorem d87349 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87349 yInitial 300687 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c87349

def x89024 : List ℕ := [53147, 18793, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c89024 : multi [] yInitial 1000 x89024 106295 (opens x89024) (succProd x89024) x89024.prod = true := by decide +kernel

theorem d89024 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89024 yInitial 106295 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c89024

def x90496 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c90496 : multi [] yInitial 1000 x90496 75173 (opens x90496) (succProd x90496) x90496.prod = true := by decide +kernel

theorem d90496 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90496 yInitial 75173 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c90496

def x88419 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c88419 : multi [(x89024,106295), (x90496,75173)] yInitial 1000 x88419 37587 (opens x88419) (succProd x88419) x88419.prod = true := by decide +kernel

theorem d88419 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88419 yInitial 37587 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d89024 C
    · exact d90496 C) _ _ _ c88419

def x80118 : List ℕ := [9397, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c80118 : multi [(x80147,1048569), (x80920,187889), (x82936,131072), (x86467,524285), (x87349,300687), (x88419,37587)] yInitial 1000 x80118 9398 (opens x80118) (succProd x80118) x80118.prod = true := by decide +kernel

theorem d80118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80118 yInitial 9398 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d80147 C
    · exact d80920 C
    · exact d82936 C
    · exact d86467 C
    · exact d87349 C
    · exact d88419 C) _ _ _ c80118

def x91740 : List ℕ := [524287, 262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c91740 : multi [] yInitial 1000 x91740 2097149 (opens x91740) (succProd x91740) x91740.prod = true := by decide +kernel

theorem d91740 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91740 yInitial 2097149 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c91740

def x91566 : List ℕ := [11743, 9887, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c91566 : multi [(x91740,2097149)] yInitial 1000 x91566 93945 (opens x91566) (succProd x91566) x91566.prod = true := by decide +kernel

theorem d91566 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91566 yInitial 93945 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d91740 C) _ _ _ c91566

def x93499 : List ℕ := [33023, 13183, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c93499 : multi [] yInitial 1000 x93499 66047 (opens x93499) (succProd x93499) x93499.prod = true := by decide +kernel

theorem d93499 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93499 yInitial 66047 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c93499

def x95244 : List ℕ := [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c95244 : multi [] yInitial 1000 x95244 1048574 (opens x95244) (succProd x95244) x95244.prod = true := by decide +kernel

theorem d95244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95244 yInitial 1048574 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c95244

def x94565 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c94565 : multi [(x95244,1048574)] yInitial 1000 x94565 524288 (opens x94565) (succProd x94565) x94565.prod = true := by decide +kernel

theorem d94565 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94565 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d95244 C) _ _ _ c94565

def x94312 : List ℕ := [37591, 13183, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c94312 : multi [(x94565,524288)] yInitial 1000 x94312 75183 (opens x94312) (succProd x94312) x94312.prod = true := by decide +kernel

theorem d94312 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94312 yInitial 75183 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d94565 C) _ _ _ c94312

def x93496 : List ℕ := [13183, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c93496 : multi [(x93499,66047), (x94312,75183)] yInitial 1000 x93496 26367 (opens x93496) (succProd x93496) x93496.prod = true := by decide +kernel

theorem d93496 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93496 yInitial 26367 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d93499 C
    · exact d94312 C) _ _ _ c93496

def x100691 : List ℕ := [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c100691 : multi [] yInitial 1000 x100691 563664 (opens x100691) (succProd x100691) x100691.prod = true := by decide +kernel

theorem d100691 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100691 yInitial 563664 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c100691

def x100437 : List ℕ := [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c100437 : multi [(x100691,563664)] yInitial 1000 x100437 524288 (opens x100437) (succProd x100437) x100437.prod = true := by decide +kernel

theorem d100437 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100437 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d100691 C) _ _ _ c100437

def x99453 : List ℕ := [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c99453 : multi [(x100437,524288)] yInitial 1000 x99453 131072 (opens x99453) (succProd x99453) x99453.prod = true := by decide +kernel

theorem d99453 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99453 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d100437 C) _ _ _ c99453

def x98835 : List ℕ := [37591, 16381, 11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c98835 : multi [(x99453,131072)] yInitial 1000 x98835 37592 (opens x98835) (succProd x98835) x98835.prod = true := by decide +kernel

theorem d98835 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98835 yInitial 37592 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d99453 C) _ _ _ c98835

def x93492 : List ℕ := [11743, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c93492 : multi [(x93496,26367), (x98835,37592)] yInitial 1000 x93492 11744 (opens x93492) (succProd x93492) x93492.prod = true := by decide +kernel

theorem d93492 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93492 yInitial 11744 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d93496 C
    · exact d98835 C) _ _ _ c93492

def x103119 : List ℕ := [13183, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c103119 : multi [] yInitial 1000 x103119 13184 (opens x103119) (succProd x103119) x103119.prod = true := by decide +kernel

theorem d103119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103119 yInitial 13184 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c103119

def x103948 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c103948 : multi [] yInitial 1000 x103948 524288 (opens x103948) (succProd x103948) x103948.prod = true := by decide +kernel

theorem d103948 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103948 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c103948

def x76501 : List ℕ := [8191, 367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c76501 : multi [(x76502,8808), (x80118,9398), (x91566,93945), (x93492,11744), (x103119,13184), (x103948,524288)] yInitial 1000 x76501 8192 (opens x76501) (succProd x76501) x76501.prod = true := by decide +kernel

theorem d76501 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76501 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d76502 C
    · exact d80118 C
    · exact d91566 C
    · exact d93492 C
    · exact d103119 C
    · exact d103948 C) _ _ _ c76501

def x56569 : List ℕ := [367, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c56569 : multi [(x56570,6144), (x67574,26162), (x68510,227285), (x69545,113645), (x71958,487713), (x72923,131049), (x76501,8192)] yInitial 1000 x56569 5873 (opens x56569) (succProd x56569) x56569.prod = true := by decide +kernel

theorem d56569 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56569 yInitial 5873 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d56570 C
    · exact d67574 C
    · exact d68510 C
    · exact d69545 C
    · exact d71958 C
    · exact d72923 C
    · exact d76501 C) _ _ _ c56569

def x106778 : List ℕ := [3181, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c106778 : multi [] yInitial 1000 x106778 12725 (opens x106778) (succProd x106778) x106778.prod = true := by decide +kernel

theorem d106778 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106778 yInitial 12725 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c106778

def x108380 : List ℕ := [524287, 262111, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c108380 : multi [] yInitial 1000 x108380 524288 (opens x108380) (succProd x108380) x108380.prod = true := by decide +kernel

theorem d108380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108380 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c108380

def x107861 : List ℕ := [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107861 : multi [(x108380,524288)] yInitial 1000 x107861 131072 (opens x107861) (succProd x107861) x107861.prod = true := by decide +kernel

theorem d107861 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107861 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d108380 C) _ _ _ c107861

def x109569 : List ℕ := [98047, 9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c109569 : multi [] yInitial 1000 x109569 98048 (opens x109569) (succProd x109569) x109569.prod = true := by decide +kernel

theorem d109569 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109569 yInitial 98048 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c109569

def x107640 : List ℕ := [9397, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107640 : multi [(x107861,131072), (x109569,98048)] yInitial 1000 x107640 75177 (opens x107640) (succProd x107640) x107640.prod = true := by decide +kernel

theorem d107640 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107640 yInitial 75177 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d107861 C
    · exact d109569 C) _ _ _ c107640

def x112080 : List ℕ := [4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c112080 : multi [] yInitial 1000 x112080 4811582 (opens x112080) (succProd x112080) x112080.prod = true := by decide +kernel

theorem d112080 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112080 yInitial 4811582 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c112080

def x111380 : List ℕ := [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c111380 : multi [(x112080,4811582)] yInitial 1000 x111380 1048575 (opens x111380) (succProd x111380) x111380.prod = true := by decide +kernel

theorem d111380 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111380 yInitial 1048575 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d112080 C) _ _ _ c111380

def x111307 : List ℕ := [131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c111307 : multi [(x111380,1048575)] yInitial 1000 x111307 131072 (opens x111307) (succProd x111307) x111307.prod = true := by decide +kernel

theorem d111307 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111307 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d111380 C) _ _ _ c111307

def x110776 : List ℕ := [37591, 13183, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c110776 : multi [(x111307,131072)] yInitial 1000 x110776 37592 (opens x110776) (succProd x110776) x110776.prod = true := by decide +kernel

theorem d110776 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110776 yInitial 37592 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d111307 C) _ _ _ c110776

def x116509 : List ℕ := [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c116509 : multi [] yInitial 1000 x116509 2097147 (opens x116509) (succProd x116509) x116509.prod = true := by decide +kernel

theorem d116509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116509 yInitial 2097147 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c116509

def x116504 : List ℕ := [407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c116504 : multi [(x116509,2097147)] yInitial 1000 x116504 407222 (opens x116504) (succProd x116504) x116504.prod = true := by decide +kernel

theorem d116504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116504 yInitial 407222 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d116509 C) _ _ _ c116504

def x115974 : List ℕ := [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c115974 : multi [(x116504,407222)] yInitial 1000 x115974 262143 (opens x115974) (succProd x115974) x115974.prod = true := by decide +kernel

theorem d115974 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115974 yInitial 262143 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d116504 C) _ _ _ c115974

def x115009 : List ℕ := [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c115009 : multi [(x115974,262143)] yInitial 1000 x115009 52322 (opens x115009) (succProd x115009) x115009.prod = true := by decide +kernel

theorem d115009 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115009 yInitial 52322 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d115974 C) _ _ _ c115009

def x118970 : List ℕ := [524287, 131071, 98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c118970 : multi [] yInitial 1000 x118970 2097149 (opens x118970) (succProd x118970) x118970.prod = true := by decide +kernel

theorem d118970 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118970 yInitial 2097149 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c118970

def x107633 : List ℕ := [8191, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c107633 : multi [(x107640,75177), (x110776,37592), (x115009,52322), (x118970,2097149)] yInitial 1000 x107633 8192 (opens x107633) (succProd x107633) x107633.prod = true := by decide +kernel

theorem d107633 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107633 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d107640 C
    · exact d110776 C
    · exact d115009 C
    · exact d118970 C) _ _ _ c107633

def x120445 : List ℕ := [18793, 13183, 9397, 5503, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c120445 : multi [] yInitial 1000 x120445 75173 (opens x120445) (succProd x120445) x120445.prod = true := by decide +kernel

theorem d120445 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120445 yInitial 75173 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c120445

def x121609 : List ℕ := [18793, 15823, 13183, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c121609 : multi [] yInitial 1000 x121609 75173 (opens x121609) (succProd x121609) x121609.prod = true := by decide +kernel

theorem d121609 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121609 yInitial 75173 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c121609

def x122486 : List ℕ := [150343, 131071, 18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c122486 : multi [] yInitial 1000 x122486 300687 (opens x122486) (succProd x122486) x122486.prod = true := by decide +kernel

theorem d122486 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x122486 yInitial 300687 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c122486

def x123504 : List ℕ := [18793, 16381, 15823, 9397, 8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c123504 : multi [] yInitial 1000 x123504 75173 (opens x123504) (succProd x123504) x123504.prod = true := by decide +kernel

theorem d123504 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123504 yInitial 75173 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c123504

def x121576 : List ℕ := [8191, 383, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c121576 : multi [(x121609,75173), (x122486,300687), (x123504,75173)] yInitial 1000 x121576 8192 (opens x121576) (succProd x121576) x121576.prod = true := by decide +kernel

theorem d121576 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121576 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d121609 C
    · exact d122486 C
    · exact d123504 C) _ _ _ c121576

def x126935 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c126935 : multi [] yInitial 1000 x126935 8388543 (opens x126935) (succProd x126935) x126935.prod = true := by decide +kernel

theorem d126935 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126935 yInitial 8388543 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c126935

def x126370 : List ℕ := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c126370 : multi [(x126935,8388543)] yInitial 1000 x126370 2097149 (opens x126370) (succProd x126370) x126370.prod = true := by decide +kernel

theorem d126370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126370 yInitial 2097149 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d126935 C) _ _ _ c126370

def x125168 : List ℕ := [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125168 : multi [(x126370,2097149)] yInitial 1000 x125168 262112 (opens x125168) (succProd x125168) x125168.prod = true := by decide +kernel

theorem d125168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125168 yInitial 262112 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d126370 C) _ _ _ c125168

def x128308 : List ℕ := [131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c128308 : multi [] yInitial 1000 x128308 262143 (opens x128308) (succProd x128308) x128308.prod = true := by decide +kernel

theorem d128308 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x128308 yInitial 262143 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c128308

def x129923 : List ℕ := [1048573, 524287, 131071, 16381, 12721, 8191, 6361, 3181, 1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c129923 : multi [] yInitial 1000 x129923 2097147 (opens x129923) (succProd x129923) x129923.prod = true := by decide +kernel

theorem d129923 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129923 yInitial 2097147 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c129923

def x125126 : List ℕ := [1471, 617, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125126 : multi [(x125168,262112), (x128308,262143), (x129923,2097147)] yInitial 1000 x125126 1472 (opens x125126) (succProd x125126) x125126.prod = true := by decide +kernel

theorem d125126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125126 yInitial 1472 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d125168 C
    · exact d128308 C
    · exact d129923 C) _ _ _ c125126

def x132345 : List ℕ := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c132345 : multi [] yInitial 1000 x132345 65984 (opens x132345) (succProd x132345) x132345.prod = true := by decide +kernel

theorem d132345 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132345 yInitial 65984 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c132345

def x132343 : List ℕ := [8191, 1471, 1031, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c132343 : multi [(x132345,65984)] yInitial 1000 x132343 32765 (opens x132343) (succProd x132343) x132343.prod = true := by decide +kernel

theorem d132343 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132343 yInitial 32765 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d132345 C) _ _ _ c132343

def x134921 : List ℕ := [8191, 6091, 5503, 1523, 1471, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c134921 : multi [] yInitial 1000 x134921 32765 (opens x134921) (succProd x134921) x134921.prod = true := by decide +kernel

theorem d134921 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x134921 yInitial 32765 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c134921

def x134303 : List ℕ := [1471, 823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c134303 : multi [(x134921,32765)] yInitial 1000 x134303 1472 (opens x134303) (succProd x134303) x134303.prod = true := by decide +kernel

theorem d134303 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x134303 yInitial 1472 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d134921 C) _ _ _ c134303

def x131880 : List ℕ := [823, 127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c131880 : multi [(x132343,32765), (x134303,1472)] yInitial 1000 x131880 824 (opens x131880) (succProd x131880) x131880.prod = true := by decide +kernel

theorem d131880 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x131880 yInitial 824 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d132343 C
    · exact d134303 C) _ _ _ c131880

def x125123 : List ℕ := [127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c125123 : multi [(x125126,1472), (x131880,824)] yInitial 1000 x125123 509 (opens x125123) (succProd x125123) x125123.prod = true := by decide +kernel

theorem d125123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125123 yInitial 509 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d125126 C
    · exact d131880 C) _ _ _ c125123

def x20818 : List ℕ := [127, 103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c20818 : multi [(x20853,101793), (x22235,5504), (x56569,5873), (x106778,12725), (x107633,8192), (x120445,75173), (x121576,8192), (x125123,509)] yInitial 1000 x20818 255 (opens x20818) (succProd x20818) x20818.prod = true := by decide +kernel

theorem d20818 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20818 yInitial 255 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d20853 C
    · exact d22235 C
    · exact d56569 C
    · exact d106778 C
    · exact d107633 C
    · exact d120445 C
    · exact d121576 C
    · exact d125123 C) _ _ _ c20818

def x20814 : List ℕ := [103, 43, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c20814 : multi [(x20818,255)] yInitial 1000 x20814 104 (opens x20814) (succProd x20814) x20814.prod = true := by decide +kernel

theorem d20814 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20814 yInitial 104 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d20818 C) _ _ _ c20814

def x138842 : List ℕ := [524221, 262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c138842 : multi [] yInitial 1000 x138842 524222 (opens x138842) (succProd x138842) x138842.prod = true := by decide +kernel

theorem d138842 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138842 yInitial 524222 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c138842

def x140438 : List ℕ := [524287, 131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c140438 : multi [] yInitial 1000 x140438 16777185 (opens x140438) (succProd x140438) x140438.prod = true := by decide +kernel

theorem d140438 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x140438 yInitial 16777185 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c140438

def x139864 : List ℕ := [16381, 9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c139864 : multi [(x140438,16777185)] yInitial 1000 x139864 16382 (opens x139864) (succProd x139864) x139864.prod = true := by decide +kernel

theorem d139864 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x139864 yInitial 16382 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d140438 C) _ _ _ c139864

def x142526 : List ℕ := [524287, 262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c142526 : multi [] yInitial 1000 x142526 524288 (opens x142526) (succProd x142526) x142526.prod = true := by decide +kernel

theorem d142526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x142526 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c142526

def x141505 : List ℕ := [131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c141505 : multi [(x142526,524288)] yInitial 1000 x141505 131072 (opens x141505) (succProd x141505) x141505.prod = true := by decide +kernel

theorem d141505 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x141505 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d142526 C) _ _ _ c141505

def x138833 : List ℕ := [9151, 8191, 1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c138833 : multi [(x138842,524222), (x139864,16382), (x141505,131072)] yInitial 1000 x138833 9152 (opens x138833) (succProd x138833) x138833.prod = true := by decide +kernel

theorem d138833 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138833 yInitial 9152 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d138842 C
    · exact d139864 C
    · exact d141505 C) _ _ _ c138833

def x138595 : List ℕ := [1471, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c138595 : multi [(x138833,9152)] yInitial 1000 x138595 5885 (opens x138595) (succProd x138595) x138595.prod = true := by decide +kernel

theorem d138595 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138595 yInitial 5885 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d138833 C) _ _ _ c138595

def x144658 : List ℕ := [2287, 2161, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c144658 : multi [] yInitial 1000 x144658 4575 (opens x144658) (succProd x144658) x144658.prod = true := by decide +kernel

theorem d144658 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x144658 yInitial 4575 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c144658

def x145436 : List ℕ := [8191, 3301, 2161, 127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c145436 : multi [] yInitial 1000 x145436 8192 (opens x145436) (succProd x145436) x145436.prod = true := by decide +kernel

theorem d145436 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x145436 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c145436

def x137646 : List ℕ := [127, 73, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c137646 : multi [(x138595,5885), (x144658,4575), (x145436,8192)] yInitial 1000 x137646 1017 (opens x137646) (succProd x137646) x137646.prod = true := by decide +kernel

theorem d137646 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137646 yInitial 1017 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d138595 C
    · exact d144658 C
    · exact d145436 C) _ _ _ c137646

def x147679 : List ℕ := [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c147679 : multi [] yInitial 1000 x147679 131072 (opens x147679) (succProd x147679) x147679.prod = true := by decide +kernel

theorem d147679 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147679 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c147679

def x147668 : List ℕ := [1627, 751, 367, 127, 103, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c147668 : multi [(x147679,131072)] yInitial 1000 x147668 3255 (opens x147668) (succProd x147668) x147668.prod = true := by decide +kernel

theorem d147668 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147668 yInitial 3255 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d147679 C) _ _ _ c147668

def x147366 : List ℕ := [367, 127, 103, 47, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c147366 : multi [(x147668,3255)] yInitial 1000 x147366 735 (opens x147366) (succProd x147366) x147366.prod = true := by decide +kernel

theorem d147366 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147366 yInitial 735 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d147668 C) _ _ _ c147366

def x150570 : List ℕ := [4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c150570 : multi [] yInitial 1000 x150570 16777085 (opens x150570) (succProd x150570) x150570.prod = true := by decide +kernel

theorem d150570 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150570 yInitial 16777085 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c150570

def x152285 : List ℕ := [262111, 131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c152285 : multi [] yInitial 1000 x152285 262112 (opens x152285) (succProd x152285) x152285.prod = true := by decide +kernel

theorem d152285 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x152285 yInitial 262112 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c152285

def x151914 : List ℕ := [18541, 8191, 523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c151914 : multi [(x152285,262112)] yInitial 1000 x151914 74165 (opens x151914) (succProd x151914) x151914.prod = true := by decide +kernel

theorem d151914 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x151914 yInitial 74165 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d152285 C) _ _ _ c151914

def x153539 : List ℕ := [131071, 52321, 26161, 8191, 523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c153539 : multi [] yInitial 1000 x153539 131072 (opens x153539) (succProd x153539) x153539.prod = true := by decide +kernel

theorem d153539 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x153539 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c153539

def x151826 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c151826 : multi [(x151914,74165), (x153539,131072)] yInitial 1000 x151826 16383 (opens x151826) (succProd x151826) x151826.prod = true := by decide +kernel

theorem d151826 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x151826 yInitial 16383 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d151914 C
    · exact d153539 C) _ _ _ c151826

def x150541 : List ℕ := [523, 367, 131, 127, 103, 73, 61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c150541 : multi [(x150570,16777085), (x151826,16383)] yInitial 1000 x150541 4185 (opens x150541) (succProd x150541) x150541.prod = true := by decide +kernel

theorem d150541 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150541 yInitial 4185 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d150570 C
    · exact d151826 C) _ _ _ c150541

def x150529 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c150529 : multi [(x150541,4185)] yInitial 1000 x150529 65 (opens x150529) (succProd x150529) x150529.prod = true := by decide +kernel

theorem d150529 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150529 yInitial 65 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d150541 C) _ _ _ c150529

def x4 : List ℕ := [61, 37, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4 : multi [(x11,147), (x20814,104), (x137646,1017), (x147366,735), (x150529,65)] yInitial 1000 x4 33 (opens x4) (succProd x4) x4.prod = true := by decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 yInitial 33 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d11 C
    · exact d20814 C
    · exact d137646 C
    · exact d147366 C
    · exact d150529 C) _ _ _ c4

set_option maxHeartbeats 0 in
theorem c0 : multi [(x4,33)] yInitial 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xInitial yInitial 3 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d4 C) _ _ _ c0

end OMA.FiveLargeRootFrontier.TwoBudget37

namespace OMA.FiveLargeRootFrontier.TwoBudget43

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 43, 31, 23, 19, 13, 11, 7, 5]
def yInitial : List ℕ := [3,17,37]
def x425 : List ℕ := [524287, 131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c425 : multi [] yInitial 1000 x425 524288 (opens x425) (succProd x425) x425.prod = true := by decide +kernel

theorem d425 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x425 yInitial 524288 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c425

def x397 : List ℕ := [8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c397 : multi [(x425,524288)] yInitial 1000 x397 16383 (opens x397) (succProd x397) x397.prod = true := by decide +kernel

theorem d397 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x397 yInitial 16383 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d425 C) _ _ _ c397

def x391 : List ℕ := [5503, 4831, 751, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c391 : multi [(x397,16383)] yInitial 1000 x391 5504 (opens x391) (succProd x391) x391.prod = true := by decide +kernel

theorem d391 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x391 yInitial 5504 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d397 C) _ _ _ c391

def x3272 : List ℕ := [8191, 6007, 4831, 751, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3272 : multi [] yInitial 1000 x3272 8192 (opens x3272) (succProd x3272) x3272.prod = true := by decide +kernel

theorem d3272 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3272 yInitial 8192 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c3272

def x13 : List ℕ := [751, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c13 : multi [(x391,5504), (x3272,8192)] yInitial 1000 x13 752 (opens x13) (succProd x13) x13.prod = true := by decide +kernel

theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 yInitial 752 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d391 C
    · exact d3272 C) _ _ _ c13

def x4612 : List ℕ := [28387, 8191, 1471, 823, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4612 : multi [] yInitial 1000 x4612 227097 (opens x4612) (succProd x4612) x4612.prod = true := by decide +kernel

theorem d4612 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4612 yInitial 227097 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c4612

def x5571 : List ℕ := [2161, 823, 151, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c5571 : multi [] yInitial 1000 x5571 4323 (opens x5571) (succProd x5571) x5571.prod = true := by decide +kernel

theorem d5571 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5571 yInitial 4323 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c5571

def x7075 : List ℕ := [131071, 19423, 8191, 5503, 823, 751, 733, 607, 367, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c7075 : multi [] yInitial 1000 x7075 131072 (opens x7075) (succProd x7075) x7075.prod = true := by decide +kernel

theorem d7075 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7075 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c7075

def x6862 : List ℕ := [823, 751, 733, 607, 367, 127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6862 : multi [(x7075,131072)] yInitial 1000 x6862 3293 (opens x6862) (succProd x6862) x6862.prod = true := by decide +kernel

theorem d6862 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6862 yInitial 3293 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d7075 C) _ _ _ c6862

def x8 : List ℕ := [127, 103, 47, 61, 43, 31, 23, 19, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c8 : multi [(x13,752), (x4612,227097), (x5571,4323), (x6862,3293)] yInitial 1000 x8 128 (opens x8) (succProd x8) x8.prod = true := by decide +kernel

theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 yInitial 128 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d13 C
    · exact d4612 C
    · exact d5571 C
    · exact d6862 C) _ _ _ c8

set_option maxHeartbeats 0 in
theorem c0 : multi [(x8,128)] yInitial 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xInitial yInitial 3 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d8 C) _ _ _ c0

end OMA.FiveLargeRootFrontier.TwoBudget43

namespace OMA.FiveLargeRootFrontier

private theorem initial_state {T : Finset ℕ} {x : ℕ} {X Y : List ℕ}
    (hp : ∀ q∈T, q.Prime ∧ q≠2) (excluded : ∀y∈Y, y∉T)
    (known : ∀ q∈({5,7,11,13,19,23,31,61}:Finset ℕ), q∈T)
    (hx : x∈T) (hn : X.Nodup)
    (inc : ∀q∈X, q∈({5,7,11,13,19,23,31,61}:Finset ℕ) ∨ q=x) :
    St T X Y 3 := by
  refine ⟨?_,hn,excluded,?_⟩
  · intro q hq
    rcases inc q hq with h | rfl
    · exact known q h
    · exact hx
  · intro q hq small
    obtain ⟨hq1,hq2⟩ := hp _ hq
    have := hq1.two_le
    omega

end OMA.FiveLargeRootFrontier

open OMA.FiveLargeRootFrontier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1.H2 := by
  let _ : Cfg := TwoBudget37.cutCfg
  refine ⟨0, ?_⟩
  intro n hn hu he h33 n17 known split witness
  let a := padicValNat 2 n
  change a ≤ 0
  by_cases ha : a=0
  · omega
  have hm : 512≤a := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h33
    change 2^33 ≤ a at h
    omega
  obtain ⟨R,pr,big,paid,bin,dvdn⟩ := witness
  obtain ⟨hp,h3,memOrd,E⟩ := ZeroBudgetRoot.ordinary hn hu he
  have hr := (memOrd R pr (by omega) (by omega)).mpr dvdn
  have h17P : 17∉(n.primeFactors.erase 2).erase 3 :=
    fun h => n17 ((memOrd 17 (by decide) (by decide) (by decide)).mp h)
  have fixedP : ∀t∈({5,7,11,13,19,23,31,61}:Finset ℕ), t∈(n.primeFactors.erase 2).erase 3 := by
    have chk : ∀t∈({5,7,11,13,19,23,31,61}:Finset ℕ), t.Prime ∧ t≠2 ∧ t≠3 := by decide
    intro t ht
    obtain ⟨pt,h2,h3t⟩ := chk t ht
    exact (memOrd t pt h2 h3t).mpr (known t ht)
  have floorR : 2^46≤R := by
    rcases FiftyOneRootFloor.candidates h33 pr big paid bin with small | bound
    · exact (FiftyOneSmallRoots.eliminate hp h3 h17P fixedP E hr small).elim
    · exact bound
  have modR : R%3=2 := by omega
  obtain ⟨hpT,n3,up,lo,cap,s1,s3,s6,no61⟩ :=
    ZeroBudgetRoot.frontier hp h3 hr floorR modR bin E
  let T := ((n.primeFactors.erase 2).erase 3).erase R
  have ctx : Ctx T a := {
    hP := hpT
    E := up
    lower := by convert lo using 1; norm_num [a,T]
    s1 := s1
    s3 := s3
    s6 := s6
    keep := by
      intro c p h hd
      change (c != 61) = true
      apply bne_iff_ne.mpr
      rintro rfl
      exact no61 p h hd
    seed := by intros; rfl
    led := cap
    hm := hm
  }
  have embed {q : ℕ} (hq : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤61) (hqn : q∣n) : q∈T := by
    apply Finset.mem_erase.mpr
    exact ⟨by have := hq.2.2.2; omega, (memOrd q hq.1 hq.2.1 hq.2.2.1).mpr hqn⟩
  have base : ∀q∈({5,7,11,13,19,23,31,61}:Finset ℕ), q∈T := by
    have small : ∀q∈({5,7,11,13,19,23,31,61}:Finset ℕ),
        q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤61 := by decide +kernel
    exact fun q h => embed (small q h) (known q h)
  have n3T : 3∉T := n3
  have n17T : 17∉T := fun h => h17P (Finset.mem_of_mem_erase h)
  by_cases h37 : 37∣n
  · have exc : ∀y∈TwoBudget37.yInitial, y∉T := by simp [TwoBudget37.yInitial,n3T,n17T]
    exact (TwoBudget37.certified ctx
      (initial_state hpT exc base (embed (q:=37) (by decide) h37) (by decide) (by decide))).elim
  · have h43 := split.resolve_left h37
    have n37T : 37∉T := fun h => h37 ((memOrd 37 (by decide) (by decide) (by decide)).mp
      (Finset.mem_of_mem_erase h))
    have exc : ∀y∈TwoBudget43.yInitial, y∉T := by simp [TwoBudget43.yInitial,n3T,n17T,n37T]
    exact (TwoBudget43.certified ctx
      (initial_state hpT exc base (embed (q:=43) (by decide) h43) (by decide) (by decide))).elim
