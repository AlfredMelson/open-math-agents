import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

/-! The 17-present branch of the exponent-five reduction. The two-case strategy
and the finite root-floor sieve were recorded by @overhex in desk note 277074.
Three small composite candidates suffice for the floor used in this proof.
The finite support search uses the method of @aroth01 (#42246). -/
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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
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
    Nat.blt ((2 ^ 512 + 1) * 33535104647412 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 33397665693696 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) ≤ 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (33535104647412 / 33397665693696) * ∏ p ∈ P, (1 + 1 / (p : ℚ))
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
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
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
    (h : (2 ^ 512 + 1) * 33535104647412 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 33397665693696 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (33535104647412 / 33397665693696) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (33535104647412 / 33397665693696) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 33535104647412 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 33397665693696 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  change (2 ^ 512 + 1) * 33535104647412 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 33397665693696 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (33535104647412 / 33397665693696) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (33535104647412 / 33397665693696) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (33535104647412 / 33397665693696) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (33535104647412 / 33397665693696) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (33535104647412 / 33397665693696) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (33535104647412 / 33397665693696) * ((succProd X : ℚ) / (X.prod : ℚ) *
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

namespace OMA.FiveLargeRootFrontier.Case37

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 37, 31, 19, 17, 13, 11, 7, 5]
def yInitial : List ℕ := [3]
def x695 : List ℕ := [15391, 8191, 5503, 541, 271, 43, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c695 : multi [] yInitial 1000 x695 15392 (opens x695) (succProd x695) x695.prod = true := by decide +kernel

theorem d695 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x695 yInitial 15392 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c695

def x17 : List ℕ := [541, 271, 43, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17 : multi [(x695,15392)] yInitial 1000 x17 2165 (opens x17) (succProd x17) x17.prod = true := by decide +kernel

theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 yInitial 2165 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d695 C) _ _ _ c17

def x1396 : List ℕ := [73, 67, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1396 : multi [] yInitial 1000 x1396 1169 (opens x1396) (succProd x1396) x1396.prod = true := by decide +kernel

theorem d1396 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1396 yInitial 1169 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c1396

def x2216 : List ℕ := [69247, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2216 : multi [] yInitial 1000 x2216 276989 (opens x2216) (succProd x2216) x2216.prod = true := by decide +kernel

theorem d2216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2216 yInitial 276989 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c2216

def x2717 : List ℕ := [149503, 131071, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2717 : multi [] yInitial 1000 x2717 149504 (opens x2717) (succProd x2717) x2717.prod = true := by decide +kernel

theorem d2717 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2717 yInitial 149504 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c2717

def x3311 : List ℕ := [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3311 : multi [] yInitial 1000 x3311 536866673 (opens x3311) (succProd x3311) x3311.prod = true := by decide +kernel

theorem d3311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3311 yInitial 536866673 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c3311

def x4219 : List ℕ := [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c4219 : multi [] yInitial 1000 x4219 35454969 (opens x4219) (succProd x4219) x4219.prod = true := by decide +kernel

theorem d4219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4219 yInitial 35454969 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c4219

def x3213 : List ℕ := [262111, 210943, 131071, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3213 : multi [(x3311,536866673), (x4219,35454969)] yInitial 1000 x3213 262112 (opens x3213) (succProd x3213) x3213.prod = true := by decide +kernel

theorem d3213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3213 yInitial 262112 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d3311 C
    · exact d4219 C) _ _ _ c3213

def x2716 : List ℕ := [131071, 8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2716 : multi [(x2717,149504), (x3213,262112)] yInitial 1000 x2716 131072 (opens x2716) (succProd x2716) x2716.prod = true := by decide +kernel

theorem d2716 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2716 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d2717 C
    · exact d3213 C) _ _ _ c2716

def x2067 : List ℕ := [8191, 541, 271, 103, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2067 : multi [(x2216,276989), (x2716,131072)] yInitial 1000 x2067 65529 (opens x2067) (succProd x2067) x2067.prod = true := by decide +kernel

theorem d2067 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2067 yInitial 65529 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d2216 C
    · exact d2716 C) _ _ _ c2067

def x6667 : List ℕ := [16381, 8191, 571, 541, 271, 127, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c6667 : multi [] yInitial 1000 x6667 65525 (opens x6667) (succProd x6667) x6667.prod = true := by decide +kernel

theorem d6667 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6667 yInitial 65525 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c6667

def x7789 : List ℕ := [292351, 262111, 131071, 69247, 18541, 8191, 571, 541, 271, 127, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c7789 : multi [] yInitial 1000 x7789 292352 (opens x7789) (succProd x7789) x7789.prod = true := by decide +kernel

theorem d7789 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7789 yInitial 292352 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c7789

def x7424 : List ℕ := [131071, 69247, 18541, 8191, 571, 541, 271, 127, 73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c7424 : multi [(x7789,292352)] yInitial 1000 x7424 131072 (opens x7424) (succProd x7424) x7424.prod = true := by decide +kernel

theorem d7424 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7424 yInitial 131072 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d7789 C) _ _ _ c7424

def x2049 : List ℕ := [73, 61, 37, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2049 : multi [(x2067,65529), (x6667,65525), (x7424,131072)] yInitial 1000 x2049 74 (opens x2049) (succProd x2049) x2049.prod = true := by decide +kernel

theorem d2049 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2049 yInitial 74 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d2067 C
    · exact d6667 C
    · exact d7424 C) _ _ _ c2049

set_option maxHeartbeats 0 in
theorem c0 : multi [(x17,2165), (x1396,1169), (x2049,74)] yInitial 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xInitial yInitial 3 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d17 C
    · exact d1396 C
    · exact d2049 C) _ _ _ c0

end OMA.FiveLargeRootFrontier.Case37

namespace OMA.FiveLargeRootFrontier.Case43

/-- The fixed source already supplies 61. The ordinary support after removing
the large binary prime has at most four shifted factors of three. -/
def cutCfg : Cfg where
  cap := 4
  keep := fun c => c != 61
  reject := fun _ _ => false

local instance : Cfg := cutCfg

def xInitial : List ℕ := [61, 43, 31, 19, 17, 13, 11, 7, 5]
def yInitial : List ℕ := [3]
def x695 : List ℕ := [15391, 8191, 5503, 541, 271, 37, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c695 : multi [] yInitial 1000 x695 15392 (opens x695) (succProd x695) x695.prod = true := by decide +kernel

theorem d695 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x695 yInitial 15392 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c695

def x17 : List ℕ := [541, 271, 37, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c17 : multi [(x695,15392)] yInitial 1000 x17 2165 (opens x17) (succProd x17) x17.prod = true := by decide +kernel

theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 yInitial 2165 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d695 C) _ _ _ c17

def x1408 : List ℕ := [131071, 34303, 13183, 5503, 127, 103, 67, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1408 : multi [] yInitial 1000 x1408 262143 (opens x1408) (succProd x1408) x1408.prod = true := by decide +kernel

theorem d1408 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1408 yInitial 262143 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c1408

def x2496 : List ℕ := [274423, 34303, 16381, 13183, 8191, 127, 103, 67, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2496 : multi [] yInitial 1000 x2496 274424 (opens x2496) (succProd x2496) x2496.prod = true := by decide +kernel

theorem d2496 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2496 yInitial 274424 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c2496

def x2184 : List ℕ := [16381, 13183, 8191, 127, 103, 67, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c2184 : multi [(x2496,274424)] yInitial 1000 x2184 32763 (opens x2184) (succProd x2184) x2184.prod = true := by decide +kernel

theorem d2184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2184 yInitial 32763 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d2496 C) _ _ _ c2184

def x1390 : List ℕ := [127, 103, 67, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1390 : multi [(x1408,262143), (x2184,32763)] yInitial 1000 x1390 128 (opens x1390) (succProd x1390) x1390.prod = true := by decide +kernel

theorem d1390 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1390 yInitial 128 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d1408 C
    · exact d2184 C) _ _ _ c1390

def x3571 : List ℕ := [8191, 5503, 823, 151, 103, 67, 61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c3571 : multi [] yInitial 1000 x3571 65529 (opens x3571) (succProd x3571) x3571.prod = true := by decide +kernel

theorem d3571 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3571 yInitial 65529 → False :=
  multi_chunk C _ yInitial (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c3571

def x1387 : List ℕ := [61, 43, 31, 19, 17, 13, 11, 7, 5]

set_option maxHeartbeats 0 in
theorem c1387 : multi [(x1390,128), (x3571,65529)] yInitial 1000 x1387 65 (opens x1387) (succProd x1387) x1387.prod = true := by decide +kernel

theorem d1387 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1387 yInitial 65 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d1390 C
    · exact d3571 C) _ _ _ c1387

set_option maxHeartbeats 0 in
theorem c0 : multi [(x17,2165), (x1387,65)] yInitial 1000 xInitial 3 (opens xInitial) (succProd xInitial) xInitial.prod = true := by decide +kernel

theorem certified {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xInitial yInitial 3 → False :=
  multi_chunk C _ yInitial (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d17 C
    · exact d1387 C) _ _ _ c0

end OMA.FiveLargeRootFrontier.Case43

namespace FiftyRootFloor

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

theorem floor_of_dvd {q : ℕ} (hq : q.Prime) (h3 : 3 ∣ q+1)
    (hd : 2^34 ∣ q-1) : 2^37 ≤ q := by
  obtain ⟨k,hk⟩ := hd
  have eq : q = 2^34*k+1 := by rw [←hk,Nat.sub_add_cancel hq.pos]
  by_contra! small
  have lim : k < 8 := by
    by_contra! big
    have le := Nat.mul_le_mul_left (2^34) big
    have lim' : 2^37 ≤ q := (by decide : (2:ℕ)^37 ≤ 2^34*8).trans
      (le.trans (eq ▸ Nat.le_succ _))
    exact small.not_ge lim'
  rw [eq] at h3 hq
  have cert : ∀ j : Fin 8, 3 ∣ (2^34*j.val+1)+1 → j.val = 1 ∨ j.val = 4 ∨ j.val = 7 := by decide
  rcases cert ⟨k,lim⟩ h3 with h | h | h
  · change k = 1 at h
    subst k
    exact (Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide)) hq
  · change k = 4 at h
    subst k
    exact (Nat.not_prime_of_dvd_of_lt (m:=17) (by decide) (by decide) (by decide)) hq
  · change k = 7 at h
    subst k
    exact (Nat.not_prime_of_dvd_of_lt (m:=379) (by decide) (by decide) (by decide)) hq

theorem improved {m q : ℕ} (hm : 2^33 ∣ m) (hq : q.Prime) (lo : 2^34+1 ≤ q)
    (h3 : 3 ∣ q+1) (seed : q ∣ 2^m+1) : 2^37 ≤ q := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hm
  have hz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr seed
  push_cast at hz
  have hw : ((2:ZMod q)^t)^(2^33) = -1 := by
    rw [← pow_mul, mul_comm t, ← ht]
    exact eq_neg_of_add_eq_zero_left hz
  have hd : 2^34 ∣ q-1 := dyadic_order (k:=33) (by omega) hw
  exact floor_of_dvd hq h3 hd

end FiftyRootFloor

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
    (h3 : 3∉P) (hr : R∈P) (large : 2^37≤R) (modR : R%3=2)
    (bin : R∣2^a+1)
    (E : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏p∈P,p)) :
    let T := P.erase R
    (∀p∈T,p.Prime ∧ p≠2) ∧ 3∉T ∧
    (2^a+1)*244*(∏p∈T,(p+1)) ≤ 2^(a+1)*243*(∏p∈T,p) ∧
    (2 : ℚ) ≤ (1+1/(2:ℚ)^a)*(244*(2^37+1)/(243*(2:ℚ)^37))*(∏p∈T,(1+1/(p:ℚ))) ∧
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
    have LR : (2:ℚ)^37 ≤ R := by exact_mod_cast (show 2^37≤R by omega)
    have cap : ((R:ℚ)+1)/R ≤ ((2:ℚ)^37+1)/2^37 :=
      (div_le_div_iff₀ rpos (by norm_num)).mpr (by nlinarith only [LR])
    have a0 : 0 ≤ 1+1/(2:ℚ)^a := by positivity
    have t0 : 0 ≤ ∏p∈T,(1+1/(p:ℚ)) := Finset.prod_nonneg fun p h => by positivity
    calc
      _ = _ := pe
      _ ≤ (1+1/(2:ℚ)^a)*(244/243)*(((2:ℚ)^37+1)/2^37)*(∏p∈T,(1+1/(p:ℚ))) :=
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

namespace OMA.FiveLargeRootFrontier

private theorem initial_state {T : Finset ℕ} {x : ℕ} {X : List ℕ}
    (hp : ∀ q∈T, q.Prime ∧ q≠2) (n3 : 3∉T)
    (known : ∀ q∈({5,7,11,13,17,19,31,61}:Finset ℕ), q∈T)
    (hx : x∈T) (hn : X.Nodup)
    (inc : ∀q∈X, q∈({5,7,11,13,17,19,31,61}:Finset ℕ) ∨ q=x) :
    St T X [3] 3 := by
  refine ⟨?_,hn,?_,?_⟩
  · intro q hq
    rcases inc q hq with h | rfl
    · exact known q h
    · exact hx
  · simpa using n3
  · intro q hq small
    obtain ⟨hq1,hq2⟩ := hp _ hq
    have := hq1.two_le
    omega

end OMA.FiveLargeRootFrontier

open OMA.FiveLargeRootFrontier in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1.H1 := by
  let _ : Cfg := Case37.cutCfg
  refine ⟨0, ?_⟩
  intro n hn hu he h33 known split witness
  let a := padicValNat 2 n
  change a ≤ 0
  by_cases ha : a=0
  · omega
  have hm : 512≤a := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) h33
    change 2^33 ≤ a at h
    omega
  obtain ⟨R,pr,big,paid,bin,dvdn⟩ := witness
  have floorR := FiftyRootFloor.improved h33 pr big paid bin
  obtain ⟨hp,h3,memOrd,E⟩ := ZeroBudgetRoot.ordinary hn hu he
  have hr := (memOrd R pr (by omega) (by omega)).mpr dvdn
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
  have base : ∀q∈({5,7,11,13,17,19,31,61}:Finset ℕ), q∈T := by
    have small : ∀q∈({5,7,11,13,17,19,31,61}:Finset ℕ),
        q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤61 := by decide +kernel
    exact fun q h => embed (small q h) (known q h)
  rcases split with h | h
  · exact (Case37.certified ctx
      (initial_state hpT n3 base (embed (q:=37) (by decide) h) (by decide) (by decide))).elim
  · exact (Case43.certified ctx
      (initial_state hpT n3 base (embed (q:=43) (by decide) h) (by decide) (by decide))).elim
