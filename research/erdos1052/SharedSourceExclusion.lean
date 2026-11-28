import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic

/-!
A checked supporting theorem for the 5^4 branch of Erdős 1052.
For a = 6 modulo 12, no simple odd prime can supply both 3 and 19 through p+1.
The complete source is self-contained apart from the pinned Mathlib imports.
New exclusion and leaf estimates: @AlfredMelson, with Codex (gpt-6.2-astra).
Reused forest and source framework: @adammcarter; forced-set helpers: @DPS0340.
See the immutable source credits beside the extracted helpers below.
This does not prove the leased uniform bound on the exponent a.
-/

/-! Faithful standalone extraction for preliminary validation.
Credit: @adammcarter, merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1,
immutable main 2b59732396cbeaf1cdf371d5b801e96a06e4a319.
Only the generic forest, rational weight, source-uniqueness and factor-shape lemmas
are reproduced; no project configuration or upstream files are changed. -/

namespace OMA.FiveFourSupport

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩




theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 4 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

/- The stripping and forced-chain helpers below are faithfully reused from @DPS0340, PR #42433, commit f5dc7a59d9636e11855d93f6ada705754ae361ef; their underlying forest/source framework is by @adammcarter. -/

-- The next five helpers are faithful extracts by @adammcarter.
theorem B_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have : (1 : ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem hK5 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) := fun _c hc h =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h))

theorem lhs_dvd {m e R : ℕ} {P F : Finset ℕ}
    (hR : R ∣ 2 ^ m + 1) (hF : F ⊆ P) :
    R * (1 + 5 ^ e) * ∏ p ∈ F, (p + 1) ∣ (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) :=
  mul_dvd_mul (mul_dvd_mul hR dvd_rfl) (Finset.prod_dvd_prod_of_subset _ _ _ hF)

theorem kill_v5 {m e R : ℕ} {P F : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hR : R ∣ 2 ^ m + 1) (hF : F ⊆ P)
    (h : 5 ^ (e + 1) ∣ R * (1 + 5 ^ e) * ∏ p ∈ F, (p + 1)) : False := by
  have h1 := h.trans (lhs_dvd hR hF)
  rw [E] at h1
  have e1 : 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p = 5 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1, pow_succ] at h1
  have h2 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h2 with h3 | h3
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h3)
    norm_num at this
  · obtain ⟨p, hp, h4⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h4
    exact h5 (this ▸ hp)


theorem strip_subset {m : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    (2 ^ m + 1) * ((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (5 ^ 4 * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

/-- Prime divisors of `5 ^ 4 * ∏ p ∈ F, p` lie in `insert 5 F` when `F` consists of primes. -/

theorem hK_strip {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 5 ^ 4 * ∏ p ∈ F, p → c ∈ insert 5 F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with h5 | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h5)
    subst heq
    exact Finset.mem_insert_self 5 F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    subst heq
    exact Finset.mem_insert_of_mem hpF

/-- Bounding `(1 + 1 / c) * wp` from a lower bound `N ≤ p`. -/

theorem forced_e4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    313 ∈ P ∧ 157 ∈ P ∧ 79 ∈ P ∧
      (∀ p ∈ P, ¬ 313 ∣ p + 1) ∧
      (∀ p ∈ P, 157 ∣ p + 1 → p = 313) ∧
      (∀ p ∈ P, 79 ∣ p + 1 → p = 157) := by
  obtain ⟨F1, -, F3, -, -, -, F7, F8⟩ := facts hP (hK5 4) E
  have h313 : 313 ∈ P := F7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h313cl : ∀ p ∈ P, ¬ 313 ∣ p + 1 := F8 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 : 157 ∈ P := F1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h157u : ∀ p ∈ P, 157 ∣ p + 1 → p = 313 := fun p hp hd =>
    F3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
  have h79 : 79 ∈ P := F1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have h79u : ∀ p ∈ P, 79 ∣ p + 1 → p = 157 := fun p hp hd =>
    F3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
  exact ⟨h313, h157, h79, h313cl, h157u, h79u⟩


end OMA.FiveFourSupport

/-!
Elementary five-leaf estimates for the shared-three-and-nineteen source argument.
The forest and its valuation budget are supplied by the caller.  This module
only turns a one-extra-leaf budget into the exact rational product bound.
-/

namespace OMA.SharedThreeNineteen.Ledger

open Finset

/-- Apart from 19 and 79, a prime of the form `2^k * 5 - 1` is at least 1279. -/
theorem five_leaf_ge_1279 {q k : ℕ}
    (hq : q.Prime) (hk : 1 ≤ k) (heq : q + 1 = 2 ^ k * 5)
    (h19 : q ≠ 19) (h79 : q ≠ 79) : 1279 ≤ q := by
  have hk8 : 8 ≤ k := by
    by_contra h
    have hklt : k < 8 := by omega
    interval_cases k
    · norm_num at heq
      have : q = 9 := by omega
      subst q
      exact (Nat.not_prime_of_dvd_of_lt (m := 3) (n := 9)
        (by norm_num) (by norm_num) (by norm_num)) hq
    · norm_num at heq
      omega
    · norm_num at heq
      have : q = 39 := by omega
      subst q
      exact (Nat.not_prime_of_dvd_of_lt (m := 3) (n := 39)
        (by norm_num) (by norm_num) (by norm_num)) hq
    · norm_num at heq
      omega
    · norm_num at heq
      have : q = 159 := by omega
      subst q
      exact (Nat.not_prime_of_dvd_of_lt (m := 3) (n := 159)
        (by norm_num) (by norm_num) (by norm_num)) hq
    · norm_num at heq
      have : q = 319 := by omega
      subst q
      exact (Nat.not_prime_of_dvd_of_lt (m := 11) (n := 319)
        (by norm_num) (by norm_num) (by norm_num)) hq
    · norm_num at heq
      have : q = 639 := by omega
      subst q
      exact (Nat.not_prime_of_dvd_of_lt (m := 3) (n := 639)
        (by norm_num) (by norm_num) (by norm_num)) hq
  have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk8
  norm_num at hpow
  omega

/-- The ordinary chain weight at a leaf of size at least 1279 is at most `640/639`. -/
theorem chain_weight_le {q : ℕ} (hq : 1279 ≤ q) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (640 / 639 : ℚ) := by
  have hq' : (1279 : ℚ) ≤ q := by exact_mod_cast hq
  apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < q - 1)
    (by norm_num : (0 : ℚ) < 639)).mpr
  nlinarith

/-- A rational product over at most one index is bounded by a common bound at least one. -/
theorem prod_le_of_card_le_one {S : Finset ℕ} (β : ℕ → ℚ) {C : ℚ}
    (hC : 1 ≤ C) (hcard : S.card ≤ 1) (hβ : ∀ q ∈ S, β q ≤ C) :
    ∏ q ∈ S, β q ≤ C := by
  rcases S.eq_empty_or_nonempty with hS | ⟨q, hq⟩
  · simpa [hS] using hC
  · have hS : S = {q} := by
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        exact Finset.card_le_one.mp hcard x hx q hq
      · rintro rfl
        exact hq
    simpa [hS] using hβ q hq

/-- A five-leaf family with at most one leaf other than 19 has the shared-source bound.

The distinguished leaf 19 need not belong to `S`.  Its allowed weight is at
least one, so the same estimate covers both possibilities.
-/
theorem five_leaf_prod_bound {S : Finset ℕ} (β : ℕ → ℚ)
    (hprime : ∀ q ∈ S, q.Prime)
    (hshape : ∀ q ∈ S, ∃ k : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * 5)
    (h79 : 79 ∉ S)
    (hcard : (S.erase 19).card ≤ 1)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ19 : β 19 = 20 / 19) :
    ∏ q ∈ S, β q ≤ (20 / 19 : ℚ) * (640 / 639 : ℚ) := by
  have hrest : ∏ q ∈ S.erase 19, β q ≤ (640 / 639 : ℚ) := by
    apply prod_le_of_card_le_one β (by norm_num) hcard
    intro q hq
    obtain ⟨hq19, hqS⟩ := mem_erase.mp hq
    obtain ⟨k, hk, heq⟩ := hshape q hqS
    have hq79 : q ≠ 79 := by
      rintro rfl
      exact h79 hqS
    exact (hβ q hqS).2.trans
      (chain_weight_le (five_leaf_ge_1279 (hprime q hqS) hk heq hq19 hq79))
  by_cases h19 : 19 ∈ S
  · rw [← Finset.mul_prod_erase S β h19, hβ19]
    exact mul_le_mul_of_nonneg_left hrest (by norm_num)
  · have hS : S.erase 19 = S := erase_eq_of_notMem h19
    have hrest' : ∏ q ∈ S, β q ≤ (640 / 639 : ℚ) := by
      simpa only [hS] using hrest
    exact hrest'.trans (by norm_num)

/-- The same estimate stated directly for the five-divisible leaves of `L`. -/
theorem five_filtered_leaf_prod_bound {L : Finset ℕ} (β : ℕ → ℚ)
    (hprime : ∀ q ∈ L, q.Prime)
    (hshape : ∀ q ∈ L, 5 ∣ q + 1 → ∃ k : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * 5)
    (h79 : 79 ∉ L)
    (hcard : ((L.filter (fun q => 5 ∣ q + 1)).erase 19).card ≤ 1)
    (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ19 : β 19 = 20 / 19) :
    ∏ q ∈ L.filter (fun q => 5 ∣ q + 1), β q ≤
      (20 / 19 : ℚ) * (640 / 639 : ℚ) := by
  apply five_leaf_prod_bound β
  · intro q hq
    exact hprime q (mem_filter.mp hq).1
  · intro q hq
    exact hshape q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  · intro h
    exact h79 (mem_filter.mp h).1
  · exact hcard
  · intro q hq
    exact hβ q (mem_filter.mp hq).1
  · exact hβ19


end OMA.SharedThreeNineteen.Ledger

/-!
The five-valuation budget for the shared-three-and-nineteen source argument.
The generic `kill_v5` helper is reused through FiveSetup, with its attribution
to @adammcarter and the accepted extraction in PR #42433 preserved there.
-/

namespace OMA.SharedThreeNineteen.Budget

open Finset
open OMA.FiveFourSupport (kill_v5)

/-- The seed, 79 and 19 leave no room for a further successor divisible by 25. -/
theorem no_twenty_five {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hseed : 5 ∣ 2 ^ a + 1)
    (h79 : 79 ∈ P) (h19 : 19 ∈ P)
    {q : ℕ} (hq : q ∈ P) (hq79 : q ≠ 79) (hq19 : q ≠ 19) :
    ¬ 25 ∣ q + 1 := by
  intro h25
  apply kill_v5 (R := 5) (F := {79, 19, q}) hP h5 E hseed
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h79
    · exact h19
    · exact hq
  · obtain ⟨t, ht⟩ := h25
    refine ⟨40064 * t, ?_⟩
    rw [Finset.prod_insert (by simp [hq79.symm]),
      Finset.prod_insert (by simp [hq19.symm]), Finset.prod_singleton, ht]
    ring

/-- Beyond 79 and 19, at most one simple prime can have a successor divisible by 5. -/
theorem other_five_unique {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hseed : 5 ∣ 2 ^ a + 1)
    (h79 : 79 ∈ P) (h19 : 19 ∈ P)
    {q1 q2 : ℕ} (hq1 : q1 ∈ P) (hq2 : q2 ∈ P)
    (hq1_79 : q1 ≠ 79) (hq1_19 : q1 ≠ 19)
    (hq2_79 : q2 ≠ 79) (hq2_19 : q2 ≠ 19)
    (hd1 : 5 ∣ q1 + 1) (hd2 : 5 ∣ q2 + 1) : q1 = q2 := by
  by_contra hne
  apply kill_v5 (R := 5) (F := {79, 19, q1, q2}) hP h5 E hseed
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h79
    · exact h19
    · exact hq1
    · exact hq2
  · obtain ⟨t1, ht1⟩ := hd1
    obtain ⟨t2, ht2⟩ := hd2
    refine ⟨40064 * t1 * t2, ?_⟩
    rw [Finset.prod_insert (by simp [hq1_79.symm, hq2_79.symm]),
      Finset.prod_insert (by simp [hq1_19.symm, hq2_19.symm]),
      Finset.prod_insert (by simp [hne]), Finset.prod_singleton, ht1, ht2]
    ring


end OMA.SharedThreeNineteen.Budget

/-!
Supporting research for the sole repeated-prime 5^4 branch of Erdős 1052.
Credit: @AlfredMelson for the new shared-source exclusion.
The generic source/forest framework is due to @adammcarter. The forced-set
cancellation and leaf-budget organization follow accepted PR #42433 by @DPS0340,
immutable commit f5dc7a59d9636e11855d93f6ada705754ae361ef.
This is a standalone abstract-balance validation; it is not a proof of the full
leased uniform-bound target, and it does not claim an unrun project check.
-/

namespace OMA.SharedThreeNineteen

open OMA.FiveFourSupport

theorem numerical_certificate :
    (65 / 64 : ℚ) * (2048 / 1625) *
      ((19 / 14 * (16 / 15) * (64 / 63) * (2048 / 2047)) *
        (20 / 19 * (640 / 639))) < 2 := by
  norm_num

/-- No simple prime can supply both 3 and 19 in the 6 modulo 12 branch. -/
theorem no_shared_three_nineteen
    {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p)
    (ha : a % 12 = 6) :
    ∀ q ∈ P, 3 ∣ q + 1 → ¬ 19 ∣ q + 1 := by
  classical
  intro q hq hq3 hq19
  change (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP (hK5 4) E
  have h19 : 19 ∈ P := F1 19 (by norm_num) (by norm_num) (by decide) q hq hq19
  have src3 : ∀ p ∈ P, 3 ∣ p + 1 → p = q := fun p hp hd =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp q hq hd hq3
  have src19 : ∀ p ∈ P, 19 ∣ p + 1 → p = q := fun p hp hd =>
    F3 19 (by norm_num) (by norm_num) (by decide) p hp q hq hd hq19
  have hq113 : 113 ≤ q := by
    have hodd := (hP q hq).1.odd_of_ne_two (hP q hq).2
    have h2 : 2 ∣ q + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
    have h57 : 57 ∣ q + 1 := (show Nat.Coprime 3 19 by decide).mul_dvd_of_dvd_of_dvd hq3 hq19
    have h114 : 114 ∣ q + 1 := (show Nat.Coprime 2 57 by decide).mul_dvd_of_dvd_of_dvd h2 h57
    have := Nat.le_of_dvd (by omega : 0 < q + 1) h114
    omega
  obtain ⟨h313, h157, h79, h313cl, h157u, h79u⟩ := forced_e4 hP E
  have h6 : 2 ^ 6 + 1 ∣ 2 ^ a + 1 := by
    simpa only [add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6) ha)
  have h5d : 5 ∣ 2 ^ a + 1 := (by norm_num : 5 ∣ 2 ^ 6 + 1).trans h6
  have h13d : 13 ∣ 2 ^ a + 1 := (by norm_num : 13 ∣ 2 ^ 6 + 1).trans h6
  have h13 : 13 ∈ P := F2 13 (by norm_num) (by norm_num) (by decide) h13d
  have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := F4 13 (by norm_num) (by norm_num) (by decide) h13d
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
  let F : Finset ℕ := {7, 13, 79, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hE' := strip_subset hFP E
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by decide
  have hKK : ((((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
      ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ)) = 2048 / 1625 := by norm_num [F]
  have hleaf5_of : ∀ {L : Finset ℕ}, L ⊆ P \ F →
      (∀ p ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 5 F) →
      ∀ p ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 5 := by
    intro L hLP hleaf p hp c hc hc2 hd
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp (hLP hp)
    have hmem := hleaf p hp c hc hc2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h7u p hpP hd) (fun he => hpF (by simp [F, he]))
    · exact absurd hd (h13cl p hpP)
    · exact absurd (h79u p hpP hd) (fun he => hpF (by simp [F, he]))
    · exact absurd (h157u p hpP hd) (fun he => hpF (by simp [F, he]))
    · exact absurd hd (h313cl p hpP)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 19 / 14 else if x = 19 then 20 / 19 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    simp only [β, if_neg e3, if_neg e19]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_rfl⟩
  have hstep : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c', c'.Prime → c' ≠ 2 → c' ∉ insert 5 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c _ hd hmin hne
    have hpP := (Finset.mem_sdiff.mp hp).1
    by_cases e3 : c = 3
    · subst c
      have hpq := src3 p hpP hd
      have hp113 : 113 ≤ p := by simpa only [hpq] using hq113
      have hfar : β p ≤ ((113 : ℚ) + 1) / (113 - 1) :=
        (hBd p hp).2.trans (B_anti (by norm_num) hp113)
      have hb := mul_le_mul_of_nonneg_left hfar (by norm_num : (0 : ℚ) ≤ 1 + 1 / 3)
      change (1 + 1 / (3 : ℚ)) * β p ≤ 19 / 14
      norm_num at hb ⊢
      exact hb
    by_cases e19 : c = 19
    · subst c
      have hpq := src19 p hpP hd
      have hthree : 3 ∣ p + 1 := by simpa only [hpq] using hq3
      have : (19 : ℕ) ≤ 3 := hmin 3 (by norm_num) (by norm_num) (by simp [F]) hthree
      omega
    exact False.elim (hne (by simp [β, e3, e19]))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β hBd hstep
  have hleaf5 := hleaf5_of hLP hLleaf
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤
      (19 / 14 * (16 / 15) * (64 / 63)) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP (Finset.mem_filter.mp hx).1)).2 (by simp [F, he])
      simp [β', hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
      (fun x hx => (hP' x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, h5⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP hxL)).2 (by simp [F, he])
        simp only [β', if_neg hx7]
        exact ⟨hpos x hxL, (hBd x (hLP hxL)).2⟩)
      (by norm_num [β', β])
    norm_num [β', β] at h ⊢
    exact h
  let S := L.filter (fun x => 5 ∣ x + 1)
  have hSP : S ⊆ P := fun x hx => (Finset.mem_sdiff.mp (hLP (Finset.mem_filter.mp hx).1)).1
  have hS79 : 79 ∉ S := fun hx => (Finset.mem_sdiff.mp (hLP (Finset.mem_filter.mp hx).1)).2 (by simp [F])
  have hshape : ∀ x ∈ S, ∃ k : ℕ, 1 ≤ k ∧ x + 1 = 2 ^ k * 5 := by
    intro x hx
    have hxL := (Finset.mem_filter.mp hx).1
    have hxd := (Finset.mem_filter.mp hx).2
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 5) (by omega)
      (hleaf5 x hxL)
    have hk1 : 1 ≤ k := by
      by_contra hnot
      have hk0 : k = 0 := by omega
      have hxo := (hP x (hSP hx)).1.odd_of_ne_two (hP x (hSP hx)).2
      have h5o : Odd (5 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj
      rw [← hkj] at h5o
      rcases hxo with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra hnot
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have hd : 5 ∣ 2 ^ k := hkj ▸ hxd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp (Nat.prime_five.dvd_of_dvd_pow hd)
      omega
    have hno25 : ¬ 25 ∣ x + 1 := by
      by_cases hx19 : x = 19
      · subst x; norm_num
      exact Budget.no_twenty_five hP h5P E h5d h79 h19 (hSP hx) (fun he => hS79 (he ▸ hx)) hx19
    have hj2 : j < 2 := by
      by_contra hnot
      apply hno25
      rw [hkj]
      exact dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega : 2 ≤ j)) _
    have hj : j = 1 := by omega
    exact ⟨k, hk1, by simpa [hj] using hkj⟩
  have hcard : (S.erase 19).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx19, hxS⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy19, hyS⟩ := Finset.mem_erase.mp hy
    exact Budget.other_five_unique hP h5P E h5d h79 h19 (hSP hxS) (hSP hyS)
      (fun he => hS79 (he ▸ hxS)) hx19 (fun he => hS79 (he ▸ hyS)) hy19
      (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hyS).2
  have hZ : ∏ x ∈ S, β x ≤ (20 / 19 : ℚ) * (640 / 639) :=
    Ledger.five_leaf_prod_bound β (fun x hx => (hP x (hSP hx)).1) hshape hS79 hcard
      (fun x hx => ⟨(hpos x (Finset.mem_filter.mp hx).1).le, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
      (by norm_num [β])
  have hX : ∏ x ∈ L, β x ≤
      (19 / 14 * (16 / 15) * (64 / 63) * (2048 / 2047)) * (20 / 19 * (640 / 639)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) (by norm_num)
  have hbound := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [hKK] at hbound
  have ha6 : 6 ≤ a := by have := Nat.mod_le a 12; omega
  have hpow : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha6)
  have hup : (1 : ℚ) + 1 / 2 ^ a ≤ 65 / 64 := by norm_num at hpow ⊢; linarith
  have hfinal : (2 : ℚ) < 2 := lt_of_le_of_lt
    (hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup (by norm_num)) (by norm_num)))
    numerical_certificate
  exact (lt_irrefl (2 : ℚ)) hfinal


end OMA.SharedThreeNineteen
