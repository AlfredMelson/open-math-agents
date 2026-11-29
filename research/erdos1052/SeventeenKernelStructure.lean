import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Structural constraints for the fixed 3^7, p=17 residual kernel

Supporting research for the p=17 disjunct of PR45381 H3 in
lefttosolve2/open-math-agents. This file does not prove a uniform exponent
bound, does not discharge the registered H3 target, and is not an upstream
proof submission. The numerical support-forcing experiments are separate;
none is assumed as a proved theorem here.

The finite Graham forest machinery is extracted from adammcarter's accepted
reduction, with attribution and exact pin retained below. The normalized
specialization, peeled-17 obligations, reinsertion bridge, and terminal-47
argument were checked at Lean 4.33.1 and the project's pinned Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.

The final terminal-supplier theorem assumes the finite normalized balance,
a 3-adic budget of at most four, and the explicitly stated support
{5,17,19,47,67}. It proves that a supplier of47 divides the binary seed,
is3 modulo8, has exact 2-adic successor valuation2, and has no supplier.
It does not prove that this support is forced.
-/

-- Source component: Core3Graham.lean
/-!
# Finite Graham forest machinery for a normalized 3^7 kernel

The generic lemmas in this file are extracted unchanged from adammcarter's
accepted reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1, pinned to upstream
commit d3ffcb5db2d31a4fc2d237ccf58e67cad19cc8f8. They are replayed here with
narrow Mathlib imports and no original-number or reduction-ancestor imports.
The normalized coefficient-243 specialization follows below.
-/

namespace Core3Graham

open scoped BigOperators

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

end Core3Graham

-- Source component: Core3Seven.lean
/-!
Specialization of the checked finite Graham forest to the normalized coefficient
243 balance. These statements concern only finite sets of primes. Reinserting
17 into the exact p17 residual supplies the hypotheses via P17Reinsert.lean.
-/

namespace Core3Graham

open Finset

theorem kernel243_supported (c : ℕ) (prime : c.Prime) (div : c ∣ 243) :
    c ∈ ({3} : Finset ℕ) := by
  change c ∣ 3 ^ 5 at div
  exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp
    (prime.dvd_of_dvd_pow div))

theorem normalized_successor_closed {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    {c p : ℕ} (prime : c.Prime) (not_two : c ≠ 2) (not_three : c ≠ 3)
    (hp : p ∈ Q) (div : c ∣ p + 1) : c ∈ Q := by
  exact (facts primes kernel243_supported balance).1 c prime not_two
    (by simpa only [mem_singleton] using not_three) p hp div

theorem normalized_unique_supplier {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    {c p r : ℕ} (prime : c.Prime) (not_two : c ≠ 2) (not_three : c ≠ 3)
    (hp : p ∈ Q) (hr : r ∈ Q) (dp : c ∣ p + 1) (dr : c ∣ r + 1) : p = r := by
  exact (facts primes kernel243_supported balance).2.2.1 c prime not_two
    (by simpa only [mem_singleton] using not_three) p hp r hr dp dr

theorem normalized_squarefree_successor {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    {c p : ℕ} (prime : c.Prime) (not_two : c ≠ 2) (not_three : c ≠ 3)
    (hp : p ∈ Q) : ¬ c ^ 2 ∣ p + 1 := by
  obtain ⟨_, _, _, _, _, no_square, _, _⟩ := facts primes kernel243_supported balance
  simpa only [pow_two] using no_square c prime not_two
    (by simpa only [mem_singleton] using not_three) p hp

theorem normalized_seed_disjoint {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    {c p : ℕ} (prime : c.Prime) (not_two : c ≠ 2) (not_three : c ≠ 3)
    (seed : c ∣ 2 ^ a + 1) (hp : p ∈ Q) : ¬ c ∣ p + 1 := by
  obtain ⟨_, _, _, disjoint, _, _, _, _⟩ := facts primes kernel243_supported balance
  exact disjoint c prime not_two
    (by simpa only [mem_singleton] using not_three) seed p hp

theorem normalized_prime_source {a c : ℕ} {Q : Finset ℕ}
    (prime : c.Prime) (not_two : c ≠ 2) (member : c ∈ Q)
    (not_seed : ¬ c ∣ 2 ^ a + 1)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    ∃ q ∈ Q, c ∣ q + 1 := by
  have div : c ∣ 2 ^ (a + 1) * 243 * (∏ q ∈ Q, q) :=
    (dvd_prod_of_mem (fun q : ℕ => q) member).mul_left _
  rw [←balance] at div
  rcases prime.dvd_mul.mp div with left | shifts
  · rcases prime.dvd_mul.mp left with seed | two_power
    · exact (not_seed seed).elim
    · change c ∣ 2 ^ 8 at two_power
      exact (not_two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
        (prime.dvd_of_dvd_pow two_power))).elim
  · exact (Prime.dvd_finsetProd_iff prime.prime _).mp shifts

theorem subset_three_budget {Q S : Finset ℕ}
    (budget : ∑ q ∈ Q, (q + 1).factorization 3 ≤ 4) (sub : S ⊆ Q) :
    ∑ q ∈ S, (q + 1).factorization 3 ≤ 4 :=
  (sum_le_sum_of_subset sub).trans budget

theorem normalized_abundance {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q)) :
    (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) *
      (∏ q ∈ Q, (1 + 1 / (q : ℚ))) = 2 := by
  have product_pos : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) :=
    prod_pos fun q hq => by exact_mod_cast (primes q hq).1.pos
  have cast_balance : ((2 : ℚ) ^ a + 1) * 256 * (∏ q ∈ Q, ((q : ℚ) + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, (q : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at h
    exact h
  have ratio : (∏ q ∈ Q, (1 + 1 / (q : ℚ))) =
      (∏ q ∈ Q, ((q : ℚ) + 1)) / (∏ q ∈ Q, (q : ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro q hq
    have : (0 : ℚ) < q := by exact_mod_cast (primes q hq).1.pos
    field_simp
  have power_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [ratio]
  field_simp
  rw [pow_succ] at cast_balance
  linarith

theorem normalized_seven_forest_subset {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (budget : ∑ q ∈ Q, (q + 1).factorization 3 ≤ 4)
    (weight : ℕ → ℚ)
    (bounds : ∀ q ∈ Q, 1 + 1 / (q : ℚ) ≤ weight q ∧
      weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c) :
    ∃ L : Finset ℕ, L ⊆ Q ∧
      (∀ q ∈ L, ∃ k j : ℕ, q + 1 = 2 ^ k * 3 ^ j) ∧
      (∑ q ∈ L, (q + 1).factorization 3 ≤ 4) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) * (∏ q ∈ L, weight q) := by
  obtain ⟨L, sub, root, bound⟩ := master_gen primes kernel243_supported
    (by decide : 0 < 243) balance weight bounds (by
      intro p hp c hc div least changed
      apply step p hp c hc div ?_ changed
      intro r prime not_two not_three divr
      exact least r prime not_two (by simpa only [mem_singleton] using not_three) divr)
  refine ⟨L, sub, ?_, subset_three_budget budget sub, ?_⟩
  · intro q hq
    exact two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero q)
      (fun r prime not_two div => mem_singleton.mp (root q hq r prime not_two div))
  · exact bound

/-- Use the complete set of smooth roots, preserving every mandatory root.
Enlarging the terminal subset is valid because every path weight is at least one. -/
theorem normalized_seven_forest {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (budget : ∑ q ∈ Q, (q + 1).factorization 3 ≤ 4)
    (weight : ℕ → ℚ)
    (bounds : ∀ q ∈ Q, 1 + 1 / (q : ℚ) ≤ weight q ∧
      weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (step : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p + 1 → c ≤ r) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c) :
    ∃ L : Finset ℕ, L ⊆ Q ∧
      (∀ q : ℕ, q ∈ L ↔ q ∈ Q ∧ ∃ k j : ℕ, q + 1 = 2 ^ k * 3 ^ j) ∧
      (∑ q ∈ L, (q + 1).factorization 3 ≤ 4) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * (256 / 243) * (∏ q ∈ L, weight q) := by
  classical
  obtain ⟨L, sub, root, _, bound⟩ :=
    normalized_seven_forest_subset primes balance budget weight bounds step
  let R := Q.filter (fun q => ∃ k j : ℕ, q + 1 = 2 ^ k * 3 ^ j)
  have subR : R ⊆ Q := filter_subset _ _
  have subLR : L ⊆ R := fun q hq => mem_filter.mpr ⟨sub hq, root q hq⟩
  have one : ∀ q ∈ R, (1 : ℚ) ≤ weight q := by
    intro q hq
    have lower := (bounds q (subR hq)).1
    have nonnegative : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have product_bound : (∏ q ∈ L, weight q) ≤ ∏ q ∈ R, weight q :=
    prod_le_prod_of_subset_of_one_le subLR
      (fun q hq => (zero_le_one : (0 : ℚ) ≤ 1).trans (one q (subLR hq)))
      (fun q hq _ => one q hq)
  refine ⟨R, subR, ?_, subset_three_budget budget subR, ?_⟩
  · intro q
    exact mem_filter
  · exact bound.trans (mul_le_mul_of_nonneg_left product_bound (by positivity))

end Core3Graham

-- Source component: SeventeenResidual.lean
/-!
Elementary supplier obligations for the p = 17 residual kernel in PR45381 H3.
The hypotheses below are weaker than the full residual interface: the 17-adic
argument uses only primality, the absence of 17 from T, the peeled balance,
and the oddness of the two-exponent. No original-number reconstruction or
upstream reduction import is needed.
-/

namespace SeventeenResidual

open Finset

theorem seed_mod_seventeen (a : ℕ) :
    (2 ^ a + 1) % 17 = (2 ^ (a % 8) + 1) % 17 := by
  have split : 2 ^ a = 2 ^ (a % 8) * (2 ^ 8) ^ (a / 8) := by
    calc
      _ = 2 ^ (a % 8 + 8 * (a / 8)) :=
        congrArg (fun k : ℕ => 2 ^ k) (Nat.mod_add_div a 8).symm
      _ = _ := by rw [pow_add, pow_mul]
  have periodic : ((2 ^ 8) ^ (a / 8)) % 17 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [split, Nat.add_mod, Nat.mul_mod, periodic]
  rw [mul_one, Nat.mod_mod]
  exact (Nat.add_mod _ _ _).symm

theorem seventeen_dvd_seed_iff (a : ℕ) :
    17 ∣ 2 ^ a + 1 ↔ a % 8 = 4 := by
  rw [Nat.dvd_iff_mod_eq_zero, seed_mod_seventeen]
  have bound := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases h : a % 8 <;> norm_num

theorem no_seventeen_seed {a : ℕ} (odd : Odd a) : ¬17 ∣ 2 ^ a + 1 := by
  intro div
  have residue := (seventeen_dvd_seed_iff a).mp div
  have parity := Nat.odd_iff.mp odd
  omega

theorem prime_mem_of_dvd_product {T : Finset ℕ} {r : ℕ}
    (primes : ∀ q ∈ T, q.Prime) (prime : r.Prime)
    (div : r ∣ ∏ q ∈ T, q) : r ∈ T := by
  obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp div
  have eq := (Nat.prime_dvd_prime_iff_eq prime (primes q hq)).mp hdiv
  simpa only [eq] using hq

theorem closed_prime_factor {T : Finset ℕ} {a b r : ℕ}
    (primes : ∀ q ∈ T, q.Prime)
    (balance : (2 ^ a + 1) * (∏ q ∈ T, (q + 1)) =
      2 ^ b * 459 * (∏ q ∈ T, q))
    (prime : r.Prime) (not_two : r ≠ 2)
    (div : r ∣ (2 ^ a + 1) * (∏ q ∈ T, (q + 1))) :
    r = 3 ∨ r = 17 ∨ r ∈ T := by
  rw [balance] at div
  rcases prime.dvd_mul.mp div with factor | factor
  · rcases prime.dvd_mul.mp factor with power | constant
    · exact (not_two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
        (prime.dvd_of_dvd_pow power))).elim
    · change r ∣ 3 ^ 3 * 17 at constant
      rcases prime.dvd_mul.mp constant with three | seventeen
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp
          (prime.dvd_of_dvd_pow three))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp seventeen))
  · exact Or.inr (Or.inr (prime_mem_of_dvd_product primes prime factor))

theorem successor_closed {T : Finset ℕ} {a b q r : ℕ}
    (primes : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) =
      2 ^ b * 459 * (∏ p ∈ T, p))
    (hq : q ∈ T) (prime : r.Prime) (not_two : r ≠ 2)
    (div : r ∣ q + 1) : r = 3 ∨ r = 17 ∨ r ∈ T := by
  apply closed_prime_factor primes balance prime not_two
  exact dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun p : ℕ => p + 1) hq)) _

theorem seed_closed {T : Finset ℕ} {a b r : ℕ}
    (primes : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) =
      2 ^ b * 459 * (∏ p ∈ T, p))
    (prime : r.Prime) (not_two : r ≠ 2) (div : r ∣ 2 ^ a + 1) :
    r = 3 ∨ r = 17 ∨ r ∈ T := by
  exact closed_prime_factor primes balance prime not_two (dvd_mul_of_dvd_left div _)

theorem successor_seventeen_sum {T : Finset ℕ} {a b : ℕ}
    (primes : ∀ q ∈ T, q.Prime) (absent : 17 ∉ T) (odd : Odd a)
    (balance : (2 ^ a + 1) * (∏ q ∈ T, (q + 1)) =
      2 ^ b * 459 * (∏ q ∈ T, q)) :
    ∑ q ∈ T, (q + 1).factorization 17 = 1 := by
  have prime17 : Nat.Prime 17 := by decide
  have product_ne : (∏ q ∈ T, q) ≠ 0 :=
    prod_ne_zero_iff.mpr fun q hq => (primes q hq).ne_zero
  have shifts_ne : (∏ q ∈ T, (q + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun q _ => by omega
  have power_ne : (2 ^ b : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have seed_value : (2 ^ a + 1).factorization 17 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (no_seventeen_seed odd)
  have power_value : (2 ^ b).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro div
    have bad : 17 ∣ 2 := prime17.dvd_of_dvd_pow div
    norm_num at bad
  have product_value : (∏ q ∈ T, q).factorization 17 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun div => absent (prime_mem_of_dvd_product primes prime17 div))
  have constant_value : (459 : ℕ).factorization 17 = 1 := by
    change (27 * 17 : ℕ).factorization 17 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17 ∣ 27),
      prime17.factorization_self, zero_add]
  have shifts_value : (∏ q ∈ T, (q + 1)).factorization 17 =
      ∑ q ∈ T, (q + 1).factorization 17 :=
    Nat.factorization_prod_apply (fun q _ => by omega)
  have value := congrArg (fun m : ℕ => m.factorization 17) balance
  have seed_ne : (2 ^ a + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  rw [Nat.factorization_mul seed_ne shifts_ne,
    Nat.factorization_mul (mul_ne_zero power_ne (by decide : (459 : ℕ) ≠ 0)) product_ne,
    Nat.factorization_mul power_ne (by decide : (459 : ℕ) ≠ 0)] at value
  simpa only [Finsupp.add_apply, seed_value, power_value, product_value,
    constant_value, shifts_value, zero_add, add_zero] using value

theorem unique_seventeen_supplier {T : Finset ℕ} {a b : ℕ}
    (primes : ∀ q ∈ T, q.Prime) (absent : 17 ∉ T) (odd : Odd a)
    (balance : (2 ^ a + 1) * (∏ q ∈ T, (q + 1)) =
      2 ^ b * 459 * (∏ q ∈ T, q)) :
    ∃ q ∈ T, (q + 1).factorization 17 = 1 ∧
      ∀ r ∈ T, (17 ∣ r + 1 ↔ r = q) := by
  have total := successor_seventeen_sum primes absent odd balance
  have positive : ∃ q ∈ T, 0 < (q + 1).factorization 17 := by
    by_contra none
    push Not at none
    have zero : ∑ q ∈ T, (q + 1).factorization 17 = 0 := by
      apply sum_eq_zero
      intro q hq
      exact Nat.eq_zero_of_le_zero (none q hq)
    omega
  obtain ⟨q, hq, hpos⟩ := positive
  have le_one : (q + 1).factorization 17 ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ T, (p + 1).factorization 17 :=
        single_le_sum (fun p _ => Nat.zero_le _) hq
      _ = 1 := total
  have exactly : (q + 1).factorization 17 = 1 := by omega
  have prime17 : Nat.Prime 17 := by decide
  have divq : 17 ∣ q + 1 := by
    have := (prime17.pow_dvd_iff_le_factorization (by omega : q + 1 ≠ 0)).mpr hpos
    simpa only [pow_one] using this
  refine ⟨q, hq, exactly, ?_⟩
  intro r hr
  constructor
  · intro divr
    by_contra ne
    have sub : ({r, q} : Finset ℕ) ⊆ T := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hr
      · exact mem_singleton.mp hp ▸ hq
    have sum_bound : (r + 1).factorization 17 + (q + 1).factorization 17 ≤ 1 := by
      calc
        _ = ∑ p ∈ ({r, q} : Finset ℕ), (p + 1).factorization 17 := (sum_pair ne).symm
        _ ≤ ∑ p ∈ T, (p + 1).factorization 17 := sum_le_sum_of_subset sub
        _ = 1 := total
    have rpos := prime17.factorization_pos_of_dvd (by omega : r + 1 ≠ 0) divr
    omega
  · intro eq
    subst r
    exact divq

end SeventeenResidual

-- Source component: P17Reinsert.lean
namespace SeventeenResidual

open Finset

/-- Reinsert the peeled prime 17 in the exact third residual-kernel case.
No unitary-perfect hypothesis, cutoff, or residue sieve is used. -/
theorem reinsert_seventeen {T : Finset ℕ} {a : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
    (h17 : 17 ∉ T)
    (h3 : (∑ p ∈ T, (p + 1).factorization 3) = 2)
    (ha : a = (∑ p ∈ T, (p + 1).factorization 2) + 8)
    (bal : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) =
      2 ^ (∑ p ∈ T, (p + 1).factorization 2) * 459 * (∏ p ∈ T, p)) :
    let Q := insert 17 T
    (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) ∧
    (∑ p ∈ Q, (p + 1).factorization 2) =
      (∑ p ∈ T, (p + 1).factorization 2) + 1 ∧
    (∑ p ∈ Q, (p + 1).factorization 3) = 4 ∧
    a = (∑ p ∈ Q, (p + 1).factorization 2) + 7 ∧
    (2 ^ a + 1) * (∏ p ∈ Q, (p + 1)) =
      2 ^ (∑ p ∈ Q, (p + 1).factorization 2) * 243 * (∏ p ∈ Q, p) := by
  dsimp only
  have h18₂ : (17 + 1 : ℕ).factorization 2 = 1 := by
    change (2 * 3 ^ 2 : ℕ).factorization 2 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (3 : ℕ) ^ 2)]
  have h18₃ : (17 + 1 : ℕ).factorization 3 = 2 := by
    change (2 * 3 ^ 2 : ℕ).factorization 3 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ)),
      Nat.factorization_pow_self Nat.prime_three]
  have w2 : (∑ p ∈ insert 17 T, (p + 1).factorization 2) =
      (∑ p ∈ T, (p + 1).factorization 2) + 1 := by
    rw [sum_insert h17, h18₂, Nat.add_comm]
  have w3 : (∑ p ∈ insert 17 T, (p + 1).factorization 3) = 4 := by
    rw [sum_insert h17, h18₃, h3]
  refine ⟨?_, w2, w3, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by decide, by decide⟩
    · exact hT p hp
  · simpa only [w2, Nat.add_assoc] using ha
  · rw [w2]
    simp only [prod_insert h17]
    calc
      (2 ^ a + 1) * ((17 + 1) * ∏ p ∈ T, (p + 1)) =
          18 * ((2 ^ a + 1) * ∏ p ∈ T, (p + 1)) := by ring
      _ = 18 * (2 ^ (∑ p ∈ T, (p + 1).factorization 2) * 459 * ∏ p ∈ T, p) := by
        rw [bal]
      _ = 2 ^ ((∑ p ∈ T, (p + 1).factorization 2) + 1) * 243 * (17 * ∏ p ∈ T, p) := by
        rw [pow_succ]
        ring

/-- Rescale the reduced balance into the normalized Seven-model form. -/
theorem rescale_balance {Q : Finset ℕ} {a b : ℕ}
    (ha : a = b + 7)
    (bal : (2 ^ a + 1) * (∏ p ∈ Q, (p + 1)) =
      2 ^ b * 243 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ Q, p) := by
  calc
    (2 ^ a + 1) * 256 * (∏ p ∈ Q, (p + 1)) =
        256 * ((2 ^ a + 1) * (∏ p ∈ Q, (p + 1))) := by ring
    _ = 256 * (2 ^ b * 243 * (∏ p ∈ Q, p)) := by rw [bal]
    _ = 2 ^ (a + 1) * 243 * (∏ p ∈ Q, p) := by
      simp only [ha, Nat.add_assoc, pow_add]
      norm_num
      ring

end SeventeenResidual

-- Source component: SeedPrimeModEight.lean
namespace Core3Seed

/-- Every odd prime divisor of `2^a + 1`, for odd `a`, is `1` or `3` modulo `8`.
The proof is the supplementary quadratic-reciprocity law for `-2`. -/
theorem seed_prime_mod_eight {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  have he : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  rcases ha with ⟨k, hk⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
  have hh : k + 1 + (k + 1) = a + 1 := by omega
  rw [← pow_add, hh, pow_succ, he]
  simp


theorem seed_prime_classes {p a : ℕ} (hp : p.Prime)
    (ha : Odd a) (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hd
    simp [Nat.add_mod, Nat.pow_mod, ha0] at hmod
  exact seed_prime_mod_eight hp hp2 ha hd


end Core3Seed

-- Source component: Terminal47Residues.lean
/-!
Independent finite-factor and modular components of the conditional terminal
47-supplier argument. The quadratic-character classification of seed primes
is an explicit hypothesis here and is proved separately by the root agent.
No ancestor reduction imports are used.
-/

namespace Terminal47Residues

open scoped BigOperators

theorem pow_mod_period {b n k : ℕ} (a : ℕ)
    (period : b ^ k ≡ 1 [MOD n]) : b ^ a ≡ b ^ (a % k) [MOD n] := by
  have split : b ^ a = b ^ (a % k) * (b ^ k) ^ (a / k) := by
    calc
      _ = b ^ (a % k + k * (a / k)) :=
        congrArg (fun j : ℕ => b ^ j) (Nat.mod_add_div a k).symm
      _ = _ := by rw [pow_add, pow_mul]
  rw [split]
  simpa using (Nat.ModEq.refl (b ^ (a % k))).mul (Nat.ModEq.pow (a / k) period)

theorem mod_one_of_prime_divisors {N m : ℕ} (nonzero : N ≠ 0)
    (one : ∀ q : ℕ, q.Prime → q ∣ N → q ≡ 1 [MOD m]) : N ≡ 1 [MOD m] := by
  rw [Nat.prod_primeFactors_pow_factorization nonzero]
  apply Nat.ModEq.prod_one
  intro q hq
  simpa using Nat.ModEq.pow (N.factorization q)
    (one q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))

theorem exists_prime_three_mod_eight {N : ℕ} (residue : N % 8 = 3)
    (classes : ∀ q : ℕ, q.Prime → q ∣ N → q % 8 = 1 ∨ q % 8 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 8 = 3 := by
  by_contra none
  have one : N ≡ 1 [MOD 8] := mod_one_of_prime_divisors (by omega) (by
    intro q prime div
    rcases classes q prime div with h | h
    · exact h
    · exact (none ⟨q, prime, div, h⟩).elim)
  change N % 8 = 1 % 8 at one
  omega

theorem seed_div_three_residues {a : ℕ} (large : 3 ≤ a) (odd : Odd a)
    (no_three : ¬ 3 ∣ a) :
    3 ∣ 2 ^ a + 1 ∧ ¬ 3 ∣ (2 ^ a + 1) / 3 ∧ ((2 ^ a + 1) / 3) % 8 = 3 := by
  have parity : a % 2 = 1 := Nat.odd_iff.mp odd
  have amod : a % 3 ≠ 0 := fun h => no_three (Nat.dvd_iff_mod_eq_zero.mpr h)
  have residues : a % 6 = 1 ∨ a % 6 = 5 := by omega
  have periodic : 2 ^ a % 9 = 2 ^ (a % 6) % 9 :=
    pow_mod_period a (by decide : 2 ^ 6 ≡ 1 [MOD 9])
  have seed9 : (2 ^ a + 1) % 9 = 3 ∨ (2 ^ a + 1) % 9 = 6 := by
    rcases residues with h | h
    · left
      rw [Nat.add_mod, periodic, h]
      norm_num
    · right
      rw [Nat.add_mod, periodic, h]
      norm_num
  have three : 3 ∣ 2 ^ a + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  have no_nine : ¬ 9 ∣ 2 ^ a + 1 := by
    intro h
    have := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have restore : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' three
  have no_three_quot : ¬ 3 ∣ (2 ^ a + 1) / 3 := by
    intro h
    apply no_nine
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  have eight : 8 ∣ 2 ^ a := by
    change 2 ^ 3 ∣ 2 ^ a
    exact Nat.pow_dvd_pow 2 large
  have seed8 : (2 ^ a + 1) % 8 = 1 := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp eight]
  have quotient8 : ((2 ^ a + 1) / 3) % 8 = 3 := by
    have equation := congrArg (fun x : ℕ => x % 8) restore
    rw [seed8, Nat.mul_mod] at equation
    omega
  exact ⟨three, no_three_quot, quotient8⟩

theorem exists_non_three_seed_prime {a : ℕ} (large : 3 ≤ a) (odd : Odd a)
    (no_three : ¬ 3 ∣ a)
    (classes : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ 2 ^ a + 1 ∧ q % 8 = 3 := by
  obtain ⟨three, no_three_quot, quotient8⟩ := seed_div_three_residues large odd no_three
  have restore : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' three
  have div : (2 ^ a + 1) / 3 ∣ 2 ^ a + 1 := ⟨3, by omega⟩
  obtain ⟨q, prime, qdiv, qmod⟩ := exists_prime_three_mod_eight quotient8
    (fun q prime qdiv => classes q prime (qdiv.trans div))
  refine ⟨q, prime, ?_, qdiv.trans div, qmod⟩
  intro eq
  exact no_three_quot (eq ▸ qdiv)

theorem cubic_mod_eq_one_forces_three {r n a : ℕ}
    (period : r ^ 3 ≡ 1 [MOD n])
    (first : ¬ r ≡ 1 [MOD n]) (second : ¬ r ^ 2 ≡ 1 [MOD n])
    (eq : r ^ a ≡ 1 [MOD n]) : 3 ∣ a := by
  have reduced : r ^ (a % 3) ≡ 1 [MOD n] := (pow_mod_period a period).symm.trans eq
  have bound := Nat.mod_lt a (by decide : 0 < 3)
  have residues : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rcases residues with h | h | h
  · exact h
  · rw [h, pow_one] at reduced
    exact (first reduced).elim
  · rw [h] at reduced
    exact (second reduced).elim

theorem no_nineteen_seed {a : ℕ} (no_three : ¬ 3 ∣ a) : ¬ 19 ∣ 2 ^ a + 1 := by
  intro div
  have base : 2 ^ a ≡ 18 [MOD 19] := by
    have zero := Nat.dvd_iff_mod_eq_zero.mp div
    have bound := Nat.mod_lt (2 ^ a) (by decide : 0 < 19)
    rw [Nat.add_mod] at zero
    change 2 ^ a % 19 = 18 % 19
    omega
  have powered : (2 ^ 6) ^ a ≡ 1 [MOD 19] := by
    have h := Nat.ModEq.pow 6 base
    rw [← pow_mul, Nat.mul_comm a 6, pow_mul] at h
    exact h.trans (by decide : 18 ^ 6 ≡ 1 [MOD 19])
  have small : 7 ^ a ≡ 1 [MOD 19] :=
    (Nat.ModEq.pow a (by decide : 7 ≡ 2 ^ 6 [MOD 19])).trans powered
  exact no_three (cubic_mod_eq_one_forces_three
    (by decide : 7 ^ 3 ≡ 1 [MOD 19]) (by decide) (by decide) small)

theorem no_sixty_seven_seed {a : ℕ} (no_three : ¬ 3 ∣ a) : ¬ 67 ∣ 2 ^ a + 1 := by
  intro div
  have base : 2 ^ a ≡ 66 [MOD 67] := by
    have zero := Nat.dvd_iff_mod_eq_zero.mp div
    have bound := Nat.mod_lt (2 ^ a) (by decide : 0 < 67)
    rw [Nat.add_mod] at zero
    change 2 ^ a % 67 = 66 % 67
    omega
  have powered : (2 ^ 22) ^ a ≡ 1 [MOD 67] := by
    have h := Nat.ModEq.pow 22 base
    rw [← pow_mul, Nat.mul_comm a 22, pow_mul] at h
    exact h.trans (by decide : 66 ^ 22 ≡ 1 [MOD 67])
  have small : 37 ^ a ≡ 1 [MOD 67] :=
    (Nat.ModEq.pow a (by decide : 37 ≡ 2 ^ 22 [MOD 67])).trans powered
  exact no_three (cubic_mod_eq_one_forces_three
    (by decide : 37 ^ 3 ≡ 1 [MOD 67]) (by decide) (by decide) small)

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1024 in
theorem no_11467_seed {a : ℕ} (no_three : ¬ 3 ∣ a) : ¬ 11467 ∣ 2 ^ a + 1 := by
  intro div
  have base : 2 ^ a ≡ 11466 [MOD 11467] := by
    have zero := Nat.dvd_iff_mod_eq_zero.mp div
    have bound := Nat.mod_lt (2 ^ a) (by decide : 0 < 11467)
    rw [Nat.add_mod] at zero
    change 2 ^ a % 11467 = 11466 % 11467
    omega
  have powered : (2 ^ 546) ^ a ≡ 1 [MOD 11467] := by
    have h := Nat.ModEq.pow 546 base
    rw [← pow_mul, Nat.mul_comm a 546, pow_mul] at h
    exact h.trans (by decide : 11466 ^ 546 ≡ 1 [MOD 11467])
  have small : 8065 ^ a ≡ 1 [MOD 11467] :=
    (Nat.ModEq.pow a (by decide : 8065 ≡ 2 ^ 546 [MOD 11467])).trans powered
  exact no_three (cubic_mod_eq_one_forces_three
    (by decide : 8065 ^ 3 ≡ 1 [MOD 11467]) (by decide) (by decide) small)

end Terminal47Residues

-- Source component: Terminal47Supplier.lean
/-!
The conditional terminal supplier of 47 in the normalized p17 kernel.
Only five forced vertices are needed: 5, 17, 19, 47, 67. The full numerical
support and its abundance cutoff are not hypotheses of this theorem.
-/

namespace Terminal47Supplier

open Finset
open Terminal47Residues

private theorem fixed_three_cost :
    (∑ q ∈ ({5, 17, 47} : Finset ℕ), (q + 1).factorization 3) = 4 := by
  have six : (5 + 1 : ℕ).factorization 3 = 1 := by
    change (2 * 3 : ℕ).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ)),
      Nat.Prime.factorization_self Nat.prime_three]
  have eighteen : (17 + 1 : ℕ).factorization 3 = 2 := by
    change (2 * 3 ^ 2 : ℕ).factorization 3 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ)),
      Nat.factorization_pow_self Nat.prime_three]
  have forty_eight : (47 + 1 : ℕ).factorization 3 = 1 := by
    change (16 * 3 : ℕ).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (16 : ℕ)),
      Nat.Prime.factorization_self Nat.prime_three]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
    six, eighteen, forty_eight]
  norm_num

theorem support_residue_classes {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (no_three : 3 ∉ Q)
    (budget : (∑ q ∈ Q, (q + 1).factorization 3) ≤ 4)
    (five : 5 ∈ Q) (seventeen : 17 ∈ Q) (forty_seven : 47 ∈ Q) :
    ∀ q ∈ Q, q = 5 ∨ q = 17 ∨ q = 47 ∨ q % 3 = 1 := by
  intro q hq
  by_cases eq_five : q = 5
  · exact Or.inl eq_five
  by_cases eq_seventeen : q = 17
  · exact Or.inr (Or.inl eq_seventeen)
  by_cases eq_forty_seven : q = 47
  · exact Or.inr (Or.inr (Or.inl eq_forty_seven))
  refine Or.inr (Or.inr (Or.inr ?_))
  have absent : q ∉ ({5, 17, 47} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨eq_five, eq_seventeen, eq_forty_seven⟩
  have sub : insert q ({5, 17, 47} : Finset ℕ) ⊆ Q := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hq
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact five
    · exact seventeen
    · exact forty_seven
  have bound := Core3Graham.subset_three_budget budget sub
  rw [sum_insert absent, fixed_three_cost] at bound
  have zero : (q + 1).factorization 3 = 0 := by omega
  have no_successor_three : ¬ 3 ∣ q + 1 := by
    intro div
    have pos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) div
    change 0 < (q + 1).factorization 3 at pos
    omega
  have not_zero : q % 3 ≠ 0 := by
    intro eq
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes q hq).1).mp
      (Nat.dvd_iff_mod_eq_zero.mpr eq)
    exact no_three (same.symm ▸ hq)
  have not_two : q % 3 ≠ 2 := by
    intro eq
    apply no_successor_three
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  have bound := Nat.mod_lt q (by decide : 0 < 3)
  omega

theorem two_valuation_of_three_mod_eight {q : ℕ} (residue : q % 8 = 3) :
    (q + 1).factorization 2 = 2 := by
  have four : 2 ^ 2 ∣ q + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change (q + 1) % 4 = 0
    omega
  have no_eight : ¬ 2 ^ 3 ∣ q + 1 := by
    intro h
    have := Nat.dvd_iff_mod_eq_zero.mp h
    change (q + 1) % 8 = 0 at this
    omega
  have lower : 2 ≤ (q + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q + 1 ≠ 0)).mp four
  have upper : ¬ 3 ≤ (q + 1).factorization 2 := fun h =>
    no_eight ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr h)
  omega

theorem forty_seven_dvd_successor {Q : Finset ℕ} {q : ℕ}
    (mod_eight : q % 8 = 3) (mod_three : q % 3 = 1)
    (closed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ q + 1 → r ∈ Q)
    (classes : ∀ r ∈ Q, r = 5 ∨ r = 17 ∨ r = 47 ∨ r % 3 = 1)
    (no_five : ¬ 5 ∣ q + 1) (no_seventeen : ¬ 17 ∣ q + 1) : 47 ∣ q + 1 := by
  by_contra no_forty_seven
  have four : 4 ∣ q + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  have restore : 4 * ((q + 1) / 4) = q + 1 := Nat.mul_div_cancel' four
  have div : (q + 1) / 4 ∣ q + 1 := ⟨4, by omega⟩
  have mod_two : ((q + 1) / 4) % 2 = 1 := by omega
  have mod_three_quot : ((q + 1) / 4) % 3 = 2 := by omega
  have result : (q + 1) / 4 ≡ 1 [MOD 3] :=
    mod_one_of_prime_divisors (by omega) (by
      intro r prime factor
      have shift := factor.trans div
      have not_two : r ≠ 2 := by
        intro eq
        have zero := Nat.dvd_iff_mod_eq_zero.mp (eq ▸ factor)
        omega
      have not_three : r ≠ 3 := by
        intro eq
        have zero := Nat.dvd_iff_mod_eq_zero.mp (eq ▸ factor)
        omega
      rcases classes r (closed r prime not_two not_three shift) with eq | eq | eq | eq
      · exact (no_five (eq ▸ shift)).elim
      · exact (no_seventeen (eq ▸ shift)).elim
      · exact (no_forty_seven (eq ▸ shift)).elim
      · exact eq)
  change ((q + 1) / 4) % 3 = 1 % 3 at result
  omega

theorem supplier_forty_seven_is_seed {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (no_three_vertex : 3 ∉ Q)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (budget : (∑ q ∈ Q, (q + 1).factorization 3) ≤ 4)
    (forced : ({5, 17, 19, 47, 67} : Finset ℕ) ⊆ Q)
    (large : 3 ≤ a) (odd : Odd a) (no_three_exponent : ¬ 3 ∣ a)
    (seed_classes : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3)
    {p : ℕ} (hp : p ∈ Q) (div : 47 ∣ p + 1) :
    p ∣ 2 ^ a + 1 ∧ p % 8 = 3 ∧ (p + 1).factorization 2 = 2 ∧
      ∀ r ∈ Q, ¬ p ∣ r + 1 := by
  have five : 5 ∈ Q := forced (by decide)
  have seventeen : 17 ∈ Q := forced (by decide)
  have nineteen : 19 ∈ Q := forced (by decide)
  have forty_seven : 47 ∈ Q := forced (by decide)
  have sixty_seven : 67 ∈ Q := forced (by decide)
  have classes := support_residue_classes primes no_three_vertex budget five seventeen forty_seven
  obtain ⟨q, prime, not_three, seed, mod_eight⟩ :=
    exists_non_three_seed_prime large odd no_three_exponent seed_classes
  have not_two : q ≠ 2 := by omega
  have hq : q ∈ Q :=
    (Core3Graham.facts primes Core3Graham.kernel243_supported balance).2.1
      q prime not_two (by simpa only [mem_singleton] using not_three) seed
  have mod_three : q % 3 = 1 := by
    rcases classes q hq with h | h | h | h
    · omega
    · omega
    · omega
    · exact h
  have no_five : ¬ 5 ∣ q + 1 := by
    intro d
    have eq := Core3Graham.normalized_unique_supplier primes balance
      (by decide : Nat.Prime 5) (by decide) (by decide) hq nineteen d (by decide)
    exact no_nineteen_seed no_three_exponent (eq ▸ seed)
  have no_seventeen : ¬ 17 ∣ q + 1 := by
    intro d
    have eq := Core3Graham.normalized_unique_supplier primes balance
      (by decide : Nat.Prime 17) (by decide) (by decide) hq sixty_seven d (by decide)
    exact no_sixty_seven_seed no_three_exponent (eq ▸ seed)
  have q_supplies : 47 ∣ q + 1 := forty_seven_dvd_successor mod_eight mod_three
    (fun r prime not_two not_three div =>
      Core3Graham.normalized_successor_closed primes balance prime not_two not_three hq div)
    classes no_five no_seventeen
  have eq := Core3Graham.normalized_unique_supplier primes balance
    (by decide : Nat.Prime 47) (by decide) (by decide) hp hq div q_supplies
  subst p
  refine ⟨seed, mod_eight, two_valuation_of_three_mod_eight mod_eight, ?_⟩
  intro r hr
  exact Core3Graham.normalized_seed_disjoint primes balance prime not_two not_three seed hr

/-- The conditional terminal supplier statement, with the seed-prime
classification discharged by the quadratic-character theorem for -2. -/
theorem terminal_forty_seven_supplier {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (no_three_vertex : 3 ∉ Q)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (budget : (∑ q ∈ Q, (q + 1).factorization 3) ≤ 4)
    (forced : ({5, 17, 19, 47, 67} : Finset ℕ) ⊆ Q)
    (large : 3 ≤ a) (odd : Odd a) (no_three_exponent : ¬ 3 ∣ a)
    {p : ℕ} (hp : p ∈ Q) (div : 47 ∣ p + 1) :
    p ∣ 2 ^ a + 1 ∧ p % 8 = 3 ∧ (p + 1).factorization 2 = 2 ∧
      ∀ r ∈ Q, ¬ p ∣ r + 1 :=
  supplier_forty_seven_is_seed primes no_three_vertex balance budget forced
    large odd no_three_exponent
    (fun _ prime seed => Core3Seed.seed_prime_classes prime odd seed) hp div

/-- A supplier excluded by its cubic modular obstruction cannot be a vertex
once the five-prime support forces the supplier of 47 to come from the seed. -/
theorem no_11467_vertex {a : ℕ} {Q : Finset ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (no_three_vertex : 3 ∉ Q)
    (balance : (2 ^ a + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 243 * (∏ q ∈ Q, q))
    (budget : (∑ q ∈ Q, (q + 1).factorization 3) ≤ 4)
    (forced : ({5, 17, 19, 47, 67} : Finset ℕ) ⊆ Q)
    (large : 3 ≤ a) (odd : Odd a) (no_three_exponent : ¬ 3 ∣ a) : 11467 ∉ Q := by
  intro member
  have seed := (terminal_forty_seven_supplier primes no_three_vertex balance budget forced
    large odd no_three_exponent member (by decide : 47 ∣ 11467 + 1)).1
  exact no_11467_seed no_three_exponent seed

end Terminal47Supplier
