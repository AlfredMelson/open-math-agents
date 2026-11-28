import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum

/-!
# Necessary support configurations for the repeated prime 19

Let n be unitary perfect, let 19 be its unique repeated odd prime, and assume
5 divides n and a = v₂(n) is even with a ≥ 32. The theorem
`Core19Library.Core19Structure.necessary_configuration` proves that 16 divides
v₁₉(n), 7 divides n, and one of these two necessary configurations holds:

* 13 does not divide n, while 31 and 37 do;
* 13, 127 and 151 divide n.

The stronger support lemma also excludes 31, 37 and 103 in the second case.
Both remaining configurations require further work.

Credits and provenance:
* @adammcarter: the accepted path, Mersenne and geometric estimates reproduced
  in RootLibrary and GraphLibrary.
* @AtTheGallows: the split-context and finite rational-table architecture of
  PR #44492, head 7e99b55047447d12567354fdbb97c7b6ca731694, for repeated cores 7/31.
* @AlfredMelson: this core-19 adaptation, exact root enumeration and six checked
  rational certificates, the exponent-divisibility argument, and the support
  synthesis. Developed in the Left to Solve session of 28 November 2026.

This standalone research file contains only checked proof components. Its sole
OMA import is the accepted R1 reduction, used for the original unitary-perfect
product identity. It does not import private exploratory modules.

Verified with Lean 4.33.1, Formal Conjectures
9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, and OMA
fc0fde8096139d30ba37b859ea2ec2e9cf2a54f2.
-/

/-! AtTheGallows. The path, Mersenne and geometric estimates in RootLibrary and
GraphLibrary reproduce lemmas from adammcarter’s accepted reductions.
The finite weight tables and their application to even exponents are supplied here. -/

/-! Simultaneous valuation bounds for the 3-free unitary-perfect search. -/
namespace Core19Library

namespace SuccessorBudgets
open Finset

abbrev balanced (n : ℕ) := (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n

/-- Count the complete multiplicity from any subset of components. -/
theorem budget {n : ℕ} (hn : n ≠ 0) (h : balanced n) {P : Finset ℕ}
    (sub : P ⊆ n.primeFactors) (r : ℕ) :
    ∑ p ∈ P, (1+p^n.factorization p).factorization r ≤
      (2:ℕ).factorization r + n.factorization r := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r :=
      sum_le_sum_of_subset sub
    _ = (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r :=
      (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
    _ = _ := by rw [h,Nat.factorization_mul (by decide) hn]; rfl


end SuccessorBudgets

namespace SuccessorPaths
open Finset

/-- A simple prime can supply at most one edge in a graph formed by
choosing prime divisors of unitary-component successors. -/
theorem unique_parent {n q p r : ℕ} (hn : n ≠ 0) (bal : SuccessorBudgets.balanced n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hq : q.Prime) (odd : 2 < q)
    (simple : n.factorization q = 1) (dp : q ∣ 1+p^n.factorization p)
    (dr : q ∣ 1+r^n.factorization r) : p = r := by
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have b := SuccessorBudgets.budget hn bal sub q
  rw [sum_pair ne, Nat.factorization_eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (by decide) odd), simple] at b
  have f := hq.factorization_pos_of_dvd (by omega : 1+p^n.factorization p ≠ 0) dp
  have g := hq.factorization_pos_of_dvd (by omega : 1+r^n.factorization r ≠ 0) dr
  omega

/-- The multiplier on an edge between two simple primes in a 3-free
number is 2 modulo 6. -/
theorem multiplier {p q : ℕ} (podd : p%2=1) (qodd : q%2=1)
    (psplit : p%3=1) (qsplit : q%3=1) (edge : q ∣ p+1) :
    ∃ t, p+1 = t*q ∧ t%6=2 := by
  obtain ⟨t,ht⟩ := edge
  refine ⟨t,ht.trans (Nat.mul_comm _ _),?_⟩
  have two := congrArg (· % 2) ht
  have three := congrArg (· % 3) ht
  simp only [Nat.mul_mod, qodd, Nat.one_mul,Nat.mod_mod] at two
  simp only [Nat.mul_mod, qsplit, Nat.one_mul,Nat.mod_mod] at three
  omega

end SuccessorPaths

namespace RootLibrary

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

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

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

theorem B_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have : (1 : ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

end RootLibrary

namespace GraphLibrary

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

theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

theorem zleaf_form {q z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ))
    (hnm : ¬ ∃ k, q + 1 = 2 ^ k) : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf c hc hc2 hcd))
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h' | h'
    · exact absurd h' hq2
    · exact h'
  have hzodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h' | h'
    · exact absurd h' hz2
    · exact h'
  refine ⟨k, j, ?_, ?_, hkj⟩
  · by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkj
    have : (z ^ j) % 2 = 1 := by
      simp [Nat.pow_mod, hzodd]
    omega
  · by_contra hj
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    exact hnm ⟨k, hkj⟩

end GraphLibrary

namespace SplitCoreSupport

private theorem inert_witness (k : ℕ) (res : k%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p%3=2 := by
  induction k using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,res⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at res
    by_cases ar : a%3=2
    · obtain ⟨p,hp,div,m⟩ := ha ar
      exact ⟨p,hp,dvd_mul_of_dvd_left div _,m⟩
    · have br : b%3=2 := by
        have h₁ := Nat.mod_lt a (by decide : 0<3)
        have h₂ := Nat.mod_lt b (by decide : 0<3)
        interval_cases (a%3) <;> interval_cases (b%3) <;> simp_all
      obtain ⟨p,hp,div,m⟩ := hb br
      exact ⟨p,hp,dvd_mul_of_dvd_right div _,m⟩

private theorem supplier {n p q : ℕ} (hn : n ≠ 0) (bal : SuccessorBudgets.balanced n)
    (hp : p ∈ n.primeFactors) (pr : q.Prime) (large : 2<q)
    (hd : q ∣ 1+p^n.factorization p) : q ∈ n.primeFactors := by
  have ds : q ∣ 2*n := by rw [← bal]; exact hd.trans (Finset.dvd_prod_of_mem _ hp)
  exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp ds).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) large),hn⟩

/-- If z is 1 modulo 3 and a is even, the two-component pays for the unique
simple prime x which is 2 modulo 3. No simple successor can contain x or,
apart from x's own successor, the prime 3. -/
theorem split_core_even {n z : ℕ} (hn : n ≠ 0) (bal : SuccessorBudgets.balanced n)
    (two : 2 ∈ n.primeFactors) (ez : z%3=1) (a : Even (n.factorization 2))
    (thin : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r=1) :
    ∃ x ∈ n.primeFactors, 2 < x ∧ x%3=2 ∧ n.factorization x=1 ∧
      x ∣ 1+2^n.factorization 2 ∧ 3 ∈ n.primeFactors ∧ n.factorization 3=1 ∧
      ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z →
        (¬x ∣ r+1) ∧ (r ≠ x → ¬3 ∣ r+1) := by
  obtain ⟨t,ht⟩ := a
  have ha : 2^n.factorization 2 % 3 = 1 := by
    rw [ht, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have residue : (1+2^n.factorization 2)%3=2 := by omega
  obtain ⟨x,px,dx,rx⟩ := inert_witness (1+2^n.factorization 2) residue
  have x2 : x ≠ 2 := by
    rintro rfl
    have pos := Nat.prime_two.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors two)
    have h := dvd_pow_self 2 pos.ne'
    omega
  have xl : 2<x := by have := px.two_le; omega
  have xm := supplier hn bal two px xl dx
  have xe := thin x xm x2 (by omega)
  have dx3 : 3 ∣ 1+x^n.factorization x := by rw [xe,pow_one]; omega
  have three := supplier hn bal xm (q:=3) (by decide) (by decide) dx3
  have e3 := thin 3 three (by decide) (by omega)
  refine ⟨x,xm,xl,rx,xe,dx,three,e3,?_⟩
  intro r rm r2 rz
  have re := thin r rm r2 rz
  constructor
  · intro div
    have h : x ∣ 1+r^n.factorization r := by simpa [re,Nat.add_comm] using div
    exact r2 (SuccessorPaths.unique_parent hn bal rm two px xl xe h dx)
  · intro dr div
    have h : 3 ∣ 1+r^n.factorization r := by simpa [re,Nat.add_comm] using div
    exact dr (SuccessorPaths.unique_parent hn bal rm xm Nat.prime_three (by decide) e3 h dx3)

end SplitCoreSupport

namespace SplitRootBounds
open Finset

abbrev B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

def bounded (w : ℕ → ℚ) (A : ℕ → Prop) (u : ℚ) : Prop :=
  0 ≤ u ∧ ∀ L : Finset ℕ, (∀ q ∈ L, A q) → ∏ q ∈ L, w q ≤ u

theorem bounded_union {w : ℕ → ℚ} {A C : ℕ → Prop} {u v : ℚ}
    (hu : bounded w A u) (hv : bounded w C v) (non : ∀ q, 0 ≤ w q) :
    bounded w (fun q => A q ∨ C q) (u*v) := by
  classical
  refine ⟨mul_nonneg hu.1 hv.1,?_⟩
  intro L mem
  rw [← Finset.prod_filter_mul_prod_filter_not L A w]
  apply mul_le_mul (hu.2 _ (fun q h => (Finset.mem_filter.mp h).2))
    (hv.2 _ (fun q h => (mem q (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2))
    (Finset.prod_nonneg fun q _ => non q) hu.1

theorem small_bound {w : ℕ → ℚ} (hw : ∀ q, 1 ≤ w q) (S : Finset ℕ) :
    bounded w (fun q => q ∈ S) (∏ q ∈ S, w q) := by
  refine ⟨Finset.prod_nonneg (fun q _ => (hw q).trans' (by decide)),?_⟩
  intro L sub
  exact Finset.prod_le_prod_of_subset_of_one_le sub (fun q _ => (hw q).trans' (by decide)) (fun q _ _ => hw q)

theorem mer_bound {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ B q) :
    bounded w (fun q => q.Prime ∧ ∃ k, q+1=2^k)
      ((w 3*w 7*w 31*w 127)*(2048/2047)) := by
  refine ⟨by have := lo 3; have := lo 7; have := lo 31; have := lo 127; positivity,?_⟩
  intro L h
  exact RootLibrary.mersenne_bound w L (fun q hq => (h q hq).1) (fun q hq => (h q hq).2)
    (fun q hq => ⟨lt_of_lt_of_le (by decide) (lo q),hi q (h q hq).1.two_le⟩)
    ⟨lo 3,lo 7,lo 31,lo 127⟩

theorem high_j {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ B q)
    {z : ℕ} (hz : 4≤z) : bounded w (fun q => 2≤q ∧ ∃ k j : ℕ, 1≤k ∧ 3≤j ∧ q+1=2^k*z^j)
    ((z:ℚ)^3/((z:ℚ)^3-3)) := by
  have zq : (4:ℚ) ≤ z := by exact_mod_cast hz
  refine ⟨div_nonneg (by positivity) (by nlinarith [sq_nonneg ((z:ℚ)-4),mul_nonneg (sq_nonneg (z:ℚ)) (show (0:ℚ) ≤ z-4 by linarith)]),?_⟩
  intro L h
  exact (Finset.prod_le_prod (fun q _ => (lo q).trans' (by decide)) (fun q hq => hi q (h q hq).1)).trans
    (RootLibrary.zleaf_bound hz 3 (by decide) L (fun q hq => (h q hq).2))

theorem high_k {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ B q)
    (v : ℕ) (vh : 3 ≤ v) : bounded w (fun q => 2≤q ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*v)
    ((v:ℚ)/((v:ℚ)-2)) := by
  have vq : (3:ℚ) ≤ v := by exact_mod_cast vh
  refine ⟨div_nonneg (by positivity) (by linarith),?_⟩
  intro L h
  exact (Finset.prod_le_prod (fun q _ => (lo q).trans' (by decide)) (fun q hq => hi q (h q hq).1)).trans
    (RootLibrary.fiber_bound vh L (fun q hq => (h q hq).2))

/-- Enumerate the small (k,j) rectangle exactly. The bulk uses three geometric
tails and the Mersenne bound, and is uniform over all finite prime supports. -/
theorem root_rectangle {w : ℕ → ℚ} {z : ℕ} (hz : 4≤z) (lo : ∀ q, 1 ≤ w q)
    (hi : ∀ q, 2≤q → w q ≤ B q) (S : Finset ℕ)
    (small : ∀ k ∈ Finset.range 13, 1≤k → ∀ j ∈ ({1,2}:Finset ℕ),
       let q := 2^k*z^j-1; q.Prime → q%3=1 → q∈S)
    (L : Finset ℕ) (root : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ ∃ k j : ℕ, 1≤k ∧ q+1=2^k*z^j) :
    ∏ q ∈ L, w q ≤
      ((((w 3*w 7*w 31*w 127)*(2048/2047))*(∏ q ∈ S,w q)) *
         (((z:ℚ)^3)/((z:ℚ)^3-3))) *
        (((4096*z:ℕ):ℚ)/(((4096*z:ℕ):ℚ)-2)) *
        (((4096*z^2:ℕ):ℚ)/(((4096*z^2:ℕ):ℚ)-2)) := by
  have nn q := (lo q).trans' (by decide : (0:ℚ)≤1)
  have H := bounded_union (bounded_union (bounded_union (bounded_union (mer_bound lo hi)
      (small_bound lo S) nn) (high_j lo hi hz) nn) (high_k lo hi (4096*z) (by omega)) nn)
      (high_k lo hi (4096*z^2) (by nlinarith [sq_nonneg (z:ℤ)])) nn
  apply H.2 L
  intro q hq
  obtain ⟨pr,mod3,k,j,kpos,eq⟩ := root q hq
  by_cases J : 3≤j
  · exact Or.inl (Or.inl (Or.inr ⟨pr.two_le,k,j,kpos,J,eq⟩))
  by_cases j0 : j=0
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨pr,k,by simpa [j0] using eq⟩)))
  have jmem : j∈({1,2}:Finset ℕ) := by simp; omega
  by_cases K : k≤12
  · have h := small k (Finset.mem_range.mpr (by omega)) kpos j jmem
    have eq' : 2^k*z^j-1=q := by omega
    dsimp only at h
    rw [eq'] at h
    exact Or.inl (Or.inl (Or.inl (Or.inr (h pr mod3))))
  have ind : 1≤k-12 := by omega
  have eq' : q+1=2^(k-12)*(4096*z^j) := by
    calc q+1 = 2^((k-12)+12)*z^j := by rwa [Nat.sub_add_cancel (by omega)]
         _ = _ := by rw [pow_add]; ring
  simp only [Finset.mem_insert,Finset.mem_singleton] at jmem
  rcases jmem with rfl|rfl
  · exact Or.inl (Or.inr ⟨pr.two_le,k-12,ind,by simpa using eq'⟩)
  · exact Or.inr ⟨pr.two_le,k-12,ind,eq'⟩

end SplitRootBounds

namespace SplitForest
open Finset

def vertices (n z x : ℕ) := n.primeFactors \ ({2,z,3,x} : Finset ℕ)

theorem abundance {n z x : ℕ} (hn : n ≠ 0) (bal : SuccessorBudgets.balanced n)
    (hz : z%3=1) (hx : x%3=2) (xl : 2<x) (zl : 3<z)
    (h2 : 2∈n.primeFactors) (h3 : 3∈n.primeFactors) (hmz : z∈n.primeFactors)
    (hmx : x∈n.primeFactors) (thin : ∀ r ∈ n.primeFactors, r≠2 → r≠z → n.factorization r=1) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z)*(4/3)*
      (1+1/(x:ℚ))*(∏ p ∈ vertices n z x, (1+1/(p:ℚ))) = 2 := by
  let F (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have all : ∏ p ∈ n.primeFactors, F p = 2 := by
    have product : ∏ p ∈ n.primeFactors, p^n.factorization p=n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have step : ∏ p ∈ n.primeFactors, F p =
        (∏ p ∈ n.primeFactors, ((1+p^n.factorization p : ℕ):ℚ)) /
        ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ):ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pos := (Nat.prime_of_mem_primeFactors hp).pos
      have nz : (p:ℚ)^n.factorization p ≠ 0 := by positivity
      dsimp [F]
      push_cast
      field_simp
      ring
    rw [step, ← Nat.cast_prod, ← Nat.cast_prod,bal,product]
    push_cast
    field_simp
  have sub : ({2,z,3,x}:Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have split := Finset.prod_sdiff (f:=F) sub
  have zx : z≠x := by omega
  have x3 : x≠3 := by omega
  have fixed : ∏ p ∈ ({2,z,3,x}:Finset ℕ), F p= F 2*F z*(4/3)*(1+1/(x:ℚ)) := by
    simp [F,Finset.prod_insert,show (2:ℕ)≠z by omega,show (2:ℕ)≠x by omega,
      show z≠3 by omega,zx,x3.symm,thin 3 h3 (by decide) (by omega),
      thin x hmx (by omega) zx.symm]
    ring
  have simple : ∏ p ∈ vertices n z x, F p = ∏ p ∈ vertices n z x, (1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [vertices] at hp
    simp [F,thin p (Nat.mem_primeFactors.mpr hp.1) hp.2.1 hp.2.2.1]
  change (∏ p ∈ vertices n z x, F p) * _ = _ at split
  rw [simple,fixed,all] at split
  exact (mul_comm _ _).trans split

/-- A product over the actual split prime support is bounded by products over
roots whose successors have the form 2^k z^j. -/
theorem bound {z : ℕ} {P : Finset ℕ} (hz : z.Prime) (zl : 2<z)
    (prime : ∀ p∈P,p.Prime ∧ 2<p ∧ p%3=1)
    (closed : ∀ p∈P, ∀ q, q.Prime → 2<q → q≠z → q∣p+1 → q∈P)
    (single : ∀ p∈P,∀ r∈P,∀ q∈P,q∣p+1 → q∣r+1 → p=r)
    (w : ℕ → ℚ) (low : ∀ p∈P,1+1/(p:ℚ) ≤ w p)
    (step : ∀ p∈P,∀ c∈P,c∣p+1 →
      (∀ u, u.Prime → u≠2 → u≠z → u∣p+1 → c≤u) →
      (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, L⊆P ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ ∃ k j : ℕ, 1≤k ∧ q+1=2^k*z^j) ∧
      ∏ p∈P,(1+1/(p:ℚ)) ≤ ∏ q∈L,w q := by
  obtain ⟨g,hg⟩ := GraphLibrary.exists_child {z}
  have nz {p} (gp : g p ∈ P) : g p ≠ 1 := (prime _ gp).1.ne_one
  have gp {p} (hp : p∈P) (ne : g p≠1) : g p∈P := by
    obtain ⟨pr,nt,nz⟩ := (hg p).2.2.1 ne
    exact closed p hp _ pr (by have := pr.two_le; omega) (by simpa using nz) (hg p).1
  refine ⟨P.filter (fun p => g p∉P),Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨mem,ng⟩ := Finset.mem_filter.mp hq
    obtain ⟨pr,large,res⟩ := prime q mem
    refine ⟨pr,res,?_⟩
    have g1 : g q=1 := by by_contra nh; exact ng (gp mem nh)
    by_cases pure : ∃ k, q+1=2^k
    · obtain ⟨k,hk⟩ := pure
      have hpos : k≠0 := by
        rintro rfl
        simp only [pow_zero] at hk
        omega
      exact ⟨k,0,by omega,by simpa using hk⟩
    · obtain ⟨k,j,hk,_,eq⟩ := GraphLibrary.zleaf_form hz (by omega) pr (by omega) ((hg q).2.1 g1) pure
      exact ⟨k,j,hk,eq⟩
  · apply GraphLibrary.path_bound g w P.card P rfl (fun p hp => (prime p hp).1.pos) _ _ low
    · intro p hp gp
      apply step p hp (g p) gp (hg p).1
      intro u pu u2 uz div
      exact (hg p).2.2.2 u pu u2 (by simpa using uz) div
    · intro p hp gmem
      have h := GraphLibrary.two_mul_le (prime _ gmem).1 (by have := (prime _ gmem).2.1; omega)
        (prime p hp).1 (by have := (prime p hp).2.1; omega) (hg p).1
      have := (prime _ gmem).2.1
      omega
    · intro p hp r hr gmem eq
      exact single p hp r hr _ gmem (hg p).1 (eq ▸ (hg r).1)

end SplitForest

namespace SplitSetting
open Finset SplitForest

structure Context (n z x : ℕ) : Prop where
  hn : n ≠ 0
  bal : SuccessorBudgets.balanced n
  zs : z.Prime ∧ 4 ≤ z ∧ z%3=1
  two : 2∈n.primeFactors
  mz : z∈n.primeFactors
  mx : x∈n.primeFactors
  xlarge : 2<x
  xres : x%3=2
  three : 3∈n.primeFactors
  thin : ∀ p∈n.primeFactors,p≠2 → p≠z → n.factorization p=1
  reserved : ∀ r∈n.primeFactors,r≠2 → r≠z → (¬x∣r+1) ∧ (r≠x → ¬3∣r+1)
  big : 32≤n.factorization 2
  twice : 2≤n.factorization z

theorem vertex {n z x p : ℕ} : p∈vertices n z x ↔
    p∈n.primeFactors ∧ p≠2 ∧ p≠z ∧ p≠3 ∧ p≠x := by
  simp only [vertices,mem_sdiff,mem_insert,mem_singleton,not_or]

theorem prime {n z x p} (ctx : Context n z x) (hp : p∈vertices n z x) :
    p.Prime ∧ 2<p ∧ p%3=1 := by
  obtain ⟨hm,p2,pz,p3,px⟩ := vertex.mp hp
  have h := Nat.prime_of_mem_primeFactors hm
  have no3 := (ctx.reserved p hm p2 pz).2 px
  have nd : ¬ 3 ∣ p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp d).symm
  have := h.two_le
  exact ⟨h,by omega,by omega⟩

theorem closed {n z x p q} (ctx : Context n z x) (hp : p∈vertices n z x)
    (pr : q.Prime) (large : 2<q) (qz : q≠z) (div : q∣p+1) : q∈vertices n z x := by
  obtain ⟨hm,p2,pz,p3,px⟩ := vertex.mp hp
  have ep := ctx.thin p hm p2 pz
  have prod : 1+p^n.factorization p ∣ 2*n := by rw [← ctx.bal]; exact Finset.dvd_prod_of_mem _ hm
  have d : q∣2*n := by rw [ep,pow_one,Nat.add_comm] at prod; exact div.trans prod
  have qn := (pr.dvd_mul.mp d).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) large)
  obtain ⟨nx,n3⟩ := ctx.reserved p hm p2 pz
  exact vertex.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qn,ctx.hn⟩,by omega,qz,
    fun eq => n3 px (eq ▸ div),fun eq => nx (eq ▸ div)⟩

theorem one_source {n z x p r q} (ctx : Context n z x)
    (hp : p∈vertices n z x) (hr : r∈vertices n z x) (hq : q∈vertices n z x)
    (dp : q∣p+1) (dr : q∣r+1) : p=r := by
  obtain ⟨pm,p2,pz,_,_⟩ := vertex.mp hp
  obtain ⟨rm,r2,rz,_,_⟩ := vertex.mp hr
  obtain ⟨qm,q2,qz,_,_⟩ := vertex.mp hq
  exact SuccessorPaths.unique_parent ctx.hn ctx.bal pm rm (prime ctx hq).1 (prime ctx hq).2.1
    (ctx.thin q qm q2 qz) (by simpa [ctx.thin p pm p2 pz,Nat.add_comm] using dp)
    (by simpa [ctx.thin r rm r2 rz,Nat.add_comm] using dr)

theorem no_square_in_successor {n z x p c} (ctx : Context n z x)
    (hp : p∈vertices n z x) (hc : c∈vertices n z x) : ¬c^2 ∣ p+1 := by
  intro d
  obtain ⟨pm,p2,pz,_,_⟩ := vertex.mp hp
  obtain ⟨cm,c2,cz,_,_⟩ := vertex.mp hc
  have prod : 1+p^n.factorization p ∣ 2*n := by rw [← ctx.bal]; exact Finset.dvd_prod_of_mem _ pm
  rw [ctx.thin p pm p2 pz,pow_one,Nat.add_comm] at prod
  have pr := (prime ctx hc).1
  have bound := (prime ctx hc).2.1
  have cop := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) bound)
  have h := (pr.pow_dvd_iff_le_factorization ctx.hn).mp ((cop.pow_left 2).dvd_of_dvd_mul_left (d.trans prod))
  have := ctx.thin c cm c2 cz
  omega

theorem abund {n z x} (ctx : Context n z x) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z)*(4/3)*
    (1+1/(x:ℚ))*(∏ p∈vertices n z x,(1+1/(p:ℚ))) = 2 := by
  exact abundance ctx.hn ctx.bal ctx.zs.2.2 ctx.xres ctx.xlarge
    (by have := ctx.zs.2.1; omega) ctx.two ctx.three ctx.mz ctx.mx ctx.thin

theorem subset_budget {n z} (ctx : Context n z 5) (S : Finset ℕ) (sub : S⊆vertices n z 5) :
    ∏ p∈S,(1+1/(p:ℚ)) ≤ 5/4 := by
  have base : ∀ p : ℕ, (1:ℚ) ≤ 1+1/(p:ℚ) := by intro p; exact le_add_of_nonneg_right (by positivity)
  have ps := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => (base p).trans' (by decide)) (fun p _ _ => base p)
  have E:=abund ctx
  have u : (1:ℚ) ≤ 1+1/(2:ℚ)^n.factorization 2 := le_add_of_nonneg_right (by positivity)
  have v : (1:ℚ) ≤ 1+1/(z:ℚ)^n.factorization z := le_add_of_nonneg_right (by positivity)
  have uv : (1:ℚ) ≤ (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z) := one_le_mul_of_one_le_of_one_le u v
  have pos := Finset.prod_nonneg (s:=vertices n z 5) (f:=fun p : ℕ => 1+1/(p:ℚ))
    (fun p _ => (base p).trans' (by decide))
  norm_num only [Nat.cast_ofNat,show (1+1/(5:ℚ))=6/5 by norm_num] at E
  apply ps.trans
  nlinarith [mul_nonneg (sub_nonneg.mpr uv) pos]

theorem no181 {n z} (ctx : Context n z 5) (z7 : z ≠ 7) (z13 : z ≠ 13) :
    181∉vertices n z 5 := by
  intro h
  have q := closed ctx h (q:=13) (by norm_num) (by decide) z13.symm (by decide)
  have r := closed ctx h (q:=7) (by decide) (by decide) z7.symm (by decide)
  have eq := one_source ctx h q r (by decide) (by decide)
  omega

end SplitSetting


end Core19Library

namespace Core19Library.SplitSetting

/-- Assemble the split context for the even-exponent, 5-divisible core 19 case. -/
theorem context_and_seed_of_even {n : ℕ} (hn : n ≠ 0)
    (bal : SuccessorBudgets.balanced n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (even : Even (n.factorization 2)) (five : 5∣n)
    (big : 32≤n.factorization 2) : Context n 19 5 ∧ 5∣1+2^n.factorization 2 := by
  obtain ⟨pr,z2,sq⟩ := (unique 19).mpr rfl
  have e := (pr.pow_dvd_iff_le_factorization hn).mp sq
  have zm := Nat.mem_primeFactors.mpr
    ⟨pr,(dvd_pow_self 19 (by decide : (2:ℕ)≠0)).trans sq,hn⟩
  have two := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0),hn⟩
  have thin (p : ℕ) (mem : p∈n.primeFactors) (p2 : p≠2) (pz : p≠19) :
      n.factorization p=1 := by
    have q := Nat.prime_of_mem_primeFactors mem
    have lo := q.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤n.factorization p := fun hd =>
      pz ((unique p).mp ⟨q,p2,(q.pow_dvd_iff_le_factorization hn).mpr hd⟩)
    omega
  obtain ⟨x,mx,xl,xr,_,seed,three,_,reserved⟩ :=
    SplitCoreSupport.split_core_even hn bal two (by decide : 19%3=1) even thin
  have five_mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,hn⟩
  have x5 : x=5 := by
    by_contra ne
    exact (reserved 5 five_mem (by decide) (by decide)).2 (fun h => ne h.symm) (by decide)
  subst x
  exact ⟨⟨hn,bal,⟨by decide,by decide,by decide⟩,two,zm,mx,xl,xr,three,thin,reserved,big,e⟩,seed⟩

theorem context_of_even {n : ℕ} (hn : n ≠ 0)
    (bal : SuccessorBudgets.balanced n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (even : Even (n.factorization 2)) (five : 5∣n)
    (big : 32≤n.factorization 2) : Context n 19 5 :=
  (context_and_seed_of_even hn bal unique even five big).1

theorem seed5_of_even {n : ℕ} (hn : n ≠ 0)
    (bal : SuccessorBudgets.balanced n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (even : Even (n.factorization 2)) (five : 5∣n)
    (big : 32≤n.factorization 2) : 5∣1+2^n.factorization 2 :=
  (context_and_seed_of_even hn bal unique even five big).2

end Core19Library.SplitSetting

namespace Core19Library.Core19Exponent

open Finset SplitSetting SplitForest

theorem odd_multiple_lift {e d : ℕ} (he : e % (2*d) = d) :
    19^d+1 ∣ 1+19^e := by
  have eq : e = d * (2 * (e / (2*d)) + 1) := by
    have h := Nat.mod_add_div e (2*d)
    nlinarith
  have odd : Odd (2*(e/(2*d))+1) := ⟨e/(2*d), by omega⟩
  have lift := odd.nat_add_dvd_pow_add_pow (19^d) 1
  simp only [one_pow] at lift
  rw [← pow_mul, ← eq] at lift
  simpa [Nat.add_comm] using lift

theorem core_divisor_mem {n q : ℕ} (ctx : Context n 19 5)
    (hq : q.Prime) (large : 2<q) (hd : q ∣ 1+19^n.factorization 19) :
    q∈n.primeFactors := by
  have prod : 1+19^n.factorization 19 ∣ 2*n := by
    rw [← ctx.bal]
    exact Finset.dvd_prod_of_mem _ ctx.mz
  have d : q ∣ 2*n := hd.trans prod
  have qn := (hq.dvd_mul.mp d).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) large)
  exact Nat.mem_primeFactors.mpr ⟨hq,qn,ctx.hn⟩

theorem divisible_eight {n : ℕ} (ctx : Context n 19 5)
    (seed : 5 ∣ 1+2^n.factorization 2) : 8 ∣ n.factorization 19 := by
  have h1 : n.factorization 19 % 2 ≠ 1 := by
    intro h
    have lift := odd_multiple_lift (d:=1) h
    have d : 5 ∣ 1+19^n.factorization 19 :=
      (by norm_num : 5 ∣ 19^1+1).trans lift
    have eq := SuccessorPaths.unique_parent ctx.hn ctx.bal ctx.mz ctx.two
      (by norm_num : Nat.Prime 5) (by decide)
      (ctx.thin 5 ctx.mx (by decide) (by decide)) d seed
    norm_num at eq
  have h2 : n.factorization 19 % 4 ≠ 2 := by
    intro h
    have lift := odd_multiple_lift (d:=2) h
    have d : 181 ∣ 1+19^n.factorization 19 :=
      (by norm_num : 181 ∣ 19^2+1).trans lift
    have mem := core_divisor_mem ctx (q:=181) (by norm_num) (by decide) d
    have vertex : 181∈vertices n 19 5 :=
      SplitSetting.vertex.mpr ⟨mem,by decide,by decide,by decide,by decide⟩
    exact SplitSetting.no181 ctx (by decide) (by decide) vertex
  have h4 : n.factorization 19 % 8 ≠ 4 := by
    intro h
    have lift := odd_multiple_lift (d:=4) h
    have d : 17 ∣ 1+19^n.factorization 19 :=
      (by norm_num : 17 ∣ 19^4+1).trans lift
    have mem := core_divisor_mem ctx (q:=17) (by norm_num) (by decide) d
    have vertex : 17∈vertices n 19 5 :=
      SplitSetting.vertex.mpr ⟨mem,by decide,by decide,by decide,by decide⟩
    have residue := (SplitSetting.prime ctx vertex).2.2
    norm_num at residue
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem divisible_sixteen {n : ℕ} (ctx : Context n 19 5)
    (seed : 5 ∣ 1+2^n.factorization 2) : 16 ∣ n.factorization 19 := by
  have h8 := divisible_eight ctx seed
  have hclass : n.factorization 19 % 16 ≠ 8 := by
    intro h
    have lift := odd_multiple_lift (d:=8) h
    have d : 563377 ∣ 1+19^n.factorization 19 :=
      (by norm_num : 563377 ∣ 19^8+1).trans lift
    have mem := core_divisor_mem ctx (q:=563377) (by norm_num) (by decide) d
    have vertex : 563377∈vertices n 19 5 :=
      SplitSetting.vertex.mpr ⟨mem,by decide,by decide,by decide,by decide⟩
    have v101 := SplitSetting.closed ctx vertex (q:=101)
      (by norm_num) (by decide) (by decide) (by norm_num)
    have residue := (SplitSetting.prime ctx v101).2.2
    norm_num at residue
  have hm := Nat.mod_eq_zero_of_dvd h8
  apply Nat.dvd_of_mod_eq_zero
  omega

end Core19Library.Core19Exponent

namespace Core19Library

namespace CheckedWeights
open SplitRootBounds Finset

structure Table where
  z : ℕ
  minX : ℕ
  minE : ℕ
  bad : List ℕ
  caps : List (ℕ × ℚ)


def tiny (C : Table) : Finset ℕ :=
  {37,151,607,2887,11551,184831,739327}

def weight (C : Table) (p : ℕ) : ℚ :=
  if p<2 ∨ p=3 ∨ p=C.z ∨ p∈C.bad then 1 else (C.caps.lookup p).getD (B p)

-- Only the 62 possible cofactors are tested for each exceptional child.
def allowed (C : Table) (c t : ℕ) : Prop :=
  let r := t*c-1
  t%6=2 ∧ r.Prime ∧ r≠C.z ∧ r∉C.bad ∧ (C.minX=5 ∧ C.z=19 → r%5≠4) ∧
    (¬c ∣ t) ∧ (∀ u ∈ Finset.range 62, u.Prime → u≠2 → u≠C.z → u∣t → c≤u) ∧
    (∀ u ∈ C.bad, ¬u ∣ r+1)


def good (C : Table) : Prop :=
  (C.z=19) ∧ 5≤C.minX ∧
  (∀ row ∈ C.caps, 2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤B row.1 ∧
    (1+1/(row.1:ℚ))*B (62*row.1-1) ≤ row.2 ∧
    ∀ t ∈ Finset.range 62, allowed C row.1 t →
      (1+1/(row.1:ℚ))*weight C (t*row.1-1)≤row.2) ∧
  (∀ k ∈ Finset.range 13, 1≤k → ∀ j ∈ ({1,2}:Finset ℕ),
    let q := 2^k*C.z^j-1; q.Prime → q%3=1 → q∈tiny C) ∧
  (1+1/(2:ℚ)^32)*(1+1/(C.z:ℚ)^C.minE)*(4/3)*(1+1/(C.minX:ℚ))*
    (((((weight C 3*weight C 7*weight C 31*weight C 127)*(2048/2047))*
      (∏ q ∈ tiny C,weight C q))*((C.z:ℚ)^3/((C.z:ℚ)^3-3)))*
      (((4096*C.z:ℕ):ℚ)/(((4096*C.z:ℕ):ℚ)-2))*
      (((4096*C.z^2:ℕ):ℚ)/(((4096*C.z^2:ℕ):ℚ)-2))) < 2


theorem lookup_mem {l : List (ℕ × ℚ)} {p : ℕ} {r : ℚ} (h : l.lookup p=some r) : (p,r)∈l := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

theorem table_bounds {C : Table} (G : good C) : (∀ p, 1≤weight C p) ∧
    (∀ p, 2≤p → weight C p≤B p) ∧
    (∀ p, 2≤p → p≠3 → p≠C.z → p∉C.bad → 1+1/(p:ℚ)≤weight C p) := by
  have caps := G.2.2.1
  have bounds (p : ℕ) (lo : 2≤p) : 1+1/(p:ℚ) ≤ B p := RootLibrary.one_add_le_B lo
  have nn (p : ℕ) : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  have v (p : ℕ) (r : ℚ) (h : C.caps.lookup p=some r) :=
    caps (p,r) (lookup_mem h)
  refine ⟨?_,?_,?_⟩
  · intro p
    unfold weight
    split
    · rfl
    · rename_i h
      cases hv : C.caps.lookup p with
      | none => exact (bounds p (by omega)).trans' (by linarith [nn p])
      | some u => exact (v p u hv).2.1.trans' (by linarith [nn p])
  · intro p lo
    unfold weight
    split
    · exact (bounds p lo).trans' (by linarith [nn p])
    · cases hv : C.caps.lookup p with
      | none => exact le_rfl
      | some u => exact (v p u hv).2.2.1
  · intro p lo n3 nz nbad
    rw [weight,if_neg (by simp [not_lt.mpr lo,n3,nz,nbad] : ¬(p<2 ∨ p=3 ∨ p=C.z ∨ p∈C.bad))]
    cases hv : C.caps.lookup p with
    | none => exact bounds p lo
    | some u => exact (v p u hv).2.1
end CheckedWeights

namespace CheckedWeights
open SplitRootBounds Finset

theorem small_moduli {C : Table} (Z : C.z=19) :
    ∀ k ∈ Finset.range 13, 1≤k → ∀ j ∈ ({1,2}:Finset ℕ),
    let q := 2^k*C.z^j-1; q.Prime → q%3=1 → q∈tiny C := by
  intro k hk klo j hj
  have khi := Finset.mem_range.mp hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl <;> interval_cases k <;> norm_num [tiny,Z]

end CheckedWeights

namespace CheckedWeights
open SplitRootBounds SplitForest SplitSetting Finset

structure Fits {n z x : ℕ} (ctx : Context n z x) (C : Table) : Prop where
  cz : C.z=z
  xmin : C.minX≤x
  five : C.minX=5 ∧ C.z=19 → x=5
  exponent : C.minE≤n.factorization z
  badprime : ∀ u∈C.bad,u.Prime ∧ 2<u ∧ u≠z
  misses : ∀ u∈C.bad,u∉vertices n z x

theorem weighted_step {n z x p c : ℕ} {C : Table}
    (ctx : Context n z x) (fit : Fits ctx C) (G : good C)
    (hp : p∈vertices n z x) (hc : c∈vertices n z x) (div : c∣p+1)
    (least : ∀ u, u.Prime → u≠2 → u≠z → u∣p+1 → c≤u) :
    (1+1/(c:ℚ))*weight C p ≤ weight C c := by
  have pc := prime ctx hc
  have pp := prime ctx hp
  obtain ⟨_,_,cz,c3,_⟩ := vertex.mp hc
  obtain ⟨pm,p2,pz,_,_⟩ := vertex.mp hp
  have cb : c∉C.bad := fun h => fit.misses c h hc
  have pb : p∉C.bad := fun h => fit.misses p h hp
  have nc : ¬(c<2 ∨ c=3 ∨ c=C.z ∨ c∈C.bad) := by rw [fit.cz]; have := pc.2.1; simp [show ¬c<2 by omega,c3,cz,cb]
  obtain ⟨t,eq,res⟩ := SuccessorPaths.multiplier
    (Nat.odd_iff.mp (pp.1.odd_of_ne_two p2)) (Nat.odd_iff.mp (pc.1.odd_of_ne_two (by have := pc.2.1; omega)))
    pp.2.2 pc.2.2 div
  have ne : p=t*c-1 := by omega
  have hi := (table_bounds G).2.1 p (by have := pp.2.1; omega)
  have wc : weight C c = (C.caps.lookup c).getD (B c) := if_neg nc
  rw [wc]
  cases hv : C.caps.lookup c with
  | none =>
    have step := GraphLibrary.two_mul_le pc.1 (by have := pc.2.1; omega) pp.1 p2 div
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (RootLibrary.B_step (by have := pc.2.1; omega) step)
  | some v =>
    have b := G.2.2.1 (c,v) (lookup_mem hv)
    by_cases tsmall : t<62
    · have allowed : allowed C c t := by
        dsimp only [CheckedWeights.allowed]
        rw [← ne]
        refine ⟨res,pp.1,(by simpa [fit.cz] using pz),pb,?_,?_,?_,?_⟩
        · intro cond md
          have nx := (ctx.reserved p pm p2 pz).1
          rw [fit.five cond] at nx
          omega
        · intro dt
          apply no_square_in_successor ctx hp hc
          rw [eq,pow_two]
          exact mul_dvd_mul dt (dvd_refl c)
        · intro u _ pr u2 uz ud
          exact least u pr u2 (by simpa [fit.cz] using uz) (by rw [eq]; exact dvd_mul_of_dvd_left ud c)
        · intro u ub ud
          -- Only prime entries distinct from 2,z can be forbidden markers.
          have facts := fit.badprime u ub
          exact fit.misses u ub (closed ctx hp facts.1 facts.2.1 facts.2.2 ud)
      simpa [← ne] using b.2.2.2.2 t (mem_range.mpr tsmall) allowed
    · have le : 62*c-1≤p := by have := Nat.mul_le_mul_right c (by omega : 62≤t); omega
      have clo := pc.2.1
      exact (mul_le_mul_of_nonneg_left (hi.trans (RootLibrary.B_anti (by omega) le)) (by positivity)).trans b.2.2.2.1

end CheckedWeights

namespace Core19Case
open CheckedWeights SplitRootBounds SplitSetting SplitForest Finset

theorem no_context {n z x : ℕ} (ctx : Context n z x) (C : Table) (G : good C) (F : Fits ctx C) : False := by
  have h := table_bounds G
  have pr : z.Prime := ctx.zs.1
  have zl : 4≤z := ctx.zs.2.1
  have low (p : ℕ) (hp : p∈vertices n z x) : 1+1/(p:ℚ) ≤ weight C p := by
    obtain ⟨_,_,pz,p3,_⟩ := vertex.mp hp
    have large := (prime ctx hp).2.1
    exact h.2.2 p (by omega) p3 (by rwa [F.cz]) (fun absent => F.misses p absent hp)
  obtain ⟨L,_,roots,paths⟩ := SplitForest.bound pr (by omega : 2<z)
    (fun _ hp => prime ctx hp) (fun _ hp _ pr l nz hd => closed ctx hp pr l nz hd)
    (fun _ hp _ hr _ hq => one_source ctx hp hr hq) (weight C) low
    (fun _ hp _ hc => weighted_step ctx F G hp hc)
  have cz : 4≤C.z := F.cz ▸ zl
  have rootC : ∀ q∈L, q.Prime ∧ q%3=1 ∧ ∃ k j : ℕ, 1≤k ∧ q+1=2^k*C.z^j := by rwa [F.cz]
  have bound := root_rectangle cz h.1 h.2.1 (tiny C) G.2.2.2.1 L rootC
  have numeric := G.2.2.2.2
  have posx : (0:ℚ)<C.minX := by exact_mod_cast (by have := G.2.1; omega : 0<C.minX)
  have xle : (C.minX:ℚ) ≤ x := by exact_mod_cast F.xmin
  have xfactor : 1+1/(x:ℚ)≤1+1/(C.minX:ℚ) := add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le posx xle)
  have a2 : (2:ℚ)^32 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) ctx.big
  have afactor : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/(2:ℚ)^32 :=
    add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity) a2)
  have zq : (4:ℚ) ≤ z := by exact_mod_cast zl
  have z2 : (z:ℚ)^C.minE ≤ z^n.factorization z := pow_le_pow_right₀ (by linarith) F.exponent
  have zfactor : 1+1/(z:ℚ)^n.factorization z ≤ 1+1/(C.z:ℚ)^C.minE := by
    rw [F.cz]
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity) z2)
  have E:=abund ctx
  have vp := paths.trans bound
  have posprod : (0:ℚ) ≤ ∏ p∈vertices n z x,(1+1/(p:ℚ)) := prod_nonneg fun p _ => by positivity
  have pref : (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z)*(4/3)*(1+1/(x:ℚ)) ≤
      (1+1/(2:ℚ)^32)*(1+1/(C.z:ℚ)^C.minE)*(4/3)*(1+1/(C.minX:ℚ)) := by gcongr
  have combined := mul_le_mul pref vp posprod (by positivity)
  rw [E] at combined
  exact (not_lt_of_ge combined) numeric

end Core19Case

end Core19Library

namespace Core19Library.CheckedWeights
open SplitRootBounds SplitForest SplitSetting Finset

/-- The branch in which the simple prime 7 is absent needs no exceptional cap. -/
def rowNo7 : Table := ⟨19,5,2,[7],[]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem goodNo7 : good rowNo7 := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · simp [rowNo7]
  · norm_num [weight,tiny,rowNo7,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

theorem seven_mem {n : ℕ} (ctx : Context n 19 5) : 7∈vertices n 19 5 := by
  by_contra h
  apply Core19Case.no_context ctx rowNo7 goodNo7
  refine ⟨rfl,le_rfl,fun _ => rfl,ctx.twice,?_,?_⟩
  · norm_num [rowNo7]
  · simpa [rowNo7] using h

end Core19Library.CheckedWeights

namespace Core19Library.CheckedWeights
open SplitRootBounds SplitForest SplitSetting Finset

def rowNo13No31 : Table := ⟨19,5,8,[13,31],[(7,21824/18999),(37,1178/1131),(73,1147/1131),(127,124/123),(151,150784/149745),(223,992/987),(307,19096/18999),(607,11552/11523),(613,19034/18999),(1213,11533/11523),(1783,6913/6909),(2887,46208/46191),(4831,149792/149745),(4903,19003/18999),(5737,88939/88923),(9661,149761/149745)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem good_rowNo13No31 : good rowNo13No31 := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · intro row hrow
    simp only [rowNo13No31,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · exact False.elim ((by norm_num : ¬Nat.Prime 55) hprime)
      · exact False.elim (hsquare (by decide))
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · exact False.elim (hsupplier 13 (by norm_num [rowNo13No31]) (by decide))
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · exact False.elim ((by norm_num : ¬Nat.Prime 265) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 391) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 145) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 583) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 1897) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 2335) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 2773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 3211) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 3649) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 4087) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1015) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 4063) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 4825) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 5587) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 6349) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 7111) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 301) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1207) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 3925) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 445) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 1225) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 2425) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 9703) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 24259) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31537) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 38815) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 3565) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 14263) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 24961) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 35659) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 46357) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57055) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 67753) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 78451) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 89149) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 99847) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 5773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 23095) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 40417) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57739) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 75061) hprime)
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 9805) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 39223) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 68641) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 98059) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 127477) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 156895) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 186313) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 215731) hprime)
      · have h := hfive (by decide : rowNo13No31.minX=5 ∧ rowNo13No31.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 274567) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 11473) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 45895) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 114739) hprime)
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 183583) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 218005) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 252427) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 286849) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 321271) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 19321) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 77287) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 135253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 193219) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 251185) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 309151) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 367117) hprime)
      · have h := hleast 11 (by decide) (by decide) (by decide) (by norm_num [rowNo13No31]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 483049) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 541015) hprime)
  · norm_num [weight,tiny,rowNo13No31,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

def rowNo13No37 : Table := ⟨19,5,8,[13,37],[(7,21824/18999),(31,8192/7791),(61,7936/7791),(127,124/123),(151,150784/149745),(223,992/987),(307,19096/18999),(487,7808/7791),(607,11552/11523),(613,19034/18999),(1213,11533/11523),(1783,6913/6909),(2887,46208/46191),(4831,149792/149745),(4903,19003/18999),(5737,88939/88923),(9661,149761/149745)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem good_rowNo13No37 : good rowNo13No37 := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · intro row hrow
    simp only [rowNo13No37,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · exact False.elim ((by norm_num : ¬Nat.Prime 55) hprime)
      · exact False.elim (hsquare (by decide))
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · exact False.elim (hsupplier 13 (by norm_num [rowNo13No37]) (by decide))
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · exact False.elim ((by norm_num : ¬Nat.Prime 265) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 391) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 121) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1015) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 4063) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 4825) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 5587) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 6349) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 7111) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 301) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1207) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 3925) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 445) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 973) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 3895) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 6817) hprime)
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 12661) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 1225) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 2425) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 9703) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 24259) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31537) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 38815) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 3565) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 14263) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 24961) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 35659) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 46357) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57055) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 67753) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 78451) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 89149) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 99847) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 5773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 23095) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 40417) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57739) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 75061) hprime)
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 9805) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 39223) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 68641) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 98059) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 127477) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 156895) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 186313) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 215731) hprime)
      · have h := hfive (by decide : rowNo13No37.minX=5 ∧ rowNo13No37.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 274567) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 11473) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 45895) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 114739) hprime)
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 183583) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 218005) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 252427) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 286849) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 321271) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 19321) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 77287) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 135253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 193219) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 251185) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 309151) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 367117) hprime)
      · have h := hleast 11 (by decide) (by decide) (by decide) (by norm_num [rowNo13No37]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 483049) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 541015) hprime)
  · norm_num [weight,tiny,rowNo13No37,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

def rowA : Table := ⟨19,5,8,[31,37,103,127],[(7,248/201),(13,217/201),(151,150784/149745),(607,11552/11523),(1213,11533/11523),(2887,46208/46191),(4831,149792/149745),(5737,88939/88923),(9661,149761/149745)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem good_rowA : good rowA := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · intro row hrow
    simp only [rowA,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 25) hprime)
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 259) hprime)
      · exact False.elim (hsquare (by decide))
      · exact False.elim ((by norm_num : ¬Nat.Prime 415) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 493) hprime)
      · have h := hleast 11 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 649) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 301) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1207) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowA.minX=5 ∧ rowA.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 3925) hprime)
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 2425) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 9703) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 24259) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31537) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 38815) hprime)
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 5773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 23095) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 40417) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57739) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 75061) hprime)
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 11473) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 45895) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 114739) hprime)
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 183583) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 218005) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 252427) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 286849) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 321271) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 19321) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 77287) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 135253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 193219) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 251185) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 309151) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 367117) hprime)
      · have h := hleast 11 (by decide) (by decide) (by decide) (by norm_num [rowA]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 483049) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 541015) hprime)
  · norm_num [weight,tiny,rowA,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

def rowB : Table := ⟨19,5,8,[31,37,103,151],[(7,248/201),(13,217/201),(127,124/123),(607,11552/11523),(1213,11533/11523),(2887,46208/46191)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem good_rowB : good rowB := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · intro row hrow
    simp only [rowB,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 25) hprime)
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 259) hprime)
      · exact False.elim (hsquare (by decide))
      · exact False.elim ((by norm_num : ¬Nat.Prime 415) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 493) hprime)
      · have h := hleast 11 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 649) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 253) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 1015) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
      · have h := hfive (by decide : rowB.minX=5 ∧ rowB.z=19)
        norm_num at h
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 4063) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 4825) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 5587) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 6349) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 7111) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 2425) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 9703) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowB]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 24259) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31537) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 38815) hprime)
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 5773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 23095) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 40417) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57739) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 75061) hprime)
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons]
  · norm_num [weight,tiny,rowB,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

def rowC : Table := ⟨19,5,8,[31,37,127,151],[(7,3968/3189),(13,3472/3189),(103,3224/3189),(607,11552/11523),(823,3193/3189),(1213,11533/11523),(2887,46208/46191)]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem good_rowC : good rowC := by
  refine ⟨by decide,by decide,?_,small_moduli (by decide),?_⟩
  · intro row hrow
    simp only [rowC,List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 25) hprime)
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowC]) (by decide)
        norm_num at h
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 205) hprime)
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · exact False.elim ((by norm_num : ¬Nat.Prime 1441) hprime)
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 1645) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 6583) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 11521) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 16459) hprime)
      · have h := hleast 13 (by decide) (by decide) (by decide) (by norm_num [rowC]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 26335) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31273) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 36211) hprime)
      · have h := hfive (by decide : rowC.minX=5 ∧ rowC.z=19)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 46087) hprime)
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 2425) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 9703) hprime)
      · have h := hleast 7 (by decide) (by decide) (by decide) (by norm_num [rowC]) (by decide)
        norm_num at h
      · exact False.elim ((by norm_num : ¬Nat.Prime 24259) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 31537) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 38815) hprime)
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
    · refine ⟨by norm_num,by norm_num,by norm_num [B],by norm_num [B],?_⟩
      intro t ht h
      rcases h with ⟨hmod,hprime,hcore,hbad,hfive,hsquare,hleast,hsupplier⟩
      have hlt := Finset.mem_range.mp ht
      have opt : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by omega
      rcases opt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim ((by norm_num : ¬Nat.Prime 5773) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 23095) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 40417) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 57739) hprime)
      · exact False.elim ((by norm_num : ¬Nat.Prime 75061) hprime)
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
      · norm_num [weight,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons]
  · norm_num [weight,tiny,rowC,B,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

end Core19Library.CheckedWeights

namespace Core19Library.Core19Structure

open Finset SplitSetting SplitForest CheckedWeights

/-- Every good table has an excluded vertex that must actually occur. -/
private theorem hit_bad {n : ℕ} (ctx : Context n 19 5)
    (e8 : 8≤n.factorization 19) {C : Table} (G : good C)
    (cz : C.z=19) (xmin : C.minX=5) (emin : C.minE=8)
    (primes : ∀ p∈C.bad,p.Prime ∧ 2<p ∧ p≠19) :
    ∃ p∈C.bad,p∈vertices n 19 5 := by
  by_contra h
  apply Core19Case.no_context ctx C G
  refine ⟨cz,by omega,fun _ => rfl,?_,primes,?_⟩
  · simpa [emin] using e8
  · intro p hp hm
    exact h ⟨p,hp,hm⟩

/-- The five checked tables supply these five support clauses. -/
private theorem support_clauses {n : ℕ} (ctx : Context n 19 5)
    (e8 : 8≤n.factorization 19) :
    (13∈vertices n 19 5 ∨ 31∈vertices n 19 5) ∧
    (13∈vertices n 19 5 ∨ 37∈vertices n 19 5) ∧
    (31∈vertices n 19 5 ∨ 37∈vertices n 19 5 ∨ 103∈vertices n 19 5 ∨ 127∈vertices n 19 5) ∧
    (31∈vertices n 19 5 ∨ 37∈vertices n 19 5 ∨ 103∈vertices n 19 5 ∨ 151∈vertices n 19 5) ∧
    (31∈vertices n 19 5 ∨ 37∈vertices n 19 5 ∨ 127∈vertices n 19 5 ∨ 151∈vertices n 19 5) := by
  have h1 := hit_bad ctx e8 good_rowNo13No31 rfl rfl rfl (by norm_num [rowNo13No31])
  have h2 := hit_bad ctx e8 good_rowNo13No37 rfl rfl rfl (by norm_num [rowNo13No37])
  have hA := hit_bad ctx e8 good_rowA rfl rfl rfl (by norm_num [rowA])
  have hB := hit_bad ctx e8 good_rowB rfl rfl rfl (by norm_num [rowB])
  have hC := hit_bad ctx e8 good_rowC rfl rfl rfl (by norm_num [rowC])
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [rowNo13No31,or_and_right,exists_or] using h1
  · simpa [rowNo13No37,or_and_right,exists_or] using h2
  · simpa [rowA,or_and_right,exists_or] using hA
  · simpa [rowB,or_and_right,exists_or] using hB
  · simpa [rowC,or_and_right,exists_or] using hC

/-- Once 7 and 13 occur, four small subsets are already too abundant. -/
private theorem abundance_exclusions {n : ℕ} (ctx : Context n 19 5)
    (h7 : 7∈vertices n 19 5) (h13 : 13∈vertices n 19 5) :
    31∉vertices n 19 5 ∧ 37∉vertices n 19 5 ∧
    ¬(103∈vertices n 19 5 ∧ 127∈vertices n 19 5) ∧
    ¬(103∈vertices n 19 5 ∧ 151∈vertices n 19 5) := by
  have three {q : ℕ} (hq : q∈vertices n 19 5) :
      ({7,13,q}:Finset ℕ)⊆vertices n 19 5 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have four {q r : ℕ} (hq : q∈vertices n 19 5) (hr : r∈vertices n 19 5) :
      ({7,13,q,r}:Finset ℕ)⊆vertices n 19 5 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨?_,?_,?_,?_⟩
  · intro h31
    have h := subset_budget ctx {7,13,31} (three h31)
    norm_num [Finset.prod_insert] at h
  · intro h37
    have h := subset_budget ctx {7,13,37} (three h37)
    norm_num [Finset.prod_insert] at h
  · rintro ⟨h103,h127⟩
    have h := subset_budget ctx {7,13,103,127} (four h103 h127)
    norm_num [Finset.prod_insert] at h
  · rintro ⟨h103,h151⟩
    have h := subset_budget ctx {7,13,103,151} (four h103 h151)
    norm_num [Finset.prod_insert] at h

/-- The checked cases leave precisely these two necessary support configurations.
This theorem does not assert that either configuration can occur. -/
theorem necessary_support {n : ℕ} (ctx : Context n 19 5)
    (seed : 5∣1+2^n.factorization 2) :
    16∣n.factorization 19 ∧ 7∈vertices n 19 5 ∧
    ((13∉vertices n 19 5 ∧ 31∈vertices n 19 5 ∧ 37∈vertices n 19 5) ∨
      (13∈vertices n 19 5 ∧ 127∈vertices n 19 5 ∧ 151∈vertices n 19 5 ∧
        31∉vertices n 19 5 ∧ 37∉vertices n 19 5 ∧ 103∉vertices n 19 5)) := by
  have e16 := Core19Exponent.divisible_sixteen ctx seed
  have e8 : 8≤n.factorization 19 := by
    have pos : 0<n.factorization 19 := by have := ctx.twice; omega
    have := Nat.le_of_dvd pos e16
    omega
  have h7 := seven_mem ctx
  obtain ⟨h1,h2,hA,hB,hC⟩ := support_clauses ctx e8
  refine ⟨e16,h7,?_⟩
  by_cases h13 : 13∈vertices n 19 5
  · right
    obtain ⟨n31,n37,n103127,n103151⟩ := abundance_exclusions ctx h7 h13
    have cp : 103∈vertices n 19 5 ∨ 127∈vertices n 19 5 :=
      (hA.resolve_left n31).resolve_left n37
    have cq : 103∈vertices n 19 5 ∨ 151∈vertices n 19 5 :=
      (hB.resolve_left n31).resolve_left n37
    have cr : 127∈vertices n 19 5 ∨ 151∈vertices n 19 5 :=
      (hC.resolve_left n31).resolve_left n37
    have n103 : 103∉vertices n 19 5 := by
      intro h103
      rcases cr with h127|h151
      · exact n103127 ⟨h103,h127⟩
      · exact n103151 ⟨h103,h151⟩
    exact ⟨h13,cp.resolve_left n103,cq.resolve_left n103,n31,n37,n103⟩
  · exact Or.inl ⟨h13,h1.resolve_left h13,h2.resolve_left h13⟩

private theorem vertex_iff_dvd {n p : ℕ} (hn : n≠0) (hp : p.Prime)
    (p2 : p≠2) (p19 : p≠19) (p3 : p≠3) (p5 : p≠5) :
    p∈vertices n 19 5 ↔ p∣n := by
  rw [SplitSetting.vertex]
  constructor
  · intro h
    exact Nat.dvd_of_mem_primeFactors h.1
  · intro h
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩,p2,p19,p3,p5⟩

/-- Structural conclusion stated directly in divisibility language. -/
theorem necessary_configuration_of_balanced {n : ℕ} (hn : n≠0)
    (bal : SuccessorBudgets.balanced n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (even : Even (n.factorization 2)) (five : 5∣n)
    (big : 32≤n.factorization 2) :
    16∣n.factorization 19 ∧ 7∣n ∧
    ((¬13∣n ∧ 31∣n ∧ 37∣n) ∨ (13∣n ∧ 127∣n ∧ 151∣n)) := by
  obtain ⟨ctx,seed⟩ := context_and_seed_of_even hn bal unique even five big
  have h := necessary_support ctx seed
  have h7 := vertex_iff_dvd hn (p:=7) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := vertex_iff_dvd hn (p:=13) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 := vertex_iff_dvd hn (p:=31) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h37 := vertex_iff_dvd hn (p:=37) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h127 := vertex_iff_dvd hn (p:=127) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h151 := vertex_iff_dvd hn (p:=151) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.1,h7.mp h.2.1,?_⟩
  rcases h.2.2 with a|b
  · exact Or.inl ⟨fun d => a.1 (h13.mpr d),h31.mp a.2.1,h37.mp a.2.2⟩
  · exact Or.inr ⟨h13.mp b.1,h127.mp b.2.1,h151.mp b.2.2.1⟩

end Core19Library.Core19Structure

namespace Core19Library.Core19Structure

/-- Necessary divisibility configurations for a unitary perfect number whose
unique repeated odd prime is 19, with an even two-exponent at least 32 and
with 5 dividing the number. The two remaining configurations are not excluded. -/
theorem necessary_configuration {n : ℕ}
    (perfect : _root_.Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (even : Even (padicValNat 2 n)) (five : 5∣n)
    (big : 32≤padicValNat 2 n) :
    16∣n.factorization 19 ∧ 7∣n ∧
    ((¬13∣n ∧ 31∣n ∧ 37∣n) ∨ (13∣n ∧ 127∣n ∧ 151∣n)) := by
  have eq := Nat.factorization_def n Nat.prime_two
  rw [← eq] at even big
  exact necessary_configuration_of_balanced perfect.2.ne'
    (_root_.OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect)
    unique even five big

end Core19Library.Core19Structure

#print axioms Core19Library.Core19Structure.necessary_configuration
