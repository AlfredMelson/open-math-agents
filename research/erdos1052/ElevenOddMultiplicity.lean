import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# The 1-mod-3 multiplicity of the odd binary exponent

When 3 is the sole repeated odd prime and has exponent 11, each 1-mod-3
prime-power layer of the binary exponent forces a different source of 3.
-/

namespace E1052LayerForest

open scoped BigOperators

def edge (P : Finset ℕ) (p c : ℕ) : Prop :=
  p ∈ P ∧ c ∈ P ∧ c ∣ p + 1

noncomputable def closure (P R : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter fun q => ∃ r ∈ R, Relation.ReflTransGen (edge P) r q

theorem mem_closure {P R : Finset ℕ} {q : ℕ} :
    q ∈ closure P R ↔ q ∈ P ∧ ∃ r ∈ R, Relation.ReflTransGen (edge P) r q := by
  classical
  exact Finset.mem_filter

theorem closure_subset (P R : Finset ℕ) : closure P R ⊆ P :=
  fun _ h => (mem_closure.mp h).1

theorem roots_subset {P R : Finset ℕ} (hR : R ⊆ P) : R ⊆ closure P R :=
  fun r hr => mem_closure.mpr ⟨hR hr, r, hr, .refl⟩

theorem closure_step {P R : Finset ℕ} {p q : ℕ}
    (hp : p ∈ closure P R) (he : edge P p q) : q ∈ closure P R := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hp
  exact mem_closure.mpr ⟨he.2.1, r, hr, path.tail he⟩

theorem closure_cases {P R : Finset ℕ} {q : ℕ} (hq : q ∈ closure P R) :
    q ∈ R ∨ ∃ p ∈ closure P R, edge P p q := by
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  cases path with
  | refl => exact Or.inl hr
  | @tail p q path he =>
      exact Or.inr ⟨p, mem_closure.mpr ⟨he.1, r, hr, path⟩, he⟩

private theorem same_source {P : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    {r q : ℕ} (path : Relation.ReflTransGen (edge P) r q)
    (hr : ∀ ⦃p : ℕ⦄, ¬ edge P p r) :
    ∀ s, (∀ ⦃p : ℕ⦄, ¬ edge P p s) → Relation.ReflTransGen (edge P) s q → r = s := by
  induction path with
  | refl =>
      intro s _ other
      cases other with
      | refl => rfl
      | tail _ he => exact False.elim (hr he)
  | @tail p q path he ih =>
      intro s hs other
      cases other with
      | refl => exact False.elim (hs he)
      | @tail p' _ other he' =>
          have hp : p = p' := hparent he he'
          subst p'
          exact ih s hs other

theorem closure_disjoint {P R S : Finset ℕ}
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hR : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hS : ∀ ⦃p s : ℕ⦄, s ∈ S → ¬ edge P p s)
    (hd : Disjoint R S) : Disjoint (closure P R) (closure P S) := by
  refine Finset.disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨_, r, hr, path⟩ := mem_closure.mp hq
  obtain ⟨_, s, hs, other⟩ := mem_closure.mp hq'
  have hrs : r = s := same_source hparent path (fun {_} => hR hr) s (fun {_} => hS hs) other
  exact Finset.disjoint_left.mp hd hr (hrs ▸ hs)

private theorem factorization_prime_product {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  calc
    (∑ p ∈ S, p.factorization r) = ∑ p ∈ S, if p = r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [(hS p hp).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' S r fun _ => 1

private theorem factorization_eq_one {r m : ℕ} (hr : r.Prime) (hm : m ≠ 0)
    (hd : r ∣ m) (hs : ¬ r * r ∣ m) : m.factorization r = 1 := by
  have hl := (hr.dvd_iff_one_le_factorization hm).mp hd
  have hu : ¬ 2 ≤ m.factorization r := fun hb => hs (by
    simpa [pow_two] using (hr.pow_dvd_iff_le_factorization hm).mpr hb)
  omega

theorem closure_balance {P R : Finset ℕ} (hR : R ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hchildren : ∀ ⦃p r : ℕ⦄, p ∈ P → r.Prime → r ≠ 2 → r ≠ 3 →
      r ∣ p + 1 → r ∈ P)
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hroot : ∀ ⦃p r : ℕ⦄, r ∈ R → ¬ edge P p r)
    (hsquare : ∀ ⦃p r : ℕ⦄, edge P p r → ¬ r * r ∣ p + 1)
    (hfree : ∀ q ∈ closure P R, q % 3 ≠ 2) :
    ∃ W : ℕ, (∏ r ∈ R, r) * (∏ q ∈ closure P R, (q + 1)) =
      2 ^ W * ∏ q ∈ closure P R, q := by
  classical
  let C := closure P R
  have hCP : C ⊆ P := closure_subset P R
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => (hP p (hR hp)).1
  have hCp : ∀ p ∈ C, p.Prime := fun p hp => (hP p (hCP hp)).1
  let W := ∑ p ∈ C, (p + 1).factorization 2
  refine ⟨W, ?_⟩
  change (∏ r ∈ R, r) * (∏ q ∈ C, (q + 1)) = 2 ^ W * ∏ q ∈ C, q
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hRp p hp).ne_zero
  have hC0 : (∏ p ∈ C, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hCp p hp).ne_zero
  have hC1pt : ∀ p ∈ C, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hC1 : (∏ p ∈ C, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hC1pt
  have hW : (2 : ℕ) ^ W ≠ 0 := pow_ne_zero _ (by decide)
  apply Nat.eq_of_factorization_eq (mul_ne_zero hR0 hC1) (mul_ne_zero hW hC0)
  intro r
  rw [Nat.factorization_mul hR0 hC1, Nat.factorization_mul hW hC0,
    Finsupp.add_apply, Finsupp.add_apply, factorization_prime_product hRp,
    factorization_prime_product hCp, Nat.factorization_prod_apply hC1pt]
  by_cases hr2 : r = 2
  · subst r
    have h2P : 2 ∉ P := fun h => (hP 2 h).2.1 rfl
    have h2R : 2 ∉ R := fun h => h2P (hR h)
    have h2C : 2 ∉ C := fun h => h2P (hCP h)
    rw [if_neg h2R, if_neg h2C, Nat.factorization_pow_self Nat.prime_two, zero_add, add_zero]
  have h2 : (2 ^ W).factorization r = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Ne.symm hr2]
  rw [h2, zero_add]
  by_cases hr3 : r = 3
  · subst r
    have h3P : 3 ∉ P := fun h => (hP 3 h).2.2 rfl
    have hs : (∑ p ∈ C, (p + 1).factorization 3) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.dvd_iff_mod_eq_zero]
      have := hfree p hp
      omega
    simp [if_neg (fun h => h3P (hR h)), if_neg (fun h => h3P (hCP h)), hs]
  by_cases hr : r.Prime
  · have hsource : ∀ ⦃p : ℕ⦄, p ∈ C → r ∣ p + 1 → edge P p r :=
      fun {_} hp hd => ⟨hCP hp, hchildren (hCP hp) hr hr2 hr3 hd, hd⟩
    by_cases hRr : r ∈ R
    · have hCr : r ∈ C := roots_subset hR hRr
      have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hroot hRr (hsource hp hd)
      simp [hRr, hCr, hs]
    by_cases hCr : r ∈ C
    · obtain ⟨p, hp, he⟩ := (closure_cases hCr).resolve_left hRr
      change p ∈ C at hp
      have hp1 := factorization_eq_one hr (Nat.succ_ne_zero p) he.2.2 (hsquare he)
      have hs : (∑ p' ∈ C, (p' + 1).factorization r) = 1 := by
        calc
          (∑ p' ∈ C, (p' + 1).factorization r) = ∑ p' ∈ C, if p' = p then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro p' hp'
            by_cases heq : p' = p
            · simpa [heq] using hp1
            · rw [if_neg heq]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd => heq (hparent (hsource hp' hd) he)
          _ = 1 := by simp [Finset.sum_ite_eq', hp]
      simp [hRr, hCr, hs]
    · have hs : (∑ p ∈ C, (p + 1).factorization r) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hCr (closure_step hp (hsource hp hd))
      simp [hRr, hCr, hs]
  · have hRr : r ∉ R := fun h => hr (hRp r h)
    have hCr : r ∉ C := fun h => hr (hCp r h)
    simp [hRr, hCr, Nat.factorization_eq_zero_of_not_prime _ hr]

end E1052LayerForest

namespace E1052LayerIndices

open Finset

def layers (a : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  let L := a.primeFactorsList.filter (fun p => p % 3 == 1)
  L.toFinset.sigma (fun p => range (L.count p))

theorem layers_card (a : ℕ) :
    (layers a).card = (a.primeFactorsList.filter (fun p => p % 3 == 1)).length := by
  simp only [layers, card_sigma, card_range, List.sum_toFinset_count_eq_length]

theorem layer_mem {a : ℕ} {i : Σ _ : ℕ, ℕ} (hi : i ∈ layers a) :
    i.1.Prime ∧ i.1 % 3 = 1 ∧ i.2 < a.factorization i.1 := by
  obtain ⟨hp, hj⟩ := mem_sigma.mp hi
  have hm := List.mem_toFinset.mp hp
  obtain ⟨hmem, hres⟩ := List.mem_filter.mp hm
  refine ⟨Nat.prime_of_mem_primeFactorsList hmem, by simpa using hres, ?_⟩
  rw [mem_range, List.count_filter (p := fun p : ℕ => p % 3 == 1) hres,
    Nat.primeFactorsList_count_eq] at hj
  exact hj

theorem prime_power_index_injective {p p' j j' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (h : p ^ (j + 1) = p' ^ (j' + 1)) : p = p' ∧ j = j' := by
  have hd : p ∣ p' ^ (j' + 1) := h ▸ dvd_pow_self p (by omega : j + 1 ≠ 0)
  have hpp := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hd)
  subst p'
  exact ⟨rfl, by have := (Nat.pow_right_inj hp.one_lt).mp h; omega⟩

variable (oddQuot : ∀ {z e : ℕ}, Odd e →
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1))

include oddQuot

/-- All the prime divisors of a layer, including higher layers, identify its index. -/
theorem exists_layer {a : ℕ} (ha : Odd a) {p j : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hj : j < a.factorization p) :
    ∃ Q : ℕ, 1 < Q ∧ 2 ^ (p * p ^ j) + 1 = (2 ^ (p ^ j) + 1) * Q ∧ Q ∣ 2 ^ a + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ Q → q ≠ 2 ∧ q ≠ 3 ∧
        q ∣ 2 ^ a + 1 ∧ orderOf (-2 : ZMod q) = p ^ (j + 1) := by
  have ha0 : a ≠ 0 := by have := Nat.odd_iff.mp ha; omega
  have hp2 : p ≠ 2 := by omega
  have hop := hp.odd_of_ne_two hp2
  let t := p ^ j
  let z := 2 ^ t
  have ht : Odd t := hop.pow
  have ht0 : t ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hz : 1 < z := Nat.one_lt_two_pow ht0
  obtain ⟨Q, hQ, hcongr⟩ := oddQuot (z := z) hop
  have hbase : 2 ^ (p * t) + 1 = (z + 1) * Q := by
    rw [mul_comm p t, pow_mul, add_comm]
    exact hQ
  have hlarge : 1 < Q := by
    by_contra! h
    have hl : z < z ^ p := by
      simpa only [pow_one] using Nat.pow_lt_pow_right hz hp.one_lt
    have hle := Nat.mul_le_mul_left (z + 1) h
    rw [← hQ, mul_one] at hle
    omega
  have hfull : p * t ∣ a := by
    change p * p ^ j ∣ a
    rw [mul_comm, ← pow_succ]
    exact (hp.pow_dvd_iff_le_factorization ha0).mpr (by omega)
  have hseed : 2 ^ (p * t) + 1 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := hfull
    have hk := (Nat.odd_mul.mp ha).2
    simpa only [one_pow, pow_mul] using hk.nat_add_dvd_pow_add_pow (2 ^ (p * t)) 1
  have hQdiv : Q ∣ 2 ^ (p * t) + 1 := by
    rw [hbase]
    exact dvd_mul_left Q (z + 1)
  refine ⟨Q, hlarge, hbase, hQdiv.trans hseed, ?_⟩
  intro q hq hqd
  have hnew : q ∣ 2 ^ (p * t) + 1 := by
    rw [hbase]
    exact dvd_mul_of_dvd_right hqd _
  have heven : Even (2 ^ (p * t)) := by
    exact (even_two : Even (2 : ℕ)).pow_of_ne_zero (mul_ne_zero hp.ne_zero ht0)
  have hq2 : q ≠ 2 := heven.add_one.ne_two_of_dvd_nat hnew
  have hd3 : 3 ∣ z + 1 := by
    simpa [z, add_comm] using ht.nat_add_dvd_pow_add_pow 2 1
  have hq3 : q ≠ 3 := by
    intro eq
    subst q
    have hr : Q % 3 = p % 3 := Nat.ModEq.of_dvd hd3 hcongr
    have hm := hr.trans hp3
    have hz := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hnotold : ¬ q ∣ z + 1 := by
    intro hqold
    have hr : Q % q = p % q := Nat.ModEq.of_dvd hqold hcongr
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero (hr.symm.trans (Nat.mod_eq_zero_of_dvd hqd))
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    rw [hqp] at hqold
    let _ : Fact p.Prime := ⟨hp⟩
    have hzero := (ZMod.natCast_eq_zero_iff (z + 1) p).mpr hqold
    dsimp [z, t] at hzero
    push_cast at hzero
    rw [ZMod.pow_card_pow] at hzero
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hzero
    have hpdiv := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have hpeq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpdiv
    omega
  refine ⟨hq2, hq3, hnew.trans hseed, ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · intro hzold
    apply hnotold
    apply (ZMod.natCast_eq_zero_iff (z + 1) q).mp
    rw [ht.neg_pow] at hzold
    dsimp [z]
    push_cast
    linear_combination -hzold
  · have hpass : Odd (p * t) := hop.mul ht
    rw [pow_succ, mul_comm (p ^ j) p, hpass.neg_pow]
    have H := (ZMod.natCast_eq_zero_iff _ q).mpr hnew
    push_cast at H
    linear_combination -H

end E1052LayerIndices

namespace E1052LayerCount

open Finset E1052LayerForest

private def abundance (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

private theorem one_lt_abundance {T : Finset ℕ} (hne : T.Nonempty) (hT : ∀ p ∈ T, p.Prime) :
    1 < abundance T := by
  have hfac : ∀ p ∈ T, (1 : ℚ) < 1 + 1 / (p : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hT p hp).pos
    have h := div_pos (by decide : (0 : ℚ) < 1) hp0
    linarith
  obtain ⟨p, hp⟩ := hne
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => 1 + 1 / (p : ℚ))
    (singleton_subset_iff.mpr hp) (by intro q _; positivity)
    (fun q hq _ => (hfac q hq).le)
  simp only [prod_singleton] at h
  exact (hfac p hp).trans_le h

private theorem abundance_lt_two {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hT : T ⊆ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    abundance T < 2 := by
  let A : ℚ := (2 : ℚ) ^ m
  let B : ℚ := (3 : ℚ) ^ 11
  let N : ℚ := ∏ p ∈ P, (p : ℚ)
  let J : ℚ := ∏ p ∈ P, ((p : ℚ) + 1)
  have hA : 0 < A := pow_pos (by decide) _
  have hB : 0 < B := pow_pos (by decide) _
  have hN : 0 < N := Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos
  have hAB : 0 < (A + 1) * (1 + B) := by positivity
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  rw [pow_succ] at hcast
  have hcast' : (A + 1) * (1 + B) * J = (A * 2) * B * N := by
    rw [show 1 + B = 177148 by norm_num [B], show B = 177147 by norm_num [B]]
    exact hcast
  have hprod : abundance P = J / N := by
    unfold abundance J N
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    field_simp
  have hbig : abundance P < 2 := by
    rw [hprod, div_lt_iff₀ hN]
    apply (mul_lt_mul_iff_of_pos_left hAB).mp
    rw [hcast']
    have hABlt : (A * 2) * B < (A + 1) * (1 + B) * 2 := by nlinarith
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hABlt hN
  have hfac : ∀ p ∈ P, (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hP p hp).pos
    have h := div_nonneg (by decide : (0 : ℚ) ≤ 1) hp0.le
    linarith
  exact (Finset.prod_le_prod_of_subset_of_one_le hT (fun p hp => by linarith [hfac p (hT hp)])
    (fun p hp _ => hfac p hp)).trans_lt hbig

private theorem capacity {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hm : Odd m)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    (P.filter (fun p => p % 3 = 2)).card ≤ 10 := by
  let S := P.filter (fun p => p % 3 = 2)
  change S.card ≤ 10
  have h3 : 3 ∣ 2 ^ m + 1 := by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow 2 1
  have hdS : 3 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
      have hmod := (Finset.mem_filter.mp hp).2
      omega
  have hdP : 3 ^ S.card ∣ ∏ p ∈ P, (p + 1) :=
    hdS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) (Finset.filter_subset _ _))
  by_contra! hlarge
  have hd : 3 ^ 12 ∣ (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) := by
    refine (pow_dvd_pow 3 (show 12 ≤ 1 + S.card by omega)).trans ?_
    rw [pow_add, pow_one, mul_right_comm]
    exact (mul_dvd_mul h3 hdP).mul_right _
  have he : 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p = 3 ^ 11 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [E, he, show 12 = 11 + 1 by decide, pow_succ] at hd
  have h := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3 ^ 11) hd
  rcases Nat.prime_three.dvd_mul.mp h with h2 | hP'
  · have h := Nat.prime_three.dvd_of_dvd_pow h2
    norm_num at h
  · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hP'
    exact (hP q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hdq).symm

variable (oddQuot : ∀ {z e : ℕ}, Odd e →
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1))

variable (costZero : ∀ {p t Q W : ℕ} {T : Finset ℕ},
    p.Prime → p % 3 = 1 → Odd t → t % 3 = 1 →
    2 ^ (p * t) + 1 = (2 ^ t + 1) * Q →
    (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    (∀ q ∈ T, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ T) →
    (∀ c ∈ T, ∀ q ∈ T, ∀ q' ∈ T, c ∣ q + 1 → c ∣ q' + 1 → q = q') →
    1 < (∏ q ∈ T, (1 + 1 / (q : ℚ))) → (∏ q ∈ T, (1 + 1 / (q : ℚ))) < 2 →
    Q * (∏ q ∈ T, (q + 1)) = 2 ^ W * ∏ q ∈ T, q → False)

include oddQuot costZero

/-- If every zero-charge layer obeys the Graham abundance obstruction, all good
prime-power layers inject into the simple primes that spend the 3-adic budget. -/
theorem count_bound_from_facts {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hm : Odd m)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hchildren : ∀ ⦃p c : ℕ⦄, p ∈ P → c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P)
    (hseed : ∀ ⦃q : ℕ⦄, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2 ^ m + 1 → q ∈ P)
    (hparent : ∀ ⦃p p' q : ℕ⦄, edge P p q → edge P p' q → p = p')
    (hseedroot : ∀ ⦃p q : ℕ⦄, q ∣ 2 ^ m + 1 → ¬ edge P p q)
    (hsquareSeed : ∀ ⦃q : ℕ⦄, q ∈ P → ¬ q * q ∣ 2 ^ m + 1)
    (hsquareChild : ∀ ⦃p q : ℕ⦄, edge P p q → ¬ q * q ∣ p + 1) :
    (m.primeFactorsList.filter (fun p => p % 3 == 1)).length ≤ 10 := by
  classical
  let I := E1052LayerIndices.layers m
  let C := P.filter (fun q => q % 3 = 2)
  have hLayer (i : I) := E1052LayerIndices.layer_mem i.property
  let Q (i : I) : ℕ := (E1052LayerIndices.exists_layer oddQuot hm (hLayer i).1 (hLayer i).2.1
    (hLayer i).2.2).choose
  have hQ (i : I) : 1 < Q i ∧
      2 ^ (i.val.1 * i.val.1 ^ i.val.2) + 1 = (2 ^ (i.val.1 ^ i.val.2) + 1) * Q i ∧ Q i ∣ 2 ^ m + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ Q i → q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2 ^ m + 1 ∧
        orderOf (-2 : ZMod q) = i.val.1 ^ (i.val.2 + 1) :=
    (E1052LayerIndices.exists_layer oddQuot hm (hLayer i).1 (hLayer i).2.1 (hLayer i).2.2).choose_spec
  let R (i : I) := (Q i).primeFactors
  have hRq {i : I} {q : ℕ} (hq : q ∈ R i) :=
    (hQ i).2.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hRP (i : I) : R i ⊆ P := fun q hq =>
    hseed (Nat.prime_of_mem_primeFactors hq) (hRq hq).1 (hRq hq).2.1 (hRq hq).2.2.1
  have hroot (i : I) : ∀ ⦃p q : ℕ⦄, q ∈ R i → ¬ edge P p q :=
    fun _ _ hq => hseedroot (hRq hq).2.2.1
  have hRprod (i : I) : (∏ q ∈ R i, q) = Q i := by
    apply (Nat.prod_primeFactors_of_squarefree ?_)
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have hqd := (dvd_mul_right q q).trans hd
    have h := (hQ i).2.2.2 q hq hqd
    exact hsquareSeed (hseed hq h.1 h.2.1 h.2.2.1) (hd.trans (hQ i).2.2.1)
  have hcharge (i : I) : ∃ q ∈ C, q ∈ closure P (R i) := by
    by_contra! hno
    have hp := (hLayer i).1
    have hrest := (hLayer i).2.1
    have ho : Odd (i.val.1 ^ i.val.2) := (hp.odd_of_ne_two (by omega)).pow
    have hmod : i.val.1 ^ i.val.2 % 3 = 1 := by
      rw [Nat.pow_mod, hrest, one_pow]
      decide
    let T := closure P (R i)
    have hTP : T ⊆ P := closure_subset _ _
    have hfree : ∀ q ∈ T, q % 3 ≠ 2 := fun q hq hres =>
      hno q (mem_filter.mpr ⟨hTP hq, hres⟩) hq
    have hclosed : ∀ q ∈ T, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ T := by
      intro q hq c hcp hc2 hd
      have hc3 : c ≠ 3 := by
        rintro rfl
        exact hfree q hq (by omega)
      exact closure_step hq ⟨hTP hq, hchildren (hTP hq) hcp hc2 hc3 hd, hd⟩
    have hne : T.Nonempty := by
      have hQ1 := (hQ i).1
      let q := (Q i).minFac
      have hq : q ∈ R i := by
        exact Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
      exact ⟨q, roots_subset (hRP i) hq⟩
    obtain ⟨W, hW⟩ := closure_balance (hRP i) hP hchildren hparent (hroot i) hsquareChild hfree
    rw [hRprod i] at hW
    exact costZero hp hrest ho hmod (hQ i).2.1 (fun q hq => hP q (hTP hq)) hclosed
      (fun c hc q hq q' hq' hd hd' => hparent ⟨hTP hq, hTP hc, hd⟩ ⟨hTP hq', hTP hc, hd'⟩)
      (one_lt_abundance hne (fun q hq => (hP q (hTP hq)).1))
      (abundance_lt_two (fun q hq => (hP q hq).1) hTP E) hW
  let f (i : I) : C := ⟨(hcharge i).choose, (hcharge i).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro i j h
    by_contra hne
    have hRdis : Disjoint (R i) (R j) := by
      apply Finset.disjoint_left.mpr
      intro q hqi hqj
      have hpow := (hRq hqi).2.2.2.symm.trans (hRq hqj).2.2.2
      obtain ⟨hp, hj⟩ := E1052LayerIndices.prime_power_index_injective (hLayer i).1 (hLayer j).1 hpow
      exact hne (Subtype.ext (Sigma.ext hp (heq_of_eq hj)))
    have hd := closure_disjoint hparent (hroot i) (hroot j) hRdis
    have hn : (f i).val = (f j).val := congrArg Subtype.val h
    change (hcharge i).choose = (hcharge j).choose at hn
    exact Finset.disjoint_left.mp hd (hcharge i).choose_spec.2 (by
      rw [hn]
      exact (hcharge j).choose_spec.2)
  have hsize : I.card ≤ C.card := by simpa using Fintype.card_le_of_injective f hf
  exact (E1052LayerIndices.layers_card m).symm.le.trans (hsize.trans (capacity hP hm E))

end E1052LayerCount

open scoped BigOperators

namespace E1052LayerTail

private theorem normalize {p t Q W : ℕ} {A : ℚ}
    (hp : 5 ≤ p) (ht : 0 < t)
    (hQ : 2^(p*t)+1 = (2^t+1)*Q)
    (hA1 : 1 < A) (hA2 : A < 2) (hW : (Q : ℚ)*A = 2^W) :
    let Y := (2 : ℚ)^t
    let H := (2 : ℚ)^((p-1)*t)
    A*(Y*H+1)=H*(Y+1) := by
  let D := (p-1)*t
  have hD : t + D = p*t := by
    calc t + D = (1+(p-1))*t := by rw [Nat.add_mul]; simp [D]
         _ = p*t := by congr 1; omega
  have hY : 2 ≤ (2 : ℚ)^t := by
    have h := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ t by omega)
    simpa using h
  have htD : 1 ≤ D := Nat.mul_pos (by omega) ht
  have hH : 2 ≤ (2 : ℚ)^D := by
    simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) htD
  have hrel : (2:ℚ)^t*2^D+1 = (2^t+1)*Q := by
    rw [← pow_add, hD]
    exact_mod_cast hQ
  have qpos : (0:ℚ) < Q := by
    have h : Q ≠ 0 := by rintro rfl; simp at hQ
    exact_mod_cast Nat.pos_of_ne_zero h
  have hqlo : (2:ℚ)^D < 2*Q := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (2:ℚ)^D-2*Q by linarith)
      (show 0 ≤ (2:ℚ)^t+1 by linarith),
      mul_nonneg (show 0 ≤ (2:ℚ)^t-1 by linarith)
        (show 0 ≤ (2:ℚ)^D by positivity)]
  have hqhi : (Q:ℚ) < 2^D := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (2:ℚ)^t+1 by linarith)]
  have hlow : (Q:ℚ) < 2^W := by nlinarith [mul_pos qpos (sub_pos.mpr hA1)]
  have hhigh : (2:ℚ)^W < 2*Q := by nlinarith [mul_pos qpos (sub_pos.mpr hA2)]
  have hwd : W = D := by
    rcases lt_trichotomy W D with h | h | h
    · have hh := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num)
          (show W+1 ≤ D by omega)
      rw [pow_succ] at hh
      linarith
    · exact h
    · have hh := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num)
          (show D+1 ≤ W by omega)
      rw [pow_succ] at hh
      linarith
  change A*((2:ℚ)^t*2^D+1)=2^D*(2^t+1)
  calc
    _ = ((Q:ℚ)*A)*(2^t+1) := by rw [hrel]; ring
    _ = _ := by rw [hW, hwd]

private def wt (q : ℕ) : ℚ := if q = 3 then 1 else ((q:ℚ)+1)/(q-1)

private theorem path_to_leaves (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hcl : ∀ q ∈ T, ∀ c, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ T)
    (huni : ∀ c ∈ T, ∀ u ∈ T, ∀ v ∈ T, c ∣ u+1 → c ∣ v+1 → u=v) :
    ∃ L ⊆ T, (∀ q ∈ L, ∃ k, q+1 = 2^k) ∧
      (∏ q ∈ T, (1+1/(q:ℚ))) ≤ ∏ q ∈ L, wt q := by
  classical
  obtain ⟨g, hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_child ∅
  let L := T.filter (fun q => g q ∉ T)
  have gmem : ∀ q ∈ T, g q ≠ 1 → g q ∈ T := by
    intro q hq h
    obtain ⟨hc,h2,_⟩ := (hg q).2.2.1 h
    exact hcl q hq _ hc h2 (hg q).1
  have htwo : ∀ q ∈ T, g q ∈ T → 2*(g q) ≤ q+1 := by
    intro q hq hc
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (hT _ hc).1 (hT _ hc).2.1 (hT _ hq).1 (hT _ hq).2.1 (hg q).1
  refine ⟨L, Finset.filter_subset _ _, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqT,hgq⟩ := Finset.mem_filter.mp hq
    have h1 : g q = 1 := by by_contra h; exact hgq (gmem q hqT h)
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro c hc h2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 h1 c hc h2 hcd)
  · apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound g wt T.card T rfl (fun q hq => (hT _ hq).1.pos)
    · intro q hq hc
      have := htwo q hq hc
      have := (hT _ hc).1.two_le
      omega
    · intro q hq u hu hc he
      apply huni (g q) hc q hq u hu (hg q).1
      rw [he]
      exact (hg u).1
    · intro q hq
      simpa [wt, (hT _ hq).2.2] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (hT _ hq).1.two_le
    · intro q hq hc
      simpa [wt, (hT _ hq).2.2, (hT _ hc).2.2] using
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step (hT _ hc).1.two_le (htwo q hq hc)

private theorem small_bound {L : Finset ℕ}
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 3)
    (hm : ∀ q ∈ L, ∃ k, q+1 = 2^k) :
    (∏ q ∈ L, wt q) < 16/11 := by
  refine lt_of_le_of_lt (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound wt L (fun q hq => (hL q hq).1) hm ?_ ?_) ?_
  · intro q hq
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hL q hq).1.two_le
    simp only [wt, if_neg (hL q hq).2, le_refl, and_true]
    exact div_pos (by linarith) (by linarith)
  · norm_num [wt]
  · norm_num [wt]

private theorem large_bound {t : ℕ} {L : Finset ℕ} (ht : 1 < t)
    (hto : Odd t) (ht3 : t%3=1)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 3)
    (hm : ∀ q ∈ L, ∃ k, q+1 = 2^k)
    (hcut : ∀ q ∈ L, 2^t ≤ q) :
    (∏ q ∈ L, wt q) ≤ 4*(2:ℚ)^t / (4*2^t-1) := by
  let Y := (2:ℚ)^t
  have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
  let a := 2^(t+4)-1
  have ha0 : 16 ≤ (2:ℕ)^(t+4) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ t+4 by omega))
  have ha : a+1 = 2^(t+4) := by dsimp [a]; omega
  have hamin : ∀ q ∈ L, a ≤ q := by
    intro q hq
    obtain ⟨k,hk⟩ := hm _ hq
    have hkprim : k.Prime := by
      apply Nat.Prime.of_mersenne
      have he : mersenne k = q := by dsimp [mersenne]; omega
      rw [he]
      exact (hL q hq).1
    have hk2 : k ≠ 2 := by
      rintro rfl
      norm_num at hk
      exact (hL _ hq).2 (by omega)
    have hkodd := Nat.odd_iff.mp (hkprim.odd_of_ne_two hk2)
    have htodd := Nat.odd_iff.mp hto
    have hkt : t < k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      have := hcut q hq
      omega
    have hk3 : k ≠ t+2 := by
      rintro rfl
      have hd : 3 ∣ t+2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      rcases hkprim.eq_one_or_self_of_dvd _ hd with h | h <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show t+4 ≤ k by omega)
    omega
  have hdbl : ∀ q ∈ L, ∀ r ∈ L, q < r → 2*q+1 ≤ r := by
    intro q hq r hr hqr
    obtain ⟨k,hk⟩ := hm q hq
    obtain ⟨l,hl⟩ := hm r hr
    have hkl : k < l := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ l by omega)
    rw [pow_succ] at hpow
    omega
  have hh := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound L.card L a rfl (by omega) hamin hdbl
  have hprod : (∏ q ∈ L, wt q) = ∏ q ∈ L, ((q:ℚ)+1)/(q-1) :=
    Finset.prod_congr rfl (fun q hq => by simp [wt,(hL q hq).2])
  rw [hprod]
  refine hh.trans (le_of_eq ?_)
  have aiz : (a:ℚ)+1 = 16*Y := by
    have h' : (a:ℚ)+1 = (2:ℚ)^(t+4) := by exact_mod_cast ha
    rw [h', pow_add]
    dsimp [Y]
    ring
  change ((a:ℚ)+1)/(a-3) = 4*Y/(4*Y-1)
  rw [div_eq_div_iff (by linarith : (a:ℚ)-3 ≠ 0) (by linarith : 4*Y-1 ≠ 0)]
  nlinarith [congrArg (fun z : ℚ => z*Y) aiz]

theorem cost_zero_impossible {p t Q W : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hp3 : p%3=1) (hto : Odd t) (ht3 : t%3=1)
    (hQ : 2^(p*t)+1=(2^t+1)*Q)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hcl : ∀ q ∈ T, ∀ c, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ T)
    (huni : ∀ c ∈ T, ∀ u ∈ T, ∀ v ∈ T, c ∣ u+1 → c ∣ v+1 → u=v)
    (hA1 : 1 < ∏ q ∈ T, (1+1/(q:ℚ)))
    (hA2 : (∏ q ∈ T, (1+1/(q:ℚ))) < 2)
    (hbal : Q*(∏ q ∈ T, (q+1))=2^W*∏ q ∈ T, q) : False := by
  classical
  let A := ∏ q ∈ T, (1+1/(q:ℚ))
  let Y := (2:ℚ)^t
  let H := (2:ℚ)^((p-1)*t)
  have hA1' : 1 < A := hA1
  have ht : 0 < t := by omega
  have hp5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  have hY : 2 ≤ Y := by
    simpa [Y] using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ t by omega)
  have hd : 4 ≤ (p-1)*t := by
    have := Nat.mul_le_mul (show 4 ≤ p-1 by omega) (show 1 ≤ t by omega)
    simpa using this
  have hH : 16 ≤ H := by
    have h := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) hd
    norm_num at h
    exact h
  have hW : (Q:ℚ)*A = 2^W := by
    have hpos : 0 < ∏ q ∈ T, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (hT q hq).1.pos)
    have he : A*(∏ q ∈ T, (q:ℚ)) = ∏ q ∈ T, ((q:ℚ)+1) := by
      dsimp [A]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      field_simp [show (q:ℚ) ≠ 0 by exact_mod_cast (hT q hq).1.ne_zero]
    have he' : (Q:ℚ)*(∏ q ∈ T, ((q:ℚ)+1))=(2:ℚ)^W*∏ q ∈ T, (q:ℚ) := by
      have e := congrArg (fun z : ℕ => (z:ℚ)) hbal
      push_cast [Nat.cast_prod] at e
      exact e
    apply mul_right_cancel₀ (ne_of_gt hpos)
    rw [mul_assoc, he, he']
  have hn : A*(Y*H+1)=H*(Y+1) := normalize hp5 ht hQ hA1 hA2 hW
  have hyh : 0 < Y*H+1 := by nlinarith [mul_nonneg (show 0 ≤ Y by linarith) (show 0 ≤ H by linarith)]
  have heA : A = H*(Y+1)/(Y*H+1) := (eq_div_iff hyh.ne').mpr hn
  obtain ⟨L,hLT,hLm,hpath⟩ := path_to_leaves T hT hcl huni
  have hL : ∀ q ∈ L, q.Prime ∧ q ≠ 3 := fun q hq =>
    ⟨(hT q (hLT hq)).1,(hT q (hLT hq)).2.2⟩
  by_cases ht1 : t = 1
  · have hY2 : Y=2 := by simp [Y,ht1]
    have hlo : 16/11 ≤ A := by
      rw [heA, le_div_iff₀ hyh, hY2]
      linarith
    exact (lt_of_le_of_lt hpath (small_bound hL hLm)).not_ge hlo
  · have hAmax : A < Y/(Y-1) := by
      rw [heA, div_lt_div_iff₀ hyh (by linarith)]
      nlinarith
    have hcut : ∀ q ∈ L, 2^t ≤ q := by
      intro q hq
      have hqT := hLT hq
      have hqp : (0:ℚ) < q := by exact_mod_cast (hT q hqT).1.pos
      have hsub : ({q}:Finset ℕ) ⊆ T := Finset.singleton_subset_iff.mpr hqT
      have hown := Finset.prod_le_prod_of_subset_of_one_le
        (f := fun n : ℕ => 1+1/(n:ℚ)) hsub (fun i _ => by positivity) (fun i _ _ => by
          have : 0 ≤ 1/(i:ℚ) := by positivity
          linarith)
      have hqA : 1+1/(q:ℚ) ≤ A := by simpa [A] using hown
      have hh := lt_of_le_of_lt hqA hAmax
      have hh' : ((q:ℚ)+1)/q < Y/(Y-1) := by
        have eq : ((q:ℚ)+1)/q = 1+1/(q:ℚ) := by field_simp [hqp.ne']
        exact eq ▸ hh
      rw [div_lt_div_iff₀ hqp (by linarith)] at hh'
      have : Y < (q:ℚ)+1 := by nlinarith
      change (2:ℚ)^t < (q:ℚ)+1 at this
      have : (2:ℕ)^t < q+1 := by exact_mod_cast this
      omega
    have hB : A ≤ 4*Y/(4*Y-1) := hpath.trans (large_bound (by omega) hto ht3 hL hLm hcut)
    rw [heA, div_le_div_iff₀ hyh (by linarith)] at hB
    nlinarith [mul_nonneg (show 0 ≤ 3*Y-1 by linarith) (show 0 ≤ H-16 by linarith)]

end E1052LayerTail

namespace E1052LayerForest

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Apply the established squarefree balance facts to all the cyclotomic layers. -/
theorem count_bound {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hm : Odd m)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    (m.primeFactorsList.filter (fun p => p % 3 == 1)).length ≤ 10 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have hNotThree : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hmem => h (Finset.mem_singleton.mp hmem)
  obtain ⟨hchildren, hseed, hparent, hroot, hsquareSeed, hsquareChild, -, -⟩ :=
    facts (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hK E
  apply E1052LayerCount.count_bound_from_facts
    (@exists_quot_mod) (@E1052LayerTail.cost_zero_impossible) hP hm E
  · intro p c hp hc hc2 hc3 hd
    exact hchildren c hc hc2 (hNotThree hc3) p hp hd
  · intro q hq hq2 hq3 hd
    exact hseed q hq hq2 (hNotThree hq3) hd
  · intro p p' q h h'
    obtain ⟨hq, hq2, hq3⟩ := hP q h.2.1
    exact hparent q hq hq2 (hNotThree hq3) p h.1 p' h'.1 h.2.2 h'.2.2
  · intro p q hd h
    obtain ⟨hq, hq2, hq3⟩ := hP q h.2.1
    exact hroot q hq hq2 (hNotThree hq3) hd p h.1 h.2.2
  · intro q hqP
    obtain ⟨hq, hq2, hq3⟩ := hP q hqP
    exact hsquareSeed q hq hq2 (hNotThree hq3)
  · intro p q h
    obtain ⟨hq, hq2, hq3⟩ := hP q h.2.1
    exact hsquareChild q hq hq2 (hNotThree hq3) p h.1

end E1052LayerForest

namespace OMA.ElevenOddMultiplicity

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Extract the natural-number balance after separating the powers of 2 and 3. -/
theorem three_eleven_context {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 11 * ∏ p ∈ P, p := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlow := (hprime.dvd_iff_one_le_factorization hn0).mp
      (Nat.dvd_of_mem_primeFactors hp)
    have hhigh : ¬ 2 ≤ n.factorization p := by
      intro htwo
      exact hp3 ((hs p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by norm_num) hsimple
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨hprime, hp2⟩ := hP p hp
    exact ⟨hprime, hp2, by
      have hnot := (Finset.mem_filter.mp hp).2
      simpa only [Finset.mem_singleton] using hnot⟩
  · simpa only [he, Nat.factorization_def n Nat.prime_two] using E

end OMA.ElevenOddMultiplicity

namespace OMA.ElevenOddMultiplicity

/-- The odd binary exponent has at most ten 1-mod-3 prime factors, with multiplicity. -/
theorem one_mod_three_multiplicity {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1) :
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)).length ≤ 10 := by
  obtain ⟨P, hP, hBalance⟩ := three_eleven_context hn hs he
  exact E1052LayerForest.count_bound hP (Nat.odd_iff.mpr ha) hBalance

end OMA.ElevenOddMultiplicity
