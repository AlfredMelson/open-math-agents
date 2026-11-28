import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-
Finite affine-template extraction for arithmetic progressions.
Prepared by AlfredMelson using Codex / gpt-6.2-astra, 28 November 2026.

This supplies a supporting extraction theorem for the ongoing Erdős 142
first-crossing comparison. It does not prove that comparison. It develops
the extraction strategy discussed in Left to Solve note 208291 by M3r1al,
using finite affine averaging and a thickened ordinary three-free seed.
The extremizer progression-count bound remains open.
-/
open scoped BigOperators

namespace AffineExtraction

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def apPairs (A : Finset K) : Finset (K × K) :=
  Finset.univ.filter fun z => z.2 ≠ 0 ∧ z.1-z.2 ∈ A ∧ z.1 ∈ A ∧ z.1+z.2 ∈ A

def pullback (A S : Finset K) (g : Kˣ × K) : Finset K :=
  A.filter fun x => (g.1 : K)*x+g.2 ∈ S

def affinePoint (g : Kˣ × K) (x : K) : K := (g.1 : K)*x+g.2

def affinePair (g : Kˣ × K) (z : K × K) : K × K :=
  (affinePoint g z.1, (g.1 : K)*z.2)

theorem affinePoint_sub (g : Kˣ × K) (x d : K) :
    affinePoint g (x-d) = affinePoint g x - (g.1 : K)*d := by
  simp only [affinePoint]
  ring

theorem affinePoint_add (g : Kˣ × K) (x d : K) :
    affinePoint g (x+d) = affinePoint g x + (g.1 : K)*d := by
  simp only [affinePoint]
  ring

theorem point_fiber_card (x y : K) :
    (Finset.univ.filter fun g : Kˣ × K => affinePoint g x = y).card =
      Fintype.card K - 1 := by
  rw [← Fintype.card_units]
  symm
  change (Finset.univ : Finset Kˣ).card = _
  apply Finset.card_bij (fun (a : Kˣ) _ => (a, y-(a : K)*x))
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (a : K)*x + (y-(a : K)*x) = y
    ring
  · intro a ha b hb hab
    exact congrArg Prod.fst hab
  · intro g hg
    refine ⟨g.1, Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hg).2
    apply Prod.ext
    · rfl
    · change y - (g.1 : K)*x = g.2
      dsimp [affinePoint] at h
      rw [← h]
      ring

theorem affine_pair_unique (x d y e : K) (hd : d ≠ 0) (he : e ≠ 0) :
    ∃! g : Kˣ × K, affinePair g (x,d) = (y,e) := by
  let a : Kˣ := Units.mk0 (e/d) (div_ne_zero he hd)
  refine ⟨(a, y-(a : K)*x), ?_, ?_⟩
  · apply Prod.ext
    · dsimp [affinePair, affinePoint]
      ring
    · simp [affinePair, a, div_mul_cancel₀ _ hd]
  · intro g hg
    have ha : (g.1 : K) = e/d := by
      apply (eq_div_iff hd).mpr
      exact congrArg Prod.snd hg
    apply Prod.ext
    · apply Units.ext
      exact ha
    · have h := congrArg Prod.fst hg
      dsimp [affinePair, affinePoint] at h
      change g.2 = y - (e/d)*x
      rw [ha] at h
      rw [← h]
      ring

theorem pair_fiber_card (z w : K × K) (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) :
    (Finset.univ.filter fun g : Kˣ × K => affinePair g z = w).card = 1 := by
  obtain ⟨g, hg, huniq⟩ := affine_pair_unique z.1 z.2 w.1 w.2 hz hw
  apply Finset.card_eq_one.mpr
  refine ⟨g, ?_⟩
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · exact huniq h
  · intro hh
    simpa [hh] using hg

theorem point_membership_card (S : Finset K) (x : K) :
    (Finset.univ.filter fun g : Kˣ × K => affinePoint g x ∈ S).card =
      (Fintype.card K - 1)*S.card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S (fun g => affinePoint g x)]
  simp only [point_fiber_card, Finset.sum_const, Nat.nsmul_eq_mul]
  exact Nat.mul_comm _ _

theorem pair_membership_card (S : Finset K) (z : K × K) (hz : z.2 ≠ 0) :
    (Finset.univ.filter fun g : Kˣ × K => affinePair g z ∈ apPairs S).card =
      (apPairs S).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ (apPairs S) (fun g => affinePair g z)]
  calc
    _ = ∑ _w ∈ apPairs S, 1 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact pair_fiber_card z w hz (Finset.mem_filter.mp hw).2.1
    _ = _ := by simp

theorem mem_apPairs_pullback (A S : Finset K) (g : Kˣ × K) (z : K × K) :
    z ∈ apPairs (pullback A S g) ↔
      z ∈ apPairs A ∧ affinePair g z ∈ apPairs S := by
  simp only [apPairs, pullback, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, ⟨hAm,hSm⟩, ⟨hAc,hSc⟩, ⟨hAp,hSp⟩⟩
    refine ⟨⟨hd,hAm,hAc,hAp⟩, ?_⟩
    refine ⟨mul_ne_zero g.1.ne_zero hd, ?_, hSc, ?_⟩
    · change affinePoint g z.1 - (g.1 : K)*z.2 ∈ S
      rw [← affinePoint_sub]
      exact hSm
    · change affinePoint g z.1 + (g.1 : K)*z.2 ∈ S
      rw [← affinePoint_add]
      exact hSp
  · rintro ⟨⟨hd,hAm,hAc,hAp⟩, _, hSm,hSc,hSp⟩
    refine ⟨hd, ⟨hAm,?_⟩, ⟨hAc,hSc⟩, ⟨hAp,?_⟩⟩
    · change affinePoint g (z.1-z.2) ∈ S
      rw [affinePoint_sub]
      exact hSm
    · change affinePoint g (z.1+z.2) ∈ S
      rw [affinePoint_add]
      exact hSp

theorem sum_filter_card_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (R : α → β → Prop) [DecidableRel R] :
    (∑ i ∈ I, (J.filter (R i)).card) =
      ∑ j ∈ J, (I.filter fun i => R i j).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem sum_pullback_card (A S : Finset K) :
    (∑ g : Kˣ × K, (pullback A S g).card) =
      (Fintype.card K - 1)*A.card*S.card := by
  change (∑ g ∈ (Finset.univ : Finset (Kˣ × K)),
    (A.filter fun x => affinePoint g x ∈ S).card) = _
  rw [sum_filter_card_swap]
  simp only [point_membership_card, Finset.sum_const, Nat.nsmul_eq_mul]
  ring

theorem sum_apPairs_pullback_card (A S : Finset K) :
    (∑ g : Kˣ × K, (apPairs (pullback A S g)).card) =
      (apPairs A).card*(apPairs S).card := by
  have hset (g : Kˣ × K) : apPairs (pullback A S g) =
      (apPairs A).filter fun z => affinePair g z ∈ apPairs S := by
    ext z
    rw [mem_apPairs_pullback, Finset.mem_filter]
  simp_rw [hset]
  rw [sum_filter_card_swap]
  calc
    _ = ∑ _z ∈ apPairs A, (apPairs S).card := by
      apply Finset.sum_congr rfl
      intro z hz
      exact pair_membership_card S z (Finset.mem_filter.mp hz).2.1
    _ = _ := by simp

end AffineExtraction

namespace AffineExtraction

open Finset

def thickenedSeed (B : Finset ℕ) (D w : ℕ) : Finset ℕ :=
  (B ×ˢ range w).image (fun z => D * z.1 + z.2)

def natAPTriples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ (S ×ˢ S)).filter fun z => z.1 + z.2.2 = 2 * z.2.1 ∧ z.1 ≠ z.2.1

theorem digit_midpoint
    {D w b₀ b₁ b₂ t₀ t₁ t₂ : ℕ}
    (hw : 0 < w) (hD : 2 * w ≤ D)
    (ht₀ : t₀ < w) (ht₁ : t₁ < w) (ht₂ : t₂ < w)
    (he : (D*b₀+t₀) + (D*b₂+t₂) = 2*(D*b₁+t₁)) :
    b₀+b₂ = 2*b₁ ∧ t₀+t₂ = 2*t₁ := by
  have hDp : 0 < D := by omega
  have ht02 : t₀ + t₂ < D := by omega
  have ht11 : 2 * t₁ < D := by omega
  have hre : D * (b₀ + b₂) + (t₀ + t₂) = D * (2*b₁) + 2*t₁ := by
    nlinarith only [he]
  have hmod := congrArg (fun x => x % D) hre
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
    Nat.mod_eq_of_lt ht02, Nat.mod_eq_of_lt ht11] at hmod
  have hcoarse : D * (b₀ + b₂) = D * (2*b₁) := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hDp hcoarse, hmod⟩

theorem seed_digits {B : Finset ℕ} {D w x : ℕ}
    (hw : 0 < w) (hD : w ≤ D) (hx : x ∈ thickenedSeed B D w) :
    x / D ∈ B ∧ x % D < w := by
  obtain ⟨⟨b,t⟩, hbt, rfl⟩ := mem_image.mp hx
  obtain ⟨hb,ht⟩ := mem_product.mp hbt
  have ht' : t < w := mem_range.mp ht
  have htD : t < D := lt_of_lt_of_le ht' hD
  have hDp : 0 < D := lt_of_lt_of_le hw hD
  constructor
  · simpa only [Nat.mul_add_div hDp, Nat.div_eq_of_lt htD, Nat.add_zero] using hb
  · simpa only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt htD] using ht'

theorem seed_coordinates_injective {B : Finset ℕ} {D w : ℕ}
    (hw : 0 < w) (hD : w ≤ D) :
    Set.InjOn (fun z : ℕ × ℕ => D*z.1+z.2) (B ×ˢ range w : Finset (ℕ×ℕ)) := by
  intro a ha b hb he
  have ha' : a.2 < D := lt_of_lt_of_le (mem_range.mp (mem_product.mp ha).2) hD
  have hb' : b.2 < D := lt_of_lt_of_le (mem_range.mp (mem_product.mp hb).2) hD
  have hDp : 0 < D := lt_of_lt_of_le hw hD
  have hq := congrArg (fun x => x / D) he
  simp only [Nat.mul_add_div hDp, Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb',
    Nat.add_zero] at hq
  apply Prod.ext hq
  simpa only [hq, Nat.add_left_cancel_iff] using he

theorem thickenedSeed_card {B : Finset ℕ} {D w : ℕ}
    (hw : 0 < w) (hD : w ≤ D) :
    (thickenedSeed B D w).card = B.card * w := by
  rw [thickenedSeed, card_image_of_injOn (seed_coordinates_injective hw hD),
    card_product, card_range]

theorem seed_midpoint_blocks {B : Finset ℕ} {D w x y z : ℕ}
    (hw : 0 < w) (hD : 2*w ≤ D) (hfree : ThreeAPFree (B : Set ℕ))
    (hx : x ∈ thickenedSeed B D w) (hy : y ∈ thickenedSeed B D w)
    (hz : z ∈ thickenedSeed B D w) (he : x+z = 2*y) :
    x/D = y/D ∧ z/D = y/D := by
  have hWD : w ≤ D := by omega
  have hdX := seed_digits hw hWD hx
  have hdY := seed_digits hw hWD hy
  have hdZ := seed_digits hw hWD hz
  have hmx : D*(x/D)+x%D=x := by simpa only [Nat.add_comm] using Nat.mod_add_div x D
  have hmy : D*(y/D)+y%D=y := by simpa only [Nat.add_comm] using Nat.mod_add_div y D
  have hmz : D*(z/D)+z%D=z := by simpa only [Nat.add_comm] using Nat.mod_add_div z D
  have hc := (digit_midpoint (b₀ := x/D) (b₁ := y/D) (b₂ := z/D) hw hD hdX.2 hdY.2 hdZ.2
    (by simpa only [hmx,hmy,hmz] using he)).1
  have hxy : x/D = y/D := hfree hdX.1 hdY.1 hdZ.1 (by omega)
  exact ⟨hxy, by omega⟩

theorem thickenedSeed_AP_bound {B : Finset ℕ} {D w : ℕ}
    (hw : 0 < w) (hD : 2*w ≤ D) (hfree : ThreeAPFree (B : Set ℕ)) :
    (natAPTriples (thickenedSeed B D w)).card ≤ B.card * w^2 := by
  let F : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun z => (z.1 / D,z.1 % D,z.2.1 % D)
  have hWD : w ≤ D := by omega
  have hmap : Set.MapsTo F (natAPTriples (thickenedSeed B D w))
      (↑(B ×ˢ (range w ×ˢ range w) : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro z hz
    obtain ⟨hzS,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hyz⟩ := mem_product.mp hzS
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    have hdX := seed_digits hw hWD hx
    have hdY := seed_digits hw hWD hy
    exact mem_product.mpr ⟨hdX.1,mem_product.mpr ⟨mem_range.mpr hdX.2,mem_range.mpr hdY.2⟩⟩
  have hinj : Set.InjOn F (natAPTriples (thickenedSeed B D w)) := by
    intro a ha b hb he
    obtain ⟨haS,haE⟩ := mem_filter.mp ha
    obtain ⟨hbS,hbE⟩ := mem_filter.mp hb
    obtain ⟨hax,hayz⟩ := mem_product.mp haS
    obtain ⟨hay,haz⟩ := mem_product.mp hayz
    obtain ⟨hbx,hbyz⟩ := mem_product.mp hbS
    obtain ⟨hby,hbz⟩ := mem_product.mp hbyz
    have hqa := (seed_midpoint_blocks hw hD hfree hax hay haz haE.1).1
    have hqb := (seed_midpoint_blocks hw hD hfree hbx hby hbz hbE.1).1
    have heq : a.1/D=b.1/D ∧ a.1%D=b.1%D ∧ a.2.1%D=b.2.1%D := by
      simpa only [F,Prod.mk.injEq] using he
    have hx : a.1=b.1 := by
      calc
        a.1 = a.1%D + D*(a.1/D) := (Nat.mod_add_div _ _).symm
        _ = b.1%D + D*(b.1/D) := by rw [heq.1,heq.2.1]
        _ = b.1 := Nat.mod_add_div _ _
    have hyq : a.2.1/D=b.2.1/D := hqa.symm.trans (heq.1.trans hqb)
    have hy : a.2.1=b.2.1 := by
      calc
        a.2.1 = a.2.1%D + D*(a.2.1/D) := (Nat.mod_add_div _ _).symm
        _ = b.2.1%D + D*(b.2.1/D) := by rw [hyq,heq.2.2]
        _ = b.2.1 := Nat.mod_add_div _ _
    have hz : a.2.2=b.2.2 := by omega
    exact Prod.ext hx (Prod.ext hy hz)
  have h := card_le_card_of_injOn F hmap hinj
  simpa only [card_product,card_range,pow_two,mul_assoc] using h

theorem thickenedSeed_lt {B : Finset ℕ} {M w x : ℕ}
    (hw : 0 < w) (hB : B ⊆ range M)
    (hx : x ∈ thickenedSeed B (2*w) w) : x < 2*w*M := by
  obtain ⟨⟨b,t⟩, hbt, rfl⟩ := mem_image.mp hx
  obtain ⟨hb,ht⟩ := mem_product.mp hbt
  have hbM := mem_range.mp (hB hb)
  have htw := mem_range.mp ht
  nlinarith

theorem thickenedSeed_half_interval {B : Finset ℕ} {M w p x : ℕ}
    (hw : 0 < w) (hB : B ⊆ range M) (hp : 4*M*w ≤ p)
    (hx : x ∈ thickenedSeed B (2*w) w) : 2*x < p := by
  have h := thickenedSeed_lt hw hB hx
  nlinarith only [h,hp]

theorem template_parameters {M p : ℕ} (hM : 0 < M) (hp : 8*M ≤ p) :
    let w := p/(4*M)
    0 < w ∧ 4*M*w ≤ p ∧ p ≤ 8*M*w ∧ 2*M*w ≤ p-1 := by
  have h4M : 0 < 4*M := by omega
  have hw : 0 < p/(4*M) := Nat.div_pos_iff.mpr ⟨h4M,by omega⟩
  have hlow := Nat.mul_div_le p (4*M)
  have htop := Nat.lt_mul_div_succ p h4M
  have hupper : p ≤ 8*M*(p/(4*M)) := by
    nlinarith
  have hbudget : 2*M*(p/(4*M)) ≤ p-1 := by
    have hp2 : 2 ≤ p := by omega
    have hpred : p-1+1=p := by omega
    nlinarith
  exact ⟨hw,hlow,hupper,hbudget⟩

theorem extraction_constant_sixteen
    {M p w a b u t v : ℕ}
    (hp : 2 ≤ p) (hw : 0 < w)
    (hupper : p ≤ 8*M*w) (hbudget : 2*M*w ≤ p-1)
    (hT : t ≤ M*a) (hS : v ≤ b*w^2)
    (haverage : (p-1)*a*(b*w) ≤ p*(p-1)*u + t*v) :
    a*b ≤ 16*M*u := by
  have hbad : t*v ≤ (M*a)*(b*w^2) := Nat.mul_le_mul hT hS
  have hbudget' := Nat.mul_le_mul_right (a*b*w) hbudget
  have hgood : (p-1)*(a*b*w) ≤ (p-1)*(2*p*u) := by
    nlinarith only [hbad,hbudget',haverage]
  have hgood' := Nat.le_of_mul_le_mul_left hgood (by omega : 0 < p-1)
  have hup := Nat.mul_le_mul_right (2*u) hupper
  apply Nat.le_of_mul_le_mul_right (c := w) _ hw
  nlinarith only [hgood',hup]

end AffineExtraction

open Finset

namespace AffineExtraction

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem erase_centers (A : Finset K) :
    ∃ U ⊆ A, ThreeAPFree (U : Set K) ∧
      A.card ≤ U.card + (apPairs A).card := by
  classical
  let C := (apPairs A).image Prod.fst
  let U := A \ C
  have hsub : U ⊆ A := Finset.sdiff_subset
  have hfree : ThreeAPFree (U : Set K) := by
    intro x hx y hy z hz he
    by_contra hxy
    have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hleft : y - (y - x) = x := by abel
    have hright : y + (y - x) = z := by linear_combination -he
    have hpair : (y, y - x) ∈ apPairs A := by
      simp only [apPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hd, hleft.symm ▸ hsub hx, hsub hy, hright.symm ▸ hsub hz⟩
    have hyC : y ∈ C := Finset.mem_image.mpr ⟨(y, y - x), hpair, rfl⟩
    exact (Finset.mem_sdiff.mp hy).2 hyC
  refine ⟨U, hsub, hfree, ?_⟩
  have hcover : A ⊆ U ∪ C := by
    intro x hx
    by_cases hxc : x ∈ C
    · exact Finset.mem_union_right _ hxc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
  calc
    A.card ≤ (U ∪ C).card := Finset.card_le_card hcover
    _ ≤ U.card + C.card := Finset.card_union_le _ _
    _ ≤ U.card + (apPairs A).card := Nat.add_le_add_left (Finset.card_image_le) _

theorem card_le_roth_add_pairs (A : Finset K) :
    A.card ≤ addRothNumber A + (apPairs A).card := by
  obtain ⟨U, hU, hf, hc⟩ := erase_centers A
  exact hc.trans (Nat.add_le_add_right (hf.le_addRothNumber hU) _)

theorem template_bound_of_mass (A S : Finset K)
    (hvertices : (∑ g : Kˣ × K, (pullback A S g).card) =
      (Fintype.card K - 1) * A.card * S.card)
    (htriples : (∑ g : Kˣ × K, (apPairs (pullback A S g)).card) =
      (apPairs A).card * (apPairs S).card) :
    ∃ U ⊆ A, ThreeAPFree (U : Set K) ∧
      (Fintype.card K - 1) * A.card * S.card ≤
        Fintype.card K * (Fintype.card K - 1) * U.card +
          (apPairs A).card * (apPairs S).card := by
  classical
  obtain ⟨U, hU, hcard, hfree⟩ := addRothNumber_spec A
  refine ⟨U, hU, hfree, ?_⟩
  rw [hcard]
  calc
    (Fintype.card K - 1) * A.card * S.card =
        ∑ g : Kˣ × K, (pullback A S g).card := hvertices.symm
    _ ≤ ∑ g : Kˣ × K,
        (addRothNumber A + (apPairs (pullback A S g)).card) := by
      apply Finset.sum_le_sum
      intro g _
      exact (card_le_roth_add_pairs (pullback A S g)).trans
        (Nat.add_le_add_right (addRothNumber.monotone (Finset.filter_subset _ _)) _)
    _ = Fintype.card K * (Fintype.card K - 1) * addRothNumber A +
        (apPairs A).card * (apPairs S).card := by
      rw [Finset.sum_add_distrib, htriples]
      simp [Fintype.card_prod, Fintype.card_units, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm]

end AffineExtraction

namespace AffineExtraction

open Finset

def modImage (p : ℕ) (A : Finset ℕ) : Finset (ZMod p) :=
  A.image fun (x : ℕ) => (x : ZMod p)

theorem natCast_injective_below {p x y : ℕ} (hx : x < p) (hy : y < p)
    (he : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv

theorem modImage_card (p : ℕ) (A : Finset ℕ) (hb : ∀ x ∈ A, x < p) :
    (modImage p A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact natCast_injective_below (hb x hx) (hb y hy) he

theorem apPairs_modImage_card (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hb : ∀ x ∈ A, 2*x < p) :
    (apPairs (modImage p A)).card = (natAPTriples A).card := by
  have hsmall (x : ℕ) (hx : x ∈ A) : x < p := by have := hb x hx; omega
  symm
  let f : ℕ × ℕ × ℕ → ZMod p × ZMod p := fun z =>
    ((z.2.1 : ZMod p), (z.2.1 : ZMod p)-(z.1 : ZMod p))
  apply Finset.card_bij (fun z _ => f z)
  · intro z hz
    obtain ⟨hm,he,hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy,hz⟩ := by simpa only [Finset.mem_product] using hm
    have hd : (z.2.1 : ZMod p)-(z.1 : ZMod p) ≠ 0 := by
      intro hh
      have hxy := natCast_injective_below (hsmall z.2.1 hy) (hsmall z.1 hx)
        (sub_eq_zero.mp hh)
      exact hn hxy.symm
    have hcast : (z.1 : ZMod p)+(z.2.2 : ZMod p) = 2*(z.2.1 : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ZMod p)) he
    have hright : (z.2.1 : ZMod p)+((z.2.1 : ZMod p)-(z.1 : ZMod p)) =
        (z.2.2 : ZMod p) := by
      linear_combination -hcast
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change _ ≠ 0 ∧ _ ∈ modImage p A ∧ _ ∈ modImage p A ∧ _ ∈ modImage p A
    refine ⟨hd, ?_, Finset.mem_image.mpr ⟨z.2.1,hy,rfl⟩, ?_⟩
    · change (z.2.1 : ZMod p)-((z.2.1 : ZMod p)-(z.1 : ZMod p)) ∈ modImage p A
      rw [sub_sub_cancel]
      exact Finset.mem_image.mpr ⟨z.1,hx,rfl⟩
    · change (z.2.1 : ZMod p)+((z.2.1 : ZMod p)-(z.1 : ZMod p)) ∈ modImage p A
      rw [hright]
      exact Finset.mem_image.mpr ⟨z.2.2,hz,rfl⟩
  · intro a ha b hb' heq
    obtain ⟨ham,hae,han⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbm,hbe,hbn⟩ := Finset.mem_filter.mp hb'
    obtain ⟨hax,hay,haz⟩ := by simpa only [Finset.mem_product] using ham
    obtain ⟨hbx,hby,hbz⟩ := by simpa only [Finset.mem_product] using hbm
    have hcenter := congrArg Prod.fst heq
    have hdiff := congrArg Prod.snd heq
    change (a.2.1 : ZMod p) = (b.2.1 : ZMod p) at hcenter
    change (a.2.1 : ZMod p)-(a.1 : ZMod p) =
      (b.2.1 : ZMod p)-(b.1 : ZMod p) at hdiff
    have hleft : (a.1 : ZMod p) = (b.1 : ZMod p) := by
      linear_combination hcenter-hdiff
    have hx := natCast_injective_below (hsmall a.1 hax) (hsmall b.1 hbx) hleft
    have hy := natCast_injective_below (hsmall a.2.1 hay) (hsmall b.2.1 hby) hcenter
    have hz : a.2.2 = b.2.2 := by omega
    exact Prod.ext hx (Prod.ext hy hz)
  · intro t ht
    obtain ⟨_,hd,hleft,hcenter,hright⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx,hxc⟩ := Finset.mem_image.mp hleft
    obtain ⟨y,hy,hyc⟩ := Finset.mem_image.mp hcenter
    obtain ⟨z,hz,hzc⟩ := Finset.mem_image.mp hright
    have hsum : ((x+z : ℕ) : ZMod p) = ((2*y : ℕ) : ZMod p) := by
      push_cast
      rw [hxc,hyc,hzc]
      ring
    have hxz : x+z < p := by have := hb x hx; have := hb z hz; omega
    have he : x+z = 2*y := natCast_injective_below hxz (hb y hy) hsum
    have hne : x ≠ y := by
      intro hxy
      apply hd
      have hh : t.1-t.2 = t.1 := by rw [← hxc,hxy,hyc]
      exact sub_eq_self.mp hh
    refine ⟨(x,y,z), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩,he,hne⟩
    · apply Prod.ext
      · exact hyc
      · change (y : ZMod p)-(x : ZMod p) = t.2
        rw [hyc,hxc,sub_sub_cancel]

theorem pullback_threeAPFree (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hb : ∀ x ∈ A, x < p) (U : Finset (ZMod p)) (hU : U ⊆ modImage p A)
    (hf : ThreeAPFree (U : Set (ZMod p))) :
    ∃ V ⊆ A, V.card = U.card ∧ ThreeAPFree (V : Set ℕ) := by
  let V := A.filter fun (x : ℕ) => (x : ZMod p) ∈ U
  have hVA : V ⊆ A := Finset.filter_subset _ _
  have himage : modImage p V = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
      rw [← hxz]
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (hU hz)
      refine Finset.mem_image.mpr ⟨x, ?_, hxz⟩
      exact Finset.mem_filter.mpr ⟨hx, by simpa [hxz] using hz⟩
  refine ⟨V,hVA,?_,?_⟩
  · rw [← himage, modImage_card p V (fun x hx => hb x (hVA hx))]
  · intro x hx y hy z hz he
    have hcast : (x : ZMod p)+(z : ZMod p) = (y : ZMod p)+(y : ZMod p) := by
      simpa only [Nat.cast_add] using congrArg (fun t : ℕ => (t : ZMod p)) he
    have hxy := hf (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (Finset.mem_filter.mp hz).2 hcast
    exact natCast_injective_below (hb x (hVA hx)) (hb y (hVA hy)) hxy

end AffineExtraction

namespace AffineExtraction

open Finset

theorem nat_triple_isAP (a d : ℕ) (hd : 0 < d) :
    Set.IsAPOfLength ({a,a+d,a+2*d} : Set ℕ) 3 := by
  refine ⟨a,d,?_,?_⟩
  · rw [ENat.card_coe_set_eq,
      Set.encard_insert_of_notMem (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega),
      Set.encard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; omega),
      Set.encard_singleton]
    norm_num
  · ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_setOf_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,by norm_num,by simp⟩
      · exact ⟨1,by norm_num,by simp⟩
      · exact ⟨2,by norm_num,by simp [two_nsmul,two_mul]⟩
    · rintro ⟨i,hi,rfl⟩
      have hi' : i < 3 := by exact_mod_cast hi
      interval_cases i <;> simp [two_nsmul,two_mul]

theorem threeAPFree_nat_iff (S : Set ℕ) :
    ThreeAPFree S ↔ S.IsAPOfLengthFree 3 := by
  constructor
  · intro hfree T hsub hT
    obtain ⟨a,d,hcard,hform⟩ := hT
    have ha : a ∈ T := hform ▸ ⟨0,by norm_num,by simp⟩
    have hb : a+d ∈ T := hform ▸ ⟨1,by norm_num,by simp⟩
    have hc : a+2*d ∈ T := hform ▸ ⟨2,by norm_num,by simp [two_nsmul,two_mul]⟩
    have hz := hfree (hsub ha) (hsub hb) (hsub hc) (by omega)
    have hd : d=0 := by omega
    subst d
    have hsingleton : T = {a} := by
      rw [hform]
      ext x
      simp only [smul_zero,add_zero,Set.mem_setOf_eq,Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,hx⟩
        exact hx.symm
      · intro hx
        exact ⟨0,by norm_num,hx.symm⟩
    rw [hsingleton] at hcard
    simp at hcard
  · intro hfree
    have hstrict : ∀ a b c : ℕ, a ∈ S → b ∈ S → c ∈ S →
        a < b → a+c=b+b → False := by
      intro a b c ha hb hc hab he
      have hd : 0 < b-a := by omega
      have he₁ : a+(b-a)=b := by omega
      have he₂ : a+2*(b-a)=c := by omega
      have hAP : Set.IsAPOfLength ({a,b,c} : Set ℕ) 3 := by
        simpa only [he₁,he₂] using nat_triple_isAP a (b-a) hd
      have hsub : ({a,b,c} : Set ℕ) ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      have hbad := hfree _ hsub hAP
      norm_num at hbad
    intro a ha b hb c hc he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hstrict a b c ha hb hc hab he).elim
    · exact hab
    · exact (hstrict c b a hc hb ha (by omega) (by omega)).elim

theorem maxCard_three_eq_addRoth (M : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 M = addRothNumber (Icc 1 M) := by
  classical
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Icc 1 M)
    (_ : (S : Set ℕ).IsAPOfLengthFree 3)}
  have hbdd : BddAbove sizes := by
    refine ⟨M,?_⟩
    rintro k ⟨S,hS,hfree,rfl⟩
    exact (card_le_card hS).trans_eq (Nat.card_Icc 1 M)
  have hne : sizes.Nonempty := by
    exact ⟨0,∅,empty_subset _,(threeAPFree_nat_iff _).mp
      (by simpa using (threeAPFree_empty : ThreeAPFree (∅ : Set ℕ))),by simp⟩
  change sSup sizes = _
  apply le_antisymm
  · apply csSup_le hne
    rintro k ⟨S,hS,hfree,rfl⟩
    exact ((threeAPFree_nat_iff _).mpr hfree).le_addRothNumber hS
  · obtain ⟨S,hS,hcard,hfree⟩ := addRothNumber_spec (Icc 1 M)
    apply le_csSup hbdd
    exact ⟨S,hS,(threeAPFree_nat_iff _).mp hfree,hcard⟩

theorem maxCard_three_eq_roth (M : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 M = rothNumberNat M := by
  rw [maxCard_three_eq_addRoth,← Finset.Ico_add_one_right_eq_Icc,
    addRothNumber_Ico]
  simp

end AffineExtraction

namespace AffineExtraction

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem affine_template_bound (A S : Finset K) :
    ∃ U ⊆ A, ThreeAPFree (U : Set K) ∧
      (Fintype.card K - 1) * A.card * S.card ≤
        Fintype.card K * (Fintype.card K - 1) * U.card +
          (apPairs A).card * (apPairs S).card :=
  template_bound_of_mass A S (sum_pullback_card A S) (sum_apPairs_pullback_card A S)

theorem finite_seed_extraction (A B : Finset ℕ) {M : ℕ}
    (hM : 0 < M) (hB : B ⊆ Finset.range M)
    (hBfree : ThreeAPFree (B : Set ℕ))
    (hT : (natAPTriples A).card ≤ M * A.card) :
    ∃ U ⊆ A, ThreeAPFree (U : Set ℕ) ∧ A.card * B.card ≤ 16 * M * U.card := by
  classical
  obtain ⟨p, hpbound, hp⟩ :=
    Nat.exists_infinite_primes (max (8 * M) (2 * A.sup id + 1))
  letI : Fact p.Prime := ⟨hp⟩
  have hpM : 8 * M ≤ p := (le_max_left _ _).trans hpbound
  have hpA : 2 * A.sup id + 1 ≤ p := (le_max_right _ _).trans hpbound
  have hAhalf (x : ℕ) (hx : x ∈ A) : 2 * x < p := by
    have hsup : x ≤ A.sup id := Finset.le_sup (f := id) hx
    omega
  have hAsmall (x : ℕ) (hx : x ∈ A) : x < p := by have := hAhalf x hx; omega
  let w := p / (4 * M)
  obtain ⟨hw, hwbound, hpw, hbudget⟩ := template_parameters hM hpM
  change 0 < w at hw
  change 4 * M * w ≤ p at hwbound
  change p ≤ 8 * M * w at hpw
  change 2 * M * w ≤ p - 1 at hbudget
  let S := thickenedSeed B (2 * w) w
  have hShalf (x : ℕ) (hx : x ∈ S) : 2 * x < p :=
    thickenedSeed_half_interval hw hB hwbound hx
  have hSsmall (x : ℕ) (hx : x ∈ S) : x < p := by have := hShalf x hx; omega
  have hScard : S.card = B.card * w := thickenedSeed_card hw (by omega)
  have hSPairs : (natAPTriples S).card ≤ B.card * w ^ 2 :=
    thickenedSeed_AP_bound hw (by omega) hBfree
  obtain ⟨V, hVA, hVfree, haverage⟩ :=
    affine_template_bound (modImage p A) (modImage p S)
  have hAc : (modImage p A).card = A.card := modImage_card p A hAsmall
  have hSc : (modImage p S).card = B.card * w := (modImage_card p S hSsmall).trans hScard
  have hAT : (apPairs (modImage p A)).card = (natAPTriples A).card :=
    apPairs_modImage_card p A hAhalf
  have hST : (apPairs (modImage p S)).card = (natAPTriples S).card :=
    apPairs_modImage_card p S hShalf
  rw [ZMod.card p, hAc, hSc, hAT, hST] at haverage
  have hfinal : A.card * B.card ≤ 16 * M * V.card :=
    extraction_constant_sixteen hp.two_le hw hpw hbudget hT hSPairs haverage
  obtain ⟨U, hUA, hcard, hfree⟩ := pullback_threeAPFree p A hAsmall V hVA hVfree
  exact ⟨U, hUA, hfree, by simpa only [hcard] using hfinal⟩

theorem finite_roth_extraction (A : Finset ℕ) {M : ℕ}
    (hM : 0 < M) (hT : (natAPTriples A).card ≤ M * A.card) :
    ∃ U ⊆ A, ThreeAPFree (U : Set ℕ) ∧
      A.card * rothNumberNat M ≤ 16 * M * U.card := by
  obtain ⟨B, hB, hcard, hfree⟩ := rothNumberNat_spec M
  obtain ⟨U, hU, hUf, hbound⟩ := finite_seed_extraction A B hM hB hfree hT
  exact ⟨U, hU, hUf, by simpa only [hcard] using hbound⟩

theorem finite_project_extraction (A : Finset ℕ) {M : ℕ}
    (hM : 0 < M) (hT : (natAPTriples A).card ≤ M * A.card) :
    ∃ U ⊆ A, (U : Set ℕ).IsAPOfLengthFree 3 ∧
      A.card * Set.IsAPOfLengthFree.maxCard 3 M ≤ 16 * M * U.card := by
  obtain ⟨U, hU, hf, hcard⟩ := finite_roth_extraction A hM hT
  exact ⟨U, hU, (threeAPFree_nat_iff _).mp hf,
    by simpa only [maxCard_three_eq_roth] using hcard⟩

theorem relative_behrend_extraction (A : Finset ℕ) {M : ℕ}
    (hM : 0 < M) (hT : (natAPTriples A).card ≤ M * A.card) :
    ∃ U ⊆ A, ThreeAPFree (U : Set ℕ) ∧
      (A.card : ℝ) ≤ 16 * (U.card : ℝ) * Real.exp (4 * Real.sqrt (Real.log (M : ℝ))) := by
  obtain ⟨U, hUA, hfree, hbound⟩ := finite_roth_extraction A hM hT
  refine ⟨U, hUA, hfree, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard : (A.card : ℝ) * (rothNumberNat M : ℝ) ≤ 16 * (M : ℝ) * (U.card : ℝ) := by
    exact_mod_cast hbound
  have hb : (A.card : ℝ) * ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ)))) ≤
      (A.card : ℝ) * (rothNumberNat M : ℝ) :=
    mul_le_mul_of_nonneg_left Behrend.roth_lower_bound (Nat.cast_nonneg A.card)
  have hsmall : (A.card : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ))) ≤
      16 * (U.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hMr).mp
    calc
      _ = (A.card : ℝ) * ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ)))) := by ring
      _ ≤ 16 * (M : ℝ) * (U.card : ℝ) := hb.trans hcard
      _ = _ := by ring
  calc
    (A.card : ℝ) = ((A.card : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M : ℝ)))) *
        Real.exp (4 * Real.sqrt (Real.log (M : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)

end AffineExtraction
