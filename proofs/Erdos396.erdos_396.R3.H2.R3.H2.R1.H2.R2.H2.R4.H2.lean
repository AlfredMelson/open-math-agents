import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4

open Finset
namespace SquareTailDigits

theorem initial_count {p h : ℕ} (hh : h ≤ p) :
    ((univ : Finset (Fin p)).filter fun x => x.val < h).card = h := by
  classical
  let emb : Fin h ↪ Fin p := Fin.castLEEmb hh
  have eq : ((univ : Finset (Fin p)).filter fun x => x.val < h) = univ.map emb := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩, rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.isLt
  simp [eq]

/-- Count digit boxes with position-dependent upper bounds over one exact period. -/
theorem digit_box {p L : ℕ} (h : Fin L → ℕ) (hp : ∀ j, h j ≤ p) :
    ((univ : Finset (Fin (p^L))).filter (fun x => ∀ j : Fin L, x.val / p^j.val % p < h j)).card =
      ∏ j : Fin L, h j := by
  classical
  let C (j : Fin L) := (univ : Finset (Fin p)).filter fun d => d.val < h j
  let e : (Fin L → Fin p) ≃ Fin (p^L) := finFunctionFinEquiv
  have digit (x : Fin (p^L)) (j : Fin L) : (e.symm x j).val = x.val / p^j.val % p := rfl
  have image : (univ.filter (fun x : Fin (p^L) => ∀ j : Fin L, x.val / p^j.val % p < h j)) =
      (Fintype.piFinset C).map e.toEmbedding := by
    ext x
    rw [mem_map_equiv, Fintype.mem_piFinset]
    simp only [mem_filter, mem_univ, true_and, C, digit]
  rw [image, card_map, Fintype.card_piFinset]
  exact prod_congr rfl (fun j _ => initial_count (hp j))

theorem residue_bound {Y q v : ℕ} (hq : 0 < q) (hv : 0 < v) (hfit : q*v ≤ Y)
    (U : Finset (Fin v)) :
    v * ((range Y).filter fun m => (⟨(m/q)%v,Nat.mod_lt _ hv⟩ : Fin v) ∈ U).card ≤
      2*Y*U.card := by
  classical
  let F (m : ℕ) : (ℕ × Fin v) × ℕ := ((m/q/v,⟨(m/q)%v,Nat.mod_lt _ hv⟩),m%q)
  have count : ((range Y).filter fun m => (⟨(m/q)%v,Nat.mod_lt _ hv⟩ : Fin v) ∈ U).card ≤
      (((range (Y/(q*v)+1)) ×ˢ U) ×ˢ range q).card := by
    apply card_le_card_of_injOn F
    · intro m hm
      obtain ⟨hlt,hu⟩ := mem_filter.mp hm
      simp only [mem_range] at hlt
      change ((m/q/v, (⟨(m/q)%v,Nat.mod_lt _ hv⟩ : Fin v)),m%q) ∈ (((range (Y/(q*v)+1)) ×ˢ U) ×ˢ range q)
      simp only [mem_product,mem_range]
      exact ⟨⟨by rw [Nat.div_div_eq_div_mul]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le),hu⟩,
        Nat.mod_lt _ hq⟩
    · intro m _ n _ heq
      have a : m/q/v = n/q/v := congrArg (fun z => z.1.1) heq
      have b : m/q%v = n/q%v := congrArg (fun z => z.1.2.val) heq
      have c : m%q=n%q := congrArg Prod.snd heq
      have ab : m/q = n/q := by
        calc m/q = m/q%v+v*(m/q/v) := (Nat.mod_add_div _ _).symm
             _ = n/q%v+v*(n/q/v) := by rw [a,b]
             _ = n/q := Nat.mod_add_div _ _
      calc m = m%q+q*(m/q) := (Nat.mod_add_div _ _).symm
           _ = n%q+q*(n/q) := by rw [ab,c]
           _ = n := Nat.mod_add_div _ _
  simp only [card_product,card_range] at count
  have round : (Y/(q*v)+1)*(q*v) ≤ 2*Y := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self Y (q*v)
    omega
  calc
    _ ≤ v * ((Y/(q*v)+1)*U.card*q) := Nat.mul_le_mul_left _ count
    _ = ((Y/(q*v)+1)*(q*v))*U.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ round

theorem digit_pair_bound {p : ℕ} (hp : 2 ≤ p) : 2 * ((p+1)/2)^2 ≤ p^2 := by
  by_cases h : p=2
  · subst p; decide
  have hdiv := Nat.div_mul_le_self (p+1) 2
  have h3 : 3 ≤ p := by omega
  nlinarith [Nat.mul_le_mul hdiv hdiv, Nat.mul_self_le_mul_self h3,
    Nat.zero_le ((p-3)^2), Nat.sub_add_cancel h3]

theorem digit_mod_period (n p j L : ℕ) (hj : j < L) :
    (n%p^L)/p^j%p = n/p^j%p := by
  have exp : j + (1+(L-j-1)) = L := by omega
  have split : p^L = p^j*(p*p^(L-j-1)) := by
    calc p^L = p^(j+(1+(L-j-1))) := congrArg (p^·) exp.symm
         _ = _ := by rw [pow_add,pow_add,pow_one]
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]


/-- Among the first Y integers, at most 2Y / 2^d have only low digits in a
block of length 2d starting at position a, provided one full period fits. -/
theorem low_block_bound (Y p a d : ℕ) (hp : 2 ≤ p) (hfit : p^(a+2*d) ≤ Y) :
    2^d * ((range Y).filter fun m => ∀ j : Fin (2*d), 2*(m/p^(a+j.val)%p) < p).card ≤ 2*Y := by
  classical
  let L := 2*d
  let V := p^L
  let H := (p+1)/2
  have hp0 : 0 < p := by omega
  have hv : 0 < V := pow_pos hp0 _
  let U := (univ : Finset (Fin V)).filter fun x => ∀ j : Fin L, x.val/p^j.val%p < H
  have hcard : U.card = H^L := by
    simpa [U,V] using digit_box (p:=p) (L:=L) (fun _ => H) (fun _ => by dsimp [H]; omega)
  have heq : ((range Y).filter fun m => ∀ j : Fin (2*d), 2*(m/p^(a+j.val)%p) < p) =
      (range Y).filter fun m => (⟨(m/p^a)%V,Nat.mod_lt _ hv⟩ : Fin V) ∈ U := by
    ext m
    simp only [U,mem_filter,mem_univ,true_and]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    rw [digit_mod_period _ _ _ _ j.isLt, Nat.div_div_eq_div_mul, ← pow_add]
    dsimp [H]
    omega
  rw [heq]
  have hc := residue_bound (q:=p^a) (pow_pos hp0 _) hv (by simpa [V,L,pow_add] using hfit) U
  rw [hcard] at hc
  have ratio : 2^d * H^L ≤ V := by
    have z := Nat.pow_le_pow_left (digit_pair_bound hp) d
    simpa [V,L,H,mul_pow,pow_mul] using z
  have hH : 0 < H^L := pow_pos (by dsimp [H]; omega) _
  refine Nat.le_of_mul_le_mul_right (c:=H^L) ?_ hH
  calc
    _ = (2^d*H^L) * _ := by ring
    _ ≤ V * _ := Nat.mul_le_mul_right _ ratio
    _ ≤ _ := hc

theorem high_carry {m p j : ℕ} (hh : p ≤ 2*(m/p^j%p)) :
    p^(j+1) ≤ m%p^(j+1)+m%p^(j+1) := by
  have lb := Nat.div_mul_le_self (m%(p^j*p)) (p^j)
  rw [Nat.mod_mul_right_div_self] at lb
  rw [pow_succ]
  have h := Nat.mul_le_mul_right (p^j) hh
  nlinarith only [lb,h]

theorem blocks_supply {p m k L : ℕ} (hp : p.Prime)
    (hit : ∀ i : Fin k, ∃ j : Fin L, p ≤ 2*(m/p^(i.val*L+j.val)%p)) :
    k ≤ m.centralBinom.factorization p := by
  classical
  choose j hj using hit
  let top := Nat.log p (m+m)+k*L+1
  let f (i : Fin k) := i.val*L+(j i).val+1
  have htop : Nat.log p (m+m) < top := by dsimp [top]; omega
  have hk := Nat.factorization_choose' (n:=m) (k:=m) hp htop
  rw [Nat.centralBinom, two_mul, hk]
  rw [← Fintype.card_fin k, ← card_univ]
  apply card_le_card_of_injOn f
  · intro i _
    have bi := i.isLt
    have bj := (j i).isLt
    have ends : (i.val+1)*L ≤ k*L := Nat.mul_le_mul_right _ bi
    rw [Nat.add_mul,one_mul] at ends
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨by dsimp [f]; omega, by dsimp [f,top]; omega⟩,high_carry (hj i)⟩
  · intro i _ i' _ equal
    have h := congrArg (fun t => (t-1)/L) equal
    have hL : 0 < L := Nat.zero_lt_of_lt (j i).isLt
    apply Fin.ext
    simpa [f,Nat.add_comm ( _ * L),Nat.add_mul_div_right _ _ hL,Nat.div_eq_of_lt (j i).isLt,
      Nat.div_eq_of_lt (j i').isLt] using h

theorem few_unpaid (Y p k d : ℕ) (hp : p.Prime) (hfit : p^(k*(2*d)) ≤ Y) :
    2^d * ((range Y).filter fun m => m.centralBinom.factorization p < k).card ≤
      k*(2*Y) := by
  classical
  let U (i : Fin k) := (range Y).filter fun m => ∀ j : Fin (2*d), 2*(m/p^(i.val*(2*d)+j.val)%p) < p
  have sub : ((range Y).filter fun m => m.centralBinom.factorization p < k) ⊆ univ.biUnion U := by
    intro m hm
    obtain ⟨hm,hbad⟩ := mem_filter.mp hm
    by_contra out
    apply (Nat.not_le_of_gt hbad)
    apply blocks_supply (L:=2*d) hp
    intro i
    by_contra! miss
    exact out (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hm,miss⟩⟩)
  have count (i : Fin k) : 2^d*(U i).card ≤ 2*Y := by
    apply low_block_bound _ _ _ _ hp.two_le
    apply le_trans _ hfit
    apply Nat.pow_le_pow_right hp.pos
    have z := Nat.mul_le_mul_right (2*d) i.isLt
    simpa only [Nat.succ_mul] using z
  calc
    _ ≤ 2^d * (univ.biUnion U).card := Nat.mul_le_mul_left _ (card_le_card sub)
    _ ≤ 2^d * ∑ i, (U i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, 2^d*(U i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin k, 2*Y := sum_le_sum (fun i _ => count i)
    _ = _ := by simp

theorem small_prime_failures (Y t k : ℕ) (hfit : t^(k*(2*k)) ≤ Y) :
    ∃ S : Finset ℕ, 2^k*S.card ≤ (t+1)*((2*k+1)*Y) ∧
      ∀ m < Y, ∀ p ≤ t, p.Prime → m.centralBinom.factorization p < m.factorization p → m ∈ S := by
  classical
  let P := (range (t+1)).filter Nat.Prime
  let V (p : ℕ) := (range (Y+1)).filter (fun m => m ≠ 0 ∧ p^k ∣ m)
  let F (p : ℕ) := (range Y).filter (fun m => m.centralBinom.factorization p < k)
  let S := P.biUnion fun p => V p ∪ F p
  have each (p) (h : p ∈ P) : 2^k*(V p ∪ F p).card ≤ (2*k+1)*Y := by
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    have hpt : p ≤ t := Nat.le_of_lt_succ (mem_range.mp ht)
    have hV : (V p).card = Y/p^k := Nat.card_multiples' Y _
    have high : 2^k*(V p).card ≤ Y := by
      rw [hV]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le k)).trans
        (Nat.mul_div_le _ _)
    have low : 2^k*(F p).card ≤ k*(2*Y) :=
      few_unpaid _ _ _ _ hp ((Nat.pow_le_pow_left hpt _).trans hfit)
    calc
      _ ≤ 2^k*((V p).card+(F p).card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = 2^k*(V p).card+2^k*(F p).card := Nat.mul_add ..
      _ ≤ Y+k*(2*Y) := Nat.add_le_add high low
      _ = _ := by ring
  refine ⟨S, ?_, ?_⟩
  · calc
      _ ≤ 2^k*(∑ p ∈ P, (V p ∪ F p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, 2^k*(V p ∪ F p).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ P, (2*k+1)*Y := sum_le_sum each
      _ = P.card*((2*k+1)*Y) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))
  · intro m hm p ht hp hfail
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,?_⟩
    by_cases h : k ≤ m.factorization p
    · have hm0 : m ≠ 0 := by rintro rfl; simp at hfail
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hm0,(hp.pow_dvd_iff_le_factorization hm0).mpr h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hm, by omega⟩)

end SquareTailDigits

open Finset
namespace SquareTailLarge

theorem square_tail_sum (Y t l : ℕ) (ht : 0 < t) :
    (∑ i ∈ range l, Y/(t+i+1)^2) + Y/(t+l) ≤ Y/t := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have hu : 0 < t+l := by omega
    let u := t+l
    have step : Y/(u+1)^2 + Y/(u+1) ≤ Y/u := by
      apply (Nat.le_div_iff_mul_le hu).mpr
      let x := Y/(u+1)
      have h₁ : Y/(u+1)^2*u ≤ x := by
        rw [sq, ← Nat.div_div_eq_div_mul]
        exact (Nat.mul_le_mul_left _ (Nat.le_succ u)).trans (Nat.div_mul_le_self x _)
      have h₂ : x*(u+1) ≤ Y := Nat.div_mul_le_self _ _
      change (Y/(u+1)^2+x)*u ≤ Y
      rw [Nat.add_mul]
      calc
        _ ≤ x + x*u := Nat.add_le_add_right h₁ _
        _ = x*(u+1) := by ring
        _ ≤ Y := h₂
    change _ + Y/(u+1)^2 + Y/(u+1) ≤ _
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left step _).trans ih

theorem large_prime_failures (Y t : ℕ) (ht : 0 < t) :
    ∃ S : Finset ℕ, t*S.card ≤ Y ∧
      ∀ m < Y, ∀ p : ℕ, t < p → p.Prime → 2 ≤ m.factorization p → m ∈ S := by
  classical
  let V (i : ℕ) := (range (Y+1)).filter (fun m => m ≠ 0 ∧ (t+i+1)^2 ∣ m)
  let S := (range Y).biUnion V
  have count : S.card ≤ Y/t := by
    calc
      _ ≤ ∑ i ∈ range Y, (V i).card := card_biUnion_le
      _ = ∑ i ∈ range Y, Y/(t+i+1)^2 := sum_congr rfl (fun i _ => Nat.card_multiples' _ _)
      _ ≤ _ := (Nat.le_add_right ..).trans (square_tail_sum Y t Y ht)
  refine ⟨S, (Nat.mul_le_mul_left t count).trans (Nat.mul_div_le _ _), ?_⟩
  intro m hm p hpt hp hval
  have hm0 : m ≠ 0 := by rintro rfl; simp at hval
  have hsq := (hp.pow_dvd_iff_le_factorization hm0).mpr hval
  have hpm : p ≤ m := Nat.le_of_dvd (by omega) ((hp.dvd_iff_one_le_factorization hm0).mpr (by omega))
  let i := p-t-1
  have hi : t+i+1=p := by dsimp [i]; omega
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [i]; omega),mem_filter.mpr ⟨mem_range.mpr (by omega),hm0,?_⟩⟩
  rwa [hi]

end SquareTailLarge
open Filter Finset
namespace SquareTailFinish

theorem polynomial_below (C u : ℕ) : ∃ R : ℕ, ∀ r ≥ R, C*r^u ≤ 2^r := by
  have hc : (0:ℝ) < 1/((C:ℝ)+1) := by positivity
  have ev := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) u (r:=2) (by norm_num)).bound hc
  obtain ⟨R,hR⟩ := eventually_atTop.1 ev
  refine ⟨R,fun r hr => ?_⟩
  have h : ‖(r:ℝ)^u‖ ≤ (1/((C:ℝ)+1))*‖(2:ℝ)^r‖ := hR r hr
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h' : (r:ℝ)^u ≤ 2^r / ((C:ℝ)+1) := by simpa [div_eq_mul_inv, mul_comm] using h
  have hb := (le_div_iff₀ (by positivity : (0:ℝ)<(C:ℝ)+1)).mp h'
  exact_mod_cast (by nlinarith [show (0:ℝ) ≤ (r:ℝ)^u by positivity] : (C:ℝ)*(r:ℝ)^u ≤ 2^r)

theorem scale (R Y : ℕ) (hY : 2^(32*R^3) ≤ Y) :
    ∃ r ≥ R, 2^(32*r^3) ≤ Y ∧ Y < 2^(32*(r+1)^3) := by
  let f (r : ℕ) := 2^(32*r^3)
  have big (r : ℕ) : r < f r := by
    apply r.lt_two_pow_self.trans_le
    apply Nat.pow_le_pow_right (by decide : 0<2)
    have h := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) r
    omega
  let r := Nat.findGreatest (fun z => f z ≤ Y) Y
  have hRY : R ≤ Y := (big R).le.trans hY
  have hrR : R ≤ r := Nat.le_findGreatest hRY hY
  have low : f r ≤ Y := Nat.findGreatest_spec (P:=fun z => f z ≤ Y) hRY hY
  have below : r+1 ≤ Y := (big r).trans_le low
  refine ⟨r,hrR,low,?_⟩
  by_contra! high
  have impossible : r+1 ≤ r := Nat.le_findGreatest below high
  omega

theorem all_failures (e A : ℕ) :
    ∃ B : ℕ, ∀ Y ≥ B, ∃ b : Finset ℕ, (A*(Nat.log 2 (Y+2))^e)*b.card ≤ Y ∧
      ∀ m < Y, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
        m.centralBinom.factorization p < m.factorization p → m ∈ b := by
  obtain ⟨R,hR⟩ := polynomial_below (2*A*257^e) (3*e)
  refine ⟨2^(32*(max 5 R)^3), ?_⟩
  intro Y hY
  obtain ⟨r,hr,lo,hi⟩ := scale (max 5 R) Y hY
  have hr5 : 5 ≤ r := (le_max_left ..).trans hr
  have hrR : R ≤ r := (le_max_right ..).trans hr
  let t := 2^r
  have ht : 0 < t := pow_pos (by decide) _
  have t32 : 32 ≤ t := by
    change 2^5 ≤ 2^r
    exact Nat.pow_le_pow_right (by decide) hr5
  have rt : r ≤ t := r.lt_two_pow_self.le
  have hfit : t^((4*r)*(2*(4*r))) ≤ Y := by
    dsimp [t]
    rw [← pow_mul]
    convert lo using 2; ring
  obtain ⟨S,hS,scover⟩ := SquareTailDigits.small_prime_failures Y t (4*r) hfit
  obtain ⟨T,hT,tcover⟩ := SquareTailLarge.large_prime_failures Y t ht
  have price : (t+1)*(2*(4*r)+1) ≤ t^3 := by
    calc
      _ ≤ (2*t)*(9*t) := Nat.mul_le_mul (by omega) (by omega)
      _ = 18*t^2 := by ring
      _ ≤ t*t^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have cs : t*S.card ≤ Y := by
    have hpow : 2^(4*r) = t^4 := by rw [Nat.mul_comm, pow_mul]
    rw [hpow] at hS
    refine Nat.le_of_mul_le_mul_left (c:=t^3) ?_ (pow_pos ht _)
    calc
      t^3*(t*S.card) = t^4*S.card := by ring
      _ ≤ (t+1)*((2*(4*r)+1)*Y) := hS
      _ = ((t+1)*(2*(4*r)+1))*Y := by ring
      _ ≤ t^3*Y := Nat.mul_le_mul_right Y price
  have both : t*(S∪T).card ≤ 2*Y := by
    calc
      _ ≤ t*(S.card+T.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = t*S.card+t*T.card := Nat.mul_add ..
      _ ≤ 2*Y := by omega
  have logBound : Nat.log 2 (Y+2) ≤ 257*r^3 := by
    have pos : 0 < 2^(32*(r+1)^3) := pow_pos (by decide) _
    have z : Y+2 ≤ 2^(32*(r+1)^3+1) := by rw [pow_succ]; omega
    have hz := Nat.log_mono_right (b:=2) z
    rw [Nat.log_pow (by decide)] at hz
    have cube := Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 3
    have rc : 1 ≤ r^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [hz,cube,rc]
  have budget : 2*(A*(Nat.log 2 (Y+2))^e) ≤ t := by
    calc
      _ ≤ 2*A*(257*r^3)^e := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logBound _)
      _ = (2*A*257^e)*r^(3*e) := by rw [mul_pow, pow_mul]; ring
      _ ≤ _ := hR r hrR
  refine ⟨S∪T,?_,?_⟩
  · have hb := (Nat.mul_le_mul_right (S∪T).card budget).trans both
    rw [Nat.mul_assoc] at hb
    omega
  · intro m hm p hp hv hbad
    by_cases hpt : p ≤ t
    · exact mem_union_left _ (scover m hm p hpt hp hbad)
    · exact mem_union_right _ (tcover m hm p (by omega) hp hv)

end SquareTailFinish

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4.H2 := SquareTailFinish.all_failures
