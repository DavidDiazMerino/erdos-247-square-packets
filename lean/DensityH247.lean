import SieveH247

/-! Compact proof of lower density zero without prime distribution estimates. -/
namespace Mine247.H.Sieve
open Finset
open scoped Classical
noncomputable section

def mult (N p : ℕ) := (Icc 1 (N/p)).image (fun n => p*n)
theorem mem_mult {n p N : ℕ} (hn : 0 < n) (le : n ≤ N) (dvd : p ∣ n) :
    n ∈ mult N p := by
  have pos : 0 < p := Nat.pos_of_dvd_of_pos dvd hn
  exact mem_image.mpr ⟨n/p,mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pos).mpr
    (by simpa using Nat.le_of_dvd hn dvd),Nat.div_le_div_right le⟩,Nat.mul_div_cancel' dvd⟩

theorem estimate (N : ℕ) (P : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ P, 0 < f p) :
    ((P.biUnion (fun p => mult N (f p))).card:ℝ) ≤
      N * ∑ p ∈ P, (1:ℝ)/(f p:ℝ) := by
  have h := card_biUnion_le (s:=P) (t:=fun p => mult N (f p))
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p h
  have pos : (0:ℝ) < f p := by exact_mod_cast hp p h
  rw [←mul_div_assoc,mul_one,le_div_iff₀ pos]
  have lt : (mult N (f p)).card ≤ N / f p := by
    unfold mult
    apply card_image_le.trans
    simp [Nat.card_Icc]
  exact_mod_cast ((Nat.le_div_iff_mul_le (hp p h)).mp lt)

theorem tail {D M : ℕ} (den : dense D M) {ε : ℝ} (pos : 0 < ε) :
    ∃ P, allowed P ∧ ∀ Q, allowed Q → Disjoint P Q → weight Q < ε := by
  let W := {x : ℝ | ∃ P, allowed P ∧ weight P = x}
  have bd : BddAbove W := ⟨D,by rintro x ⟨P,h,rfl⟩;exact bounded den h⟩
  have ne : W.Nonempty := ⟨weight ∅,∅,by simp [allowed],rfl⟩
  obtain ⟨x,⟨P,h,rfl⟩,hx⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup W) pos)
  refine ⟨P,h,?_⟩
  intro Q hQ dis
  have both : allowed (P ∪ Q) := fun p hp => (mem_union.mp hp).elim (h p) (hQ p)
  have le : weight (P ∪ Q) ≤ sSup W := le_csSup bd ⟨_,both,rfl⟩
  unfold weight at le hx ⊢
  rw [sum_union dis] at le
  linarith

theorem shift {P : Finset ℕ} (hp : allowed P) (K : ℕ) :
    ∃ x : ℕ, x % 4 = 3 ∧ ∀ p ∈ P, p^K ∣ x := by
  have e : (∏ p ∈ P, p^(2*K)) % 4 = 1 := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P h ih =>
      have u : p % 4 = 3 := (hp p (mem_insert_self _ _)).2
      have v : allowed P := fun q hq => hp q (mem_insert_of_mem hq)
      have modpow : p^(2*K) % 4 = 1 := by
        have sq : (p*p) % 4 = 1 := by rw [Nat.mul_mod,u]
        rw [pow_mul,pow_two,Nat.pow_mod,sq,one_pow];decide
      rw [prod_insert h,Nat.mul_mod,modpow,ih v]
  refine ⟨3*(∏ p ∈ P, p^(2*K)),by rw [Nat.mul_mod,e],?_⟩
  intro p h
  exact (pow_dvd_pow p (by omega : K ≤ 2*K)).trans
    ((dvd_prod_of_mem (fun p => p^(2*K)) h).trans (dvd_mul_left _ _))

theorem split {P : Finset ℕ} (hp : allowed P) (K x N : ℕ)
    (modx : x % 4 = 3) (dv : ∀ p ∈ P, p^K ∣ x) (le : x ≤ N) :
    ∃ Q, allowed Q ∧ Disjoint P Q ∧
      ((sums N).card:ℝ) ≤ N * ((P.card:ℝ)/2^K) + (5*(N:ℝ))*weight Q := by
  let Q := ((range (5*N+1)).filter bad) \ P
  have hQ : allowed Q := fun p h => (mem_filter.mp (mem_sdiff.mp h).1).2
  refine ⟨Q,hQ,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),?_⟩
  let f (n : ℕ) := 4*n+x
  let U := P.biUnion (fun p => mult N (p^K))
  let V := Q.biUnion (fun p => mult (5*N) p)
  have inc : (sums N).image f ⊆ U.image f ∪ V := by
    intro y h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨pos,hi,goodn⟩ := mem_sums.mp hn
    obtain ⟨p,hp',dvd,odd⟩ := shift_bad (x:=4*n+x) (by omega)
    by_cases small : p ∈ P
    · have h : p^K ∣ n := by
        by_contra no
        rw [preserve hp' pos (dv p small) no] at odd
        exact odd (parity hp' pos goodn)
      exact mem_union_left _ (mem_image_of_mem f (mem_biUnion.mpr ⟨p,small,mem_mult pos hi h⟩))
    have lt := Nat.le_of_dvd (show 0 < 4*n+x by omega) dvd
    have pq : p ∈ Q := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩,small⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,pq,mem_mult (by unfold f;omega) (by unfold f;omega) dvd⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  rw [card_image_of_injective _ (show Function.Injective f from fun i j e => by unfold f at e;omega),
    card_image_of_injective _ (show Function.Injective f from fun i j e => by unfold f at e;omega)] at h
  have hu : (U.card:ℝ) ≤ N * ((P.card:ℝ)/2^K) := by
    apply (estimate N P (fun p => p^K) (fun p hp' => pow_pos (hp p hp').1.pos K)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (sum_le_card_nsmul P (fun p => (1:ℝ)/((p^K:ℕ):ℝ)) (1/2^K) ?_).trans
    · rw [nsmul_eq_mul,←mul_div_assoc,mul_one]
    intro p h
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.pow_le_pow_left (hp p h).1.two_le K))
  have hv := estimate (5*N) Q id (fun p h => (hQ p h).1.pos)
  push_cast at hv
  exact (show ((sums N).card:ℝ) ≤ U.card + (V.card:ℝ) by exact_mod_cast h).trans (add_le_add hu hv)

theorem sparse (D M : ℕ) : ∃ N ≥ M, D*(sums N).card ≤ N := by
  by_contra! h
  have hd : dense D M := fun n hn => (h n hn).le
  let ε := 1/(8*((D:ℝ)+1))
  have pos : 0 < ε := by unfold ε;positivity
  obtain ⟨P,hp,small⟩ := tail hd pos
  obtain ⟨K,hK⟩ := exists_nat_gt ((P.card:ℝ)/ε)
  have bound : (P.card:ℝ)/2^K ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pos).mp (hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le))
  obtain ⟨x,e,dv⟩ := shift hp K
  let N := M+x+1
  obtain ⟨Q,hQ,dis,ineq⟩ := split hp K x N e dv (by unfold N;omega)
  have lim : ((sums N).card:ℝ) ≤ 6*N*ε := by
    linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left (small Q hQ dis).le (Nat.cast_nonneg (α:=ℝ) N)]
  have strict : (N:ℝ) < D*((sums N).card:ℝ) := by exact_mod_cast h N (by unfold N;omega)
  unfold ε at lim
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at lim
  linarith [Nat.cast_nonneg (α:=ℝ) (sums N).card]
end
end Mine247.H.Sieve
#print axioms Mine247.H.Sieve.sparse
