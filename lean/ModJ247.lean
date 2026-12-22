import RadixJ247

namespace Mine247.J
open Finset
open scoped Classical
noncomputable section

def background (n : ℕ) := (range (finish n+1)).filter (fun x =>
  ∃ k : ℕ, ∀ i ≤ n, i ≠ k → x % (level n i)^2 ≤ level n i)

variable {n : ℕ}
theorem small_bg (hn : 64 ≤ n) {x : ℕ} (h : x ≤ radius n) : x ∈ background n :=
  mem_filter.mpr ⟨mem_range.mpr (by have := longer hn;omega),
    0,fun i _ _ => (Nat.mod_le _ _).trans (h.trans (level_large hn i))⟩

theorem congruent (hn : 64 ≤ n) {i : ℕ} (hi : i ≤ n) :
    (n+1)^2 * mark n ≡ 1 [MOD (level n i)^2] := by
  have a : ((n+1)*root n+1)^2 ≡ 0 [MOD (level n i)^2] := by
    rw [identity hn]
    exact Nat.modEq_zero_iff_dvd.mpr ((nested hn hi).trans (dvd_pow_self _ (by decide)))
  have b : 2*((n+1)*root n+1) ≡ 0 [MOD (level n i)^2] := by
    rw [identity hn]
    exact Nat.modEq_zero_iff_dvd.mpr ((nested hn hi).trans (dvd_mul_left _ _))
  have g : (n+1)^2*mark n+2*((n+1)*root n+1) ≡ 1+0 [MOD (level n i)^2] := by
    rw [show (n+1)^2*mark n+2*((n+1)*root n+1) = 1+((n+1)*root n+1)^2 by unfold mark;ring]
    exact a.add_left 1
  exact Nat.ModEq.add_right_cancel b g

theorem short_bound (hn : 64 ≤ n) {u : ℕ} (hu : radius n ≤ u) :
    n + (n+1)^2 * (n*u + 2*u) < u^2 := by
  have a : (n+1)^2*(n+2)+1 ≤ n^6 := by
    have d : n^3 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have e : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have g : n ≤ n^2 := Nat.le_self_pow (by decide) _
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 4 ≤ 6))
    linarith [Nat.mul_le_mul_right (n^3) hn]
  have z := (giant hn).trans hu
  linarith [Nat.mul_le_mul_right u (a.trans ((spec n).1.trans hu))]

theorem avoid (hn : 64 ≤ n) {i r s T : ℕ} (hi : i ≤ n) (rp : 1 ≤ r) (rn : r ≤ n)
    (eq : s ≡ T [MOD (level n i)^2]) (low : T ≤ n * level n i) :
    Far s (r*mark n) (2*radius n) := by
  by_contra miss
  unfold Far at miss
  let a := r*mark n-s
  let b := s-r*mark n
  let P := (n+1)^2
  have e : s+a=r*mark n+b := by unfold a b;omega
  have hu := level_large hn i
  have al : a ≤ 2*level n i := by unfold a;omega
  have bl : b ≤ 2*level n i := by unfold b;omega
  have g : P*(T+a) ≡ r+P*b [MOD (level n i)^2] := by
    apply ((eq.symm.add_right a).mul_left P).trans
    rw [e,mul_add,show P*(r*mark n) = r*(P*mark n) by ring]
    have w : r*(P*mark n) ≡ r [MOD (level n i)^2] := by
      simpa [P] using (congruent hn hi).mul_left r
    exact w.add_right _
  have bound := short_bound hn hu
  have left : P*(T+a) < (level n i)^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left P (Nat.add_le_add low al)) (by unfold P;omega)
  have right : r+P*b < (level n i)^2 := by
    apply lt_of_le_of_lt _ bound
    exact Nat.add_le_add rn (Nat.mul_le_mul_left _ (by omega))
  have equal := g.eq_of_lt_of_lt left right
  have dvd : P ∣ r := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right P b)).mpr
    rw [←equal]
    exact dvd_mul_right _ _
  have := Nat.le_of_dvd rp dvd
  unfold P at this
  nlinarith

theorem safe (hn : 64 ≤ n) (r : ℕ) (rp : 1 ≤ r) (rn : r ≤ n)
    (j : ℕ) (jn : j ≤ n) (f : Fin j → ℕ) (hf : f ∈ tuples (background n) j) :
    Far (weight f) (r*mark n) (2*radius n) := by
  have good (x : Fin j) := (mem_filter.mp (Fintype.mem_piFinset.mp hf x)).2
  choose k hk using good
  have less : (univ.image k).card < (range (n+1)).card := by
    apply lt_of_le_of_lt card_image_le
    simp [jn]
  obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card less
  let R (x : Fin j) := f x % (level n i)^2
  have low (x : Fin j) (_ : x ∈ (univ : Finset (Fin j))) : R x ≤ level n i := by
    apply hk x i (by have := mem_range.mp hi;omega)
    intro e
    exact miss (mem_image.mpr ⟨x,mem_univ _,e.symm⟩)
  have bound := sum_le_sum low
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bound
  apply avoid hn (by have := mem_range.mp hi;omega : i ≤ n) rp rn _
    (bound.trans (Nat.mul_le_mul_right _ jn))
  unfold weight
  generalize (univ : Finset (Fin j)) = u
  induction u using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert x u h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Nat.mod_modEq _ _).symm.add ih

end
end Mine247.J
#print axioms Mine247.J.safe
