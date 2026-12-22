import BalanceJ247

/-! A finite avoidance lemma. Each possible sum forbids at most one candidate. -/
namespace Mine247.J.Thin
open Finset
open scoped Classical
noncomputable section

def Far (s t H : ℕ) := s+H ≤ t ∨ t+H ≤ s
def cand (Q i : ℕ) := (Q+i)^2
def Safe (B : Finset ℕ) (n H m : ℕ) :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ j ≤ n, ∀ f ∈ tuples B j, Far (weight f) (r*m) H

theorem single {Q H r : ℕ} (h : H ≤ Q) (hr : 1 ≤ r) (s : ℕ) :
    ((range Q).filter (fun i => ¬ Far s (r*cand Q i) H)).card ≤ 1 := by
  have cmp (i j : ℕ) (lt : i < j) : r*cand Q i + 2*H ≤ r*cand Q j := by
    have d : cand Q i + 2*H ≤ cand Q j := by
      unfold cand
      have := Nat.pow_le_pow_left (show Q+i+1 ≤ Q+j by omega) 2
      nlinarith
    have z := Nat.mul_le_mul_left r d
    rw [mul_add] at z
    exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) _).trans z
  apply card_le_one.mpr
  intro i hi j hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  unfold Far at a b
  rcases lt_trichotomy i j with l|e|g
  · have := cmp i j l;omega
  · exact e
  · have := cmp j i g;omega

theorem many (B : Finset ℕ) {n H Q K : ℕ} (bc : B.card ≤ K) (kp : 0 < K)
    (h : H ≤ Q) (room : n*((n+1)*K^n) < Q) : ∃ i < Q, Safe B n H (cand Q i) := by
  let ban (r j : ℕ) (f : Fin j → ℕ) :=
    (range Q).filter (fun i => ¬ Far (weight f) (r*cand Q i) H)
  let row (r j : ℕ) := (tuples B j).biUnion (ban r j)
  let layer (r : ℕ) := (range (n+1)).biUnion (row r)
  let bad := (Icc 1 n).biUnion layer
  have bound : bad.card ≤ n*((n+1)*K^n) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ ((n+1)*K^n) ?_).trans
    · simp [Nat.card_Icc]
    intro r hr
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (K^n) ?_).trans
    · simp
    intro j hj
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ 1 (fun f _ => single h (mem_Icc.mp hr).1 (weight f))).trans
    rw [smul_eq_mul,mul_one,size]
    exact (Nat.pow_le_pow_left bc j).trans (Nat.pow_le_pow_right kp (by have := mem_range.mp hj;omega))
  obtain ⟨i,hi,g⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (range Q).card by rw [card_range];exact bound.trans_lt room)
  refine ⟨i,mem_range.mp hi,?_⟩
  intro r rp rn j hj f hf
  by_contra miss
  exact g (mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨rp,rn⟩,mem_biUnion.mpr
    ⟨j,mem_range.mpr (by omega),mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hi,miss⟩⟩⟩⟩)

end
end Mine247.J.Thin
#print axioms Mine247.J.Thin.many
