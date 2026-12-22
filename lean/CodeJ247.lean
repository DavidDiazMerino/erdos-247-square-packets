import RichJ247
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace Mine247.J
open Finset Filter
open scoped Classical
noncomputable section

def side (k : ℕ) := root (scale k)
def start (k : ℕ) := side k ^ 2
def block (k : ℕ) := Ioc (start k) (start k+k)
def coded (F : ℕ → Set ℕ) := {x : ℕ | x ∈ squareSet ∨
    ∃ k, x ∈ block k ∧ x - start k ∈ F k}

theorem length (k : ℕ) : (k+1)^3 ≤ side k := by
  have hi := high k
  apply (Nat.pow_le_pow_left (show k+1 ≤ scale k by omega) 3).trans
  apply (Nat.pow_le_pow_right (by omega : 0 < scale k) (by decide : 3 ≤ 6)).trans
  exact (spec _).1.trans ((level_large (big k) _).trans (root_big (big k)).le)

theorem inside {k x : ℕ} (h : x ∈ block k) :
    scale k < x ∧ x ≤ finish (scale k) ∧ ¬ ∃ i : ℕ, x = i^2 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have sk : k+1 ≤ side k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (length k)
  have hk := high k
  have a : scale k < start k := (order _ (big k)).1
  have mx := max_cut (big k)
  have up : start k ≤ scale k * mark (scale k) := Nat.le_mul_of_pos_left _ (by omega)
  have p := giant (big k)
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨i,rfl⟩
  unfold start at lo hi
  have lt : side k < i := by
    by_contra! e
    exact (not_le_of_gt lo) (Nat.pow_le_pow_left e _)
  nlinarith

theorem keep_code (F : ℕ → Set ℕ) : Keep (coded F) := by
  refine ⟨fun k => Or.inl (required k),?_⟩
  rintro x (h|⟨k,h,_⟩)
  · exact h.2.2
  have q : mark (scale k) < x ∧ x ≤ mark (scale k) + k := mem_Ioc.mp h
  have := high k
  exact one_stage (inside h).1.le (inside h).2.1 (Or.inr ⟨q.1.le,by omega⟩)

theorem digits (F : ℕ → Set ℕ) {k r : ℕ} (lo : 0 < r) (hi : r ≤ k) :
    start k + r ∈ coded F ↔ r ∈ F k := by
  have here : start k+r ∈ block k := mem_Ioc.mpr ⟨by omega,by omega⟩
  obtain ⟨a,b,c⟩ := inside here
  refine ⟨?_,fun h => Or.inr ⟨k,here,by simpa using h⟩⟩
  rintro (sq|⟨j,h,g⟩)
  · exact (c sq.2.1).elim
  obtain ⟨u,v,_⟩ := inside h
  have e : j = k := by
    rcases lt_trichotomy j k with lt|eq|gt
    · have := earlier lt;omega
    · exact eq
    · have := earlier gt;omega
  subst j
  simpa using g

def words (j : ℕ) := {r : ℕ | r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true}

theorem encode (W : Set ℕ) (m : ℕ) :
    ∃ j : ℕ, 2^m ≤ j ∧ j < 2^(m+1) ∧
      ∀ r : ℕ, 0 < r → r ≤ m → (j.testBit (m-r) = true ↔ r ∈ W) := by
  induction m with
  | zero => exact ⟨1,by decide,by decide,by intros;omega⟩
  | succ m ih =>
    obtain ⟨j,lo,hi,h⟩ := ih
    let d : ℕ := if m+1 ∈ W then 1 else 0
    have d1 : d ≤ 1 := by unfold d;split <;> omega
    refine ⟨2*j+d,?_,?_,?_⟩
    · rw [pow_succ];omega
    · rw [pow_succ 2 (m+1)];omega
    intro r hr hm
    rcases eq_or_lt_of_le hm with e|e
    · rw [e,Nat.sub_self,Nat.testBit_zero,decide_eq_true_eq]
      unfold d
      split <;> simp_all
    rw [show m+1-r = (m-r).succ by omega,Nat.testBit_succ,
        show (2*j+d)/2 = j by omega]
    exact h r hr (by omega)

theorem occur (W : Set ℕ) (m T : ℕ) :
    ∃ j ≥ T, ∀ r : ℕ, 0 < r → r ≤ m → (start j+r ∈ coded words ↔ r ∈ W) := by
  obtain ⟨j,lo,hi,h⟩ := encode W (m+T)
  have := Nat.lt_two_pow_self (n:=m+T)
  refine ⟨j,by omega,?_⟩
  intro r hr hm
  rw [digits words hr (by omega)]
  change (r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true) ↔ _
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi, and_iff_right (by omega)]
  exact h r hr (by omega)


end
end Mine247.J
#print axioms Mine247.J.occur
#print axioms Mine247.J.keep_code
