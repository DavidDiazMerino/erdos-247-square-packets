import FamilyI247
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace Mine247.I
open Finset Filter
open scoped Classical
noncomputable section

def side (k : ℕ) := finish (scale k)+2
def start (k : ℕ) := side k ^ 2
def block (k : ℕ) := Ioc (start k) (start k+k)
def coded (F : ℕ → Set ℕ) := {x : ℕ | x ∈ squareSet ∨
    ∃ k, x ∈ block k ∧ x - start k ∈ F k}

theorem length (k : ℕ) : (k+1)^3 ≤ side k := by
  have high' := high k
  have lb : scale k ≤ 9^(scale k) := by
    have e : ∀ n : ℕ, n^2 ≤ 9^n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ 9]
        have o : 1 ≤ 9^n := Nat.one_le_pow n _ (by decide)
        nlinarith
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (e _)
  apply (Nat.pow_le_pow_left (show k+1 ≤ scale k by omega) 3).trans
  unfold side finish cut marker
  nlinarith [Nat.mul_le_mul_left (scale k ^ 2) lb]

theorem inside {k x : ℕ} (h : x ∈ block k) :
    finish (scale k) < x ∧ x ≤ scale (k+1) ∧ ¬ ∃ i : ℕ, x = i^2 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have sk : k+1 ≤ side k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (length k)
  have s : finish (scale k)+2 = side k := rfl
  unfold start at lo hi
  refine ⟨by nlinarith,?_,?_⟩
  · have eq : scale (k+1) = (side k^2)^2 := by rw [scale,←pow_mul];rfl
    rw [eq]
    have := Nat.mul_le_mul_right (side k ^ 2) (show 2 ≤ side k ^ 2 by nlinarith)
    nlinarith
  · rintro ⟨i,rfl⟩
    have lt : side k < i := by
      by_contra! e
      exact (not_le_of_gt lo) (Nat.pow_le_pow_left e _)
    nlinarith

theorem keep_code (F : ℕ → Set ℕ) : Keep (coded F) := by
  refine ⟨fun k => Or.inl (required k),?_⟩
  rintro x (h|⟨k,h,_⟩)
  · exact h.2.2
  exact buffer (inside h).1 (inside h).2.1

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
    · have := increasing.monotone (show j+1 ≤ k from lt)
      obtain ⟨_,_⟩ := order _ (big k)
      omega
    · exact eq
    · have := increasing.monotone (show k+1 ≤ j from gt)
      obtain ⟨_,_⟩ := order _ (big j)
      omega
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
end Mine247.I
#print axioms Mine247.I.occur
#print axioms Mine247.I.keep_code
