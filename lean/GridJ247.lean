import AvoidJ247

namespace Mine247.J.Thin
open Finset
open scoped Classical
noncomputable section

def background (n : ℕ) := range (n^4+1) ∪
  ((range (20*n+1) ×ˢ range (n^2+1)).image (fun p => (n^p.1 * p.2)^2))
def Q (n : ℕ) := n^(8*n)
def finish (n : ℕ) := n^(20*n)
def width (n : ℕ) := n^2
def radius (n : ℕ) := n^4

variable {n : ℕ}

theorem background_le (h : 64 ≤ n) : (background n).card ≤ n^5 := by
  unfold background
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  rw [card_product,card_range,card_range,card_range]
  have h1 : n^3 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : n ≤ n^4 := Nat.le_self_pow (by decide) _
  linarith [Nat.mul_le_mul_right (n^4) h]

theorem qlarge (h : 64 ≤ n) : 2*radius n ≤ Q n := by
  unfold Q radius
  apply (Nat.mul_le_mul_right (n^4) (by omega : 2 ≤ n)).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem choices (h : 64 ≤ n) :
    ∃ i < Q n, Safe (background n) n (2*radius n) (cand (Q n) i) := by
  apply many _ (background_le h) (by have : 0 < n := (by omega); positivity) (qlarge h)
  have le : n+1 ≤ n^2 := by nlinarith
  apply lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.mul_le_mul_right ((n^5)^n) le))
  rw [←pow_mul,←pow_add,←pow_succ']
  exact Nat.pow_lt_pow_right (by omega) (by omega : 2 + 5*n + 1 < 8*n)

def root (n : ℕ) := if h : 64 ≤ n then Q n + Nat.find (choices h) else 0
def mark (n : ℕ) := (root n)^2

theorem chosen (h : 64 ≤ n) :
    Q n ≤ root n ∧ root n < 2*Q n ∧ Safe (background n) n (2*radius n) (mark n) := by
  have sp := Nat.find_spec (choices h)
  unfold mark root
  rw [dite_eq_left h]
  exact ⟨by omega,by omega,sp.2⟩

theorem thick (h : 64 ≤ n) : width n < radius n :=
  Nat.pow_lt_pow_right (by omega) (by decide : 2 < 4)

theorem large (h : 64 ≤ n) : n^4 < mark n := by
  have := (chosen h).1
  have p := qlarge h
  have g : 0 < n^4 := by have : 0 < n := (by omega); positivity
  unfold radius at p
  exact lt_of_lt_of_le (by omega : n^4 < root n) (Nat.le_self_pow (by decide) _)

theorem max_cut (h : 64 ≤ n) : n*mark n+width n+radius n+2 ≤ finish n := by
  have np : 0 < n := by omega
  have b := (chosen h).2.1
  have lo : n^4 ≤ (Q n)^2 := (Nat.pow_le_pow_right np (by omega : 4 ≤ 8*n)).trans
    (Nat.le_self_pow (by decide) _)
  have lo' : n^2 ≤ n^4 := (thick h).le
  have lo'' : 2 ≤ n^4 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ n*(2*Q n)^2 + n^2+n^4+2 := by
      unfold mark width radius
      gcongr
    _ ≤ n^2*(Q n)^2 := by
      have u : 4*n+3 ≤ n^2 := by nlinarith
      linarith [Nat.mul_le_mul_right (Q n ^ 2) u]
    _ ≤ finish n := by
      unfold Q finish
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right np (by omega)

theorem longer (h : 64 ≤ n) : n^4 < finish n :=
  Nat.pow_lt_pow_right (by omega) (by omega : 4 < 20*n)
end
end Mine247.J.Thin
#print axioms Mine247.J.Thin.chosen
#print axioms Mine247.J.Thin.max_cut
