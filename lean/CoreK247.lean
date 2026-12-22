import CoreH247
namespace Mine247
open Finset Filter
open scoped Classical
noncomputable section

abbrev Path := ℕ → Bool
def label (x : Path) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * label x n + if x n then 1 else 0

theorem label_lt (x : Path) (n : ℕ) : label x n < 2^n := by
  induction n with
  | zero => simp [label]
  | succ n ih => rw [label, pow_succ]; split <;> omega

theorem distinct {x y : Path} (h : x ≠ y) : ∀ᶠ n in atTop, label x n ≠ label y n := by
  have : ∃ k, x k ≠ y k := by
    by_contra! h'; exact h (funext h')
  obtain ⟨k,hk⟩ := this
  refine eventually_atTop.mpr ⟨k+1, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [label]
    cases hx : x k <;> cases hy : y k <;> simp [hx,hy] at hk ⊢ <;> omega
  | succ n hn ih =>
    simp only [label]
    split <;> split <;> omega
namespace D
noncomputable def series (A : Path → Set ℕ) (b : ℕ) (x : Path) :=
  ∑' n : ℕ, (if n ∈ A x then (1:ℝ) else 0)/(b:ℝ)^n
theorem apart {b n : ℕ} (hb : 2 ≤ b) {A C : Set ℕ} (ha : n ∈ A) (hc : n ∉ C)
    (agree : ∀ i < n+3, i ≠ n → (i ∈ A ↔ i ∈ C)) :
    3/4 ≤ (b:ℝ)^n*(val b A - val b C) ∧ (b:ℝ)^n*(val b A - val b C) ≤ 5/4 := by
  have eq : (b:ℝ)^n * ((∑ i ∈ range (n+3), (flag A i:ℝ)/(b:ℝ)^i) -
      ∑ i ∈ range (n+3), (flag C i:ℝ)/(b:ℝ)^i) = 1 := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · have h : (b:ℝ)^n ≠ 0 := by positivity
      simp only [flag,ite_eq_left ha,ite_eq_right hc,Int.cast_one,Int.cast_zero,zero_div,
        sub_zero,mul_div_cancel₀ _ h]
    intro i hi hin
    simp only [flag,agree i (mem_range.mp hi) hin,sub_self]
  obtain ⟨a,a'⟩ := tail hb A n
  obtain ⟨c,c'⟩ := tail hb C n
  constructor <;> linarith
end D
end
end Mine247
#print axioms Mine247.D.apart
