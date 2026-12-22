import FamilyJ247

/-! Every sufficiently long prefix contains a full grid of square positions. -/
namespace Mine247.J
open Finset Filter
open scoped Classical
noncomputable section

variable {n X : ℕ}

theorem levels (hn : 64 ≤ n) : Monotone (level n) := by
  intro i j ij
  exact Nat.pow_le_pow_right (by have := giant hn;omega : 0 < radius n)
    (Nat.pow_le_pow_right (by omega) ij)

theorem low_bg (hn : 64 ≤ n) {x : ℕ} (h : x ≤ level n 1) (le : x ≤ finish n) :
    x ∈ background n := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),0,?_⟩
  intro i _ ne
  exact (Nat.mod_le _ _).trans (h.trans (levels hn (by omega)))

theorem grid_local (hn : 64 ≤ n) (hx : level n 1 < X) :
    ∃ b ≥ radius n, b^n ≤ X ∧ ∀ x ≤ X, b^2 ∣ x → x ≤ finish n → x ∈ background n := by
  let V := (range (n+1)).filter (fun i => level n i < X)
  have one : 1 ∈ V := mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩
  let p := V.max' ⟨1,one⟩
  have p1 : 1 ≤ p := le_max' V _ one
  have lt : level n p < X := (mem_filter.mp (max'_mem V ⟨1,one⟩)).2
  let b := level n (p-1)
  have eq : b^n = level n p := by
    unfold b level
    rw [←pow_mul,←pow_succ,Nat.sub_add_cancel p1]
  refine ⟨b,level_large hn _,eq.le.trans lt.le,?_⟩
  intro x xu dv xf
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),p,?_⟩
  intro i hi ne
  rcases lt_or_gt_of_ne ne with a|a
  · have d : level n i ^ 2 ∣ b^2 := by
      exact nested hn (show i ≤ p-1 by omega)
    rw [Nat.mod_eq_zero_of_dvd (d.trans dv)]
    omega
  · have h : X ≤ level n i := by
      by_contra! no
      have m : i ∈ V := mem_filter.mpr ⟨mem_range.mpr (by omega),no⟩
      exact (not_le_of_gt a) (le_max' V _ m)
    exact (Nat.mod_le _ _).trans (xu.trans h)

def Rich (A : Set ℕ) := ∀ D : ℕ, ∀ᶠ X in atTop, ∃ b : ℕ, 1 ≤ b ∧ b^D ≤ X ∧
  ∀ i : ℕ, 0 < i → (b*i)^2 ≤ X → (b*i)^2 ∈ A

theorem rich : Rich squareSet := by
  intro D
  filter_upwards [eventually_ge_atTop (level (scale D) 1+1)] with X hx
  let V := (range (X+1)).filter (fun k => level (scale k) 1 < X)
  have le (k : ℕ) : k ≤ level (scale k) 1 := by
    have := level_large (big k) 1
    have := giant (big k)
    have := high k
    omega
  have member (k) (u : level (scale k) 1 < X) : k ∈ V :=
    mem_filter.mpr ⟨mem_range.mpr (by have := le k;omega),u⟩
  have md := member D hx
  let k := V.max' ⟨D,md⟩
  have dk : D ≤ k := le_max' V _ md
  have lt := (mem_filter.mp (max'_mem V ⟨D,md⟩)).2
  obtain ⟨b,lb,bx,grid⟩ := grid_local (big k) lt
  have bp : 1 ≤ b := by have := giant (big k);omega
  refine ⟨b,bp,(Nat.pow_le_pow_right bp (by have := high k;omega)).trans bx,?_⟩
  intro i ip u
  have z : 0 < (b*i)^2 := by have : 0 < b := bp;positivity
  have l : scale k ≤ (b*i)^2 := by
    have := giant (big k)
    exact le_trans (by omega : scale k ≤ b) ((Nat.le_mul_of_pos_right _ ip).trans (Nat.le_self_pow (by decide) _))
  refine ⟨z,⟨b*i,rfl⟩,?_⟩
  intro j hj
  rcases lt_trichotomy j k with a|a|a
  · have := earlier a;omega
  · subst j
    exact Or.inl (grid _ u (by rw [mul_pow];exact dvd_mul_right _ _) hj)
  · have below : X ≤ level (scale j) 1 := by
      by_contra! e
      exact (not_le_of_gt a) (le_max' V _ (member j e))
    exact Or.inl (low_bg (big j) (u.trans below) hj)

end
end Mine247.J
#print axioms Mine247.J.rich
