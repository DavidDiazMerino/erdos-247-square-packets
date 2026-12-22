import TransJ247

namespace Mine247.J
open Finset Filter
open scoped Classical
noncomputable section

def scale : ℕ → ℕ
  | 0 => 64
  | k+1 => finish (scale k)+1

def admissible (x : ℕ) := ∀ k, x ≤ finish (scale k) → allowed (scale k) x
def Keep (A : Set ℕ) := (∀ k, mark (scale k) ∈ A) ∧ ∀ x ∈ A, admissible x
def squareSet := {x : ℕ | 0 < x ∧ (∃ i : ℕ, x = i^2) ∧ admissible x}

theorem order (n : ℕ) (h : 64 ≤ n) : n < mark n ∧ mark n < finish n := by
  have g := giant h
  have lo := large h
  have := max_cut h
  have z : mark n ≤ n * mark n := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem next (k : ℕ) : finish (scale k) < scale (k+1) := by rw [scale];omega

theorem high (k : ℕ) : k+64 ≤ scale k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := next k
    obtain ⟨_,_⟩ := order (scale k) (by omega)
    omega

theorem big (k : ℕ) : 64 ≤ scale k := by have := high k;omega

theorem increasing : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨a,b⟩ := order (scale k) (big k)
  exact a.trans (b.trans (next k))

theorem earlier {k j : ℕ} (h : k < j) : finish (scale k) < scale j :=
  (next k).trans_le (increasing.monotone h)

theorem one_stage {k x : ℕ} (lo : scale k ≤ x) (hi : x ≤ finish (scale k))
    (ok : allowed (scale k) x) : admissible x := by
  intro j hj
  rcases lt_trichotomy j k with lt|eq|gt
  · have := earlier lt;omega
  · subst j;exact ok
  · have := earlier gt
    have := giant (big j)
    exact Or.inl (small_bg (big j) (by omega))

theorem required (k : ℕ) : mark (scale k) ∈ squareSet := by
  obtain ⟨a,b⟩ := order (scale k) (big k)
  exact ⟨by omega,⟨root (scale k),rfl⟩,one_stage a.le b.le (Or.inr ⟨le_rfl,by omega⟩)⟩

theorem pure : Keep squareSet := ⟨required,fun _ h => h.2.2⟩

theorem infinite {A : Set ℕ} (h : Keep A) : A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  have := high k
  exact ⟨_,h.1 k, lt_trans (by omega : k < scale k) (order _ (big k)).1⟩

theorem family {A : Set ℕ} (h : Keep A) : Transcendental ℚ (D.val 2 A) := by
  apply trans
  intro B
  exact ⟨scale B,by have := high B;omega,h.1 B,fun x hx => h.2 x hx B⟩

theorem thick_blocks (B : ℕ) : ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ squareSet := by
  let n := scale B
  have hn : 64 ≤ n := big B
  have hb : B+64 ≤ n := high B
  refine ⟨scale B,by omega,?_⟩
  intro i hi le
  have u : i^2 ≤ radius n := by
    apply (Nat.pow_le_pow_left le 2).trans
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2*2 ≤ 6)).trans (spec n).1
  have v : scale B ≤ i^2 := hi.trans (Nat.le_self_pow (by decide) _)
  exact ⟨by omega,⟨i,rfl⟩,one_stage v (u.trans (longer hn).le) (Or.inl (small_bg hn u))⟩

end
end Mine247.J
#print axioms Mine247.J.family
#print axioms Mine247.J.pure
#print axioms Mine247.J.thick_blocks
