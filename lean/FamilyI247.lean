import ScaleI247

/-! Disjoint scales, surviving squares, and completely free intervals. -/
namespace Mine247.I
open Finset
open scoped Classical
noncomputable section

def scale : ℕ → ℕ
  | 0 => 16
  | k+1 => (finish (scale k)+2)^4

def admissible (x : ℕ) := ∀ k, x ≤ finish (scale k) → allowed (scale k) x
def Keep (A : Set ℕ) := (∀ k, marker (scale k) ∈ A) ∧ ∀ x ∈ A, admissible x
def squareSet := {x : ℕ | 0 < x ∧ (∃ i : ℕ, x = i^2) ∧ admissible x}

theorem order (n : ℕ) (h : 16 ≤ n) : n < marker n ∧ marker n < finish n := by
  have := marker_size n h
  unfold finish cut
  constructor
  · nlinarith
  · omega

theorem next (k : ℕ) : finish (scale k) < scale (k+1) := by
  rw [scale]
  exact lt_of_lt_of_le (by omega : finish (scale k) < finish (scale k)+2)
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem high (k : ℕ) : k+16 ≤ scale k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := next k
    obtain ⟨_,_⟩ := order (scale k) (by omega)
    omega

theorem big (k : ℕ) : 16 ≤ scale k := by have := high k;omega

theorem increasing : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨a,b⟩ := order (scale k) (big k)
  exact a.trans (b.trans (next k))

theorem earlier {k j : ℕ} (h : k < j) : finish (scale k) < scale j :=
  (next k).trans_le (increasing.monotone h)

theorem required (k : ℕ) : marker (scale k) ∈ squareSet := by
  obtain ⟨a,b⟩ := order (scale k) (big k)
  refine ⟨by omega,?_,?_⟩
  · refine ⟨8*scale k*3^(scale k),?_⟩
    unfold marker
    rw [mul_pow,mul_pow,←pow_mul,mul_comm (scale k) 2,pow_mul]
    rfl
  intro j hj
  rcases lt_trichotomy j k with lt|eq|gt
  · have := earlier lt;omega
  · subst j;exact marker_ok _ (big _)
  · exact early _ _ (big _) (b.trans (earlier gt)).le

theorem buffer {k x : ℕ} (lo : finish (scale k) < x) (hi : x ≤ scale (k+1)) :
    admissible x := by
  intro j hj
  rcases lt_trichotomy j k with lt|eq|gt
  · have := earlier lt
    obtain ⟨a,b⟩ := order (scale k) (big k)
    omega
  · subst j;omega
  · exact early _ _ (big _) (hi.trans (increasing.monotone gt))

theorem pure : Keep squareSet := ⟨required,fun _ h => h.2.2⟩

theorem infinite {A : Set ℕ} (h : Keep A) : A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  have := high k
  exact ⟨_,h.1 k, lt_trans (by omega : k < scale k) (order _ (big k)).1⟩

theorem family {A : Set ℕ} (h : Keep A) : Excludes (D.val 2 A) := by
  apply cubic
  apply scale_windows
  intro B
  exact ⟨scale B,by have := high B;omega,h.1 B,fun x hx => h.2 x hx B⟩

end
end Mine247.I
#print axioms Mine247.I.family
#print axioms Mine247.I.pure
#print axioms Mine247.I.buffer
