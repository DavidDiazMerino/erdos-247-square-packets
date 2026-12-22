import SplitJ247

namespace Mine247.J
open Finset
open scoped Classical
noncomputable section

def Stage (A : Set ℕ) (n : ℕ) := mark n ∈ A ∧ ∀ x ∈ A, x ≤ finish n → allowed n x
variable {A : Set ℕ} {n d : ℕ}

theorem cutoff (hn : 64 ≤ n) (dn : d ≤ n) : cut (center n d) (radius n) ≤ finish n := by
  have := Nat.mul_le_mul_right (mark n) dn
  unfold cut center
  have := max_cut hn
  omega

theorem success (hn : 64 ≤ n) (dn : d ≤ n) (stage : Stage A n) :
    let t := center n d
    let L := radius n
    let W := width n
    let S := points A (cut t L)
    (∀ j ≤ d, Clear S j t L W) ∧ (∀ j < d, hits S j t W = 0) ∧ 0 < hits S d t W := by
  let t := center n d
  let L := radius n
  let W := width n
  let S := points A (cut t L)
  have short : W < L := thick hn
  have ok {j : ℕ} (f : Fin j → ℕ) (hf : f ∈ tuples S j) (i : Fin j) : allowed n (f i) := by
    obtain ⟨le,mem⟩ := Schedule.in_points.mp (Fintype.mem_piFinset.mp hf i)
    exact stage.2 _ mem (le.trans (cutoff hn dn))
  refine ⟨?_,?_,?_⟩
  · intro j jd f hf
    rcases separate hn dn jd f (ok f hf) with (a|a)|a
    · exact Or.inl a
    · exact Or.inr (Or.inr a)
    · exact Or.inr (Or.inl a.2)
  · intro j jd
    apply sum_eq_zero
    intro f hf
    have e : Far (weight f) t L :=
      (separate hn dn jd.le f (ok f hf)).resolve_right (fun g => jd.ne g.1)
    unfold Far at e
    change tile (weight f) t W = 0
    exact ite_eq_right (by omega : ¬ (weight f ≤ t ∧ t ≤ weight f + W))
  · let f : Fin d → ℕ := fun _ => mark n
    have mem : f ∈ tuples S d := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have dp : 0 < d := Nat.zero_lt_of_lt (Fin.isLt i)
      have := Nat.le_mul_of_pos_left (mark n) dp
      exact Schedule.in_points.mpr ⟨by unfold f t cut center;omega,stage.1⟩
    have w : weight f = d * mark n := by simp [weight,f]
    apply lt_of_lt_of_le _ (single_le_sum (f:=fun g => tile (weight g) t W)
      (fun _ _ => Nat.zero_le _) mem)
    unfold tile
    rw [ite_eq_left (by unfold t center W;omega : weight f ≤ t ∧ t ≤ weight f+W)]
    positivity

theorem enough (hn : 64 ≤ n) (dn : d ≤ n) {C : ℝ} (hc : C < n) :
    C * ((cut (center n d) (radius n):ℝ)+1)^d * 2^width n < 2^radius n := by
  have vp := giant hn
  have v : (1:ℝ) ≤ radius n := by exact_mod_cast (show 1 ≤ radius n by omega)
  have size : finish n + 1 ≤ radius n ^ (6*n^n+1) := by
    have big : 1 ≤ finish n := by have := longer hn;omega
    have a := Nat.mul_le_mul_left (finish n) (show 2 ≤ radius n by omega)
    rw [pow_succ, mul_comm 6, pow_mul]
    change finish n + 1 ≤ finish n * radius n
    omega
  have sz : (cut (center n d) (radius n):ℝ)+1 ≤ (radius n:ℝ)^(6*n^n+1) := by
    exact_mod_cast (Nat.add_le_add_right (cutoff hn dn) 1).trans size
  have p := (pow_le_pow_left₀ (by positivity) sz d).trans (pow_le_pow_right₀ (one_le_pow₀ v) dn)
  rw [←pow_mul] at p
  apply lt_of_le_of_lt _ (spec n).2.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc.le p (by positivity) (by positivity)) (by positivity)

end
end Mine247.J
#print axioms Mine247.J.success
#print axioms Mine247.J.enough
