import PrefixH247

/-! Each ordered pair contributes at most one unit in total across all cuts. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def idx (v : ℕ × ℕ) := v.1 + v.2
def pairs (A : Set ℕ) (n : ℕ) := points A n ×ˢ points A n
def support (A : Set ℕ) (n : ℕ) := (pairs A n).image idx
def w (n t : ℕ) : ℝ := if n < t then 2^n / 2^t else 0
def energy (A : Set ℕ) (N n : ℕ) := ∑ v ∈ pairs A N, w n (idx v)

variable {A : Set ℕ} {a n t k N L : ℕ} {b c : ℤ}

theorem w_pos (n t) : 0 ≤ w n t := by unfold w;split <;> positivity

theorem budget (A : Set ℕ) (N : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, energy A N n ≤ ((points A N).card : ℝ)^2 := by
  have one (t : ℕ) : ∑ n ∈ S, w n t ≤ 1 := by
    unfold w
    rw [← sum_filter]
    simp only [div_eq_mul_inv,←sum_mul]
    rw [←div_eq_mul_inv]
    have sub : S.filter (· < t) ⊆ range t := fun i h => mem_range.mpr (mem_filter.mp h).2
    have le := sum_le_sum_of_subset_of_nonneg sub (f:=fun i => (2:ℝ)^i)
      (fun _ _ _ => by positivity)
    have geom : ∑ i ∈ range t, (2:ℝ)^i = 2^t-1 := by
      clear le sub
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ,ih,pow_succ];ring
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  unfold energy
  rw [sum_comm]
  apply (sum_le_sum (s:=pairs A N) (fun v _ => one (idx v))).trans
  simp [pairs,pow_two]

theorem decompose (A : Set ℕ) (n : ℕ) :
    ∃ r : ℤ, (2:ℝ)^n * z A n ^ 2 = r + energy A n n := by
  let early (v : ℕ × ℕ) : ℤ := if idx v ≤ n then 2^(n-idx v) else 0
  refine ⟨∑ v ∈ pairs A n, early v,?_⟩
  rw [z,pow_two,sum_mul_sum,← sum_product',mul_sum,Int.cast_sum,energy,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  change (2:ℝ)^n * (1/2^v.1 * (1/2^v.2)) = _
  rw [one_div_mul_one_div,←pow_add,←mul_div_assoc,mul_one]
  change (2:ℝ)^n / 2^(idx v) = _
  rcases le_or_gt (idx v) n with h|h
  · simp only [early,h,ite_true,w,not_lt.mpr h,ite_false,add_zero,Int.cast_pow,Int.cast_ofNat]
    rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel h]
  · simp [early,w,h,not_le.mpr h]

theorem floor_energy (root : poly a b c (D.val 2 A) = 0) (ha : 0 < a)
    (size : 4*(a:ℝ)+|(b:ℝ)| < 2^k) (nt : n < t) (hit : t ∈ support A n)
    (gap : Quiet A n (t+k+2)) :
    1 ≤ (2:ℝ)*a*energy A n n := by
  have e := small root size nt.le gap
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
  have lower : (2:ℝ)^n/2^idx v ≤ energy A n n := by
    simpa only [energy,w,nt,ite_true] using
      (single_le_sum (f:=fun v => w n (idx v)) (fun v _ => w_pos _ _) hv)
  have ep : 0 < energy A n n := lt_of_lt_of_le (by positivity) lower
  have up : |(2:ℝ)^n * poly a b c (z A n)| < energy A n n := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    apply lt_of_lt_of_le _ lower
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm];exact e)) (by positivity)
  obtain ⟨u,hu⟩ := dyadic A n
  obtain ⟨r,hr⟩ := decompose A n
  let I : ℤ := a*r + b*u + c*2^n
  have eq : (2:ℝ)^n * poly a b c (z A n) = I + a * energy A n n := by
    unfold poly I
    push_cast
    rw [← hu,show (r:ℝ) = 2^n*z A n^2 - energy A n n by linarith]
    ring
  rw [eq,abs_lt] at up
  have ge : energy A n n ≤ a * energy A n n :=
    le_mul_of_one_le_left ep.le (by exact_mod_cast ha)
  have neg : (I:ℝ) < 0 := by linarith
  have neg' : I < 0 := by exact_mod_cast neg
  have hi : (I:ℝ) ≤ -1 := by exact_mod_cast (show I ≤ -1 by omega)
  linarith

theorem extend (le : n ≤ N) (miss : ∀ t ∈ support A N, n < t → n+L < t) :
    2^L * energy A n n ≤ energy A N (n+L) := by
  have sub : points A n ⊆ points A N := fun i h => by
    obtain ⟨l,m⟩ := Schedule.in_points.mp h
    exact Schedule.in_points.mpr ⟨l.trans le,m⟩
  have ps : pairs A n ⊆ pairs A N := product_subset_product sub sub
  unfold energy
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ps (fun v _ _ => w_pos (n+L) (idx v)))
  apply sum_le_sum
  intro v hv
  by_cases g : n < idx v
  · have gg := miss _ (mem_image_of_mem idx (ps hv)) g
    unfold w
    rw [ite_eq_left g,ite_eq_left gg,pow_add,←mul_div_assoc,mul_comm (2^L:ℝ)]
  · simp [w,g,show ¬ n+L < idx v by omega]
end
end Mine247.H
#print axioms Mine247.H.floor_energy
#print axioms Mine247.H.extend
#print axioms Mine247.H.budget
