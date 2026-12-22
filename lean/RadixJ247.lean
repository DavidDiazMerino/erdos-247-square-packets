import BalanceJ247

/-! A hierarchy of moduli for the denser construction. -/
namespace Mine247.J
open Finset Filter
open scoped Classical
noncomputable section

def width (n : ℕ) := n^2
def expn (n : ℕ) := (6*n^n+1)*n
def works (n v : ℕ) := n^6 ≤ v ∧ v ≡ 1 [MOD n+1] ∧
  (n:ℝ)*(v:ℝ)^expn n * 2^width n < 2^v

theorem exists_v (n : ℕ) : ∃ v, works n v := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (expn n) (by norm_num : (1:ℝ) < 2)
  have g := t.const_mul ((n:ℝ)*2^width n)
  rw [mul_zero] at g
  obtain ⟨B,hB⟩ := eventually_atTop.mp (g.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let v := 1+(n+1)*(B+n^6)
  have large : B+n^6 ≤ v := (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_left _ _)
  refine ⟨v,by omega,?_,?_⟩
  · simp [v]
  · have u := hB v (by omega)
    rw [←mul_div_assoc,div_lt_one (by positivity)] at u
    linarith

def radius (n : ℕ) := Nat.find (exists_v n)
def level (n i : ℕ) := radius n ^ (n^i)
def roof (n : ℕ) := level n n
def finish (n : ℕ) := roof n ^ 6
def root (n : ℕ) := (roof n ^ 2 - 1)/(n+1)
def mark (n : ℕ) := root n ^ 2
def Far (s t H : ℕ) := s+H ≤ t ∨ t+H ≤ s

variable {n : ℕ}
theorem spec (n : ℕ) : works n (radius n) := Nat.find_spec (exists_v n)
theorem thick (h : 64 ≤ n) : width n < radius n :=
  (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 6)).trans_le (spec n).1

theorem giant (h : 64 ≤ n) : n+3 ≤ radius n := by
  have := thick h
  unfold width at this
  nlinarith

theorem level_large (h : 64 ≤ n) (i : ℕ) : radius n ≤ level n i :=
  Nat.le_self_pow (by have hn : n ≠ 0 := (by omega);exact pow_ne_zero i hn) _

theorem nested (h : 64 ≤ n) {i j : ℕ} (e : i ≤ j) :
    level n i ^ 2 ∣ level n j ^ 2 := by
  apply pow_dvd_pow_of_dvd
  exact Nat.pow_dvd_pow _ (Nat.pow_le_pow_right (by omega) e)

theorem roof_large (h : 64 ≤ n) : n+3 ≤ roof n := (giant h).trans (level_large h n)
theorem identity (h : 64 ≤ n) : (n+1)*root n + 1 = roof n ^ 2 := by
  have a : roof n ^ 2 ≡ 1 [MOD n+1] := by
    simpa [roof,level] using (((spec n).2.1.pow (n^n)).pow 2)
  have gr := roof_large h
  have one : 1 ≤ roof n ^ 2 := by nlinarith
  have dv := (Nat.modEq_iff_dvd' one).mp a.symm
  unfold root
  rw [Nat.mul_div_cancel' dv,Nat.sub_add_cancel one]

theorem root_big (h : 64 ≤ n) : roof n < root n := by
  have sz := roof_large h
  have eq := identity h
  by_contra! e
  nlinarith

theorem large (h : 64 ≤ n) : radius n < mark n :=
  ((level_large h n).trans_lt (root_big h)).trans_le (Nat.le_self_pow (by decide) _)

theorem max_cut (h : 64 ≤ n) : n*mark n+width n+radius n+2 ≤ finish n := by
  have sz := roof_large h
  have ge : radius n ≤ roof n := level_large h n
  have w := thick h
  have e : root n ≤ roof n^2 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (by rw [←identity h];exact Nat.le_succ _)
  have big : roof n ≤ roof n ^ 4 := Nat.le_self_pow (by decide) _
  have a : mark n ≤ roof n ^ 4 := by unfold mark;rw [show 4=2*2 by decide,pow_mul];exact Nat.pow_le_pow_left e _
  unfold finish
  have g : n+3 ≤ roof n ^ 2 := by nlinarith
  linarith [Nat.mul_le_mul_right (roof n^4) g,Nat.mul_le_mul_left n a]

theorem longer (h : 64 ≤ n) : radius n < finish n := by
  have := max_cut h;omega

end
end Mine247.J
#print axioms Mine247.J.identity
#print axioms Mine247.J.max_cut
