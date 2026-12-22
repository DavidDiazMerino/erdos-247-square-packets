import CubicI247

namespace Mine247.I
open Finset
open scoped Classical
noncomputable section

def marker (n : ℕ) := 64*n^2*9^n
def finish (n : ℕ) := cut (3*marker n) (16*n)
def allowed (n x : ℕ) := OK (64*n^2) ((64*n^2)^2) (16*n) (marker n) x

theorem pow_low (n : ℕ) (h : 16 ≤ n) : 256*n^2 ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ 2];nlinarith

theorem end_le (n : ℕ) (h : 16 ≤ n) : finish n + 1 ≤ 2^(5*n) := by
  have one : 1 ≤ 9^n := Nat.one_le_pow n _ (by decide)
  have g : 16*n+3 ≤ 64*n^2*9^n :=
    (show 16*n+3 ≤ 64*n^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ one)
  unfold finish cut marker
  calc
    _ ≤ (256*n^2)*9^n := by linarith
    _ ≤ 2^n * 16^n := Nat.mul_le_mul (pow_low n h) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←mul_pow,pow_mul];rfl

theorem enough (n : ℕ) (h : 16 ≤ n) (C : ℝ) (c : C < n) :
    C * ((finish n:ℝ)+1)^3 < 2^(16*n) := by
  have lg : C < (2:ℝ)^n := c.trans (by exact_mod_cast Nat.lt_two_pow_self (n:=n))
  have sz : (finish n:ℝ)+1 ≤ 2^(5*n) := by exact_mod_cast end_le n h
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right lg (by positivity : 0 < ((finish n:ℝ)+1)^3))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sz 3) (by positivity : 0 ≤ (2:ℝ)^n)).trans
  rw [←pow_mul,←pow_add,show n+5*n*3=16*n by omega]

theorem marker_res (n : ℕ) : marker n ≡ 64*n^2 [MOD 4*(64*n^2)] := by
  have h : 9 ≡ 1 [MOD 4] := by decide
  rw [mul_comm 4 (64*n^2)]
  simpa [marker] using (h.pow n).mul_left' (64*n^2)

theorem marker_size (n : ℕ) (h : 16 ≤ n) : 3*(64*n^2)^2+16*n ≤ marker n := by
  have le : 256*n^2 ≤ 9^n := (pow_low n h).trans (Nat.pow_le_pow_left (by decide) n)
  unfold marker
  have e : n ≤ n^4 := Nat.le_self_pow (by decide) _
  linarith [Nat.mul_le_mul_left (64*n^2) le]

theorem marker_ok (n : ℕ) (h : 16 ≤ n) : allowed n (marker n) := by
  have := marker_size n h
  exact Or.inr ⟨by omega,marker_res _⟩

theorem early (n x : ℕ) (h : 16 ≤ n) (hx : x ≤ n) : allowed n x := by
  have ll : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have e := Nat.mod_eq_of_lt (by omega : x < 4*(64*n^2))
  exact Or.inl ⟨by nlinarith,Or.inl (by omega)⟩

theorem scale_windows {A : Set ℕ} (h : ∀ B : ℕ, ∃ n ≥ B, marker n ∈ A ∧
    ∀ x ∈ A, x ≤ finish n → allowed n x) : Windows A := by
  intro C
  obtain ⟨B,hB⟩ := exists_nat_gt C
  obtain ⟨n,hn,mem,all⟩ := h (B+16)
  have lo : 16 ≤ n := by omega
  have := marker_size n lo
  have ll : n ≤ n^2 := Nat.le_self_pow (by decide) _
  exact ⟨64*n^2,(64*n^2)^2,16*n,marker n,
    ⟨by omega,by omega,marker_res _,by omega,mem,all⟩,
    enough n lo C (hB.trans_le (by exact_mod_cast (show B ≤ n by omega)))⟩

end
end Mine247.I
#print axioms Mine247.I.scale_windows
