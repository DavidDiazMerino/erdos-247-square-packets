import MainH247

/-! Free packets of arbitrary bits after 4^j. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def outside (j : ℕ) := Ioc (4^j) (4^j+j)
def slots := {i : ℕ | ∃ j, i ∈ outside j}
def packed (F : ℕ → Set ℕ) :=
  {i : ℕ | i ≠ 0 ∧ (Sq i ∨ ∃ j, i ∈ outside j ∧ i-4^j ∈ F j)}

theorem small_slots {n J : ℕ} (h : n < 4^(J+1)) : (points slots n).card ≤ (J+1)^2 := by
  have sub : points slots n ⊆ (range (J+1)).biUnion outside := by
    intro i hi
    obtain ⟨le,j,hj⟩ := Schedule.in_points.mp hi
    have lt : j < J+1 := by
      by_contra! e
      have g := Nat.pow_le_pow_right (by decide : 0 < 4) e
      have := (mem_Ioc.mp hj).1
      omega
    exact mem_biUnion.mpr ⟨j,mem_range.mpr lt,hj⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_card_nsmul (range (J+1)) (fun j => (outside j).card) (J+1) ?_).trans
  · simp [pow_two]
  intro j hj
  unfold outside
  rw [Nat.card_Ioc]
  have := mem_range.mp hj
  omega

theorem exp_bound (j : ℕ) (h : 12 ≤ j) : (j+1)^3 ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2 j]
    have mid : 4*(j+1+1) ≤ 5*(j+1) := by omega
    have a := Nat.pow_le_pow_left mid 3
    rw [mul_pow,mul_pow] at a
    norm_num only [show (4:ℕ)^3=64 by decide,show (5:ℕ)^3=125 by decide] at a
    omega

theorem tiny : negligible slots := by
  intro d
  filter_upwards [eventually_ge_atTop (4^(d+12))] with n hn
  have ex : ∃ J : ℕ, n < 4^(J+1) :=
    ⟨n,(Nat.lt_two_pow_self (n:=n)).trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) n).trans
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ n)))⟩
  let J := Nat.find ex
  have top : n < 4^(J+1) := Nat.find_spec ex
  have ge : d+12 ≤ J := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (show J+1 ≤ d+12 by omega)
    omega
  have lo : 4^J ≤ n := by
    have pre : J-1 < Nat.find ex := by unfold J at *;omega
    have v := le_of_not_gt (Nat.find_min ex pre)
    rw [show J-1+1=J by omega] at v
    exact v
  have l : 2^J ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [←mul_pow];exact lo)
  exact (Nat.mul_le_mul (show d ≤ J+1 by omega) (small_slots top)).trans
    ((show (J+1)*(J+1)^2 = (J+1)^3 by ring).le.trans ((exp_bound J (by omega)).trans l))

theorem window {i j : ℕ} (h : i ∈ outside j) :
    ¬ Sq i ∧ i < 4^(j+1) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have sm : j < 2^j := Nat.lt_two_pow_self
  have small := sm.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j)
  constructor
  · rintro ⟨n,rfl⟩
    have e : (2^j)^2 = (4:ℕ)^j := by rw [pow_two,←mul_pow];rfl
    have lt : 2^j < n := by
      by_contra! h
      exact (not_le_of_gt lo) ((Nat.pow_le_pow_left h 2).trans e.le)
    have b := Nat.pow_le_pow_left (show 2^j+1 ≤ n from lt) 2
    rw [add_sq,e] at b
    omega
  · rw [pow_succ 4 j];omega

theorem digits (F : ℕ → Set ℕ) {r j : ℕ} (lo : 0 < r) (hi : r ≤ j) :
    4^j+r ∈ packed F ↔ r ∈ F j := by
  have m : 4^j+r ∈ outside j := mem_Ioc.mpr ⟨by omega,by omega⟩
  have e : 4^j+r-4^j = r := by omega
  refine ⟨fun h => ?_,fun h => ⟨by positivity,Or.inr ⟨j,m,by rw [e];exact h⟩⟩⟩
  obtain ⟨l,h,g⟩ := h.2.resolve_left (window m).1
  have same : j = l := by
    rcases lt_trichotomy j l with lt|eq|lt
    · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 4) lt).trans
        (mem_Ioc.mp h).1.le) (window m).2).elim
    · exact eq
    · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 4) lt).trans
        (mem_Ioc.mp m).1.le) (window h).2).elim
  rw [←same,e] at g
  exact g

theorem few_packed (F : ℕ → Set ℕ) : negligible (errors (packed F)) := by
  intro d
  filter_upwards [tiny d] with n hn
  apply le_trans _ hn
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨le,⟨_,sq⟩,ns⟩ := Schedule.in_points.mp hi
  obtain ⟨j,h,_⟩ := sq.resolve_left ns
  exact Schedule.in_points.mpr ⟨le,j,h⟩

theorem packets (F : ℕ → Set ℕ) : Excludes (binary (packed F)) := by
  apply main
  · apply Set.infinite_of_forall_exists_gt
    intro n
    exact ⟨(n+1)^2,⟨by positivity,Or.inl ⟨n+1,rfl⟩⟩,by nlinarith⟩
  · exact fun h => h.1 rfl
  · exact few_packed F
end
end Mine247.H
#print axioms Mine247.H.tiny
#print axioms Mine247.H.packets
#print axioms Mine247.H.digits
