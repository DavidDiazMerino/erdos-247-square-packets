import DensityJ247

namespace Mine247.J
open Finset Filter
open scoped Classical
noncomputable section

theorem lower {A : Set ℕ} (h : Rich A) (e : ℕ) (he : 0 < e) :
    ∀ᶠ X in atTop, X^e ≤ X * (points A X).card^(2*e) := by
  filter_upwards [h (4*e),eventually_ge_atTop (2^(4*e))] with X hx h2
  obtain ⟨b,hb,le,grid⟩ := hx
  let a := (points A X).card
  have far : X < (b*(a+1))^2 := by
    by_contra! e'
    have g : (Icc 1 (a+1)).card ≤ a := by
      apply card_le_card_of_injOn (fun i => (b*i)^2)
      · intro i hi
        obtain ⟨ip,u⟩ := mem_Icc.mp hi
        have v := (Nat.pow_le_pow_left (Nat.mul_le_mul_left b u) 2).trans e'
        exact Schedule.in_points.mpr ⟨v,grid i ip v⟩
      intro i _ j _ eq
      dsimp at eq
      rcases lt_trichotomy i j with l|u|r
      · exact ((Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left l hb) (by decide : 2 ≠ 0)).ne eq).elim
      · exact u
      · exact ((Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left r hb) (by decide : 2 ≠ 0)).ne eq.symm).elim
    rw [Nat.card_Icc] at g
    omega
  have ap : 0 < a := by
    by_contra! bad
    rw [show a = 0 by omega, zero_add,mul_one] at far
    exact far.not_ge ((Nat.pow_le_pow_right hb (by omega : 2 ≤ 4*e)).trans le)
  have f : (2*b)^(2*e) ≤ X := by
    have q := Nat.mul_le_mul h2 le
    rw [←mul_pow,show 4*e = 2*e*2 by omega,pow_mul,←pow_two] at q
    exact le_of_not_gt (fun z => (Nat.pow_lt_pow_left z (by decide : 2 ≠ 0)).not_ge q)
  have u := far.le.trans (Nat.pow_le_pow_left
    (show b*(a+1) ≤ 2*b*a by nlinarith) 2)
  have p := Nat.pow_le_pow_left u e
  rw [←pow_mul,mul_pow] at p
  exact p.trans (Nat.mul_le_mul_right _ f)

theorem rich_code (F : ℕ → Set ℕ) : Rich (coded F) := by
  intro D
  filter_upwards [rich D] with X hx
  obtain ⟨b,hb,le,g⟩ := hx
  exact ⟨b,hb,le,fun i ip lt => Or.inl (g i ip lt)⟩

end
end Mine247.J
#print axioms Mine247.J.lower
