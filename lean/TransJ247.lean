import LocalJ247
import Mathlib.RingTheory.Localization.Integral

namespace Mine247.J
open Finset Polynomial
open scoped Classical
noncomputable section

theorem leading {A : Set ℕ} (st : ∀ B : ℕ, ∃ n ≥ B, Stage A n)
    (d : ℕ) (c : ℕ → ℤ)
    (h : ∑ j ∈ range (d+1), (c j:ℝ) * D.val 2 A ^ j = 0) : c d = 0 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (cost c d)
  obtain ⟨n,lo,w⟩ := st (B+d+64)
  have hn : 64 ≤ n := by omega
  have dn : d ≤ n := by omega
  have room := enough hn dn (hB.trans_le (by exact_mod_cast (show B ≤ n by omega)))
  obtain ⟨clear,van,hit⟩ := success hn dn w
  have z := balance c h (thick hn) room clear
  rw [sum_range_succ,sum_eq_zero (fun j hj => by rw [van j (mem_range.mp hj)];simp),zero_add] at z
  exact (mul_eq_zero.mp z).resolve_right (by exact_mod_cast hit.ne')

theorem trans {A : Set ℕ} (st : ∀ B : ℕ, ∃ n ≥ B, Stage A n) :
    Transcendental ℚ (D.val 2 A) := by
  suffices hi : Transcendental ℤ (D.val 2 A) from
    fun h => hi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  apply transcendental_iff.mpr
  intro p hp
  by_contra ne
  rw [aeval_eq_sum_range] at hp
  simp only [zsmul_eq_mul] at hp
  have e := leading st p.natDegree p.coeff hp
  rw [coeff_natDegree] at e
  exact (leadingCoeff_ne_zero.mpr ne) e

theorem standard (A : Set ℕ) : (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i) = D.val 2 A := by
  apply tsum_congr
  intro i
  by_cases e : i ∈ A <;> simp [flag,e]

end
end Mine247.J
#print axioms Mine247.J.trans
