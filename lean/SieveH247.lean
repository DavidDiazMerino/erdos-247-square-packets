import Mathlib.NumberTheory.SumTwoSquares
import BoundH247

/-! An elementary lower-density argument for sums of two squares. -/
namespace Mine247.H.Sieve
open Finset
open scoped Classical
noncomputable section

def bad (p : ℕ) := p.Prime ∧ p % 4 = 3
def allowed (P : Finset ℕ) := ∀ p ∈ P, bad p
def good (n : ℕ) := ∃ x y : ℕ, n = x^2+y^2
def sums (N : ℕ) := (Icc 1 N).filter good
def weight (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ)/p
def dense (D M : ℕ) := ∀ N ≥ M, N ≤ D*(sums N).card

variable {m n p q K D M N : ℕ} {P : Finset ℕ}

theorem mem_sums : n ∈ sums N ↔ 0 < n ∧ n ≤ N ∧ good n := by
  simp only [sums,mem_filter,mem_Icc]; tauto

theorem parity (hp : bad p) (hm : 0 < m) (g : good m) : Even (multiplicity p m) := by
  by_cases h : p ∣ m
  · rw [←Nat.padicValNat_def]
    exact Nat.eq_sq_add_sq_iff.mp g p (Nat.mem_primeFactors.mpr ⟨hp.1,h,hm.ne'⟩) hp.2
  rw [multiplicity_eq_zero_of_not_dvd h]
  exact Even.zero

theorem different (hp : bad p) (hq : bad q) (ne : p ≠ q)
    (hm : 0 < m) (hn : 0 < n) (gm : good m) (gn : good n) : p*m ≠ q*n := by
  intro e
  let _ : Fact p.Prime := ⟨hp.1⟩
  have eq := congrArg (multiplicity p) e
  have nd : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp ne
  rw [Nat.multiplicity_mul hp.1.ne_zero hm.ne',Nat.multiplicity_mul hq.1.ne_zero hn.ne',
    Nat.multiplicity_self hp.1.one_lt,multiplicity_eq_zero_of_not_dvd nd] at eq
  obtain ⟨a,ha⟩ := parity hp hm gm
  obtain ⟨b,hb⟩ := parity hp hn gn
  omega

theorem packing (hP : allowed P) (N : ℕ) :
    ∑ p ∈ P, (sums (N/p)).card ≤ N := by
  let S (p : ℕ) := (sums (N/p)).image (fun n => p*n)
  have size (p) (h : p ∈ P) : (S p).card = (sums (N/p)).card := by
    exact card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left (hP p h).1.pos e)
  have dis : (P : Set ℕ).PairwiseDisjoint S := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,eq⟩ := mem_image.mp g
    obtain ⟨pu,_,gu⟩ := mem_sums.mp hu
    obtain ⟨pv,_,gv⟩ := mem_sums.mp hv
    exact different (hP p hp) (hP q hq) ne pu pv gu gv eq.symm
  have sub : P.biUnion S ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨pos,le,_⟩ := mem_sums.mp hn
    exact mem_Icc.mpr ⟨Nat.mul_pos (hP p hp).1.pos pos,
      (Nat.mul_le_mul_left p le).trans (Nat.mul_div_le N p)⟩
  have bound := card_le_card sub
  rw [card_biUnion dis,Nat.card_Icc,sum_congr rfl size] at bound
  simpa using bound

theorem bounded (hd : dense D M) (hP : allowed P) : weight P ≤ D := by
  let N := (M+1) * ∏ p ∈ P, p
  have pos : 0 < N := Nat.mul_pos (Nat.succ_pos _) (prod_pos (fun p h => (hP p h).1.pos))
  have e (p) (hp : p ∈ P) : (N:ℝ)*(1/(p:ℝ)) ≤ D*((sums (N/p)).card:ℝ) := by
    have mul : (M+1)*p ∣ N := Nat.mul_dvd_mul_left _ (dvd_prod_of_mem id hp)
    have ge := Nat.le_of_dvd pos mul
    have h := hd (N/p) ((Nat.le_div_iff_mul_le (hP p hp).1.pos).mpr (by nlinarith))
    have pe : p ∣ N := (dvd_mul_left _ _).trans mul
    have pp : (0:ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    rw [←mul_div_assoc,mul_one,div_le_iff₀ pp]
    exact_mod_cast (show N ≤ D*(sums (N/p)).card*p from
      (Nat.div_mul_cancel pe).symm.le.trans (Nat.mul_le_mul_right p h))
  have a := sum_le_sum e
  rw [←mul_sum,←mul_sum] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  have lim : (∑ p ∈ P, ((sums (N/p)).card:ℝ)) ≤ N := by exact_mod_cast packing hP N
  exact a.trans ((mul_le_mul_of_nonneg_left lim (by positivity)).trans (mul_comm _ _).le)

theorem shift_bad {x : ℕ} (h : x % 4 = 3) : ∃ p, bad p ∧ p ∣ x ∧ ¬ Even (multiplicity p x) := by
  have no : ¬ good x := by
    rintro ⟨a,b,rfl⟩
    rw [Nat.add_mod,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod b] at h
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha with e|e|e|e <;> rcases hb with f|f|f|f <;> rw [e,f] at h <;> norm_num at h
  unfold good at no
  rw [Nat.eq_sq_add_sq_iff] at no
  push Not at no
  obtain ⟨p,hp,h3,o⟩ := no
  rw [Nat.padicValNat_def] at o
  exact ⟨p,⟨Nat.prime_of_mem_primeFactors hp,h3⟩,Nat.dvd_of_mem_primeFactors hp,Nat.not_even_iff_odd.mpr o⟩

theorem preserve {x : ℕ} (hp : bad p) (hn : 0 < n) (hx : p^K ∣ x) (no : ¬ p^K ∣ n) :
    multiplicity p (4*n+x) = multiplicity p n := by
  let _ : Fact p.Prime := ⟨hp.1⟩
  have nd : ¬ p ∣ 4 := by
    intro h
    have h2 := hp.1.dvd_of_dvd_pow (n:=2) (m:=2) h
    have := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp h2
    have := hp.2;omega
  have ev : multiplicity p (4*n) = multiplicity p n := by
    rw [Nat.multiplicity_mul (by decide : 4 ≠ 0) hn.ne',multiplicity_eq_zero_of_not_dvd nd,zero_add]
  have lt : multiplicity p n < K := lt_of_not_ge (mt (multiplicity_dvd_iff_le hn.ne').mpr no)
  have eq (j : ℕ) (hj : j ≤ K) : j ≤ multiplicity p (4*n+x) ↔ j ≤ multiplicity p n := by
    rw [← ev,←multiplicity_dvd_iff_le (by positivity),←multiplicity_dvd_iff_le (by positivity)]
    exact Nat.dvd_add_left ((pow_dvd_pow p hj).trans hx)
  have ge := (eq _ lt.le).mpr le_rfl
  have le := mt (eq _ lt).mp (Nat.not_succ_le_self (multiplicity p n))
  omega

end
end Mine247.H.Sieve
#print axioms Mine247.H.Sieve.bounded
#print axioms Mine247.H.Sieve.preserve
