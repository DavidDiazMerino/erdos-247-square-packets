import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! A countable cover of algebraic dependence by local Lipschitz graphs.
The distinguished coordinate is always first. We allow a shorter tuple. -/
namespace Mine247.Graph
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℚ

theorem count (r : ℕ) : Countable (Poly r) := by
  let _ : Countable (Fin r →₀ ℕ) := Countable.of_equiv _ Finsupp.equivFunOnFinite.symm
  let f (p : Poly r) := p.support.image fun v => (v, p.coeff v)
  have inj : Function.Injective f := by
    intro p q eq
    apply MvPolynomial.ext
    intro v
    have mem (a : Poly r) (c : ℚ) : (v,c) ∈ f a ↔ a.coeff v ≠ 0 ∧ a.coeff v = c := by
      simp [f,mem_support_iff]
    by_cases h : p.coeff v = 0
    · by_contra ne
      have hh := (mem q (q.coeff v)).mpr ⟨fun e => ne (h.trans e.symm), rfl⟩
      rw [← eq,mem] at hh
      exact hh.1 h
    · have hh := (mem p (p.coeff v)).mpr ⟨h,rfl⟩
      rw [eq,mem] at hh
      exact hh.2.symm
  exact inj.countable

variable {r : ℕ}
def Box (x : Fin r → ℝ) (R : ℝ) := ∀ i, |x i| ≤ R
def Near (x y : Fin r → ℝ) (d : ℝ) := ∀ i, |x i-y i| ≤ d

theorem bounded (p : Poly r) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, Box x R → |aeval x p| ≤ C) ∧
      ∀ x y, Box x R → Box y R → ∀ d : ℝ, 0 ≤ d → Near x y d →
        |aeval x p - aeval y p| ≤ C*d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(algebraMap ℚ ℝ) a|,abs_nonneg _,fun x _ => by rw [aeval_C],?_⟩
    intro x y _ _ d hd _
    rw [aeval_C,aeval_C,sub_self,abs_zero]
    positivity
  | add p q hp hq =>
    obtain ⟨a,ha,pa,da⟩ := hp
    obtain ⟨b,hb,pb,db⟩ := hq
    refine ⟨a+b,by positivity,?_,?_⟩
    · intro x hx
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (pa x hx) (pb x hx))
    intro x y hx hy d hd e
    rw [map_add,map_add,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (da x y hx hy d hd e) (db x y hx hy d hd e))
  | mul_X p i hp =>
    obtain ⟨a,ha,pa,da⟩ := hp
    refine ⟨a*R+a,by positivity,?_,?_⟩
    · intro x hx
      rw [map_mul,aeval_X,abs_mul]
      exact (mul_le_mul (pa x hx) (hx i) (abs_nonneg _) ha).trans (le_add_of_nonneg_right ha)
    intro x y hx hy d hd e
    rw [map_mul,map_mul,aeval_X,aeval_X,
      show aeval x p*x i-aeval y p*y i =
        (aeval x p-aeval y p)*x i + aeval y p*(x i-y i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,mul_right_comm a R d]
    exact add_le_add (mul_le_mul (da x y hx hy d hd e) (hx i) (abs_nonneg _) (by positivity))
      (mul_le_mul (pa y hy) (e i) (abs_nonneg _) ha)

def slice (p : Poly (r+1)) (x : Fin (r+1) → ℝ) :=
  Polynomial.map (aeval (fun i : Fin r => x i.succ)).toRingHom (finSuccEquiv ℚ r p)

theorem slice_eval (p : Poly (r+1)) (x : Fin (r+1) → ℝ) (t : ℝ) :
    Polynomial.eval t (slice p x) = aeval (Fin.cons t (fun i : Fin r => x i.succ) :
       Fin (r+1) → ℝ) p := by
  unfold slice
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hp,map_mul,aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [finSuccEquiv_X_zero,finSuccEquiv_X_succ]

theorem slice_self (p : Poly (r+1)) (x : Fin (r+1) → ℝ) :
    Polynomial.eval (x 0) (slice p x) = aeval x p := by
  rw [slice_eval, ← Fin.tail_def,Fin.cons_self_tail]

def Trap (p : Poly (r+1)) (k : ℕ) (x : Fin (r+1) → ℝ) :=
  aeval x p = 0 ∧ ∀ y : Fin (r+1) → ℝ, aeval y p = 0 →
    Near y x (1/(k+1:ℝ)) → ∀ d : ℝ, 0 ≤ d →
    (∀ i : Fin r, |y i.succ - x i.succ| ≤ d) → |y 0 - x 0| ≤ (k+1:ℝ)*d

theorem simple (p : Poly (r+1)) (x : Fin (r+1) → ℝ) (zero : aeval x p = 0)
    (nz : Polynomial.eval (x 0) (slice p x).derivative ≠ 0) :
    ∃ k, Trap p k x := by
  let c := |Polynomial.eval (x 0) (slice p x).derivative|/2
  have hc : 0 < c := half_pos (abs_pos.mpr nz)
  have ev := (hasDerivAt_iff_tendsto_slope.mp ((slice p x).hasDerivAt (x 0))).abs.eventually
    (lt_mem_nhds (show c < _ from half_lt_self (abs_pos.mpr nz)))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  let R := (∑ i, |x i|) + 1
  have hr (i : Fin (r+1)) : |x i| + 1 ≤ R := by
    exact add_le_add_left (Finset.single_le_sum (f:=fun i => |x i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) _
  obtain ⟨C,hC,_,bound⟩ := bounded p R (by have := hr 0; linarith [abs_nonneg (x 0)])
  obtain ⟨k,hk⟩ := exists_nat_gt (max (C/c) (1/ε))
  obtain ⟨a,b⟩ := max_lt_iff.mp hk
  have ck : C ≤ (k+1:ℝ)*c := by linarith [(div_lt_iff₀ hc).mp a]
  have ek : 1/(k+1:ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [(div_lt_iff₀ hε).mp b]
  refine ⟨k,zero,?_⟩
  intro y hy near d hd rest
  by_cases eq : y 0 = x 0
  · rw [eq,sub_self,abs_zero]; positivity
  have low := he (y:=y 0) (by rw [Real.dist_eq];exact (near 0).trans_lt ek) eq
  change c < |slope (fun t => Polynomial.eval t (slice p x)) (x 0) (y 0)| at low
  rw [slope_def_field,slice_self,zero,sub_zero,abs_div,slice_eval] at low
  let z : Fin (r+1) → ℝ := Fin.cons (y 0) (fun i : Fin r => x i.succ)
  have by' : Box y R := by
    intro i
    have le : 1/(k+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    exact (abs_sub_abs_le_abs_sub (y i) (x i) |>.trans ((near i).trans le) |>
      sub_le_iff_le_add.mp).trans (by linarith [hr i])
  have bz : Box z R := by
    intro i
    refine Fin.cases (by simpa [z] using by' 0) (fun j => ?_) i
    simp only [z,Fin.cons_succ]
    linarith [hr j.succ]
  have close : Near z y d := by
    intro i
    refine Fin.cases (by simpa [z] using hd) (fun j => ?_) i
    simpa [z,abs_sub_comm] using rest j
  have up := bound z y bz by' d hd close
  rw [hy,sub_zero] at up
  apply le_of_mul_le_mul_left _ hc
  apply ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr eq))).mp low).le.trans
  exact up.trans ((mul_le_mul_of_nonneg_right ck hd).trans (by apply le_of_eq;ring))

theorem capture {x : Fin (r+1) → ℝ} (p : Poly (r+1))
    (nz : slice p x ≠ 0) (zero : aeval x p = 0) :
    ∃ (q : Poly (r+1)) (k : ℕ), Trap q k x := by
  let ok (n : ℕ) := ∃ q : Poly (r+1), slice q x ≠ 0 ∧ aeval x q = 0 ∧
    (slice q x).natDegree = n
  have ex : ∃ n, ok n := ⟨_,p,nz,zero,rfl⟩
  obtain ⟨q,hq,zq,dq⟩ := Nat.find_spec ex
  refine ⟨q,simple q x zq ?_⟩
  intro h
  have deg : (slice q x).natDegree ≠ 0 := by
    intro e
    have eq := Polynomial.eq_C_of_natDegree_eq_zero e
    have val := (slice_self q x).trans zq
    rw [eq,Polynomial.eval_C] at val
    apply hq
    rw [eq,val,map_zero]
  let q' := (finSuccEquiv ℚ r).symm (finSuccEquiv ℚ r q).derivative
  have der : slice q' x = (slice q x).derivative := by
    simp [q',slice,Polynomial.derivative_map]
  apply Nat.find_min ex (show (slice q x).derivative.natDegree < Nat.find ex by
    rw [← dq]; exact Polynomial.natDegree_derivative_lt deg)
  exact ⟨q',by rw [der];exact mt Polynomial.derivative_eq_zero.mp deg,
    by rw [← slice_self,der];exact h,by rw [der]⟩

theorem independent {ι : Type} (z : ι → ℝ)
    (avoid : ∀ (n : ℕ) (u : Fin (n+1) → ι), Function.Injective u →
      ∀ (p : Poly (n+1)) (k : ℕ), ¬ Trap p k (z ∘ u)) :
    AlgebraicIndependent ℚ z := by
  have all (n : ℕ) (u : Fin n → ι) (hu : Function.Injective u) :
      AlgebraicIndependent ℚ (z ∘ u) := by
    induction n with
    | zero =>
      rw [algebraicIndependent_iff]
      intro p hp
      rw [eq_C_of_isEmpty p,aeval_C] at hp
      rw [eq_C_of_isEmpty p, (algebraMap ℚ ℝ).injective (hp.trans (map_zero _).symm),map_zero]
    | succ n ih =>
      have ai := ih (u ∘ Fin.succ) (hu.comp (Fin.succ_injective n))
      rw [algebraicIndependent_iff_injective_aeval] at ai
      rw [algebraicIndependent_iff]
      intro p zero
      by_contra hp
      have nz : slice p (z ∘ u) ≠ 0 := by
        intro h
        have eq := Polynomial.map_injective (aeval (z ∘ (u ∘ Fin.succ))).toRingHom ai
          (h.trans (Polynomial.map_zero _).symm)
        exact hp ((finSuccEquiv ℚ n).injective (eq.trans (map_zero _).symm))
      obtain ⟨q,k,h⟩ := capture p nz zero
      exact avoid n u hu q k h
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨n,u,hu,q,rfl⟩ := exists_fin_rename p
  rw [aeval_rename] at hp
  rw [algebraicIndependent_iff.mp (all n u hu) q hp,map_zero]
end
end Mine247.Graph
#print axioms Mine247.Graph.independent
