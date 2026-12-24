module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators
namespace Dot931SY

/-- Product of the K consecutive integers immediately after n. -/
def block (n K : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 K, (n+i)
/-- Product of distinct prime divisors, using Mathlib primeFactors. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p
def cross (D K L : ℕ) : ℕ := ∏ d ∈ Finset.Icc (D-K+1) (D+L-1), d

theorem partition_weight (K : ℕ) (hK : 3 ≤ K) :
  ∃ u v : ℕ, 2*u+3*v=K ∧ 2*(K-1) ≤ 3*(u+2*v) := by
  let a := K/3
  by_cases h0 : K%3=0
  · exact ⟨0,a,by dsimp [a]; omega,by dsimp [a]; omega⟩
  · by_cases h1 : K%3=1
    · exact ⟨2,a-1,by dsimp [a]; omega,by dsimp [a]; omega⟩
    · exact ⟨1,a,by dsimp [a]; omega,by dsimp [a]; omega⟩

theorem cross_nonzero (D K L : ℕ) : cross D K L ≠ 0 := by
  unfold cross
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  have h := (Finset.mem_Icc.mp hd).1
  omega

theorem radical_cross_dvd (n D K L : ℕ) (hK : K ≤ D)
    (hs : (block n K).primeFactors = (block (n+D) L).primeFactors) :
    rad (block n K) ∣ cross D K L := by
  unfold rad
  apply (Nat.prod_primeFactors_dvd_iff (cross_nonzero D K L)).mpr
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hp2 : p ∈ (block (n+D) L).primeFactors := by rwa [← hs]
  have hf := (Nat.mem_primeFactors.mp hp).2.1
  have hg := (Nat.mem_primeFactors.mp hp2).2.1
  unfold block at hf hg
  obtain ⟨i,hi,di⟩ := ((hprime.prime.dvd_finsetProd_iff (fun i : ℕ => n+i)).mp hf)
  obtain ⟨j,hj,dj⟩ := ((hprime.prime.dvd_finsetProd_iff (fun j : ℕ => n+D+j)).mp hg)
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have pd : p ∣ D+j-i := by
    have h := Nat.dvd_sub dj di
    rwa [show (n+D+j)-(n+i)=D+j-i by omega] at h
  have md : D+j-i ∈ Finset.Icc (D-K+1) (D+L-1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Nat.mem_primeFactors.mpr ⟨hprime,pd.trans (Finset.dvd_prod_of_mem id md),cross_nonzero D K L⟩

theorem multiples_card_le (n K p : ℕ) :
    ((Finset.Icc 1 K).filter (fun i => p ∣ n+i)).card ≤ (K-1)/p+1 := by
  let S := (Finset.Icc 1 K).filter (fun i => p ∣ n+i)
  by_cases he : S.Nonempty
  · let a := S.min' he
    have ha : a ∈ S := S.min'_mem he
    have hapos := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have had := (Finset.mem_filter.mp ha).2
    have hc := Finset.card_le_card_of_injOn
      (s := S) (t := Finset.range ((K-1)/p+1)) (fun i => (i-a)/p) (by
        intro i hi
        have h : i ∈ S := hi
        have hik := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
        change (i-a)/p ∈ Finset.range _
        rw [Finset.mem_range]
        have hd : (i-a)/p ≤ (K-1)/p := Nat.div_le_div_right (by omega)
        omega) (by
        intro i hi j hj eq
        have hI : i ∈ S := hi
        have hJ : j ∈ S := hj
        have il := S.min'_le i hI
        have jl := S.min'_le j hJ
        have ip : p ∣ i-a := by
          have h := Nat.dvd_sub (Finset.mem_filter.mp hI).2 had
          rwa [show (n+i)-(n+a)=i-a by omega] at h
        have jp : p ∣ j-a := by
          have h := Nat.dvd_sub (Finset.mem_filter.mp hJ).2 had
          rwa [show (n+j)-(n+a)=j-a by omega] at h
        have eq' := congrArg (fun x : ℕ => x*p) eq
        rw [Nat.div_mul_cancel ip, Nat.div_mul_cancel jp] at eq'
        omega)
    simpa [S] using hc
  · have z : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change S.card ≤ _
    simp [z]

theorem block_ne_zero (n K : ℕ) : block n K ≠ 0 := by
  unfold block
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have := (Finset.mem_Icc.mp hi).1
  omega

theorem rad_ne_zero (x : ℕ) : rad x ≠ 0 := by
  unfold rad
  exact (Nat.squarefree_prod_primeFactors x).ne_zero

theorem rad_factorization (x p : ℕ) (hx : x ≠ 0) (hp : p.Prime) :
    (rad x).factorization p = if p ∣ x then 1 else 0 := by
  by_cases h : p ∣ x
  · rw [if_pos h]
    apply Nat.factorization_eq_one_of_squarefree (Nat.squarefree_prod_primeFactors x) hp
    have j : p ∈ (rad x).primeFactors := by
      unfold rad
      rw [Nat.primeFactors_prod_primeFactors]
      exact Nat.mem_primeFactors.mpr ⟨hp,h,hx⟩
    exact (Nat.mem_primeFactors.mp j).2.1
  · rw [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hr
    exact h (hr.trans (Nat.prod_primeFactors_dvd x))

theorem factorial_div_lower (x p : ℕ) (hp : p.Prime) :
    x/p ≤ x.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p x < Nat.log p x+2 by omega)]
  have hv : 1 ∈ Finset.Ico 1 (Nat.log p x+2) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have h := Finset.single_le_sum (f := fun i : ℕ => x / p^i)
    (fun i hi => Nat.zero_le _) hv
  simpa using h

def radicalProduct (n K : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 K, rad (n+i)

theorem radical_budget_dvd (n K : ℕ) :
    radicalProduct n K ∣ rad (block n K) * (K-1).factorial := by
  have hz : radicalProduct n K ≠ 0 := by
    unfold radicalProduct
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => rad_ne_zero _)
  have hz2 : rad (block n K) * (K-1).factorial ≠ 0 :=
    Nat.mul_ne_zero (rad_ne_zero _) (Nat.factorial_ne_zero _)
  apply (Nat.factorization_prime_le_iff_dvd hz hz2).mp
  intro p hp
  unfold radicalProduct
  rw [Nat.factorization_mul (rad_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,
    Nat.factorization_prod_apply (fun i hi => rad_ne_zero _),
    rad_factorization _ p (block_ne_zero n K) hp]
  have eq : (∑ i ∈ Finset.Icc 1 K, (rad (n+i)).factorization p) =
      ((Finset.Icc 1 K).filter (fun i => p ∣ n+i)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    exact rad_factorization _ p (by have := (Finset.mem_Icc.mp hi).1; omega) hp
  rw [eq]
  by_cases h : p ∣ block n K
  · rw [if_pos h]
    have a := multiples_card_le n K p
    have b := factorial_div_lower (K-1) p hp
    omega
  · rw [if_neg h]
    have empty : (Finset.Icc 1 K).filter (fun i => p ∣ n+i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi',hd⟩ := Finset.mem_filter.mp hi
      apply h
      unfold block
      exact hd.trans (Finset.dvd_prod_of_mem (fun i : ℕ => n+i) hi')
    simp [empty]

theorem factorial_drop_one (x D : ℕ) (hx : 1 ≤ x) (hD : x ≤ D) :
    x.factorial ≤ D^(x-1) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : x=0
    · subst x; simp
    · have hi := ih (by omega) (by omega)
      rw [Nat.factorial_succ]
      calc
        (x+1)*x.factorial ≤ D*D^(x-1) := Nat.mul_le_mul (by omega) hi
        _ = D^(x+1-1) := by
          rw [show x+1-1=x-1+1 by omega, pow_succ, Nat.mul_comm]

theorem cross_le (D K L : ℕ) (hK : K≤D) (hL : L≤D) (hDp : 0<D) :
    cross D K L ≤ (2*D)^(K+L-1) := by
  unfold cross
  calc
    (∏ d ∈ Finset.Icc (D-K+1) (D+L-1), d) ≤
        (2*D)^((Finset.Icc (D-K+1) (D+L-1)).card) :=
      Finset.prod_le_pow_card _ _ _ (fun d hd => by have := (Finset.mem_Icc.mp hd).2; omega)
    _ ≤ (2*D)^(K+L-1) := by
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.card_Icc]
      omega

theorem uniform_radical_budget (n D K L : ℕ)
    (h3 : 3≤L) (hl : L≤K) (hk : K≤D)
    (hs : (block n K).primeFactors = (block (n+D) L).primeFactors) :
    radicalProduct n K ≤ (2*D)^(3*K-3) := by
  have hD : 0<D := by omega
  have hd : radicalProduct n K ∣ cross D K L * (K-1).factorial :=
    (radical_budget_dvd n K).trans (Nat.mul_dvd_mul_right (radical_cross_dvd n D K L hk hs) (K-1).factorial)
  have fact : (K-1).factorial ≤ (2*D)^(K-2) := by
    have a := factorial_drop_one (K-1) D (by omega) (by omega)
    have b : K-1-1=K-2 := by omega
    rw [b] at a
    exact a.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    radicalProduct n K ≤ cross D K L * (K-1).factorial :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mul_ne_zero (cross_nonzero D K L) (Nat.factorial_ne_zero _))) hd
    _ ≤ (2*D)^(K+L-1) * (2*D)^(K-2) := Nat.mul_le_mul (cross_le _ _ _ hk (by omega) hD) fact
    _ = (2*D)^((K+L-1)+(K-2)) := by rw [pow_add]
    _ ≤ (2*D)^(3*K-3) := Nat.pow_le_pow_right (by omega) (by omega)

theorem rad_mul_dvd (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    rad (a*b) ∣ rad a * rad b := by
  change (∏ p ∈ (a*b).primeFactors, p) ∣ rad a * rad b
  apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_ne_zero (rad_ne_zero _) (rad_ne_zero _))).mpr
  rw [Nat.primeFactors_mul ha hb, Nat.primeFactors_mul (rad_ne_zero _) (rad_ne_zero _)]
  unfold rad
  rw [Nat.primeFactors_prod_primeFactors, Nat.primeFactors_prod_primeFactors]

theorem rad_mul_le (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    rad (a*b) ≤ rad a * rad b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mul_ne_zero (rad_ne_zero _) (rad_ne_zero _)))
    (rad_mul_dvd a b ha hb)

theorem rad_pow (x k : ℕ) (hk : k≠0) : rad (x^k)=rad x := by
  unfold rad
  rw [Nat.primeFactors_pow x hk]

theorem radicalProduct_zero (n : ℕ) : radicalProduct n 0=1 := by
  simp [radicalProduct]

theorem radicalProduct_succ (n k : ℕ) :
    radicalProduct n (k+1)=radicalProduct n k * rad (n+k+1) := by
  unfold radicalProduct
  rw [Finset.prod_Icc_succ_top (show 1≤k+1 by omega)]
  congr 1

theorem rad_pos (x : ℕ) : 0 < rad x := by
  unfold rad
  exact Finset.prod_pos (fun p hp => ((Nat.mem_primeFactors.mp hp).1).pos)

theorem pair_lower (n q B : ℕ)
    (h : ∀ i < q, B ≤ rad (n+2*i+1)*rad (n+2*i+2)) :
    B^q ≤ radicalProduct n (2*q) := by
  induction q with
  | zero => simp [radicalProduct_zero]
  | succ q ih =>
    have lo := ih (fun i hi => h i (by omega))
    have last := h q (by omega)
    calc
      B^(q+1) = B^q * B := by rw [pow_succ]
      _ ≤ radicalProduct n (2*q)*(rad (n+2*q+1)*rad (n+2*q+2)) := Nat.mul_le_mul lo last
      _ = radicalProduct n (2*(q+1)) := by
        rw [show 2*(q+1)=(2*q+1)+1 by omega, radicalProduct_succ, radicalProduct_succ]
        simp only [Nat.add_assoc]
        ring

/-- Some adjacent pair has bounded radical, uniformly in BOTH lengths. -/
theorem exists_small_pair (n D K L : ℕ) (h3 : 3≤L) (hl : L≤K) (hk : K≤D)
    (hs : (block n K).primeFactors = (block (n+D) L).primeFactors) :
    ∃ i < K/2, rad (n+2*i+1)*rad (n+2*i+2) ≤ (2*D)^6 := by
  let q := K/2
  let B := (2*D)^6
  by_contra hn
  push_neg at hn
  have lo : (B+1)^q ≤ radicalProduct n (2*q) :=
    pair_lower n q (B+1) (fun i hi => by have := hn i hi; exact this)
  have mid : radicalProduct n (2*q) ≤ radicalProduct n K := by
    have hkq : K=2*q ∨ K=2*q+1 := by dsimp [q]; omega
    rcases hkq with e|e
    · rw [e]
    · rw [e, radicalProduct_succ]
      exact Nat.le_mul_of_pos_right _ (rad_pos _)
  have up := uniform_radical_budget n D K L h3 hl hk hs
  have final : radicalProduct n K ≤ B^q := by
    calc
      _ ≤ (2*D)^(3*K-3) := up
      _ ≤ (2*D)^(6*q) := Nat.pow_le_pow_right (by omega) (by dsimp [q]; omega)
      _ = B^q := by simp [B,pow_mul]
  have contra : (B+1)^q ≤ B^q := lo.trans (mid.trans final)
  exact (not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by dsimp [q]; omega))) contra

/-- Specialized Stewart–Yu Theorem 2 (2001), p.171 corollary, after
raising its bound on log(x+1) to power 24 at epsilon=1/24.
This is an externally proven result, not an axiom or a theorem of this file. -/
def SY24 (C : ℝ) : Prop :=
  ∀ x : ℕ, 0<x → (Real.log ((x:ℝ)+1))^24 ≤ C*((rad x*rad (x+1):ℕ):ℝ)

/-- Uniform log bound without the abc conjecture, given the specialized
Stewart–Yu estimate above. -/
theorem uniform_log_bound (C : ℝ) (hC : 0<C) (hSY : SY24 C)
    (n D K L : ℕ) (h3 : 3≤L) (hl : L≤K) (hk : K≤D)
    (hs : (block n K).primeFactors = (block (n+D) L).primeFactors) :
    (Real.log ((n:ℝ)+1))^24 ≤ C*(2*(D:ℝ))^6 := by
  obtain ⟨i,hi,hpair⟩ := exists_small_pair n D K L h3 hl hk hs
  have sy := hSY (n+2*i+1) (by omega)
  have lnn : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hle : (n:ℝ)+1 ≤ ((n+2*i+1:ℕ):ℝ)+1 := by exact_mod_cast (show n+1 ≤ n+2*i+1+1 by omega)
  have logle := Real.log_le_log (by positivity : 0 < (n:ℝ)+1) hle
  have hpow := pow_le_pow_left₀ lnn logle 24
  have hp : ((rad (n+2*i+1)*rad (n+2*i+2):ℕ):ℝ) ≤ (2*(D:ℝ))^6 := by exact_mod_cast hpair
  exact (hpow.trans (by simpa [Nat.add_assoc] using sy)).trans (mul_le_mul_of_nonneg_left hp hC.le)

/-- With a Cramer-type gap estimate, the logarithmic height is bounded
by an absolute constant independent of the lengths, without classical abc. -/
theorem log_gap_bound (C A : ℝ) (hC : 0<C) (hA : 0<A) (hSY : SY24 C)
    (n D K L : ℕ) (h3 : 3≤L) (hl : L≤K) (hk : K≤D)
    (hs : (block n K).primeFactors = (block (n+D) L).primeFactors)
    (gap : (D:ℝ) ≤ A*(Real.log ((n:ℝ)+1))^2) :
    (Real.log ((n:ℝ)+1))^12 ≤ C*(2*A)^6 := by
  let t := Real.log ((n:ℝ)+1)
  have ht : 0≤t := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h := uniform_log_bound C hC hSY n D K L h3 hl hk hs
  change t^24 ≤ C*(2*(D:ℝ))^6 at h
  have g : 2*(D:ℝ) ≤ (2*A)*t^2 := by change (D:ℝ) ≤ A*t^2 at gap; nlinarith
  have p := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*(D:ℝ)) g 6
  have b : t^24 ≤ C*(2*A)^6*t^12 := by
    calc
      _ ≤ C*(2*(D:ℝ))^6 := h
      _ ≤ C*((2*A)*t^2)^6 := mul_le_mul_of_nonneg_left p hC.le
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  change t^12 ≤ C*(2*A)^6
  by_cases hz : t=0
  · have hnon : 0 ≤ C*(2*A)^6 := by positivity
    simpa [hz] using hnon
  · have tp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
    have ep : 0<t^12 := by positivity
    have e : t^12*t^12 ≤ (C*(2*A)^6)*t^12 := by simpa [← pow_add] using b
    exact le_of_mul_le_mul_right e ep
#print axioms exists_small_pair
#print axioms uniform_log_bound
#print axioms log_gap_bound

/-- An explicit finite box for all equal-support blocks satisfying the
hypothesized logarithmic gap bound, with no abc conjecture assumption. -/
theorem finite_box (C A : ℝ) (hC : 0<C) (hA : 0<A) (hSY : SY24 C) :
    ∃ B : ℕ, ∀ n D K L : ℕ, 3≤L → L≤K → K≤D →
      (block n K).primeFactors = (block (n+D) L).primeFactors →
      (D:ℝ) ≤ A*(Real.log ((n:ℝ)+1))^2 →
      n≤B ∧ D≤B ∧ K≤B ∧ L≤B := by
  let U := C*(2*A)^6
  let M := max 1 U
  let B := ⌈max (Real.exp M) (A*M^2)⌉₊
  refine ⟨B, ?_⟩
  intro n D K L h3 hl hk hs gap
  let t := Real.log ((n:ℝ)+1)
  have hpos : (0:ℝ)<(n:ℝ)+1 := by positivity
  have ht : 0≤t := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h := log_gap_bound C A hC hA hSY n D K L h3 hl hk hs gap
  change t^12 ≤ U at h
  have tM : t≤M := by
    by_contra hn
    have mt : M<t := lt_of_not_ge hn
    have oneM : 1≤M := le_max_left _ _
    have oneT : 1≤t := oneM.trans mt.le
    have p : 1≤t^11 := one_le_pow₀ oneT
    have L : t≤t^12 := calc
      t = t*1 := by ring
      _ ≤ t*t^11 := mul_le_mul_of_nonneg_left p ht
      _ = t^12 := by rw [show 12=1+11 by norm_num,pow_add,pow_one]
    exact (not_lt_of_ge (L.trans (h.trans (le_max_right 1 U)))) mt
  have expbound : (n:ℝ)+1 ≤ Real.exp M := by
    rw [←Real.exp_log hpos]
    exact Real.exp_le_exp.mpr tM
  have dM : (D:ℝ) ≤ A*M^2 := by
    have p := pow_le_pow_left₀ ht tM 2
    exact gap.trans (mul_le_mul_of_nonneg_left p hA.le)
  have bceil : max (Real.exp M) (A*M^2) ≤ (B:ℝ) := Nat.le_ceil _
  have nb : (n:ℝ) ≤ (B:ℝ) :=
    (by linarith [expbound] : (n:ℝ) ≤ Real.exp M).trans ((le_max_left _ _).trans bceil)
  have db : (D:ℝ) ≤ (B:ℝ) := dM.trans ((le_max_right _ _).trans bceil)
  have dn : D≤B := by exact_mod_cast db
  exact ⟨by exact_mod_cast nb,dn,hk.trans dn,hl.trans (hk.trans dn)⟩
#print axioms finite_box
end Dot931SY
