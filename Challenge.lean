module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Conditional finite box for the equal-prime-support problem

This is not a proof of the open exists_prime conjecture. The conditional
finite box uses the specialized (external) Stewart-Yu estimate and a
logarithmic separation bound as explicit premises. See README.md.
-/
open scoped BigOperators
namespace Dot931SY
/-- Product of the K consecutive integers immediately after n. -/
def block (n K : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 K, (n+i)
/-- Product of distinct prime divisors, using Mathlib primeFactors. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p
/-- Input from Stewart-Yu (2001), Theorem 2 corollary, p.171, specialized to 1+x. -/
def SY24 (C : ℝ) : Prop :=
  ∀ x : ℕ, 0<x → (Real.log ((x:ℝ)+1))^24 ≤ C*((rad x*rad (x+1):ℕ):ℝ)

/-- A single finite box bounds both starts (via n and D) and both lengths under the displayed premises. -/
theorem finite_box (C A : ℝ) (hC : 0<C) (hA : 0<A) (hSY : SY24 C) :
    ∃ B : ℕ, ∀ n D K L : ℕ, 3≤L → L≤K → K≤D →
      (block n K).primeFactors = (block (n+D) L).primeFactors →
      (D:ℝ) ≤ A*(Real.log ((n:ℝ)+1))^2 →
      n≤B ∧ D≤B ∧ K≤B ∧ L≤B := by
  sorry
end Dot931SY
