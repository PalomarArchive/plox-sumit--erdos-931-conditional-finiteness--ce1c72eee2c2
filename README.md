# Erdős #931: uniform conditional finiteness under a Cramér-type gap bound

A Lean 4 formalization of a conditional finiteness reduction for the **exists_prime** variant of Erdős Problem #931. The conjecture itself is not solved.

## Statement

Write

- A = (n+1)(n+2)···(n+K);
- B = (n+D+1)(n+D+2)···(n+D+L);
- 3 ≤ L ≤ K ≤ D, so the two consecutive blocks do not overlap;
- rad(m) for the product of the distinct prime factors of m.

Suppose A and B have the same set of prime divisors. Under the hypothesis D ≤ a(log(n+1))², for a fixed positive constant a, the formalization proves that **one finite bound applies simultaneously to n, D, K and L**. Neither classical abc nor a normalized abc conjecture is assumed.

In Lean, the external number-theory input is expressed as the explicit proposition SY24(C):

    ∀ x : ℕ, 0 < x →
      (Real.log ((x : ℝ) + 1))^24 ≤ C * ((rad x * rad (x+1) : ℕ) : ℝ)

For positive constants C and a, theorem finite_box proves

    ∃ B : ℕ, ∀ n D K L : ℕ,
      3 ≤ L → L ≤ K → K ≤ D →
      (block n K).primeFactors = (block (n+D) L).primeFactors →
      (D : ℝ) ≤ a * (Real.log ((n : ℝ) + 1))^2 →
      n ≤ B ∧ D ≤ B ∧ K ≤ B ∧ L ≤ B

The source uses A for the real gap constant. The symbols above distinguish that constant from the first block product.

## Connection to Erdős #931

The [formal-conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/931.lean) asks whether two nonoverlapping blocks with the same prime supports and lengths K ≥ L ≥ 3 must have a prime between their starts, endpoints included. Set n=n₁, D=n₂−n₁, K=k₁, L=k₂.

For a counterexample, [n,n+D] contains no prime. Under a Cramér-type bound on consecutive-prime gaps, q−p ≤ a(log p)² for all sufficiently large consecutive primes p<q, the containing prime gap gives D ≤ a(log(n+1))² after enlarging a fixed constant to cover the finitely many small exceptions. The theorem therefore proves that there are only finitely many possible counterexamples under this gap hypothesis. Finiteness is not emptiness: the result neither rules out all finite exceptions nor resolves the original conjecture.

## Proof outline

1. A prime in the common support divides a difference between an entry of each block, lying in [D−K+1,D+L−1]. Bound the product of the radicals of all K entries of the first block by (2D)^(3K−3).
2. Partition the first block into floor(K/2) disjoint adjacent pairs. At least one pair x,x+1 has rad(x)rad(x+1) ≤ (2D)^6, uniformly in the lengths.
3. Stewart and Yu's published theorem gives log(x+1)^24 ≤ C rad(x)rad(x+1). Apply it to that pair to obtain log(n+1)^24 ≤ C(2D)^6.
4. The gap hypothesis now yields log(n+1)^12 ≤ C(2a)^6. Set U=C(2a)^6, M=max(1,U), and B=ceil(max(exp(M), aM²)). The same B bounds n, D, K and L.

Stewart–Yu is a proved external result, not the abc conjecture and not a theorem formally proved by this repository. The compiler checks the reduction given the explicitly typed SY24 premise. The paper does not supply a practical numeric cutoff here, and the repository does not claim one.

## Verification and reproduction

- Lean 4.36.0.
- Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- From the repository root, with elan and git installed:

      lake update
      lake exe cache get
      lake env lean StewartYuFiniteBox.lean

The file prints axioms for exists_small_pair, uniform_log_bound, log_gap_bound and finite_box. The expected dependencies are the standard Lean foundations propext, Classical.choice, Quot.sound. There is no sorry, sorryAx, native_decide or custom axiom. See verification.txt for the local kernel check. The external assumption is visible in the declaration; it is not an axiom.

## Sources and scope

- P. Erdős and R. L. Graham, problem collection; modern problem statement [Erdős Problems #931](https://www.erdosproblems.com/931) and [formal-conjectures #931](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/931.lean).
- C. L. Stewart and K. Yu, *On the abc conjecture, II*, Duke Mathematical Journal 108 (2001), 169–181, Theorem 2 and its corollary on p. 171. [DOI](https://doi.org/10.1215/S0012-7094-01-10815-6) · [authors' PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0012-7094-01-10815-6.pdf). Set x=1 in their x+y=z estimate, so their minimum greatest prime factor is 1, and choose epsilon=1/24.
- Sunay Venkat, *Equal Prime Divisors in Disjoint Blocks of Consecutive Integers* (2026 preprint), §6.1, pp. 20–21, [source](https://hexagonmath.org/pdf/2611.00599v1). This is a closely related fixed-length finiteness result using Stewart–Yu; the focus here is the uniform-in-length reduction.
- H. Cramér, *On the order of magnitude of the difference between consecutive prime numbers*, Acta Arithmetica 2 (1936), 23–46. This is the origin of the type of gap hypothesis used above.

This is AI-assisted mathematical research, with an independent review of the reduction and a Lean kernel check. It does not assert research priority, peer review, or a solution of Erdős #931. It intentionally excludes the ongoing experimental proofs and other conjectures.

## Private Palomar preparation

This draft splits the existing conditional finite-box result into `Challenge.lean` (a deliberate statement hole) and `Solution.lean` (proof). No new mathematical result or unpublished research is included. `comparator.json` lists the statement and all three definitions that it depends on. The source dependency is pinned as in the original public proof. The draft manifest reproduces the dependency pins from the matching Mathlib checkout; it must be regenerated/confirmed with Lake before public submission.

Run `lake build Solution`, `lake build Challenge`, then run the official `scripts/verify-comparator.sh` from the Palomar starter repository in a Linux environment, which runs `lake comparator --config <generated configuration>` using the toolchain's bundled independent kernels; Windows native verification is not a substitute for Comparator. License scopes have been selected locally (Apache-2.0 Lean code and CC BY 4.0 write-up); Palomar mixed-scope licence acceptance, any upstream CLA, explicit submission permission and a public immutable commit remain pending. No external submission or acceptance of terms has occurred.


## Attribution and licensing

Prepared by Sumit Kumar Jha (2026), with substantive AI assistance (OpenAI ChatGPT/Codex and Claude review). The Lean code and supporting project configuration are licensed Apache-2.0; the authored explanatory write-up in this README is licensed CC BY 4.0. See [`LICENSE-SCOPE.md`](LICENSE-SCOPE.md), [`LICENSE`](LICENSE), [`LICENSES/CC-BY-4.0.txt`](LICENSES/CC-BY-4.0.txt), and [`NOTICE`](NOTICE). Licenses apply only to rights actually held and do not claim ownership of mathematical facts, third-party works or AI-generated material beyond applicable rights. No priority, source-author endorsement or independent human peer review is claimed.
