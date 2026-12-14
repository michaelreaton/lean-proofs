# Residues of numbers built from the prime factors of the modulus

We prove, with a Lean 4 formalization, the conjecture of Michael De Vlieger recorded in OEIS
A381803 on 13 December 2026: if n is neither squarefree nor a prime power, then some residue
modulo n that is not coprime to n is not the remainder of any positive integer whose prime factors
all divide n. For such n, if p is prime and p² divides n, the residue n − p is missing. The
argument is the one-prime analogue of the witness k − rad(k) for powerful k > 4 used by
Robert Leshner, Cole Dexter and bnb9001. Dexter gives a general criterion for unit quotients.

A six-page paper on these results is in [paper/prime-support.pdf](paper/prime-support.pdf).

We classify sets of primes stable under least remainders modulo their own primes and, when they
contain 2, twice their odd primes. We derive the two-prime generation criterion, classify the zero
sets of A381803 and A395900, and classify the common zero set of A381803 and A381804. We
formalize a classification of divisor-closed subgroups modulo a prime that contain 2 and 3,
including the exception at 23, and use it to classify prime sets stable under reduction modulo
their own primes. This is elementary number theory. The residue sequences, the objects they count and the conjecture are
Michael De Vlieger's.

## The problem

For a positive integer n, row n of [OEIS A381801](https://oeis.org/A381801) lists the residues
modulo n of the numbers k such that rad(k) divides n, that is, of the positive integers all of
whose prime factors divide n. We include the empty product 1, as in the row formula and program
of A381801. [A381803](https://oeis.org/A381803) counts the residues r in
{0, …, n − 1} that are not coprime to n and are not in that row. On 13 December 2026 (revision 8
in the entry's [history](https://oeis.org/history?seq=A381803)) this was added to the Comments
of A381803:

> Conjecture: for k in A126706 (neither squarefree nor prime powers), a(k) > 0. - _Michael De Vlieger_, Dec 13 2026

[A126706](https://oeis.org/A126706) is the sequence of positive integers that are neither
squarefree nor prime powers. The same day, A396324 and A396969 gained links to a note of Cole
Dexter proving that every powerful integer k > 4 has a missing residue divisible by rad(k).

Related entries of De Vlieger count other things about the same rows:
[A381804](https://oeis.org/A381804) counts the nonzero residues in row n that have a prime factor
not dividing n, [A395900](https://oeis.org/A395900) counts the residues counted by A381803 that
are not divisible by rad(n), [A381525](https://oeis.org/A381525) lists the products pq of two
primes p < q for which the nonnegative powers of p give q distinct residues modulo pq and the
nonnegative powers of q give p, and [A382438](https://oeis.org/A382438) lists the
non-prime-powers n > 1 for which every nonzero residue in row n has all its prime factors
dividing n.

## What is proved here

A positive integer is *supported* on a set S of primes when all its prime factors lie in S
(`Supported`). `InRow n r` says that r is the remainder modulo n of a positive integer supported on
the prime factors of n, and `missingCount n` is the number of r < n that are not coprime to n and
not in the row; these are row n of A381801 and A381803(n). A set S is *stable at d*
(`StableAt S d`) when every positive integer supported on S leaves, modulo d, a remainder that is
0 or again supported on S. For p ≥ 2, `Repunit p q` says that (p − 1)q + 1 = p^e for some e ≥ 2,
so q is written with e ones in base p.

**The conjecture** (`a381803`). For every positive integer n that is neither squarefree nor a
prime power, A381803(n) > 0.

**Missing residues** (`fibreReduction`, `missingBound`, `singleUnit`, `repeatedPrime`). If
n = dm with d > 1, m > 2 and every prime factor of d dividing m, then for each unit u ≠ 1 modulo m
the residue du is not reached, so at least φ(m) − 1 such residues are missing. For powerful n and
d = rad(n) this is Dexter's theorem. If p² divides n and n is not a prime power, the residue n − p
is missing.

**Stable sets of primes** (`supportClassification`). A set S of primes, finite or infinite, has
the following property exactly when S has at most one element, or S = {p, q} with p < q and
(p − 1)q + 1 a power of p with exponent at least 2, or S is the set of all primes: every positive
integer whose prime factors lie in S leaves, modulo each p in S, and, when 2 ∈ S, modulo 2p for
each odd p in S, a remainder that is 0 or again has all its prime factors in S.

**Two primes** (`primeGeneration`). Starting from primes p < q, apply the local tests to the
primes reached so far and adjoin prime factors of nonzero remainders. The inputs allowed by
`Generated` are a prime already reached or a product of two positive integers, each below the
modulus and supported on primes already reached. Every prime can be reached exactly when q is not
a base-p repunit of at least two digits. This is a corollary of the classification of stable sets.

**Moduli** (`modulusClassification`, `escape`). For n > 0, every nonzero residue in row n has all
its prime factors dividing n exactly when n is 1, a prime power, 12, 24, or pq for primes p < q
with q a base-p repunit of at least two digits. This combines the nonsquarefree case of A382438
proved by Daniel Zagaynov and the bound of two distinct prime factors proved by Eureka Cooper for
A396967 with the two-prime case. Thus A382438 consists of 12, 24 and precisely the products pq
just described.

**Zero sets** (`zeroClassification`, `jointClassification`). A381803(n) = 0 exactly for n = 1,
n prime, n = 4 and the terms of A381525, which are the products pq of primes p < q for which p is
a primitive root modulo q and q is a primitive root modulo p. A395900(n) = 0 exactly for n = 1, prime powers and
the terms of A381525. A381803(n) = A381804(n) = 0 exactly for n = 1, primes, 4 and 6.

**Two printed formula lines** (`formulaCorrections`). The formula line "A381804(a(n)) = 0." of
A381525 fails at the term 10: the theorem shows that 10 is a term and that A381804(10) > 0 (the
data for A381804 give A381804(10) = 1), and that among the terms of A381525 only 6 has A381804
equal to 0. The [previous name and data](https://oeis.org/history?seq=A381525) suggest a possible
index slip. Substituting A381803 gives a true formula for every term. The line
"a(n) < n/rad(n); a(n) < A003557(n)." of A395900 fails at n = 14. The theorem proves
14/rad(14) ≤ a(14), and the data for A395900 give A395900(14) = 3. We use the Comments and program
of A395900, which exclude any residue with a supported positive representative, including the
residue itself when positive. The same bound does hold for [A395984](https://oeis.org/A395984),
which counts only missing multiples of rad(n). There are n/rad(n) multiples in the row's ambient
range, and 0 is reached.

**Products of three small factors** (`threeFactorCover`, `shortPrimeStep`). For odd n ≥ 5, every
residue r with 0 < r < 2n and r ≠ n is, modulo 2n, a product of three integers between 1 and n − 1.
Hence every prime ℓ > 5 is such a product modulo 2p for some prime p with ℓ/2 < p < ℓ. For no
prime p < 7 is 7 the least nonnegative remainder modulo 2p of a product of two nonnegative integers
below p.

## One prime modulus

The stability results above test a set of primes at several moduli. Here the modulus is one prime d.
For a subgroup H of the units modulo d, `Mem H x` says that the class of x lies in H. H is
*divisor-closed* (`DivisorClosed`) when every prime divisor of each least positive representative
of H again lies in H. `Reach d` is the least set containing 2 and 3 that is closed under
multiplication modulo d and under passing from a positive member to its prime divisors, and
`PrimeTests S` asks for `StableAt S p` at each p in S only.

**Minus one** (`minusOne`). For a prime d, if a subgroup of the units modulo d contains the prime
divisors of each of its least positive representatives and also contains −1, it is the whole unit
group. This follows by considering the least positive representative outside the subgroup, in the
spirit of the classical least-quadratic-nonresidue argument.

**Two and three** (`twoThree`, `exception23`). We prove in Lean that a divisor-closed subgroup of
the units modulo a prime d containing the classes of 2 and 3 is the full unit group, apart from the
proper subgroup of nonzero squares at d = 23, whose least representatives are 1, 2, 3, 4, 6, 8, 9,
12, 13, 16 and 18. Specializing to the subgroup of squares yields, by a paper argument, the
classical square-root bound attributed to Nagell by Moser, with odd-prime exceptions 3, 7 and 23.
Craig J. Beisel's OEIS [A351899](https://oeis.org/A351899) and the containment result of Cole
Dexter's [note](https://co-dex.io/papers/arxiv/subgroups-of-prime-nondivisors.pdf) treat the related case of a subgroup with two prime generators and a
restriction on all least representatives.

**Generation from 2 and 3** (`reachAll`). Equivalently, for a prime d ≥ 5, starting from 2 and 3,
repeatedly multiplying modulo d and adjoining the prime divisors of reached positive residues
produces every nonzero residue if d ≠ 23, and exactly the nonzero squares if d = 23.

**One modulus** (`singleModulus`). In the least-remainder setting of Michael De Vlieger's OEIS
A381801, suppose an arbitrary set S contains 2 and 3 and every nonzero remainder of a positive
integer supported on S modulo a prime d ≥ 5 is again supported on S. Then every prime below d
belongs to S, or d = 23 and the primes below d in S are exactly 2, 3 and 13. The set {2, 3, 13}
realizes the exception.

**Prime tests only** (`primeTestsClassification`). A set of primes S passes those tests at every
prime in S exactly when it has at most one element, is a pair {p, q} with primes p < q and
(p − 1)q + 1 = pᵉ for some e ≥ 2, or contains with each of its primes every smaller prime. The
proof uses the previous local-stability argument for the two- and three-prime cases, including the
repunit mechanism present in Daniel Zagaynov's proof for De Vlieger's OEIS A382438, and applies
the single-modulus result to obtain the initial segments.

## Scope

We do not address whether there are infinitely many prime pairs p < q with q a base-p
repunit (for p = 2 this asks whether there are infinitely many Mersenne primes). We give no
asymptotic counts for A381525 or the zero sets, no general estimate of A381803(n) beyond the lower
bound φ(m) − 1, and no bound on derivation length in `Generated`. Beyond the case of subgroups
containing both 2 and 3, a general classification of proper divisor-closed subgroups at prime
moduli remains open here, including whether the proper subgroups containing 2 occur only at
Mersenne primes and at 23.

## What is known elsewhere

Michael De Vlieger introduced A381801, A381803, A381804, A381525, A382438, A395900, A395984,
A396324, A396967 and A396969, gave the method for computing the rows of A381801, and posed the A381803
conjecture. Leroy Quet contributed A126706, for which Michael De Vlieger provided the table.

For A396324 we follow the examples and program, as do Robert Leshner and Cole Dexter. Those
examples and the program require a multiple of rad(k) with no supported positive representative.
The printed Name uses a different divisibility condition.

In his November 2026 note
[*A residue class for every powerful integer greater than four*](https://co-dex.io/papers/arxiv/powerful-residue-classes.pdf),
linked from [A396324](https://oeis.org/A396324) and [A396969](https://oeis.org/A396969), Dexter
proves that if k > 1 is powerful, R = rad(k), and 1 ≤ u < k/R is coprime to k/R, then Ru is missing
exactly when u > 1. For k > 4 the choice u = k/R − 1 gives the witness k − R.

Robert Leshner gave this witness and a Lean proof for A396969 in the Left to Solve collection
([PR 36977](https://github.com/lefttosolve2/open-math-agents/pull/36977),
[PR 41034](https://github.com/lefttosolve2/open-math-agents/pull/41034)). Dexter submitted a
[Lean proof for A396324](https://github.com/cole-dexter/open-math-agents/blob/2de4498a755da2471d6f1b90b35b6fc51f3f1884/proofs/oeis-a396324.lean)
in [PR 81284](https://github.com/lefttosolve2/open-math-agents/pull/81284), which closed without
merging. The independent proof by bnb9001
([PR 82384](https://github.com/lefttosolve2/open-math-agents/pull/82384)) also uses k − R.

The same cancellation gives our witness n − p for a prime p with p² dividing n when n is not a
prime power. In `singleUnit` and `missingBound` we use n = dm with every prime divisor of d
dividing m. The conjecture also covers numbers that are not powerful, such as 12, 18 and 20.

Daniel Zagaynov proved, in Lean, that 12 and 24 are the only nonsquarefree terms of A382438; that
proof already contains the descent to divisors and the repunit equation in the fixed-modulus
form. Eureka Cooper proves that a modulus satisfying the A396967 residue restriction has at most
two distinct prime factors, so terms of A396967 have exactly two and `escape` follows.
`modulusClassification` combines these with the two-prime case, and no priority is claimed for it
or for `escape`.
[Zagaynov, A382438](https://github.com/lefttosolve2/open-math-agents/pull/89153)
[Cooper, A396967](https://github.com/qcheng-cbot/oeis-lean-proofs/blob/main/A396967.typ)

The Formula section of A395900 already gives vanishing on positive powers of primes and on terms
of A381525, without proof. We prove both assertions and show that 1 is the only other positive
integer at which the count vanishes. Mathlib supplies Bertrand's postulate, Euler's theorem and the classification
of the moduli with cyclic unit group, which the proofs use.

In the sources searched we found no earlier proof of the A381803 conjecture in full, the
classification for arbitrary prime sets under these local tests, its two-prime generation
corollary, or the complete individual zero sets of A381803 and A395900 and common zero set of
A381803 and A381804. Zagaynov's proof contains the repunit equation in fixed-modulus form, A381803
gives the prime-power values, and A395900 states that its count vanishes on prime powers and on
A381525. See the credited proofs for the classification of moduli.

For the one-modulus results, Moser's *An Introduction to the Theory of Numbers*,
[§1.5](https://math.libretexts.org/Bookshelves/Combinatorics_and_Discrete_Mathematics/An_Introduction_to_the_Theory_of_Numbers_(Moser)/01%3A_Chapters/1.05%3A_Congruences), credits Nagell, spelled “Nagel” there, with the square-root bound and lists 7 and
23 as exceptions. The additional odd prime 3 is an exception by inspection. Craig J. Beisel posed
the containment conjecture in [A351899](https://oeis.org/A351899). The general-unit version is
proved in [*A subgroup containment for prime nondivisors of a modulus*](https://co-dex.io/papers/arxiv/subgroups-of-prime-nondivisors.pdf),
dated 29 November 2026 and bylined Cole Dexter. The
[edition cited by A351899](https://co-dex.io/papers/subgroups-of-prime-nondivisors.pdf) lists two
AI systems beside him on its byline. For Beisel's original prime-generator conjecture, romechenko
supplied the Lean statement in
[PR 82012](https://github.com/lefttosolve2/open-math-agents/pull/82012), Cole Dexter submitted
the Lean proof in [PR 83659](https://github.com/lefttosolve2/open-math-agents/pull/83659), and
Preston Coleman supplied a shorter proof in
[PR 122385](https://github.com/lefttosolve2/open-math-agents/pull/122385). All three pull
requests merged. [ANaka's later Lean proof](https://github.com/lefttosolve2/open-math-agents/commit/4fea264797a691855fe64db0f27b10a2eddbee37) gives containment for arbitrary unit
representatives under a condition only on the least residues of pⁱq.
For prime d, Beisel's condition is the special case of divisor closure in which H has exactly two
prime least representatives. Dexter's proof obtains H = ⟨p⟩ for the smaller one and works for
composite moduli as well.

In the sources searched, `twoThree` with `exception23`, and `primeTestsClassification`, are new as
far as found. `minusOne`, `reachAll` and `singleModulus` are known or easy. For `minusOne` the
general statement has an elementary least-nonmember proof, and the quadratic case is classical.
`reachAll` is the generation version of `twoThree`, and `singleModulus` is the supported-remainder
corollary of the same arithmetic core.

On 13 and 14 December 2026 we searched the OEIS entries and histories, Left to Solve, GitHub
issues, pull requests and repository names, and the contents of public proof repositories. We also
searched Zenodo by identifier, OpenAlex, the Palomar registry, MathOverflow and Mathematics Stack
Exchange. Only one arXiv query succeeded in the first search. Follow-up searches on 14 December
included the OEIS, GitHub, Left to Solve, DataCite's index of Zenodo records, OpenAlex and arXiv.
Some queries were rate-limited. We did not search MathSciNet, zbMATH or general web search engines,
or use authenticated GitHub code search. The
conjecture was a day old when this was written, and an independent proof may appear at any time.
Older work under other names cannot be excluded. The claim is that no earlier proof was located,
not priority.

## Theorems and their Lean names

[Challenge.lean](Challenge.lean) contains the definitions and the statements and imports only
Mathlib. [Solution.lean](Solution.lean) proves them from the library in
[PrimeSupport/](PrimeSupport/) ([comparator.json](comparator.json)). A reader who wants to know
what is claimed needs to read only `Challenge.lean`.

| Statement in `Challenge.lean` | Library theorem | Content |
|---|---|---|
| `PrimeSupport.Statement.a381803` | `PrimeSupport.a381803` | The conjecture in the Comments of A381803. |
| `PrimeSupport.Statement.fibreReduction` | `PrimeSupport.fibreReduction` | For d > 0 and u coprime to m, du is in row dm exactly when u is a remainder modulo m of a positive integer supported on the primes of d that do not divide m. |
| `PrimeSupport.Statement.missingBound` | `PrimeSupport.missingBound` | If d > 1, m > 2 and every prime divisor of d divides m, at least φ(m) − 1 noncoprime residues are missing and dm − d is one of them. |
| `PrimeSupport.Statement.supportClassification` | `PrimeSupport.supportClassification` | The stable sets of primes. |
| `PrimeSupport.Statement.primeGeneration` | `PrimeSupport.primeGeneration` | Two primes generate every prime exactly when the larger is not a repunit of at least two digits in the smaller base. |
| `PrimeSupport.Statement.modulusClassification` | `PrimeSupport.modulusClassification` | The moduli whose rows introduce no new prime factor. |
| `PrimeSupport.Statement.escape` | `PrimeSupport.escape` | For n > 0 with at least three distinct prime factors, some supported integer has a positive remainder modulo n containing a new prime factor. |
| `PrimeSupport.Statement.zeroClassification` | `PrimeSupport.zeroClassification` | Where A381803 vanishes and where A395900 vanishes. |
| `PrimeSupport.Statement.jointClassification` | `PrimeSupport.jointClassification` | Where A381803 and A381804 both vanish. |
| `PrimeSupport.Statement.formulaCorrections` | `PrimeSupport.formulaCorrections` | The two formula lines fail at 10 and at 14. |
| `PrimeSupport.Statement.threeFactorCover` | `PrimeSupport.threeFactorCover` | For odd n ≥ 5, every residue r with 0 < r < 2n and r ≠ n is a product of three positive integers below n modulo 2n. |
| `PrimeSupport.Statement.shortPrimeStep` | `PrimeSupport.shortPrimeStep` | Every prime ℓ > 5 is a remainder of a product of three positive integers below some prime p < ℓ modulo 2p. For ℓ = 7 there is no such two-factor representation with p < 7. |
| `PrimeSupport.Statement.minusOne` | `PrimeSupport.minusOne` | For a prime d, a divisor-closed subgroup of the units modulo d that contains −1 is the whole unit group. |
| `PrimeSupport.Statement.twoThree` | `PrimeSupport.twoThree` | For a prime d, a divisor-closed subgroup containing the classes of 2 and 3 is the full unit group, or d = 23 and its least representatives are those of the nonzero squares. |
| `PrimeSupport.Statement.exception23` | `PrimeSupport.exception23` | Modulo 23 there is a proper divisor-closed subgroup containing 2 and 3, and the nonzero squares have least representatives 1, 2, 3, 4, 6, 8, 9, 12, 13, 16 and 18. |
| `PrimeSupport.Statement.reachAll` | `PrimeSupport.reachAll` | For a prime d ≥ 5, 2 and 3 reach every nonzero residue by multiplication modulo d and passing to prime divisors exactly when d ≠ 23; modulo 23 they reach exactly the nonzero squares. |
| `PrimeSupport.Statement.singleModulus` | `PrimeSupport.singleModulus` | A set containing 2 and 3 and stable at one prime d ≥ 5 contains every prime below d, or d = 23 and its primes below 23 are exactly 2, 3 and 13; {2, 3, 13} is stable at 23. |
| `PrimeSupport.Statement.primeTestsClassification` | `PrimeSupport.primeTestsClassification` | The sets of primes stable at each of their own primes: at most one element, a repunit pair, or with each prime every smaller prime. |

The library also proves `PrimeSupport.singleUnit` and `PrimeSupport.repeatedPrime`, described
above. The Lean statement of `fibreReduction` uses natural-number remainders, also at m = 0.

## Checking it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins Lean 4.36.0 and
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

```sh
cd prime-support
lake exe cache get      # download prebuilt Mathlib; avoids compiling it
lake build
python3 ../check_axioms.py .
lake comparator --config comparator.json
```

`lake build` reports one `sorry` warning for each statement in `Challenge.lean`, which states the
theorems without proving them; `Solution.lean` and the library contain no `sorry`. Lake also warns
at direct Mathlib imports that Mathlib is designed for use with Lean's module system. The files
here are ordinary Lean files. These warnings do not affect the build or the checks. The axiom
check covers the
eighteen statements, their library proofs, `singleUnit` and `repeatedPrime`; they use `propext`,
`Classical.choice` and `Quot.sound` only. There is no `native_decide` and no added axiom.
`lake comparator --config comparator.json` accepted the solution, ending with
`Your solution is okay!`.

## How the proof goes

*Missing residues.* Write n = dm with d, m > 0. Let 0 ≤ u < m be coprime to m. Suppose x is a
positive integer supported on the prime factors of n and has remainder du modulo n. Then d divides
x and y = x/d has remainder u modulo m. Thus y is coprime to m. Each prime factor of y divides x,
hence divides dm, so it divides d and does not divide m. Conversely, any positive y with these
prime factors and remainder u modulo m gives the supported lift dy. When every prime factor of d divides m and m > 1, only y = 1 is possible, so du is reached only
for u = 1. If p² divides n and n is not a prime power, take d = p and m = n/p > 2: the unit m − 1
gives the missing residue p(m − 1) = n − p.

*Stable sets.* Let p be the least prime of a stable set S. Every other prime in S leaves remainder
1 modulo p. For a pair p < q, the least positive inverse of p modulo q must be a power of p, which
yields the repunit equation. The equation then controls powers modulo q and q is 1 modulo p. If S
has at least three primes, let p, q and r be its three least. The two inverse lifts of 1 and q
modulo r constrain their gap and force an exceptional divisibility case that gives p = 2 and
q = 3. The lift of 9 if r > 9 and the remaining small cases force r = 5. To reach a prime ℓ > 5,
suppose all smaller primes are in S. By Bertrand's postulate choose a prime t with ℓ/2 < t < ℓ.
Choose an odd b with t < 3b < 2t. Then c = 2t − 3b is a supported unit modulo 2t, and
cℓ ≡ 3b(2t − ℓ) modulo 2t. The numbers 3, b and 2t − ℓ are all positive and below ℓ, hence
supported. Inverting c by taking a power and applying stability at 2t gives ℓ ∈ S. The set generated by the two primes passes the local tests by induction on
supported inputs. Each derivation stays inside any stable set containing the seeds, so a repunit
pair stays a pair and every other pair generates all primes.

*Zero sets.* For a squarefree composite n with least prime p, write n = pm. The gcd-p stratum is
among the residues tested by A395900. If this count is zero, powers of p fill the unit group
modulo m. Since m is odd and squarefree, the classification of cyclic unit groups forces m to be
prime. Applying the orbit argument in both directions gives the two cardinalities in A381525. For
nonsquarefree non-prime-powers the witness n − p is also not divisible by any other prime factor
of n, so it rules out both individual zeros. For prime powers the A395900 count is zero, while the
missing-residue bound leaves only primes and 4 in the A381803 zero set. Among the squarefree
semiprime pairs the least-remainder stability condition for the joint zero set leaves only 6.

*Three factors.* For odd n ≥ 5, n − 4 is a unit modulo 2n and (n − 2)² ≡ −(n − 4) modulo 2n.
Divide the target by n − 4 and take the least nonnegative remainder x. The exclusions give
x ≠ 0, n. If x < n use (n − 4)·1·x. Otherwise use (n − 2)·(n − 2)·(2n − x). Bertrand's postulate
supplies a prime p between ℓ/2 and ℓ for the prime step. For ℓ = 7 the only possible p is 5, and
no two numbers from 1 through 4 have product with remainder 7 modulo 10.

*One prime modulus.* Let H be a proper divisor-closed subgroup modulo a prime d and n the least
positive integer outside H. Then n is prime, n < d, and 1, …, n − 1 lie in H. The remainder
r = d mod n is positive and lies in H. If −1 were in H, so would d − r, which is below d and
divisible by n, a contradiction. If 2 and 3 lie in H, every odd member s < d with n dividing d + s
would put (d + s)/2 in H, again a multiple of n below d; four products of small members supply
such an s whenever d ≥ 2n², so d < 2n². With B = ⌊√d⌋, j = (B + 1)² − d and a = ⌊√j⌋ + 1, for n ≥ 56
both a and a + 1 make (B + 1 − a)(B + 1 + a) the negative of a member, with both factors below 2n.
Each product then has a factor outside H, hence odd, its two factors have the same parity, and
the larger factors of the two products are consecutive, a contradiction. So n < 56 and
d < 2·55² = 6050. For each d from 5 to 6049 other than 23 a table gives a proper divisor of d or a
short derivation of d − 1 from 2 and 3, and Lean's kernel evaluates its checker (`decide +kernel`,
without `native_decide`). Modulo 23 the powers of 2 are the eleven nonzero squares, and a member
outside them would put −1 in H. For the prime tests, the two least primes give the repunit
equation for pairs. For sets with at least three primes, the argument at the three least primes
forces 2, 3 and 5. Apply `singleModulus` at each tested prime d ≥ 5 to obtain all smaller primes.
At d = 23 the exceptional branch is impossible because it omits 5.

## How this was made

The arguments were found, and the proofs developed and formalised, by AI systems working under the
author's direction. AI systems, including some from other providers, reviewed the formalisation,
compared the Lean definitions with the OEIS entries, independently recomputed A381800, A381803,
A381804 and A395900 and tested A381525 membership for n up to 10000,
tested the classifications by exhaustive search on small cases, searched for earlier proofs and
read this description against the Lean statements and the sources. The author takes
responsibility for the statements, the proofs and how they are described here. No human
specialist has refereed this work. Corrections are welcome.

## Author, licence, citation

Author: Michael R. Eaton.

Licence: Apache License 2.0, see [LICENSE](../LICENSE) at the root of the repository. The paper in
`paper/` is released under CC BY 4.0.

To cite this work, use [CITATION.cff](../CITATION.cff). Provenance, sources and the role of AI
systems are recorded in [formalization.yaml](formalization.yaml).
