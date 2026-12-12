# A query lower bound for computing one vector of approximate median prices

## Scope

Consider [Dütting, Kesselheim, Lucier, Reiffenhäuser and Singla, FOCS 2024, Definition IV.2 and §IV.E](https://pure.uva.nl/ws/files/236166680/Online_Combinatorial_Allocations_and_Auctions_with_Few_Samples.pdf) ([full text, Definition 4.2 and §4.5](https://arxiv.org/pdf/2409.11091)). For a fixed nonnegative price vector $p$, buyers in known order buy a utility-maximizing bundle among the remaining items. Write $q_j(p)$ for the probability that item $j$ sells. A vector of $(1/2-\varepsilon)$-median prices satisfies
$$
 q_j(p)\le 1/2+\varepsilon\quad\text{for every }j,\qquad
 q_j(p)\ge 1/2-\varepsilon\quad\text{whenever }p_j>0.
$$
Success is tested on the **returned vector**, not after averaging over vectors output by the algorithm. Sampled valuations are accessed via value, demand and supporting XOS-clause oracles, as in §II of that paper. Real numbers may be queried exactly. No description of the hidden valuation functions is supplied.

**Theorem (opaque valuation-oracle model).** Fix $\varepsilon=10^{-6}$. For an infinite sequence of item counts $m$, finding such a vector with probability at least $2/3$ requires $2^{\Omega(\sqrt m)}$ valuation-oracle queries in the worst case, even with two independent buyers, an additive first buyer, a monotone XOS second buyer, generic distributions and access to arbitrarily many independent sample handles.

This concerns the computational extension of fixed-vector median pricing to XOS. It is not an impossibility for a distribution of prices scored in aggregate, a truthful welfare guarantee, or the one-sample problem. In particular it does not conflict with [Rubinstein and Singla, §2.2](https://arxiv.org/pdf/2610.17517#page=6).

## External query lower bound and encoding

Use [Babichenko, Corollary 1, §3.4](https://arxiv.org/pdf/1306.6686#page=15): for a 79-Lipschitz function $F:[0,1]^d\to[0,1]^d$ in the sup norm, finding $x$ with $\|F(x)-x\|_\infty\le1/88$ requires $2^{\Omega(d)}$ point evaluations for randomized algorithms with constant success probability. Corollary 1 allows an exponentially small required success probability. A solver with success probability at least 2/3 would in particular meet that weaker requirement for all sufficiently large dimensions. This is a query bound, not a computational assumption.

Put $K=2(d+1)$, $L=10^6 K$, $N=dL$, $m=2N$. There are two blocks $X,Y$, each with $d$ groups of $L$ copies. Define
$$
 A(t)=\frac5{2(4-t)},\qquad
 D(z)=4-\frac5{2\,\operatorname{clip}_{[5/8,5/6]}(z)}.
$$
Then $D(A(t))=t$ on $[0,1]$ and $D$ is 7-Lipschitz: the clipped denominator arguments are at least $5/8$, so the difference quotient of the reciprocal expression is at most $32/5$. All vector operations below are coordinatewise.

**Local rounding.** For integer counts $k\in\{0,\ldots,L\}^d$, a shift $s\in\{0,\ldots,d\}$ is safe if $(k_i+2s)\bmod K$ is neither $0$ nor $K-1$ for every $i$. Each coordinate rules out at most one shift: the residues are distinct and have the same parity. Choose the least safe shift. Set
$$
 R_i(k)=\max\bigl(0,K\lfloor(k_i+2s)/K\rfloor-2s\bigr),\qquad b(k)=D(R(k)/L).
$$
Then $0\le k_i-R_i(k)<K$. For a center $a$ and any $k$ with $\|k-a\|_\infty\le1$, using a shift safe for $k$ gives the same floors at $k$ and at $a$. Thus the entire integer neighborhood requires at most $d+1$ evaluations of $F$: evaluate at $D(R^s(a)/L)$ for each shift, using that fixed shift without requiring safety at $a$.

## The two buyers

Buyer 1 is additive. In each group draw independent $U\in(0,1]$ uniformly and a uniform cyclic permutation of the $L$ numbers
$$
 1+(r+U)/L,\qquad r=0,\ldots,L-1,
$$
independently across all groups. Every coordinate is uniform on $(1,2]$. For every realization, the fraction of the grid below any threshold $1+z$ with $z\in[0,1]$ differs from $z$ by at most $1/L$, also for a weak comparison. Correlations within a buyer are allowed.

Buyer 2 independently chooses one of three modes: inactive with probability $3/5$, read $X$ with probability $1/5$, or read $Y$ with probability $1/5$. In every mode add independent continuous additive noise, one independent uniform coefficient in $(0,1/4]$ per item, drawn once per valuation. The inactive base is zero. In an active mode, write $S$ for the chosen subset of the read block, $T$ for the chosen subset of the other block, and $k_i$ for the group counts of $S$. Let $M=3N+1$, $B=MN$ and
$$
 v(S,T)=B\mathbf1_{S\ne\varnothing}+ M\sum_i k_i(2L+1-k_i)+\sum_{j\in T} c_j(S).
$$
If $S=\varnothing$ put $c_j(S)=3$. Otherwise use $h(k)=F(b(k))$ when reading $X$, or $h(k)=b(k)$ when reading $Y$. Draw independent $W_i$ uniformly on $(0,1]$ once per valuation, independently of all other variables. For each output item in group $i$ put $c_j(S)=3\mathbf1_{W_i\le h_i(k)}$. In particular this is one fixed set function, not randomization each time a bundle is queried.

Both distributions are generic. At every fixed price vector the additive buyer has no coordinate ties almost surely, and distinct bundles for buyer 2 differ by at least one independent continuous noise coefficient with nonzero sign after conditioning on the base and the other noises. There are finitely many bundles. Both valuations are normalized.

**XOS.** For a bundle with nonempty $S$, give each of its input items in group $i$ support $B/|S|+M(2L+1-k_i)$ and each of its output items support $c_j(S)$, with zero support outside the bundle. This sums to its value. On a subset with the same inputs there is equality. On a subset with nonempty proper input set, the cardinality terms dominate their restricted shares, and at least $B/|S|\ge M>3N$ is freed from the first term, enough to cover all output changes. With no input items the output coefficients are all 3. For a bundle originally having no inputs simply use these coefficients on its output items. Monotonicity follows directly: output gains are nonnegative and adding any input increases the cardinality term by at least $2M$ while losing at most $3N$. Thus the support bound on subsets also holds on every other bundle by intersection. Adding the noise on selected items to these shares preserves the property. These nonnegative additive supports exhibit the XOS representation.

## Simulating all oracle queries

One may take an infinite independent sequence of profiles, with private algorithm coins independent of the entire sequence. Draw the latent random variables independently for each new sample handle and retain them throughout all queries, including adaptive queries to a previous handle. Neither the number of handles nor the randomness needed to create them calls $F$. An additive or inactive buyer is immediate. For any value or supporting-clause query to an active buyer one point evaluation suffices. The supplied support is a valid additive clause of a fixed representation consisting of one such clause per bundle.

For a demand query, prices are arbitrary. Subtract the known additive noises from them. Among the input items in group $i$ sort the resulting costs $p_{ir}'$ in ascending order, breaking ties by label. For given counts the cheapest such inputs are optimal; the remaining output bonus depends only on counts. Without the common nonempty bonus and output profit, group $i$ yields
$$
 g_i(k)=M k(2L+1-k)-\sum_{r=1}^k p_{ir}'.
$$
Let $a_i$ be a maximizer. Its successive differences decrease by at least $2M$. If $k_i\ge a_i+2$, removing one input from this group improves $g_i$ by at least $2M$ and leaves the entire input nonempty. If $k_i\le a_i-2$, adding one improves $g_i$ by at least $2M$ and does not lose the nonempty bonus. In either case, keeping the same outputs loses at most $3N$ in their base value, a strict net gain. Hence every demand optimum is in the radius-one count neighborhood of $a$. This argument also covers empty inputs and arbitrary ties.

By local rounding at most $d+1$ point evaluations suffice for the entire neighborhood. All other operations are free in this query lower bound; even exhaustive maximization over the neighborhood needs no further evaluations. Resolve ties using a fixed permutation of the original bundles, the same for every price, sample handle and orientation. A combined value and support call only strengthens the standard separate oracles.

## Decoding any successful price vector

If any $p_j\le1$, the first buyer buys that item almost surely, violating the upper bound. If any $p_j\ge2$, the first buyer and inactive mode never buy it almost surely; the sale probability is at most $2/5$, violating the positive-price lower bound. Hence all $z_j=p_j-1$ lie in $(0,1)$ and equal the first-buyer survival probabilities.

In the active modes all surviving input items are bought. Adding any missing such item increases value by at least $2M-3N>2$ before noise. Once the input set is fixed all surviving output items with coefficient 3 and no others are bought. Write $K_X,K_Y$ for the random vectors of surviving counts. Define $H_X$ as the expectation of $b(K_Y)$ and $H_Y$ as the expectation of $F(b(K_X))$, replacing the integrand by the all-ones vector if the respective input block is empty.

For every copy $j$ of group $i$ in block $Z$, the probability of **not** selling it is
$$
 1-q_j(p)= z_j(4-H_{Z,i})/5.
$$
Indeed its survival through buyer 1 is independent of the opposite block. The inactive mode keeps it unsold, the mode reading its own block sells it, and the mode reading the other block sells it conditionally with probability averaging to $H_{Z,i}$. Consequently
$$
 |z_j-A(H_{Z,i})|\le 5\varepsilon/3\le 2\varepsilon.
$$
Both blocks have nonempty surviving inputs: the grid always has a point below all the group's thresholds, since $5/8-2\varepsilon>1/L$. More precisely, sandwiching all copy thresholds between $A(H_{Z,i})\pm2\varepsilon$ and using the rotated grid gives
$$
 |K_{Z,i}/L-A(H_{Z,i})|\le2\varepsilon+1/L.
$$
The empty-input modification therefore never enters the remaining equations.

Let $x_i,y_i$ be $D(z_j)$ for the first copy in the respective groups of $X,Y$. Then $\|x-H_X\|_\infty,\|y-H_Y\|_\infty\le14\varepsilon$. Since $K/L=\varepsilon$ and $1/L\le\varepsilon$, each realization has
$$
 \|b(K_X)-x\|_\infty,\quad \|b(K_Y)-y\|_\infty\le 7(2+1+1+2)\varepsilon=42\varepsilon.
$$
Taking expectations gives $\|H_X-y\|_\infty\le42\varepsilon$ and $\|H_Y-F(x)\|_\infty\le 79\cdot42\varepsilon$. Therefore
$$
 \|x-F(x)\|_\infty\le(14+42+14+79\cdot42)\varepsilon=3388\varepsilon<1/88.
$$
The decoder uses only the returned prices. For any fixed tape of private coins and profile draws, answers at each node of the adaptive query tree agree with the designated valuation oracles. Induction on the number of calls shows that the simulated transcript and output are identical to those of the original tree. The hidden map is not used to select the tape. The decoded point is a continuous function of the first-copy prices, hence measurable whenever those prices are measurable. The residual is measurable by continuity of the Lipschitz map. On every tape where the output is successful, the residual bound just proved holds. Thus a successful algorithm with $Q$ queries would give a randomized approximate-fixed-point solver with at most $(d+1)Q$ point evaluations and at least the same success probability. Since $m=4\cdot10^6d(d+1)$, the claimed lower bound follows.

## Boundary of the claim

The valuation sample is an opaque object accessed by the stated oracles. The proof does not cover receiving arbitrary source code or an explicit list of exponentially many clauses for free. It also does not rule out a randomized distribution over price vectors whose **average** sales have desirable properties. It is a lower bound for computing one successful vector, with a randomized algorithm allowed to fail on at most one third of runs.
