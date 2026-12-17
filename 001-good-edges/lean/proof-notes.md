# How the formal proof handles the second theorem

The statement is the same as in the manuscript, expressed with natural-number arithmetic in [GoodEdges.lean](GoodEdges.lean). The argument uses a fractional vertex cover with explicit weights. It does not require a maximum matching algorithm or Kőnig's theorem.

## 1. Scale the matrix

Write $M=2^k$, $n=M+r$, $e=2m-kn$. The only nontrivial case is $e>0$. To match the files, $P_{ji}$ maps input $i$ to output $j$. Write $p=P_{ji}$, with $p=0$ for an absent route. For a present route of depth $d$ we have $p=2^{-d}$. Let $c=dp$ on present pairs and $c=0$ on absent pairs.

Define $g(p)=(1-Mp)_+$ and $b(p)=(Mp-1)_+$. The total $G=\sum g$ includes missing pairs. This convention differs from the sum over long routes in the manuscript. Every row and column has $\sum g = r+\sum b$ because it contains unit mass. The scalar estimate in [Energy.lean](Energy.lean) gives

$$
M(c-kp)+2b(p)\le g(p),\qquad
Me+2B\le G=nr+B,\qquad G<2nr,
$$

where $B=\sum b$. The left side of the first inequality can be positive only on a present route of depth greater than $k$.

## 2. A charge for each segment

Take positive $t,u$ with $t+u=k+1$ and put $T=2^t$, $U=2^u$. On any wire segment $w$, denote by $a_s(w)$ the mass of prefixes of depth $<s$ and by $b_s(w)$ the analogous suffix mass. The local charge is $F_w=a_t(w)b_u(w)$. For input $i$ let

$$R_i=\sum_w P_{\mathrm{prefix}}(w,i) F_w,$$

summing only over segments immediately following a switch. Each such segment receives one unit of prefix mass, hence $\sum_i R_i=\sum_w F_w$.

[Potential.lean](Potential.lean) bounds this sum without enumerating paths. At a cut, assign each current segment the potential

$$\Phi_w=\sum_{\ell=0}^{u-1} a_{t+\ell}(w)b_{u-\ell}(w).$$

Across a switch, each output's prefix mass below depth $s+1$ is the average of the two input masses below depth $s$. The reverse equality holds for suffixes. Shifting the summation index cancels all terms except the two new charges. The increase in total potential is exactly the sum of the charges on the two outgoing segments. Initial potential is nonnegative. At the output boundary a route of depth $d$ contributes at most $(k-d)_+ p$. Thus

$$
\sum_i R_i\le \sum_{\text{present}}(k-d)_+p,\qquad M\sum_i R_i\le G.
$$

For the latter inequality, add $Me>0$ to $M$ times the middle sum and use $(d-k)Mp\le 1-Mp$ for $d>k$.

## 3. Cover a long route

Let $I_i=\sum_j g(P_{ji})$ and $O_j=\sum_i g(P_{ji})$. A route of depth at least $k+1$ has a segment $w$ just after its $t$-th switch. At that segment the chosen prefix has mass $1/T$ and the chosen suffix has mass at most $1/U$.

By uniqueness, each combination of this prefix with a suffix of depth at least $u$ reaches a distinct output. Its full mass $p'$ is at most $1/(2M)$, so $g(p')\ge Mp'$. Combining the fixed suffix with deep prefixes gives the analogous bound in the other direction, using $TU=2M$. Consequently,

$$
1-b_u(w)\le TI_i/M,\qquad 1-a_t(w)\le UO_j/M.
$$

Since $1\le(1-a)+(1-b)+ab$ on the unit square and $TR_i\ge F_w$, we can assign vertex weights

$$
x_i=\min(M,TI_i+MTR_i),\qquad y_j=\min(M,UO_j).
$$

Every long route satisfies $x_i+y_j\ge M$. The backward induction that finds the required segment is in [Cover.lean](Cover.lean). Capping the weights and checking all pairs, including absent ones, is in [Estimates.lean](Estimates.lean).

## 4. Sum the charges

Multiply the scalar inequality by $M$ and use the cover on long routes. The other pairs have nonpositive left side. Summing over all pairs gives

$$
M^2e+2MB
\le \sum_{i,j}(x_i+y_j)g(P_{ji})
\le r(\sum_i x_i+\sum_j y_j)+2MB .
$$

The last term follows from $x_i,y_j\le M$ and the row and column identities in step 1. Therefore

$$
M^2 e\le r(2T+U)G < 2(2T+U)nr^2 .
$$

Taking $t=\lfloor(k+1)/2\rfloor$ gives $(2T+U)^2\le18M$. Squaring in the positive-excess case yields $M^3e^2<72n^2r^4$. See [Aggregate.lean](Aggregate.lean) and [GoodEdges.lean](GoodEdges.lean) for the arithmetic, including the zero-excess branch and the exact even-order range.
