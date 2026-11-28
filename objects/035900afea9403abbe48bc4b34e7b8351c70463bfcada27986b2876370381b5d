# Appendix A — Signed-center nuclear norm certificate

**Status:** subsequent P10-D01 mathematical increment, not independently reviewed by a later conversation. This English restatement is a new scientific object derived from the original D01 increment, not a reviewed replacement. Not required for the three accepted source results in the main paper.

Use the contract and notation of [main paper, Section 2](main.md): the $r$ common half-probes and the signed central observable have absolute values at most one; $C,J$ are their symmetric reflected matrices, $p$ is the number of swaps of the prescribed even reversal, and $T$ is the half-window duration. Write $c_1\geq\cdots\geq c_r$ and $j_1\geq\cdots\geq j_r$ for the eigenvalues of $C,J$. Put $p_0=\min(p,r)$, $\ell=r-p_0$ and

$$S_p(J)=\sum_{i=p_0+1}^r(j_i)_++\sum_{i=1}^{r-p_0}(-j_i)_+,\quad B_p(C)=\sum_{i=1}^{\ell}c_i.$$

Define $x_p=[S_p(J)-B_p(C)]_+/(2r)$. The proposed additional certificate is

$$T\sigma_\theta\geq\phi(x_p)\geq2x_p,$$

where $\phi(z)=2\sqrt z\operatorname{atanh}\sqrt z$. A realizable law has $x_p\leq1$; use the extended value at one. Empty sums vanish. This deletes up to $p_0$ positive and $p_0$ negative eigenvalue directions separately, and is not the full pencil resource test.

**Proof.** In the notation of Section 2, choose an $r\times\ell$ isometry $A$ with range in $\ker(V_-M)$, possible because $\operatorname{rank}(V_-M)\leq p$. Set $M_A=MA,H_A=H_0A$. Then $RM_A=M_A$, and

$$\operatorname{tr}(A^\top C A)=\|M_A\|_F^2-\operatorname{tr}(H_A^*RH_A),\qquad A^\top J A=M_A^*RD M_A-H_A^*RD H_A.$$

For a contraction $K$, Schatten Hölder gives $\|X^*KX\|_*\leq\|X\|_F^2$. As $\|RD\|\leq1$, the triangle inequality bounds the compressed nuclear norm by $\|M_A\|_F^2+\|H_A\|_F^2\leq\operatorname{tr}(A^\top CA)+2\|H_A\|_F^2$. Interlacing gives $j_i\geq\mu_i\geq j_{i+p_0}$ for the compressed eigenvalues. The sums of their positive and negative parts therefore bound the two tails in $S_p(J)$. Ky Fan's variational principle bounds the trace by $B_p(C)$. Finally, bounded probes give $\|H_A\|_F^2\leq\|H_0\|_F^2\leq r\mathbb E_\pi t_x^2$ and hence $x_p\leq\mathbb E_\pi t_x^2$. Apply the half-Jeffreys inequality (1). If $p\geq r$, both sums vanish and the bound is trivial. ∎

**Application to the noisy reversible family.** For the inner $r=k-2$ probes, $C=0$ and $J=\gamma$ times the coordinate reversal permutation, with $\gamma=\eta^k\lambda^{k-1}>0$. Its positive and negative indices are $a=\lceil r/2\rceil,b=\lfloor r/2\rfloor$. Hence $x_p=\gamma[(a-p)_++(b-p)_+]/(2r)$. At $p=0$ this gives $T\sigma_{\mathrm{id}}\geq\gamma$ with $T=r$. The corresponding displayed pencil certificate gives $\gamma^2/r$; the new bound is linear in the small signal. It can vanish for $p<r$, so it does not supersede the pencil.

For $k=3$, $T=1$ and $\gamma=\eta^3\lambda^2$. Every finite stationary passive exact realization on the same discrete clock with ordinary reversal has $\sigma_{\mathrm{id}}\geq\eta^3\lambda^2$. The positive presentation in the main paper attains an upper order $O(\lambda^2)$ under ordinary reversal. Thus the infimum over this whole class, with no state count or sensor calibration restriction, is $\Theta(\lambda^2)$ for fixed $\eta>0$. This is an order statement, not an exact infimum coefficient or an attainment theorem. For $k>3$, the lower order $\lambda^{k-1}$ and known upper order $\lambda^2$ do not match. Generalized equilibrium with $k-2$ swaps has zero rate; observed reversal KL is zero throughout.

The original D01 proof and exact checks are in the native catalog. See [review status](../REVIEW-STATUS.md), [source map](../provenance/source-map.json), and [reproduction](../REPRODUCE.md).
