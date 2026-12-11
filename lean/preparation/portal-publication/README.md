# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Moving-average record asymptotics for subexponential laws

## Original statement

    Let $X_1,X_2,\ldots$ be independent and identically distributed positive real random variables whose common law has a Lebesgue density and is subexponential in the sense specified in the assumptions.
    
    For every fixed integer $p\ge 2$, let $Y_j=\sum_{k=0}^{p-1}X_{j-k}$ for $j\ge p$. For $n\ge p$, the strict record probability is
    $$
    Q_n^{(p)}=\Pr\!\left(\bigcap_{j=p}^{n-1}\{Y_j<Y_n\}\right).
    $$
    The first complete window is counted as a record, so $Q_p^{(p)}=1$. Prove the conjectured limit
    $$
    \lim_{n\to\infty} nQ_n^{(p)}=R_p,\qquad
    R_p=\frac{(2p-1)!}{2^{2p-2}((p-1)!)^2}.
    $$

## Source or original work

    Claude Godrèche and Jean-Marc Luck, Records for the moving average of a time series, November 2019 arXiv version. Published in J. Stat. Mech. in 2020 as article 023201. Section Seven, subsection Four, page thirty-five, Equation Seven dot Eleven. The amplitude is given in Equation Seven dot Ten on page thirty-four. The tail class is defined by Equation Six dot Eleven on page twenty-four.

## Definitions and assumptions

    Here subexponential means that $\bar F(t)=\Pr(X_1>t)>0$ for every real $t$ and
    $$
    \lim_{t\to+\infty}\frac{\Pr(X_1+X_2>t)}{\bar F(t)}=2.
    $$
    The sum uses two independent draws from the common law.
