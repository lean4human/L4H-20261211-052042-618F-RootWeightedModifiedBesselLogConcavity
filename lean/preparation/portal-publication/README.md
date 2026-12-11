# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict log-concavity of the square-root-weighted modified Bessel function of the first kind

## Original statement

    For every real order $\nu\geq 0$, is the function $f_\nu(u)=\sqrt{u}\,I_\nu(u)$ strictly log-concave on $(0,\infty)$? Equivalently, for every such $\nu$, every pair of distinct positive real numbers $x,y$, and every real $t$ with $0<t<1$, does the following inequality hold?
    
    $$
    \log f_\nu\bigl(t x+(1-t)y\bigr)>t\log f_\nu(x)+(1-t)\log f_\nu(y).
    $$

## Source or original work

    Árpád Baricz, Saminathan Ponnusamy and Matti Vuorinen. Functional inequalities for modified Bessel functions. Expositiones Mathematicae, volume 29, issue 4, 2011, pages 399–414. DOI 10.1016/j.exmath.2011.07.001. Section Five, final sentence of Question One, on printed page twelve of the arXiv version. The defining series is in Section Two on printed page two.

## Definitions and assumptions

    For real $\nu\geq 0$ and $u>0$, the modified Bessel function of the first kind is defined by
    
    $$
    I_\nu(u)=\sum_{n=0}^{\infty}\frac{(u/2)^{2n+\nu}}{n!\,\Gamma(n+\nu+1)}.
    $$
    
    Here $\Gamma$ is the Euler gamma function, and $f_\nu(u)>0$ on the stated domain.
