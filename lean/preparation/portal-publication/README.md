# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Conjecture 6 on the recurrence for the first complementary sequence

## Original statement

    Show that the first sequence $a$ has the printed initial terms
    
    $$a_0=2,\qquad a_i=ih(k+1)+i+3\quad(1\le i\le k).$$
    
    It satisfies the following recurrence at every index for which all subscripts are defined.
    
    $$a_n=a_{n-1}+a_{n-k-1}-a_{n-k-2}\qquad(n\ge k+2).$$
    
    The printed list ends at $a_k$. The defining complementary equation determines $a_{k+1}$.

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. §3, Conjecture 6, printed p. 8, the displayed recurrence and initial terms for a.

## Definitions and assumptions

    Let $h$ and $k$ be integers with $h\ge 2$ and $k\ge 2$. Let $a$ and $b$ be strictly increasing sequences of positive integers indexed by $\mathbb N_0=\{0,1,2,\ldots\}$. Each positive integer occurs in exactly one of the sequences. Assume $b_0=1$ and $a_n=b_{hn}+b_{khn}$ for every $n\in\mathbb N_0$.
