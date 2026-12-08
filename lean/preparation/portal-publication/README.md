# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kim–Stanton Problem 8.5 on a combinatorial proof of the q-Lommel continued fraction identity

## Original statement

    Find a combinatorial proof of Theorem 5.12, the following identity of type-$R_I$ and Stieltjes continued fractions.
    $$
    \cfrac{1}{1-b_0z-\cfrac{a_1z}{1-b_1z-\cfrac{a_2z}{1-b_2z-\cdots}}}
    =
    \cfrac{1}{1-\cfrac{\lambda_1z}{1-\cfrac{\lambda_2z}{1-\cdots}}}.
    $$
    The weights are as follows.
    $$
    \begin{aligned}
    d_i&=1-cq^i, & b_i&=\frac{aq^i}{d_i} &(i\geq 0),\\
    a_i&=\frac{(aq^i-1)cq^{i-1}}{d_{i-1}d_i} &&(i\geq 1),\\
    \lambda_{2i}&=\frac{(aq^i-1)cq^{2i-1}}{d_{2i-1}d_{2i}} &&(i\geq 1),\\
    \lambda_{2i+1}&=\frac{(a-cq^i)q^i}{d_{2i}d_{2i+1}} &&(i\geq 0).
    \end{aligned}
    $$
    
    The Lean target verifies the signed enumeration of Zixuan He. At size $n$, independently choose arbitrary multiplicities of the labelled parts $q^j$ for $1\le j\le n$ and $Cq^j$ for $0\le j<n$, and optional markers of weight $-Aq^j$ for $0\le j<n$. Write their series as
    $$
    F(A,C)=\sum_{n\ge0}\frac{(A;q)_n}{(q;q)_n(C;q)_n}\,z^n,
    \qquad (U;q)_n=\prod_{j=0}^{n-1}(1-Uq^j).
    $$
    For each positive size, provide a sign-reversing involution preserving the exponents of $A,C,q$ on the signed difference of each pair of classes in the following three shift relations. Each factor $1/(1-M)$ represents free multiplicity of a labelled part of weight $M$, and each factor $1-M$ represents an optional marker of weight $-M$.
    $$
    \begin{aligned}
    F(Aq,Cq)-F(A,C)
     &= \frac{(A-C)z}{(1-C)(1-Cq)}F(Aq,Cq^2),\\
    F(Aq,Cq)-F(A,C)
     &=\frac{Az}{1-C}F(Aq,Cq)-\frac{C(1-Aq)z}{(1-C)(1-Cq)}F(Aq^2,Cq^2),\\
    F(A,Cq)-F(A,C)
     &=-\frac{C(1-A)z}{(1-C)(1-Cq)}F(Aq,Cq^2).
    \end{aligned}
    $$
    Identify the coefficients of both fractions with those of $F(aq,cq)/F(a,c)$. For every $n\ge0$ the target checks degree $n$ at any truncation depth at least $n$, with terminal tail $1$. The cancellation maps verify the combinatorial construction for all independent parameters.

## Source or original work

    Jang Soo Kim and Dennis Stanton, “Three families of q-Lommel polynomials.” arXiv:2105.10096v3, Problem 8.5 (p. 23), Theorem 5.12 (p. 14). Sém. Lothar. Combin. 87B.8 (2023), Problem 8.5 (p. 24), Theorem 5.12 (p. 15).

## Definitions and assumptions

    The variables $a,c,q$ are algebraically independent, and the fractions are coefficientwise formal series in $z$ over the fraction field of $\mathbb Z[a,c,q]$. For the signed classes, the exponents of $A,C,q$ are tracked separately.
