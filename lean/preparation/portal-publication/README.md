# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hart–Rowley’s question on equality of greedy involution prefix and suffix counts

## Original statement

    Let $(W,R)$ be a Coxeter system with Coxeter length $\ell$. An involution has order exactly two. An involution $u$ is a prefix of $w$ if $w=uv$ and $\ell(w)=\ell(u)+\ell(v)$ for some $v\in W$. It is a suffix if $w=vu$ and $\ell(w)=\ell(v)+\ell(u)$ for some $v\in W$.
    
    Suppose every nonidentity element of $W$ has a unique involution prefix of maximum Coxeter length. Inversion gives a unique involution suffix of maximum length for every nonidentity element as well. Starting at $w$, repeatedly remove the longest involution prefix and continue with the right residual until the identity is reached. Count the removed factors. Define the suffix count by repeatedly removing the longest involution suffix and continuing with the left residual. Both counts are zero at the identity.
    
    Do the two counts agree for every $w\in W$ in every Coxeter system with this ancestor property?

## Source or original work

    Hart and Rowley pose the equality tentatively in the last paragraph of §3, p. 5 of arXiv:2502.00777v1 (2 February 2025). Property 1.1 and the definition of involution length appear in §1, p. 2.

## Definitions and assumptions

    The ancestor property holds for every nonidentity element of the Coxeter system. The system may be infinite and of arbitrary rank. Each step maximizes Coxeter length over the involution prefixes or suffixes of the current residual.
