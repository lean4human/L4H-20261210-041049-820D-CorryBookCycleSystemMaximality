# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Corry et al.’s Conjecture 6.5 on counting and maximizing cycle systems of book graphs

## Original statement

    For every integer $n\ge 3$, let $G_n$ be the book graph formed by gluing $n-2$ triangles along a single common edge, with distinct third vertices. Write $s(G)$ for the number of cycle systems of the graphic matroid of $G$. The conjecture asserts both that $s(G_n)=(n-1)^{n-3}$ for every such $n$, and that $s(H)\le s(G_n)$ for every such $n$ and every simple graph $H$ on $n$ vertices.

## Source or original work

    Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson, and Lixing Yi. Cycle Systems, Coparking Functions, and h-Vectors of Matroids. arXiv:2509.11460v1, 14 September 2025. DOI 10.48550/arXiv.2509.11460. §6.1, Conjecture 6.5, p. 22 (printed and PDF page). Unique unions and cycle systems are defined in §3, Definitions 3.1 and 3.3, pp. 7–8.

## Definitions and assumptions

    All graphs are finite and simple. If $G$ has $c(G)$ connected components, including isolated vertices, the corank of its graphic matroid is $g(G)=|E(G)|-|V(G)|+c(G)$. A circuit is the edge set of a simple graph cycle. A cycle of the matroid is a union of circuits. A cycle system is an unordered set $\mathcal C$ of $g(G)$ matroid cycles such that for every nonempty subfamily $\mathcal S\subseteq\mathcal C$, the set of edges occurring in exactly one member of $\mathcal S$ contains a circuit. The count distinguishes different families of edge sets in the given graph even when a graph automorphism carries one to another. The comparison includes disconnected graphs.
