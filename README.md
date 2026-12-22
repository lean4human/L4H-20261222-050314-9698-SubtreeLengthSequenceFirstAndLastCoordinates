# First and last coordinates of the random subtree length sequence

## Original statement

Let $T$ be a finite tree with positive edge lengths and $n\ge 2$ leaves. For every order $Y_1,\dots,Y_n$ of its leaves, $W_2$ is the distance between $Y_1$ and $Y_2$, and $W_n$ is the total length of $T$.

## Source or original work

Fangyuan Lin, What random subtree lengths reveal about trees, arXiv version 1, Section 1.1.

## Definitions and assumptions

The distance between two vertices is the total length of the path joining them. $W_k=w_T(\{Y_1,\dots,Y_k\})$, where $w_T(A)$ is the total length of the edges $e$ such that $A$ meets both components of $T-e$. Vertices of degree two are allowed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 1 opening and Section 1.1, the problem setting and Question 1.2

https://arxiv.org/pdf/2612.02091v1

Paper 6b29e964c2d5ca259e1da989 / 6 / s1-1

SHA-256: 03e4d8690a055c46b01784e97ad68a369a3f4f210f72d162da3ef2418eaf8396

Page 3, Section 1.1, note on the first and last coordinates after the definitions

Note that W_2 is then the distance between the first two leaves, and W_n is the total length of the tree.
