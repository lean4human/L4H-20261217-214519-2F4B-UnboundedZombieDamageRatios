# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Davila’s Problem 23 on unbounded zombie damage ratios

## Original statement

    For each integer $r\ge 3$, let $\mathcal G_r$ be the class of finite connected simple graphs with no induced $K_{1,r}$ and with positive ordinary damage number. Define
    $$
    c_r=\sup_{G\in\mathcal G_r}\frac{\operatorname{zdmg}(G)}{\operatorname{dmg}(G)}.
    $$
    Davila’s Problem 23 asks whether $c_r$ is finite for every $r\ge 3$. If so, it asks to determine $c_r$, or at least its asymptotic growth as $r\to\infty$.
    
    Taking the supremum in the extended reals, the answer is $c_r=+\infty$ for every $r\ge 3$, so the finiteness condition for the value or growth question fails. Equivalently, for every integer $r\ge 3$ and every natural number $B$, there is a graph $G\in\mathcal G_r$ such that
    $$
    B\,\operatorname{dmg}(G)<\operatorname{zdmg}(G).
    $$
    Positivity makes this equivalent to the ratio exceeding $B$, and every real threshold lies below a natural number. An induced $K_{1,r}$ contains an induced claw on its center and any three leaves, so the same claw-free witnesses work for every $r\ge 3$.

## Source or original work

    Randy Davila, The Zombie Damage Number of a Graph, arXiv:2607.16382v1 (17 July 2026), §7, Problem 23, p. 13. The graph conventions and damage games are in §2, including Definition 1, p. 4.

## Definitions and assumptions

    All graphs in the supremum are finite, nonempty, connected and simple. A graph has an induced $K_{1,r}$ exactly when a vertex has $r$ distinct neighbors that are pairwise nonadjacent.
    
    Both games have one pursuer and one evader, with full information and access to the entire play history. The pursuer chooses a starting vertex first, then the evader chooses after seeing it. The pursuer acts first in each round. Capture occurs if the pursuer ends its turn at the evader’s vertex, before the evader can act. At coincidence an ordinary cop can capture by passing, and a zombie captures immediately. The ordinary cop may move to a neighbor or pass. At distinct vertices $z$ and $s$, a zombie must move to a neighbor $z'$ with $d_G(z',s)=d_G(z,s)-1$ and chooses among all such neighbors. In either game the evader may move to a neighbor or pass.
    
    An evader damages its departure vertex by surviving the pursuer’s turn and then completing a legal move or pass from that vertex. The score counts distinct damaged vertices over the entire play, including infinite play. Each damage number is the least natural number $k$ for which some legal pursuer strategy guarantees score at most $k$ against every legal evader strategy. Ordinary damage is required to be positive for every witness.
