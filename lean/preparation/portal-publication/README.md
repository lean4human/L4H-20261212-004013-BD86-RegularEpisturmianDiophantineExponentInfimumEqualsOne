# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the infimum of Diophantine exponents of regular episturmian words equal to one for each fixed period greater than two?

## Original statement

    For each integer $d>2$, let $X_d$ be the set of all regular episturmian words of period $d$ and set
    \[
    B(d)=\{\operatorname{dio}(t):t\in X_d\}.
    \]
    Is it true that $\inf B(d)=1$ for every integer $d>2$?

## Source or original work

    Jarkko Peltomäki, Initial nonrepetitive complexity of regular episturmian words and their Diophantine exponents, European Journal of Combinatorics, volume 118, 2024, article 103942. Section Eight, page forty-six of the third arXiv version, the third part of Question Eight dot Six.

## Definitions and assumptions

    Work over an alphabet of $d$ distinct letters $x_1,\ldots,x_d$. A directive word is regular of period $d$ if it is
    \[
    \Delta=x_1^{a_1}x_2^{a_2}\cdots x_d^{a_d}x_1^{a_{d+1}}\cdots,
    \qquad a_k\in\mathbb Z_{>0}\quad(k\ge1).
    \]
    For $\Delta=y_1y_2\cdots$, set $u_1$ to the empty word and $u_{k+1}=(u_k y_k)^{(+)}$, where $w^{(+)}$ is the shortest palindrome with prefix $w$. The limit $c_\Delta$ is the standard word. A word $t$ belongs to $X_d$ if it has exactly the same finite contiguous factors as $c_\Delta$ for some regular directive word of period $d$.
    
    For an infinite word $t$, $\operatorname{dio}(t)$ is the supremum of the real numbers $\rho$ for which $t$ has arbitrarily long prefixes $UV^e$ with $|UV^e|/|UV|\ge\rho$. Here $U$ is a finite word, $V$ is a nonempty finite word and $e\ge1$. A fractional power $V^e$ is $V^m W$, where $m\ge1$ is an integer, $W$ is a proper prefix of $V$ that may be empty, and $e=m+|W|/|V|$. The supremum may be $+\infty$.
