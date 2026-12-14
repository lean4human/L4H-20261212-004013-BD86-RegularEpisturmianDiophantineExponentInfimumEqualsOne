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

## Source attribution

Authors: Jarkko Peltomäki

Location: Section Eight, page forty-six of the third arXiv version, the third part of Question Eight dot Six.

Jarkko Peltomäki posed the question on page forty-six. The negative answer follows by combining Yann Bugeaud and Dong Han Kim's Lemma Ten dot Three, restated as Proposition Six dot One on page thirty, with X. Droubay, J. Justin and G. Pirillo's factor count from Theorem Seven, cited on page forty-four in the proof of Theorem Seven dot Five. By Section One dot Two on page two, the initial nonrepetitive complexity is at most the total number of distinct factors of the given length. That count is one plus the length multiplied by one less than the period. The ratio of the length to that count tends to the reciprocal of one less than the period, so the exponent formula yields the same positive gap above one for every word of the fixed period. Taking the infimum gives the negative answer for every period greater than two.

Previous manuscript commit: `f164dcc6d33f1d1c98be17af346fc346c0dd6936`

## 中文题名

每个大于二的固定周期下，规则上斯图姆词的丢番图指数下确界是否为一？

## 中文题面

对每个整数 $d>2$，令 $X_d$ 为所有周期为 $d$ 的规则上斯图姆词组成的集合，并令
\[
B(d)=\{\operatorname{dio}(t):t\in X_d\}.
\]
是否对每个整数 $d>2$ 都有 $\inf B(d)=1$？
