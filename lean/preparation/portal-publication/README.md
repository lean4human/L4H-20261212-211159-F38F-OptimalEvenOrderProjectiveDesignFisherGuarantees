# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal Fisher guarantees for even-order projective designs

## Original statement

    Determine the best Fisher guarantee $\eta_{\mathrm{des}}(d,2k)$ for every pair of integers $d\ge2$ and $k\ge2$. Let $\mathcal E_{2k}(d)$ be the class of all finite positively weighted exact complex projective designs of order $2k$ in $\mathbb C^d$. Each design $E$ induces a measurement $M_E$ with Fisher floor $\eta(M_E)$, defined below. The guarantee is
    $$
    \eta_{\mathrm{des}}(d,2k)=\inf_{E\in\mathcal E_{2k}(d)}\eta(M_E).
    $$
    The bounds from Theorem One are
    $$
    \frac12\left(1-\frac{d}{k(d+k)}\right)+\frac{d+1}{8k^2(d+k)^2}
    \ \le\ \eta_{\mathrm{des}}(d,2k)\ \le\
    \frac12\left(1-\frac{d}{(k+1)(d+k-1)}\right).
    $$
    Give a concrete value as a function of $d$ and $k$. Prove that it bounds every admissible directional Fisher value from below. For every $\varepsilon>0$, show that an admissible design, pure state and unit tangent direction give a value strictly below the proposed value plus $\varepsilon$. These are the two conditions certified by the Lean target.

## Source or original work

    Zhiyao Yang, Bowen Xiao and Huangjun Zhu. Sharp Uniform Fisher Information Bounds from Projective Designs. First arXiv version, dated 12 November 2026. Page Fifteen, Section Six, first mathematical question in the open questions paragraph.

## Definitions and assumptions

    A design $E=\{(\pi_i,\phi_i)\}_i$ is a finite labeled ensemble. The weights satisfy $\pi_i>0$ and $\sum_i\pi_i=1$. Write $\phi_i=|x_i\rangle\langle x_i|$ for the rank-one projector of a unit ket $x_i\in\mathbb C^d$. Exactness means
    $$
    \sum_i\pi_i\phi_i^{\otimes s}=\frac{P_{\mathrm{sym}}^{(s)}}{\binom{d+s-1}{s}}
    \qquad (1\le s\le 2k),
    $$
    where $P_{\mathrm{sym}}^{(s)}$ is the orthogonal projector onto the symmetric tensors of order $s$. The associated positive operator-valued measure $M_E$ has effects $d\pi_i\phi_i$. Take a unit pure-state ket $\psi$ and a unit horizontal ket $\nu$ with $\langle\psi,\nu\rangle=0$. Put $a_i=\langle x_i,\psi\rangle$ and $b_i=\langle x_i,\nu\rangle$, using the inner product $\langle x,y\rangle=x^\dagger y$. The Born probability is $d\pi_i|a_i|^2$. The normalized Fisher quadratic form is
    $$
    Q_E(\psi,\nu)=\sum_{i:\,|a_i|^2>0} d\pi_i\,
    \frac{\bigl(\operatorname{Re}(\overline{a_i}b_i)\bigr)^2}{|a_i|^2}.
    $$
    The sum omits the zero-probability outcomes at $\psi$. The floor $\eta(M_E)=\inf_{\psi,\nu}Q_E(\psi,\nu)$ ranges over all these unit pairs, including pure states with zero-probability outcomes.
