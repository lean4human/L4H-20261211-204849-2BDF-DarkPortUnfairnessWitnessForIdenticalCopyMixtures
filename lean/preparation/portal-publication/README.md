# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The unfairness witness conjecture for mixtures of identical quantum states

## Original statement

    Does every state of the indicated form satisfy the following inequality for every real \(\lambda\in[-1,1]\)?
    
    $$
    \operatorname{Tr}\!\left[\Phi\lambda^{N_-}\right]\,
    \operatorname{Tr}\!\left[\Phi\lambda^{N_--2}N_-(N_--1)\right]
    \;\ge\;
    \left(\operatorname{Tr}\!\left[\Phi\lambda^{N_--1}N_-\right]\right)^2.
    $$
    
    For the dark-port photon-number probabilities \(p_n=\operatorname{Tr}(\Phi\,\mathbf{1}_{\{n\}}(N_-))\), where \(\mathbf{1}_{\{n\}}(N_-)\) is the projection onto dark-port photon number \(n\), the three traces in the order shown are
    $$
    A_0=\sum_{n=0}^{\infty}p_n\lambda^n,\qquad
    A_2=\sum_{n=0}^{\infty}(n+2)(n+1)p_{n+2}\lambda^n,\qquad
    A_1=\sum_{n=0}^{\infty}(n+1)p_{n+1}\lambda^n.
    $$
    These spectral sums use \(0^0=1\). In particular, at \(\lambda=0\) the inequality is \(2p_0p_2\ge p_1^2\).

## Source or original work

    Anaelle Hertz, Noah Lupu-Gladstein, Khabat Heshami and Aaron Z. Goldberg. Equalities and inequalities from entanglement, loss, and beam splitters. arXiv 2501.02047, version one, January 2025. Appendix B, PDF page twelve, Conjecture Nineteen and Equation B Four. Section Two defines the dark mode on PDF pages four and five. Equations Twenty-Three and Twenty-Four on page five identify the dark-port spectrum. Equation B Five on page thirteen gives the zero-parameter case.

## Definitions and assumptions

    Let \(\rho_i\) be arbitrary single-mode density operators on the full bosonic Fock space. Each \(\rho_i\) is positive semidefinite, trace class and has trace one. Take any finite or countable family of weights \(P_i\ge0\) with \(\sum_iP_i=1\), and form the two-mode density operator \(\Phi=\sum_iP_i\,\rho_i\otimes\rho_i\).
    
    If \(a_1,a_2\) are the input annihilation operators, the balanced beam splitter defines the dark mode \(a_-=(a_1-a_2)/\sqrt{2}\) with number operator \(N_-=a_-^\dagger a_-\). Read the inequality wherever its three traces are finite real spectral expectations. They exist for every such state when \(|\lambda|<1\). At either endpoint the same inequality applies whenever the three spectral sums are absolutely convergent.
