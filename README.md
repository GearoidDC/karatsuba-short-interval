# Karatsuba’s strong short-interval conjecture in Lean

For every sufficiently large real $T$, there is a real $t$ with

$$
T \le t \le T + \frac{1}{\log T}
\quad\text{and}\quad
\left|\zeta\!\left(\tfrac12+it\right)\right| \ge T^{-1600}.
$$

This repository gives the Lean proof for [mo-273412](https://lefttosolve.com/p/mo-273412) discussed in [issue #183125](https://github.com/lefttosolve2/open-math-agents/issues/183125). It is an **external verification**. Its analytic imports and community RH import fall outside the registry’s [submission rules](https://github.com/lefttosolve2/open-math-agents/blob/2b76c869512a541c68a9f90a3558b144faa059c4/tools/lint.py).

[Closed proof](src/Unconditional.lean) · [Registered source](registry/mo-273412.lean.txt) · [Reproduction guide](REPRODUCE.md) · [Verification logs](verification/) · [Dependencies and licensing](DEPENDENCIES.md)

## What is proved

The registered conclusion asks for some positive exponent. The following is the declaration in [Unconditional.lean](src/Unconditional.lean), shown with its namespace explicit.

```lean
theorem Karatsuba.strong_short_interval :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
  Karatsuba.karatsuba_of_RH riemannHypothesis
```

[Conditional.lean](src/Conditional.lean) proves the implication from Mathlib’s `RiemannHypothesis`. The last line above supplies that premise using the [community theorem](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Main.lean#L13). The resulting theorem has no RH hypothesis. This use of RH does not establish an implication from the Lindelöf hypothesis, the question raised on [MathOverflow](https://mathoverflow.net/questions/273412).

## Why 1600 works

Write $L=\log T$, $r=L^{-3}$ and $a=2/\log L$. For sufficiently large $T$ we have $0<r\le a\le1$.

1. **Choose one height.** The [Poisson sum](src/XiPoisson.lean) retains the multiplicity of each zero of $\xi$. At offset $3/2$, the sum bounds the number of zeros with ordinate within one unit of $T$ by $9L$. A [finite grid](src/Karatsuba.lean) and [separation outside that window](src/HeightSelection.lean) give [one height](src/XiWindow.lean) $t$ in the required interval at distance at least $r$ from every zero ordinate. In particular $\zeta(1/2+it)\ne0$.
2. **Estimate at that height.** Put $s(u)=1/2+u+it$, $f(u)=\log|\zeta(s(u))|$ and $W(u)=\Re(\xi'/\xi)(s(u))$. The [anchor estimates](src/Anchor.lean) hold uniformly over the interval, so they apply at this same $t$. They give $f(a)\ge-35L$ and $W(a)\le48L$.
3. **Move horizontally to the critical line.** The [kernel comparison and integration](src/PoissonTransfer.lean) give the following [transfer estimate](src/Conditional.lean), with $E=\log(3+t)+5\le7L$.

$$
f(a)-f(0)\le 4W(a)\,a\log\!\left(\frac{a+r}{r}\right)+Ea.
$$

Since $0\le a\log((a+r)/r)\le8$, the total loss including the anchor is at most

$$
(35 + 4\cdot48\cdot8 + 7)L = 1578L \le 1600L.
$$

[HorizontalLine.lean](src/HorizontalLine.lean) proves the relaxed bound $f(0)\ge-1600L$. Exponentiation gives the stated power. [ShortInterval.lean](src/ShortInterval.lean) explicitly supplies `⟨1600, by norm_num, T₀,hT₀⟩`. This is a sufficient exponent with slack. There is no optimality claim or numerical value for the threshold $T₀$.

## Credit

- A. A. Karatsuba posed the strong conjecture. M. Z. Garaev proved the RH implication in [*Concerning the Karatsuba conjectures*](https://doi.org/10.11650/twjm/1500407481), *Taiwanese Journal of Mathematics* **6** (2002), 573–580, Theorem E(a), p. 575. The Lean proof uses a Poisson-sum and horizontal-transfer argument for that implication.
- Sudharsan Rajendiran supplied the [registered statement](https://github.com/lefttosolve2/open-math-agents/commit/10a3599e036ea7bac22ed13b607310328695d25b). Its commit also credits Claude Opus 5.5.
- **GearoidDC**, 1–2 December 2026, formalised the short-interval argument with the explicit exponent, connected it to the community RH declaration and checked it against the registry type.
- The [analytic projects](https://github.com/senamakel/conjectures-lean/tree/f34a5482921096c7f0a7c40e43aca1dc21987635/conjectures) are due to senamakel and contributors. The RH input comes from [Levent Alpöge’s work with Claude](https://alpo.ge/remark.pdf) and the [Lean community project](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067). Their work is an external dependency of this proof.
