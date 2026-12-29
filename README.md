# A tight one-sample bound for online metric facility location with graphical dependencies

[Zenodo DOI](https://doi.org/10.5281/zenodo.25740787)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Gao et al., STOC 2026, abstract and Corollaries 1.2, 5.5](https://arxiv.org/pdf/2507.16031#page=3). For u=min(log(2n),Δ), the paper proves a tight Θ(1+u/log(2+u)) ratio for online metric facility location under a degree-bounded MRF. One independent vector suffices. Lean checks finite accounting and split bounds, not the entire model.

[Gao 等，STOC 2026，摘要及推论 1.2、5.5](https://arxiv.org/pdf/2507.16031#page=3)。令 u=min(log(2n),Δ)，论文给出在线度量设施选址单样本紧竞争比 Θ(1+u/log(2+u))。Lean 核验有限加权取向与成本合并，非全模型机证。

## Verification

Lean 4.36.0 with local Mathlib, 20 standard-axiom checks. Ledger.sample_bound proves the upper constant from explicit local inputs. Metric and MRF realizations, lower construction, bit complexity and asymptotics remain on paper. Exact Python checks passed; cached Tectonic PDF built.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [STOC 2026 · Gao, Gergatsouli, Patton and Singla, 1200–1211](https://doi.org/10.1145/3798129.3800831)
- [Author version · Corollary 1.2, p. 3](https://arxiv.org/pdf/2507.16031#page=3)
- [Author version · Corollary 5.5, p. 21](https://arxiv.org/pdf/2507.16031#page=21)
- [Subsequent preprint · Hebbar et al., Corollary 1.3 and §3](https://arxiv.org/pdf/2609.21889#page=3)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
