# Hidden Irreversibility and Physical Time-Reversal Resources

[Lean formalization supplements](formalization/README.md) — machine-checked proofs of selected core results.

Reflection pencils, sharp parity costs, and positive equilibrium realizations for stationary passive hidden Markov models.

[中文说明](README.zh-CN.md) · [Scientific manuscript](paper/main.md) · [Reproduction](REPRODUCE.md) · [Sources](SOURCES.md) · [Review status](REVIEW-STATUS.md)

## Scientific result

- A jointly observed unweighted and signed-midpoint reflection pencil bounds hidden time-reversal path relative entropy and the number of state transpositions required for generalized equilibrium.
- A strictly positive noisy binary family is fair independent at every set of fewer than $k$ readings and exactly reversible at every length, yet requires precisely $2k-2$ hidden states and $k-2$ odd pairs in generalized equilibrium. Its linear predictive rank is $k$. No ordinary detailed-balance passive realization on that clock exists. The reference-versus-family simple-pair testing exponent is $2(k-1)$ in the inverse signal parameter $\lambda$.
- Every reversible observed law with a strictly positive finite stationary passive presentation has a positive generalized-equilibrium presentation by doubling the states. The continuous-time version preserves the clock, including zero uniformization counts and stochastic simultaneous emissions.

[Appendix A](paper/appendix-nuclear-norm.md) separately presents the subsequent, not later independently reviewed, D01 nuclear-norm entropy bound. For $k=3$ it gives an ordinary-reversal rate floor of order $\lambda^2$ over exact finite passive realizations.

## Read and verify

Start with the [main manuscript](paper/main.md). It states the sensor, time, parity, equilibrium and entropy contracts, with full derivations, explicit constructions and testing bounds. Run `python reproduce/verify_catalog.py` to check the exact native records and `python reproduce/run.py` for the two historical scientific checks (dependencies in `reproduce/requirements.txt`). Original records, scoped reviews and scientific evidence remain content-addressed; the [source map](provenance/source-map.json) identifies their roles and the new manuscript identity. The [sources](SOURCES.md) situate the work without claiming priority. The intended separate P10-R01 calibrated-sensor comparison horizon is not published here.

The three original C01-r1 claims received scoped mathematical-correctness acceptance from D01; the new editorial manuscript is not itself reviewed. The work is mathematical, not a thermodynamic apparatus validation. Cite the exact manuscript NI and commit from the catalog and source map, with project label New Science Movement, P10-R03 (2026). No DOI assigned. The planned repository slug is `YBrighter/hidden-irreversibility`.

The mathematical scope and contributions are described in the manuscript and review status.

## Public research release v1

[Licenses and attribution](LICENSE.md) · [Public object availability and exact source mapping](provenance/public-availability.json) · [AI-Native Science](https://github.com/YBrighter/ai-native-science)

The scientific manuscript and reproduction programs are preserved from the frozen candidate. The active catalog covers the closed public selection; retained historical records may have restricted administrative dependencies. The availability map distinguishes those records from live entries. The original exact review scopes are unchanged; historical candidate-era rights wording is retained only inside original scientific/evidence bytes. Cite public manuscript record `ni:///sha-256;0EyT8cdUJGxAK2a79msQa8ulWuwtQnVF6bZKxAMd9Ho` and the release commit.
