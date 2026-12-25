# Sources and licence

Adam Henriksson, *Halperin’s conjecture for fibrations with arbitrary monodromy*, [version 3](https://doi.org/10.5281/zenodo.25633129), 25 December 2026.

The [preprint](paper.pdf) is reproduced unchanged. The paper and the accompanying Lean sources are distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The same licence applies to the adaptations in this repository. External dependencies retain their own licences.

The proof library contains the modules needed for the eight comparison statements. [Halperin.lean](ArbitraryMonodromy/Halperin.lean) adapts the entry point of the original formalization, with explicit imports, a module header and descriptive declaration names. The remaining 767 library modules are unchanged. [Challenge.lean](Challenge.lean) states the results independently of the library. [Solution.lean](Solution.lean) relates these definitions to the library and proves the corresponding statements.

The [source inventory](provenance/sources.tsv) records the SHA-256 digest of each Lean file. The last two columns give the corresponding path and digest in the original Lean project, where applicable.

The preprint acknowledges AI assistance with the research, programs and draft, with the main AI contribution to the proof from GPT-6.3 Astra. [formalization.yaml](formalization.yaml) records assistance with the preparation of the comparison.
