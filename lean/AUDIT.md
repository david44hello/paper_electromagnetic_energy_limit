# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HillasLimit.IsMotion.limit_of_long` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.corollary_2_3` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.corollary_2_6` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.corollary_2_9` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.corollary_2_9_reached` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.lemma_2_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.motion_unique` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.proposition_2_5` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.remark_e` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.remark_e_from_start` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.remark_e_smaller` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.remark_e_weight` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.slope_hasDerivAt` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.slope_of_angle` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_7` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_7_reached` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_8` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_8_diameter` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HillasLimit.theorem_2_8_spiral` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
