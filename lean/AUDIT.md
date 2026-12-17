# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingThermal.cor_7_5_common_index` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.eq_9_3_full_response` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.lemma_7_9_total_variation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_asano_contraction` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_edge_factor` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_finite_lee_yang` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_logconvex_limit` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_logconvex_lower` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_moments_logconvex` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_pressure_roots` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_taylor_coefficients` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_taylor_low` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_2_triangular` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_3_path_exponent` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec10_3_pressure_increment` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec1_2_sqrt_k_triangle` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec9_2_contradiction` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec9_2_scale_exponent` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec9_a0_lt_half` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec9_coarse_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.sec9_ode_integration` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_crossover` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_gamma_gt_one` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_hyperscaling_identity` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_magnetization_path` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_pressure_path` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_responses` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_responses_from_pressure` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_second_moment_length` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingThermal.thm_1_1_thermal_laws` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
