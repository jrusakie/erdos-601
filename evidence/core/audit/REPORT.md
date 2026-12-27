# Local verification report

**PASS**

Root `Erdos601`. 166 local modules, 5007 local declarations, 5010 declaration occurrences and 270 target theorems.
Lean and Nanoda accepted the same 16245 declarations in the proof closure.
Full export SHA-256 `dd8e81fb51393fa528cc50064ed78f3274449ae9735496a27eac3fd61fefb155`.

The generated inventory compares each target type and proof with the compiled environment
up to the normalization described in AUDIT.md.
A second export contains all 4971 project declarations and what they use, 17935 in total.
Lean and Nanoda accepted it. SHA-256 `4997968c9937bf2e031f2114cc4925abb5798b56322d310544fba5e80241cefc`.
12 of the 166 modules were also replayed against their imports, one process each.
The fresh replay covers the root with its imports.
The run was interrupted and resumed after `changed-nanoda`, keeping 8 recorded steps.

## Targets

| Theorem | Defining module | Axioms |
|---|---|---|
| `Interna.Equiconsistencia.consistent_of_L` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.derives_itp_over` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.erd_L` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.erd_derives_forceable_both` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.erd_of` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.exists_free` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.exists_free_reg` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.exists_succ` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.ext_models` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.gch_L'` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Equiconsistencia.pc_of` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.coe_mem_fs` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.erdosOn_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.erdosOn_of_equiv` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.exists_fs` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.exists_isomorphism` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.exists_path` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.exists_same_graph` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.exists_same_set` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.finite_fs` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.fs_equiv` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.fs_equiv_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.fs_injective` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.ix_mem` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.mem_fs` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.nu_succ` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.read_ERD` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.read_UNI` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.realize_ERD_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.realize_UNI_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.same_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.type_iff` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.zpair_cases` | `Interna.Fidelidad` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Fidelidad.zpair_comm` | `Interna.Fidelidad` | `Quot.sound`, `propext` |
| `Interna.Final.coh_ne` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Final.exists_reg` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Final.forced_uni` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Final.uni_ext` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.Proves.realize` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.consistent_ERD` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.consistent_ERD_of_UNI` | `Interna.Fuerza` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.consistent_UNI_PC` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.consistent_UNI_of_erdosRelation` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.consistent_not_UNI` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.equiconsistency` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.equiconsistency_UNI_ERD` | `Interna.Fuerza` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.erd_L_of_uni` | `Interna.Fuerza` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.erd_derives_forceable` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.free_L_of_uni` | `Interna.Fuerza` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.not_proves_UNI` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.not_proves_of_consistent` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.not_refutes_UNI` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.not_refutes_UNI_iff` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.not_refutes_of_consistent` | `Interna.Independencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.realize_ERD` | `Interna.Sentencias` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.realize_PC` | `Interna.Equiconsistencia` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.realize_UNI` | `Interna.Sentencias` | `Classical.choice`, `Quot.sound`, `propext` |
| `Interna.relative_consistency` | `Interna.Final` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.exists_large_bounded` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.exists_map_of_const` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.rank_const_of_large_bounded` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.setMapping_limit` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.setMapping_smallCof` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Ascent.setMapping_succ` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.Agrees.compatible` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.Agrees.weaken` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.child_exists` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.chosen_antichain` | `RaylessOrdinals.Cohen` | none |
| `RaylessOrdinals.Cohen.exists_antichain_power` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.exists_meeting` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.exists_meeting_sequence` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.extends_refl` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.extends_trans` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.mk_part_le` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Cohen.positive_power` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.lexp_le_of_lt` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.lexp_lt_of_lt` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.one_lt_ord` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.rankGE_lexp` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.rank_of_setMapping_regular` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.rank_of_setMapping_succ` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.typeLT_lt_lexp` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Descent.typeLT_univ` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Erdos.codeColouring_toFinset` | `RaylessOrdinals.Erdos` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Erdos.countable_lists` | `RaylessOrdinals.Erdos` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Erdos.exists_strictMono_mem` | `RaylessOrdinals.Erdos` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.NormalOn.iUnion` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.NormalOn.insert` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.comp_eq` | `RaylessOrdinals.Forest` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.comp_eq_insert` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.comp_mem` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.Forest.comp_mono` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.Forest.comp_symm` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.Forest.exists_normalOn_biUnion` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.exists_normalOn_comp` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Forest.mem_comp_self` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.Forest.wellFounded_step` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Free.aleph0_lt` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.GoodList.of_append` | `RaylessOrdinals.Jump` | none |
| `RaylessOrdinals.GoodList.of_append_right` | `RaylessOrdinals.Jump` | none |
| `RaylessOrdinals.NoRank.Reach.exists_stage` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.Reach.finitary` | `RaylessOrdinals.NoRank` | `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.Reach.mono` | `RaylessOrdinals.NoRank` | none |
| `RaylessOrdinals.NoRank.countable_reach` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.descend_lt` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.exists_bounded_below` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.exists_list_reach` | `RaylessOrdinals.NoRank` | `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.finite_descend` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.monotone_reachStage` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.rankGE_descend` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NoRank.reachStage_subset_succ` | `RaylessOrdinals.NoRank` | none |
| `RaylessOrdinals.NoRank.stepBelow_lt` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.comp` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.NormalOrder.exists_antichain` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_antichain_sum` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair_of_below` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair_sum` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_tame` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.isIndepSet` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.NormalOrder.ncard_lt` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.rayless` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.thin_family` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.at_omega` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.erdos_hajnal_milner_1970` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.hasPathOrIndepSetOfType_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_ch` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.not_universal_of_ch` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.omega_1_omega_plus_2_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.universal_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.absorb` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.comp` | `RaylessOrdinals.Rank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.const_of_card_le` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.const_of_countable` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.const_self` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.const_succ` | `RaylessOrdinals.Rank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.exists_comp` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.finite` | `RaylessOrdinals.Rank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.mono` | `RaylessOrdinals.Rank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.RankGE.of_finite_fibers` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Rayless.comap` | `RaylessOrdinals.Sums` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Rayless.map` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.mul` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.negative` | `RaylessOrdinals.Graph` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.of_type` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.Apart.symm` | `RaylessOrdinals.Singular` | none |
| `RaylessOrdinals.Singular.Good.congr` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.apart_of_early` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.chosen_congr` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.early_congr` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_answer` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_antichain` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_batch` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_children` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_cofinal_cardinals` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_recursion` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_stage` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_subset_type_eq` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.le_mk_of_opow_le` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.mem_chosen_of_early` | `RaylessOrdinals.Singular` | `propext` |
| `RaylessOrdinals.Singular.mem_rest_or` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.mk_iUnion_le_of_le` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.mk_iUnion_lt_of_lt_cof` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.mk_requests_le` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.mk_shadow_lt` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.not_rel_of_early` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.opow_le_type_diff` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.requests_congr` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.type_univ_set` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.WordCode.below.lastRank_lt` | `RaylessOrdinals.Graph` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.WordCode.below.length_lt` | `RaylessOrdinals.Graph` | `Quot.sound`, `propext` |
| `RaylessOrdinals.WordCode.below.trichotomy` | `RaylessOrdinals.Graph` | `Quot.sound`, `propext` |
| `RaylessOrdinals.WordCode.normalOrder_below` | `RaylessOrdinals.Graph` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.WordCode.thin_image` | `RaylessOrdinals.Graph` | `Quot.sound`, `propext` |
| `RaylessOrdinals.add_opow_add_lt` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.aleph_add_two_le_power` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.aleph_one_power_le` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_ord_opow_le` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_rank_le` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.classification` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.closureSet_mono` | `RaylessOrdinals.Jump` | none |
| `RaylessOrdinals.cohenMA_aleph0` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.countable_closureSet` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_absorb` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_bounded_on_large` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_eq_add_of_mem_CNF` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_expansion` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_graph` | `RaylessOrdinals.Graph` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_injective_mem` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_labels` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_labels_one` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_normalOrder` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_not_rankGE` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_sum_eq` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_unbounded_below` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.expansionCost_lt` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.finite_labels_of_bounded` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.free_iff` | `RaylessOrdinals.FreeSequences` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.free_iff_rankOf` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.free_of_erdos` | `RaylessOrdinals.Erdos` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.free_of_free_succ` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.free_of_universal` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.isSuccLimit_ord_opow` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.jump_of_not_free` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.labelByHeight_eq` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.le_rankOf_const` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.mk_Iio_ix_lt` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.mk_le_mk_ix` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.mul_lt_opow_ord` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.negative_of_ch` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.negative_of_not_free` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.no_descending_seq` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.no_rank_of_free` | `RaylessOrdinals.NoRank` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.notMem_closureSet_of_good` | `RaylessOrdinals.Jump` | `Quot.sound`, `propext` |
| `RaylessOrdinals.not_ch_of_universal` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_free_aleph` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_obstruction_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_rankGE_nat` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_setMapping_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_of_setMapping` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_succ_iff` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_succ_limit_iff` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_eq` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_lt_ord` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_ord` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.one_lt_ord_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_aleph_one_ne_zero` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_opow` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.parallel_antichains` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.pos_of_mem_CNF` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_below` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_below_of_ch` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_lt_threshold` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_ch` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_limit` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_succ` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_type` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_rankOf_of_limit` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_rankOf_of_succ` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_terms` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_cohenMA` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_cohenMA_aleph_one` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_countable` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_finite_exponent` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_free` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_lt_threshold` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_no_rank` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_not_obstruction` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_powers` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_singular` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_opow_iff_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_sum` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_term` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.power_le_succ_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.power_ne_of_universal` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_iff` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_iff_le_rankOf` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_treeValue` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rank_of_setMapping` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.regular_power_le_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.setMapping_of_negative` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.setMapping_of_obstruction` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.singular_power_lt_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.succ_power_le` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.uncountable_ix` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universal_iff_of_free` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universal_of_free_of_cohenMA` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.wellFounded_goodExt` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |

## Negative controls

Both replay checkers rejected an export with the conclusion of `Interna.Equiconsistencia.derives_itp_over` changed to `False`. Mutated SHA-256 `19dc2e47616f7772ca4460323076c3c081bede81df128289ade96caa015adb50`.
Nanoda rejected the original export when permission for `propext` was removed.
33 additional validator tests rejected deliberately invalid evidence or source snippets.

## Recorded commands

| Step | Exit | Elapsed seconds | Peak RSS bytes |
|---|---:|---:|---:|
| [version](version.log) | 0 | 0.067 | 51937280 |
| [export](export.log) | 0 | 20.176 | 5470945280 |
| [inventory](inventory.log) | 0 | 21.810 | 6094307328 |
| [kernel](kernel.log) | 0 | 22.549 | 1104822272 |
| [nanoda](nanoda.log) | 0 | 9.151 | 1343062016 |
| [deny-axiom](deny-axiom.log) | 1 | 0.008 | 4079616 |
| [changed-kernel](changed-kernel.log) | 1 | 20.830 | 1121222656 |
| [changed-nanoda](changed-nanoda.log) | 101 | 5.430 | 1382154240 |
| [complete-export](complete-export.log) | 0 | 7.957 | 5949587456 |
| [complete-kernel](complete-kernel.log) | 0 | 22.247 | 1122926592 |
| [complete-nanoda](complete-nanoda.log) | 0 | 9.925 | 1342750720 |
| [fresh](fresh.log) | 0 | 1337.869 | 4607229952 |
| [ordinary-0001](ordinary-0001.log) | 0 | 42.780 | 4048830464 |
| [ordinary-0002](ordinary-0002.log) | 0 | 42.780 | 4048502784 |
| [ordinary-0003](ordinary-0003.log) | 0 | 42.792 | 4048797696 |
| [ordinary-0004](ordinary-0004.log) | 0 | 42.763 | 4140843008 |
| [ordinary-0005](ordinary-0005.log) | 0 | 42.744 | 4140957696 |
| [ordinary-0006](ordinary-0006.log) | 0 | 42.735 | 4140679168 |
| [ordinary-0007](ordinary-0007.log) | 0 | 56.022 | 3204530176 |
| [ordinary-0008](ordinary-0008.log) | 0 | 56.031 | 3215982592 |
| [ordinary-0009](ordinary-0009.log) | 0 | 56.004 | 3204775936 |
| [ordinary-0010](ordinary-0010.log) | 0 | 21.197 | 5157568512 |
| [ordinary-0011](ordinary-0011.log) | 0 | 21.197 | 5163794432 |
| [ordinary-0012](ordinary-0012.log) | 0 | 21.190 | 5168939008 |

The three negative replay steps have deliberately nonzero exit codes.
Full arguments, timings and stream hashes are recorded in [steps.jsonl](steps.jsonl).
The run does not confer external acceptance, mathematical priority or a prize.
