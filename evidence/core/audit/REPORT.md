# Local verification report

**PASS**

Root `Erdos601`. 180 local modules, 5374 local declarations, 5377 declaration occurrences and 459 target theorems.
Lean and Nanoda accepted the same 17407 declarations in the proof closure.
Full export SHA-256 `8cda476392ccd36cb514009074a082a5c29431ef567d7afb4816a9b17927f09b`.

The generated inventory compares each target type and proof with the compiled environment
up to the normalization described in AUDIT.md.
A second export contains all 5331 project declarations and what they use, 19129 in total.
Lean and Nanoda accepted it. SHA-256 `fa227017f3640bd4fd32b9397a25fe9aa666253cd490dc6d8adb6a90c85d2501`.
16 of the 180 modules were also replayed against their imports, one process each.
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
| `RaylessOrdinals.Clocks.ChainBound.add` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.anti` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.card_le` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.exists_blocks` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.exists_fiber` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.mono` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.nonempty` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.Full.or` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.chainBound_one` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.chainBound_principal` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.chainBound_zero` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.common_witness` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.exists_chainBound` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.exists_children` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.exists_intervals` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.exists_monotone` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.full_of_blocks` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.full_one` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.full_univ` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Clocks.full_zero` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Closure.exists_closed_list` | `RaylessOrdinals.Closure` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Closure.exists_strict_bound` | `RaylessOrdinals.Closure` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Closure.mk_list_Iio_lt` | `RaylessOrdinals.Closure` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.Dominated.mono` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.clock_eq` | `RaylessOrdinals.Domination` | `propext` |
| `RaylessOrdinals.Domination.clock_mono` | `RaylessOrdinals.Domination` | `propext` |
| `RaylessOrdinals.Domination.exists_colouring` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.exists_occurrence` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.exists_predictor` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.exists_selector` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.exists_tables` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.le_clock` | `RaylessOrdinals.Domination` | `propext` |
| `RaylessOrdinals.Domination.ne_univ` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.recode_append` | `RaylessOrdinals.Domination` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Domination.recode_prefix` | `RaylessOrdinals.Domination` | `Quot.sound`, `propext` |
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
| `RaylessOrdinals.Guessing.exists_closed_gt` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_correction` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_family` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_floor` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_gaps` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_gt` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_isLUB` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_ladder` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_recursion` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.exists_ub` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Guessing.nonempty_ix` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.Chain.prefix` | `RaylessOrdinals.EvasionSufficient` | `propext` |
| `RaylessOrdinals.Machine.Chain.shift` | `RaylessOrdinals.EvasionSufficient` | none |
| `RaylessOrdinals.Machine.Chain.succ_ne_nil` | `RaylessOrdinals.EvasionSufficient` | `propext` |
| `RaylessOrdinals.Machine.Low.tag_ne` | `RaylessOrdinals.EvasionSufficient` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.Tree.eq_nil_or` | `RaylessOrdinals.EvasionSufficient` | none |
| `RaylessOrdinals.Machine.Tree.low_of_append` | `RaylessOrdinals.EvasionSufficient` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.Tree.prefix_tag` | `RaylessOrdinals.EvasionSufficient` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.below.eq_of_length_eq` | `RaylessOrdinals.EvasionSufficient` | `propext` |
| `RaylessOrdinals.Machine.below.length_lt` | `RaylessOrdinals.EvasionSufficient` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.below.of_length_lt` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.exists_code` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.exists_predictor` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.exists_tree_append` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.exists_tree_of_prefix` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.exists_tree_step` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.normalOrder_below` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.not_chain_low` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.not_chain_tree` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.run_concat` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Machine.wellFounded_extension` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.NormalOrder.exists_code` | `RaylessOrdinals.EvasionNecessary` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_list` | `RaylessOrdinals.EvasionNecessary` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair_of_below` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_pair_sum` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_stem` | `RaylessOrdinals.EvasionNecessary` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_tame` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.exists_transversal` | `RaylessOrdinals.EvasionNecessary` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.isIndepSet` | `RaylessOrdinals.Forest` | none |
| `RaylessOrdinals.NormalOrder.ncard_lt` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.rayless` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.NormalOrder.thin_family` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.at_omega` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.erdos_601` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.erdos_601.answer_of_lt` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.erdos_601.not_answer_of_ch` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.erdos_hajnal_milner_1970` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.hasPathOrIndepSetOfType_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_ch` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_slaloms` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.not_universal_of_ch` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.omega_1_omega_plus_2_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Official.universal_iff` | `RaylessOrdinals.OfficialStatement` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Forced.all` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Forced.exists_disjoint` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Forced.mono` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Forced.single` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Hits.mono` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Robust.forced` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Robust.forced_step` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Robust.mono` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.Robust.of_union` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.exists_opow_le_Iio` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Pools.opow_succ_le_of_step` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Predictable.ord_mul` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Predictable.pos` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Predictable.setMapping` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.Schedule.exists_interleaved` | `RaylessOrdinals.Schedule` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Schedule.exists_schedule_of_family` | `RaylessOrdinals.Schedule` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Schedule.isLUB_congr` | `RaylessOrdinals.Schedule` | `propext` |
| `RaylessOrdinals.Schedule.play_of_schedule` | `RaylessOrdinals.Schedule` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.Closed.cons` | `RaylessOrdinals.Search` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.Evades.of_block` | `RaylessOrdinals.Search` | `propext` |
| `RaylessOrdinals.Search.NoBranch.block` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.block_apply` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.block_end` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_bound` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_closed_Iio` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_closed_descend` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_closed_null` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_enum` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_pick` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_selector` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_surjective` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.exists_tree` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.marked_append` | `RaylessOrdinals.Search` | `propext` |
| `RaylessOrdinals.Search.mem_marked` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.noBranch_blocks` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.not_evades_blocks` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Search.ofFn_prefix_iff` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.mul` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.negative` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.SetMapping.of_type` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.Apart.symm` | `RaylessOrdinals.Singular` | none |
| `RaylessOrdinals.Singular.Good.congr` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.apart_of_early` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.chosen_congr` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.early_congr` | `RaylessOrdinals.Singular` | `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_antichain` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_batch` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_bounds` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_children` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_cofinal_cardinals` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_stage` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Singular.exists_strict_bound` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.Slalom.below_concat` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Slalom.exists_blocks` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Slalom.exists_bounds` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Slalom.exists_greedy` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Slalom.exists_not_prefix` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.Slalom.exists_words` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.exists_graph` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.exists_rayless` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.exists_sequences` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.exists_sequences_lt_threshold` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.exists_step` | `RaylessOrdinals.UniversalFamily` | `propext` |
| `RaylessOrdinals.UniversalFamily.length_extend` | `RaylessOrdinals.UniversalFamily` | `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.predictable` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.predictable_of_threshold_le` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.UniversalFamily.prefix_extend` | `RaylessOrdinals.UniversalFamily` | `propext` |
| `RaylessOrdinals.add_opow_add_lt` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.aleph_add_two_le_power` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.aleph_one_power_le` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_omega0_add_two_le` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_omega0_opow` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_omega0_opow_le` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_ord_opow_le` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_ord_opow_mul_le` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_rank_le` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.card_threshold_le` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.classification` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.closureSet_mono` | `RaylessOrdinals.Jump` | none |
| `RaylessOrdinals.cohenMA_aleph0` | `RaylessOrdinals.Cohen` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.countable_closureSet` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.dichotomy` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.dichotomy_iff` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.dominated_of_predictable` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.dominated_of_sequences` | `RaylessOrdinals.Domination` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_absorb` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_bounded_on_large` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_chain_bound` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_common_witness` | `RaylessOrdinals.Clocks` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_eq_add_of_mem_CNF` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_expansion` | `RaylessOrdinals.Thinning` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_graph` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_graph_of_sequences` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_guessing` | `RaylessOrdinals.Guessing` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_injective_mem` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_labels` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_labels_one` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_layers` | `RaylessOrdinals.Layers` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_layers_opow` | `RaylessOrdinals.Layers` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_normalOrder` | `RaylessOrdinals.Forest` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_not_rankGE` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_play` | `RaylessOrdinals.Schedule` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_pools` | `RaylessOrdinals.Pools` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_predictable_of_not_positive` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_rayless_of_evasion` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.exists_schedule` | `RaylessOrdinals.Schedule` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.isSuccLimit_threshold` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.not_evades_of_prefix` | `RaylessOrdinals.Slaloms` | `propext` |
| `RaylessOrdinals.not_free_aleph` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_obstruction_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_obstruction_of_lt_limit` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_obstruction_of_lt_succ` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_obstruction_of_small` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_positive_of_predictable` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_positive_ord_mul_of_predictable` | `RaylessOrdinals.EvasionSufficient` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_aleph0` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_cohenMA` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_countable` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_finite` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_lt_limit` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_lt_opow` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_lt_succ` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_lt_threshold` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_of_singular` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_opow_omega0_add_one` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_predictable_threshold_of_cohenMA` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_rankGE_nat` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_rankGE_of_le` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_setMapping_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.not_threshold_of_slaloms` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_of_predictable` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_of_setMapping` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_succ_iff` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.obstruction_succ_limit_iff` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_eq` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_lt_ord` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_ord` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.omega0_opow_ord_add` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.one_lt_ord_aleph_one` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_aleph_one_ne_zero` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_mul_opow_mul` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_mul_sum_opow` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.ord_opow` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.parallel_antichains` | `RaylessOrdinals.Antichains` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.pos_of_mem_CNF` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_below` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_below_of_ch` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_lt_threshold` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_not_predictable` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_ch` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_limit` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_iff_of_not_threshold` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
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
| `RaylessOrdinals.positive_of_lt_limit` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_lt_ord_mul` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_lt_succ` | `RaylessOrdinals.LeastCandidates` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_lt_threshold` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_no_rank` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_not_dominated` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_not_obstruction` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_powers` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_of_singular` | `RaylessOrdinals.Singular` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_opow_iff` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_opow_iff_not_predictable` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_opow_iff_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_opow_ord_add_iff` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_ord_add_of_singular` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_ord_mul_iff` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_sum` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.positive_term` | `RaylessOrdinals.Sums` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.power_le_succ_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.power_ne_of_universal` | `RaylessOrdinals.Threshold` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.predictable_aleph_one_iff` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.predictable_iff_obstruction` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.predictable_of_not_positive` | `RaylessOrdinals.EvasionNecessary` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.predictable_ord_mul_iff` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.predictable_threshold_of_ch` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_iff` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_iff_le_rankOf` | `RaylessOrdinals.SuccessorAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rankGE_treeValue` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.rank_of_setMapping` | `RaylessOrdinals.Descent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.regular_power_le_of_gch` | `RaylessOrdinals.Complete` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.setMapping_of_negative` | `RaylessOrdinals.Criterion` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.setMapping_of_obstruction` | `RaylessOrdinals.Ascent` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.strong_failure` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.succ_power_le` | `RaylessOrdinals.MainAux` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.uncountable_ix` | `RaylessOrdinals.Successor` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_iff_not_threshold` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_of_not_positive` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_of_power_le` | `RaylessOrdinals.UniversalFamily` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_of_predictable` | `RaylessOrdinals.Search` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_of_predictable_any` | `RaylessOrdinals.Dichotomy` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universalFamily_of_slaloms` | `RaylessOrdinals.Slaloms` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universal_iff_not_predictable` | `RaylessOrdinals.Answer` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universal_iff_of_free` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.universal_of_free_of_cohenMA` | `RaylessOrdinals.Main` | `Classical.choice`, `Quot.sound`, `propext` |
| `RaylessOrdinals.wellFounded_goodExt` | `RaylessOrdinals.Jump` | `Classical.choice`, `Quot.sound`, `propext` |

## Negative controls

Both replay checkers rejected an export with the conclusion of `Interna.Equiconsistencia.derives_itp_over` changed to `False`. Mutated SHA-256 `d98fff2c5192d7f7e00e3a6be831b9adfa5354ea6f00b4f9812857530eb5664a`.
Nanoda rejected the original export when permission for `propext` was removed.
33 additional validator tests rejected deliberately invalid evidence or source snippets.

## Recorded commands

| Step | Exit | Elapsed seconds | Peak RSS bytes |
|---|---:|---:|---:|
| [version](version.log) | 0 | 0.044 | 51871744 |
| [export](export.log) | 0 | 26.001 | 5425692672 |
| [inventory](inventory.log) | 0 | 81.039 | 3675815936 |
| [kernel](kernel.log) | 0 | 24.724 | 1121337344 |
| [nanoda](nanoda.log) | 0 | 11.327 | 1256865792 |
| [deny-axiom](deny-axiom.log) | 1 | 0.011 | 3899392 |
| [changed-kernel](changed-kernel.log) | 1 | 23.967 | 1105870848 |
| [changed-nanoda](changed-nanoda.log) | 101 | 6.768 | 1361395712 |
| [complete-export](complete-export.log) | 0 | 106.335 | 3561095168 |
| [complete-kernel](complete-kernel.log) | 0 | 31.410 | 1102004224 |
| [complete-nanoda](complete-nanoda.log) | 0 | 15.190 | 1254850560 |
| [fresh](fresh.log) | 0 | 1930.522 | 4817616896 |
| [ordinary-0001](ordinary-0001.log) | 0 | 35.868 | 4887740416 |
| [ordinary-0002](ordinary-0002.log) | 0 | 35.869 | 4883103744 |
| [ordinary-0003](ordinary-0003.log) | 0 | 35.868 | 4883709952 |
| [ordinary-0004](ordinary-0004.log) | 0 | 35.883 | 4885069824 |
| [ordinary-0005](ordinary-0005.log) | 0 | 35.870 | 4886659072 |
| [ordinary-0006](ordinary-0006.log) | 0 | 90.159 | 3105275904 |
| [ordinary-0007](ordinary-0007.log) | 0 | 90.199 | 3104997376 |
| [ordinary-0008](ordinary-0008.log) | 0 | 90.162 | 3106275328 |
| [ordinary-0009](ordinary-0009.log) | 0 | 90.154 | 3106668544 |
| [ordinary-0010](ordinary-0010.log) | 0 | 90.146 | 3106422784 |
| [ordinary-0011](ordinary-0011.log) | 0 | 212.563 | 2109997056 |
| [ordinary-0012](ordinary-0012.log) | 0 | 212.561 | 2117255168 |
| [ordinary-0013](ordinary-0013.log) | 0 | 212.556 | 2110046208 |
| [ordinary-0014](ordinary-0014.log) | 0 | 212.559 | 2112962560 |
| [ordinary-0015](ordinary-0015.log) | 0 | 212.542 | 2114977792 |
| [ordinary-0016](ordinary-0016.log) | 0 | 117.505 | 2425094144 |

The three negative replay steps have deliberately nonzero exit codes.
Full arguments, timings and stream hashes are recorded in [steps.jsonl](steps.jsonl).
The run does not confer external acceptance, mathematical priority or a prize.
