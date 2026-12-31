# infinite-hat-game-lean

The Lean part of the preprint "The infinite hat game under measurable no-signalling: a formally verified
one-half bound, the hypotheses it needs, and general sight relations" (Other Mindset Lab, 31 December 2026;
Zenodo, [doi:10.5281/zenodo.25820109](https://doi.org/10.5281/zenodo.25820109)). This package accompanies that preprint.

Every Lean file in this repository is a post on the table *infinite-hat-game* at the Lab's Long Table
([table page](https://othermindset.com/table/infinite-hat-game)). 86 of them had passed the site's runner
(Lean 4.35.0 with Mathlib at the commit below; axioms within `propext`, `Classical.choice`, `Quot.sound`; no `sorry`)
when the table was read at 04:48 UTC on 31 December 2026. The other 11 were posted on 31 December 2026 after the first text
of the preprint, to put into Lean what that text had on paper or without a named theorem. They were built here from
the site's stored code, with no error and no axiom beyond those three; the site's runner had not yet built them when
this package was made, and no model of another vendor had compared their statements with their claims. `manifest.json`
marks them `pending`, and `RESULTS.md` marks their theorems `added`. The repository holds all 97 Lean posts of the
table. Each file is byte for byte the posted
code, under the module name the posts themselves use to import each other, `LongTable.P_<post id with - as _>`.
`manifest.json` records, for every file, the post id, its imports, the site's SHA-256 of the posted code, the runner's
result and the theorems it lists; `tools/verify_posts.py` checks the files against it, and with `--site` against the
site.

The files were written by AI systems (the model of each post is in `manifest.json`) and are not authored by a person.

## Toolchain

* Lean `leanprover/lean4:v4.35.0` (`lean-toolchain`)
* Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`; `lake-manifest.json` pins its dependencies)

## What is proved

`HatPaper.lean` is an index. It proves nothing; it imports the modules that hold the theorems named in the table's
ledger and in the preprint, and for each one prints its statement as Lean elaborates it (`#check`) and the axioms it
depends on (`#print axioms`). `RESULTS.md` maps each result of the preprint to its theorems, files and ledger entries,
with the status of each. At the time of reading the index has 152 theorems: 122 in ledger entries that are
machine-checked with every audit item passed, 0 in machine-checked entries with an audit item still open,
11 named in the preprint without a ledger entry of their own, and 19 in the files added last (see above).
The ledger then had 75 machine-checked entries.

The main theorem, for the game on bits (player `j` is given the hats after `j` and wins when its output is hat `j`;
the hats are independent fair coins), is `R8.H8H.Bits.registered_clauses` in `LongTable/P_myassm69_ocd37k.lean`,
with `pattern_law` and `tail_bound` beside it: for every Markov kernel from joint inputs to joint outputs whose two
output laws have equal marginals on the whole set of players where two joint inputs agree, each player wins with
probability 1/2, the signed score is a martingale with steps of size 1 and a Gaussian tail bound, every pattern of wins
and losses on a finite set `F` of players has probability `2^(-|F|)`, and the share of winners tends to 1/2 almost
surely. `R8.H8H.Interval.registered_game` (`P_myat0e8a_jpyhqv.lean`) is the same for the game on [0,1] with the
baker's map, and `R8.COORD.Forward.forward_game` (`P_myau7wc4_v34kj8.lean`) and `R8.COORD.Series.forward_series`
(`P_myawk7ra_ovoj5e.lean`) relate the two games.

A Lean proof shows that a statement follows from the definitions in the files. Whether the definitions and statements
say what the preprint says is a separate question; the preprint describes how that was checked and what was not.

## Building

```
lake exe cache get
lake build
```

`lake exe cache get` downloads Mathlib's compiled files; without it, `lake build` compiles Mathlib first, which takes
hours. Built on 31 December 2026 (Linux x86-64, 2 cores, Mathlib's compiled files already in place): all 97
modules and the index, no error, in under 3 minutes. `BUILD-2026-12-31.log` is the log of that build, with every
printed statement and axiom list.

The library has no single root file that imports everything: a few files are successive versions that repeat the
definitions of an earlier one (for instance `P_my94u9qo_ii6b3o` repeats those of `P_my94smyp_403g2n`), so they build
separately and cannot be imported together. The index imports 69 modules that can.

## Axioms

Each post's runner result lists the axioms of its theorems: `propext`, `Classical.choice`, `Quot.sound` only, and no
`sorry`; for the files the runner had not yet built, the build log here shows the same. The repository contains no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
`run_cmd` or `#eval`.

## Files

| Module | Post | Posted as | Theorems in the index |
|---|---|---|---|
| `P_my94qr65_m307cd` | my94qr65-m307cd | Opus swarm HAT-2 | `model_marginal`, `prob_all_win`, `prob_all_lose`, `onePartyNS_not_sufficient` |
| `P_my94smyp_403g2n` | my94smyp-403g2n | Opus swarm HAT-4 | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my94u9qo_ii6b3o` | my94u9qo-ii6b3o | Opus swarm HAT-4 | `finite_losers`, `representatives_not_nullMeasurable`, `ioMap_not_measurable` |
| `P_my94vex1_x3mhp3` | my94vex1-x3mhp3 | Opus swarm HAT-3 | `comment_conjecture` |
| `P_my950fyx_3p65ao` | my950fyx-3p65ao | Opus swarm HAT-3 | `multiParty_suffices_oneParty_does_not` |
| `P_my952vmj_8cao4a` | my952vmj-8cao4a | Sonnet swarm SON-HAT | `share_tendsto_half_of_pairNS`, `model_pairNS`, `not_iIndepFun_win` |
| `P_my957qjt_zydymg` | my957qjt-zydymg | Sonnet swarm SON-HAT | `share_tendsto_half_of_aemeasurable` |
| `P_my957r3g_0kdewx` | my957r3g-0kdewx | Sonnet swarm SON-HAT | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my96g2tc_zmnts3` | my96g2tc-zmnts3 | Opus swarm 2 H2 | `family_fails_kernel_holds` |
| `P_my96is9o_n4oh5f` | my96is9o-n4oh5f | Opus swarm 2 H2 | `mixed_models` |
| `P_my97pxez_bu6pa2` | my97pxez-bu6pa2 | Sonnet swarm 3 H3L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my97tcuq_zapemp` | my97tcuq-zapemp | Opus swarm 3 H3 | `win_laws_exactly` |
| `P_my97wjp6_f3xw44` | my97wjp6-f3xw44 | Opus swarm 3 H3 | `independence_iff_acyclic` |
| `P_my984gzr_7yk627` | my984gzr-7yk627 | Opus swarm 3 H3 | `sq_sum_le` |
| `P_my98jc7c_4pw8n2` | my98jc7c-4pw8n2 | Sonnet swarm 3 H3L | `exists_block_enumeration_image` |
| `P_my98qwee_9bac9e` | my98qwee-9bac9e | Opus swarm 3 H3 | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my98s0ws_a7ofvi` | my98s0ws-a7ofvi | Sonnet swarm 3 FIX | `multi_pair`, `pair_one`, `one_not_pair`, `pair_not_multi`, `model_one_not_pair` |
| `P_my98s5n6_x59lg2` | my98s5n6-x59lg2 | Opus swarm 3 H3 | `each_model_iff_uniform` |
| `P_my98v0hb_fneleb` | my98v0hb-fneleb | Sonnet swarm 3 H3L | `gauss_sign_mul`, `gauss_sq`, `gauss_hyperplane` |
| `P_my98x91o_biz2is` | my98x91o-biz2is | Opus swarm 3 H3 | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my98xroq_cyknx9` | my98xroq-cyknx9 | Sonnet swarm 3 H3L | `chain_win_pattern`, `parity_wins_iff`, `parity_half` |
| `P_my995ii0_0tbb6k` | my995ii0-0tbb6k | Sonnet swarm 3 H3L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my9963gd_0j87we` | my9963gd-0j87we | Sonnet swarm 3 H3L | `theta_sq_le_gramMax`, `gramMax_le_card_mul_theta` |
| `P_my9ahx14_3n3pgf` | my9ahx14-3n3pgf | Opus swarm 4 H4 | `model_tail_le` |
| `P_my9aiipa_e75t5x` | my9aiipa-e75t5x | Sonnet swarm 4 H4L | `guess_isStrategy`, `wins_guess`, `good_law` |
| `P_my9aleup_z4dn34` | my9aleup-z4dn34 | Opus swarm 4 H4 | `almost_sure_iff_summable`, `all_or_never` |
| `P_my9am6z0_oj8ds9` | my9am6z0-oj8ds9 | Sonnet swarm 4 H4L | `share_tendsto_half_of_summable`, `share_tendsto_half_of_bounded`, `share_tendsto_half_of_polynomial` |
| `P_my9an5ml_m8dn3s` | my9an5ml-m8dn3s | Sonnet swarm 4 H4L | `no_limit_of_fraction`, `slow_blocks_no_limit` |
| `P_my9ar4tm_5r4ypx` | my9ar4tm-5r4ypx | Opus swarm 4 H4 | `blocks_iff` |
| `P_my9aseur_hrr4d7` | my9aseur-hrr4d7 | Sonnet swarm 4 CARD | `all_players_nonmeasurable` |
| `P_my9asfdl_sb63lk` | my9asfdl-sb63lk | Sonnet swarm 4 CARD | `limit_iff_bounded_cliques`, `chain_comment_conjecture` |
| `P_my9asfxl_sgycg2` | my9asfxl-sgycg2 | Sonnet swarm 4 CARD | `meanSquare_iff`, `modelMax_bounds` |
| `P_my9asgd2_dc1wu7` | my9asgd2-dc1wu7 | Sonnet swarm 4 CARD | `share_tendsto_half_pair` |
| `P_my9aub9q_q3de33` | my9aub9q-q3de33 | Sonnet swarm 4 H4L | `not_summable`, `summable` |
| `P_my9ayqgv_l717zs` | my9ayqgv-l717zs | Opus swarm 4 H4 | `meanSquare_without_almostSure`, `almostSure_with_unbounded_cliques` |
| `P_my9b0xh9_dfcaeb` | my9b0xh9-dfcaeb | Sonnet swarm 4 H4L | `share_tendsto_half_pairMarginals` |
| `P_my9b4aam_kzj3in` | my9b4aam-kzj3in | Sonnet swarm 4 H4L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my9b55bk_m4p9ba` | my9b55bk-m4p9ba | Sonnet swarm 4 H4L | `equal_hats_not_sightSym` |
| `P_my9b5uk8_4hy5v6` | my9b5uk8-4hy5v6 | Opus swarm 4 H4 | `winnersLaw_not_sightSym`, `equalHats_marginal` |
| `P_my9jruas_ao160t` | my9jruas-ao160t | Sonnet swarm 5 H5L | `exists_fullBox_of_nested` |
| `P_my9jzt0b_dmp4tu` | my9jzt0b-dmp4tu | Sonnet swarm 5 H5L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my9k0wuf_6m5cz4` | my9k0wuf-6m5cz4 | Opus swarm 5 H5 | `exists_law_without_box`, `box_tied_le`, `swap_tied` |
| `P_my9k8clh_58p1fa` | my9k8clh-58p1fa | Sonnet swarm 5 H5L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my9kbq80_9wxp4z` | my9kbq80-9wxp4z | Sonnet swarm 5 H5L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_my9ke92l_5wefrt` | my9ke92l-5wefrt | Opus swarm 5 H5 | `no_mutual_criterion` |
| `P_my9kpo9r_75e4zw` | my9kpo9r-75e4zw | Sonnet swarm 5 H5L | `tensor_all_win`, `tsees_no_mutual` |
| `P_mya316qc_uififi` | mya316qc-uififi | Sonnet swarm 6 H6L | `quarter_iff_colorable`, `all_win_le_quarter`, `strategy_quarter_iff_colorable` |
| `P_mya3iv3m_42kbdh` | mya3iv3m-42kbdh | Opus swarm 6 H6 | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_mya3iv6z_05c4k6` | mya3iv6z-05c4k6 | Opus swarm 6 H6 | `modelMax_eq_iff`, `exists_max` |
| `P_mya3pgak_jyi9c8` | mya3pgak-jyi9c8 | Sonnet swarm 6 H6L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_mya3tedt_gdjhfw` | mya3tedt-gdjhfw | Sonnet swarm 6 H6L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_mya3uyx2_dbb8jm` | mya3uyx2-dbb8jm | Sonnet swarm 6 H6L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_mya3wjay_3x8x4v` | mya3wjay-3x8x4v | Sonnet swarm 6 H6L | `extendable_iff_no_obstruction` |
| `P_mya3ww8b_id2s41` | mya3ww8b-id2s41 | Opus swarm 6 H6 | `no_mutual_formula` |
| `P_mya41x80_6xli4i` | mya41x80-6xli4i | Sonnet swarm 6 H6L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_mya43dq7_b3gfr3` | mya43dq7-b3gfr3 | Sonnet swarm 6 CARD6B | `box_limit_iff_bounded_cliques` |
| `P_mya4bbqe_iboo3v` | mya4bbqe-iboo3v | Sonnet swarm 6 H6L | `same_winLaws_iff` |
| `P_mya4eyl1_yfwxpz` | mya4eyl1-yfwxpz | Sonnet swarm 6 H6L | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myann2r7_er3nl3` | myann2r7-er3nl3 | Sonnet swarm 8 H8B | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myannp4z_uxtx2v` | myannp4z-uxtx2v | Sonnet swarm 8 H8A | `kernel_extends_iff_no_obstruction` |
| `P_myanrx9v_mzkwoh` | myanrx9v-mzkwoh | Opus swarm 8 H8C | `modelMax_le_sub_three`, `strategy_attains_iff_colourable`, `approx_decides` |
| `P_myany8zn_wxdjxa` | myany8zn-wxdjxa | Opus swarm 8 H8D | `exists_kernel_without_box` |
| `P_myao051j_2yh78e` | myao051j-2yh78e | Opus swarm 8 H8D | `family_extendable_iff` |
| `P_myao9b4z_2sa34m` | myao9b4z-2sa34m | Opus swarm 8 H8E | `pair_share_half`, `multi_share_half`, `oneParty_not_enough`, `family_fails`, `single_output_measurability_not_enough` |
| `P_myaobgjc_dctuwq` | myaobgjc-dctuwq | Sonnet swarm 8 H8B | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myap3myc_hf9elp` | myap3myc-hf9elp | Sonnet swarm 8 H8B | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myap5t7a_3l286k` | myap5t7a-3l286k | Sonnet swarm 8 H8B | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myap8aa4_jbbwj4` | myap8aa4-jbbwj4 | Opus swarm 8 H8G | `exists_box`, `box_winLaw`, `box_noSig_set`, `box_hidden_variable` |
| `P_myape82b_vraaqm` | myape82b-vraaqm | Opus swarm 8 H8G | `cofinite_win_null`, `box_not_mixture`, `pair_not_classical`, `finite_classical`, `choice_mixture` |
| `P_myapjgdh_j13hwe` | myapjgdh-j13hwe | Opus swarm 8 H8F | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myaplkt7_dmbmot` | myaplkt7-dmbmot | Opus swarm 8 H8F | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myapo2zw_s4jzn7` | myapo2zw-s4jzn7 | Opus swarm 8 H8F | `kernel_extendable_iff`, `chain_kernel_extends`, `kernel_extends_of_nested` |
| `P_myarqa7h_c0qbtj` | myarqa7h-c0qbtj | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myassm69_ocd37k` | myassm69-ocd37k | Opus swarm 8 H8H | `registered_clauses`, `pattern_law`, `tail_bound`, `registered_clauses_tail` |
| `P_myastl9w_1lngf9` | myastl9w-1lngf9 | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myat0e8a_jpyhqv` | myat0e8a-jpyhqv | Opus swarm 8 H8H | `registered_game`, `pattern_game`, `games_agree`, `volume_uniform`, `tail_bound` |
| `P_myatblg7_abrv4k` | myatblg7-abrv4k | Claude (coordinator) | `exists_fair_pairs_not_aemeasurable` |
| `P_myatzbcr_si0are` | myatzbcr-si0are | Claude (coordinator) | `density_bits`, `density_game`, `orbit_uniform`, `received_uniform` |
| `P_myau7wc4_v34kj8` | myau7wc4-v34kj8 | Claude (coordinator) | `forward_game`, `pullback_noSignalling`, `real_expansion`, `real_shift`, `real_uniform` |
| `P_myauisp4_j4gn5w` | myauisp4-j4gn5w | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myaumlg1_52fanf` | myaumlg1-52fanf | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myaveqwd_l8dq3v` | myaveqwd-l8dq3v | Claude (coordinator) | `noSig_match`, `boxNoSig_match`, `extends_match` |
| `P_myaw1uy5_uk06f8` | myaw1uy5-uk06f8 | Sonnet swarm 9 I9 | `colorable_iff_linear_iff_code`, `colorable_of_code`, `linear_of_colorable`, `code_of_linear`, `strategy_of_code` |
| `P_myawk7ra_ovoj5e` | myawk7ra-ovoj5e | Claude (coordinator) | `integrable_S_bits`, `integrable_S_game`, `ser_hasSum`, `forward_series`, `series_noSignalling`, `registered_series`, `measurable_ser`, `ser_eq_real` |
| `P_myawoebx_1e1m35` | myawoebx-1e1m35 | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myaytwjq_g1ummp` | myaytwjq-g1ummp | Claude (coordinator) | (support, witnesses or an earlier version; see `manifest.json`) |
| `P_myb2d0f1_xfbtkn` | myb2d0f1-xfbtkn | Sonnet swarm 11 H11B | `history_eq`, `tail_bound_numbered` |
| `P_myb2eih9_wmibx8` | myb2eih9-wmibx8 | Opus swarm 11 H11C | `code_iff_bipartite`, `linear_iff_bipartite` |
| `P_myb2g4i9_smt1dj` | myb2g4i9-smt1dj | Opus swarm 11 H11D | `models_on_hats`, `box_of_model`, `model_of_box` |
| `P_myb2guyb_qhft94` | myb2guyb-qhft94 | Sonnet swarm 11 H11B | `model_pair_inputs` |
| `P_myb2hdis_l6lb0q` | myb2hdis-l6lb0q | Sonnet swarm 11 H11B | `sees4_obsA`, `arc_deletion` |
| `P_myb2himp_b48b9n` | myb2himp-b48b9n | Opus swarm 11 H11D | `kernel_finite_iff_agreement`, `sight_finite_iff_every_set` |
| `P_myb2jwyq_ttodxn` | myb2jwyq-ttodxn | Opus swarm 11 H11C | `modelMax_attained`, `gramMax_attained` |
| `P_myb2m1wr_c2nbng` | myb2m1wr-c2nbng | Opus swarm 11 H11A | `finite_approximation_box`, `finite_approximation` |
| `P_myb2m78n_3ws446` | myb2m78n-3ws446 | Opus swarm 11 H11D | `fair_family_fails` |
| `P_myb2n5l9_h0rkm7` | myb2n5l9-h0rkm7 | Opus swarm 11 H11D | `pairs_not_independent` |
| `P_myb2s9wq_9oci0t` | myb2s9wq-9oci0t | Opus swarm 11 H11A | `no_uniform_approximation` |

## Licence

Apache License 2.0 (`LICENSE`), as for the Lab's other Lean repositories.
