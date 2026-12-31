# Results, theorems and files

Read at 04:48 UTC on 31 December 2026 from the ledger of the table `infinite-hat-game`.

- **Paper result**: the preprint's theorem that rests on it, or the section whose text names it (empty: in the ledger, not named in the preprint).
- **Status**: `audited` = machine-checked in the table's ledger (built by the site's runner; statement matched by a model of another vendor) with every audit item passed; `machine-checked` = the same, with an audit item still open; `named only` = a theorem the preprint names that has no ledger entry of its own (it is in a file whose other theorems are checked).
- `added` = a theorem in one of the files posted on 31 December 2026 after the ledger was read for the first text of the preprint: built here from the site's stored code with no error and no axiom beyond the three standard ones; when this package was made the site's runner had not yet built it, no model of another vendor had compared its statement with its claim, and it had no ledger entry.
- Every theorem below is also listed in `HatPaper.lean`, which prints its statement and axioms when built.

| Paper result | Lean theorem | File (`LongTable/`) | Ledger entry | Status |
|---|---|---|---|---|
| Theorem: measurable no-signalling models (the one-half bound) | `HatGame.comment_conjecture` | `P_my94vex1_x3mhp3.lean` | `l-my9610fi-q1zp70` | audited |
| Theorem: the one-party condition is not enough | `HatClaimB.model_marginal` | `P_my94qr65_m307cd.lean` | `l-my9610mw-19tu41` | audited |
| Theorem: the one-party condition is not enough | `HatClaimB.prob_all_win` | `P_my94qr65_m307cd.lean` | `l-my9610mw-19tu41` | audited |
| Theorem: the one-party condition is not enough | `HatClaimB.prob_all_lose` | `P_my94qr65_m307cd.lean` | `l-my9610mw-19tu41` | audited |
| Theorem: the one-party condition is not enough | `HatClaimB.onePartyNS_not_sufficient` | `P_my94qr65_m307cd.lean` | `l-my9610mw-19tu41` | audited |
| Proposition: weaker hypotheses | `HatPair.share_tendsto_half_of_pairNS` | `P_my952vmj_8cao4a.lean` | `l-my9610sz-vf5yku` | audited |
| Proposition: weaker hypotheses | `HatPair.model_pairNS` | `P_my952vmj_8cao4a.lean` | `l-my9610sz-vf5yku` | audited |
| Proposition: weaker hypotheses | `HatPair.not_iIndepFun_win` | `P_my952vmj_8cao4a.lean` | `l-my9610sz-vf5yku` | audited |
| Theorem: measurability of the joint law cannot be dropped | `HatChoice.finite_losers` | `P_my94u9qo_ii6b3o.lean` | `l-my9610yn-ifda0d` | audited |
| Theorem: measurability of the joint law cannot be dropped | `HatChoice.representatives_not_nullMeasurable` | `P_my94u9qo_ii6b3o.lean` | `l-my96114m-u3ldk3` | audited |
| Theorem: measurability of the joint law cannot be dropped | `HatChoice.ioMap_not_measurable` | `P_my94u9qo_ii6b3o.lean` | `l-my96114m-u3ldk3` | audited |
| Theorem: measurability of the joint law cannot be dropped | `HatInclusion.family_fails_kernel_holds` | `P_my96g2tc_zmnts3.lean` | `l-my96z66h-x6j5sf` | audited |
| Theorem: measurability of the joint law cannot be dropped | `HatMixed.mixed_models` | `P_my96is9o_n4oh5f.lean` | `l-my96z6eb-jd0pkh` | audited |
| Theorem: independence iff no directed cycle | `R3.H3.independence_iff_acyclic` | `P_my97wjp6_f3xw44.lean` | `l-my99mh3h-p5p7zc` | audited |
| Theorem: almost-sure limit iff bounded mutual sight | `R4.CARD.Qwee.limit_iff_bounded_cliques` | `P_my9asfdl_sb63lk.lean` | `l-my99mh9c-nf81eq` | audited |
| Theorem: mean square | `R4.CARD.X91o.meanSquare_iff` | `P_my9asfxl_sgycg2.lean` | `l-my99mhdx-jwcydg` | audited |
| Theorem: mean square | `R4.CARD.X91o.modelMax_bounds` | `P_my9asfxl_sgycg2.lean` | `l-my99mhdx-jwcydg` | audited |
| Theorem: measurability of the joint law cannot be dropped | `R4.CARD.Pxez.all_players_nonmeasurable` | `P_my9aseur_hrr4d7.lean` | `l-my99mhiz-3v126u` | audited |
| Theorem: almost-sure limit iff bounded mutual sight | `R4.CARD.Pair.share_tendsto_half_pair` | `P_my9asgd2_dc1wu7.lean` | `l-my99mhnq-dwhsr7` | audited |
| Proposition: weaker hypotheses | `HatGame.share_tendsto_half_of_aemeasurable` | `P_my957qjt_zydymg.lean` | `l-my9e1mtl-3odk5c` | audited |
| Section "General sight relations" (named in the text) | `R4.H4.Series.almost_sure_iff_summable` | `P_my9aleup_z4dn34.lean` | `l-my9enll4-gfhj4r` | audited |
| Section "General sight relations" (named in the text) | `R4.H4.Series.all_or_never` | `P_my9aleup_z4dn34.lean` | `l-my9enll4-gfhj4r` | audited |
| Section "General sight relations" (named in the text) | `R4.H4.Blocks.blocks_iff` | `P_my9ar4tm_5r4ypx.lean` | `l-my9enltu-jvmznk` | audited |
| Section "General sight relations" (named in the text) | `R4.H4.Family.meanSquare_without_almostSure` | `P_my9ayqgv_l717zs.lean` | `l-my9enm0q-2ilj7l` | audited |
| Section "General sight relations" (named in the text) | `R4.H4.Family.almostSure_with_unbounded_cliques` | `P_my9ayqgv_l717zs.lean` | `l-my9enm0q-2ilj7l` | audited |
| Section "The hypotheses are needed" (named in the text) | `HatBridge.multiParty_suffices_oneParty_does_not` | `P_my950fyx_3p65ao.lean` | `l-my9g70rm-ujucns` | audited |
| Theorem: the one-party condition is not enough | `HatLadder.multi_pair` | `P_my98s0ws_a7ofvi.lean` | `l-my9g70zr-sp3d38` | audited |
| Theorem: the one-party condition is not enough | `HatLadder.pair_one` | `P_my98s0ws_a7ofvi.lean` | `l-my9g70zr-sp3d38` | audited |
| Theorem: the one-party condition is not enough | `HatLadder.one_not_pair` | `P_my98s0ws_a7ofvi.lean` | `l-my9g70zr-sp3d38` | audited |
| Theorem: the one-party condition is not enough | `HatLadder.pair_not_multi` | `P_my98s0ws_a7ofvi.lean` | `l-my9g70zr-sp3d38` | audited |
| Theorem: which win laws occur | `R3.H3.win_laws_exactly` | `P_my97tcuq_zapemp.lean` | `l-my9m21k2-xb7bty` | audited |
| Section "General sight relations" (named in the text) | `R3.H3.each_model_iff_uniform` | `P_my98s5n6_x59lg2.lean` | `l-my9m21q8-19f3wn` | audited |
|  | `R3.H3L.Enum.exists_block_enumeration_image` | `P_my98jc7c_4pw8n2.lean` | `l-my9m21wz-9hjh7f` | audited |
| Section "Models on hat assignments and boxes on reports" (named in the text) | `R5.H5.Box.exists_law_without_box` | `P_my9k0wuf_6m5cz4.lean` | `l-my9ogkuy-ehvm8b` | audited |
| Section "Models on hat assignments and boxes on reports" (named in the text) | `R5.H5.Box.box_tied_le` | `P_my9k0wuf_6m5cz4.lean` | `l-my9qpt2a-ybprcd` | audited |
| Section "Models on hat assignments and boxes on reports" (named in the text) | `R5.H5.Box.swap_tied` | `P_my9k0wuf_6m5cz4.lean` | `l-my9qpt2a-ybprcd` | audited |
| Section "General sight relations" (named in the text) | `R5.H5.Mutual.no_mutual_criterion` | `P_my9ke92l_5wefrt.lean` | `l-my9qpt8l-dvlx5j` | audited |
|  | `R5.H5L.FullBox.exists_fullBox_of_nested` | `P_my9jruas_ao160t.lean` | `l-my9qptdu-vn4ck1` | audited |
| Theorem: almost-sure limit iff bounded mutual sight | `R5.H5L.BoxLimit.box_limit_iff_bounded_cliques` | `P_mya43dq7_b3gfr3.lean` | `l-my9qptjp-lg2585` | audited |
|  | `R5.H5L.Rank.tensor_all_win` | `P_my9kpo9r_75e4zw.lean` | `l-my9qptot-h84r4m` | audited |
|  | `R5.H5L.Rank.tsees_no_mutual` | `P_my9kpo9r_75e4zw.lean` | `l-my9qptot-h84r4m` | audited |
| Theorem: mean square and 3-colourability | `R6.H6.Max.modelMax_eq_iff` | `P_mya3iv6z_05c4k6.lean` | `l-mya521md-6afduy` | audited |
| Theorem: extension criterion | `R6.H6L.ExtendReader.extendable_iff_no_obstruction` | `P_mya3wjay_3x8x4v.lean` | `l-mya52td3-p4rsqy` | audited |
|  | `R4.H4.Tail.model_tail_le` | `P_my9ahx14_3n3pgf.lean` | `l-mya55c79-975th5` | audited |
|  | `R4.H4L.Blocks.guess_isStrategy` | `P_my9aiipa_e75t5x.lean` | `l-mya55ccm-9t40z9` | audited |
|  | `R4.H4L.Blocks.wins_guess` | `P_my9aiipa_e75t5x.lean` | `l-mya55ccm-9t40z9` | audited |
|  | `R4.H4L.Blocks.good_law` | `P_my9aiipa_e75t5x.lean` | `l-mya55ccm-9t40z9` | audited |
|  | `R4.H4L.Blocks.no_limit_of_fraction` | `P_my9an5ml_m8dn3s.lean` | `l-mya55cia-hcgfdf` | audited |
|  | `R4.H4L.Blocks.slow_blocks_no_limit` | `P_my9an5ml_m8dn3s.lean` | `l-mya55cia-hcgfdf` | audited |
|  | `R4.H4L.Blocks.share_tendsto_half_of_summable` | `P_my9am6z0_oj8ds9.lean` | `l-mya9fssk-ofrob0` | audited |
|  | `R4.H4L.Blocks.share_tendsto_half_of_bounded` | `P_my9am6z0_oj8ds9.lean` | `l-mya9fssk-ofrob0` | audited |
|  | `R4.H4L.Blocks.share_tendsto_half_of_polynomial` | `P_my9am6z0_oj8ds9.lean` | `l-mya9fssk-ofrob0` | audited |
|  | `R4.H4L.Family.not_summable` | `P_my9aub9q_q3de33.lean` | `l-mya9fszh-z1ntjk` | audited |
|  | `R4.H4L.Family.summable` | `P_my9aub9q_q3de33.lean` | `l-mya9fszh-z1ntjk` | audited |
|  | `R3.H3L.Gauss.gauss_sign_mul` | `P_my98v0hb_fneleb.lean` | `l-mya9ft66-ufycm2` | audited |
|  | `R3.H3L.Gauss.gauss_sq` | `P_my98v0hb_fneleb.lean` | `l-mya9ft66-ufycm2` | audited |
|  | `R3.H3L.Gauss.gauss_hyperplane` | `P_my98v0hb_fneleb.lean` | `l-mya9ft66-ufycm2` | audited |
|  | `R4.H4.Law.winnersLaw_not_sightSym` | `P_my9b5uk8_4hy5v6.lean` | `l-mya9ftdp-at150q` | audited |
|  | `R4.H4.Law.equalHats_marginal` | `P_my9b5uk8_4hy5v6.lean` | `l-mya9ftdp-at150q` | audited |
|  | `R4.H4L.Law.equal_hats_not_sightSym` | `P_my9b55bk_m4p9ba.lean` | `l-mya9ftdp-at150q` | audited |
| Theorem: measurability of the joint law cannot be dropped | `R8.COORD.PairFair.exists_fair_pairs_not_aemeasurable` | `P_myatblg7_abrv4k.lean` | `l-mya9ftlk-2uzk1r` | audited |
|  | `R4.H4L.PairWeak.share_tendsto_half_pairMarginals` | `P_my9b0xh9_dfcaeb.lean` | `l-mya9ftsk-akv9tv` | audited |
| Section "General sight relations" (named in the text) | `R3.H3.sq_sum_le` | `P_my984gzr_7yk627.lean` | `l-mya9ftzm-i41zp6` | audited |
|  | `R3.H3L.Theta.theta_sq_le_gramMax` | `P_my9963gd_0j87we.lean` | `l-mya9fue1-ha4yf2` | audited |
|  | `R3.H3L.Theta.gramMax_le_card_mul_theta` | `P_my9963gd_0j87we.lean` | `l-mya9fue1-ha4yf2` | audited |
|  | `R3.H3L.Finite.chain_win_pattern` | `P_my98xroq_cyknx9.lean` | `l-mya9jj4a-6wevop` | audited |
|  | `R3.H3L.Finite.parity_wins_iff` | `P_my98xroq_cyknx9.lean` | `l-mya9jj4a-6wevop` | audited |
|  | `R3.H3L.Finite.parity_half` | `P_my98xroq_cyknx9.lean` | `l-mya9jj4a-6wevop` | audited |
| Theorem: everybody wins and 3-colourability | `R6.H6L.AllWin.quarter_iff_colorable` | `P_mya316qc_uififi.lean` | `l-myadx5c6-mjup64` | audited |
| Section "Finitely many players: values and hardness" (named in the text) | `R6.H6.Star.no_mutual_formula` | `P_mya3ww8b_id2s41.lean` | `l-myadx5k9-lclbby` | audited |
| Theorem: which win laws occur | `R6.H6L.LinSym.same_winLaws_iff` | `P_mya4bbqe_iboo3v.lean` | `l-myadx5sv-b84dlb` | audited |
| Theorem: extension criterion | `R8.H8D.Count.exists_kernel_without_box` | `P_myany8zn_wxdjxa.lean` | `l-myasq0gy-pcp51w` | audited |
| Theorem: extension criterion | `R8.H8D.Family.family_extendable_iff` | `P_myao051j_2yh78e.lean` | `l-myasq0ov-yh1qys` | audited |
| Theorem: extension criterion | `R8.H8F.Cored.kernel_extendable_iff` | `P_myapo2zw_s4jzn7.lean` | `l-myasq0ve-tiyeny` | audited |
| Corollary: the line game extends | `R8.H8F.Cored.chain_kernel_extends` | `P_myapo2zw_s4jzn7.lean` | `l-myasq128-j7rdyw` | audited |
| Corollary: the line game extends | `R8.H8F.Cored.kernel_extends_of_nested` | `P_myapo2zw_s4jzn7.lean` | `l-myasq128-j7rdyw` | audited |
| Theorem: full sight | `R8.H8G.Box.exists_box` | `P_myap8aa4_jbbwj4.lean` | `l-myasq19a-zfmyht` | audited |
| Theorem: full sight | `R8.H8G.Box.box_winLaw` | `P_myap8aa4_jbbwj4.lean` | `l-myasq19a-zfmyht` | audited |
| Theorem: full sight | `R8.H8G.Box.box_noSig_set` | `P_myap8aa4_jbbwj4.lean` | `l-myasq19a-zfmyht` | audited |
| Theorem: extension criterion | `R8.H8A.Bridge.kernel_extends_iff_no_obstruction` | `P_myannp4z_uxtx2v.lean` | `l-myate1xr-js88j9` | audited |
| Theorem: mean square and 3-colourability | `R8.H8C.Gap.modelMax_le_sub_three` | `P_myanrx9v_mzkwoh.lean` | `l-myate25e-bgd9kx` | audited |
| Theorem: mean square and 3-colourability | `R8.H8C.Gap.strategy_attains_iff_colourable` | `P_myanrx9v_mzkwoh.lean` | `l-myate25e-bgd9kx` | audited |
| Theorem: mean square and 3-colourability | `R8.H8C.Gap.approx_decides` | `P_myanrx9v_mzkwoh.lean` | `l-myate2bv-evuqwv` | audited |
| Theorem: full sight | `R8.H8G.Classical.cofinite_win_null` | `P_myape82b_vraaqm.lean` | `l-myaucte7-ubwrdl` | audited |
| Theorem: full sight | `R8.H8G.Classical.box_not_mixture` | `P_myape82b_vraaqm.lean` | `l-myauctqt-e22j35` | audited |
| Theorem: full sight | `R8.H8G.Classical.pair_not_classical` | `P_myape82b_vraaqm.lean` | `l-myaucu3b-dditwn` | audited |
| Theorem: full sight | `R8.H8G.Classical.finite_classical` | `P_myape82b_vraaqm.lean` | `l-myaucufs-tmdl6i` | audited |
| Theorem: full sight | `R8.H8G.Classical.choice_mixture` | `P_myape82b_vraaqm.lean` | `l-myaucuvn-7su8d1` | audited |
| Section "The one-half bound" (named in the text) | `R8.H8E.UnitInterval.pair_share_half` | `P_myao9b4z_2sa34m.lean` | `l-myaucv5h-wc7nsm` | audited |
| Section "The one-half bound" (named in the text) | `R8.H8E.UnitInterval.multi_share_half` | `P_myao9b4z_2sa34m.lean` | `l-myaucv5h-wc7nsm` | audited |
| Theorem: the one-party condition is not enough | `R8.H8E.UnitInterval.oneParty_not_enough` | `P_myao9b4z_2sa34m.lean` | `l-myaucvfj-rr0bj9` | audited |
| Theorem: measurability of the joint law cannot be dropped | `R8.H8E.UnitInterval.family_fails` | `P_myao9b4z_2sa34m.lean` | `l-myaucvqh-neubk2` | audited |
| Theorem: measurability of the joint law cannot be dropped | `R8.H8E.UnitInterval.single_output_measurability_not_enough` | `P_myao9b4z_2sa34m.lean` | `l-myaucw05-4za03j` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Bits.registered_clauses` | `P_myassm69_ocd37k.lean` | `l-myaw7trm-d7a9y2` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Bits.pattern_law` | `P_myassm69_ocd37k.lean` | `l-myaw7tz6-l83fud` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Interval.registered_game` | `P_myat0e8a_jpyhqv.lean` | `l-myaw7u5h-hq3prz` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Interval.pattern_game` | `P_myat0e8a_jpyhqv.lean` | `l-myaw7ucf-1qkq1n` | audited |
| Theorem: the two games correspond | `R8.H8H.Interval.games_agree` | `P_myat0e8a_jpyhqv.lean` | `l-myaw7ujc-lwayvs` | audited |
| Theorem: the two games correspond | `R8.H8H.Interval.volume_uniform` | `P_myat0e8a_jpyhqv.lean` | `l-myaw7ujc-lwayvs` | audited |
| Theorem: the two games correspond | `R8.COORD.Forward.forward_game` | `P_myau7wc4_v34kj8.lean` | `l-myaw7uqn-umupv1` | audited |
| Theorem: the two games correspond | `R8.COORD.Forward.pullback_noSignalling` | `P_myau7wc4_v34kj8.lean` | `l-myaw7uqn-umupv1` | audited |
| Theorem: the two games correspond | `R8.COORD.Forward.real_expansion` | `P_myau7wc4_v34kj8.lean` | `l-myaw7uxc-opq641` | audited |
| Theorem: the two games correspond | `R8.COORD.Forward.real_shift` | `P_myau7wc4_v34kj8.lean` | `l-myaw7uxc-opq641` | audited |
| Theorem: the two games correspond | `R8.COORD.Forward.real_uniform` | `P_myau7wc4_v34kj8.lean` | `l-myaw7uxc-opq641` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Concord.density_bits` | `P_myatzbcr_si0are.lean` | `l-myaw7v43-dsoww4` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Concord.density_game` | `P_myatzbcr_si0are.lean` | `l-myaw7v43-dsoww4` | audited |
|  | `R8.COORD.Concord.orbit_uniform` | `P_myatzbcr_si0are.lean` | `l-myaw7vco-paiejl` | audited |
|  | `R8.COORD.Concord.received_uniform` | `P_myatzbcr_si0are.lean` | `l-myaw7vco-paiejl` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Series.integrable_S_bits` | `P_myawk7ra_ovoj5e.lean` | `l-myayv35k-9q1som` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Series.integrable_S_game` | `P_myawk7ra_ovoj5e.lean` | `l-myayv35k-9q1som` | audited |
| Theorem: the two games correspond | `R8.COORD.Series.ser_hasSum` | `P_myawk7ra_ovoj5e.lean` | `l-myayv3dp-1691ei` | audited |
| Theorem: the two games correspond | `R8.COORD.Series.forward_series` | `P_myawk7ra_ovoj5e.lean` | `l-myayv3dp-1691ei` | audited |
| Theorem: the two games correspond | `R8.COORD.Series.series_noSignalling` | `P_myawk7ra_ovoj5e.lean` | `l-myayv3dp-1691ei` | audited |
| Theorem: the two games correspond | `R8.COORD.Series.registered_series` | `P_myawk7ra_ovoj5e.lean` | `l-myayv3dp-1691ei` | audited |
| Theorem: extension criterion | `R8.COORD.Match.noSig_match` | `P_myaveqwd_l8dq3v.lean` | `l-myayv3ku-7duhx0` | audited |
| Theorem: extension criterion | `R8.COORD.Match.boxNoSig_match` | `P_myaveqwd_l8dq3v.lean` | `l-myayv3ku-7duhx0` | audited |
| Theorem: extension criterion | `R8.COORD.Match.extends_match` | `P_myaveqwd_l8dq3v.lean` | `l-myayv3ku-7duhx0` | audited |
| Theorem: index codes of length two | `R9.I9.Code.colorable_iff_linear_iff_code` | `P_myaw1uy5_uk06f8.lean` | `l-myaz53ph-dmaywx` | audited |
| Theorem: index codes of length two | `R9.I9.Code.colorable_of_code` | `P_myaw1uy5_uk06f8.lean` | `l-myaz53ph-dmaywx` | audited |
| Theorem: index codes of length two | `R9.I9.Code.linear_of_colorable` | `P_myaw1uy5_uk06f8.lean` | `l-myaz53ph-dmaywx` | audited |
| Theorem: index codes of length two | `R9.I9.Code.code_of_linear` | `P_myaw1uy5_uk06f8.lean` | `l-myaz53ph-dmaywx` | audited |
| Theorem: index codes of length two | `R9.I9.Code.strategy_of_code` | `P_myaw1uy5_uk06f8.lean` | `l-myaz5437-aonyts` | audited |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Bits.tail_bound` | `P_myassm69_ocd37k.lean` |  | named only |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Interval.tail_bound` | `P_myat0e8a_jpyhqv.lean` |  | named only |
| Theorem: everybody wins and 3-colourability | `R6.H6L.AllWin.all_win_le_quarter` | `P_mya316qc_uififi.lean` |  | named only |
| Theorem: everybody wins and 3-colourability | `R6.H6L.AllWin.strategy_quarter_iff_colorable` | `P_mya316qc_uififi.lean` |  | named only |
| Theorem: full sight | `R8.H8G.Box.box_hidden_variable` | `P_myap8aa4_jbbwj4.lean` |  | named only |
| Theorem: the one-party condition is not enough | `HatLadder.model_one_not_pair` | `P_my98s0ws_a7ofvi.lean` |  | named only |
| Theorem: the one-party condition is not enough | `R11.H11B.Inputs.model_pair_inputs` | `P_myb2guyb_qhft94.lean` |  | added |
| Theorem: index codes of length two | `R11.H11C.Bip.code_iff_bipartite` | `P_myb2eih9_wmibx8.lean` |  | added |
| Theorem: index codes of length two | `R11.H11C.Bip.linear_iff_bipartite` | `P_myb2eih9_wmibx8.lean` |  | added |
| Theorem: measurable no-signalling models (the one-half bound) | `R11.H11B.History.history_eq` | `P_myb2d0f1_xfbtkn.lean` |  | added |
| Theorem: measurable no-signalling models (the one-half bound) | `R11.H11B.History.tail_bound_numbered` | `P_myb2d0f1_xfbtkn.lean` |  | added |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.H8H.Bits.registered_clauses_tail` | `P_myassm69_ocd37k.lean` |  | named only |
| Theorem: measurable no-signalling models (the one-half bound) | `R11.H11D.FiniteSets.kernel_finite_iff_agreement` | `P_myb2himp_b48b9n.lean` |  | added |
| Theorem: measurable no-signalling models (the one-half bound) | `R11.H11D.FiniteSets.sight_finite_iff_every_set` | `P_myb2himp_b48b9n.lean` |  | added |
| Proposition: weaker hypotheses | `R11.H11D.UnitPairs.pairs_not_independent` | `P_myb2n5l9_h0rkm7.lean` |  | added |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Series.measurable_ser` | `P_myawk7ra_ovoj5e.lean` |  | named only |
| Theorem: measurable no-signalling models (the one-half bound) | `R8.COORD.Series.ser_eq_real` | `P_myawk7ra_ovoj5e.lean` |  | named only |
| Theorem: measurability of the joint law cannot be dropped | `R11.H11D.FairFamily.fair_family_fails` | `P_myb2m78n_3ws446.lean` |  | added |
| Theorem: almost-sure limit iff bounded mutual sight | `R4.CARD.Qwee.chain_comment_conjecture` | `P_my9asfdl_sb63lk.lean` |  | named only |
| Theorem: almost-sure limit iff bounded mutual sight | `R11.H11D.Reports.models_on_hats` | `P_myb2g4i9_smt1dj.lean` |  | added |
| Theorem: mean square | `R11.H11C.Att.modelMax_attained` | `P_myb2jwyq_ttodxn.lean` |  | added |
| Theorem: mean square | `R11.H11C.Att.gramMax_attained` | `P_myb2jwyq_ttodxn.lean` |  | added |
| Theorem: mean square and 3-colourability | `R6.H6.Max.exists_max` | `P_mya3iv6z_05c4k6.lean` |  | named only |
| Theorem: extension criterion | `R11.H11B.Graphs.sees4_obsA` | `P_myb2hdis_l6lb0q.lean` |  | added |
| Corollary: the line game extends | `R11.H11D.Reports.box_of_model` | `P_myb2g4i9_smt1dj.lean` |  | added |
| Corollary: the line game extends | `R11.H11D.Reports.model_of_box` | `P_myb2g4i9_smt1dj.lean` |  | added |
| Theorem: full sight | `R11.H11A.Approx.finite_approximation_box` | `P_myb2m1wr_c2nbng.lean` |  | added |
| Theorem: full sight | `R11.H11A.Approx.finite_approximation` | `P_myb2m1wr_c2nbng.lean` |  | added |
| Theorem: full sight | `R11.H11A.Uniform.no_uniform_approximation` | `P_myb2s9wq_9oci0t.lean` |  | added |
| Theorem: which win laws occur | `R11.H11B.Graphs.arc_deletion` | `P_myb2hdis_l6lb0q.lean` |  | added |

## Ledger claims

The claim of each ledger entry, as the ledger words it.

- `l-my9610fi-q1zp70`: For every measurable model of the infinite hat game with multi-party no-signalling (Eq. (2.1) of arXiv:2604.20756v2), the win indicators are independent fair coins and the share of winners tends to 1/2 almost surely.
- `l-my9610mw-19tu41`: Lean: in the file's model of the hat game each single output is a fair coin for every joint input, and with fair hats all players k >= 1 win with probability 1/2 and all lose with probability 1/2. Some Markov kernel with one-party no-signalling does not have share of winners -> 1/2 almost surely.
- `l-my9610sz-vf5yku`: For a Markov-kernel model, no-signalling for pairs of players already gives share of winners tending to 1/2 almost surely, but not mutually independent win indicators (a parity model).
- `l-my9610yn-ifda0d`: For every choice function, the axiom-of-choice hat strategy leaves only finitely many losers on every hat assignment.
- `l-my96114m-u3ldk3`: No set of representatives of tail equivalence on {0,1}^N is null-measurable for the fair-coin measure, and the axiom-of-choice strategy's input-output map is not measurable.
- `l-my96z66h-x6j5sf`: Lean: some no-signalling family of point-mass laws, measurable neither in the joint input nor a.e. along the hats, gives 'share of winners -> 1/2' probability 0 on every hat assignment. For every no-signalling model measurable in the joint input, with fair hats, the share tends to 1/2 almost surely.
- `l-my96z6eb-jd0pkh`: Lean: choice functions g for tail equivalence exist. For each, the file's mixed models d (half e_0, half e_1) and e (e_j with weight 2^-(j+1)) are no-signalling (Eq. (2.1)); on every hat assignment a.s. only finitely many players lose; the law is measurable neither in the input nor a.e. in the hats.
- `l-my99mh3h-p5p7zc`: Lean: any set of players, any sight relation, fair hats. The win results are independent fair coins for every no-signalling Markov kernel iff the sight relation has no directed cycle; iff they are for every measurable deterministic strategy in which each player uses only seen hats.
- `l-my99mh9c-nf81eq`: Lean: countably infinitely many players, none seeing their own hat. The share of winners tends to 1/2 almost surely for every no-signalling Markov kernel along every enumeration of the players iff the finite sets of mutually seeing players are bounded in size.
- `l-my99mhdx-jwcydg`: Lean: no player sees their own hat; gramMax of #my98x91o-biz2is. For distinct players u_0, u_1, ..., the share of winners tends to 1/2 in mean square for every no-signalling Markov kernel iff gramMax{u_0..u_(n-1)}/n^2 -> 0. For finite A, (2/pi) gramMax(A) <= modelMax(A) <= gramMax(A).
- `l-my99mhiz-3v126u`: Lean: some choice function g (IsChoice of the file) makes, in its strategy HatChoice.guess for players 0, 1, 2, ..., both the event 'player k guesses true' and the event 'player k wins' non-null-measurable for independent fair hats, for every player k.
- `l-my99mhnq-dwhsr7`: Lean: if no player sees their own hat and finite sets of mutually seeing players have at most k members, then for every Markov kernel with no-signalling for sets of at most two players (FlipNoSig2 of #my995ii0-0tbb6k) the share of winners tends to 1/2 a.s. along every sequence of distinct players.
- `l-my9e1mtl-3odk5c`: Lean: a hat-game model (a probability law of outputs per joint input), no-signalling for tail sets of players and with law along the game's inputs a.e. measurable in the hats, equals for a.e. hats a Markov kernel whose win pattern is independent fair coins and whose winning share tends to 1/2 a.s.
- `l-my9enll4-gfhj4r`: Lean: any sight relation, distinct players u_0, u_1, ... The share of winners tends to 1/2 almost surely for every no-signalling Markov kernel iff sum_r dev(r,d) (dev of the file) converges for every d > 0. If it fails for one such kernel, for some such kernel it almost surely does not tend to 1/2.
- `l-my9enltu-jvmznk`: Lean: players carry block labels; distinct players of one block see each other; CycleBreaking holds (file). For distinct players u_0, u_1, ..., the share of winners tends to 1/2 almost surely for every no-signalling Markov kernel iff sum_r 2^(-coverNum(r,d)) converges for every d in (0,1].
- `l-my9enm0q-2ilj7l`: Lean: for the file's slow blocks the largest mean square score sum of the first n players is o(n^2), yet for some no-signalling Markov kernel the share of winners a.s. does not tend to 1/2. For its fast blocks it does a.s. for every such kernel, though sets of mutually seeing players are unbounded.
- `l-my9g70rm-ujucns`: Lean: for a Markov kernel from joint inputs to joint outputs of the hat game, played with fair hats, multi-party no-signalling implies that the share of winners tends to 1/2 almost surely; for some Markov kernel with one-party no-signalling it is not true that the share tends to 1/2 almost surely.
- `l-my9g70zr-sp3d38`: Lean: for kernels from joint inputs to joint outputs of the hat game, multi-party no-signalling implies pair no-signalling, which implies one-party no-signalling. Some Markov kernel is one-party but not pair no-signalling; some is pair but neither tail-set nor multi-party no-signalling.
- `l-my9m21k2-xb7bty`: Lean: any set of players, any sight relation. A probability law on win patterns is the winners' law (fair hats) of some no-signalling Markov kernel iff, for each finite set F of players and each member of F whom no member of F sees, its marginal on F is unchanged if that member's result is reversed.
- `l-my9m21q8-19f3wn`: Lean: distinct players u_0, u_1, ..., fair hats, any sight relation. The mean square of the score sum of the first n players, divided by n^2, tends to 0 for every no-signalling Markov kernel iff its supremum over all such kernels, divided by n^2, tends to 0.
- `l-my9m21wz-9hjh7f`: Lean: V countably infinite, a relation on V with arbitrarily large finite sets whose distinct members are all related. There are a bijective enumeration u of V, disjoint such sets B_k and strictly increasing n_k with B_k among the first n_k elements and n_k - |B_k| <= n_k/4.
- `l-my9ogkuy-ehvm8b`: Lean: players 0-3; 0 sees 1, 2; 1 and 2 see 0, 3; 3 sees none. The file's win law tiedLaw is the win law of some no-signalling Markov kernel on true colourings, but of no Markov kernel on arbitrary reports (one colouring told to each player) with BoxNoSig, restricted to true reports.
- `l-my9qpt2a-ybprcd`: Lean: players and sight as in exists_law_without_box, fair hats. For every no-signalling Markov box on reports, restricted to true reports, the event 'w0 = w1 if player 3 wins, else w0 = w2' on win results w has probability <= 3/4; the file's strategy swap attains 3/4.
- `l-my9qpt8l-dvlx5j`: Lean: players 0, 1, 2, ... No condition C on relations has, for every sight relation without self-sight: the share of winners tends to 1/2 a.s. for all no-signalling Markov kernels iff C holds of 'i and j see each other'. The same holds with no-signalling Markov boxes on arbitrary reports.
- `l-my9qptdu-vn4ck1`: Lean: V finite, the sets of hats any two players see comparable by inclusion. Every no-signalling Markov kernel on true colourings extends to a family of probability laws, one for each joint input (each player's input: any colours for its seen hats), no-signalling for every set of players.
- `l-my9qptjp-lg2585`: Lean: V countably infinite, no player sees their own hat. The finite sets of mutually seeing players are bounded in size iff, for every no-signalling Markov box on reports (BoxNoSig) restricted to true reports and every enumeration of V, the share of winners tends to 1/2 almost surely.
- `l-my9qptot-h84r4m`: Lean: for every t there is a deterministic strategy (each player uses only seen hats) for the 7^t players Fin t -> Fin 7 with the file's sight relation tsees t under which, with fair hats, all players win with probability at least (1/2)^(3^t). No two of these players see each other.
- `l-mya521md-6afduy`: Lean: G a simple graph on a finite V. Players (v,k), k = 0,1,2; (u,j) sees (v,k) iff u != v and not (j = k and u, v adjacent). The supremum over no-signalling Markov kernels (fair hats) of the mean square of the sum of all scores (+1 win, -1 loss) is 3|V|^2 iff G is 3-colourable.
- `l-mya52td3-p4rsqy`: Lean: finitely many players, the file's finite-sum notions (weights, not kernels). Each no-signalling model on true colourings extends to a no-signalling full box iff neither holds: (A) i != j share a hat k misses, k sees one both miss; (B) z sees a hat seen by a, not b, and a hat seen by b, not a.
- `l-mya55c79-975th5`: Lean: b labels the players so that each nonempty finite set with distinct labels has a member no member of the set sees. For every no-signalling Markov kernel (fair hats), finite A and x >= 0: P(|2 #winners in A - |A|| >= x) <= 2 exp(-x^2/(2 sum_k |A_k|^2)), A_k = members of A labelled k.
- `l-mya55ccm-9t40z9`: Lean: players 0, 1, 2, ... in consecutive blocks of sizes b_k > 0. In the file's strategy guess each player uses only the hats of the other members of its block; a block wins or loses together; with fair hats the wins of the blocks are independent fair coins.
- `l-mya55cia-hcgfdf`: Lean: blocks of sizes b_k > 0 and strategy guess of #my9aiipa-e75t5x, fair hats. If for some c > 0 b_k >= c (b_0+...+b_k) for infinitely many k, the share of winners almost surely has no limit. For the file's slowSize this also holds, though b_k/(b_0+...+b_(k-1)) -> 0.
- `l-mya9fssk-ofrob0`: Lean: blocks of sizes b_k > 0 and strategy guess of #my9aiipa-e75t5x, fair hats, s_K = b_0+...+b_(K-1). The share of winners tends to 1/2 a.s. if sum_K exp(-c s_K^2/sum_(k<K) b_k^2) converges for every c > 0; or b_k is bounded; or c1 (k+1)^p <= b_k <= c2 (k+1)^p for some p >= 0, c1 > 0.
- `l-mya9fszh-z1ntjk`: Lean: players 0, 1, 2, ...; the file's label q cuts each [2^r, 2^(r+1)) into blocks of length 2^(r-q(r)). N(r,d) = least number of blocks holding at least d 2^r of its players. sum_r 2^(-N(r,1)) diverges for q = log2 log2 r; sum_r 2^(-N(r,d)) converges for q = log2 r, 0 < d <= 1 (logs floored).
- `l-mya9ft66-ufycm2`: Lean: E a finite-dimensional real inner product space, g standard Gaussian on E, v, w in E. If |v| = 1 then E[sign(<v,g>) <w,g>] = sqrt(2/pi) <v,w> (sign = 1 if positive, else -1). E <w,g>^2 = |w|^2. If v != 0 then P(<v,g> = 0) = 0.
- `l-mya9ftdp-at150q`: Lean: two players who see nothing; one fair coin colours both hats alike, so each hat is fair. If both always guess 'true', the law of the win results is not sight-symmetric (SightSym of #my97tcuq-zapemp).
- `l-mya9ftlk-2uzk1r`: Lean: players 0, 1, 2, ...: there is a family of probability laws of guesses, one for each hat assignment x, such that for every set F of at most two players and every x the marginal on F is that of independent fair coins, and x -> law x is not a.e. measurable for fair hats.
- `l-mya9ftsk-akv9tv`: Lean: no player sees their own hat, mutually seeing finite sets have at most k members, law(x) probability laws of guesses with PairMeas and PairNoSig (file). For distinct players u_0, u_1, ..., for a.e. fair hats x and law(x)-a.e. guesses the share of winners among u_0..u_(n-1) tends to 1/2.
- `l-mya9ftzm-i41zp6`: Lean: s_i random variables with |s_i| = 1, i in V, and E[s_i s_j] = 0 for i != j unless i and j see each other. If mutually seeing subsets of the finite set A have at most k members, then E[(sum of s_i over A)^2] <= 4 |A|^(2 - 2/2^k).
- `l-mya9fue1-ha4yf2`: Lean: any sight relation, finite set A of players. With gramMax of #my98x91o-biz2is and theta(A) = the supremum of the entry sums of positive semidefinite real matrices on A with trace 1 that vanish at distinct players not both seeing each other: theta(A)^2 <= gramMax(A) <= |A| theta(A).
- `l-mya9jj4a-6wevop`: Lean: in every ChainBox n of the file (rational no-signalling box for n players, each seeing the later hats), with uniform hats each win pattern has probability 2^(-n). In the parity strategy with constant c a player wins iff all hats sum to c mod 2; for n > 0 half of the 2^n hat assignments do.
- `l-myadx5c6-mjup64`: Lean: G a simple graph on a finite non-empty V, players V x V x {0,1,2} with the file's sight relation seesW G, fair hats. Some no-signalling Markov kernel on true colourings makes all players win with probability exactly 1/4 iff G is 3-colourable.
- `l-myadx5k9-lclbby`: Lean: five players. No function of the relation 'i and j see each other' gives, for every sight relation without self-sight, the supremum over no-signalling Markov kernels (fair hats) of the mean square of the sum of all five scores.
- `l-myadx5sv-b84dlb`: Lean: any set of players. Two sight relations have the same laws of win patterns (IsWinLaw of the file: fair hats, no-signalling Markov kernels) iff they have the same finite sets of players in which every member is seen by some member.
- `l-myasq0gy-pcp51w`: Lean: any set of players. If (A) i != j see a hat k misses and k sees one both miss, or (B) z, a see a hat b misses and z, b see one a misses, then some no-signalling Markov kernel on true colourings is extended by no no-signalling family of probability laws on reports, measurable or not.
- `l-myasq0ov-yh1qys`: Lean: countably many players. Every no-signalling family of probability laws on true colourings (no measurability asked) is extended by a no-signalling family on reports iff neither holds: (A) i != j see a hat k misses and k sees one both miss; (B) z, a see a hat b misses and z, b see one a misses.
- `l-myasq0ve-tiyeny`: Lean: countably many players. Every no-signalling Markov kernel on true colourings is extended by a no-signalling Markov kernel on reports iff neither holds: (A) i != j see a hat k misses and k sees one both miss; (B) z, a see a hat b misses and z, b see one a misses.
- `l-myasq128-j7rdyw`: Lean: players 0, 1, 2, ..., player j sees every later hat. Every no-signalling Markov kernel on true colourings is extended by a Markov kernel on reports: no-signalling, measurable in the reports, equal to it when all are told the truth. Also for countably many players with nested views.
- `l-myasq19a-zfmyht`: Lean: countably many players, at least one, each seeing every hat but their own. A Markov kernel on reports, no-signalling for every set of players, finite or not, makes, on true reports with fair hats, everybody win with probability 1/2 and everybody lose with probability 1/2.
- `l-myate1xr-js88j9`: Lean: finitely many players, any sight relation. Every no-signalling Markov kernel on true colourings is a no-signalling Markov kernel on reports, read at true reports, iff neither holds: (A) i != j see a hat k misses and k sees one both miss; (B) z, a see a hat b misses and z, b see one a misses.
- `l-myate25e-bgd9kx`: Lean: G a simple graph on a finite set V; players V x {0,1,2}, sight relation seesC G of #mya3iv3m-42kbdh. If G is not 3-colourable, the largest mean square of the summed scores over no-signalling Markov kernels is at most 3|V|^2 - 3. A deterministic strategy attains 3|V|^2 iff G is 3-colourable.
- `l-myate2bv-evuqwv`: Lean: G a simple graph on a finite set V; players V x {0,1,2}, sight relation seesC G of #mya3iv3m-42kbdh; M the largest mean square of the summed scores over no-signalling Markov kernels. A real r with |r - M| < 3/2 has r > 3|V|^2 - 3/2 iff G is 3-colourable.
- `l-myaucte7-ubwrdl`: Lean: infinitely many players, nobody sees their own hat. Rules f(l, x) jointly measurable in shared randomness l (any measure) and hats x, each player using only hats they see: under randomness times fair hats, the event that all but finitely many players win has probability 0.
- `l-myauctqt-e22j35`: Lean: countably infinitely many players, nobody sees their own hat. No rules f(l, x), jointly measurable in shared randomness l (a probability measure) and hats x and using only seen hats, give for almost every colouring x the law that the box of #myap8aa4-jbbwj4 gives on the true report x.
- `l-myaucu3b-dditwn`: Lean: countably infinitely many players, a != b. No probability space of shared randomness with jointly measurable answers g(l, u), h(l, v) gives, for all reports u, v, the joint law that the box of #myap8aa4-jbbwj4 gives to the answers of a and b when b is told v and everybody else u.
- `l-myaucufs-tmdl6i`: Lean: countably many players, at least one, box of #myap8aa4-jbbwj4. For every finite set F of players there is a measurable strategy f using only others' hats, whose opposite is one too, such that on every true report x the guesses of F are f(x) with probability 1/2 and its opposite with 1/2.
- `l-myaucuvn-7su8d1`: Lean: countably infinitely many players, box of #myap8aa4-jbbwj4. Some f, with no guess depending on the player's own hat and f(x) equal to x or its opposite for every x, has: on every true report x the box gives f(x) and its opposite probability 1/2 each. This f is not measurable.
- `l-myaucv5h-wc7nsm`: Lean: the game on [0,1] of #myao9b4z-2sa34m (uniform root, baker's map, players 0, 1, ...). For every Markov kernel with pair no-signalling (PairNS of the file), and for every one with equal marginals on the whole set where two joint inputs agree, the share of winners tends to 1/2 almost surely.
- `l-myaucvfj-rr0bj9`: Lean: the game on [0,1] of #myao9b4z-2sa34m. Some Markov kernel with the one-party condition (OnePartyNS of the file), in which every single output is a fair coin at every joint input, has: at every root the share of winners tends to 1/2 with probability 0, and it does not tend to 1/2 almost surely.
- `l-myaucvqh-neubk2`: Lean: the game on [0,1] of #myao9b4z-2sa34m. Some family of probability laws with equal marginals on the whole agreement set, not measurable in the joint input, has at every root: almost surely all but finitely many players win, and the share of winners tends to 1/2 with probability 0.
- `l-myaucw05-4za03j`: Lean: the game on [0,1] of #myao9b4z-2sa34m. Some family of probability laws with equal marginals on the whole agreement set has every single output a fair coin at every joint input, and at every root the share of winners tends to 1/2 with probability 0.
- `l-myaw7trm-d7a9y2`: Lean: game on bits (player j gets the hats after j; fair hats). For every Markov kernel with equal marginals on the whole agreement set: P(j wins)=1/2, mean wins n/2; S_n a martingale for the earlier wins, steps +-1; P(S_n>=u)<=2exp(-u^2/(2n)), n>=1, u>0; share of winners -> 1/2 a.s.
- `l-myaw7tz6-l83fud`: Lean: game on bits, Markov kernel with equal marginals on the whole agreement set. For every finite set F of players and every pattern of wins and losses on F, the probability of that pattern is 2^(-|F|).
- `l-myaw7u5h-hq3prz`: Lean: game on [0,1]: t uniform, B the baker's map, player k>=1 gets B^k(t), wins when a_k = 2B^(k-1)(t) - B^k(t). For Markov kernels with equal marginals on the whole agreement set: P(k wins)=1/2, mean n/2; S_n a martingale for earlier wins, steps +-1; P(S_n>=u)<=2exp(-u^2/(2n)); share -> 1/2 a.s.
- `l-myaw7ucf-1qkq1n`: Lean: game on [0,1] of #myat0e8a-jpyhqv, Markov kernel with equal marginals on the whole agreement set. Every pattern of wins and losses on a finite set F of players has probability 2^(-|F|).
- `l-myaw7ujc-lwayvs`: Lean: for every t in [0,1], outputs a and j: the input told t j of #myao9b4z-2sa34m is received t (j+1) of #myat0e8a-jpyhqv, and the first file's win condition for j is the second's for player j+1. The measure on [0,1] used, pushed to the reals, is Lebesgue measure restricted to [0,1].
- `l-myaw7uqn-umupv1`: Lean: for each Markov kernel k of the game on [0,1], the game on bits with k pulled back along real (players renumbered) maps under (x,a) -> (real x, a) to the law of the game on [0,1]; a.s. inputs and wins of player j on bits are those of player j+1. The pull-back keeps the agreement-set condition.
- `l-myaw7uxc-opq641`: Lean: the map real of #myao9b4z-2sa34m from bit sequences to [0,1]. For almost every sequence x of fair bits: real x = sum_j x_j/2^(j+1), and for all k the k-th baker's-map iterate of real x is real of x shifted by k. real carries the law of fair bits to Lebesgue measure on [0,1].
- `l-myaw7v43-dsoww4`: Lean: for both games (bits; [0,1]) and every Markov kernel with equal marginals on the whole agreement set: P(|(1/n) sum_{j<n} R_j - 1/2| >= d) <= 2 exp(-2 n d^2) for n >= 1 and d >= 0, where R_j is the indicator that the j-th player wins.
- `l-myaw7vco-paiejl`: Lean: on [0,1] with Lebesgue measure, every baker's-map iterate t -> orbit t n (#myao9b4z-2sa34m) and every player's input t -> received t k, k >= 1 (#myat0e8a-jpyhqv), has the uniform law.
- `l-myayv35k-9q1som`: Lean: in both games (bits; [0,1]) and for every Markov kernel with equal marginals on the whole agreement set, each signed partial sum S_n of the win indicators (S_n = sum over j < n of 2 R_j - 1) is integrable for the law of the game.
- `l-myayv3dp-1691ei`: Lean: ser x = sum_j x_j/2^(j+1) for every bit sequence x. For each Markov kernel k of the [0,1] game, the bits game with k pulled back along ser maps under (x,a) -> (ser x, a) to the law of the [0,1] game; a.s. inputs and wins of player j are those of player j+1. The pull-back keeps no-signalling.
- `l-myayv3ku-7duhx0`: Lean: for the family of laws of a kernel, NoSig and BoxNoSig of #myany8zn-wxdjxa are R3.H3.NoSig and R5.H5.Box.BoxNoSig; Extends of two such families holds iff the kernel on reports is Markov, has BoxNoSig, and its restriction to true reports (onColours) is the kernel on colourings.
- `l-myaz53ph-dmaywx`: Lean: G a simple graph on a finite non-empty V; digraph seesW G of #mya316qc-uififi, player p knowing the hats p sees. G is 3-colourable iff a binary linear index code of length 2 exists iff a binary index code of length 2 exists (single use; linearity not asked).
- `l-myaz5437-aonyts`: Lean: finitely many players, any sight relation. A binary index code of length 2 (single use; player p decodes its own hat from the two bits and the hats p sees) gives a deterministic strategy under which, with fair hats, all players win with probability at least 1/4.
