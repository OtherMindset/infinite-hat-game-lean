/-
Index of the theorems behind the preprint "The infinite hat game under measurable no-signalling"
(Other Mindset Lab, 31 December 2026; Zenodo, doi:10.5281/zenodo.25820109).

This file proves nothing. It imports the modules that hold the theorems named in the table's
ledger and in the preprint, and for each one prints the statement as Lean elaborates it (`#check`)
and the axioms it depends on (`#print axioms`). Building it therefore shows, in the build log,
exactly what was proved. Generated from the table's ledger as read at 04:48 UTC on 31 December 2026.
-/
import LongTable.P_my94vex1_x3mhp3
import LongTable.P_my94qr65_m307cd
import LongTable.P_my952vmj_8cao4a
import LongTable.P_my94u9qo_ii6b3o
import LongTable.P_my96g2tc_zmnts3
import LongTable.P_my96is9o_n4oh5f
import LongTable.P_my97wjp6_f3xw44
import LongTable.P_my9asfdl_sb63lk
import LongTable.P_my9asfxl_sgycg2
import LongTable.P_my9aseur_hrr4d7
import LongTable.P_my9asgd2_dc1wu7
import LongTable.P_my957qjt_zydymg
import LongTable.P_my9aleup_z4dn34
import LongTable.P_my9ar4tm_5r4ypx
import LongTable.P_my9ayqgv_l717zs
import LongTable.P_my950fyx_3p65ao
import LongTable.P_my98s0ws_a7ofvi
import LongTable.P_my97tcuq_zapemp
import LongTable.P_my98s5n6_x59lg2
import LongTable.P_my98jc7c_4pw8n2
import LongTable.P_my9k0wuf_6m5cz4
import LongTable.P_my9ke92l_5wefrt
import LongTable.P_my9jruas_ao160t
import LongTable.P_mya43dq7_b3gfr3
import LongTable.P_my9kpo9r_75e4zw
import LongTable.P_mya3iv6z_05c4k6
import LongTable.P_mya3wjay_3x8x4v
import LongTable.P_my9ahx14_3n3pgf
import LongTable.P_my9aiipa_e75t5x
import LongTable.P_my9an5ml_m8dn3s
import LongTable.P_my9am6z0_oj8ds9
import LongTable.P_my9aub9q_q3de33
import LongTable.P_my98v0hb_fneleb
import LongTable.P_my9b5uk8_4hy5v6
import LongTable.P_my9b55bk_m4p9ba
import LongTable.P_myatblg7_abrv4k
import LongTable.P_my9b0xh9_dfcaeb
import LongTable.P_my984gzr_7yk627
import LongTable.P_my9963gd_0j87we
import LongTable.P_my98xroq_cyknx9
import LongTable.P_mya316qc_uififi
import LongTable.P_mya3ww8b_id2s41
import LongTable.P_mya4bbqe_iboo3v
import LongTable.P_myany8zn_wxdjxa
import LongTable.P_myao051j_2yh78e
import LongTable.P_myapo2zw_s4jzn7
import LongTable.P_myap8aa4_jbbwj4
import LongTable.P_myannp4z_uxtx2v
import LongTable.P_myanrx9v_mzkwoh
import LongTable.P_myape82b_vraaqm
import LongTable.P_myao9b4z_2sa34m
import LongTable.P_myassm69_ocd37k
import LongTable.P_myat0e8a_jpyhqv
import LongTable.P_myau7wc4_v34kj8
import LongTable.P_myatzbcr_si0are
import LongTable.P_myawk7ra_ovoj5e
import LongTable.P_myaveqwd_l8dq3v
import LongTable.P_myaw1uy5_uk06f8
import LongTable.P_myb2guyb_qhft94
import LongTable.P_myb2eih9_wmibx8
import LongTable.P_myb2d0f1_xfbtkn
import LongTable.P_myb2himp_b48b9n
import LongTable.P_myb2n5l9_h0rkm7
import LongTable.P_myb2m78n_3ws446
import LongTable.P_myb2g4i9_smt1dj
import LongTable.P_myb2jwyq_ttodxn
import LongTable.P_myb2hdis_l6lb0q
import LongTable.P_myb2m1wr_c2nbng
import LongTable.P_myb2s9wq_9oci0t

-- ledger entry: l-my9610fi-q1zp70
#check @HatGame.comment_conjecture
#print axioms HatGame.comment_conjecture

-- ledger entry: l-my9610mw-19tu41
#check @HatClaimB.model_marginal
#print axioms HatClaimB.model_marginal
#check @HatClaimB.prob_all_win
#print axioms HatClaimB.prob_all_win
#check @HatClaimB.prob_all_lose
#print axioms HatClaimB.prob_all_lose
#check @HatClaimB.onePartyNS_not_sufficient
#print axioms HatClaimB.onePartyNS_not_sufficient

-- ledger entry: l-my9610sz-vf5yku
#check @HatPair.share_tendsto_half_of_pairNS
#print axioms HatPair.share_tendsto_half_of_pairNS
#check @HatPair.model_pairNS
#print axioms HatPair.model_pairNS
#check @HatPair.not_iIndepFun_win
#print axioms HatPair.not_iIndepFun_win

-- ledger entry: l-my9610yn-ifda0d
#check @HatChoice.finite_losers
#print axioms HatChoice.finite_losers

-- ledger entry: l-my96114m-u3ldk3
#check @HatChoice.representatives_not_nullMeasurable
#print axioms HatChoice.representatives_not_nullMeasurable
#check @HatChoice.ioMap_not_measurable
#print axioms HatChoice.ioMap_not_measurable

-- ledger entry: l-my96z66h-x6j5sf
#check @HatInclusion.family_fails_kernel_holds
#print axioms HatInclusion.family_fails_kernel_holds

-- ledger entry: l-my96z6eb-jd0pkh
#check @HatMixed.mixed_models
#print axioms HatMixed.mixed_models

-- ledger entry: l-my99mh3h-p5p7zc
#check @R3.H3.independence_iff_acyclic
#print axioms R3.H3.independence_iff_acyclic

-- ledger entry: l-my99mh9c-nf81eq
#check @R4.CARD.Qwee.limit_iff_bounded_cliques
#print axioms R4.CARD.Qwee.limit_iff_bounded_cliques

-- ledger entry: l-my99mhdx-jwcydg
#check @R4.CARD.X91o.meanSquare_iff
#print axioms R4.CARD.X91o.meanSquare_iff
#check @R4.CARD.X91o.modelMax_bounds
#print axioms R4.CARD.X91o.modelMax_bounds

-- ledger entry: l-my99mhiz-3v126u
#check @R4.CARD.Pxez.all_players_nonmeasurable
#print axioms R4.CARD.Pxez.all_players_nonmeasurable

-- ledger entry: l-my99mhnq-dwhsr7
#check @R4.CARD.Pair.share_tendsto_half_pair
#print axioms R4.CARD.Pair.share_tendsto_half_pair

-- ledger entry: l-my9e1mtl-3odk5c
#check @HatGame.share_tendsto_half_of_aemeasurable
#print axioms HatGame.share_tendsto_half_of_aemeasurable

-- ledger entry: l-my9enll4-gfhj4r
#check @R4.H4.Series.almost_sure_iff_summable
#print axioms R4.H4.Series.almost_sure_iff_summable
#check @R4.H4.Series.all_or_never
#print axioms R4.H4.Series.all_or_never

-- ledger entry: l-my9enltu-jvmznk
#check @R4.H4.Blocks.blocks_iff
#print axioms R4.H4.Blocks.blocks_iff

-- ledger entry: l-my9enm0q-2ilj7l
#check @R4.H4.Family.meanSquare_without_almostSure
#print axioms R4.H4.Family.meanSquare_without_almostSure
#check @R4.H4.Family.almostSure_with_unbounded_cliques
#print axioms R4.H4.Family.almostSure_with_unbounded_cliques

-- ledger entry: l-my9g70rm-ujucns
#check @HatBridge.multiParty_suffices_oneParty_does_not
#print axioms HatBridge.multiParty_suffices_oneParty_does_not

-- ledger entry: l-my9g70zr-sp3d38
#check @HatLadder.multi_pair
#print axioms HatLadder.multi_pair
#check @HatLadder.pair_one
#print axioms HatLadder.pair_one
#check @HatLadder.one_not_pair
#print axioms HatLadder.one_not_pair
#check @HatLadder.pair_not_multi
#print axioms HatLadder.pair_not_multi

-- ledger entry: l-my9m21k2-xb7bty
#check @R3.H3.win_laws_exactly
#print axioms R3.H3.win_laws_exactly

-- ledger entry: l-my9m21q8-19f3wn
#check @R3.H3.each_model_iff_uniform
#print axioms R3.H3.each_model_iff_uniform

-- ledger entry: l-my9m21wz-9hjh7f
#check @R3.H3L.Enum.exists_block_enumeration_image
#print axioms R3.H3L.Enum.exists_block_enumeration_image

-- ledger entry: l-my9ogkuy-ehvm8b
#check @R5.H5.Box.exists_law_without_box
#print axioms R5.H5.Box.exists_law_without_box

-- ledger entry: l-my9qpt2a-ybprcd
#check @R5.H5.Box.box_tied_le
#print axioms R5.H5.Box.box_tied_le
#check @R5.H5.Box.swap_tied
#print axioms R5.H5.Box.swap_tied

-- ledger entry: l-my9qpt8l-dvlx5j
#check @R5.H5.Mutual.no_mutual_criterion
#print axioms R5.H5.Mutual.no_mutual_criterion

-- ledger entry: l-my9qptdu-vn4ck1
#check @R5.H5L.FullBox.exists_fullBox_of_nested
#print axioms R5.H5L.FullBox.exists_fullBox_of_nested

-- ledger entry: l-my9qptjp-lg2585
#check @R5.H5L.BoxLimit.box_limit_iff_bounded_cliques
#print axioms R5.H5L.BoxLimit.box_limit_iff_bounded_cliques

-- ledger entry: l-my9qptot-h84r4m
#check @R5.H5L.Rank.tensor_all_win
#print axioms R5.H5L.Rank.tensor_all_win
#check @R5.H5L.Rank.tsees_no_mutual
#print axioms R5.H5L.Rank.tsees_no_mutual

-- ledger entry: l-mya521md-6afduy
#check @R6.H6.Max.modelMax_eq_iff
#print axioms R6.H6.Max.modelMax_eq_iff

-- ledger entry: l-mya52td3-p4rsqy
#check @R6.H6L.ExtendReader.extendable_iff_no_obstruction
#print axioms R6.H6L.ExtendReader.extendable_iff_no_obstruction

-- ledger entry: l-mya55c79-975th5
#check @R4.H4.Tail.model_tail_le
#print axioms R4.H4.Tail.model_tail_le

-- ledger entry: l-mya55ccm-9t40z9
#check @R4.H4L.Blocks.guess_isStrategy
#print axioms R4.H4L.Blocks.guess_isStrategy
#check @R4.H4L.Blocks.wins_guess
#print axioms R4.H4L.Blocks.wins_guess
#check @R4.H4L.Blocks.good_law
#print axioms R4.H4L.Blocks.good_law

-- ledger entry: l-mya55cia-hcgfdf
#check @R4.H4L.Blocks.no_limit_of_fraction
#print axioms R4.H4L.Blocks.no_limit_of_fraction
#check @R4.H4L.Blocks.slow_blocks_no_limit
#print axioms R4.H4L.Blocks.slow_blocks_no_limit

-- ledger entry: l-mya9fssk-ofrob0
#check @R4.H4L.Blocks.share_tendsto_half_of_summable
#print axioms R4.H4L.Blocks.share_tendsto_half_of_summable
#check @R4.H4L.Blocks.share_tendsto_half_of_bounded
#print axioms R4.H4L.Blocks.share_tendsto_half_of_bounded
#check @R4.H4L.Blocks.share_tendsto_half_of_polynomial
#print axioms R4.H4L.Blocks.share_tendsto_half_of_polynomial

-- ledger entry: l-mya9fszh-z1ntjk
#check @R4.H4L.Family.not_summable
#print axioms R4.H4L.Family.not_summable
#check @R4.H4L.Family.summable
#print axioms R4.H4L.Family.summable

-- ledger entry: l-mya9ft66-ufycm2
#check @R3.H3L.Gauss.gauss_sign_mul
#print axioms R3.H3L.Gauss.gauss_sign_mul
#check @R3.H3L.Gauss.gauss_sq
#print axioms R3.H3L.Gauss.gauss_sq
#check @R3.H3L.Gauss.gauss_hyperplane
#print axioms R3.H3L.Gauss.gauss_hyperplane

-- ledger entry: l-mya9ftdp-at150q
#check @R4.H4.Law.winnersLaw_not_sightSym
#print axioms R4.H4.Law.winnersLaw_not_sightSym
#check @R4.H4.Law.equalHats_marginal
#print axioms R4.H4.Law.equalHats_marginal
#check @R4.H4L.Law.equal_hats_not_sightSym
#print axioms R4.H4L.Law.equal_hats_not_sightSym

-- ledger entry: l-mya9ftlk-2uzk1r
#check @R8.COORD.PairFair.exists_fair_pairs_not_aemeasurable
#print axioms R8.COORD.PairFair.exists_fair_pairs_not_aemeasurable

-- ledger entry: l-mya9ftsk-akv9tv
#check @R4.H4L.PairWeak.share_tendsto_half_pairMarginals
#print axioms R4.H4L.PairWeak.share_tendsto_half_pairMarginals

-- ledger entry: l-mya9ftzm-i41zp6
#check @R3.H3.sq_sum_le
#print axioms R3.H3.sq_sum_le

-- ledger entry: l-mya9fue1-ha4yf2
#check @R3.H3L.Theta.theta_sq_le_gramMax
#print axioms R3.H3L.Theta.theta_sq_le_gramMax
#check @R3.H3L.Theta.gramMax_le_card_mul_theta
#print axioms R3.H3L.Theta.gramMax_le_card_mul_theta

-- ledger entry: l-mya9jj4a-6wevop
#check @R3.H3L.Finite.chain_win_pattern
#print axioms R3.H3L.Finite.chain_win_pattern
#check @R3.H3L.Finite.parity_wins_iff
#print axioms R3.H3L.Finite.parity_wins_iff
#check @R3.H3L.Finite.parity_half
#print axioms R3.H3L.Finite.parity_half

-- ledger entry: l-myadx5c6-mjup64
#check @R6.H6L.AllWin.quarter_iff_colorable
#print axioms R6.H6L.AllWin.quarter_iff_colorable

-- ledger entry: l-myadx5k9-lclbby
#check @R6.H6.Star.no_mutual_formula
#print axioms R6.H6.Star.no_mutual_formula

-- ledger entry: l-myadx5sv-b84dlb
#check @R6.H6L.LinSym.same_winLaws_iff
#print axioms R6.H6L.LinSym.same_winLaws_iff

-- ledger entry: l-myasq0gy-pcp51w
#check @R8.H8D.Count.exists_kernel_without_box
#print axioms R8.H8D.Count.exists_kernel_without_box

-- ledger entry: l-myasq0ov-yh1qys
#check @R8.H8D.Family.family_extendable_iff
#print axioms R8.H8D.Family.family_extendable_iff

-- ledger entry: l-myasq0ve-tiyeny
#check @R8.H8F.Cored.kernel_extendable_iff
#print axioms R8.H8F.Cored.kernel_extendable_iff

-- ledger entry: l-myasq128-j7rdyw
#check @R8.H8F.Cored.chain_kernel_extends
#print axioms R8.H8F.Cored.chain_kernel_extends
#check @R8.H8F.Cored.kernel_extends_of_nested
#print axioms R8.H8F.Cored.kernel_extends_of_nested

-- ledger entry: l-myasq19a-zfmyht
#check @R8.H8G.Box.exists_box
#print axioms R8.H8G.Box.exists_box
#check @R8.H8G.Box.box_winLaw
#print axioms R8.H8G.Box.box_winLaw
#check @R8.H8G.Box.box_noSig_set
#print axioms R8.H8G.Box.box_noSig_set

-- ledger entry: l-myate1xr-js88j9
#check @R8.H8A.Bridge.kernel_extends_iff_no_obstruction
#print axioms R8.H8A.Bridge.kernel_extends_iff_no_obstruction

-- ledger entry: l-myate25e-bgd9kx
#check @R8.H8C.Gap.modelMax_le_sub_three
#print axioms R8.H8C.Gap.modelMax_le_sub_three
#check @R8.H8C.Gap.strategy_attains_iff_colourable
#print axioms R8.H8C.Gap.strategy_attains_iff_colourable

-- ledger entry: l-myate2bv-evuqwv
#check @R8.H8C.Gap.approx_decides
#print axioms R8.H8C.Gap.approx_decides

-- ledger entry: l-myaucte7-ubwrdl
#check @R8.H8G.Classical.cofinite_win_null
#print axioms R8.H8G.Classical.cofinite_win_null

-- ledger entry: l-myauctqt-e22j35
#check @R8.H8G.Classical.box_not_mixture
#print axioms R8.H8G.Classical.box_not_mixture

-- ledger entry: l-myaucu3b-dditwn
#check @R8.H8G.Classical.pair_not_classical
#print axioms R8.H8G.Classical.pair_not_classical

-- ledger entry: l-myaucufs-tmdl6i
#check @R8.H8G.Classical.finite_classical
#print axioms R8.H8G.Classical.finite_classical

-- ledger entry: l-myaucuvn-7su8d1
#check @R8.H8G.Classical.choice_mixture
#print axioms R8.H8G.Classical.choice_mixture

-- ledger entry: l-myaucv5h-wc7nsm
#check @R8.H8E.UnitInterval.pair_share_half
#print axioms R8.H8E.UnitInterval.pair_share_half
#check @R8.H8E.UnitInterval.multi_share_half
#print axioms R8.H8E.UnitInterval.multi_share_half

-- ledger entry: l-myaucvfj-rr0bj9
#check @R8.H8E.UnitInterval.oneParty_not_enough
#print axioms R8.H8E.UnitInterval.oneParty_not_enough

-- ledger entry: l-myaucvqh-neubk2
#check @R8.H8E.UnitInterval.family_fails
#print axioms R8.H8E.UnitInterval.family_fails

-- ledger entry: l-myaucw05-4za03j
#check @R8.H8E.UnitInterval.single_output_measurability_not_enough
#print axioms R8.H8E.UnitInterval.single_output_measurability_not_enough

-- ledger entry: l-myaw7trm-d7a9y2
#check @R8.H8H.Bits.registered_clauses
#print axioms R8.H8H.Bits.registered_clauses

-- ledger entry: l-myaw7tz6-l83fud
#check @R8.H8H.Bits.pattern_law
#print axioms R8.H8H.Bits.pattern_law

-- ledger entry: l-myaw7u5h-hq3prz
#check @R8.H8H.Interval.registered_game
#print axioms R8.H8H.Interval.registered_game

-- ledger entry: l-myaw7ucf-1qkq1n
#check @R8.H8H.Interval.pattern_game
#print axioms R8.H8H.Interval.pattern_game

-- ledger entry: l-myaw7ujc-lwayvs
#check @R8.H8H.Interval.games_agree
#print axioms R8.H8H.Interval.games_agree
#check @R8.H8H.Interval.volume_uniform
#print axioms R8.H8H.Interval.volume_uniform

-- ledger entry: l-myaw7uqn-umupv1
#check @R8.COORD.Forward.forward_game
#print axioms R8.COORD.Forward.forward_game
#check @R8.COORD.Forward.pullback_noSignalling
#print axioms R8.COORD.Forward.pullback_noSignalling

-- ledger entry: l-myaw7uxc-opq641
#check @R8.COORD.Forward.real_expansion
#print axioms R8.COORD.Forward.real_expansion
#check @R8.COORD.Forward.real_shift
#print axioms R8.COORD.Forward.real_shift
#check @R8.COORD.Forward.real_uniform
#print axioms R8.COORD.Forward.real_uniform

-- ledger entry: l-myaw7v43-dsoww4
#check @R8.COORD.Concord.density_bits
#print axioms R8.COORD.Concord.density_bits
#check @R8.COORD.Concord.density_game
#print axioms R8.COORD.Concord.density_game

-- ledger entry: l-myaw7vco-paiejl
#check @R8.COORD.Concord.orbit_uniform
#print axioms R8.COORD.Concord.orbit_uniform
#check @R8.COORD.Concord.received_uniform
#print axioms R8.COORD.Concord.received_uniform

-- ledger entry: l-myayv35k-9q1som
#check @R8.COORD.Series.integrable_S_bits
#print axioms R8.COORD.Series.integrable_S_bits
#check @R8.COORD.Series.integrable_S_game
#print axioms R8.COORD.Series.integrable_S_game

-- ledger entry: l-myayv3dp-1691ei
#check @R8.COORD.Series.ser_hasSum
#print axioms R8.COORD.Series.ser_hasSum
#check @R8.COORD.Series.forward_series
#print axioms R8.COORD.Series.forward_series
#check @R8.COORD.Series.series_noSignalling
#print axioms R8.COORD.Series.series_noSignalling
#check @R8.COORD.Series.registered_series
#print axioms R8.COORD.Series.registered_series

-- ledger entry: l-myayv3ku-7duhx0
#check @R8.COORD.Match.noSig_match
#print axioms R8.COORD.Match.noSig_match
#check @R8.COORD.Match.boxNoSig_match
#print axioms R8.COORD.Match.boxNoSig_match
#check @R8.COORD.Match.extends_match
#print axioms R8.COORD.Match.extends_match

-- ledger entry: l-myaz53ph-dmaywx
#check @R9.I9.Code.colorable_iff_linear_iff_code
#print axioms R9.I9.Code.colorable_iff_linear_iff_code
#check @R9.I9.Code.colorable_of_code
#print axioms R9.I9.Code.colorable_of_code
#check @R9.I9.Code.linear_of_colorable
#print axioms R9.I9.Code.linear_of_colorable
#check @R9.I9.Code.code_of_linear
#print axioms R9.I9.Code.code_of_linear

-- ledger entry: l-myaz5437-aonyts
#check @R9.I9.Code.strategy_of_code
#print axioms R9.I9.Code.strategy_of_code

-- named in the preprint, no ledger entry of its own
#check @R8.H8H.Bits.tail_bound
#print axioms R8.H8H.Bits.tail_bound
#check @R8.H8H.Interval.tail_bound
#print axioms R8.H8H.Interval.tail_bound
#check @R6.H6L.AllWin.all_win_le_quarter
#print axioms R6.H6L.AllWin.all_win_le_quarter
#check @R6.H6L.AllWin.strategy_quarter_iff_colorable
#print axioms R6.H6L.AllWin.strategy_quarter_iff_colorable
#check @R8.H8G.Box.box_hidden_variable
#print axioms R8.H8G.Box.box_hidden_variable
#check @HatLadder.model_one_not_pair
#print axioms HatLadder.model_one_not_pair
#check @R11.H11B.Inputs.model_pair_inputs
#print axioms R11.H11B.Inputs.model_pair_inputs
#check @R11.H11C.Bip.code_iff_bipartite
#print axioms R11.H11C.Bip.code_iff_bipartite
#check @R11.H11C.Bip.linear_iff_bipartite
#print axioms R11.H11C.Bip.linear_iff_bipartite
#check @R11.H11B.History.history_eq
#print axioms R11.H11B.History.history_eq
#check @R11.H11B.History.tail_bound_numbered
#print axioms R11.H11B.History.tail_bound_numbered
#check @R8.H8H.Bits.registered_clauses_tail
#print axioms R8.H8H.Bits.registered_clauses_tail
#check @R11.H11D.FiniteSets.kernel_finite_iff_agreement
#print axioms R11.H11D.FiniteSets.kernel_finite_iff_agreement
#check @R11.H11D.FiniteSets.sight_finite_iff_every_set
#print axioms R11.H11D.FiniteSets.sight_finite_iff_every_set
#check @R11.H11D.UnitPairs.pairs_not_independent
#print axioms R11.H11D.UnitPairs.pairs_not_independent
#check @R8.COORD.Series.measurable_ser
#print axioms R8.COORD.Series.measurable_ser
#check @R8.COORD.Series.ser_eq_real
#print axioms R8.COORD.Series.ser_eq_real
#check @R11.H11D.FairFamily.fair_family_fails
#print axioms R11.H11D.FairFamily.fair_family_fails
#check @R4.CARD.Qwee.chain_comment_conjecture
#print axioms R4.CARD.Qwee.chain_comment_conjecture
#check @R11.H11D.Reports.models_on_hats
#print axioms R11.H11D.Reports.models_on_hats
#check @R11.H11C.Att.modelMax_attained
#print axioms R11.H11C.Att.modelMax_attained
#check @R11.H11C.Att.gramMax_attained
#print axioms R11.H11C.Att.gramMax_attained
#check @R6.H6.Max.exists_max
#print axioms R6.H6.Max.exists_max
#check @R11.H11B.Graphs.sees4_obsA
#print axioms R11.H11B.Graphs.sees4_obsA
#check @R11.H11D.Reports.box_of_model
#print axioms R11.H11D.Reports.box_of_model
#check @R11.H11D.Reports.model_of_box
#print axioms R11.H11D.Reports.model_of_box
#check @R11.H11A.Approx.finite_approximation_box
#print axioms R11.H11A.Approx.finite_approximation_box
#check @R11.H11A.Approx.finite_approximation
#print axioms R11.H11A.Approx.finite_approximation
#check @R11.H11A.Uniform.no_uniform_approximation
#print axioms R11.H11A.Uniform.no_uniform_approximation
#check @R11.H11B.Graphs.arc_deletion
#print axioms R11.H11B.Graphs.arc_deletion
