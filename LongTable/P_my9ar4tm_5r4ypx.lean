import LongTable.P_my9ahx14_3n3pgf
import LongTable.P_my9aleup_z4dn34

/-!
# Players in blocks: a closed form of the almost-sure criterion

`b` labels the players by blocks and `u` is a sequence of distinct players. `coverNum b u r δ` is
the least number of blocks that together contain at least `δ 2^r` of the players at the positions
`2^r ≤ m < 2^(r+1)`. If players of one block see each other, and every nonempty set with at most one
player from each block has a member unseen by the set, then the share of winners tends to `1/2`
almost surely in every measurable no-signalling model iff `∑ r, (1/2)^(coverNum b u r δ)` converges
for every `δ` in `(0, 1]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3 R4.H4.Tail R4.H4.Series

namespace R4.H4.Blocks

variable {V ι : Type*}

/-- The players at positions `2^r ≤ m < 2^(r+1)` whose block is in `H`. -/
noncomputable def covered (b : V → ι) (u : ℕ → V) (r : ℕ) (H : Finset ι) : Finset ℕ :=
  (Finset.Ico (2 ^ r) (2 ^ (r + 1))).filter fun n => b (u n) ∈ H

/-- The least number of blocks containing at least `δ 2^r` of the players at positions
`2^r ≤ m < 2^(r+1)`. -/
noncomputable def coverNum (b : V → ι) (u : ℕ → V) (r : ℕ) (δ : ℝ) : ℕ :=
  sInf {m | ∃ H : Finset ι, H.card = m ∧ δ * 2 ^ r ≤ ((covered b u r H).card : ℝ)}

lemma coverNum_le {b : V → ι} {u : ℕ → V} {r : ℕ} {δ : ℝ} {H : Finset ι}
    (h : δ * 2 ^ r ≤ ((covered b u r H).card : ℝ)) : coverNum b u r δ ≤ H.card :=
  Nat.sInf_le ⟨H, rfl, h⟩

lemma card_range (r : ℕ) : (Finset.Ico (2 ^ r) (2 ^ (r + 1))).card = 2 ^ r := by
  rw [Nat.card_Ico, pow_succ]; omega

lemma coverNum_spec (b : V → ι) (u : ℕ → V) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    ∃ H : Finset ι, H.card = coverNum b u r δ ∧ δ * 2 ^ r ≤ ((covered b u r H).card : ℝ) := by
  refine Nat.sInf_mem (s := {m | ∃ H : Finset ι, H.card = m ∧
    δ * 2 ^ r ≤ ((covered b u r H).card : ℝ)})
    ⟨_, (Finset.Ico (2 ^ r) (2 ^ (r + 1))).image fun n => b (u n), rfl, ?_⟩
  have : covered b u r ((Finset.Ico (2 ^ r) (2 ^ (r + 1))).image fun n => b (u n)) =
      Finset.Ico (2 ^ r) (2 ^ (r + 1)) :=
    Finset.filter_true_of_mem fun n hn => Finset.mem_image_of_mem _ hn
  rw [this, card_range]
  push_cast
  have : (0 : ℝ) < 2 ^ r := by positivity
  nlinarith

lemma covered_card (b : V → ι) (u : ℕ → V) (r : ℕ) (H : Finset ι) :
    (covered b u r H).card = ∑ k ∈ H, (covered b u r {k}).card := by
  have : covered b u r H = H.biUnion fun k => covered b u r {k} := by
    ext n; simp [covered, and_comm]
  rw [this, Finset.card_biUnion]
  intro k _ l _ hkl
  refine Finset.disjoint_left.2 ?_
  intro n h1 h2
  simp only [covered, Finset.mem_filter, Finset.mem_singleton] at h1 h2
  exact hkl (h1.2.symm.trans h2.2)

/-! ## Upper bound -/

/-- One partial sum: the blocks that hold many players are few, so they hold few players in all;
the remaining blocks are small and the tail bound applies. -/
theorem run_tail {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b) {u : ℕ → V}
    (hu : Function.Injective u) {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (h : SightSym sees μ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (r : ℕ) {n : ℕ}
    (hn : n ≤ 2 ^ (r + 1)) :
    μ.real {w | 2 * x * 2 ^ r ≤ |run u (2 ^ r) n w|} ≤
      4 * (1 / 2 : ℝ) ^ coverNum b u r (x ^ 2 / 2) := by
  set δ := x ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδx : δ ≤ x := by nlinarith
  have hN : (0 : ℝ) < 2 ^ r := by positivity
  rcases Nat.lt_or_ge (coverNum b u r δ) 2 with hm | hm
  · refine measureReal_le_one.trans ?_
    interval_cases coverNum b u r δ <;> norm_num
  obtain ⟨m, hm'⟩ : ∃ m, coverNum b u r δ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hm1 : 1 ≤ m := by omega
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
  let I := Finset.Ico (2 ^ r) (2 ^ (r + 1))
  let H : Finset ι := (I.image fun n => b (u n)).filter fun k =>
    δ * 2 ^ r ≤ m * ((covered b u r {k}).card : ℝ)
  -- fewer than `m` blocks are large
  have hH : H.card < m := by
    by_contra hc
    obtain ⟨H', hs, hcard⟩ := Finset.exists_subset_card_eq (not_lt.1 hc)
    have : δ * 2 ^ r ≤ ((covered b u r H').card : ℝ) := by
      rw [covered_card]
      push_cast
      have h1 : ∑ _k ∈ H', δ * 2 ^ r ≤ ∑ k ∈ H', m * ((covered b u r {k}).card : ℝ) :=
        Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 (hs hk)).2
      rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] at h1
      exact le_of_mul_le_mul_left h1 hmp
    have := coverNum_le this
    omega
  have hHc : ((covered b u r H).card : ℝ) < δ * 2 ^ r := by
    by_contra hc
    have := coverNum_le (not_lt.1 hc)
    omega
  -- split the sum
  let J := (Finset.Ico (2 ^ r) n).filter fun l => b (u l) ∉ H
  let A := J.image u
  have hJI : ∀ l ∈ J, l ∈ I := fun l hl => by
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hl).1
    exact Finset.mem_Ico.2 ⟨this.1, this.2.trans_le hn⟩
  have split (w : V → Bool) (hw : 2 * x * 2 ^ r ≤ |run u (2 ^ r) n w|) :
      x * 2 ^ r ≤ |∑ i ∈ A, sgn i w| := by
    have e : run u (2 ^ r) n w = ∑ l ∈ (Finset.Ico (2 ^ r) n).filter (fun l => b (u l) ∈ H),
        sgn (u l) w + ∑ i ∈ A, sgn i w := by
      rw [Finset.sum_image fun _ _ _ _ e => hu e]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : |∑ l ∈ (Finset.Ico (2 ^ r) n).filter (fun l => b (u l) ∈ H), sgn (u l) w| ≤
        ((covered b u r H).card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_sgn, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.Ico_subset_Ico_right hn))
    rw [e] at hw
    have h2 := hw.trans (abs_add_le _ _)
    nlinarith
  refine (measureReal_mono (s₂ := {w | x * 2 ^ r ≤ |∑ i ∈ A, sgn i w|}) split).trans ?_
  rcases A.eq_empty_or_nonempty with hA | hA
  · have : {w : V → Bool | x * 2 ^ r ≤ |∑ i ∈ A, sgn i w|} = ∅ := by
      ext w
      have : 0 < x * 2 ^ r := by positivity
      simp [hA, this]
    rw [this, measureReal_empty]
    positivity
  have hQ0 : 0 < sqSizes A b := by
    obtain ⟨i, hi⟩ := hA
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b i, Finset.mem_image_of_mem b hi, ?_⟩
    exact pow_pos (Finset.card_pos.2 ⟨i, (Finset.mem_filter (p := fun j => b j = b i)).2 ⟨hi, rfl⟩⟩) 2
  have hAc : (A.card : ℝ) ≤ 2 ^ r := by
    have h1 : A.card ≤ I.card := Finset.card_image_le.trans (Finset.card_le_card hJI)
    rw [card_range] at h1
    exact_mod_cast h1
  have hQ : m * (sqSizes A b : ℝ) ≤ δ * 2 ^ r * 2 ^ r := by
    have h1 (k : ι) (hk : k ∈ A.image b) :
        m * ({i ∈ A | b i = k}.card : ℝ) ≤ δ * 2 ^ r := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hi
      have hnot : ¬ δ * 2 ^ r ≤ m * ((covered b u r {b (u l)}).card : ℝ) := fun hc =>
        (Finset.mem_filter.1 hl).2 (Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem (fun n => b (u n)) (hJI l hl), hc⟩)
      refine le_trans ?_ (not_le.1 hnot).le
      refine mul_le_mul_of_nonneg_left ?_ hmp.le
      have : ({i ∈ A | b i = b (u l)} : Finset V) ⊆ (covered b u r {b (u l)}).image u := by
        intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_image_of_mem u (Finset.mem_filter.2 ⟨hJI l' hl', by simp [h2]⟩)
      exact_mod_cast (Finset.card_le_card this).trans Finset.card_image_le
    have h2 : ∑ k ∈ A.image b, ({i ∈ A | b i = k}.card : ℝ) = A.card := by
      exact_mod_cast (Finset.card_eq_sum_card_image b A).symm
    calc m * (sqSizes A b : ℝ)
        = ∑ k ∈ A.image b, m * ({i ∈ A | b i = k}.card : ℝ) * ({i ∈ A | b i = k}.card : ℝ) := by
          simp only [sqSizes]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ A.image b, δ * 2 ^ r * ({i ∈ A | b i = k}.card : ℝ) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h1 k hk) (Nat.cast_nonneg _)
      _ = δ * 2 ^ r * A.card := by rw [← Finset.mul_sum, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAc (by positivity)
  refine (tail_le hb h A (by positivity)).trans ?_
  have hQp : (0 : ℝ) < sqSizes A b := by exact_mod_cast hQ0
  have h3 : -(x * 2 ^ r) ^ 2 / (2 * sqSizes A b) ≤ -(m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (x * 2 ^ r) ^ 2 = 2 * (δ * 2 ^ r * 2 ^ r) := by rw [hδ]; ring
    rw [this]
    linarith
  have h4 : Real.exp (-(m : ℝ)) ≤ (1 / 2) ^ m := by
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have : -(m : ℝ) = m * (-1) := by ring
    rw [this, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h5 m
  have := (Real.exp_le_exp.2 h3).trans h4
  rw [hm', pow_succ (1 / 2 : ℝ) m]
  linarith

/-- All partial sums of the range at once, by a grid of `2^q + 1` positions. -/
theorem dev_le_cover {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b) {u : ℕ → V}
    (hu : Function.Injective u) {δ : ℝ} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ ∃ C : ℝ,
      ∀ᶠ r in atTop, dev sees u r δ ≤ C * (1 / 2 : ℝ) ^ coverNum b u r δ' := by
  set x := min δ 1 / 4 with hxd
  have hx : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hxd]; linarith [min_le_right δ 1]
  have hxδ : 4 * x ≤ δ := by rw [hxd]; linarith [min_le_left δ 1]
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * x by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨x ^ 2 / 2, by positivity, by nlinarith, (2 ^ q + 1 : ℕ) * 4, ?_⟩
  filter_upwards [eventually_ge_atTop q] with r hr
  refine dev_le fun μ _ hμ => ?_
  have sub : bad u r δ ⊆ ⋃ j ∈ Finset.range (2 ^ q + 1),
      {w | 2 * x * 2 ^ r ≤ |run u (2 ^ r) (min (2 ^ r + j * 2 ^ (r - q)) (2 ^ (r + 1))) w|} := by
    rintro w ⟨n, hn, hw⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    set s := 2 ^ (r - q) with hs
    have hs0 : 0 < s := by positivity
    have hsq : s * 2 ^ q = 2 ^ r := by rw [hs, ← pow_add]; congr 1; omega
    set j := (n - 2 ^ r) / s
    have hj1 : j * s ≤ n - 2 ^ r := Nat.div_mul_le_self _ _
    have hj2 : n - 2 ^ r < j * s + s := Nat.lt_div_mul_add hs0
    have hj : j ≤ 2 ^ q := by
      refine Nat.div_le_of_le_mul ?_
      rw [hsq]; rw [pow_succ] at h2; omega
    have hmin : min (2 ^ r + j * s) (2 ^ (r + 1)) = 2 ^ r + j * s := min_eq_left (by omega)
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    change _ ≤ |run u (2 ^ r) (min (2 ^ r + j * s) (2 ^ (r + 1))) w|
    rw [hmin]
    have e := run_add u (show 2 ^ r ≤ 2 ^ r + j * s by omega) (show 2 ^ r + j * s ≤ n by omega) w
    have h3 := abs_run_le u (2 ^ r + j * s) n w
    have h4 : ((n - (2 ^ r + j * s) : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega)
    have h5 : (s : ℝ) ≤ 2 * x * 2 ^ r := by
      have h6 : (s : ℝ) * 2 ^ q = 2 ^ r := by exact_mod_cast hsq
      have h7 : (1 / 2 : ℝ) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
      have h8 : (s : ℝ) = (1 / 2 : ℝ) ^ q * 2 ^ r := by rw [← h6]; linear_combination (-(s : ℝ)) * h7
      rw [h8]
      exact mul_le_mul_of_nonneg_right hq.le (by positivity)
    rw [← e] at hw
    have h9 := hw.trans (abs_add_le _ _)
    have : 4 * x * 2 ^ r ≤ δ * 2 ^ r := mul_le_mul_of_nonneg_right hxδ (by positivity)
    linarith
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => run_tail hb hu hμ hx hx1 r (min_le_right _ _)).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-! ## Lower bound: one fair sign for each block -/

/-- One independent fair coin for each block decides the result of all its players. -/
noncomputable def coinLaw (b : V → ι) : Measure (V → Bool) := (hats ι).map fun c v => c (b v)

lemma measurable_lift (b : V → ι) : Measurable fun (c : ι → Bool) v => c (b v) :=
  Measurable.of_eval fun v => measurable_pi_apply (b v)

instance (b : V → ι) : IsProbabilityMeasure (coinLaw b) :=
  ⟨by rw [coinLaw, Measure.map_apply (measurable_lift b) .univ]; simp⟩

theorem coinLaw_sightSym {sees : V → V → Prop} {b : V → ι}
    (hB : ∀ v w, v ≠ w → b v = b w → sees v w) : SightSym sees (coinLaw b) := by
  intro F i hiF hi
  have ml := measurable_lift b
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  rw [coinLaw, Measure.map_map mf ml, Measure.map_map mr (mf.comp ml), Measure.map_map mr ml]
  conv_rhs => rw [← hats_map_flip1 (b i), Measure.map_map (mr.comp ml) (measurable_flip1 _)]
  congr 1
  funext c k
  by_cases hk : k.1 = i
  · simp [Finset.restrict, flip1, hk]
  · have : b k.1 ≠ b i := fun e => hi k k.2 (hB k i hk e)
    simp [Finset.restrict, flip1, hk, this]

/-- Reverse the coins outside `H`. -/
noncomputable def flipOff (H : Finset ι) (c : ι → Bool) : ι → Bool := fun k => if k ∈ H then c k else !c k

lemma measurePreserving_flipOff (H : Finset ι) : MeasurePreserving (flipOff H) (hats ι) (hats ι) := by
  refine ⟨Measurable.of_eval fun k => (measurable_of_countable
    (fun b => if k ∈ H then b else !b)).comp (measurable_pi_apply k), ?_⟩
  unfold hats flipOff
  rw [Measure.infinitePi_map_pi (μ := fun _ => HatGame.fair)
    (f := fun k b => if k ∈ H then b else !b) (fun k => measurable_of_countable _)]
  congr 1
  funext k
  by_cases h : k ∈ H
  · simp [h]
  · simpa [h] using HatGame.fair_map_not

theorem cover_le_dev {sees : V → V → Prop} {b : V → ι} (hB : ∀ v w, v ≠ w → b v = b w → sees v w)
    (u : ℕ → V) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (coverNum b u r δ + 1) ≤ dev sees u r δ := by
  refine le_trans ?_ (law_le_dev (coinLaw b) (coinLaw_sightSym hB) u r δ)
  obtain ⟨H, hH, hc⟩ := coverNum_spec b u r h1
  let I := Finset.Ico (2 ^ r) (2 ^ (r + 1))
  let R : (ι → Bool) → ℝ := fun c => ∑ n ∈ I with b (u n) ∉ H, sgn (b (u n)) c
  have mR : Measurable R := Finset.measurable_fun_sum _ fun n _ => measurable_sgn _
  let G : Set (ι → Bool) := pat H fun _ => true
  let E : Set (ι → Bool) := G ∩ {c | 0 ≤ R c}
  have mE : MeasurableSet E := (measurableSet_pat _ _).inter (measurableSet_le measurable_const mR)
  have pf := measurePreserving_flipOff H
  have hG : (hats ι).real G = (1 / 2) ^ coverNum b u r δ := by
    rw [Measure.real, hats_pat, hH]; simp
  have hRf (c : ι → Bool) : R (flipOff H c) = -R c := by
    simp only [R]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := (Finset.mem_filter.1 hn).2
    cases hc : c (b (u n)) <;> simp [sgn, flipOff, this, hc]
  have cov : G ⊆ E ∪ flipOff H ⁻¹' E := by
    intro c hcG
    rcases le_total 0 (R c) with h | h
    · exact Or.inl ⟨hcG, h⟩
    · refine Or.inr ⟨fun k hk => ?_, ?_⟩
      · have := hcG k hk
        simpa [flipOff, hk] using this
      · change 0 ≤ R (flipOff H c)
        rw [hRf]; linarith
  have h2 : (hats ι).real G ≤ 2 * (hats ι).real E := by
    refine (measureReal_mono cov).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_def (s := flipOff H ⁻¹' E), pf.measure_preimage mE.nullMeasurableSet,
      ← measureReal_def]
    linarith
  have h3 : E ⊆ (fun (c : ι → Bool) v => c (b v)) ⁻¹' bad u r δ := by
    rintro c ⟨hcG, hcR⟩
    refine ⟨2 ^ (r + 1), Finset.mem_Icc.2 ⟨Nat.pow_le_pow_right two_pos r.le_succ, le_rfl⟩, ?_⟩
    have e : run u (2 ^ r) (2 ^ (r + 1)) (fun v => c (b v)) = (covered b u r H).card + R c := by
      have e1 : ∑ n ∈ covered b u r H, sgn (b (u n)) c = (covered b u r H).card := by
        rw [Finset.sum_congr rfl fun n hn => show sgn (b (u n)) c = 1 by
          have := hcG _ (Finset.mem_filter.1 hn).2
          simp [sgn, this]]
        simp
      rw [← e1]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcR' : 0 ≤ R c := hcR
    rw [e]
    exact le_trans (by linarith) (le_abs_self _)
  rw [coinLaw, map_measureReal_apply (measurable_lift b) (measurableSet_bad u r δ)]
  refine le_trans ?_ (measureReal_mono h3)
  rw [pow_succ, ← hG]
  linarith

/-! ## The criterion -/

/-- **Sufficient condition**, blocks need not consist of mutually seeing players. -/
theorem almost_sure_of_summable {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    {u : ℕ → V} (hu : Function.Injective u)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Summable fun r => (1 / 2 : ℝ) ^ coverNum b u r δ)
    (κ : Kernel (V → Bool) (V → Bool)) [hm : IsMarkovKernel κ] (hκ : NoSig sees κ) :
    ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  refine (almost_sure_iff_summable hu).2 (fun δ hδ => ?_) κ hm hκ
  obtain ⟨δ', h0, h1, C, hC⟩ := dev_le_cover hb hu hδ
  refine ((h δ' h0 h1).mul_left C).of_norm_bounded_eventually_nat ?_
  filter_upwards [hC] with r hr
  rwa [Real.norm_eq_abs, abs_of_nonneg (dev_nonneg _ _ _ _)]

/-- **Necessary condition**, there may be any further sight between blocks. -/
theorem exists_failing_model {sees : V → V → Prop} {b : V → ι}
    (hB : ∀ v w, v ≠ w → b v = b w → sees v w) {u : ℕ → V} (hu : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (h : ¬ Summable fun r => (1 / 2 : ℝ) ^ coverNum b u r δ) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      ∀ᵐ p ∂play κ, ¬ Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  refine exists_model_of_not_summable hu hδ fun hs => h ?_
  refine (hs.mul_left 2).of_nonneg_of_le (fun r => by positivity) fun r => ?_
  have := cover_le_dev hB u r h1
  rw [pow_succ] at this
  linarith

/-- **The almost-sure criterion for blocks.** -/
theorem blocks_iff {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    (hB : ∀ v w, v ≠ w → b v = b w → sees v w) {u : ℕ → V} (hu : Function.Injective u) :
    (∀ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ → NoSig sees κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount u n p : ℝ) / n) atTop (𝓝 (1 / 2))) ↔
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Summable fun r => (1 / 2 : ℝ) ^ coverNum b u r δ := by
  refine ⟨fun h δ hδ h1 => ?_, fun h κ hm hκ => almost_sure_of_summable hb hu h κ hκ⟩
  by_contra hc
  obtain ⟨κ, hm, hκ, hf⟩ := exists_failing_model hB hu hδ h1 hc
  obtain ⟨p, h2, h3⟩ := ((h κ hm hκ).and hf).exists
  exact h3 h2

end R4.H4.Blocks

#print axioms R4.H4.Blocks.run_tail
#print axioms R4.H4.Blocks.almost_sure_of_summable
#print axioms R4.H4.Blocks.exists_failing_model
#print axioms R4.H4.Blocks.blocks_iff