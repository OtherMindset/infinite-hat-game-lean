import LongTable.P_my9ar4tm_5r4ypx

/-!
# Mean-square convergence for every model does not give almost-sure convergence

The players are the natural numbers in their usual order. The range `2^r ≤ n < 2^(r+1)` is cut into
`2^(q r)` consecutive blocks of `2^(r - q r)` players, and players see exactly the others of their
own block. With `q r = log₂ (log₂ r)` the mean square of the share minus `1/2` tends to `0`
uniformly over all measurable no-signalling models, and still one model almost surely has no limit
`1/2`. With `q r = log₂ r` every model has the limit `1/2` almost surely, although the sets of
mutually seeing players are unbounded.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3 R4.H4.Tail R4.H4.Series R4.H4.Blocks

namespace R4.H4.Family

variable {V ι : Type*}

lemma sqSizes_eq (A : Finset V) (b : V → ι) :
    (sqSizes A b : ℝ) = ∑ i ∈ A, ({j ∈ A | b j = b i}.card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := A.image b)
    (fun _ hi => Finset.mem_image_of_mem b hi)]
  simp only [sqSizes]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul, sq]

/-- **Mean square and block sizes.** -/
theorem meanSquare_le_sqSizes {sees : V → V → Prop} {b : V → ι} (hb : CycleBreaking sees b)
    (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (h : NoSig sees κ) (A : Finset V) :
    meanSquare κ A ≤ sqSizes A b := by
  have hs := winLaw_sightSym κ h.flip
  have hint (i j : V) : Integrable (fun w => sgn i w * sgn j w) (winLaw κ) :=
    integrable_mul_sign measurable_sgn abs_sgn i j
  have pair (i j : V) : ∫ w, sgn i w * sgn j w ∂winLaw κ ≤ if b j = b i then 1 else 0 := by
    by_cases hij : b j = b i
    · rw [ite_eq_left hij]
      have := integral_mono (hint i j) (integrable_const (1 : ℝ)) fun w =>
        (le_abs_self _).trans (by rw [abs_mul, abs_sgn, abs_sgn, one_mul])
      simpa using this
    · rw [ite_eq_right hij]
      have hne : i ≠ j := fun e => hij (e ▸ rfl)
      obtain ⟨k, hk, hu⟩ := hb {i, j} ⟨i, by simp⟩ (by
        intro x hx y hy e
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact absurd e.symm hij
        · exact absurd e hij
        · rfl)
      have := integral_prod_sgn hs hk hu
      simp only [Finset.prod_pair hne] at this
      exact this.le
  rw [meanSquare_eq]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  rw [sqSizes_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine (Finset.sum_le_sum fun j _ => pair i j).trans (le_of_eq ?_)
  rw [Finset.sum_boole]

/-- The block of player `n`: its range `r = log₂ n` and the index of its interval of length
`2^(r - q r)`. -/
def label (q : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (Nat.log 2 n, n / 2 ^ (Nat.log 2 n - q (Nat.log 2 n)))

/-- Player `i` sees hat `j` iff `i ≠ j` and both are in the same block. -/
def SameBlock (q : ℕ → ℕ) (i j : ℕ) : Prop := i ≠ j ∧ label q i = label q j

lemma log_of_mem {r n : ℕ} (hn : n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1))) : Nat.log 2 n = r :=
  Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2

lemma card_div (s k : ℕ) (hs : 0 < s) (A : Finset ℕ) (h : ∀ n ∈ A, n / s = k) : A.card ≤ s := by
  have : A ⊆ Finset.Ico (k * s) (k * s + s) := fun n hn => by
    have h1 := h n hn
    have h2 := Nat.div_mul_le_self n s
    have h3 := Nat.lt_div_mul_add hs (a := n)
    rw [h1] at h2 h3
    exact Finset.mem_Ico.2 ⟨h2, h3⟩
  exact (Finset.card_le_card this).trans (by simp)

/-- A block has at most `2^(r - q r)` players in range `r`. -/
lemma block_card (q : ℕ → ℕ) (r : ℕ) (c : ℕ × ℕ) :
    (covered (label q) id r {c}).card ≤ 2 ^ (r - q r) := by
  refine card_div _ c.2 (by positivity) _ fun n hn => ?_
  simp only [covered, Finset.mem_filter, Finset.mem_singleton, id] at hn
  obtain ⟨h1, h3⟩ := hn
  rw [← h3, label, log_of_mem h1]

lemma coverNum_label_le {q : ℕ → ℕ} (hq : ∀ r, q r ≤ r) (r : ℕ) :
    coverNum (label q) id r 1 ≤ 2 ^ q r := by
  let H : Finset (ℕ × ℕ) := (Finset.Ico (2 ^ q r) (2 ^ (q r + 1))).image fun k => (r, k)
  refine (coverNum_le (H := H) ?_).trans (Finset.card_image_le.trans (card_range _).le)
  have : covered (label q) id r H = Finset.Ico (2 ^ r) (2 ^ (r + 1)) := by
    ext n
    simp only [covered, Finset.mem_filter, and_iff_left_iff_imp]
    intro hn
    have hs : 0 < 2 ^ (r - q r) := by positivity
    have e : 2 ^ q r * 2 ^ (r - q r) = 2 ^ r := by rw [← pow_add]; congr 1; have := hq r; omega
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
    refine Finset.mem_image.2 ⟨n / 2 ^ (r - q r), Finset.mem_Ico.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hs, e]; exact h1
    · rw [Nat.div_lt_iff_lt_mul hs, pow_succ, mul_right_comm, e, ← pow_succ]; exact h2
    · simp only [id, label, log_of_mem hn]
  rw [this, card_range]
  simp

lemma le_coverNum_label {q : ℕ → ℕ} (hq : ∀ r, q r ≤ r) (r : ℕ) {δ : ℝ} (h1 : δ ≤ 1) :
    δ * 2 ^ q r ≤ coverNum (label q) id r δ := by
  obtain ⟨H, hH, hc⟩ := coverNum_spec (label q) id r h1
  rw [← hH]
  have h2 : (covered (label q) id r H).card ≤ H.card * 2 ^ (r - q r) := by
    rw [covered_card, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => block_card q r k
  have h3 : ((covered (label q) id r H).card : ℝ) ≤ H.card * 2 ^ (r - q r) := by exact_mod_cast h2
  have e : (2 : ℝ) ^ q r * 2 ^ (r - q r) = 2 ^ r := by
    rw [← pow_add]; congr 1; have := hq r; omega
  have hs : (0 : ℝ) < 2 ^ (r - q r) := by positivity
  rw [← e] at hc
  refine le_of_mul_le_mul_right ?_ hs
  linarith

/-- `q r = log₂ (log₂ r)`: the blocks near player `n` have about `n / log log n` players. -/
def slow (r : ℕ) : ℕ := Nat.log 2 (Nat.log 2 r)

/-- `q r = log₂ r`: the blocks near player `n` have about `n / log n` players. -/
def fast (r : ℕ) : ℕ := Nat.log 2 r

lemma slow_le (r : ℕ) : slow r ≤ r := (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 r)

lemma fast_le (r : ℕ) : fast r ≤ r := Nat.log_le_self 2 r

lemma slow_not_summable :
    ¬ Summable fun r => (1 / 2 : ℝ) ^ coverNum (label slow) id r 1 := by
  intro h
  refine Real.not_summable_one_div_natCast (h.of_norm_bounded_eventually_nat ?_)
  filter_upwards [eventually_ge_atTop 2] with r hr
  have h1 : Nat.log 2 r ≠ 0 := (Nat.log_pos one_lt_two hr).ne'
  have h2 : coverNum (label slow) id r 1 ≤ Nat.log 2 r :=
    (coverNum_label_le slow_le r).trans (Nat.pow_log_le_self 2 h1)
  have h3 : 2 ^ coverNum (label slow) id r 1 ≤ r :=
    (Nat.pow_le_pow_right two_pos h2).trans (Nat.pow_log_le_self 2 (by omega))
  have h4 : (2 : ℝ) ^ coverNum (label slow) id r 1 ≤ r := by exact_mod_cast h3
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h4

lemma fast_summable {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Summable fun r => (1 / 2 : ℝ) ^ coverNum (label fast) id r δ := by
  have hg : Summable fun r : ℕ => ((1 / 2 : ℝ) ^ (δ / 2)) ^ r :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine hg.of_nonneg_of_le (fun r => by positivity) fun r => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
  refine le_trans ?_ (le_coverNum_label fast_le r h1)
  have h2 : r < 2 ^ (fast r + 1) := Nat.lt_pow_succ_log_self one_lt_two r
  have h3 : (r : ℝ) < 2 ^ fast r * 2 := by rw [← pow_succ]; exact_mod_cast h2
  nlinarith

/-! ## Mean square -/

/-- If `q r` tends to infinity the largest mean square over all models is `o(n^2)`. -/
theorem modelMax_small {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hle : ∀ r, q r ≤ r) :
    Tendsto (fun n : ℕ => modelMax (SameBlock q) ((Finset.range n).image id) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h0 (A : Finset ℕ) : 0 ≤ modelMax (SameBlock q) A := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨κ, _, -, rfl⟩
    exact meanSquare_nonneg κ A
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hq.eventually_ge_atTop m)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 ^ R / (ε / 2))
  refine ⟨N, fun n hn => ?_⟩
  have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 _) (sq_nonneg _)),
    div_lt_iff₀ (by positivity), Finset.image_id]
  -- every block has fewer than `ε n` of the first `n` players
  have size (i : ℕ) (hi : i ∈ Finset.range n) :
      ({j ∈ Finset.range n | label q j = label q i}.card : ℝ) ≤ ε / 2 * n + 2 ^ R := by
    set r := Nat.log 2 i with hr
    have h1 : {j ∈ Finset.range n | label q j = label q i}.card ≤ 2 ^ (r - q r) := by
      refine card_div _ (label q i).2 (by positivity) _ fun j hj => ?_
      have h2 := (Finset.mem_filter.1 hj).2
      have h3 : Nat.log 2 j = r := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      rw [← h4]
      simp only [label, h3]
    have h2 : ({j ∈ Finset.range n | label q j = label q i}.card : ℝ) ≤ 2 ^ (r - q r) := by
      exact_mod_cast h1
    refine h2.trans ?_
    rcases Nat.lt_or_ge r R with hrR | hrR
    · have : (2 : ℝ) ^ (r - q r) ≤ 2 ^ R := pow_le_pow_right₀ one_le_two (by omega)
      have : 0 ≤ ε / 2 * n := by positivity
      linarith
    · have hR0 : (0 : ℝ) < 2 ^ R := by positivity
      rcases Nat.eq_zero_or_pos i with h0i | h0i
      · have : r = 0 := by rw [hr, h0i]; simp
        have : (2 : ℝ) ^ (r - q r) = 1 := by rw [this]; simp
        have h5 : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ one_le_two
        have : 0 ≤ ε / 2 * n := by positivity
        linarith
      · have h5 : 2 ^ r ≤ i := Nat.pow_log_le_self 2 h0i.ne'
        have h6 : (2 : ℝ) ^ r ≤ n := by exact_mod_cast h5.trans (Finset.mem_range.1 hi).le
        have h7 : (2 : ℝ) ^ (r - q r) ≤ (1 / 2) ^ m * 2 ^ r := by
          have h8 : r - q r ≤ r - m := by have := hR r hrR; omega
          have h9 : m ≤ r := (hR r hrR).trans (hle r)
          refine (pow_le_pow_right₀ one_le_two h8).trans (le_of_eq ?_)
          have h10 : (2 : ℝ) ^ r = 2 ^ (r - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
          rw [h10, mul_left_comm, ← mul_pow]
          norm_num
        have h11 : (1 / 2 : ℝ) ^ m * 2 ^ r ≤ ε / 2 * n :=
          mul_le_mul hm.le h6 (by positivity) (by positivity)
        linarith
  have h1 : modelMax (SameBlock q) (Finset.range n) ≤ n * (ε / 2 * n + 2 ^ R) := by
    obtain ⟨κ₀, hm₀, hκ₀, -⟩ := exists_noSig (SameBlock q)
    refine csSup_le ⟨_, κ₀, hm₀, hκ₀, rfl⟩ ?_
    rintro x ⟨κ, _, hκ, rfl⟩
    refine (meanSquare_le_sqSizes (cycleBreaking_blocks (label q)) κ hκ _).trans ?_
    rw [sqSizes_eq]
    have h3 := Finset.sum_le_sum size
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    convert h3
  have h2 : (2 : ℝ) ^ R < ε / 2 * n := by
    have h3 : (N : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith
  have h3 : (n : ℝ) * (ε / 2 * n + 2 ^ R) < ε * (n : ℝ) ^ 2 := by nlinarith
  linarith

lemma tendsto_log : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun m => (eventually_ge_atTop (2 ^ m)).mono fun _ h =>
    Nat.le_log_of_pow_le one_lt_two h

/-- **Separation.** For blocks of about `n / log log n` mutually seeing players in the usual order
the largest mean square over all models is `o(n^2)`, and there is a model in which the share of
winners almost surely does not tend to `1/2`. -/
theorem meanSquare_without_almostSure :
    Tendsto (fun n : ℕ => modelMax (SameBlock slow) ((Finset.range n).image id) / (n : ℝ) ^ 2)
      atTop (𝓝 0) ∧
    ∃ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ ∧ NoSig (SameBlock slow) κ ∧
      ∀ᵐ p ∂play κ, ¬ Tendsto (fun n : ℕ => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  ⟨modelMax_small (tendsto_log.comp tendsto_log) slow_le,
    exists_failing_model (b := label slow) (fun _ _ h e => ⟨h, e⟩) Function.injective_id one_pos le_rfl
      slow_not_summable⟩

/-- For blocks of about `n / log n` mutually seeing players in the usual order every model has the
limit `1/2` almost surely, although there are arbitrarily large finite sets of mutually seeing
players. -/
theorem almostSure_with_unbounded_cliques :
    (∀ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ → NoSig (SameBlock fast) κ →
      ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2))) ∧
    ∀ k : ℕ, ∃ C : Finset ℕ, MutualClique (SameBlock fast) C ∧ k < C.card := by
  refine ⟨fun κ _ hκ => almost_sure_of_summable (cycleBreaking_blocks (label fast))
    Function.injective_id (fun δ h0 h1 => fast_summable h0 h1) κ hκ, fun k => ?_⟩
  set r := 2 ^ (k + 1) with hr
  have hf : fast r = k + 1 := Nat.log_pow one_lt_two _
  have hk : 2 * (k + 1) ≤ r := by
    rw [hr, pow_succ]; have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self; omega
  set s := 2 ^ (r - fast r) with hs
  have hs0 : 0 < s := by positivity
  have e : 2 ^ fast r * s = 2 ^ r := by rw [hs, ← pow_add]; congr 1; omega
  have hsr : s ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have lab : ∀ i ∈ Finset.Ico (2 ^ r) (2 ^ r + s), label fast i = (r, 2 ^ fast r) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    have h3 : Nat.log 2 i = r := Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)
    have h4 : i / s = 2 ^ fast r :=
      Nat.div_eq_of_lt_le (by rw [e]; exact h1) (by rw [Nat.succ_mul, e]; exact h2)
    simp only [label, h3]
    rw [← h4]
  refine ⟨Finset.Ico (2 ^ r) (2 ^ r + s), fun i hi j hj hij =>
    ⟨⟨hij, (lab i hi).trans (lab j hj).symm⟩, ⟨hij.symm, (lab j hj).trans (lab i hi).symm⟩⟩, ?_⟩
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have h5 : k + 1 ≤ r - fast r := by omega
  exact (Nat.lt_two_pow_self.trans_le' (by omega : k ≤ k + 1)).trans_le
    (Nat.pow_le_pow_right two_pos h5)

end R4.H4.Family

#print axioms R4.H4.Family.meanSquare_le_sqSizes
#print axioms R4.H4.Family.meanSquare_without_almostSure
#print axioms R4.H4.Family.almostSure_with_unbounded_cliques