import LongTable.P_my9ar4tm_5r4ypx
import LongTable.P_my9k0wuf_6m5cz4

/-!
# Mutual sight does not decide the almost-sure limit

Two sight relations on the players `0, 1, 2, …`. In both, players see each other mutually exactly when
they lie in one of the cells: the range `2^r ≤ n < 2^(r+1)` is cut into `7^(q r)` residue classes,
`q r = log₃ log₂ r`. In `flat` there is no other sight. In `twisted` there is also one-way sight
between cells, given by a tensor power of a matrix of `F₂`-rank `3` on the seven points of the Fano
plane. For `flat` the share of winners tends to `1/2` almost surely in every no-signalling model; for
`twisted` some deterministic strategy almost surely has no limit `1/2`. The reason: with one-way
sight all `7^q` cells win together with probability at least `2^(-3^q)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3 R4.H4.Tail R4.H4.Series R4.H4.Blocks R5.H5.Box

namespace R5.H5.Mutual

/-! ## The matrix on seven points -/

/-- Bit `s` of the nonzero vector `a + 1` of `F₂³`. -/
def gm (a : Fin 7) (s : Fin 3) : Bool := (a.1 + 1).testBit s.1

/-- Seven linear forms on `F₂³`. -/
def dm (a : Fin 7) (s : Fin 3) : Bool := (![1, 3, 6, 7, 4, 5, 2] a : ℕ).testBit s.1

/-- Number of common ones: its parity is the value of the form `b` at the vector `a`. -/
def cm (a b : Fin 7) : ℕ := (Finset.univ.filter fun s => gm a s = true ∧ dm b s = true).card

lemma cm_self : ∀ a, Odd (cm a a) := by decide

lemma cm_antisymm : ∀ a b, Odd (cm a b) → Odd (cm b a) → a = b := by decide

/-! ## The two sight relations -/

/-- The number of base-`7` digits used in range `r`. -/
def q (r : ℕ) : ℕ := Nat.log 3 (Nat.log 2 r)

/-- Digit `l` of `n` in base `7`. -/
def dg (n l : ℕ) : Fin 7 := ⟨n / 7 ^ l % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The cell of player `n`: its range and its last `q r` digits in base `7`. -/
def cell (n : ℕ) : ℕ × ℕ := (Nat.log 2 n, n % 7 ^ q (Nat.log 2 n))

/-- Players see exactly the other players of their cell. -/
def flat (j i : ℕ) : Prop := j ≠ i ∧ cell j = cell i

/-- The entry `(j, i)` of the tensor power is odd. -/
def odds (j i : ℕ) : Prop := ∀ l < q (Nat.log 2 i), Odd (cm (dg j l) (dg i l))

/-- Player `j` sees the players `i ≠ j` of its range with an odd entry `(j, i)`. -/
def twisted (j i : ℕ) : Prop := j ≠ i ∧ Nat.log 2 j = Nat.log 2 i ∧ odds j i

lemma dg_of_mod {k m n : ℕ} (h : m % 7 ^ k = n % 7 ^ k) {l : ℕ} (hl : l < k) : dg m l = dg n l := by
  have e (a : ℕ) : a / 7 ^ l % 7 = a % 7 ^ k % 7 ^ (l + 1) / 7 ^ l := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 7 hl), pow_succ, Nat.mod_mul_right_div_self]
  simp only [dg, e, h]

lemma mod_of_dg {k m n : ℕ} (h : ∀ l < k, dg m l = dg n l) : m % 7 ^ k = n % 7 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have h1 := congrArg Fin.val (h k k.lt_succ_self)
    simp only [dg] at h1
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih fun l hl => h l (hl.trans k.lt_succ_self), h1]

/-- **The two relations have the same mutual sight.** -/
theorem mutual_same (i j : ℕ) : (flat i j ∧ flat j i) ↔ (twisted i j ∧ twisted j i) := by
  constructor
  · rintro ⟨⟨hne, hc⟩, -⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc
    rw [h1] at h2
    refine ⟨⟨hne, h1, fun l hl => ?_⟩, hne.symm, h1.symm, fun l hl => ?_⟩
    · rw [dg_of_mod h2 hl]; exact cm_self _
    · rw [h1] at hl; rw [dg_of_mod h2 hl]; exact cm_self _
  · rintro ⟨⟨hne, h1, h2⟩, -, -, h3⟩
    have : cell i = cell j := by
      refine Prod.ext h1 ?_
      simp only [cell, h1]
      exact mod_of_dg fun l hl => cm_antisymm _ _ (h2 l hl) (h3 l (by rwa [h1]))
    exact ⟨⟨hne, this⟩, hne.symm, this.symm⟩

/-! ## `flat`: the limit holds in every model -/

lemma three_pow_q (r : ℕ) (hr : 2 ≤ r) : 3 ^ q r ≤ Nat.log 2 r :=
  Nat.pow_log_le_self 3 (Nat.log_pos one_lt_two hr).ne'

lemma seven_pow_q (r : ℕ) (hr : 2 ≤ r) : 7 ^ q r ≤ 2 ^ r := by
  have h1 : 3 * q r ≤ 3 ^ q r := by
    rcases Nat.eq_zero_or_pos (q r) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      have : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
      rw [hk]; simp only [zero_add, pow_succ]; omega
  have h2 : 3 * q r ≤ r := h1.trans ((three_pow_q r hr).trans (Nat.log_le_self 2 r))
  calc 7 ^ q r ≤ 8 ^ q r := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (3 * q r) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos h2

lemma q_tendsto : Tendsto q atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2 ^ 3 ^ b)] with r hr
  exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_log_of_pow_le one_lt_two hr)

lemma mem_covered {V ι : Type*} {b : V → ι} {u : ℕ → V} {r n : ℕ} {H : Finset ι} :
    n ∈ covered b u r H ↔ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)) ∧ b (u n) ∈ H := Finset.mem_filter

lemma cell_card (r : ℕ) (hr : 2 ≤ r) (c : ℕ × ℕ) :
    ((covered cell id r {c}).card : ℝ) * 7 ^ q r ≤ 3 * 2 ^ r := by
  set M := 7 ^ q r with hM
  have hM0 : 0 < M := by positivity
  have hle : M ≤ 2 ^ r := seven_pow_q r hr
  have key : (covered cell id r {c}).card ≤ 2 ^ r / M + 2 := by
    have : (covered cell id r {c}).card ≤ (Finset.Icc (2 ^ r / M) (2 ^ (r + 1) / M)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / M) (fun n hn => ?_) fun m hm n hn e => ?_
      · have := Finset.mem_Ico.1 (mem_covered.1 (Finset.mem_coe.1 hn)).1
        exact Finset.mem_coe.2 (Finset.mem_Icc.2
          ⟨Nat.div_le_div_right this.1, Nat.div_le_div_right this.2.le⟩)
      · have lg (k : ℕ) (hk : k ∈ covered cell id r {c}) : k % M = c.2 := by
          obtain ⟨h1, h2⟩ := mem_covered.1 hk
          have h3 := Finset.mem_Ico.1 h1
          have h4 : Nat.log 2 k = r := Nat.log_eq_of_pow_le_of_lt_pow h3.1 h3.2
          rw [← Finset.mem_singleton.1 h2]
          simp only [cell, id, h4, hM]
        rw [← Nat.div_add_mod m M, ← Nat.div_add_mod n M, lg m hm, lg n hn]
        simp only at e
        rw [e]
    refine this.trans ?_
    rw [Nat.card_Icc]
    have : 2 ^ (r + 1) / M ≤ 2 * (2 ^ r / M) + 1 := by
      have h1 := Nat.div_add_mod (2 ^ r) M
      have h2 := Nat.mod_lt (2 ^ r) hM0
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hM0).2 ?_)
      rw [pow_succ]; nlinarith
    omega
  have h1 : (2 ^ r / M) * M ≤ 2 ^ r := Nat.div_mul_le_self _ _
  have h2 : (covered cell id r {c}).card * M ≤ 3 * 2 ^ r := by nlinarith
  exact_mod_cast h2

lemma cover_ge (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (h1 : δ ≤ 1) :
    δ * 7 ^ q r / 3 ≤ coverNum cell id r δ := by
  obtain ⟨H, hH, hc⟩ := coverNum_spec cell id r h1
  have h7 : (0 : ℝ) < 7 ^ q r := by positivity
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have : ((covered cell id r H).card : ℝ) * 7 ^ q r ≤ H.card * (3 * 2 ^ r) := by
    rw [covered_card]; push_cast
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun c _ => cell_card r hr c
  rw [← hH, div_le_iff₀ (by norm_num)]
  have h3 := (mul_le_mul_of_nonneg_right hc h7.le).trans this
  refine le_of_mul_le_mul_right ?_ h2
  linarith

lemma cover_summable {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Summable fun r => (1 / 2 : ℝ) ^ coverNum cell id r δ := by
  refine (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).of_norm_bounded_eventually_nat ?_
  have t : Tendsto (fun r => ((7 : ℝ) / 3) ^ q r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp q_tendsto
  filter_upwards [t.eventually_ge_atTop (18 / δ), eventually_ge_atTop 2] with r ht hr
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  set L := Nat.log 2 r
  have h3 : (0 : ℝ) < 3 ^ q r := by positivity
  have a : L + 1 ≤ 3 * 3 ^ q r := by
    have := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) L
    rw [pow_succ] at this
    have h' : L < 3 ^ q r * 3 := this
    omega
  have a' : (L : ℝ) + 1 ≤ 3 * 3 ^ q r := by exact_mod_cast a
  have b : 18 * (3 : ℝ) ^ q r ≤ δ * 7 ^ q r := by
    rw [div_pow, div_le_div_iff₀ h0 h3] at ht
    linarith
  have c : 2 * (L + 1) ≤ coverNum cell id r δ := by
    have := cover_ge r hr h1
    have h4 : (2 * (L + 1) : ℝ) ≤ coverNum cell id r δ := by linarith
    exact_mod_cast h4
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) c).trans ?_
  have d : (r : ℝ) ≤ 2 ^ (L + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two r).le
  have hr0 : (0 : ℝ) < r := by positivity
  rw [pow_mul', one_div_pow, one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr0.le d 2)

/-- In `flat` the share of winners tends to `1/2` almost surely in every model. -/
theorem flat_limit (κ : Kernel (ℕ → Bool) (ℕ → Bool)) [IsMarkovKernel κ] (h : NoSig flat κ) :
    ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2)) :=
  almost_sure_of_summable (cycleBreaking_blocks cell) Function.injective_id
    (fun _ h0 h1 => cover_summable h0 h1) κ h

/-! ## `twisted`: a deterministic strategy without the limit -/

/-- The sign of a colour. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl

lemma sg_pow (b : Bool) (n : ℕ) : sg b ^ n = if Odd n then sg b else 1 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h; rw [pow_succ, pow_mul, pow_two, sg_sq, one_pow, one_mul]
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 h; rw [← two_mul, pow_mul, pow_two, sg_sq, one_pow]

/-- The players of range `r`. -/
def I (r : ℕ) : Finset ℕ := Finset.Ico (2 ^ r) (2 ^ (r + 1))

lemma log_of_mem {r i : ℕ} (h : i ∈ I r) : Nat.log 2 i = r :=
  Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.1 h).1 (Finset.mem_Ico.1 h).2

/-- Coordinate `w` of the vector of player `j`, and of the linear form of player `i`. -/
def vec (r j : ℕ) (w : Fin (q r) → Fin 3) : Prop := ∀ l : Fin (q r), gm (dg j l) (w l) = true
def form (r i : ℕ) (w : Fin (q r) → Fin 3) : Prop := ∀ l : Fin (q r), dm (dg i l) (w l) = true

lemma card_common (r j i : ℕ) : (Finset.univ.filter fun w => vec r j w ∧ form r i w).card =
    ∏ l : Fin (q r), cm (dg j l) (dg i l) := by
  unfold cm
  rw [← Fintype.card_piFinset fun l : Fin (q r) =>
    Finset.univ.filter fun s => gm (dg j l) s = true ∧ dm (dg i l) s = true]
  congr 1
  ext w
  refine Finset.mem_filter.trans ?_
  simp [vec, form, Fintype.mem_piFinset, forall_and]

lemma odd_common {r j i : ℕ} (hi : i ∈ I r) :
    Odd (Finset.univ.filter fun w => vec r j w ∧ form r i w).card ↔ odds j i := by
  have (s : Finset (Fin (q r))) : Odd (∏ l ∈ s, cm (dg j l) (dg i l)) ↔
      ∀ l ∈ s, Odd (cm (dg j l) (dg i l)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih]; simp
  rw [card_common, this, odds, log_of_mem hi]
  exact ⟨fun h l hl => h ⟨l, hl⟩ (Finset.mem_univ _), fun h l _ => h l l.2⟩

/-- The product of the signs of the hats of range `r` whose form contains `w`. -/
noncomputable def S (r : ℕ) (x : ℕ → Bool) (w : Fin (q r) → Fin 3) : ℤ :=
  ∏ i ∈ I r, if form r i w then sg (x i) else 1

/-- The hats of its range that player `j` uses, with its own. -/
noncomputable def used (j : ℕ) : Finset ℕ := (I (Nat.log 2 j)).filter fun i => odds j i

lemma prod_used {r j : ℕ} (hj : j ∈ I r) (x : ℕ → Bool) :
    ∏ i ∈ used j, sg (x i) = ∏ w ∈ Finset.univ.filter (vec r j), S r x w := by
  unfold S used
  rw [Finset.prod_comm, log_of_mem hj, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_filter, sg_pow]
  simp only [odd_common hi]

/-- Player `j` makes the product of the signs it uses equal to a constant fixed by `σ`. -/
noncomputable def strat (σ : ∀ r, (Fin (q r) → Fin 3) → ℤ) (x : ℕ → Bool) (j : ℕ) : Bool :=
  decide ((∏ w ∈ Finset.univ.filter (vec (Nat.log 2 j) j), σ _ w) *
    ∏ i ∈ (used j).erase j, sg (x i) = 1)

lemma measurable_sg (i : ℕ) : Measurable fun x : ℕ → Bool => sg (x i) :=
  (measurable_of_countable sg).comp (measurable_pi_apply i)

lemma strat_isStrategy (σ : ∀ r, (Fin (q r) → Fin 3) → ℤ) : IsStrategy twisted (strat σ) := by
  refine ⟨Measurable.of_eval fun j => ?_, fun j x y h => ?_⟩
  · exact (measurable_of_countable fun z : ℤ => decide (_ * z = 1)).comp
      (Finset.measurable_fun_prod _ fun i _ => measurable_sg i)
  · have : ∏ i ∈ (used j).erase j, sg (x i) = ∏ i ∈ (used j).erase j, sg (y i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      rw [h i ⟨hne.symm, (log_of_mem h1).symm, h2⟩]
    rw [strat, strat, this]

lemma self_used {r j : ℕ} (hj : j ∈ I r) : j ∈ used j :=
  Finset.mem_filter.2 ⟨by rwa [log_of_mem hj], fun _ _ => cm_self _⟩

/-- If the products of range `r` have the values `σ r`, every player of range `r` wins. -/
lemma strat_wins {σ : ∀ r, (Fin (q r) → Fin 3) → ℤ} {r : ℕ} {x : ℕ → Bool} (h : S r x = σ r)
    {j : ℕ} (hj : j ∈ I r) : strat σ x j = x j := by
  have e := prod_used hj x
  rw [h, ← Finset.mul_prod_erase _ _ (self_used hj)] at e
  have hr := log_of_mem hj
  subst hr
  have : (∏ w ∈ Finset.univ.filter (vec (Nat.log 2 j) j), σ _ w) *
      ∏ i ∈ (used j).erase j, sg (x i) = sg (x j) := by
    rw [← e, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => sg_sq (x i),
      Finset.prod_const_one, mul_one]
  rw [strat, this]
  cases x j <;> decide

lemma measurable_S (r : ℕ) : Measurable (S r) :=
  Measurable.of_eval fun w => Finset.measurable_fun_prod _ fun i _ => by
    by_cases h : form r i w
    · simpa [h] using measurable_sg i
    · simp [h]

lemma S_sign (r : ℕ) (x : ℕ → Bool) (w : Fin (q r) → Fin 3) : S r x w = 1 ∨ S r x w = -1 := by
  refine Finset.prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun i _ => ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · by_cases h : form r i w
    · cases x i <;> simp [h, sg]
    · simp [h]

/-- Some value of the products has probability at least `2^(-3^q)`. -/
lemma exists_value (r : ℕ) : ∃ s : (Fin (q r) → Fin 3) → ℤ,
    (1 / 2 : ℝ) ^ 3 ^ q r ≤ (hats ℕ).real {x | S r x = s} := by
  by_contra hc
  push Not at hc
  let g : (ℕ → Bool) → (Fin (q r) → Fin 3) → Bool := fun x w => decide (S r x w = 1)
  have mg : Measurable g := Measurable.of_eval fun w =>
    (measurable_of_countable fun z : ℤ => decide (z = 1)).comp
      ((measurable_pi_apply w).comp (measurable_S r))
  have h1 := sum_measureReal_preimage_singleton (μ := hats ℕ) Finset.univ (f := g)
    fun y _ => mg (measurableSet_singleton y)
  have h2 (y : (Fin (q r) → Fin 3) → Bool) : (hats ℕ).real (g ⁻¹' {y}) < (1 / 2 : ℝ) ^ 3 ^ q r := by
    refine lt_of_le_of_lt (measureReal_mono fun x hx => ?_) (hc fun w => if y w then 1 else -1)
    funext w
    have : decide (S r x w = 1) = y w := congrFun hx w
    rcases S_sign r x w with h | h <;> simp [h] at this <;> simp [h, ← this]
  have h3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y (_ : y ∈ Finset.univ) => h2 y
  rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h3
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.coe_univ,
    Set.preimage_univ, probReal_univ] at h3
  push_cast at h3
  rw [← mul_pow] at h3
  norm_num at h3

/-- Reading each range from an independent copy of the hats gives the hats. -/
lemma join_hats : (Measure.infinitePi fun _ : ℕ => hats ℕ).map (readBlock (Nat.log 2)) = hats ℕ := by
  have h := join_sightSym (sees := fun _ _ : ℕ => False) (fun _ : ℕ => hats ℕ)
    (fun _ F i _ _ => by rw [hats_map_flip1]) (Nat.log 2)
  have : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => hats ℕ).map (readBlock (Nat.log 2))) :=
    ⟨by rw [Measure.map_apply (measurable_readBlock _) .univ]; simp⟩
  exact sightSym_eq_hats (fun F ⟨i, hi⟩ => ⟨i, hi, fun _ _ h => h⟩) _ h

lemma indep_ranges (σ : ∀ r, (Fin (q r) → Fin 3) → ℤ) :
    iIndepSet (fun r => {x : ℕ → Bool | S r x = σ r}) (hats ℕ) := by
  have mE (r : ℕ) : MeasurableSet {x : ℕ → Bool | S r x = σ r} :=
    measurable_S r (measurableSet_singleton _)
  have loc (r : ℕ) (ω : ℕ → ℕ → Bool) : S r (readBlock (Nat.log 2) ω) = S r (ω r) := by
    funext w
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [readBlock, log_of_mem hi]
  have ind := (iIndepSet_iff_meas_biInter fun r => measurable_pi_apply r (mE r)).1
    (indep_events (fun _ => hats ℕ) mE)
  have pre (r : ℕ) : readBlock (Nat.log 2) ⁻¹' {x : ℕ → Bool | S r x = σ r} =
      {ω : ℕ → ℕ → Bool | ω r ∈ {x : ℕ → Bool | S r x = σ r}} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, loc]
  rw [iIndepSet_iff_meas_biInter mE, ← join_hats]
  intro s
  rw [Measure.map_apply (measurable_readBlock _) (s.measurableSet_biInter fun r _ => mE r)]
  simp only [Set.preimage_iInter, Measure.map_apply (measurable_readBlock _) (mE _), pre]
  exact ind s

lemma not_summable_rank : ¬ Summable fun r : ℕ => (1 / 2 : ℝ) ^ 3 ^ q r := by
  intro h
  refine Real.not_summable_one_div_natCast (h.of_norm_bounded_eventually_nat ?_)
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr0 : (0 : ℝ) < r := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : (2 : ℝ) ^ 3 ^ q r ≤ r := by
    exact_mod_cast (Nat.pow_le_pow_right two_pos (three_pow_q r hr)).trans
      (Nat.pow_log_le_self 2 (by omega))
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h1

/-- **In `twisted` one deterministic strategy almost surely has no limit `1/2`.** -/
theorem twisted_fails : ∃ f, IsStrategy twisted f ∧ ∀ᵐ x ∂hats ℕ,
    ¬ Tendsto (fun n : ℕ => (winCount id n (x, f x) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  choose σ hσ using exists_value
  refine ⟨strat σ, strat_isStrategy σ, ?_⟩
  have mE (r : ℕ) : MeasurableSet {x : ℕ → Bool | S r x = σ r} :=
    measurable_S r (measurableSet_singleton _)
  have inf : ∑' r, hats ℕ {x : ℕ → Bool | S r x = σ r} = ∞ := by
    by_contra hc
    refine not_summable_rank ((ENNReal.summable_toReal hc).of_nonneg_of_le
      (fun r => by positivity) hσ)
  have bc := measure_limsup_eq_one mE (indep_ranges σ) inf
  have ml := MeasurableSet.measurableSet_limsup mE
  filter_upwards [(prob_compl_eq_zero_iff ml).2 bc |> measure_eq_zero_iff_ae_notMem.1] with x hx ht
  rw [Set.mem_compl_iff, not_not, mem_limsup_iff_frequently_mem] at hx
  refine hx ((not_bad_of_tendsto (run_of_share ht) one_pos).mono fun r hr hS => hr ?_)
  refine ⟨2 ^ (r + 1), Finset.mem_Icc.2 ⟨Nat.pow_le_pow_right two_pos r.le_succ, le_rfl⟩, ?_⟩
  have : run id (2 ^ r) (2 ^ (r + 1)) (wins (x, strat σ x)) = 2 ^ r := by
    rw [run, Finset.sum_congr rfl fun j hj => show sgn (id j) (wins (x, strat σ x)) = 1 by
      simp [sgn, wins, strat_wins hS hj], Finset.sum_const, card_range]
    simp
  rw [this, one_mul]
  exact le_abs_self _

/-! ## No criterion in terms of mutual sight -/

/-- The almost-sure limit in every no-signalling kernel on true colourings. -/
def KernelLimit (sees : ℕ → ℕ → Prop) : Prop :=
  ∀ κ : Kernel (ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ → NoSig sees κ →
    ∀ᵐ p ∂play κ, Tendsto (fun n : ℕ => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2))

/-- The almost-sure limit on true colourings in every no-signalling box on arbitrary reports. -/
def BoxLimit (sees : ℕ → ℕ → Prop) : Prop :=
  ∀ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel β → BoxNoSig sees β →
    ∀ᵐ p ∂play (onColours β), Tendsto (fun n : ℕ => (winCount id n p : ℝ) / n) atTop (𝓝 (1 / 2))

lemma box_of_kernel {sees : ℕ → ℕ → Prop} (h : KernelLimit sees) : BoxLimit sees :=
  fun _ _ hβ => h _ inferInstance (onColours_noSig hβ)

theorem flat_both : KernelLimit flat ∧ BoxLimit flat :=
  ⟨fun κ _ h => flat_limit κ h, box_of_kernel fun κ _ h => flat_limit κ h⟩

theorem twisted_neither : ¬ KernelLimit twisted ∧ ¬ BoxLimit twisted := by
  have : ¬ BoxLimit twisted := by
    intro h
    obtain ⟨f, hf, hn⟩ := twisted_fails
    obtain ⟨h1, h2, h3⟩ := strategyBox_spec hf
    have h4 := h _ h1 h2
    rw [h3, play, Measure.compProd_deterministic] at h4
    have h5 := ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable h4
    obtain ⟨x, h6, h7⟩ := (h5.and hn).exists
    exact h7 h6
  exact ⟨fun h => this (box_of_kernel h), this⟩

/-- **No criterion in terms of mutual sight.** No property `C` of the relation "`i` and `j` see each
other" decides, for all relations in which nobody sees its own hat, whether the share of winners
along `0, 1, 2, …` tends to `1/2` almost surely in every model; neither for kernels on true
colourings nor for boxes. -/
theorem no_mutual_criterion :
    (¬ ∃ C : (ℕ → ℕ → Prop) → Prop, ∀ sees : ℕ → ℕ → Prop, (∀ i, ¬ sees i i) →
      (KernelLimit sees ↔ C fun i j => sees i j ∧ sees j i)) ∧
    ¬ ∃ C : (ℕ → ℕ → Prop) → Prop, ∀ sees : ℕ → ℕ → Prop, (∀ i, ¬ sees i i) →
      (BoxLimit sees ↔ C fun i j => sees i j ∧ sees j i) := by
  have e : (fun i j => flat i j ∧ flat j i) = fun i j => twisted i j ∧ twisted j i := by
    funext i j; exact propext (mutual_same i j)
  have i1 : ∀ i, ¬ flat i i := fun i h => h.1 rfl
  have i2 : ∀ i, ¬ twisted i i := fun i h => h.1 rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨C, h⟩
    exact twisted_neither.1 ((h _ i2).2 (e ▸ (h _ i1).1 flat_both.1))
  · rintro ⟨C, h⟩
    exact twisted_neither.2 ((h _ i2).2 (e ▸ (h _ i1).1 flat_both.2))

end R5.H5.Mutual

#print axioms R5.H5.Mutual.mutual_same
#print axioms R5.H5.Mutual.flat_limit
#print axioms R5.H5.Mutual.twisted_fails
#print axioms R5.H5.Mutual.flat_both
#print axioms R5.H5.Mutual.twisted_neither
#print axioms R5.H5.Mutual.no_mutual_criterion