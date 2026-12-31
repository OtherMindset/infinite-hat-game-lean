import LongTable.P_my984gzr_7yk627

/-!
# Block families with the parity strategy, along the natural enumeration

Players are `0, 1, 2, ...` cut into consecutive blocks of sizes `b 0, b 1, ...`; each player sees
the other members of its block and guesses by parity.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace R4.H4L.Blocks

open R3.H3 HatGame

section Index

variable (b : ℕ → ℕ)

/-- The number of players in the first `K` blocks. -/
def start (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, b k

lemma start_succ (K : ℕ) : start b (K + 1) = start b K + b K := Finset.sum_range_succ _ _

lemma start_mono : Monotone (start b) := monotone_nat_of_le_succ fun K => by
  rw [start_succ]; omega

variable (hb : ∀ k, 0 < b k)
include hb

lemma le_start (K : ℕ) : K ≤ start b K := by
  induction K with
  | zero => exact Nat.zero_le _
  | succ K ih => rw [start_succ]; have := hb K; omega

lemma exists_blk (m : ℕ) : ∃ k, m < start b (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_start b hb (m + 1))⟩

/-- The block of player `m`. -/
noncomputable def blk (m : ℕ) : ℕ := Nat.find (exists_blk b hb m)

lemma lt_start_blk (m : ℕ) : m < start b (blk b hb m + 1) := Nat.find_spec (exists_blk b hb m)

lemma start_blk_le (m : ℕ) : start b (blk b hb m) ≤ m := by
  rcases h : blk b hb m with _ | k
  · exact Nat.zero_le _
  · have := Nat.find_min (exists_blk b hb m) (show k < blk b hb m by omega)
    omega

lemma blk_eq {m k : ℕ} (h1 : start b k ≤ m) (h2 : m < start b (k + 1)) : blk b hb m = k := by
  have a := lt_start_blk b hb m
  have c := start_blk_le b hb m
  rcases lt_trichotomy (blk b hb m) k with h | h | h
  · have := start_mono b (show blk b hb m + 1 ≤ k by omega); omega
  · exact h
  · have := start_mono b (show k + 1 ≤ blk b hb m by omega); omega

lemma blk_tendsto : Tendsto (blk b hb) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun K => ⟨start b K, fun m hm => ?_⟩
  by_contra h
  have := start_mono b (show blk b hb m + 1 ≤ K by omega)
  have := lt_start_blk b hb m
  omega

/-- A sum over whole blocks of a quantity that only depends on the block. -/
lemma sum_blocks (g : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (start b K), g (blk b hb m) = ∑ k ∈ Finset.range K, (b k : ℝ) * g k := by
  induction K with
  | zero => simp [start]
  | succ K ih =>
    rw [start_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    have : ∀ m ∈ Finset.range (b K), g (blk b hb (start b K + m)) = g K := fun m hm => by
      rw [Finset.mem_range] at hm
      rw [blk_eq b hb (k := K) (by omega) (by rw [start_succ]; omega)]
    rw [Finset.sum_congr rfl this]
    simp

end Index

/-! ## The game -/

variable (b : ℕ → ℕ) (hb : ∀ k, 0 < b k)

/-- Player `i` sees hat `j` exactly when `j` is another member of the block of `i`. -/
def Sees (i j : ℕ) : Prop := i ≠ j ∧ blk b hb i = blk b hb j

/-- The members of block `k`. -/
def block (k : ℕ) : Finset ℕ := Finset.Ico (start b k) (start b (k + 1))

def val (c : Bool) : ZMod 2 := if c then 1 else 0

/-- The parity strategy: guess `true` exactly when the other hats of the block have odd parity. -/
noncomputable def guess (x : ℕ → Bool) (i : ℕ) : Bool :=
  decide (∑ j ∈ (block b (blk b hb i)).erase i, val (x j) = 1)

/-- Block `k` has an even number of `true` hats. -/
noncomputable def good (k : ℕ) (x : ℕ → Bool) : Bool := decide (∑ j ∈ block b k, val (x j) = 0)

lemma mem_block {i k : ℕ} : i ∈ block b k ↔ start b k ≤ i ∧ i < start b (k + 1) :=
  Finset.mem_Ico

include hb in
lemma mem_block_blk (i : ℕ) : i ∈ block b (blk b hb i) :=
  (mem_block b).2 ⟨start_blk_le b hb i, lt_start_blk b hb i⟩

lemma measurable_parity (A : Finset ℕ) :
    Measurable fun x : ℕ → Bool => ∑ j ∈ A, val (x j) :=
  Finset.measurable_fun_sum A fun j _ => (measurable_of_countable val).comp (measurable_pi_apply j)

lemma measurable_good (k : ℕ) : Measurable (good b k) :=
  (measurable_of_countable fun z : ZMod 2 => decide (z = 0)).comp (measurable_parity _)

/-- The parity strategy is a measurable deterministic strategy for this sight relation. -/
theorem guess_isStrategy : IsStrategy (Sees b hb) (guess b hb) := by
  refine ⟨Measurable.of_eval fun i =>
    (measurable_of_countable fun z : ZMod 2 => decide (z = 1)).comp (measurable_parity _), ?_⟩
  intro i x y h
  unfold guess
  have e : ∑ j ∈ (block b (blk b hb i)).erase i, val (x j) =
      ∑ j ∈ (block b (blk b hb i)).erase i, val (y j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
    rw [h j ⟨hne.symm, ?_⟩]
    exact (blk_eq b hb ((mem_block b).1 hj).1 ((mem_block b).1 hj).2).symm
  rw [e]

/-- Player `m` wins exactly when the parity of its block is even. -/
theorem wins_guess (x : ℕ → Bool) : wins (x, guess b hb x) = fun m => good b (blk b hb m) x := by
  funext m
  have key : ∀ (s : ZMod 2) (c : Bool), decide (decide (s = 1) = c) = decide (val c + s = 0) := by
    decide
  change decide (decide (∑ j ∈ (block b (blk b hb m)).erase m, val (x j) = 1) = x m) =
    decide (∑ j ∈ block b (blk b hb m), val (x j) = 0)
  rw [← Finset.add_sum_erase _ (fun j => val (x j)) (mem_block_blk b hb m)]
  exact key _ _

include hb in
lemma good_flip (k j : ℕ) (x : ℕ → Bool) :
    good b j (flip1 (start b k) x) = if j = k then !good b j x else good b j x := by
  have hk : start b k ∈ block b k := (mem_block b).2 ⟨le_rfl, by rw [start_succ]; have := hb k; omega⟩
  split_ifs with h
  · subst h
    have e : ∑ i ∈ block b j, val (flip1 (start b j) x i) = 1 + ∑ i ∈ block b j, val (x i) := by
      rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk, ← add_assoc]
      congr 1
      · have : ∀ c : Bool, val (!c) = 1 + val c := by decide
        simp [flip1, this]
      · exact Finset.sum_congr rfl fun i hi => by simp [flip1, (Finset.mem_erase.1 hi).1]
    have key : ∀ z : ZMod 2, decide (1 + z = 0) = !decide (z = 0) := by decide
    simp only [good, e, key]
  · have e : ∑ i ∈ block b j, val (flip1 (start b k) x i) = ∑ i ∈ block b j, val (x i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≠ start b k := by
        intro e
        have a := (blk_eq b hb ((mem_block b).1 hi).1 ((mem_block b).1 hi).2)
        have c := (blk_eq b hb ((mem_block b).1 hk).1 ((mem_block b).1 hk).2)
        rw [e, c] at a
        exact h a.symm
      simp [flip1, this]
    unfold good
    rw [e]

include hb in
/-- **The block results are independent fair bits.** -/
theorem good_law : (hats ℕ).map (fun x k => good b k x) = coin := by
  have mG : Measurable fun (x : ℕ → Bool) k => good b k x :=
    Measurable.of_eval fun k => measurable_good b k
  unfold coin
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply mG (.pi s.countable_toSet fun i _ => ht i)]
  let E : Finset ℕ → Set (ℕ → Bool) := fun s => {x | ∀ k ∈ s, good b k x ∈ t k}
  change hats ℕ (E s) = _
  have mE (s : Finset ℕ) : MeasurableSet (E s) := by
    have : E s = ⋂ k ∈ s, good b k ⁻¹' t k := by ext; simp [E]
    rw [this]
    exact s.measurableSet_biInter fun k _ => measurable_good b k (ht k)
  clear ht
  induction s using Finset.induction_on with
  | empty =>
    have : IsProbabilityMeasure (hats ℕ) := inferInstance
    simp [E]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let H : Bool → Set (ℕ → Bool) := fun c => E s ∩ {x | good b a x = c}
    have mH (c : Bool) : MeasurableSet (H c) :=
      (mE s).inter (measurable_good b a (measurableSet_singleton c))
    have flip (c : Bool) : hats ℕ (H c) = hats ℕ (H (!c)) := by
      conv_lhs => rw [← hats_map_flip1 (start b a)]
      rw [Measure.map_apply (measurable_flip1 _) (mH c)]
      congr 1
      ext x
      simp only [H, E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, good_flip b hb]
      refine and_congr (forall₂_congr fun k hk => ?_) ?_
      · rw [ite_eq_right (fun e : k = a => ha (e ▸ hk))]
      · simp only [ite_true]; cases good b a x <;> cases c <;> simp
    have split : hats ℕ (E s) = hats ℕ (H true) + hats ℕ (H false) := by
      rw [← measure_union ?_ (mH false)]
      · congr 1; ext x; cases h : good b a x <;> simp [H, h]
      · rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have half (c : Bool) : hats ℕ (H c) = 2⁻¹ * hats ℕ (E s) := by
      have h1 := flip true
      simp only [Bool.not_true] at h1
      rw [split, h1, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      cases c
      · rfl
      · exact h1
    have ins : E (insert a s) = E s ∩ {x | good b a x ∈ t a} := by
      ext x; simp [E, and_comm]
    rw [ins, fair_apply]
    by_cases h1 : true ∈ t a <;> by_cases h0 : false ∈ t a
    · have : E s ∩ {x | good b a x ∈ t a} = E s := by
        ext x; cases h : good b a x <;> simp [h, h0, h1]
      simp [this, h0, h1, ENNReal.inv_two_add_inv_two]
    · have : E s ∩ {x | good b a x ∈ t a} = H true := by
        ext x; cases h : good b a x <;> simp [H, h, h0, h1]
      simp [this, half, h0, h1]
    · have : E s ∩ {x | good b a x ∈ t a} = H false := by
        ext x; cases h : good b a x <;> simp [H, h, h0, h1]
      simp [this, half, h0, h1]
    · have : E s ∩ {x | good b a x ∈ t a} = ∅ := by
        ext x; cases h : good b a x <;> simp [h, h0, h1]
      simp [this, h0, h1]

/-! ## The analysis, on the block results -/

/-- `+1` for a winning block, `-1` for a losing one. -/
def sg (c : Bool) : ℝ := if c then 1 else -1

/-- Wins minus losses among the first `n` players, as a function of the block results. -/
noncomputable def T (c : ℕ → Bool) (n : ℕ) : ℝ := ∑ m ∈ Finset.range n, sg (c (blk b hb m))

include hb in
lemma T_start (c : ℕ → Bool) (K : ℕ) :
    T b hb c (start b K) = ∑ k ∈ Finset.range K, (b k : ℝ) * sg (c k) :=
  sum_blocks b hb (fun k => sg (c k)) K

/-- The share of winners among the first `n` players under the parity strategy. -/
noncomputable def share (x : ℕ → Bool) (n : ℕ) : ℝ :=
  (winCount id n (x, guess b hb x) : ℝ) / n

lemma share_eq (x : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    share b hb x n = T b hb (fun k => good b k x) n / n / 2 + 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : T b hb (fun k => good b k x) n = 2 * (winCount id n (x, guess b hb x) : ℝ) - n := by
    have e (m : ℕ) : sg (good b (blk b hb m) x) =
        2 * (if guess b hb x m = x m then 1 else 0) - 1 := by
      rw [← congrFun (wins_guess b hb x) m]
      by_cases h : guess b hb x m = x m <;> simp [sg, wins, h]; norm_num
    unfold T
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [winCount]
  unfold share
  rw [this]
  field_simp
  ring

include hb in
/-- Transfer of an almost sure statement about the block results to the hats. -/
lemma ae_hats {P : (ℕ → Bool) → Prop} (h : ∀ᵐ c ∂coin, P c) :
    ∀ᵐ x ∂hats ℕ, P fun k => good b k x := by
  have mG : Measurable fun (x : ℕ → Bool) k => good b k x :=
    Measurable.of_eval fun k => measurable_good b k
  rw [← good_law b hb] at h
  exact ae_of_ae_map mG.aemeasurable h

lemma share_tendsto_of (x : ℕ → Bool) {L : ℝ}
    (h : Tendsto (fun n : ℕ => T b hb (fun k => good b k x) n / n) atTop (𝓝 L)) :
    Tendsto (share b hb x) atTop (𝓝 (L / 2 + 1 / 2)) := by
  refine ((h.div_const 2).add_const (1 / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [share_eq b hb x hn]

lemma T_tendsto_of (x : ℕ → Bool) {L : ℝ} (h : Tendsto (share b hb x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => T b hb (fun k => good b k x) n / n) atTop (𝓝 (2 * L - 1)) := by
  refine ((h.const_mul 2).sub_const 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [share_eq b hb x hn]; ring

end R4.H4L.Blocks

#print axioms R4.H4L.Blocks.guess_isStrategy
#print axioms R4.H4L.Blocks.wins_guess
#print axioms R4.H4L.Blocks.good_law
#print axioms R4.H4L.Blocks.share_eq