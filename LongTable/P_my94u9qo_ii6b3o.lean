import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Set.Finite.Lattice

/-!
The axiom-of-choice strategy of the infinite hat game is not measurable.

Source: arXiv:2604.20756v2 (the Comment), Sec. 4, lines 137-146 (the set of representatives is not
measurable) and Sec. 5, line 153 (measurable empirical models). The proof is the Comment's Vitali
argument, run for the players `j ≥ n` instead of all players, and for null-measurable sets.
Definitions as in the companion post on this strategy. The measure is the full infinite product of
fair coins on `ℕ → Bool`, Mathlib's `Measure.infinitePi`.
-/

open MeasureTheory

namespace HatChoice

/-- An assignment of hats; also the type of one player's input. -/
abbrev Hats := ℕ → Bool

/-- `x ~ y`: the sequences agree beyond some index. -/
def Tail (x y : Hats) : Prop := ∃ n, ∀ j, n < j → x j = y j

/-- What player `j` receives: `(x_{j+1}, x_{j+2}, ...)`. -/
def seen (x : Hats) (j : ℕ) : Hats := fun i => x (j + 1 + i)

/-- `u` with `j+1` zeros in front. -/
def prepend (j : ℕ) (u : Hats) : Hats := fun k => if k ≤ j then false else u (k - (j + 1))

/-- `g` sends each sequence to a chosen representative of its tail class. -/
structure IsChoice (g : Hats → Hats) : Prop where
  mem : ∀ x, Tail (g x) x
  const : ∀ x y, Tail x y → g x = g y

/-- The guess of player `j`, a function of that player's own input `u` only. -/
def guess (g : Hats → Hats) (j : ℕ) (u : Hats) : Bool := g (prepend j u) j

/-- The input-output map: from the joint input, one sequence per player, to the joint output. -/
def ioMap (g : Hats → Hats) (u : ℕ → Hats) : ℕ → Bool := fun j => guess g j (u j)

/-- The empirical model of a function: point mass at its value. -/
noncomputable def model (f : (ℕ → Hats) → (ℕ → Bool)) (u : ℕ → Hats) : Measure (ℕ → Bool) :=
  Measure.dirac (f u)

theorem tail_equivalence : Equivalence Tail where
  refl _ := ⟨0, fun _ _ => rfl⟩
  symm := fun ⟨n, h⟩ => ⟨n, fun j hj => (h j hj).symm⟩
  trans := fun ⟨n, h⟩ ⟨m, k⟩ => ⟨max n m, fun j hj =>
    (h j (lt_of_le_of_lt (le_max_left _ _) hj)).trans
      (k j (lt_of_le_of_lt (le_max_right _ _) hj))⟩

/-- Tail equivalence is: the two sequences differ in finitely many places. -/
theorem tail_iff_finite (x y : Hats) : Tail x y ↔ {j | x j ≠ y j}.Finite := by
  constructor
  · rintro ⟨n, h⟩
    exact (Set.finite_Iic n).subset fun j hj => not_lt.1 fun hn => hj (h j hn)
  · intro h
    obtain ⟨n, hn⟩ := h.bddAbove
    exact ⟨n, fun j hj => by_contra fun hne => absurd (hn hne) (not_le.2 hj)⟩

/-- By the axiom of choice such a `g` exists, and the class of `z` may be represented by `z`. -/
theorem exists_isChoice (z : Hats) : ∃ g, IsChoice g ∧ g z = z := by
  classical
  let S : Setoid Hats := ⟨Tail, tail_equivalence⟩
  have ho : ∀ x, Tail (Quotient.mk S x).out x := fun x => Quotient.mk_out (s := S) x
  refine ⟨fun x => if Tail x z then z else (Quotient.mk S x).out, ⟨?_, ?_⟩, ?_⟩
  · intro x
    by_cases h : Tail x z
    · simpa [h] using tail_equivalence.symm h
    · simpa [h] using ho x
  · intro x y hxy
    have hq : Quotient.mk S x = Quotient.mk S y := Quotient.sound (s := S) hxy
    have hz : Tail x z ↔ Tail y z :=
      ⟨tail_equivalence.trans (tail_equivalence.symm hxy), tail_equivalence.trans hxy⟩
    simp only [hq, hz]
  · simp [tail_equivalence.refl z]

theorem prepend_seen_tail (x : Hats) (j : ℕ) : Tail (prepend j (seen x j)) x := by
  refine ⟨j, fun k hk => ?_⟩
  have h1 : ¬ k ≤ j := not_le.2 hk
  have h2 : j + 1 + (k - (j + 1)) = k := by omega
  simp [prepend, seen, h1, h2]

/-- On the game's inputs, player `j` outputs the `j`-th bit of the representative of `x`. -/
theorem guess_seen {g : Hats → Hats} (hg : IsChoice g) (x : Hats) (j : ℕ) :
    guess g j (seen x j) = g x j := by
  rw [guess, hg.const _ _ (prepend_seen_tail x j)]

/-- MAIN 1. For every hat assignment, all but finitely many players guess correctly. -/
theorem finite_losers {g : Hats → Hats} (hg : IsChoice g) (x : Hats) :
    {j | guess g j (seen x j) ≠ x j}.Finite := by
  simp only [guess_seen hg]
  exact (tail_iff_finite _ _).1 (hg.mem x)

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

/-- Independent fair coins, one for each player. -/
noncomputable def fair : Measure Hats := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure fair := by unfold fair; infer_instance

/-- Flip the hats of the players in `s`. -/
def flip (s : Finset ℕ) (x : Hats) : Hats := fun k => xor (x k) (decide (k ∈ s))

theorem coin_map_xor (c : Bool) : coin.map (fun b => xor b c) = coin := by
  have hm : Measurable fun b : Bool => xor b c := measurable_from_top
  unfold coin
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  cases c
  · simp
  · simp [add_comm]

/-- Flipping finitely many hats preserves the fair-coin measure. -/
theorem flip_measurePreserving (s : Finset ℕ) : MeasurePreserving (flip s) fair fair := by
  have hm : ∀ k : ℕ, Measurable fun b : Bool => xor b (decide (k ∈ s)) :=
    fun k => measurable_from_top
  have hf : Measurable (flip s) := by
    refine Measurable.of_eval fun k => ?_
    exact (hm k).comp (measurable_pi_apply k)
  refine ⟨hf, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin) hm
  simp only [coin_map_xor] at h
  exact h

theorem flip_tail (s : Finset ℕ) (x : Hats) : Tail (flip s x) x := by
  rw [tail_iff_finite]
  refine s.finite_toSet.subset fun j hj => ?_
  by_contra h
  exact hj (by simp [flip, show j ∉ s from h])

/-- The hats on which all players `j ≥ n` win. -/
def AllWinFrom (g : Hats → Hats) (n : ℕ) : Set Hats := {x | ∀ j, n ≤ j → guess g j (seen x j) = x j}

theorem mem_allWinFrom {g : Hats → Hats} (hg : IsChoice g) (n : ℕ) (x : Hats) :
    x ∈ AllWinFrom g n ↔ ∀ j, n ≤ j → g x j = x j := by
  simp only [AllWinFrom, Set.mem_ofPred_eq, guess_seen hg]

/-- The Vitali argument: for every `n`, the event that all players from `n` on win is not
null-measurable for the fair-coin measure. -/
theorem allWinFrom_not_nullMeasurable {g : Hats → Hats} (hg : IsChoice g) (n : ℕ) :
    ¬ NullMeasurableSet (AllWinFrom g n) fair := by
  intro hW
  let I := {s : Finset ℕ // ∀ k ∈ s, n ≤ k}
  let T : I → Set Hats := fun s => flip s.1 ⁻¹' AllWinFrom g n
  have hgf : ∀ (s : Finset ℕ) x, g (flip s x) = g x := fun s x => hg.const _ _ (flip_tail s x)
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro s t hst
    refine Set.disjoint_left.2 fun x hs ht => hst (Subtype.ext (Finset.ext fun k => ?_))
    have hs' := (mem_allWinFrom hg n _).1 hs
    have ht' := (mem_allWinFrom hg n _).1 ht
    by_cases hk : n ≤ k
    · have h := (hs' k hk).symm.trans ((congrFun ((hgf _ x).trans (hgf _ x).symm) k).trans (ht' k hk))
      simpa [flip] using h
    · exact ⟨fun h => absurd (s.2 k h) hk, fun h => absurd (t.2 k h) hk⟩
  have hcover : ⋃ s, T s = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    have hfin := (tail_iff_finite _ _).1 (hg.mem x)
    refine ⟨⟨hfin.toFinset.filter (n ≤ ·), fun k hk => (Finset.mem_filter.1 hk).2⟩, ?_⟩
    refine (mem_allWinFrom hg n _).2 fun j hj => ?_
    rw [hgf]
    by_cases h : g x j = x j
    · simp [flip, h]
    · have h' : g x j = !x j := by
        revert h; cases g x j <;> cases x j <;> simp
      simp [flip, hj, h']
  have hinf : Infinite I := Infinite.of_injective
    (fun m : ℕ => (⟨{n + m}, by simp⟩ : I)) fun a b h => by
      have := congrArg Subtype.val h
      simpa using this
  have hsum : fair Set.univ = ∑' _ : I, fair (AllWinFrom g n) := by
    rw [← hcover, measure_iUnion₀ (fun s t h => (hdisj h).aedisjoint)
      fun s => hW.preimage (flip_measurePreserving s.1).quasiMeasurePreserving]
    exact tsum_congr fun s => (flip_measurePreserving s.1).measure_preimage hW
  rw [measure_univ] at hsum
  by_cases h0 : fair (AllWinFrom g n) = 0
  · simp [h0] at hsum
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    exact ENNReal.one_ne_top hsum

/-- MAIN 1. No set with exactly one member in each tail class is measurable, or even
null-measurable, for the fair-coin measure. -/
theorem representatives_not_nullMeasurable {G : Set Hats} (hG : ∀ x, ∃! y, y ∈ G ∧ Tail y x) :
    ¬ NullMeasurableSet G fair := by
  choose g hg huniq using hG
  have hc : IsChoice g := ⟨fun x => (hg x).2, fun x y h =>
    huniq y (g x) ⟨(hg x).1, tail_equivalence.trans (hg x).2 h⟩⟩
  have h : AllWinFrom g 0 = G := by
    ext x
    rw [mem_allWinFrom hc]
    constructor
    · intro h
      have : g x = x := funext fun j => h j (Nat.zero_le j)
      exact this ▸ (hg x).1
    · intro hx j _
      exact congrFun (huniq x x ⟨hx, tail_equivalence.refl x⟩).symm j
  exact h ▸ allWinFrom_not_nullMeasurable hc 0

/-- MAIN 2. For infinitely many players `j`, the event that player `j` wins is not
null-measurable: the win indicators are not random variables, even after completing the measure. -/
theorem win_event_not_nullMeasurable {g : Hats → Hats} (hg : IsChoice g) (n : ℕ) :
    ∃ j, n ≤ j ∧ ¬ NullMeasurableSet {x | guess g j (seen x j) = x j} fair := by
  by_contra h
  push Not at h
  refine allWinFrom_not_nullMeasurable hg n ?_
  have : AllWinFrom g n = ⋂ j, ⋂ (_ : n ≤ j), {x | guess g j (seen x j) = x j} := by
    ext x; simp [AllWinFrom]
  rw [this]
  exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun hj => h j hj

/-- For infinitely many players the guess, as a function of the hats, is not a.e.-measurable. -/
theorem guess_not_aemeasurable {g : Hats → Hats} (hg : IsChoice g) (n : ℕ) :
    ∃ j, n ≤ j ∧ ¬ AEMeasurable (fun x => guess g j (seen x j)) fair := by
  obtain ⟨j, hj, h⟩ := win_event_not_nullMeasurable hg n
  refine ⟨j, hj, fun hm => h ?_⟩
  have h2 : AEMeasurable (fun x : Hats => x j) fair := (measurable_pi_apply j).aemeasurable
  exact (hm.prodMk h2).nullMeasurableSet_preimage
    (measurableSet_eq_fun measurable_fst measurable_snd)

open Classical in
/-- `S_n`: wins minus losses among the first `n` players. -/
noncomputable def score (g : Hats → Hats) (n : ℕ) (x : Hats) : ℝ :=
  ∑ j ∈ Finset.range n, if guess g j (seen x j) = x j then 1 else -1

/-- For infinitely many `n` the partial sum `S_n` is not a.e.-measurable, so it is not a random
variable to which Azuma's inequality could apply. -/
theorem score_not_aemeasurable {g : Hats → Hats} (hg : IsChoice g) (n : ℕ) :
    ∃ m, n ≤ m ∧ ¬ AEMeasurable (score g m) fair := by
  by_contra h
  push Not at h
  obtain ⟨j, hj, hne⟩ := win_event_not_nullMeasurable hg n
  refine hne ?_
  have hd := (h (j + 1) (by omega)).sub (h j hj)
  have : {x | guess g j (seen x j) = x j} = (score g (j + 1) - score g j) ⁻¹' {1} := by
    ext x
    by_cases hx : guess g j (seen x j) = x j
    · simp [score, Finset.sum_range_succ, hx]
    · simp [score, Finset.sum_range_succ, hx]; norm_num
  rw [this]
  exact hd.nullMeasurableSet_preimage (measurableSet_singleton 1)

/-- The joint input as a function of the hats, and its law in the game. -/
theorem measurable_seen : Measurable fun (x : Hats) (j : ℕ) => seen x j := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
  exact measurable_pi_apply (j + 1 + i)

/-- MAIN 3. The input-output map of the strategy is not measurable for the product σ-algebras, and
not a.e.-measurable for the law of the joint input in the game. -/
theorem ioMap_not_measurable {g : Hats → Hats} (hg : IsChoice g) :
    ¬ Measurable (ioMap g) ∧
      ¬ AEMeasurable (ioMap g) (fair.map fun (x : Hats) (j : ℕ) => seen x j) := by
  have h : ¬ AEMeasurable (ioMap g) (fair.map fun (x : Hats) (j : ℕ) => seen x j) := by
    intro hm
    obtain ⟨j, -, hj⟩ := guess_not_aemeasurable hg 0
    have h2 := hm.comp_measurable measurable_seen
    exact hj (aemeasurable_pi_iff.1 h2 j)
  exact ⟨fun hm => h hm.aemeasurable, h⟩

theorem measurable_of_measurable_dirac {α : Type*} [MeasurableSpace α] {f : α → ℕ → Bool}
    (h : Measurable fun a => Measure.dirac (f a)) : Measurable f := by
  intro s hs
  have h1 : Measurable fun a => Measure.dirac (f a) s := (Measure.measurable_coe hs).comp h
  have : f ⁻¹' s = (fun a => Measure.dirac (f a) s) ⁻¹' {1} := by
    ext a
    by_cases ha : f a ∈ s <;> simp [Measure.dirac_apply' _ hs, ha]
  rw [this]
  exact h1 (measurableSet_singleton 1)

/-- MAIN 4. The empirical model of the strategy is not a Markov kernel: it is not measurable as a
function of the joint input, nor along the joint inputs that the game uses. -/
theorem model_not_measurable {g : Hats → Hats} (hg : IsChoice g) :
    ¬ Measurable (model (ioMap g)) ∧
      ¬ Measurable fun x : Hats => model (ioMap g) fun j => seen x j := by
  have h : ¬ Measurable fun x : Hats => model (ioMap g) fun j => seen x j := by
    intro hm
    obtain ⟨j, -, hj⟩ := guess_not_aemeasurable hg 0
    exact hj ((measurable_pi_apply j).comp (measurable_of_measurable_dirac hm)).aemeasurable
  exact ⟨fun hm => h (hm.comp measurable_seen), h⟩

/-- Non-vacuity: a choice function exists, and with it a set of representatives. -/
theorem hypotheses_hold : ∃ g, IsChoice g ∧ ∀ x, ∃! y, y ∈ {z | g z = z} ∧ Tail y x := by
  obtain ⟨g, hg, -⟩ := exists_isChoice fun _ => false
  refine ⟨g, hg, fun x => ⟨g x, ⟨hg.const _ _ (hg.mem x), hg.mem x⟩, ?_⟩⟩
  rintro y ⟨hy, hyx⟩
  exact (show g y = y from hy).symm.trans (hg.const _ _ hyx)

/-- The measure is the intended one: any `n` prescribed bits have probability `2⁻ⁿ`. -/
theorem fair_cylinder (s : Finset ℕ) (c : Hats) :
    fair {x | ∀ j ∈ s, x j = c j} = (2⁻¹ : ENNReal) ^ s.card := by
  have h : {x : Hats | ∀ j ∈ s, x j = c j} = Set.pi s fun j => {c j} := by ext x; simp
  have hc : ∀ b, coin {b} = 2⁻¹ := by intro b; cases b <;> simp [coin]
  rw [h, fair, Measure.infinitePi_pi _ fun j _ => measurableSet_singleton _]
  simp [hc]

/-- A case without hypotheses: some strategy wins for all but finitely many players on every
input, and its input-output map is not measurable. -/
theorem winning_nonmeasurable_strategy : ∃ g : Hats → Hats,
    (∀ x, {j | guess g j (seen x j) ≠ x j}.Finite) ∧ ¬ Measurable (ioMap g) ∧
      ¬ Measurable (model (ioMap g)) := by
  obtain ⟨g, hg, -⟩ := exists_isChoice fun _ => false
  exact ⟨g, finite_losers hg, (ioMap_not_measurable hg).1, (model_not_measurable hg).1⟩

end HatChoice

#print axioms HatChoice.allWinFrom_not_nullMeasurable
#print axioms HatChoice.representatives_not_nullMeasurable
#print axioms HatChoice.win_event_not_nullMeasurable
#print axioms HatChoice.guess_not_aemeasurable
#print axioms HatChoice.score_not_aemeasurable
#print axioms HatChoice.ioMap_not_measurable
#print axioms HatChoice.model_not_measurable
#print axioms HatChoice.hypotheses_hold
#print axioms HatChoice.fair_cylinder
#print axioms HatChoice.winning_nonmeasurable_strategy