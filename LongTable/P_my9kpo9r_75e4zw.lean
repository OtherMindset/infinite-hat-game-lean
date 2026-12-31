import LongTable.P_my9ke92l_5wefrt

/-!
# The chance that everybody in a finite set wins

A lower bound from a matrix over the field with two elements that fits the sight relation, and
an upper bound from any part of the set without a cycle of sight.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
open R3.H3 R5.H5.Mutual

namespace R5.H5L.Rank

variable {V W : Type*} {sees : V → V → Prop}

/-- **Lower bound.** Vectors `v` and forms `d` over `F₂` indexed by `W`, with odd diagonal on `A`
and with `j` seeing `i` wherever the entry `(j, i)` is odd. Some deterministic strategy makes all
of `A` win with probability at least `2^(-|W|)`. -/
theorem all_win_ge [Fintype W] (A : Finset V) (v d : V → W → Bool)
    (h1 : ∀ i ∈ A, Odd (Finset.univ.filter fun w => v i w = true ∧ d i w = true).card)
    (h2 : ∀ j ∈ A, ∀ i ∈ A, i ≠ j →
      Odd (Finset.univ.filter fun w => v j w = true ∧ d i w = true).card → sees j i) :
    ∃ f, IsStrategy sees f ∧
      (1 / 2 : ℝ) ^ Fintype.card W ≤ (hats V).real {x | ∀ j ∈ A, f x j = x j} := by
  let used : V → Finset V := fun j =>
    A.filter fun i => Odd (Finset.univ.filter fun w => v j w = true ∧ d i w = true).card
  let S : (V → Bool) → W → ℤ := fun x w => ∏ i ∈ A, if d i w = true then sg (x i) else 1
  have prod_used (j : V) (x : V → Bool) :
      ∏ i ∈ used j, sg (x i) = ∏ w ∈ Finset.univ.filter (fun w => v j w = true), S x w := by
    simp only [S, used]
    rw [Finset.prod_comm, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_filter, sg_pow]
  have msg (i : V) : Measurable fun x : V → Bool => sg (x i) := by
    have h : Measurable fun x : V → Bool => x i := measurable_pi_apply i
    exact (measurable_of_countable sg).comp h
  have mS (w : W) : Measurable fun x => S x w := Finset.measurable_fun_prod _ fun i _ => by
    by_cases h : d i w = true
    · simpa [h] using msg i
    · simp [h]
  have S_sign (x : V → Bool) (w : W) : S x w = 1 ∨ S x w = -1 := by
    refine Finset.prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun i _ => ?_
    · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    · by_cases h : d i w = true
      · cases x i <;> simp [h, sg]
      · simp [h]
  let g : (V → Bool) → W → Bool := fun x w => decide (S x w = 1)
  have mg : Measurable g := Measurable.of_eval fun w =>
    (measurable_of_countable fun z : ℤ => decide (z = 1)).comp (mS w)
  have val : ∃ y : W → Bool, (1 / 2 : ℝ) ^ Fintype.card W ≤ (hats V).real (g ⁻¹' {y}) := by
    by_contra hc
    push Not at hc
    have h3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun y (_ : y ∈ Finset.univ) => hc y
    rw [sum_measureReal_preimage_singleton (μ := hats V) Finset.univ (f := g)
      fun y _ => mg (measurableSet_singleton y), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at h3
    simp only [Fintype.card_fun, Fintype.card_bool, Finset.coe_univ, Set.preimage_univ,
      probReal_univ] at h3
    push_cast at h3
    rw [← mul_pow] at h3
    norm_num at h3
  obtain ⟨y, hy⟩ := val
  let s : W → ℤ := fun w => if y w then 1 else -1
  let f : (V → Bool) → V → Bool := fun x j =>
    decide ((∏ w ∈ Finset.univ.filter (fun w => v j w = true), s w) *
      ∏ i ∈ (used j).erase j, sg (x i) = 1)
  have hf : ∀ j ∈ A, ∀ i ∈ (used j).erase j, sees j i := by
    intro j hj i hi
    obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hi
    obtain ⟨hiA, hodd⟩ := Finset.mem_filter.1 hu
    exact h2 j hj i hiA hne hodd
  -- players outside `A` guess `true`
  let f' : (V → Bool) → V → Bool := fun x j => if j ∈ A then f x j else true
  have str : IsStrategy sees f' := by
    refine ⟨Measurable.of_eval fun j => ?_, fun j x x' h => ?_⟩
    · by_cases hj : j ∈ A
      · simp only [f', ite_eq_left hj]
        exact (measurable_of_countable fun z : ℤ => decide (_ * z = 1)).comp
          (Finset.measurable_fun_prod _ fun i _ => msg i)
      · simp only [f', ite_eq_right hj]; exact measurable_const
    · by_cases hj : j ∈ A
      · have : ∏ i ∈ (used j).erase j, sg (x i) = ∏ i ∈ (used j).erase j, sg (x' i) :=
          Finset.prod_congr rfl fun i hi => by rw [h i (hf j hj i hi)]
        simp only [f', ite_eq_left hj, f, this]
      · simp only [f', ite_eq_right hj]
  refine ⟨f', str, hy.trans (measureReal_mono fun x hx j hj => ?_)⟩
  have hS : S x = s := by
    funext w
    have : decide (S x w = 1) = y w := congrFun hx w
    rcases S_sign x w with h | h <;> simp [h] at this <;> simp [s, h, ← this]
  have self : j ∈ used j := Finset.mem_filter.2 ⟨hj, h1 j hj⟩
  have e := prod_used j x
  rw [hS, ← Finset.mul_prod_erase _ _ self] at e
  have : (∏ w ∈ Finset.univ.filter (fun w => v j w = true), s w) *
      ∏ i ∈ (used j).erase j, sg (x i) = sg (x j) := by
    rw [← e, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => sg_sq (x i),
      Finset.prod_const_one, mul_one]
  simp only [f', ite_eq_left hj, f, this]
  cases x j <;> decide

/-- **Upper bound.** If every nonempty part of `B ⊆ A` has a member that no member of the part
sees, then in every model all of `A` wins with probability at most `2^(-|B|)`. -/
theorem all_win_le (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] (hκ : NoSig sees κ)
    {A B : Finset V} (hBA : B ⊆ A)
    (hB : ∀ F ⊆ B, F.Nonempty → ∃ i ∈ F, Unseen sees F i) :
    (winLaw κ).real {w | ∀ j ∈ A, w j = true} ≤ (1 / 2 : ℝ) ^ B.card := by
  have hs := winLaw_sightSym κ hκ.flip
  have key : ∀ (n : ℕ) (F : Finset V), F ⊆ B → F.card = n →
      winLaw κ (pat F fun _ => true) = 2⁻¹ ^ n := by
    intro n
    induction n with
    | zero =>
      intro F _ hF
      rw [Finset.card_eq_zero.1 hF]
      simp [pat]
    | succ n ih =>
      intro F hFB hF
      obtain ⟨i, hiF, hi⟩ := hB F hFB (Finset.card_pos.1 (by omega))
      rw [pat_unseen hs hiF hi, ih _ ((Finset.erase_subset _ _).trans hFB)
        (by rw [Finset.card_erase_of_mem hiF, hF]; rfl), pow_succ, mul_comm]
  have sub : {w : V → Bool | ∀ j ∈ A, w j = true} ⊆ pat B fun _ => true :=
    fun w hw j hj => hw j (hBA hj)
  refine (measureReal_mono sub).trans (le_of_eq ?_)
  rw [measureReal_def, key _ B subset_rfl rfl, ENNReal.toReal_pow]
  simp

/-! ## The tensor power of the Fano matrix -/

/-- Player `j` sees player `i ≠ j` when every coordinate pair has an odd entry. -/
def tsees (t : ℕ) (j i : Fin t → Fin 7) : Prop := j ≠ i ∧ ∀ l, Odd (cm (j l) (i l))

/-- No two players see each other mutually. -/
theorem tsees_no_mutual (t : ℕ) (j i : Fin t → Fin 7) : ¬ (tsees t j i ∧ tsees t i j) :=
  fun ⟨h1, h2⟩ => h1.1 <| funext fun l => cm_antisymm _ _ (h1.2 l) (h2.2 l)

/-- **The gap.** Among `7^t` players, none of them seeing each other mutually, everybody wins
with probability at least `2^(-3^t)` under a deterministic strategy. -/
theorem tensor_all_win (t : ℕ) :
    ∃ f, IsStrategy (tsees t) f ∧
      (1 / 2 : ℝ) ^ (3 ^ t) ≤ (hats (Fin t → Fin 7)).real {x | ∀ j, f x j = x j} := by
  let v : (Fin t → Fin 7) → (Fin t → Fin 3) → Bool := fun j w => decide (∀ l, gm (j l) (w l) = true)
  let d : (Fin t → Fin 7) → (Fin t → Fin 3) → Bool := fun i w => decide (∀ l, dm (i l) (w l) = true)
  have card (j i : Fin t → Fin 7) :
      (Finset.univ.filter fun w => v j w = true ∧ d i w = true).card = ∏ l, cm (j l) (i l) := by
    unfold cm
    rw [← Fintype.card_piFinset fun l : Fin t =>
      Finset.univ.filter fun s => gm (j l) s = true ∧ dm (i l) s = true]
    congr 1
    ext w
    simp [v, d, Fintype.mem_piFinset, forall_and]
  have odd (j i : Fin t → Fin 7) :
      Odd (Finset.univ.filter fun w => v j w = true ∧ d i w = true).card ↔
        ∀ l, Odd (cm (j l) (i l)) := by
    have (s : Finset (Fin t)) : Odd (∏ l ∈ s, cm (j l) (i l)) ↔ ∀ l ∈ s, Odd (cm (j l) (i l)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih]; simp
    rw [card, this]
    simp
  obtain ⟨f, hf, h⟩ := all_win_ge (sees := tsees t) Finset.univ v d
    (fun i _ => (odd i i).2 fun _ => cm_self _)
    (fun j _ i _ hne ho => ⟨hne.symm, (odd j i).1 ho⟩)
  refine ⟨f, hf, ?_⟩
  simpa using h

end R5.H5L.Rank

#print axioms R5.H5L.Rank.all_win_ge
#print axioms R5.H5L.Rank.all_win_le
#print axioms R5.H5L.Rank.tensor_all_win