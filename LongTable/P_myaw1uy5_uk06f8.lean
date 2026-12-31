import LongTable.P_mya316qc_uififi

/-!
# Index codes of length 2 for the all-win gadget

A sight relation `sees p q` says that player `p` sees the hat of player `q`. A binary index code of
length 2 for it: a sender who knows all hats broadcasts two bits, and every player `p`, from the two
bits and the hats that `p` sees, recovers the own hat, for every hat assignment.

For the sight relation `seesW G` of post `mya316qc-uififi` such a code exists, linear or not, exactly
when the graph `G` is 3-colourable.
-/

open MeasureTheory
open R3.H3 R6.H6L.AllWin

namespace R9.I9.Code

/-- A binary index code of length 2 (block length 1): a broadcast `E x` of two bits and, for each
player `p`, a decoder `D p` that reads the two bits and only the hats that `p` sees, and returns
the hat of `p`. `sees p q` means that `p` sees (knows) the hat of `q`. -/
def IndexCode2 {V : Type*} (sees : V → V → Prop) : Prop :=
  ∃ (E : (V → Bool) → Bool × Bool) (D : V → Bool × Bool → (V → Bool) → Bool),
    (∀ p y x x', (∀ q, sees p q → x q = x' q) → D p y x = D p y x') ∧ ∀ x p, D p (E x) x = x p

/-- A linear index code of length 2: the same, where the broadcast is the sum, in
`ZMod 2 × ZMod 2`, of the vectors `a q` of the players `q` whose hat is `true`. -/
def LinIndexCode2 {V : Type*} [Fintype V] (sees : V → V → Prop) : Prop :=
  ∃ (a : V → ZMod 2 × ZMod 2) (D : V → ZMod 2 × ZMod 2 → (V → Bool) → Bool),
    (∀ p y x x', (∀ q, sees p q → x q = x' q) → D p y x = D p y x') ∧
      ∀ x p, D p (∑ q, if x q = true then a q else 0) x = x p

/-- **T3.** A linear code of length 2 is a code of length 2. -/
theorem code_of_linear {V : Type*} [Fintype V] {sees : V → V → Prop}
    (h : LinIndexCode2 sees) : IndexCode2 sees := by
  obtain ⟨a, D, hD, hdec⟩ := h
  have e : ZMod 2 × ZMod 2 ≃ Bool × Bool := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => e (∑ q, if x q = true then a q else 0), fun p y x => D p (e.symm y) x,
    fun p y x x' hx => hD p _ x x' hx, fun x p => ?_⟩
  simpa only [Equiv.symm_apply_apply] using hdec x p

/-- **T5.** A code of length 2 gives a deterministic strategy with which everybody wins with
probability at least `1/4`. -/
theorem strategy_of_code {V : Type*} [Finite V] {sees : V → V → Prop} (h : IndexCode2 sees) :
    ∃ f, IsStrategy sees f ∧ (1 / 4 : ℝ) ≤ (hats V).real {x | ∀ p, f x p = x p} := by
  obtain ⟨E, D, hD, hdec⟩ := h
  have : ∃ y : Bool × Bool, (1 / 4 : ℝ) ≤ (hats V).real {x | E x = y} := by
    by_contra hc
    push Not at hc
    have cover : (⋃ y ∈ (Finset.univ : Finset (Bool × Bool)), {x : V → Bool | E x = y})
        = Set.univ := by
      ext x; simp
    have le := measureReal_biUnion_finset_le (μ := hats V) Finset.univ
      (fun y : Bool × Bool => {x : V → Bool | E x = y})
    rw [cover, probReal_univ] at le
    have lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Bool × Bool)))
      Finset.univ_nonempty (fun y _ => hc y)
    have four : (∑ _y : Bool × Bool, (1 / 4 : ℝ)) = 1 := by simp
    linarith
  obtain ⟨y, hy⟩ := this
  refine ⟨fun x p => D p y x, ⟨measurable_of_finite _, fun p x x' hx => hD p y x x' hx⟩,
    le_trans hy (measureReal_mono (fun x hx p => ?_))⟩
  have hx' : E x = y := hx
  rw [← hx']
  exact hdec x p

private lemma two_vectors : ∀ α β τ : ZMod 2 × ZMod 2, α ≠ 0 → α ≠ β → τ = 0 ∨ τ = β →
    ¬ (α + τ = 0 ∨ α + τ = β) := by decide

/-- **A linear code from two vectors per player.** Suppose every player `p` has a vector `a p` and
all the other players that `p` does not see have one common vector `b p`, with `a p` neither `0` nor
`b p`. Then there is a linear code of length 2. -/
theorem linear_of_vectors {V : Type*} [Fintype V] {sees : V → V → Prop}
    (a b : V → ZMod 2 × ZMod 2) (h0 : ∀ p, a p ≠ 0) (hab : ∀ p, a p ≠ b p)
    (hb : ∀ p q, q ≠ p → ¬ sees p q → a q = b p) : LinIndexCode2 sees := by
  classical
  let S : V → (V → Bool) → ZMod 2 × ZMod 2 := fun p x =>
    ∑ q ∈ Finset.univ.erase p, if sees p q then (if x q = true then a q else 0) else 0
  refine ⟨a, fun p y x => decide (¬ (y - S p x = 0 ∨ y - S p x = b p)), ?_, ?_⟩
  · intro p y x x' hx
    have : S p x = S p x' := Finset.sum_congr rfl fun q _ => by
      by_cases hq : sees p q
      · rw [hx q hq]
      · simp [hq]
    simp only [this]
  · intro x p
    have two : ∀ z : ZMod 2 × ZMod 2, z + z = 0 := by decide
    have key : ∀ T : Finset V, (∀ q ∈ T, q ≠ p) →
        (∑ q ∈ T, if sees p q then 0 else (if x q = true then a q else 0)) = 0 ∨
        (∑ q ∈ T, if sees p q then 0 else (if x q = true then a q else 0)) = b p := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert q T hq ih =>
        intro hT
        have ih := ih fun r hr => hT r (Finset.mem_insert_of_mem hr)
        have hqp := hT q (Finset.mem_insert_self _ _)
        rw [Finset.sum_insert hq]
        by_cases hs : sees p q
        · simpa [hs] using ih
        by_cases hx : x q = true
        · rw [ite_eq_right hs, ite_eq_left hx, hb p q hqp hs]
          rcases ih with h | h <;> rw [h]
          · simp
          · simp [two]
        · simpa [hs, hx] using ih
    set t : ZMod 2 × ZMod 2 :=
      ∑ q ∈ Finset.univ.erase p, if sees p q then 0 else (if x q = true then a q else 0) with ht
    have tv : t = 0 ∨ t = b p := key _ fun q hq => Finset.ne_of_mem_erase hq
    have own : (∑ q, if x q = true then a q else 0) - S p x
        = (if x p = true then a p else 0) + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_sub_assoc]
      simp only [S, t, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    have m := two_vectors (a p) (b p) t (h0 p) (hab p) tv
    by_cases hx : x p = true
    · rw [ite_eq_left hx] at own
      rw [hx, decide_eq_true_eq, own]
      exact m
    · rw [ite_eq_right hx, zero_add] at own
      rw [Bool.not_eq_true] at hx
      rw [hx, decide_eq_false_iff_not, not_not, own]
      exact tv

/-- The three nonzero vectors of `ZMod 2 × ZMod 2`. -/
def vec (i : Fin 3) : ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 1)] i

/-- **T2.** A proper 3-colouring gives a linear code of length 2 for `seesW G`. -/
theorem linear_of_colorable {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Colorable 3) :
    LinIndexCode2 (seesW G) := by
  obtain ⟨c⟩ := hc
  have vne : ∀ i, vec i ≠ 0 := by decide
  have vinj : ∀ i j, vec i = vec j → i = j := by decide
  have F1 : ∀ i k : Fin 3, i + k ≠ i + k - 1 := by decide
  have F2 : ∀ i k : Fin 3, i + k = i + (k + 1) - 1 := by decide
  classical
  refine linear_of_vectors
    (fun q => if G.Adj q.1 q.2.1 then vec (c q.2.1 + q.2.2 - 1) else vec (c q.1 + q.2.2))
    (fun p => vec (c p.1 + p.2.2 - 1)) (fun p => ?_) (fun p => ?_) (fun p q hne hns => ?_)
  · split_ifs <;> exact vne _
  · split_ifs with h
    · intro e
      have e' := vinj _ _ e
      exact c.valid h (add_right_cancel (sub_left_inj.1 e')).symm
    · intro e
      have e' := vinj _ _ e
      exact F1 _ _ e'
  · have hid : Hidden G q p := by
      by_contra h
      exact hns ⟨hne.symm, h⟩
    rcases hid with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have : ¬ G.Adj q.1 q.2.1 := by rw [← h1]; exact G.irrefl
      rw [ite_eq_right this, h2, h3]
      congr 1
      exact F2 _ _
    · rw [ite_eq_left h1, h2]

/-- **T1.** A code of length 2 for `seesW G`, linear or not, forces a proper 3-colouring of `G`. -/
theorem colorable_of_code {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : IndexCode2 (seesW G)) : G.Colorable 3 := by
  obtain ⟨f, hf, hq⟩ := strategy_of_code h
  have le := all_win_le_quarter (G := G) _ (R6.H6L.AllWin.det_noSig hf)
  change (winLaw _).real (allW V) ≤ 1 / 4 at le
  rw [R6.H6L.AllWin.det_win hf] at le
  exact strategy_quarter_iff_colorable.1 ⟨f, hf, le_antisymm le hq⟩

/-- **T4.** 3-colourable iff a linear code of length 2 exists iff a code of length 2 exists. -/
theorem colorable_iff_linear_iff_code {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} :
    (G.Colorable 3 ↔ LinIndexCode2 (seesW G)) ∧
      (LinIndexCode2 (seesW G) ↔ IndexCode2 (seesW G)) :=
  ⟨⟨linear_of_colorable, fun h => colorable_of_code (code_of_linear h)⟩,
    ⟨code_of_linear, fun h => linear_of_colorable (colorable_of_code h)⟩⟩

/-! ## Witnesses and instances -/

private lemma tri : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk id fun h => h⟩

private lemma k4 : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨c⟩
  have inj : Function.Injective c := fun v w h => by
    by_contra hne
    exact c.valid hne h
  have := Fintype.card_le_of_injective c inj
  simp at this

/-- The gadget of the triangle has a linear code of length 2 (27 players). -/
theorem triangle_linear_instance : LinIndexCode2 (seesW (⊤ : SimpleGraph (Fin 3))) :=
  linear_of_colorable tri

theorem triangle_code_instance : IndexCode2 (seesW (⊤ : SimpleGraph (Fin 3))) :=
  code_of_linear triangle_linear_instance

theorem triangle_strategy_instance :
    ∃ f, IsStrategy (seesW (⊤ : SimpleGraph (Fin 3))) f ∧
      (1 / 4 : ℝ) ≤ (hats (Pl (Fin 3))).real {x | ∀ p, f x p = x p} :=
  strategy_of_code triangle_code_instance

theorem triangle_colorable_instance : (⊤ : SimpleGraph (Fin 3)).Colorable 3 :=
  colorable_of_code triangle_code_instance

/-- The gadget of the complete graph on four vertices has no code of length 2 (48 players). -/
theorem complete_four_no_code_instance : ¬ IndexCode2 (seesW (⊤ : SimpleGraph (Fin 4))) :=
  fun h => k4 (colorable_of_code h)

theorem complete_four_no_linear_instance : ¬ LinIndexCode2 (seesW (⊤ : SimpleGraph (Fin 4))) :=
  fun h => k4 (colorable_iff_linear_iff_code.1.2 h)

/-- Two players who see nobody, vectors `(1,0)`, `(0,1)`: a case of the vector lemma. -/
theorem two_blind_instance : LinIndexCode2 (fun _ _ : Fin 2 => False) :=
  linear_of_vectors ![(1, 0), (0, 1)] ![(0, 1), (1, 0)] (by decide) (by decide) (by
    intro p q h _
    revert h
    revert p q
    decide)

theorem code_of_linear_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop), LinIndexCode2 sees :=
  ⟨Pl (Fin 3), inferInstance, _, triangle_linear_instance⟩

theorem strategy_of_code_nonvacuous :
    ∃ (V : Type) (sees : V → V → Prop), Finite V ∧ IndexCode2 sees :=
  ⟨Pl (Fin 3), _, inferInstance, triangle_code_instance⟩

theorem linear_of_vectors_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (sees : V → V → Prop) (a b : V → ZMod 2 × ZMod 2),
      (∀ p, a p ≠ 0) ∧ (∀ p, a p ≠ b p) ∧ ∀ p q, q ≠ p → ¬ sees p q → a q = b p :=
  ⟨Fin 2, inferInstance, fun _ _ => False, ![(1, 0), (0, 1)], ![(0, 1), (1, 0)],
    by decide, by decide, by
      intro p q h _
      revert h
      revert p q
      decide⟩

theorem linear_of_colorable_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Colorable 3 :=
  ⟨Fin 3, inferInstance, _, tri⟩

theorem colorable_of_code_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Nonempty V ∧ IndexCode2 (seesW G) :=
  ⟨Fin 3, inferInstance, _, inferInstance, triangle_code_instance⟩

theorem colorable_iff_linear_iff_code_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : SimpleGraph V), Nonempty V :=
  ⟨Fin 3, inferInstance, ⊤, inferInstance⟩

end R9.I9.Code

#print axioms R9.I9.Code.code_of_linear
#print axioms R9.I9.Code.strategy_of_code
#print axioms R9.I9.Code.linear_of_vectors
#print axioms R9.I9.Code.linear_of_colorable
#print axioms R9.I9.Code.colorable_of_code
#print axioms R9.I9.Code.colorable_iff_linear_iff_code
#print axioms R9.I9.Code.triangle_linear_instance
#print axioms R9.I9.Code.triangle_code_instance
#print axioms R9.I9.Code.triangle_strategy_instance
#print axioms R9.I9.Code.triangle_colorable_instance
#print axioms R9.I9.Code.complete_four_no_code_instance
#print axioms R9.I9.Code.complete_four_no_linear_instance
#print axioms R9.I9.Code.two_blind_instance
#print axioms R9.I9.Code.code_of_linear_nonvacuous
#print axioms R9.I9.Code.strategy_of_code_nonvacuous
#print axioms R9.I9.Code.linear_of_vectors_nonvacuous
#print axioms R9.I9.Code.linear_of_colorable_nonvacuous
#print axioms R9.I9.Code.colorable_of_code_nonvacuous
#print axioms R9.I9.Code.colorable_iff_linear_iff_code_nonvacuous