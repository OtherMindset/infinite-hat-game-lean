import LongTable.P_my97wjp6_f3xw44

/-!
# Full Bell boxes and no-signalling models on true colourings

The input of player `j` is an arbitrary assignment of hats to the players `j` sees, so two
players may be handed different colours for the same hat.  A full box gives a law of the
joint guess for every such joint input.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace R5.H5L.FullBox

open R3.H3

variable {V : Type*}

/-- The input of player `j`. -/
abbrev View (sees : V → V → Prop) (j : V) : Type _ := {i // sees j i} → Bool

/-- What player `j` sees of the colouring `x`. -/
def view (sees : V → V → Prop) (x : V → Bool) (j : V) : View sees j := fun i => x i.1

/-- Multi-party no-signalling for a full box. -/
def FullNoSig (sees : V → V → Prop) (P : (∀ j, View sees j) → Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V) (a b : ∀ j, View sees j), (∀ j ∈ F, a j = b j) →
    (P a).map F.restrict = (P b).map F.restrict

/-- The restriction of a no-signalling full box to true colourings satisfies `NoSig`. -/
theorem restriction_noSig {sees : V → V → Prop} (P : (∀ j, View sees j) → Measure (V → Bool))
    (h : FullNoSig sees P) (κ : Kernel (V → Bool) (V → Bool))
    (hκ : ∀ x, κ x = P (view sees x)) : NoSig sees κ := by
  intro F x y hxy
  rw [hκ, hκ]
  exact h F _ _ fun j hj => funext fun i => hxy j hj i.1 i.2

/-- For countably many colourings (finitely many players) the restriction is a kernel. -/
noncomputable def restrictKernel [Finite V] (sees : V → V → Prop)
    (P : (∀ j, View sees j) → Measure (V → Bool)) : Kernel (V → Bool) (V → Bool) :=
  ⟨fun x => P (view sees x), Measurable.of_discrete⟩

theorem restrictKernel_noSig [Finite V] {sees : V → V → Prop}
    (P : (∀ j, View sees j) → Measure (V → Bool)) (h : FullNoSig sees P) :
    NoSig sees (restrictKernel sees P) :=
  restriction_noSig P h _ fun _ => rfl

/-- Without a cycle of sight, the winners of a no-signalling full box, played on independent
fair hats, are independent fair coins. -/
theorem fullBox_winLaw_of_acyclic [Finite V] {sees : V → V → Prop} (hac : Acyclic sees)
    (P : (∀ j, View sees j) → Measure (V → Bool)) [∀ a, IsProbabilityMeasure (P a)]
    (h : FullNoSig sees P) : winLaw (restrictKernel sees P) = hats V := by
  have : IsMarkovKernel (restrictKernel sees P) := ⟨fun x =>
    (inferInstance : IsProbabilityMeasure (P (view sees x)))⟩
  exact winLaw_of_acyclic hac _ (restrictKernel_noSig P h).flip

/-! ## Nested views: every model is local -/

/-- A joint deterministic strategy: one function of its input for each player. -/
abbrev Strat (sees : V → V → Prop) : Type _ := ∀ j, View sees j → Bool

/-- The guesses of the strategy `s` on the joint input `a`. -/
def answer (sees : V → V → Prop) (a : ∀ j, View sees j) (s : Strat sees) : V → Bool :=
  fun j => s j (a j)

/-- Any two sets of seen hats are comparable by inclusion. -/
def Nested (sees : V → V → Prop) : Prop :=
  ∀ j k, (∀ i, sees k i → sees j i) ∨ (∀ i, sees j i → sees k i)

section Finite

variable [Fintype V] {sees : V → V → Prop}

lemma exists_top (hn : Nested sees) (F : Finset V) (hF : F.Nonempty) :
    ∃ j ∈ F, ∀ k ∈ F, ∀ i, sees k i → sees j i := by
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image
    (fun j => (Finset.univ.filter fun i => sees j i).card) hF
  refine ⟨j, hj, fun k hk i hi => ?_⟩
  rcases hn j k with h | h
  · exact h i hi
  · have hsub : (Finset.univ.filter fun i => sees j i) ⊆ Finset.univ.filter fun i => sees k i :=
      fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact h i hi
    have he := Finset.eq_of_subset_of_card_le hsub (hmax k hk)
    have : i ∈ Finset.univ.filter fun i => sees j i := by
      rw [he]; simpa using hi
    simpa using this

/-- For every finite set `F` of players, the joint law of their guesses under `κ` is produced
by a random deterministic strategy. -/
lemma local_on (hn : Nested sees) (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : NoSig sees κ) (F : Finset V) :
    ∃ μ : Measure (Strat sees), IsProbabilityMeasure μ ∧
      ∀ x, μ.map (fun s => F.restrict (answer sees (view sees x) s))
        = (κ x).map F.restrict := by
  induction hF : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨Measure.dirac fun _ _ => false, inferInstance, fun x => ?_⟩
      have : (fun s : Strat sees => (∅ : Finset V).restrict (answer sees (view sees x) s))
          = fun _ => (∅ : Finset V).restrict (fun _ => false) := by
        funext s k; exact absurd k.2 (Finset.notMem_empty _)
      have e2 : ((∅ : Finset V).restrict : (V → Bool) → _)
          = fun _ => (∅ : Finset V).restrict (fun _ => false) := by
        funext g k; exact absurd k.2 (Finset.notMem_empty _)
      rw [this, e2, Measure.map_const, Measure.map_const]
      simp
    obtain ⟨j, hj, htop⟩ := exists_top hn F hne
    set G := F.erase j with hG
    obtain ⟨ν, hν, hνx⟩ := ih G.card (hF ▸ Finset.card_erase_lt_of_mem hj) G rfl
    -- the earlier guesses that the strategy `s` produces when `j` is handed `v`
    let ext : View sees j → (V → Bool) := fun v i => if hi : sees j i then v ⟨i, hi⟩ else false
    let prev : Strat sees → View sees j → (G → Bool) := fun s v =>
      G.restrict (answer sees (view sees (ext v)) s)
    let E : (G → Bool) → Set (V → Bool) := fun c => G.restrict ⁻¹' {c}
    let q : View sees j → (G → Bool) → Measure Bool := fun v c =>
      if κ (ext v) (E c) = 0 then Measure.dirac false
      else (κ (ext v) (E c))⁻¹ • ((κ (ext v)).restrict (E c)).map (fun g => g j)
    have mj : Measurable fun g : V → Bool => g j := measurable_pi_apply j
    have hq : ∀ v c, IsProbabilityMeasure (q v c) := by
      intro v c
      by_cases h0 : κ (ext v) (E c) = 0
      · simp only [q, ite_eq_left h0]; infer_instance
      · simp only [q, ite_eq_right h0]
        constructor
        rw [Measure.smul_apply, Measure.map_apply mj MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
    let step : Strat sees → Measure (Strat sees) := fun s =>
      (Measure.pi fun v => q v (prev s v)).map (fun t => Function.update s j t)
    have hstep : ∀ s, IsProbabilityMeasure (step s) := fun s => by
      have : ∀ v, IsProbabilityMeasure (q v (prev s v)) := fun v => hq _ _
      exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance
    have mstep : Measurable step := Measurable.of_discrete
    refine ⟨ν.bind step, ⟨?_⟩, fun x => ?_⟩
    · rw [Measure.bind_apply MeasurableSet.univ mstep.aemeasurable]
      have : ∀ s, step s Set.univ = 1 := fun s => by
        have := hstep s
        exact measure_univ
      simp [this]
    refine Measure.ext_of_singleton fun c => ?_
    have mr : Measurable (F.restrict : (V → Bool) → _) := measurable_restr F
    have mrG : Measurable (G.restrict : (V → Bool) → _) := measurable_restr G
    have ma : Measurable fun s : Strat sees => F.restrict (answer sees (view sees x) s) :=
      Measurable.of_discrete
    have maG : Measurable fun s : Strat sees => G.restrict (answer sees (view sees x) s) :=
      Measurable.of_discrete
    have hGF : ∀ k ∈ G, k ∈ F := fun k hk => Finset.mem_of_mem_erase hk
    let c' : G → Bool := fun k => c ⟨k.1, hGF _ k.2⟩
    set v0 := view sees x j with hv0
    have hagree : ∀ i, sees j i → ext v0 i = x i := fun i hi => by
      simp [ext, v0, view, hi]
    have hprev : ∀ s, prev s v0 = G.restrict (answer sees (view sees x) s) := by
      intro s
      funext k
      change s k.1 (view sees (ext v0) k.1) = s k.1 (view sees x k.1)
      congr 1
      funext i
      exact hagree i.1 (htop k.1 (hGF _ k.2) i.1 i.2)
    have hslice : ∀ s, step s ((fun s => F.restrict (answer sees (view sees x) s)) ⁻¹' {c})
        = ((fun s => G.restrict (answer sees (view sees x) s)) ⁻¹' {c'}).indicator
            (fun _ => q v0 c' {c ⟨j, hj⟩}) s := by
      intro s
      have : ∀ v, IsProbabilityMeasure (q v (prev s v)) := fun v => hq _ _
      have hupd : ∀ t : View sees j → Bool,
          F.restrict (answer sees (view sees x) (Function.update s j t)) = c ↔
            G.restrict (answer sees (view sees x) s) = c' ∧ t v0 = c ⟨j, hj⟩ := by
        intro t
        have hself : answer sees (view sees x) (Function.update s j t) j = t v0 := by
          simp [answer, v0]
        have hoth : ∀ k, k ≠ j → answer sees (view sees x) (Function.update s j t) k
            = answer sees (view sees x) s k := fun k hk => by
          simp [answer, Function.update_of_ne hk]
        constructor
        · intro he
          refine ⟨funext fun k => ?_, ?_⟩
          · have hk : k.1 ≠ j := Finset.ne_of_mem_erase k.2
            have := congrFun he ⟨k.1, hGF _ k.2⟩
            simp only [Finset.restrict] at this ⊢
            rwa [hoth _ hk] at this
          · have := congrFun he ⟨j, hj⟩
            simp only [Finset.restrict] at this
            rwa [hself] at this
        · rintro ⟨h1, h2⟩
          funext k
          by_cases hk : k.1 = j
          · have : k = ⟨j, hj⟩ := Subtype.ext hk
            subst this
            simp only [Finset.restrict, hself, h2]
          · have hkG : k.1 ∈ G := Finset.mem_erase.2 ⟨hk, k.2⟩
            have := congrFun h1 ⟨k.1, hkG⟩
            simp only [Finset.restrict] at this ⊢
            rw [hoth _ hk, this]
      change ((Measure.pi fun v => q v (prev s v)).map (fun t => Function.update s j t)) _ = _
      rw [Measure.map_apply Measurable.of_discrete (ma (measurableSet_singleton _))]
      by_cases hs : G.restrict (answer sees (view sees x) s) = c'
      · have : (fun t => Function.update s j t) ⁻¹'
            ((fun s => F.restrict (answer sees (view sees x) s)) ⁻¹' {c})
            = Function.eval v0 ⁻¹' ({c ⟨j, hj⟩} : Set Bool) := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hupd, hs, true_and, Function.eval]
        rw [this, Set.indicator_of_mem (by simpa using hs),
          (measurePreserving_eval (fun v => q v (prev s v)) v0).measure_preimage
            (measurableSet_singleton _).nullMeasurableSet, hprev, hs]
      · have : (fun t => Function.update s j t) ⁻¹'
            ((fun s => F.restrict (answer sees (view sees x) s)) ⁻¹' {c}) = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hupd, hs, false_and,
            Set.mem_empty_iff_false]
        rw [this, Set.indicator_of_notMem (by simpa using hs), measure_empty]
    rw [Measure.map_apply ma (measurableSet_singleton _),
      Measure.bind_apply (ma (measurableSet_singleton _)) mstep.aemeasurable]
    simp only [hslice]
    rw [lintegral_indicator_const (maG (measurableSet_singleton _)),
      ← Measure.map_apply maG (measurableSet_singleton _), hνx x,
      Measure.map_apply mrG (measurableSet_singleton _),
      Measure.map_apply mr (measurableSet_singleton _)]
    -- the chain rule, with no-signalling moving from `ext v0` to `x`
    have hm : (κ (ext v0)).map F.restrict = (κ x).map F.restrict :=
      h F _ _ fun k hk i hi => hagree i (htop k hk i hi)
    have hmG : (κ (ext v0)).map G.restrict = (κ x).map G.restrict :=
      h G _ _ fun k hk i hi => hagree i (htop k (hGF _ hk) i hi)
    have e1 : κ (ext v0) (E c') = κ x (E c') := by
      have := congrArg (fun m : Measure (G → Bool) => m ({c'} : Set (G → Bool))) hmG
      simpa only [Measure.map_apply mrG (measurableSet_singleton _)] using this
    have e2 : κ (ext v0) (F.restrict ⁻¹' ({c} : Set (F → Bool))) = κ x (F.restrict ⁻¹' ({c} : Set (F → Bool))) := by
      have := congrArg (fun m : Measure (F → Bool) => m ({c} : Set (F → Bool))) hm
      simpa only [Measure.map_apply mr (measurableSet_singleton _)] using this
    have eset : (fun g : V → Bool => g j) ⁻¹' {c ⟨j, hj⟩} ∩ E c' = F.restrict ⁻¹' ({c} : Set (F → Bool)) := by
      ext g
      simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        funext k
        by_cases hk : k.1 = j
        · have : k = ⟨j, hj⟩ := Subtype.ext hk
          subst this; exact h1
        · exact congrFun h2 ⟨k.1, Finset.mem_erase.2 ⟨hk, k.2⟩⟩
      · intro he
        exact ⟨congrFun he ⟨j, hj⟩, funext fun k => congrFun he ⟨k.1, hGF _ k.2⟩⟩
    change q v0 c' {c ⟨j, hj⟩} * κ x (E c') = κ x (F.restrict ⁻¹' ({c} : Set (F → Bool)))
    by_cases h0 : κ (ext v0) (E c') = 0
    · have hx0 : κ x (E c') = 0 := e1 ▸ h0
      have : κ x (F.restrict ⁻¹' ({c} : Set (F → Bool))) = 0 :=
        measure_mono_null (eset ▸ Set.inter_subset_right) hx0
      rw [hx0, this, mul_zero]
    · have hs : MeasurableSet ({c ⟨j, hj⟩} : Set Bool) := measurableSet_singleton _
      simp only [q, ite_eq_right h0]
      rw [Measure.smul_apply, Measure.map_apply mj hs, Measure.restrict_apply (mj hs), eset,
        smul_eq_mul, e2, e1, mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel (e1 ▸ h0) (measure_ne_top _ _), one_mul]

/-- **Nested views give locality.** With finitely many players whose sets of seen hats are
totally ordered by inclusion, every no-signalling model on true colourings is a random
deterministic strategy. -/
theorem local_of_nested (hn : Nested sees) (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : NoSig sees κ) :
    ∃ μ : Measure (Strat sees), IsProbabilityMeasure μ ∧
      ∀ x, κ x = μ.map (answer sees (view sees x)) := by
  obtain ⟨μ, hμ, hx⟩ := local_on hn κ h Finset.univ
  refine ⟨μ, hμ, fun x => ?_⟩
  let back : (↥(Finset.univ : Finset V) → Bool) → (V → Bool) := fun d v => d ⟨v, Finset.mem_univ v⟩
  have mb : Measurable back := Measurable.of_discrete
  have := congrArg (fun m => m.map back) (hx x)
  rw [Measure.map_map mb Measurable.of_discrete,
    Measure.map_map mb (measurable_restr _)] at this
  have e : back ∘ (Finset.univ.restrict : (V → Bool) → _) = id := rfl
  rw [e, Measure.map_id] at this
  exact this.symm

/-- **Every such model is the restriction of a no-signalling full box.** -/
theorem exists_fullBox_of_nested (hn : Nested sees) (κ : Kernel (V → Bool) (V → Bool))
    [IsMarkovKernel κ] (h : NoSig sees κ) :
    ∃ P : (∀ j, View sees j) → Measure (V → Bool), (∀ a, IsProbabilityMeasure (P a)) ∧
      FullNoSig sees P ∧ ∀ x, P (view sees x) = κ x := by
  obtain ⟨μ, hμ, hx⟩ := local_of_nested hn κ h
  refine ⟨fun a => μ.map (answer sees a), fun a =>
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance, ?_, fun x =>
    (hx x).symm⟩
  intro F a b hab
  rw [Measure.map_map (measurable_restr F) Measurable.of_discrete,
    Measure.map_map (measurable_restr F) Measurable.of_discrete]
  congr 1
  funext s k
  change s k.1 (a k.1) = s k.1 (b k.1)
  rw [hab k.1 k.2]

end Finite

/-! ## The chain -/

lemma chain_nested (n : ℕ) : Nested fun j k : Fin n => j < k := fun j k => by
  rcases le_total j k with h | h
  · exact Or.inl fun i hi => lt_of_le_of_lt h hi
  · exact Or.inr fun i hi => lt_of_le_of_lt h hi

/-- For the chain on `n` players, the no-signalling models on true colourings are exactly the
restrictions of the no-signalling full boxes. -/
theorem chain_iff_fullBox (n : ℕ) (κ : Kernel (Fin n → Bool) (Fin n → Bool))
    [IsMarkovKernel κ] :
    NoSig (fun j k : Fin n => j < k) κ ↔
      ∃ P : (∀ j : Fin n, View (fun j k : Fin n => j < k) j) → Measure (Fin n → Bool),
        (∀ a, IsProbabilityMeasure (P a)) ∧ FullNoSig (fun j k : Fin n => j < k) P ∧
        ∀ x, P (view (fun j k : Fin n => j < k) x) = κ x := by
  constructor
  · exact exists_fullBox_of_nested (chain_nested n) κ
  · rintro ⟨P, _, hP, hx⟩
    exact restriction_noSig P hP κ fun x => (hx x).symm

/-- Non-vacuity: every sight relation has a no-signalling full box. -/
theorem exists_fullNoSig (sees : V → V → Prop) :
    ∃ P : (∀ j, View sees j) → Measure (V → Bool), (∀ a, IsProbabilityMeasure (P a)) ∧
      FullNoSig sees P :=
  ⟨fun _ => Measure.dirac fun _ => false, fun _ => inferInstance, fun _ _ _ _ => rfl⟩

end R5.H5L.FullBox

#print axioms R5.H5L.FullBox.restriction_noSig
#print axioms R5.H5L.FullBox.fullBox_winLaw_of_acyclic
#print axioms R5.H5L.FullBox.local_of_nested
#print axioms R5.H5L.FullBox.exists_fullBox_of_nested
#print axioms R5.H5L.FullBox.chain_iff_fullBox