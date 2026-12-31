import LongTable.P_my94vex1_x3mhp3
import Mathlib.Order.WellFounded

/-!
# Which sight structures force independent fair wins?

`V` is any set of players, each with a fair hat; `sees j i` says that player `j` sees hat `i`.
Main theorem: `win_laws_exactly` (the attainable laws of the pattern of winners, for every
sight relation), with the acyclic case `sightSym_eq_hats`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical

namespace R3.H3

variable {V : Type*}

/-- Independent fair hats on the players `V`. -/
noncomputable def hats (V : Type*) : Measure (V → Bool) := Measure.infinitePi fun _ => HatGame.fair

instance : IsProbabilityMeasure (hats V) := by unfold hats; infer_instance

/-- Entry `j` is `true` when the guess of player `j` is the colour of hat `j`. -/
def wins (p : (V → Bool) × (V → Bool)) : V → Bool := fun j => decide (p.2 j = p.1 j)

/-- Change the colour of one hat. -/
noncomputable def flip1 (i : V) (x : V → Bool) : V → Bool := fun k => if k = i then !x k else x k

/-- The law of (hats, guesses) for a kernel from hats to joint guesses. -/
noncomputable def play (κ : Kernel (V → Bool) (V → Bool)) : Measure ((V → Bool) × (V → Bool)) :=
  hats V ⊗ₘ κ

/-- The law of the pattern of winners. -/
noncomputable def winLaw (κ : Kernel (V → Bool) (V → Bool)) : Measure (V → Bool) :=
  (play κ).map wins

/-- Hat `i` is seen by nobody in `F`. -/
def Unseen (sees : V → V → Prop) (F : Finset V) (i : V) : Prop := ∀ j ∈ F, ¬ sees j i

/-- Multi-party no-signalling: for every finite set `F` of players, the joint law of their guesses
depends only on the hats that some member of `F` sees. -/
def NoSig (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) : Prop :=
  ∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
    (κ x).map F.restrict = (κ y).map F.restrict

/-- The weaker, almost-everywhere consequence that the proofs use. -/
def FlipNoSig (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) : Prop :=
  ∀ (F : Finset V), ∀ i ∈ F, Unseen sees F i →
    ∀ᵐ x ∂hats V, (κ (flip1 i x)).map F.restrict = (κ x).map F.restrict

/-- A law on win patterns is sight-symmetric when, on every finite set `F` of players, it does not
change if the result of a member unseen by `F` is reversed. -/
def SightSym (sees : V → V → Prop) (μ : Measure (V → Bool)) : Prop :=
  ∀ (F : Finset V), ∀ i ∈ F, Unseen sees F i →
    (μ.map (flip1 i)).map F.restrict = μ.map F.restrict

/-- A deterministic strategy: measurable, and player `j` uses only the hats that it sees. -/
structure IsStrategy (sees : V → V → Prop) (f : (V → Bool) → V → Bool) : Prop where
  meas : Measurable f
  sight : ∀ j x y, (∀ i, sees j i → x i = y i) → f x j = f y j

lemma measurable_flip1 (i : V) : Measurable (flip1 i) :=
  Measurable.of_eval fun k => (measurable_of_countable (fun b => if k = i then !b else b)).comp
    (measurable_pi_apply k)

lemma measurable_wins : Measurable (wins (V := V)) := by
  refine Measurable.of_eval fun j => ?_
  have h : Measurable fun p : (V → Bool) × (V → Bool) => (p.1 j, p.2 j) := by fun_prop
  exact (measurable_of_countable (fun q : Bool × Bool => decide (q.2 = q.1))).comp h

lemma measurable_restr (F : Finset V) : Measurable (F.restrict : (V → Bool) → _) :=
  Measurable.of_eval fun k => measurable_pi_apply k.1

lemma flip1_flip1 (i : V) (x : V → Bool) : flip1 i (flip1 i x) = x := by
  funext k; by_cases h : k = i <;> simp [flip1, h]

lemma hats_map_flip1 (i : V) : (hats V).map (flip1 i) = hats V := by
  unfold hats flip1
  rw [Measure.infinitePi_map_pi (μ := fun _ => HatGame.fair)
    (f := fun k b => if k = i then !b else b) (fun k => measurable_of_countable _)]
  congr 1
  funext k
  by_cases h : k = i
  · simpa [h] using HatGame.fair_map_not
  · simp [h]

instance (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] : IsProbabilityMeasure (play κ) := by
  unfold play; infer_instance

instance (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ] :
    IsProbabilityMeasure (winLaw κ) :=
  ⟨by rw [winLaw, Measure.map_apply measurable_wins .univ]; simp⟩

lemma NoSig.flip {sees : V → V → Prop} {κ : Kernel (V → Bool) (V → Bool)} (h : NoSig sees κ) :
    FlipNoSig sees κ := fun F i _ hi => ae_of_all _ fun x => h F _ _ fun j hj k hk => by
  have : k ≠ i := fun e => hi j hj (e ▸ hk)
  simp [flip1, this]

lemma wins_flip1 (i : V) (x a : V → Bool) : wins (flip1 i x, a) = flip1 i (wins (x, a)) := by
  have hb : ∀ b c : Bool, decide (b = !c) = !decide (b = c) := by decide
  funext k
  by_cases h : k = i <;> simp [wins, flip1, h, hb]

/-- **Flip symmetry.** The law of the pattern of winners is sight-symmetric. -/
theorem winLaw_sightSym {sees : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : FlipNoSig sees κ) : SightSym sees (winLaw κ) := by
  intro F i hiF hi
  ext T hT
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  rw [Measure.map_apply mr hT, Measure.map_apply mf (mr hT), Measure.map_apply mr hT, winLaw,
    Measure.map_apply measurable_wins (mf (mr hT)), Measure.map_apply measurable_wins (mr hT), play,
    Measure.compProd_apply (measurable_wins (mf (mr hT))),
    Measure.compProd_apply (measurable_wins (mr hT))]
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_wins (mr hT))
  conv_rhs => rw [← hats_map_flip1 i]
  rw [lintegral_map hm mf]
  refine lintegral_congr_ae ?_
  filter_upwards [h F i hiF hi] with x hx
  let T' : Set (F → Bool) := {c | F.restrict (flip1 i fun k =>
    if hk : k ∈ F then decide (c ⟨k, hk⟩ = x k) else false) ∈ T}
  have hT' : MeasurableSet T' := (Set.toFinite T').measurableSet
  have e1 : Prod.mk x ⁻¹' (wins ⁻¹' (flip1 i ⁻¹' (F.restrict ⁻¹' T))) = F.restrict ⁻¹' T' := by
    ext a
    simp only [Set.mem_preimage, T', Set.mem_ofPred_eq]
    have : F.restrict (flip1 i (wins (x, a))) = F.restrict (flip1 i fun k =>
        if hk : k ∈ F then decide (F.restrict a ⟨k, hk⟩ = x k) else false) := by
      funext k
      by_cases hk : k.1 = i
      · simp [flip1, wins, hiF, hk]
      · simp only [Finset.restrict, flip1, wins, hk, k.2, ite_false, dite_true]
        congr
    rw [this]
  have e2 : Prod.mk (flip1 i x) ⁻¹' (wins ⁻¹' (F.restrict ⁻¹' T)) =
      Prod.mk x ⁻¹' (wins ⁻¹' (flip1 i ⁻¹' (F.restrict ⁻¹' T))) := by
    ext a; simp only [Set.mem_preimage, wins_flip1]
  rw [e2, e1, ← Measure.map_apply mr hT', ← Measure.map_apply mr hT', hx]

/-! ## Every sight-symmetric law is attained -/

/-- Guesses that produce the win pattern `w` on the hats `x`. -/
def enc (p : (V → Bool) × (V → Bool)) : V → Bool := fun k => !(xor (p.2 k) (p.1 k))

lemma measurable_enc : Measurable (enc (V := V)) := by
  refine Measurable.of_eval fun j => ?_
  have h : Measurable fun p : (V → Bool) × (V → Bool) => (p.1 j, p.2 j) := by fun_prop
  exact (measurable_of_countable (fun q : Bool × Bool => !(xor q.2 q.1))).comp h

/-- Draw a win pattern from `μ`, independently of the hats, and guess accordingly. -/
noncomputable def patternKernel (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    Kernel (V → Bool) (V → Bool) :=
  (Kernel.id ×ₖ Kernel.const (V → Bool) μ).map enc

lemma patternKernel_apply (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] (x : V → Bool) :
    patternKernel μ x = μ.map fun w => enc (x, w) := by
  rw [patternKernel, Kernel.map_apply _ measurable_enc, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_enc measurable_prodMk_left]
  rfl

instance (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] : IsMarkovKernel (patternKernel μ) :=
  Kernel.IsMarkovKernel.map _ measurable_enc

lemma wins_enc (x w : V → Bool) : wins (x, enc (x, w)) = w := by
  have : ∀ a b : Bool, decide ((!(xor a b)) = b) = a := by decide
  funext k; exact this _ _

theorem winLaw_patternKernel (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    winLaw (patternKernel μ) = μ := by
  ext s hs
  have mE (x : V → Bool) : Measurable fun w => enc (x, w) := measurable_enc.comp measurable_prodMk_left
  rw [winLaw, Measure.map_apply measurable_wins hs, play,
    Measure.compProd_apply (measurable_wins hs)]
  have (x : V → Bool) : patternKernel μ x (Prod.mk x ⁻¹' (wins ⁻¹' s)) = μ s := by
    rw [patternKernel_apply, Measure.map_apply (mE x) (measurable_prodMk_left (measurable_wins hs))]
    congr 1
    ext w
    simp only [Set.mem_preimage, wins_enc]
  simp [this]

theorem patternKernel_noSig {sees : V → V → Prop} (μ : Measure (V → Bool)) [IsProbabilityMeasure μ]
    (h : SightSym sees μ) : NoSig sees (patternKernel μ) := by
  intro F x y hxy
  have mr := measurable_restr F
  have mE (x : V → Bool) : Measurable fun w => enc (x, w) := measurable_enc.comp measurable_prodMk_left
  -- the marginal on `F` only depends on the hats of `F`
  have loc (x y : V → Bool) (hx : ∀ k ∈ F, x k = y k) :
      (patternKernel μ x).map F.restrict = (patternKernel μ y).map F.restrict := by
    rw [patternKernel_apply, patternKernel_apply, Measure.map_map mr (mE x), Measure.map_map mr (mE y)]
    congr 1
    funext w k
    simp [enc, hx k.1 k.2]
  have step (x : V → Bool) (i : V) (hiF : i ∈ F) (hi : Unseen sees F i) :
      (patternKernel μ (flip1 i x)).map F.restrict = (patternKernel μ x).map F.restrict := by
    rw [patternKernel_apply, patternKernel_apply, Measure.map_map mr (mE _), Measure.map_map mr (mE _)]
    let G : (F → Bool) → F → Bool := fun c k => !(xor (c k) (x k))
    have mG : Measurable G := measurable_of_countable _
    have e1 : (F.restrict ∘ fun w => enc (x, w)) = G ∘ F.restrict := rfl
    have e2 : (F.restrict ∘ fun w => enc (flip1 i x, w)) = G ∘ F.restrict ∘ flip1 i := by
      funext w k
      by_cases hk : k.1 = i <;> simp [enc, G, flip1, hk]
    rw [e1, e2, ← Measure.map_map mG mr, ← Measure.map_map mG (mr.comp (measurable_flip1 i)),
      ← Measure.map_map mr (measurable_flip1 i), h F i hiF hi]
  -- change the differing hats one at a time
  have all (D : Finset V) (hD : ∀ i ∈ D, i ∈ F ∧ Unseen sees F i) :
      (patternKernel μ (fun k => if k ∈ D then !x k else x k)).map F.restrict =
        (patternKernel μ x).map F.restrict := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert i D hiD ih =>
      rw [← ih fun k hk => hD k (Finset.mem_insert_of_mem hk),
        ← step _ i (hD i (Finset.mem_insert_self _ _)).1 (hD i (Finset.mem_insert_self _ _)).2]
      congr 2
      funext k
      by_cases hk : k = i
      · subst hk; simp [flip1, hiD]
      · simp [flip1, hk]
  rw [← all (F.filter fun k => x k ≠ y k) fun i hi => ?_]
  · refine loc _ _ fun k hk => ?_
    by_cases e : x k = y k
    · simp [e]
    · simp only [Finset.mem_filter, hk, true_and, ne_eq, e, not_false_eq_true, ite_true]
      revert e; cases x k <;> cases y k <;> simp
  · rw [Finset.mem_filter] at hi
    exact ⟨hi.1, fun j hj hs => hi.2 (hxy j hj i hs)⟩

/-- **The attainable win laws, for every sight relation.** A probability law on win patterns is the
law of the winners of some measurable no-signalling model iff it is sight-symmetric. -/
theorem win_laws_exactly (sees : V → V → Prop) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ] :
    (∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧ winLaw κ = μ) ↔
      SightSym sees μ := by
  constructor
  · rintro ⟨κ, _, h, rfl⟩
    exact winLaw_sightSym κ h.flip
  · exact fun h => ⟨patternKernel μ, inferInstance, patternKernel_noSig μ h, winLaw_patternKernel μ⟩

/-! ## No cycle: the only law is that of independent fair coins -/

/-- Every nonempty finite set of players has a member that no member sees. -/
def HasUnseen (sees : V → V → Prop) : Prop :=
  ∀ F : Finset V, F.Nonempty → ∃ i ∈ F, Unseen sees F i

/-- No directed cycle of sight (a player who sees its own hat is a cycle of length one). -/
def Acyclic (sees : V → V → Prop) : Prop := ∀ i, ¬ Relation.TransGen sees i i

lemma seen_of_transGen {sees : V → V → Prop} {a b : V} (h : Relation.TransGen sees a b) :
    ∃ F : Finset V, a ∈ F ∧ b ∈ F ∧ (∃ j ∈ F, sees j b) ∧ ∀ i ∈ F, i ≠ a → ∃ j ∈ F, sees j i := by
  induction h with
  | single hab =>
    rename_i b
    refine ⟨{a, b}, by simp, by simp, ⟨a, by simp, hab⟩, fun i hi hne => ⟨a, by simp, ?_⟩⟩
    have : i = b := by simpa [hne] using hi
    exact this ▸ hab
  | tail _ hbc ih =>
    rename_i d c _
    obtain ⟨F, ha, hb, _, hF⟩ := ih
    refine ⟨insert c F, by simp [ha], by simp, ⟨d, by simp [hb], hbc⟩, fun i hi hne => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨d, by simp [hb], hbc⟩
    · obtain ⟨j, hj, hs⟩ := hF i hi hne
      exact ⟨j, by simp [hj], hs⟩

theorem acyclic_iff_hasUnseen (sees : V → V → Prop) : Acyclic sees ↔ HasUnseen sees := by
  constructor
  · intro h F hF
    let r : F → F → Prop := fun a b => Relation.TransGen sees a b
    have : IsTrans F r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
    have : Std.Irrefl r := ⟨fun a => h a⟩
    obtain ⟨m, _, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
      ⟨⟨hF.choose, hF.choose_spec⟩, trivial⟩
    exact ⟨m, m.2, fun j hj hs => hm ⟨j, hj⟩ trivial (Relation.TransGen.single hs)⟩
  · intro h i hi
    obtain ⟨F, ha, _, ⟨j, hj, hs⟩, hF⟩ := seen_of_transGen hi
    obtain ⟨k, hk, hu⟩ := h F ⟨i, ha⟩
    by_cases e : k = i
    · exact hu j hj (e ▸ hs)
    · obtain ⟨l, hl, hs⟩ := hF k hk e
      exact hu l hl hs

/-- The event that the results of the players in `F` are as in `c`. -/
def pat (F : Finset V) (c : V → Bool) : Set (V → Bool) := {w | ∀ k ∈ F, w k = c k}

lemma measurableSet_pat (F : Finset V) (c : V → Bool) : MeasurableSet (pat F c) := by
  have : pat F c = F.restrict ⁻¹' ({F.restrict c} : Set (F → Bool)) := by
    ext w; simp [pat, funext_iff, Finset.restrict]
  rw [this]
  exact measurable_restr F (Set.toFinite _).measurableSet

/-- Removing an unseen player from a pattern doubles its probability. -/
lemma pat_unseen {sees : V → V → Prop} {μ : Measure (V → Bool)} (h : SightSym sees μ)
    {F : Finset V} {i : V} (hiF : i ∈ F) (hi : Unseen sees F i) (c : V → Bool) :
    μ (pat F c) = 2⁻¹ * μ (pat (F.erase i) c) := by
  have mr := measurable_restr F
  have mf := measurable_flip1 (V := V) i
  have e : μ (pat F (flip1 i c)) = μ (pat F c) := by
    have h1 := congrArg (fun m : Measure (F → Bool) => m {F.restrict c}) (h F i hiF hi)
    have ms : MeasurableSet ({F.restrict c} : Set (F → Bool)) := measurableSet_singleton _
    simp only [Measure.map_apply mr ms, Measure.map_apply mf (mr ms)] at h1
    convert h1 using 2
    · ext w
      simp only [pat, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Finset.restrict, Subtype.forall, flip1]
      refine forall₂_congr fun k _ => ?_
      by_cases hk : k = i <;> simp [hk]
    · ext w; simp [pat, funext_iff, Finset.restrict]
  have u : pat (F.erase i) c = pat F c ∪ pat F (flip1 i c) := by
    ext w
    simp only [pat, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_erase]
    constructor
    · intro hw
      by_cases hc : w i = c i
      · exact Or.inl fun k hk => if e : k = i then e ▸ hc else hw k ⟨e, hk⟩
      · refine Or.inr fun k hk => ?_
        by_cases e : k = i
        · subst e; simp only [flip1, ite_true]; revert hc; cases w k <;> cases c k <;> simp
        · simpa [flip1, e] using hw k ⟨e, hk⟩
    · rintro (hw | hw) k ⟨hne, hk⟩
      · exact hw k hk
      · simpa [flip1, hne] using hw k hk
  have d : Disjoint (pat F c) (pat F (flip1 i c)) := by
    rw [Set.disjoint_left]
    intro w h1 h2
    have h1 := h1 i hiF
    have h2 := h2 i hiF
    rw [h1] at h2
    simp [flip1] at h2
  rw [u, measure_union d (measurableSet_pat _ _), e, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem hats_pat (F : Finset V) (c : V → Bool) : hats V (pat F c) = 2⁻¹ ^ F.card := by
  have : pat F c = (F : Set V).pi fun k => {c k} := by ext w; simp [pat, Set.mem_pi]
  rw [this, hats, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  have : ∀ b : Bool, HatGame.fair {b} = 2⁻¹ := by intro b; cases b <;> simp [HatGame.fair_apply]
  simp [this]

/-- With no cycle, a sight-symmetric law is that of independent fair coins. -/
theorem sightSym_eq_hats {sees : V → V → Prop} (hs : HasUnseen sees) (μ : Measure (V → Bool))
    [IsProbabilityMeasure μ] (h : SightSym sees μ) : μ = hats V := by
  have key : ∀ (n : ℕ) (F : Finset V), F.card = n → ∀ c, μ (pat F c) = 2⁻¹ ^ n := by
    intro n
    induction n with
    | zero =>
      intro F hF c
      rw [Finset.card_eq_zero.1 hF]
      simp [pat]
    | succ n ih =>
      intro F hF c
      obtain ⟨i, hiF, hi⟩ := hs F (Finset.card_pos.1 (by omega))
      rw [pat_unseen h hiF hi, ih _ (by rw [Finset.card_erase_of_mem hiF, hF]; rfl) c, pow_succ,
        mul_comm]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : ((s : Set V).pi t) = s.restrict ⁻¹' (Set.univ.pi fun k : s => t k) := by
    ext w; simp [Set.mem_pi, Finset.restrict]
  have h2 : μ.map s.restrict = (hats V).map s.restrict := by
    refine Measure.ext_of_singleton fun c => ?_
    have : s.restrict ⁻¹' ({c} : Set (s → Bool)) = pat s fun k => if hk : k ∈ s then c ⟨k, hk⟩ else false := by
      ext w
      simp only [pat, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Finset.restrict,
        Subtype.forall, Set.mem_ofPred_eq]
      exact forall₂_congr fun k hk => by simp [hk]
    rw [Measure.map_apply (measurable_restr s) (measurableSet_singleton _),
      Measure.map_apply (measurable_restr s) (measurableSet_singleton _), this,
      key _ s rfl, hats_pat]
  have ms : MeasurableSet (Set.univ.pi fun k : s => t k) := (Set.toFinite _).measurableSet
  rw [hpi, ← Measure.map_apply (measurable_restr s) ms, h2, Measure.map_apply (measurable_restr s) ms,
    ← hpi, hats, Measure.infinitePi_pi _ fun i _ => ht i]

/-- Non-vacuity: for every sight relation some model satisfies all the hypotheses above, and its
winners are independent fair coins. -/
theorem exists_noSig (sees : V → V → Prop) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧ winLaw κ = hats V := by
  refine (win_laws_exactly sees (hats V)).2 fun F i _ _ => ?_
  rw [hats_map_flip1]

end R3.H3

#print axioms R3.H3.win_laws_exactly
#print axioms R3.H3.sightSym_eq_hats
#print axioms R3.H3.acyclic_iff_hasUnseen
#print axioms R3.H3.exists_noSig