import LongTable.P_my98x91o_biz2is
import LongTable.P_mya3iv6z_05c4k6

/-!
# The two largest values are attained

`A` is a finite set of players of any set `V`, with any sight relation.

* `gramMax sees A` is the supremum of the entry sums of the positive semidefinite real matrices on `A`
  with unit diagonal and zeros at distinct players who do not both see each other. Some such matrix
  attains it.
* `modelMax sees A` is the supremum, over the measurable no-signalling kernels, of the mean square of
  the sum over `A` of the scores (`1` for a right guess, `-1` for a wrong one). Some such kernel attains
  it. For countable `V` this is `R6.H6.Max.exists_max` of post `mya3iv6z-05c4k6`. For any `V` the players
  outside `A` do not change the value (`modelMax_restrict`), so the finite case suffices.

Definitions from imported posts: `NoSig`, `SightSym`, `winLaw`, `hats` (#my97tcuq-zapemp),
`meanSquare`, `modelMax` (#my98s5n6-x59lg2), `IsSightGram`, `gramMax` (#my98x91o-biz2is). The two
reader's forms write them out.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open R3.H3

namespace R11.H11C.Att

variable {V : Type*}

/-! ## Matrices -/

lemma entry_le {n : Type*} [Fintype n] {M : Matrix n n ℝ} (h : M.PosSemidef) (h1 : ∀ i, M i i = 1)
    (i j : n) : |M i j| ≤ 1 := by
  have hs : M j i = M i j := by simpa using h.isHermitian.apply i j
  have key (t : ℝ) : 0 ≤ 1 + 2 * t * M i j + t ^ 2 := by
    have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j t)
    simp only [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      Matrix.mulVec_single, single_dotProduct, h1, hs, Pi.smul_apply, Matrix.col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at q
    linarith
  rw [abs_le]
  constructor <;> linarith [key 1, key (-1)]

lemma isCompact_gram (sees : V → V → Prop) (A : Finset V) :
    IsCompact {M : Matrix A A ℝ | IsSightGram sees A M} := by
  have hbox : IsCompact (Set.univ.pi fun _ : A => Set.univ.pi fun _ : A => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have e : {M : Matrix A A ℝ | IsSightGram sees A M} =
      (⋂ (i : A) (j : A), {M | M j i = M i j}) ∩ (⋂ c : A → ℝ, {M | 0 ≤ star c ⬝ᵥ M.mulVec c}) ∩
        ((⋂ i, {M | M i i = 1}) ∩
          ⋂ (i : A) (j : A) (_ : i ≠ j ∧ ¬ (sees i j ∧ sees j i)), {M | M i j = 0}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · exact fun h => ⟨⟨fun i j => by simpa using h.psd.isHermitian.apply i j, h.psd.dotProduct_mulVec_nonneg⟩, h.diag,
        fun i j hij => h.zero i j hij.1 hij.2⟩
    · exact fun h => ⟨.of_dotProduct_mulVec_nonneg (.ext fun i j => by simpa using h.1.1 i j) h.1.2, h.2.1,
        fun i j h1 h2 => h.2.2 i j ⟨h1, h2⟩⟩
  have ent (i j : A) : Continuous fun M : Matrix A A ℝ => M i j :=
    (continuous_apply j).comp (continuous_apply i)
  refine hbox.of_isClosed_subset ?_ ?_
  · rw [e]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (ent j i) (ent i j)
    · exact isClosed_iInter fun c => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (ent i i) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (ent i j) continuous_const
  · intro M hM i _ j _
    exact abs_le.1 (entry_le (IsSightGram.psd hM) (IsSightGram.diag hM) i j)

lemma one_isSightGram (sees : V → V → Prop) (A : Finset V) :
    IsSightGram sees A (1 : Matrix A A ℝ) :=
  ⟨Matrix.PosSemidef.one, fun i => by simp, fun i j hij _ => by simp [hij]⟩

/-- **`gramMax` is attained**, for every sight relation and every finite set of players. -/
theorem gramMax_attained (sees : V → V → Prop) (A : Finset V) :
    ∃ M : Matrix A A ℝ, IsSightGram sees A M ∧ ∑ i, ∑ j, M i j = gramMax sees A := by
  have hf : Continuous fun M : Matrix A A ℝ => ∑ i, ∑ j, M i j :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply j).comp (continuous_apply i)
  obtain ⟨M, hM, hmax⟩ := (isCompact_gram sees A).exists_isMaxOn ⟨1, one_isSightGram sees A⟩
    hf.continuousOn
  refine ⟨M, hM, le_antisymm (le_csSup (gram_bddAbove sees A) ⟨M, hM, rfl⟩) ?_⟩
  refine csSup_le ⟨_, 1, one_isSightGram sees A, rfl⟩ ?_
  rintro r ⟨N, hN, rfl⟩
  exact hmax hN

/-- **Reader's form.** Among the positive semidefinite real matrices on `A` with unit diagonal and
zeros at distinct players who do not both see each other, one has the largest entry sum, and that
sum is `gramMax sees A`. -/
theorem gram_reader (sees : V → V → Prop) (A : Finset V) :
    ∃ M : Matrix A A ℝ,
      (M.PosSemidef ∧ (∀ i, M i i = 1) ∧
        ∀ i j : A, i ≠ j → ¬ (sees i j ∧ sees j i) → M i j = 0) ∧
      (∀ N : Matrix A A ℝ, N.PosSemidef → (∀ i, N i i = 1) →
        (∀ i j : A, i ≠ j → ¬ (sees i j ∧ sees j i) → N i j = 0) →
          ∑ i, ∑ j, N i j ≤ ∑ i, ∑ j, M i j) ∧
      ∑ i, ∑ j, M i j = gramMax sees A := by
  obtain ⟨M, hM, e⟩ := gramMax_attained sees A
  exact ⟨M, ⟨hM.psd, hM.diag, hM.zero⟩, fun N h1 h2 h3 =>
    e ▸ le_csSup (gram_bddAbove sees A) ⟨N, ⟨h1, h2, h3⟩, rfl⟩, e⟩

/-! ## Kernels: the players outside `A` do not matter -/

/-- The sight relation among the players of `A`. -/
def sub (sees : V → V → Prop) (A : Finset V) (i j : A) : Prop := sees i j

/-- Results for all players from results on `A` and results for the others. -/
noncomputable def ext (A : Finset V) (q : (A → Bool) × (V → Bool)) : V → Bool :=
  fun v => if hv : v ∈ A then q.1 ⟨v, hv⟩ else q.2 v

lemma measurable_ext (A : Finset V) : Measurable (ext A) := by
  refine Measurable.of_eval fun v => ?_
  by_cases hv : v ∈ A
  · simp only [ext, hv, dite_true]; fun_prop
  · simp only [ext, hv, dite_false]; fun_prop

lemma prob_map {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {ν : Measure S}
    [IsProbabilityMeasure ν] {f : S → T} (hf : Measurable f) : IsProbabilityMeasure (ν.map f) :=
  ⟨by rw [Measure.map_apply hf .univ]; simp⟩

/-- The restriction of a sight-symmetric law to `A` is sight-symmetric. -/
lemma restrict_sightSym {sees : V → V → Prop} {μ : Measure (V → Bool)} (h : SightSym sees μ)
    (A : Finset V) : SightSym (sub sees A) (μ.map A.restrict) := by
  intro F i hiF hi
  let F' : Finset V := F.map (Function.Embedding.subtype _)
  let g : (F' → Bool) → F → Bool := fun c k => c ⟨k.1.1, Finset.mem_map_of_mem _ k.2⟩
  have mg : Measurable g := Measurable.of_eval fun k => measurable_pi_apply _
  have mA := measurable_restr A
  have mF := measurable_restr F
  have mF' := measurable_restr F'
  have mi := measurable_flip1 (V := A) i
  have mi' := measurable_flip1 (V := V) i.1
  have e1 : (F.restrict ∘ A.restrict : (V → Bool) → F → Bool) =
      g ∘ (F'.restrict : (V → Bool) → F' → Bool) := rfl
  have e2 : flip1 i ∘ A.restrict = A.restrict ∘ flip1 i.1 := by
    funext w k
    by_cases hk : k = i
    · subst hk; simp [flip1, Finset.restrict]
    · have hk' : k.1 ≠ i.1 := fun e => hk (Subtype.ext e)
      simp [flip1, Finset.restrict, hk, hk']
  have h' := h F' i.1 (Finset.mem_map_of_mem _ hiF) (by
    intro j hj hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
    exact hi k hk hs)
  rw [Measure.map_map mi mA, e2, ← Measure.map_map mA mi', Measure.map_map mF mA,
    Measure.map_map mF mA, e1, ← Measure.map_map mg mF', ← Measure.map_map mg mF', h']

/-- A sight-symmetric law on `A`, with independent fair coins for the other players, is
sight-symmetric. -/
lemma ext_sightSym {sees : V → V → Prop} {A : Finset V} {ν : Measure (A → Bool)}
    [IsProbabilityMeasure ν] (h : SightSym (sub sees A) ν) :
    SightSym sees ((ν.prod (hats V)).map (ext A)) := by
  intro F i hiF hi
  have me := measurable_ext A
  have mF := measurable_restr F
  have mi := measurable_flip1 (V := V) i
  by_cases hA : i ∈ A
  · let F' : Finset A := F.subtype (· ∈ A)
    let G : (F' → Bool) × (V → Bool) → F → Bool := fun q k =>
      if hk : k.1 ∈ A then q.1 ⟨⟨k.1, hk⟩, Finset.mem_subtype.2 k.2⟩ else q.2 k.1
    have mG : Measurable G := by
      refine Measurable.of_eval fun k => ?_
      by_cases hk : k.1 ∈ A
      · simp only [G, hk, dite_true]; fun_prop
      · simp only [G, hk, dite_false]; fun_prop
    have mF' := measurable_restr F'
    have mi' := measurable_flip1 (V := A) ⟨i, hA⟩
    have e1 : F.restrict ∘ ext A = G ∘ Prod.map F'.restrict id := by
      funext q k
      by_cases hk : k.1 ∈ A <;> simp [Finset.restrict, ext, G, hk]
    have e2 : flip1 i ∘ ext A = ext A ∘ Prod.map (flip1 ⟨i, hA⟩) id := by
      funext q k
      by_cases hk : k ∈ A
      · simp [flip1, ext, hk]
      · have : k ≠ i := fun e => hk (e ▸ hA)
        simp [flip1, ext, hk, this]
    have h' := h F' ⟨i, hA⟩ (Finset.mem_subtype.2 hiF)
      (fun j hj hs => hi j.1 (Finset.mem_subtype.1 hj) hs)
    have := prob_map (ν := ν) mi'
    rw [Measure.map_map mi me, e2, ← Measure.map_map me (mi'.prodMap measurable_id),
      Measure.map_map mF me, Measure.map_map mF me, e1,
      ← Measure.map_map mG (mF'.prodMap measurable_id),
      ← Measure.map_map mG (mF'.prodMap measurable_id),
      ← Measure.map_prod_map _ _ mi' measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ mF' measurable_id, ← Measure.map_prod_map _ _ mF' measurable_id, h']
  · have e2 : flip1 i ∘ ext A = ext A ∘ Prod.map id (flip1 i) := by
      funext q k
      by_cases hk : k ∈ A
      · have : k ≠ i := fun e => hA (e ▸ hk)
        simp [flip1, ext, hk, this]
      · simp [flip1, ext, hk]
    rw [Measure.map_map mi me, e2, ← Measure.map_map me (measurable_id.prodMap mi),
      ← Measure.map_prod_map _ _ measurable_id mi, Measure.map_id, hats_map_flip1]

lemma sum_restrict (A : Finset V) (w : V → Bool) :
    ∑ i ∈ A, sgn i w = ∑ i : A, sgn i (A.restrict w) := by
  rw [← Finset.sum_coe_sort A]; rfl

lemma measurable_sq {W : Type*} (B : Finset W) :
    Measurable fun w : W → Bool => (∑ i ∈ B, sgn i w) ^ 2 :=
  (Finset.measurable_fun_sum B fun i _ => measurable_sgn i).pow_const 2

/-- From a kernel for all players to one for the players of `A` alone, with the same mean square. -/
lemma to_sub {sees : V → V → Prop} (κ : Kernel (V → Bool) (V → Bool)) [IsMarkovKernel κ]
    (h : NoSig sees κ) (A : Finset V) :
    ∃ κ' : Kernel (A → Bool) (A → Bool), IsMarkovKernel κ' ∧ NoSig (sub sees A) κ' ∧
      meanSquare κ' Finset.univ = meanSquare κ A := by
  have := prob_map (ν := winLaw κ) (measurable_restr A)
  obtain ⟨κ', hm, hκ, hw⟩ := (win_laws_exactly (sub sees A) ((winLaw κ).map A.restrict)).2
    (restrict_sightSym (winLaw_sightSym κ h.flip) A)
  refine ⟨κ', hm, hκ, ?_⟩
  rw [meanSquare_eq, meanSquare_eq, hw, integral_map (measurable_restr A).aemeasurable
    (measurable_sq _).aestronglyMeasurable]
  simp_rw [sum_restrict A]

/-- From a kernel for the players of `A` alone to one for all players, with the same mean square. -/
lemma of_sub {sees : V → V → Prop} {A : Finset V} (κ' : Kernel (A → Bool) (A → Bool))
    [IsMarkovKernel κ'] (h : NoSig (sub sees A) κ') :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      meanSquare κ A = meanSquare κ' Finset.univ := by
  have := prob_map (ν := (winLaw κ').prod (hats V)) (measurable_ext A)
  obtain ⟨κ, hm, hκ, hw⟩ := (win_laws_exactly sees (((winLaw κ').prod (hats V)).map (ext A))).2
    (ext_sightSym (winLaw_sightSym κ' h.flip))
  refine ⟨κ, hm, hκ, ?_⟩
  rw [meanSquare_eq, meanSquare_eq, hw, integral_map (measurable_ext A).aemeasurable
    (measurable_sq _).aestronglyMeasurable]
  have e (q : (A → Bool) × (V → Bool)) :
      (∑ i ∈ A, sgn i (ext A q)) ^ 2 = (∑ i : A, sgn i q.1) ^ 2 := by
    rw [sum_restrict]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [sgn, ext, Finset.restrict]
  simp_rw [e]
  rw [integral_fun_fst (fun w : A → Bool => (∑ i : A, sgn i w) ^ 2)]
  simp

/-- `modelMax` on `A` depends only on the players of `A` and on who sees whom among them. -/
theorem modelMax_restrict (sees : V → V → Prop) (A : Finset V) :
    modelMax sees A = modelMax (fun i j : A => sees i j) Finset.univ := by
  unfold modelMax
  congr 1
  ext r
  constructor
  · rintro ⟨κ, _, hκ, rfl⟩
    obtain ⟨κ', hm, h, e⟩ := to_sub κ hκ A
    exact ⟨κ', hm, h, e.symm⟩
  · rintro ⟨κ', _, hκ, rfl⟩
    obtain ⟨κ, hm, h, e⟩ := of_sub (sees := sees) κ' hκ
    exact ⟨κ, hm, h, e.symm⟩

/-- **`modelMax` is attained**, for every set of players, countable or not, every sight relation and
every finite set `A` of players. -/
theorem modelMax_attained (sees : V → V → Prop) (A : Finset V) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSig sees κ ∧
      meanSquare κ A = modelMax sees A := by
  obtain ⟨κ', _, hκ', e'⟩ := R6.H6.Max.exists_max (sub sees A) Finset.univ
  obtain ⟨κ, hm, hκ, e⟩ := of_sub (sees := sees) κ' hκ'
  exact ⟨κ, hm, hκ, e.trans (e'.trans (modelMax_restrict sees A).symm)⟩

/-! ## Reader's form for kernels -/

/-- A fair coin: `true` and `false` with weight `1/2` each. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- No-signalling: for every finite set `F` of players, the joint law of the guesses of `F` is the same
at two hat assignments that agree on every hat seen by some member of `F`. -/
def NoSignal (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) : Prop :=
  ∀ (F : Finset V) (x y : V → Bool), (∀ j ∈ F, ∀ i, sees j i → x i = y i) →
    (κ x).map F.restrict = (κ y).map F.restrict

/-- The mean of the square of the summed scores over `A`: `p.1` are the hats, independent fair coins,
`p.2` the guesses, drawn from `κ p.1`; the score is `1` for a right guess and `-1` for a wrong one. -/
noncomputable def meanSq (κ : Kernel (V → Bool) (V → Bool)) (A : Finset V) : ℝ :=
  ∫ p, (∑ i ∈ A, if p.2 i = p.1 i then (1 : ℝ) else -1) ^ 2
    ∂((Measure.infinitePi fun _ : V => coin) ⊗ₘ κ)

theorem noSignal_iff (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) :
    NoSignal sees κ ↔ NoSig sees κ := Iff.rfl

theorem meanSq_eq (κ : Kernel (V → Bool) (V → Bool)) (A : Finset V) :
    meanSq κ A = meanSquare κ A := by
  have : coin = HatGame.fair := by unfold coin HatGame.fair; simp
  simp only [meanSq, meanSquare, play, hats, this, sgn, wins, decide_eq_true_eq]

/-- **Reader's form.** Among the no-signalling Markov kernels one has the largest mean square of the
summed scores over `A`, and that value is `modelMax sees A`. -/
theorem model_reader (sees : V → V → Prop) (A : Finset V) :
    ∃ κ : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ ∧ NoSignal sees κ ∧
      (∀ κ' : Kernel (V → Bool) (V → Bool), IsMarkovKernel κ' → NoSignal sees κ' →
        meanSq κ' A ≤ meanSq κ A) ∧
      meanSq κ A = modelMax sees A := by
  obtain ⟨κ, hm, hκ, e⟩ := modelMax_attained sees A
  refine ⟨κ, hm, hκ, fun κ' _ h' => ?_, (meanSq_eq κ A).trans e⟩
  rw [meanSq_eq, meanSq_eq, e]
  exact meanSquare_le_modelMax κ' h' A

/-! ## Known cases -/

/-- Three players who see nobody: some allowed matrix attains the largest entry sum, `3`. -/
theorem gramMax_attained_instance :
    ∃ M : Matrix (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) ℝ,
      IsSightGram (fun _ _ : Fin 3 => False) Finset.univ M ∧ ∑ i, ∑ j, M i j = 3 := by
  obtain ⟨M, hM, e⟩ := gramMax_attained (fun _ _ : Fin 3 => False) Finset.univ
  exact ⟨M, hM, by rw [e, gramMax_of_no_mutual (by simp)]; simp⟩

theorem gram_reader_instance :
    ∃ M : Matrix (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) ℝ,
      M.PosSemidef ∧ ∑ i, ∑ j, M i j = 3 := by
  obtain ⟨M, h, -, e⟩ := gram_reader (fun _ _ : Fin 3 => False) Finset.univ
  exact ⟨M, h.1, by rw [e, gramMax_of_no_mutual (by simp)]; simp⟩

private lemma one_player {W : Type*} (v : W) (κ : Kernel (W → Bool) (W → Bool))
    [IsMarkovKernel κ] : meanSquare κ {v} = 1 := by
  have (w : W → Bool) : sgn v w ^ 2 = 1 := by rw [← sq_abs, abs_sgn]; norm_num
  rw [meanSquare_eq]
  simp [this]

/-- One player among uncountably many (the players are the real numbers, each sees the larger ones):
the largest mean square is `1`, and it is attained. -/
theorem modelMax_attained_instance :
    ∃ κ : Kernel (ℝ → Bool) (ℝ → Bool), IsMarkovKernel κ ∧ NoSig (fun i j : ℝ => i < j) κ ∧
      meanSquare κ {0} = modelMax (fun i j : ℝ => i < j) {0} ∧
      modelMax (fun i j : ℝ => i < j) {0} = 1 := by
  obtain ⟨κ, hm, hκ, e⟩ := modelMax_attained (fun i j : ℝ => i < j) {0}
  exact ⟨κ, hm, hκ, e, e ▸ one_player 0 κ⟩

/-- The triangle gadget of post `mya3iv6z-05c4k6` (nine players): a no-signalling kernel attains the
known value `27`. -/
theorem model_reader_instance :
    ∃ κ : Kernel (Fin 3 × Fin 3 → Bool) (Fin 3 × Fin 3 → Bool), IsMarkovKernel κ ∧
      NoSignal (R6.H6.Colour.seesC (⊤ : SimpleGraph (Fin 3))) κ ∧ meanSq κ Finset.univ = 27 := by
  obtain ⟨κ, hm, hκ, -, e⟩ :=
    model_reader (R6.H6.Colour.seesC (⊤ : SimpleGraph (Fin 3))) Finset.univ
  exact ⟨κ, hm, hκ, e.trans R6.H6.Max.triangle_value⟩

/-- The game with the single player `0` has largest mean square `1`. -/
theorem modelMax_restrict_instance :
    modelMax (fun i j : ({0} : Finset ℝ) => (i : ℝ) < j) Finset.univ = 1 := by
  rw [← modelMax_restrict (fun i j : ℝ => i < j) {0}]
  exact modelMax_attained_instance.choose_spec.2.2.2

end R11.H11C.Att

#print axioms R11.H11C.Att.gramMax_attained
#print axioms R11.H11C.Att.gram_reader
#print axioms R11.H11C.Att.modelMax_restrict
#print axioms R11.H11C.Att.modelMax_attained
#print axioms R11.H11C.Att.noSignal_iff
#print axioms R11.H11C.Att.meanSq_eq
#print axioms R11.H11C.Att.model_reader
#print axioms R11.H11C.Att.gramMax_attained_instance
#print axioms R11.H11C.Att.gram_reader_instance
#print axioms R11.H11C.Att.modelMax_attained_instance
#print axioms R11.H11C.Att.model_reader_instance
#print axioms R11.H11C.Att.modelMax_restrict_instance