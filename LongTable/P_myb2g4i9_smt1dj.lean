import LongTable.P_myassm69_ocd37k
import LongTable.P_my9k0wuf_6m5cz4
import LongTable.P_myapo2zw_s4jzn7

/-!
# The line game: boxes on reports are the models of Definition 1, in other coordinates

Players are `0, 1, 2, ...`; hats are fair bits; player `j` sees the hats `i > j`.

* A MODEL is a Markov kernel on joint inputs `z`, where `z j m` is bit `m` of the input of player `j`.
  In the game with hats `x` that bit is `x (j + 1 + m)`. No-signalling (`ModelNoSig`): for all `z`,
  `w` the marginals of the two output laws on the whole set `{j | z j = w j}` are equal.
* A BOX ON REPORTS is a Markov kernel on reports `y`, where `y j i` is the colour of hat `i` that is
  reported to player `j`, for every `i`, seen or not. In the game with hats `x` every player is told
  `x`. No-signalling (`BoxNoSig`): the marginal on a FINITE set `F` depends only on the entries
  `y j i` with `j` in `F` and `i > j`.

`crop y` drops the unseen entries and renumbers, `(crop y) j m = y j (j + 1 + m)`; `fill z` puts them back
as `false`. Composing with these maps turns models into boxes (`toBox`) and boxes into models
(`toModel`). `box_of_model` and `model_of_box`: both preserve no-signalling, they undo each other, and
the law of (hats, outputs) in the game is the same. `models_on_hats`: the kernels on hat assignments
that are no-signalling for finite sets are exactly the kernels `x ↦ κ (told x)` of the no-signalling
models `κ`.

Every definition that a statement uses is in this file. The four `_match` theorems say that they are
those of the posts my9k0wuf-6m5cz4 (`R5.H5.Box`) and myassm69-ocd37k (`R8.H8H.Bits`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace R11.H11D.Reports

/-! ## Definitions -/

/-- Definition 1 of the preprint: equal marginals on the set of all players whose inputs agree. -/
def ModelNoSig (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) : Prop :=
  ∀ z w : ℕ → ℕ → Bool,
    (κ z).map (Set.domRestrict {j | z j = w j}) = (κ w).map (Set.domRestrict {j | z j = w j})

/-- No-signalling for a box on reports, for finite sets of players and the seen entries only. -/
def BoxNoSig (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) : Prop :=
  ∀ (F : Finset ℕ) (y y' : ℕ → ℕ → Bool), (∀ j ∈ F, ∀ i, j < i → y j i = y' j i) →
    (β y).map F.restrict = (β y').map F.restrict

/-- No-signalling for a kernel on hat assignments, for finite sets of players and the seen hats. -/
def HatNoSig (η : Kernel (ℕ → Bool) (ℕ → Bool)) : Prop :=
  ∀ (F : Finset ℕ) (x x' : ℕ → Bool), (∀ j ∈ F, ∀ i, j < i → x i = x' i) →
    (η x).map F.restrict = (η x').map F.restrict

/-- Keep the seen entries of the reports: entry `m` for player `j` is the report on hat `j + 1 + m`. -/
def crop (y : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun j m => y j (j + 1 + m)

/-- Reports with the given seen entries, and `false` at every unseen hat. -/
def fill (z : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun j i => if j < i then z j (i - (j + 1)) else false

lemma measurable_crop : Measurable crop := by unfold crop; fun_prop

lemma measurable_fill : Measurable fill := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
  unfold fill
  split_ifs <;> fun_prop

/-- The box of a model: `y ↦ κ (crop y)`. -/
noncomputable def toBox (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) : Kernel (ℕ → ℕ → Bool) (ℕ → Bool) :=
  κ.comap crop measurable_crop

/-- The model of a box: `z ↦ β (fill z)`. -/
noncomputable def toModel (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    Kernel (ℕ → ℕ → Bool) (ℕ → Bool) := β.comap fill measurable_fill

/-- Independent fair hats: bits, each `true` with probability `1/2`. -/
noncomputable def hats : Measure (ℕ → Bool) := Measure.infinitePi fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- The joint input of the game: player `j` receives `(x_(j+1), x_(j+2), ...)`. -/
def told (x : ℕ → Bool) : ℕ → ℕ → Bool := fun j m => x (j + 1 + m)

/-- The true reports: every player is told `x`. -/
def honest (x : ℕ → Bool) : ℕ → ℕ → Bool := fun _ => x

lemma measurable_told : Measurable told := by unfold told; fun_prop

lemma measurable_honest : Measurable honest := by unfold honest; fun_prop

/-- The law of (hats, outputs) for a model: fair hats `x`, then outputs drawn from `κ (told x)`. -/
noncomputable def modelLaw (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    Measure ((ℕ → Bool) × (ℕ → Bool)) := hats ⊗ₘ κ.comap told measurable_told

/-- The law of (hats, outputs) for a box: fair hats `x`, then outputs drawn from `β (honest x)`. -/
noncomputable def boxLaw (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    Measure ((ℕ → Bool) × (ℕ → Bool)) := hats ⊗ₘ β.comap honest measurable_honest

/-! ## These are the definitions of the earlier posts -/

theorem modelNoSig_match (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    ModelNoSig κ ↔ R8.H8H.Bits.NoSignalling κ := Iff.rfl

theorem boxNoSig_match (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    BoxNoSig β ↔ R5.H5.Box.BoxNoSig (fun j i : ℕ => j < i) β := Iff.rfl

theorem modelLaw_match (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    modelLaw κ = R8.H8H.Bits.law κ := rfl

theorem boxLaw_match (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) :
    boxLaw β = R3.H3.play (R5.H5.Box.onColours β) := rfl

/-! ## The change of coordinates -/

lemma crop_fill (z : ℕ → ℕ → Bool) : crop (fill z) = z := by
  funext j m
  simp only [crop, fill]
  rw [ite_eq_left (by omega), show j + 1 + m - (j + 1) = m by omega]

lemma fill_crop (y : ℕ → ℕ → Bool) {j i : ℕ} (h : j < i) : fill (crop y) j i = y j i := by
  simp only [crop, fill]
  rw [ite_eq_left h, show j + 1 + (i - (j + 1)) = i by omega]

lemma crop_honest (x : ℕ → Bool) : crop (honest x) = told x := rfl

lemma measurable_restr (F : Finset ℕ) : Measurable (F.restrict : (ℕ → Bool) → F → Bool) :=
  R8.H8D.Count.measurable_restr F

lemma measurable_dom (U : Set ℕ) : Measurable (U.domRestrict : (ℕ → Bool) → U → Bool) :=
  Measurable.of_eval fun j => measurable_pi_apply j.1

/-- Equal marginals on the finite subsets of `U` give equal marginals on `U`. -/
lemma map_dom_eq (P Q : Measure (ℕ → Bool)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : Set ℕ) (h : ∀ F : Finset ℕ, (∀ j ∈ F, j ∈ U) → P.map F.restrict = Q.map F.restrict) :
    P.map U.domRestrict = Q.map U.domRestrict := by
  have mU := measurable_dom U
  have pP : IsProbabilityMeasure (P.map U.domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
  have pQ : IsProbabilityMeasure (Q.map U.domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
  refine R8.H8D.Count.ext_restrict fun G => ?_
  have mG := R8.H8D.Count.measurable_restr G
  let F : Finset ℕ := G.map (Function.Embedding.subtype _)
  have hF : ∀ j ∈ F, j ∈ U := fun j hj => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj; exact k.2
  let r : (F → Bool) → G → Bool := fun a j => a ⟨j.1.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩
  have mr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply _
  have := congrArg (Measure.map r) (h F hF)
  rw [Measure.map_map mr (measurable_restr F), Measure.map_map mr (measurable_restr F)] at this
  rw [Measure.map_map mG mU, Measure.map_map mG mU]
  exact this

/-- Equal marginals on `U` give equal marginals on its finite subsets. -/
lemma map_restr_eq {P Q : Measure (ℕ → Bool)} {U : Set ℕ}
    (h : P.map U.domRestrict = Q.map U.domRestrict) (F : Finset ℕ) (hF : ∀ j ∈ F, j ∈ U) :
    P.map F.restrict = Q.map F.restrict := by
  let r : (U → Bool) → F → Bool := fun a j => a ⟨j.1, hF j.1 j.2⟩
  have mr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply _
  have := congrArg (Measure.map r) h
  rwa [Measure.map_map mr (measurable_dom U), Measure.map_map mr (measurable_dom U)] at this

/-- **A model is a no-signalling box on reports, by `crop`.** For a no-signalling Markov kernel `κ` in the
sense of Definition 1, the kernel `y ↦ κ (crop y)` is a no-signalling Markov box on reports, the law of
(hats, outputs) in the game is the same, and filling the unseen entries with `false` gives `κ` back. -/
theorem box_of_model (κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) [IsMarkovKernel κ]
    (h : ModelNoSig κ) :
    IsMarkovKernel (toBox κ) ∧ BoxNoSig (toBox κ) ∧ boxLaw (toBox κ) = modelLaw κ ∧
      toModel (toBox κ) = κ := by
  refine ⟨by unfold toBox; infer_instance, fun F y y' hy => ?_, rfl, ?_⟩
  · rw [toBox, Kernel.comap_apply, Kernel.comap_apply]
    exact map_restr_eq (h (crop y) (crop y')) F fun j hj => funext fun m => hy j hj _ (by omega)
  · ext1 z
    rw [toModel, toBox, Kernel.comap_apply, Kernel.comap_apply, crop_fill]

/-- **A no-signalling box on reports is a model, by `fill`.** For a no-signalling Markov box `β` on
reports, the kernel `z ↦ β (fill z)` is a no-signalling Markov kernel in the sense of Definition 1, the law
of (hats, outputs) in the game is the same, and `crop` gives `β` back at all reports, also the
inconsistent ones. -/
theorem model_of_box (β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool)) [IsMarkovKernel β] (h : BoxNoSig β) :
    IsMarkovKernel (toModel β) ∧ ModelNoSig (toModel β) ∧ modelLaw (toModel β) = boxLaw β ∧
      toBox (toModel β) = β := by
  have back (y : ℕ → ℕ → Bool) : β (fill (crop y)) = β y :=
    R8.H8D.Count.ext_restrict fun F => h F _ _ fun j _ i hi => fill_crop y hi
  refine ⟨by unfold toModel; infer_instance, fun z w => ?_, ?_, ?_⟩
  · rw [toModel, Kernel.comap_apply, Kernel.comap_apply]
    refine map_dom_eq _ _ _ fun F hF => h F _ _ fun j hj i _ => ?_
    have : z j = w j := hF j hj
    simp only [fill, this]
  · have : (toModel β).comap told measurable_told = β.comap honest measurable_honest := by
      ext1 x
      rw [Kernel.comap_apply, Kernel.comap_apply, toModel, Kernel.comap_apply, ← crop_honest, back]
    rw [modelLaw, this, boxLaw]
  · ext1 y
    rw [toBox, toModel, Kernel.comap_apply, Kernel.comap_apply, back]

/-- **Kernels on hat assignments are the models read at the inputs of the game.** `η` is a Markov kernel on
hat assignments that is no-signalling for finite sets of players if and only if there is a no-signalling
model `κ` (Definition 1) with `κ (told x) = η x` for every hat assignment `x`. -/
theorem models_on_hats (η : Kernel (ℕ → Bool) (ℕ → Bool)) :
    (IsMarkovKernel η ∧ HatNoSig η) ↔
      ∃ κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ ∧ ModelNoSig κ ∧
        ∀ x, κ (told x) = η x := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨β, _, -, hβ, hx⟩ := R8.H8F.Cored.chain_kernel_extends η h
    obtain ⟨h1, h2, -, h4⟩ := model_of_box β hβ
    refine ⟨toModel β, h1, h2, fun x => ?_⟩
    have : toBox (toModel β) (honest x) = β (honest x) := by rw [h4]
    rw [toBox, Kernel.comap_apply, crop_honest] at this
    exact this.trans (hx x)
  · rintro ⟨κ, _, h, hx⟩
    refine ⟨⟨fun x => hx x ▸ inferInstance⟩, fun F x x' hxx => ?_⟩
    rw [← hx, ← hx]
    exact map_restr_eq (h _ _) F fun j hj => funext fun m => hxx j hj _ (by omega)

/-! ## Witnesses -/

/-- The box in which player `j` answers the colour reported to it for hat `j + 1`. -/
noncomputable def nextBox : Kernel (ℕ → ℕ → Bool) (ℕ → Bool) :=
  Kernel.deterministic (fun y j => y j (j + 1)) (by fun_prop)

instance : IsMarkovKernel nextBox := by unfold nextBox; infer_instance

lemma nextBox_noSig : BoxNoSig nextBox := by
  intro F y y' h
  rw [nextBox, Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_restr F), Measure.map_dirac' (measurable_restr F)]
  congr 1
  funext j
  exact h j j.2 _ (Nat.lt_succ_self _)

theorem box_of_model_nonvacuous : ∃ κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool),
    IsMarkovKernel κ ∧ ModelNoSig κ :=
  ⟨R8.H8H.Bits.shared, inferInstance, HatGame.sharedBit_noSignalling⟩

theorem model_of_box_nonvacuous : ∃ β : Kernel (ℕ → ℕ → Bool) (ℕ → Bool),
    IsMarkovKernel β ∧ BoxNoSig β := ⟨nextBox, inferInstance, nextBox_noSig⟩

/-- The model `R8.H8H.Bits.shared` (one shared fair bit `r`; every player answers `r` plus the first bit of
its input, mod 2), turned into a box on reports: players `0` and `1` both win with probability `1/4`. -/
theorem box_of_model_instance :
    boxLaw (toBox R8.H8H.Bits.shared) {p | p.2 0 = p.1 0 ∧ p.2 1 = p.1 1} = 1 / 4 := by
  rw [(box_of_model R8.H8H.Bits.shared HatGame.sharedBit_noSignalling).2.2.1, modelLaw_match]
  have := R8.H8H.Bits.pattern_law_instance
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, iff_true,
    R8.H8H.Bits.Win] at this
  rw [this, ← ENNReal.inv_pow]
  norm_num

/-- The box in which every player answers the reported colour of the next hat, turned into a model: with
fair hats players `0` and `1` both win with probability `1/4` (three hats equal). -/
theorem model_of_box_instance :
    modelLaw (toModel nextBox) {p | p.2 0 = p.1 0 ∧ p.2 1 = p.1 1} = 1 / 4 ∧
      boxLaw nextBox {p | p.2 0 = p.1 0 ∧ p.2 1 = p.1 1} = 1 / 4 := by
  obtain ⟨_, h2, h3, -⟩ := model_of_box nextBox nextBox_noSig
  have := R8.H8H.Bits.pattern_law (toModel nextBox) h2 {0, 1} fun _ => true
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, iff_true,
    R8.H8H.Bits.Win] at this
  have e : modelLaw (toModel nextBox) {p | p.2 0 = p.1 0 ∧ p.2 1 = p.1 1} = 1 / 4 := by
    rw [modelLaw_match, this, Finset.card_pair (by decide), ← ENNReal.inv_pow]
    norm_num
  exact ⟨e, h3 ▸ e⟩

/-- "Every player answers the colour of the next hat", a kernel on hat assignments, comes from a
no-signalling model of Definition 1. -/
theorem models_on_hats_instance :
    ∃ κ : Kernel (ℕ → ℕ → Bool) (ℕ → Bool), IsMarkovKernel κ ∧ ModelNoSig κ ∧
      ∀ x, κ (told x) = R8.H8F.Cored.copyNext x :=
  (models_on_hats R8.H8F.Cored.copyNext).1 ⟨inferInstance, R8.H8F.Cored.copyNext_noSig⟩

end R11.H11D.Reports

#print axioms R11.H11D.Reports.box_of_model
#print axioms R11.H11D.Reports.model_of_box
#print axioms R11.H11D.Reports.models_on_hats
#print axioms R11.H11D.Reports.modelNoSig_match
#print axioms R11.H11D.Reports.boxNoSig_match
#print axioms R11.H11D.Reports.modelLaw_match
#print axioms R11.H11D.Reports.boxLaw_match
#print axioms R11.H11D.Reports.box_of_model_nonvacuous
#print axioms R11.H11D.Reports.model_of_box_nonvacuous
#print axioms R11.H11D.Reports.box_of_model_instance
#print axioms R11.H11D.Reports.model_of_box_instance
#print axioms R11.H11D.Reports.models_on_hats_instance