import LongTable.P_my96is9o_n4oh5f
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-!
One choice strategy for which every player's guess is non-measurable.

Encode colours in `ZMod 2`, let `W` be the finitely supported sequences and `s` a linear section
of the quotient map onto `(ℕ → ZMod 2) ⧸ W`. Then `x ↦ (s [x]) k` is an additive, tail-invariant
function of the hats. If `s` is chosen so that it is not identically zero, it cannot be measurable.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace R3.H3L.AllNonMeas

open HatGame HatInclusion HatMixed

abbrev F := ℕ → ZMod 2

/-- Finitely supported sequences. -/
def W : Submodule (ZMod 2) F where
  carrier := {f | (Function.support f).Finite}
  add_mem' ha hb := (ha.union hb).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' c f hf := hf.subset (Function.support_const_smul_subset c f)

def enc (x : Seq) : F := fun i => if x i then 1 else 0

def dec (f : F) : Seq := fun i => decide (f i = 1)

lemma dec_enc (x : Seq) : dec (enc x) = x := by
  funext i; cases h : x i <;> simp [dec, enc, h]

lemma enc_dec (f : F) : enc (dec f) = f := by
  funext i
  have h : ∀ a : ZMod 2, (if decide (a = 1) = true then (1 : ZMod 2) else 0) = a := by decide
  exact h (f i)

lemma enc_xor (x z : Seq) : enc (fun i => xor (x i) (z i)) = enc x + enc z := by
  funext i
  have h : ∀ a b : Bool, (if xor a b = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
  exact h (x i) (z i)

lemma dec_add (f f' : F) : dec (f + f') = fun i => xor (dec f i) (dec f' i) := by
  funext i
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  exact h (f i) (f' i)

lemma mem_W_iff (x y : Seq) : enc x - enc y ∈ W ↔ HatChoice.Tail x y := by
  rw [HatChoice.tail_iff_finite]
  have : Function.support (enc x - enc y) = {j | x j ≠ y j} := by
    ext j
    have h : ∀ a b : Bool, (if a = true then (1 : ZMod 2) else 0) -
        (if b = true then 1 else 0) ≠ 0 ↔ a ≠ b := by decide
    exact h (x j) (y j)
  change (Function.support (enc x - enc y)).Finite ↔ _
  rw [this]

/-- The quotient of all sequences by the finitely supported ones is infinite. -/
instance : Infinite (F ⧸ W) := by
  let f : ℕ → F := fun n m => if (Nat.unpair m).1 = n then 1 else 0
  refine Infinite.of_injective (fun n => Submodule.Quotient.mk (p := W) (f n)) fun a b h => ?_
  by_contra hab
  have hm : (Function.support (f a - f b)).Finite := (Submodule.Quotient.eq W).1 h
  refine (Set.infinite_range_of_injective (f := fun t => Nat.pair a t)
    fun t u htu => (Nat.pair_eq_pair.1 htu).2).mono ?_ hm
  rintro _ ⟨t, rfl⟩
  simp [f, Nat.unpair_pair, hab]

/-- There is a choice strategy that is additive for `xor` and whose `k`-th bit is not identically
zero, for every `k`: each `k` has a `z` with `g z k = true`. -/
theorem exists_linear_choice : ∃ g : Seq → Seq, HatChoice.IsChoice g ∧
    (∀ x z : Seq, g (fun i => xor (x i) (z i)) = fun i => xor (g x i) (g z i)) ∧
    ∀ k, ∃ z, g z k = true := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod 2) (F ⧸ W)
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod 2) (F ⧸ W)) := by
    refine not_finite_iff_infinite.1 fun hfin => ?_
    have : Module.Finite (ZMod 2) (F ⧸ W) := Module.Finite.of_basis b
    have : Finite (F ⧸ W) := Module.finite_of_finite (ZMod 2)
    exact not_finite (F ⧸ W)
  let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex (ZMod 2) (F ⧸ W))
  have hrep : ∀ i, ∃ f : F, Submodule.Quotient.mk (p := W) f = b i :=
    fun i => Submodule.Quotient.mk_surjective W (b i)
  choose r0 hr0 using hrep
  let r := fun i => if h : ∃ k, emb k = i then Function.update (r0 i) h.choose 1 else r0 i
  have hr : ∀ i, Submodule.Quotient.mk (p := W) (r i) = b i := by
    intro i
    rw [← hr0 i]
    refine (Submodule.Quotient.eq W).2 ?_
    change (Function.support (r i - r0 i)).Finite
    by_cases h : ∃ k, emb k = i
    · refine (Set.finite_singleton h.choose).subset fun j hj => ?_
      by_contra hne
      have hne' : j ≠ h.choose := hne
      exact hj (by simp [r, h, hne'])
    · simp [r, h]
  have hrk : ∀ k, r (emb k) k = 1 := by
    intro k
    have h : ∃ k', emb k' = emb k := ⟨k, rfl⟩
    have hk : h.choose = k := emb.injective h.choose_spec
    simp [r]
  let s := b.constr (ZMod 2) r
  have hs : ∀ v, Submodule.Quotient.mk (p := W) (s v) = v := by
    have : W.mkQ.comp s = LinearMap.id := by
      refine b.ext fun i => ?_
      simp [s, hr]
    exact fun v => LinearMap.congr_fun this v
  let g : Seq → Seq := fun x => dec (s (Submodule.Quotient.mk (enc x)))
  refine ⟨g, ⟨fun x => ?_, fun x y h => ?_⟩, fun x z => ?_, fun k => ⟨dec (r (emb k)), ?_⟩⟩
  · rw [← mem_W_iff]
    change enc (dec _) - enc x ∈ W
    rw [enc_dec]
    exact (Submodule.Quotient.eq W).1 (hs _)
  · have : Submodule.Quotient.mk (p := W) (enc x) = Submodule.Quotient.mk (enc y) :=
      (Submodule.Quotient.eq W).2 ((mem_W_iff x y).2 h)
    simp only [g, this]
  · simp only [g, enc_xor, Submodule.Quotient.mk_add, map_add, dec_add]
  · change decide (s (Submodule.Quotient.mk (enc (dec (r (emb k))))) k = 1) = true
    rw [enc_dec, hr]
    simp [s, hrk]

/-- Change the hats by `xor` with a fixed sequence. -/
def shift (z x : Seq) : Seq := fun i => xor (x i) (z i)

lemma fair_map_xor (c : Bool) : fair.map (fun b => xor b c) = fair := by
  cases c
  · simp
  · have : (fun b => xor b true) = not := by funext b; simp
    rw [this, fair_map_not]

lemma shift_measurePreserving (z : Seq) : MeasurePreserving (shift z) coin coin := by
  have hm : ∀ i : ℕ, Measurable fun b : Bool => xor b (z i) := fun _ => measurable_of_countable _
  refine ⟨Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => fair) hm
  simp only [fair_map_xor] at h
  exact h

/-- Set the first `n` hats to `false`. -/
def cut (n : ℕ) (x : Seq) : Seq := fun i => if i < n then false else x i

lemma cut_tail (n : ℕ) (x : Seq) : HatChoice.Tail (cut n x) x :=
  ⟨n, fun j hj => by simp [cut, not_lt.2 hj.le]⟩

/-- A measurable set that does not change under finite changes of the hats has measure 0 or 1. -/
lemma zero_one {C : Set Seq} (hC : MeasurableSet C)
    (hinv : ∀ x y, HatChoice.Tail x y → (x ∈ C ↔ y ∈ C)) : coin C = 0 ∨ coin C = 1 := by
  let m : ℕ → MeasurableSpace Seq := fun i => MeasurableSpace.comap (fun x => x i) inferInstance
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace Seq) :=
    fun i => (measurable_pi_apply i).comap_le
  have hind : iIndep m coin :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => fair) (X := fun _ => id)
      fun _ => measurable_id).iIndep
  refine measure_zero_or_one_of_measurableSet_limsup_atTop hle hind ?_
  rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have hcut : @Measurable Seq Seq (⨆ i, ⨆ (_ : i ≥ n), m i) inferInstance (cut n) := by
    refine @Measurable.of_eval _ _ _ (⨆ i, ⨆ (_ : i ≥ n), m i) _ _ fun i => ?_
    by_cases h : i < n
    · have : (fun x => cut n x i) = fun _ => false := by funext x; simp [cut, h]
      rw [this]; exact measurable_const
    · have : (fun x => cut n x i) = fun x : Seq => x i := by funext x; simp [cut, h]
      rw [this]
      exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ≥ n) => m j) i (not_lt.1 h))
  have : C = cut n ⁻¹' C := by
    ext x; exact (hinv _ _ (cut_tail n x)).symm
  rw [this]
  exact hcut hC

/-- The same for null-measurable sets. -/
lemma zero_one₀ {A : Set Seq} (hA : NullMeasurableSet A coin)
    (hinv : ∀ x y, HatChoice.Tail x y → (x ∈ A ↔ y ∈ A)) : coin A = 0 ∨ coin A = 1 := by
  obtain ⟨B, hB, hBA⟩ := hA
  let z : Finset ℕ → Seq := fun t i => decide (i ∈ t)
  have htail : ∀ t x, HatChoice.Tail (shift (z t) x) x := by
    intro t x
    rw [HatChoice.tail_iff_finite]
    refine t.finite_toSet.subset fun j hj => ?_
    by_contra h
    have h' : j ∉ t := h
    exact hj (by simp [shift, z, h'])
  let C : Set Seq := {x | ∀ t, shift (z t) x ∈ B}
  have hC : MeasurableSet C := by
    have : C = ⋂ t, shift (z t) ⁻¹' B := by ext x; simp [C]
    rw [this]
    exact MeasurableSet.iInter fun t => (shift_measurePreserving (z t)).measurable hB
  have hCA : C =ᵐ[coin] A := by
    have h : ∀ t, ∀ᵐ x ∂coin, (shift (z t) x ∈ B ↔ x ∈ A) := by
      intro t
      have := (shift_measurePreserving (z t)).quasiMeasurePreserving.ae_eq_comp hBA.symm
      filter_upwards [this] with x hx
      have hx' : (shift (z t) x ∈ B) = (shift (z t) x ∈ A) := hx
      rw [hx', hinv _ _ (htail t x)]
    filter_upwards [ae_all_iff.2 h] with x hx
    exact propext ⟨fun hc => (hx ∅).1 (hc ∅), fun ha t => (hx t).2 ha⟩
  have hinvC : ∀ x y, HatChoice.Tail x y → (x ∈ C ↔ y ∈ C) := by
    have key : ∀ x y, HatChoice.Tail x y → x ∈ C → y ∈ C := by
      intro x y hxy hx t
      -- `shift (z t) y` is a finite change of `x`
      have hfin : {j | shift (z t) y j ≠ x j}.Finite :=
        (HatChoice.tail_iff_finite _ _).1
          (HatChoice.tail_equivalence.trans (htail t y) (HatChoice.tail_equivalence.symm hxy))
      have := hx hfin.toFinset
      have e : shift (z hfin.toFinset) x = shift (z t) y := by
        funext j
        have h : ∀ a b : Bool, xor a (decide (b ≠ a)) = b := by decide
        have hz : z hfin.toFinset j = decide (shift (z t) y j ≠ x j) := by
          simp [z]
        change xor (x j) (z hfin.toFinset j) = _
        rw [hz, h]
      rwa [e] at this
    exact fun x y h => ⟨key x y h, key y x (HatChoice.tail_equivalence.symm h)⟩
  rw [← measure_congr hCA]
  exact zero_one hC hinvC

/-- **Main theorem.** One choice strategy for which every player's guess and every player's win
event are non-measurable. -/
theorem all_players_nonmeasurable : ∃ g : Seq → Seq, HatChoice.IsChoice g ∧
    ∀ k, ¬ NullMeasurableSet {x : Seq | HatChoice.guess g k (HatChoice.seen x k) = true} coin ∧
      ¬ NullMeasurableSet {x : Seq | HatChoice.guess g k (HatChoice.seen x k) = x k} coin := by
  obtain ⟨g, hg, hadd, hne⟩ := exists_linear_choice
  refine ⟨g, hg, fun k => ?_⟩
  simp only [HatChoice.guess_seen hg]
  have hA : ¬ NullMeasurableSet {x : Seq | g x k = true} coin := by
    intro h
    obtain ⟨z, hz⟩ := hne k
    have hc : shift z ⁻¹' {x : Seq | g x k = true} = {x : Seq | g x k = true}ᶜ := by
      ext x
      have : g (shift z x) k = !g x k := by
        have := congrFun (hadd x z) k
        rw [hz, Bool.xor_true] at this
        exact this
      change g (shift z x) k = true ↔ ¬ g x k = true
      rw [this]
      cases g x k <;> simp
    have h1 := (shift_measurePreserving z).measure_preimage h
    rw [hc] at h1
    have h2 := measure_add_measure_compl₀ (μ := coin) h
    rw [h1, measure_univ] at h2
    rcases zero_one₀ h (fun x y hxy => by
      change g x k = true ↔ g y k = true
      rw [hg.const x y hxy]) with h0 | h0 <;> rw [h0] at h2 <;> norm_num at h2
  refine ⟨hA, fun hw => hA ?_⟩
  have hb : NullMeasurableSet {x : Seq | x k = true} coin :=
    (measurableSet_out k true).nullMeasurableSet
  have : {x : Seq | g x k = true} =
      ({x | g x k = x k} ∩ {x | x k = true}) ∪ ({x | g x k = x k}ᶜ ∩ {x | x k = true}ᶜ) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    cases g x k <;> cases x k <;> simp
  rw [this]
  exact (hw.inter hb).union (hw.compl.inter hb.compl)

/-- **The mixed models `d`, `e` of the Comment, player by player.** For this one strategy the
winning probability of *every* player `k ≥ 1` is not an a.e. measurable function of the hats. -/
theorem all_winProb_not_aemeasurable : ∃ g : Seq → Seq, HatChoice.IsChoice g ∧
    ∀ k, 1 ≤ k → ¬ AEMeasurable (winProb (dModel g) k) coin ∧
      ¬ AEMeasurable (winProb (eModel g) k) coin := by
  obtain ⟨g, hg, h⟩ := all_players_nonmeasurable
  refine ⟨g, hg, fun k hk => ⟨fun hm => (h k).2 ?_, fun hm => (h k).2 ?_⟩⟩
  · have h2 := hm.nullMeasurableSet_preimage (measurableSet_singleton 1)
    convert h2 using 1
    ext x
    simp only [Set.mem_preimage, winProb_d g hk, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h3 <;> simp [h3]
  · have h2 := hm.nullMeasurableSet_preimage (measurableSet_singleton (1 - 2⁻¹ ^ (k + 1)))
    convert h2 using 1
    ext x
    simp only [Set.mem_preimage, winProb_e g k, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    split_ifs with h3
    · simp [h3]
    · simp [h3, (half_pow_lt hk).ne]

end R3.H3L.AllNonMeas

#print axioms R3.H3L.AllNonMeas.exists_linear_choice
#print axioms R3.H3L.AllNonMeas.all_players_nonmeasurable
#print axioms R3.H3L.AllNonMeas.all_winProb_not_aemeasurable