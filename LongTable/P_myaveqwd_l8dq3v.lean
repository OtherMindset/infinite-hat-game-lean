import LongTable.P_myany8zn_wxdjxa
import LongTable.P_my9k0wuf_6m5cz4

/-! The no-signalling conditions of the round-8 files on extension (`R8.H8D.Count.NoSig`,
`R8.H8D.Count.BoxNoSig`, `R8.H8D.Count.Extends`, stated for families of measures) are, for the
family of laws of a kernel, the conditions of the earlier files (`R3.H3.NoSig`,
`R5.H5.Box.BoxNoSig`, and "a no-signalling Markov box that returns the kernel on true reports").
The first two hold by unfolding the definitions. Written and built by the coordinator; the first
two statements were proposed by the second checker. -/

namespace R8.COORD.Match

open MeasureTheory ProbabilityTheory

variable {V : Type*}

/-- On true colourings. -/
theorem noSig_match (sees : V → V → Prop) (κ : Kernel (V → Bool) (V → Bool)) :
    R3.H3.NoSig sees κ ↔ R8.H8D.Count.NoSig sees (fun x => κ x) :=
  Iff.rfl

/-- On arbitrary reports. -/
theorem boxNoSig_match (sees : V → V → Prop) (β : Kernel (V → V → Bool) (V → Bool)) :
    R5.H5.Box.BoxNoSig sees β ↔ R8.H8D.Count.BoxNoSig sees (fun y => β y) :=
  Iff.rfl

/-- A kernel on reports extends a kernel on true colourings in the sense of the round-8 files
exactly when it is a Markov kernel, no-signalling in the sense of the earlier files, and its
restriction to true reports is the given kernel. -/
theorem extends_match (sees : V → V → Prop) (β : Kernel (V → V → Bool) (V → Bool))
    (κ : Kernel (V → Bool) (V → Bool)) :
    R8.H8D.Count.Extends sees (fun y => β y) (fun x => κ x) ↔
      IsMarkovKernel β ∧ R5.H5.Box.BoxNoSig sees β ∧ R5.H5.Box.onColours β = κ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1⟩, h2, Kernel.ext fun x => by rw [R5.H5.Box.onColours_apply]; exact h3 x⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun y => h1.isProbabilityMeasure y, h2,
      fun x => by subst h3; exact (R5.H5.Box.onColours_apply β x).symm⟩

end R8.COORD.Match

#print axioms R8.COORD.Match.noSig_match
#print axioms R8.COORD.Match.boxNoSig_match
#print axioms R8.COORD.Match.extends_match