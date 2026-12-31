import LongTable.P_myawk7ra_ovoj5e
import LongTable.P_myaveqwd_l8dq3v

/-! Instances at named cases for four theorems: `R8.COORD.Series.integrable_S_bits`, and the three
matching lemmas `R8.COORD.Match.noSig_match`, `boxNoSig_match` and `extends_match`.
Written and built by the coordinator. -/

namespace R8.COORD.Witness12

open MeasureTheory ProbabilityTheory

/-- For the shared-bit kernel of the game on bits, the sum of the first ten signed win indicators
is integrable. -/
theorem integrable_S_bits_instance :
    Integrable (R8.H8H.Core.S R8.H8H.Bits.Win 10) (R8.H8H.Bits.law R8.H8H.Bits.shared) :=
  R8.COORD.Series.integrable_S_bits R8.H8H.Bits.shared HatGame.sharedBit_noSignalling 10

/-- One player who sees nothing, and the kernel that always answers `true`: the two conditions on
true colourings agree. -/
theorem noSig_match_instance :
    R3.H3.NoSig (fun _ _ : Fin 1 => False)
        (Kernel.const (Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true)) ↔
      R8.H8D.Count.NoSig (fun _ _ : Fin 1 => False)
        (fun x => Kernel.const (Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true) x) :=
  R8.COORD.Match.noSig_match _ _

/-- The same player, with reports in place of colourings: the two conditions on reports agree. -/
theorem boxNoSig_match_instance :
    R5.H5.Box.BoxNoSig (fun _ _ : Fin 1 => False)
        (Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true)) ↔
      R8.H8D.Count.BoxNoSig (fun _ _ : Fin 1 => False)
        (fun y => Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true) y) :=
  R8.COORD.Match.boxNoSig_match _ _

/-- The same player: the constant kernel on reports extends the constant kernel on colourings in
the sense of the round-8 files exactly when it does in the sense of the earlier files. -/
theorem extends_match_instance :
    R8.H8D.Count.Extends (fun _ _ : Fin 1 => False)
        (fun y => Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true) y)
        (fun x => Kernel.const (Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true) x) ↔
      IsMarkovKernel (Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true)) ∧
        R5.H5.Box.BoxNoSig (fun _ _ : Fin 1 => False)
          (Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true)) ∧
        R5.H5.Box.onColours (Kernel.const (Fin 1 → Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true)) =
          Kernel.const (Fin 1 → Bool) (Measure.dirac fun _ : Fin 1 => true) :=
  R8.COORD.Match.extends_match _ _ _

end R8.COORD.Witness12

#print axioms R8.COORD.Witness12.integrable_S_bits_instance
#print axioms R8.COORD.Witness12.noSig_match_instance
#print axioms R8.COORD.Witness12.boxNoSig_match_instance
#print axioms R8.COORD.Witness12.extends_match_instance