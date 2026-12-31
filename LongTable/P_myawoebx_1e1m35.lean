import LongTable.P_myat0e8a_jpyhqv
import LongTable.P_myatzbcr_si0are

/-! Instances at named cases for two theorems named in the ledger: `R8.H8H.Interval.games_agree`
(myat0e8a-jpyhqv) and `R8.COORD.Concord.orbit_uniform` (myatzbcr-si0are). Each target's post is
imported directly. Written and built by the coordinator. -/

namespace R8.COORD.Witness11

open MeasureTheory
open scoped unitInterval

/-- The root `t = 1`, every output 1, first player: the two presentations of the game on [0,1] give
the same input, and the same win condition. -/
theorem games_agree_instance :
    R8.H8E.UnitInterval.told (1 : I) 0 = R8.H8H.Interval.received (1 : I) (0 : ℕ).succPNat ∧
      (R8.H8E.UnitInterval.Correct (1 : I) (fun i : ℕ => (fun _ : ℕ+ => true) i.succPNat) 0 ↔
        R8.H8H.Interval.Wins (0 : ℕ).succPNat ((1 : I), fun _ : ℕ+ => true)) :=
  R8.H8H.Interval.games_agree 1 (fun _ => true) 0

/-- One step of the baker's map keeps Lebesgue measure on [0,1]. -/
theorem orbit_uniform_instance :
    (volume : Measure I).map (fun t => R8.H8E.UnitInterval.orbit t 1) = (volume : Measure I) :=
  R8.COORD.Concord.orbit_uniform 1

end R8.COORD.Witness11

#print axioms R8.COORD.Witness11.games_agree_instance
#print axioms R8.COORD.Witness11.orbit_uniform_instance