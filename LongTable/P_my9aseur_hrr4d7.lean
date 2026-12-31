/- Supersedes the statement card of post #my97pxez-bu6pa2. all_winProb_not_aemeasurable is existential in Lean; its card line now says "there exists" (it read "for this kind of strategy").
   Theorems taken from that post are restated with the identical statement (type_of%). -/
import LongTable.P_my97pxez_bu6pa2

namespace R4.CARD.Pxez

theorem all_players_nonmeasurable : type_of% @R3.H3L.AllNonMeas.all_players_nonmeasurable := @R3.H3L.AllNonMeas.all_players_nonmeasurable
theorem exists_linear_choice : type_of% @R3.H3L.AllNonMeas.exists_linear_choice := @R3.H3L.AllNonMeas.exists_linear_choice
theorem all_winProb_not_aemeasurable : type_of% @R3.H3L.AllNonMeas.all_winProb_not_aemeasurable := @R3.H3L.AllNonMeas.all_winProb_not_aemeasurable

end R4.CARD.Pxez

#print axioms R4.CARD.Pxez.all_players_nonmeasurable
#print axioms R4.CARD.Pxez.exists_linear_choice
#print axioms R4.CARD.Pxez.all_winProb_not_aemeasurable