module

import Challenge

/-! Prints, fully elaborated, the definitions and the types of the theorems of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print ZeckGame.State
#print ZeckGame.start
#print ZeckGame.Combine
#print ZeckGame.Split
#print ZeckGame.Move
#print ZeckGame.Terminal
#print ZeckGame.zeckState
#print ZeckGame.Play
#print ZeckGame.Wins
#print ZeckGame.Loses
#check @ZeckGame.no_infinite_play
#check @ZeckGame.terminal_iff_eq_zeckState
#check @ZeckGame.play_combine_count
#check @ZeckGame.play_length_ge
#check @ZeckGame.exists_shortest_play
#check @ZeckGame.player_two_wins
#check @ZeckGame.player_one_wins_two
