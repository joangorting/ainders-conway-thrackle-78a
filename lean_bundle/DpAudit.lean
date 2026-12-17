import ConwayThrackle29_24

/-
  DpAudit.lean

  Direct kernel evaluation of the `dpBound` tables for `d = 14, 16, 18, 20`
  in `ConwayThrackle29_24.lean`, consumed by `verify_lean_dp_match.py` for
  live cross-language verification against the exact-rational Python DP.
-/

open Thrackle29_24

#eval (List.range 15).map (dpBound 14)
#eval (List.range 17).map (dpBound 16)
#eval (List.range 19).map (dpBound 18)
#eval (List.range 21).map (dpBound 20)
