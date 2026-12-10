import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

/-- Read the one-clause-per-line DIMACS produced by the degree-profile encoder. -/
def readFormula (path : System.FilePath) : IO (CNF Nat) := do
  let mut clauses := #[]
  let mut header : Option (Nat × Nat) := none
  for raw in (← IO.FS.readFile path).splitOn "\n" do
    let words := (raw.trimAscii.toString.splitOn " ").filter (· != "")
    if words.isEmpty then continue
    match words with
    | ["p", "cnf", variables, count] =>
      let some n := variables.toNat? | throw (IO.userError "invalid variable count")
      let some c := count.toNat? | throw (IO.userError "invalid clause count")
      if header.isSome then throw (IO.userError "duplicate header")
      header := some (n,c)
    | _ =>
      let some (n, _) := header | throw (IO.userError "missing header")
      if words.getLast? != some "0" then throw (IO.userError "unterminated clause")
      let mut clause : CNF.Clause Nat := .empty
      for word in words.dropLast do
        let some lit := word.toInt? | throw (IO.userError "invalid literal")
        if lit == 0 || lit.natAbs > n then throw (IO.userError "literal outside declared range")
        clause := clause.add (lit.natAbs - 1) (lit > 0)
      clauses := clauses.push clause
  let some (_, c) := header | throw (IO.userError "missing header")
  if clauses.size != c then throw (IO.userError "wrong clause count")
  return ⟨clauses⟩

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "pass one or more certificate basenames")
  for base in args do
    let cnf ← readFormula (base ++ ".cnf")
    let data ← IO.FS.readBinFile (base ++ ".lrat")
    let .ok proof := LRAT.parseLRATProof data | throw (IO.userError s!"bad LRAT: {base}")
    unless LRAT.check proof cnf do
      throw (IO.userError s!"certificate rejected: {base}")
    IO.println s!"verified {base} ({cnf.clauses.size} clauses, {proof.size} LRAT actions)"
