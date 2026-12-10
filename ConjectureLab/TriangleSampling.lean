module

public import Mathlib.Data.Rat.Lemmas

namespace ConjectureLab.TriangleSampling

private def falling (n d : Nat) : Nat :=
  ((List.range d).map fun j => n - j).prod

/-- Contribution of one representative to a fixed-size sample of m out of s.
The formula is used with 1 ≤ d < s. -/
private def contribution (s m d : Nat) : ℚ :=
  let allWays := falling (s - 1) d
  let bad := falling (m - 1) d + d * (s - m) * falling (m - 1) (d - 1)
  (m : ℚ) / s * (1 - (bad : ℚ) / allWays)

/-- Exact lower bound for this finite range (all degree thresholds are at most 11). -/
public def lower (t : Nat) : ℚ :=
  let s := t - 1
  let m := (5 * s + 7) / 8
  ((List.range 10).map fun j =>
    let d := j + 2
    let first := (d - 1) * (d - 2) / 2
    let last := d * (d - 1) / 2
    ((min s last - first : Nat) : ℚ) * contribution s m d).sum

/-- The arithmetic part of the sampling argument, independent of the earlier large-t bound. -/
public theorem finite_margins :
    [40, 42, 44, 45, 46, 47, 48, 49, 50, 51].all
      (fun t => decide ((((t + 1) / 2 - 1 : Nat) : ℚ) < lower t)) = true := by
  unfold lower contribution falling
  decide +kernel

end ConjectureLab.TriangleSampling
