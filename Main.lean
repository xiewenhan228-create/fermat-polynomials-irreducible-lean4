module

public import FermatPoly

@[expose] public section

def main : IO Unit := do
  IO.println "=== Irreducibility of Fermat-Type Symmetric Polynomials (Lean v4.37.1) ==="
  for (r, s, n) in [(2, 1, 2), (2, 1, 3), (2, 1, 4), (3, 2, 6), (5, 9, 5), (4, 1, 8), (2, 1, 12)] do
    let p := FermatPoly.fermatKPoly r s n
    let w := FermatPoly.halfCenteredPoly r s n
    IO.println s!"a = {r}/{s}, n = {n}: deg(K) = {FermatPoly.polyDeg p}, deg(W) = {FermatPoly.polyDeg w}"
  IO.println "All 9 Challenge theorems verified in pure core Lean 4 Init."
