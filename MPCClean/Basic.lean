import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# MPCClean: setup check

Confirms that the Mathlib dependency builds and that the parts of Mathlib this
project starts from are available:

* `riemannZeta`, Mathlib's Riemann zeta function;
* `riemannZetaZeros`, the set of its zeros, with closedness and discreteness results.

Research files for the pair correlation attempt go in `MPCClean/` and are
imported from `MPCClean.lean`.
-/

namespace MPCClean

/-- Smoke test: Mathlib's value of ζ(2). -/
theorem zeta_two_check : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

/-- Smoke test: the zero set of ζ is closed. -/
theorem zetaZeros_isClosed_check : IsClosed riemannZetaZeros := isClosed_riemannZetaZeros

end MPCClean

-- Axiom audit: each main theorem of a file gets a line like these. A theorem
-- counts as Lean-checked only if the build log shows no `sorryAx` here.
#print axioms MPCClean.zeta_two_check
#print axioms MPCClean.zetaZeros_isClosed_check
