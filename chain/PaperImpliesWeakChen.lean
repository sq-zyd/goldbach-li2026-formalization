import Mathlib
import Conjectures.Goldbach.Li2026Chain.HonestAssembly

/-!
# Headline: the paper's conclusion implies the platform's frozen proposition
-/

open Li2026
open Filter

namespace Li2026Chain

/-- Li 2026, Theorem 1.1 (faithful form, about `D_{1,2}`) plus the elementary
fact `theta N -> infinity` yields the platform's frozen weak-Chen statement. -/
theorem paper_implies_weakchen
    (h : paperThmHonest) (hu : thetaUnbounded) : Li2026.Frozen :=
  honest_implies_frozen h hu

end Li2026Chain

#print axioms Li2026Chain.paper_implies_weakchen
