import Mathlib
import Conjectures.Goldbach.Li2026Chain.D12Bridge

/-!
# Headline: the paper's Theorem 1.1 implies the platform's frozen proposition

Companion files (read in this order):

* `PaperImpliesFrozen.lean` — the frozen statement, the paper statement stated
  about `W`, the implication for that (stronger) form, and `theta_unbounded`.
* `D12Bridge.lean` — `D12`, the one-element bridge `D12 N <= W N + 1`, and the
  *faithful* paper statement `paperThmHonest` together with
  `honest_implies_frozen (h : paperThmHonest) : Frozen`.
-/

open Li2026

namespace Li2026Chain

/-- Li 2026, Theorem 1.1 stated about the paper's own counter `D_{1,2}`
(no additional hypotheses) implies the platform's frozen weak-Chen statement. -/
theorem paper_implies_weakchen (h : Li2026.paperThmHonest) : Li2026.Frozen :=
  Li2026.honest_implies_frozen h

end Li2026Chain

#print axioms Li2026Chain.paper_implies_weakchen
