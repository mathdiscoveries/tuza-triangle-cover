/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TuzaBound.LPCertificates

/-!
# Proposition 11(ii) Library Alias

Exposes `TuzaBound.LPCertificates.prop11_ii` under the library-level name
`TuzaBound.prop_gadget_part_ii` matching `Challenge.lean` / `comparator.json`.
-/

@[expose] public section

namespace TuzaBound

/-- **Proposition 11(ii):** library alias for `TuzaBound.LPCertificates.prop11_ii`. -/
alias prop_gadget_part_ii := LPCertificates.prop11_ii

end TuzaBound
