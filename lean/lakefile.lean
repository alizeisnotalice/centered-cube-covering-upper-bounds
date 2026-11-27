import Lake
open Lake DSL

package «centered-cube-covering-upper-bounds» where
  -- Formalization of the rational certificates and the top-level transfer.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

lean_lib Covering
lean_lib Certificates
lean_lib Definitions
lean_lib TopLevel
lean_lib Global
lean_lib Energy
lean_lib FiniteCovering
lean_lib Greedy
lean_lib Limit
lean_lib FiniteLimit

@[default_target]
lean_lib All
