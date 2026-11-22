import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.1.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git "https://github.com/constantpi/StableMatchingLean.git" @ "ee782638574b1b7bf05af616e38ce6c12c7bd659"
