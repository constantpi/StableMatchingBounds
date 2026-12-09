import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.2.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git
  "https://github.com/constantpi/StableMatchingLean.git" @ "v0.2.0"
