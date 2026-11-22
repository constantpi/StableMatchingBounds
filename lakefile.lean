import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.1.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git "https://github.com/constantpi/StableMatchingLean.git" @ "4d830a01c758a0351b0b9803b6557d39cb26d466"
