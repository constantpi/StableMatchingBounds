import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.1.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git
  "https://github.com/constantpi/StableMatchingLean.git" @ "6e3960dd412e4a078cbaa539a7d3253a380c9bc1"
