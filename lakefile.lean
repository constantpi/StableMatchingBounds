import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.1.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git "https://github.com/constantpi/StableMatchingLean.git" @ "f1e8080f778e0f9a7fb29e7db736823faebabf54"
