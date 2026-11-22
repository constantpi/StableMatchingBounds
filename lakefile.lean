import Lake
open Lake DSL

package "StableMatchingBounds" where
  version := v!"0.1.0"

@[default_target]
lean_lib «StableMatchingBounds» where
  -- add library configuration options here

require StableMatching from git "https://github.com/constantpi/StableMatchingLean.git" @ "f5d282febeecdcfc591f25d9075ec3ec4465b67c"
