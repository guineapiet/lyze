import Lake
open Lake DSL

package lyze_semantics where

lean_lib LyzeSemantics where

@[default_target]
lean_exe export_vectors where
  root := `ExportVectors
