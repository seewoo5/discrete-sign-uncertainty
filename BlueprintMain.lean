import VersoManual
import VersoBlueprint.PreviewManifest
import Blueprint

open Verso Doc
open Verso.Genre Manual

/-! Generator for the blueprint site. Run it with `lake exe vbp build`. -/

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
