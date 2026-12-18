import RootZGeometry
import RootZInvariant

namespace RootZProof
open Reg Count Dirty Engine EngineRoot

theorem target : EngineRoot.Z := by
  constructor
  · intro ν A B T s t0 r _hν hA hB hT hs hsu ht htu _hr _hru
    have he := RootZGeometry.root_mem ν A B T s t0 r hA hB hT hs hsu ht htu
    have hp := RootZGeometry.primitive_mem ν A B T s t0 r
    have hb := RootZGeometry.ratio_bounds ν A B T s t0 r hA (by linarith)
    exact ⟨he, hp, hb, RootZGeometry.exists_root_data ν A B T s t0 r he hp hb⟩
  · exact RootZInvariant.root_invariance

end RootZProof
