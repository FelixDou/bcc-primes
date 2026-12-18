import DirtyT4

/-- Assemble the unchanged T4 root from exactly its three frozen pieces. -/
theorem Dirty.t4_from_pieces283
    (hF0 : Dirty.CompF0) (hBk0 : Dirty.CompBk0) (hNorm : Dirty.DirtyNorm) :
    Dirty.T4 :=
  And.intro hF0 (And.intro hBk0 hNorm)
