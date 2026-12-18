import DirtyT3

namespace Dirty.Root275

/-- Assemble precisely the four frozen raw bounds. -/
theorem root (hF0 : Dirty.RawF0) (hF1 : Dirty.RawF1)
    (hBk0 : Dirty.RawBk0) (hBk1 : Dirty.RawBk1) : Dirty.T3 :=
  And.intro hF0 (And.intro hF1 (And.intro hBk0 hBk1))

end Dirty.Root275
