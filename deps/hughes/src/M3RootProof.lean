import MainM3
namespace M3Proof

theorem root (h1 : MainM3.M3Pins) (h2 : MainM3.M3a)
    (h3 : MainM3.M3b) (h4 : MainM3.M3NonVac) : MainM3.M3 :=
  ⟨h1, h2, h3, h4⟩

end M3Proof
