import RegFacts

namespace RegFacts

theorem card250 : CardFact := by
  intro p hp
  simpa using Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p)
    (by simp)


end RegFacts
