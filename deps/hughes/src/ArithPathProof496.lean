import APInverse496

namespace ArithPathProof496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APInverse496

theorem arithPath (hAlt : AltPath) : ArithPath := by
  intro X k L A0 ν A B T R hν hA hB hR hband hk hbound
  rw [arithmetic_walks hAlt X k L A0 ν A B R,
    ← pair_sum_walks X k L A0 ν hν hk A B T hA hB hband R hR hbound,
    pair_sum_counts X k ν A B T R]

end ArithPathProof496
