import CleanPieces
import ClnMB

/-! Minimal proof of the frozen `Clean.Compress` (n20) from the toolkit's `Cln.MB_empty_bound` (n9):
`Clean.Nmat` and `Cln.Nall` are definitionally equal, so only the forward half of n23 is used. -/

namespace Compress330

theorem compress : Clean.Compress := fun D AAA B _c h => Cln.MB_empty_bound D AAA B h

end Compress330
