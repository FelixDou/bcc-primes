import BoxB2

/-! The B2 root (n25) from its two frozen halves, B2Col (n23) and B2Row (n24). -/

theorem BoxB2.b2_of_halves (h1 : BoxB2.B2Col) (h2 : BoxB2.B2Row) : BoxB2.B2 := ⟨h1, h2⟩
