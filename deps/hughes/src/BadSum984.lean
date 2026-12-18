import BadPart984
noncomputable section
open Classical Finset CofTypeI959
namespace CofBadSum984

theorem reindex (B Q : ℕ) (Y : ℝ) (hB : B ≠ 0) (hY : 0 ≤ Y) (F : ℕ → ℂ)
    (hF : ∀ y, F y ≠ 0 → 1 ≤ y ∧ y ≤ Q) :
    (∑ y ∈ (Icc 1 Q).filter (fun y => (badPart B y : ℝ) ≤ Y), F y) =
      ∑ u ∈ (Icc 1 ⌊Y⌋₊).filter (supportedOn B),
        ∑ z ∈ (Icc 1 Q).filter (fun z => Nat.Coprime z B), F (u*z) := by
  let U := (Icc 1 ⌊Y⌋₊).filter (supportedOn B)
  let V := (Icc 1 Q).filter (fun z => Nat.Coprime z B)
  let T := (U ×ˢ V).filter (fun p => p.1*p.2 ≤ Q)
  have hbij : (∑ y ∈ (Icc 1 Q).filter (fun y => (badPart B y : ℝ) ≤ Y), F y) =
      ∑ p ∈ T, F (p.1*p.2) := by
    apply sum_bij (fun y _ => (badPart B y, y / badPart B y))
    · intro y hy
      obtain ⟨hyI, hyY⟩ := mem_filter.mp hy
      have hy1 := (mem_Icc.mp hyI).1
      have hyQ := (mem_Icc.mp hyI).2
      have hd := CofBadPart984.decomposition B y hB (by omega)
      have huY := Nat.le_floor hyY
      have hzQ := (Nat.div_le_self y (badPart B y)).trans hyQ
      change (badPart B y, y / badPart B y) ∈ (U ×ˢ V).filter _
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.1.1,huY⟩,hd.1⟩,
         mem_filter.mpr ⟨mem_Icc.mpr ⟨hd.2.1,hzQ⟩,hd.2.2.1⟩⟩,
        by simpa only [hd.2.2.2] using hyQ⟩
    · intro y hy z hz heq
      have hy1 := (mem_Icc.mp (mem_filter.mp hy).1).1
      have hz1 := (mem_Icc.mp (mem_filter.mp hz).1).1
      have hdY := (CofBadPart984.decomposition B y hB (by omega)).2.2.2
      have hdZ := (CofBadPart984.decomposition B z hB (by omega)).2.2.2
      have he := congrArg (fun p : ℕ × ℕ => p.1*p.2) heq
      simpa only [hdY, hdZ] using he
    · intro p hp
      obtain ⟨hpUV,hpQ⟩ := mem_filter.mp hp
      obtain ⟨hu,hz⟩ := mem_product.mp hpUV
      obtain ⟨huI,huS⟩ := mem_filter.mp hu
      obtain ⟨hzI,hzC⟩ := mem_filter.mp hz
      have hu1 := (mem_Icc.mp huI).1
      have hz1 := (mem_Icc.mp hzI).1
      have hb := CofBadPart984.inverse B p.1 p.2 hB huS (by omega) hzC
      have hquot : p.1*p.2 / p.1 = p.2 := Nat.mul_div_cancel_left _ (by omega)
      refine ⟨p.1*p.2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,hpQ⟩,?_⟩, ?_⟩
      · rw [hb]
        have hfloor := Nat.floor_le hY
        have huR : (p.1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast (mem_Icc.mp huI).2
        exact huR.trans hfloor
      · simp only [hb,hquot,Prod.mk.eta]
    · intro y hy
      have hy1 := (mem_Icc.mp (mem_filter.mp hy).1).1
      have hd := (CofBadPart984.decomposition B y hB (by omega)).2.2.2
      simp only [hd]
  calc
    _ = ∑ p ∈ T, F (p.1*p.2) := hbij
    _ = ∑ p ∈ U ×ˢ V, F (p.1*p.2) := by
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      by_contra hf
      have hprod := (hF _ hf).2
      exact hn (mem_filter.mpr ⟨hp,hprod⟩)
    _ = _ := by rw [sum_product]

end CofBadSum984
