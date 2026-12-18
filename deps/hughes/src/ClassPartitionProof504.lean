import ClassBase504
set_option maxHeartbeats 600000
namespace ClassPartitionProof504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 ClassBase504 Matrix

noncomputable def pts (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ) : Finset Vec :=
  (boxPts A B).filter (fun Q => (Q.1 : ℝ)/A ∈ I1 ∧ (Q.2 : ℝ)/B ∈ I2 ∧
    (cOf Q : ℝ)/Q.1 ∈ I3 ∧ ∀ p ∈ Sp, ellP p ν Q.1 (cOf Q) = lam p)

lemma modulus_dvd (Sp : Finset ℕ) (p : ℕ) (hp : p ∈ Sp) : p ∣ modulus Sp :=
  Finset.dvd_prod_of_mem (fun p : ℕ => p) hp

lemma root_to_pts (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ)
    (hA : 0 < A) (hB : 0 < B) (hSp : ∀ p ∈ Sp,p.Prime) (hI1 : I1 ⊆ Set.Icc 1 16) (hI2 : I2 ⊆ Set.Icc 1 2)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) (hg : g ∈ classes Sp ν lam)
    (q : ℤ × ℤ × ℤ × ℤ) (hq : q ∈ RootSet A B (modulus Sp) g I1 I2 I3) :
    (q.1,q.2.2.1) ∈ pts A B ν Sp lam I1 I2 I3 := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp hSp).ne'⟩
  rcases q with ⟨u,c,v,d⟩
  rcases hq with ⟨hu,hv,hc,hcu,hd,huI,hvI,hcI,hug,hcg,hvg,hdg⟩
  have hprim := primitive_of_det u c v d hd
  have hcan := canonical (u,v) hprim (by omega)
  have huniq := completion_unique u c v d (cOf (u,v)) (dRoot (u,v))
    (by omega) hc hcu hcan.1 hcan.2.1 hd hcan.2.2
  have hcval : c = cOf (u,v) := huniq.1
  apply Finset.mem_filter.mpr
  refine ⟨(box_mem A B (u,v)).mpr ⟨hprim, ?_⟩, ?_⟩
  · have h1 := hI1 huI
    have h2 := hI2 hvI
    exact ⟨by simpa using (le_div_iff₀ hA).mp h1.1,
      by simpa [mul_comm] using (div_le_iff₀ hA).mp h1.2,
      by simpa using (le_div_iff₀ hB).mp h2.1,
      by simpa [mul_comm] using (div_le_iff₀ hB).mp h2.2⟩
  · refine ⟨huI,hvI,by simpa [← hcval] using hcI,?_⟩
    intro p hp
    have huval : ((g 0 0).val : ZMod p) = (u : ZMod p) := by
      rw [← hug]
      exact reduce_int _ _ (modulus_dvd Sp p hp) u
    have hcval' : ((g 0 1).val : ZMod p) = (c : ZMod p) := by
      rw [← hcg]
      exact reduce_int _ _ (modulus_dvd Sp p hp) c
    rw [← hcval]
    exact (ell_congr p ν _ _ _ _ (by simpa using huval) (by simpa using hcval')).symm.trans
      (hg p hp)

lemma tuple_unique (A B : ℝ) (S : ℕ)
    (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ)
    (q r : ℤ × ℤ × ℤ × ℤ)
    (hq : q ∈ RootSet A B S g I1 I2 I3) (hr : r ∈ RootSet A B S h I1 I2 I3)
    (he : (q.1,q.2.2.1)=(r.1,r.2.2.1)) : q=r ∧ g=h := by
  rcases q with ⟨u,c,v,d⟩
  rcases r with ⟨u',c',v',d'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rcases hq with ⟨hu,hv,hc,hcu,hd,huI,hvI,hcI,hug,hcg,hvg,hdg⟩
  rcases hr with ⟨hu',hv',hc',hcu',hd',huI',hvI',hcI',huh,hch,hvh,hdh⟩
  obtain ⟨rfl,rfl⟩ := completion_unique u c v d c' d' (by omega)
    hc hcu hc' hcu' hd hd'
  refine ⟨rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact hug.symm.trans huh
  · exact hcg.symm.trans hch
  · exact hvg.symm.trans hvh
  · exact hdg.symm.trans hdh

noncomputable def rootMat (S : ℕ) (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod S) :=
  ⟨!![(Q.1 : ZMod S), (cOf Q : ZMod S); (Q.2 : ZMod S), (dRoot Q : ZMod S)], by
    rw [Matrix.det_fin_two]
    change (Q.1 : ZMod S)*(dRoot Q : ZMod S)-(cOf Q : ZMod S)*(Q.2 : ZMod S)=1
    have h := congrArg (fun z : ℤ => (z : ZMod S)) (canonical Q hQ hu).2.2
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one] using h⟩

lemma pts_to_root (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ)
    (hA : 0 < A) (hB : 0 < B) (hSp : ∀ p ∈ Sp,p.Prime) (Q : Vec) (hQ : Q ∈ pts A B ν Sp lam I1 I2 I3) :
    ∃ g : classes Sp ν lam, ∃ q : RootSet A B (modulus Sp) g.val I1 I2 I3,
      (q.val.1,q.val.2.2.1)=Q := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp hSp).ne'⟩
  rcases Finset.mem_filter.mp hQ with ⟨hbox,huI,hvI,hcI,hlines⟩
  have hb := (box_mem A B Q).mp hbox
  have hu : 0 < Q.1 := by
    have h : (0 : ℝ) < (Q.1 : ℝ) := lt_of_lt_of_le hA hb.2.1
    exact_mod_cast h
  have hv : 0 < Q.2 := by
    have h : (0 : ℝ) < (Q.2 : ℝ) := lt_of_lt_of_le hB hb.2.2.2.1
    exact_mod_cast h
  let g := rootMat (modulus Sp) Q hb.1 hu
  have hg : g ∈ classes Sp ν lam := by
    intro p hp
    apply (ell_congr p ν _ _ Q.1 (cOf Q) ?_ ?_).trans (hlines p hp)
    · simpa [g,rootMat] using reduce_int (modulus Sp) p (modulus_dvd Sp p hp) Q.1
    · simpa [g,rootMat] using reduce_int (modulus Sp) p (modulus_dvd Sp p hp) (cOf Q)
  refine ⟨⟨g,hg⟩, ⟨(Q.1,cOf Q,Q.2,dRoot Q),?_⟩,Prod.eta _⟩
  have hc := canonical Q hb.1 hu
  dsimp only [RootSet,Set.mem_setOf_eq]
  exact ⟨by change 1≤Q.1;omega,by change 1≤Q.2;omega,
    hc.1,hc.2.1,hc.2.2,huI,hvI,hcI,rfl,rfl,rfl,rfl⟩

 theorem partition : RootDecomp479.ClassPartition := by
  intro A B ν Sp lam I1 I2 I3 hA hB hp hI1 hI2 hI3
  have hc := classes_finite Sp ν lam (fun p h => (hp p h).1)
  letI : Fintype (classes Sp ν lam) := hc.fintype
  let E := pts A B ν Sp lam I1 I2 I3
  let F := (g : classes Sp ν lam) × RootSet A B (modulus Sp) g.val I1 I2 I3
  let f : F → E := fun z => ⟨(z.2.val.1,z.2.val.2.2.1),
    root_to_pts A B ν Sp lam I1 I2 I3 hA hB (fun p h => (hp p h).1) hI1 hI2 z.1.val z.1.property
      z.2.val z.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have h := tuple_unique A B (modulus Sp) x.1.val y.1.val I1 I2 I3
        x.2.val y.2.val x.2.property y.2.property (congrArg Subtype.val he)
      have hg : x.1=y.1 := Subtype.ext h.2
      cases x with
      | mk gx qx =>
        cases y with
        | mk gy qy =>
          dsimp at hg
          subst gy
          exact congrArg (Sigma.mk gx) (Subtype.ext h.1)
    · intro Q
      obtain ⟨g,q,he⟩ := pts_to_root A B ν Sp lam I1 I2 I3 hA hB (fun p h => (hp p h).1) Q.val Q.property
      exact ⟨⟨g,q⟩,Subtype.ext he⟩
  letI : Finite F := Finite.of_injective f hf.1
  letI (g : classes Sp ν lam) : Finite (RootSet A B (modulus Sp) g.val I1 I2 I3) := by
    apply Finite.of_injective (fun q => (⟨g,q⟩ : F))
    intro a b he
    exact eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  have hE : Nat.card E = E.card := by simp [Nat.card_eq_fintype_card]
  refine ⟨hc,?_⟩
  change E.card = _
  rw [← hE, ← hcard, Nat.card_sigma]
  exact (Finset.sum_subtype hc.toFinset (fun g => hc.mem_toFinset)
    (fun g => Nat.card (RootSet A B (modulus Sp) g I1 I2 I3))).symm
end ClassPartitionProof504
