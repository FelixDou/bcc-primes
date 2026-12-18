import RootDecompPins492
namespace RootDecompCountProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- A separate computable finite encoding, then a membership proof connecting it
-- to the actual closedPaths. Its cardinality is checked by the kernel.
def codeNodes : Finset (Vec × Finset (Site X)) :=
  (((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).filter
    (fun z => Int.gcd z.1 z.2 = 1)) ×ˢ
  (Finset.univ.filter (fun G : Finset (Site X) => G.card = 2))

def codePaths : Finset (Fin 3 → Vec × Finset (Site X)) :=
  (Fintype.piFinset (fun _ => codeNodes)).filter (fun p =>
    (p 0).1 = e1 ∧ p 2 = p 0 ∧
    ((p 0).2 ∩ (p 1).2).card = 1 ∧ ((p 1).2 ∩ (p 2).2).card = 1)

lemma code_card : codePaths.card = 48 := by decide +kernel

lemma isG_iff (G : Finset (Site X)) : IsG (setup X) G ↔ G.card = 2 := by
  classical
  have hf : G.filter (fun q : Site X => q.1 = 0) = G := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Subsingleton.elim _ _
  change (∀ i : Fin 1, (G.filter (fun q : Site X => q.1 = i)).card = 2) ↔ _
  simp only [Fin.forall_fin_one, hf]

lemma joined_iff (G H : Finset (Site X)) : JoinedG X G H ↔ (G ∩ H).card = 1 := by
  classical
  have hf : (G ∩ H).filter (fun q : Site X => q.1 = 0) = G ∩ H := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Subsingleton.elim _ _
  change (∀ i : Fin 1, ((G ∩ H).filter (fun q : Site X => q.1 = i)).card = 1) ↔ _
  simp only [Fin.forall_fin_one, hf]

lemma nodes_eq : nodeSet X 1 1 = codeNodes := by
  classical
  have hb : boxT 1 = Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 := by norm_num [boxT]
  ext x
  rcases x with ⟨z, G⟩
  constructor
  · intro hx
    obtain ⟨hz, hG⟩ := Finset.mem_product.mp hx
    obtain ⟨hbox, hC⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hIsG⟩ := Finset.mem_filter.mp hG
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨hb ▸ hbox, hC.1⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (isG_iff G).mp hIsG⟩
  · intro hx
    obtain ⟨hz, hG⟩ := Finset.mem_product.mp hx
    obtain ⟨hbox, hprim⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hG
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨hb.symm ▸ hbox, hprim, ?_⟩
      simp
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (isG_iff G).mpr hcard⟩

lemma paths_eq : closedPaths X 1 1 1 = codePaths := by
  classical
  ext p
  simp only [closedPaths, codePaths, Finset.mem_filter, Fintype.mem_piFinset, nodes_eq, joined_iff]
  simp [Fin.forall_fin_succ, Fin.last]

end RootDecompCountProof492
