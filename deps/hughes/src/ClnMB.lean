import ClnBlock

/-!
# Toolkit for lem:clean: G6, `Reg.MB D AAA ∅ ∅ B` is a compression of `Nall D AAA`

For any `D : Reg.Setup` and any matrix `AAA` on states (no hypothesis: no `JoinedSupport`, no
`LinesAgree`), the entry of `Reg.MSI D AAA ∅ ∅` from `(t, f')` to `(s, f)` is
`if f = f' then Nall D AAA s t else 0`, where
`Nall D AAA s t = AAA s t * ∏_{p ∈ G_s \ G_t} ov p * ∏_{p ∈ G_t \ G_s} ov p`.
Reason: a `Quad` has `f = none` on its own `G`; with `St = I = ∅` the factor at `p ∈ G_s \ G_t`
asks `f' p = none`, the factor at `p ∈ G_t \ G_s` asks `f p = none`, and the first product asks
`f = f'` off `G_s ∪ G_t`; together these say `f = f'`, and then every indicator is `1`.
So `MSI ∅ ∅` is block-diagonal over the excited data `f` (the pair `(E, λ)`), each block is the
principal submatrix of `Nall` on `{s | f = none on G_s}`, and `MB` is a principal submatrix of
`MSI`. Hence `IsBound (Nall D AAA) c → IsBound (MB D AAA ∅ ∅ B) c` for every `B`.
-/

namespace Cln

open Matrix Reg

/-- The all-states matrix `N(s,t) = AAA(s,t) ∏_{q ∈ G \ G'} ov q ∏_{q ∈ G' \ G} ov q`. -/
noncomputable def Nall (D : Setup) (AAA : Matrix (State D) (State D) ℂ) :
    Matrix (State D) (State D) ℂ :=
  fun s t => AAA s t * (∏ p ∈ grp s \ grp t, ov D p) * (∏ p ∈ grp t \ grp s, ov D p)

theorem MSI_empty_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (q q' : Quad D) :
    MSI D AAA ∅ ∅ q q' = if q.1.2 = q'.1.2 then Nall D AAA q.1.1 q'.1.1 else 0 := by
  classical
  unfold MSI Nall
  simp only [Finset.notMem_empty, if_false]
  by_cases hf : q.1.2 = q'.1.2
  · rw [if_pos hf]
    have h1 : (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ,
        (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)) = 1 :=
      Finset.prod_eq_one (fun p _ => by rw [hf, if_pos rfl])
    have h2 : (∏ p ∈ grp q.1.1 \ grp q'.1.1, (if q'.1.2 p = none then ov D p else 0)) =
        ∏ p ∈ grp q.1.1 \ grp q'.1.1, ov D p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : q.1.2 p = none := q.2 p (Finset.mem_sdiff.mp hp).1
      rw [← hf, if_pos this]
    have h3 : (∏ p ∈ grp q'.1.1 \ grp q.1.1, (if q.1.2 p = none then ov D p else 0)) =
        ∏ p ∈ grp q'.1.1 \ grp q.1.1, ov D p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : q'.1.2 p = none := q'.2 p (Finset.mem_sdiff.mp hp).1
      rw [hf, if_pos this]
    rw [h1, h2, h3, mul_one]
  · rw [if_neg hf]
    obtain ⟨p, hp⟩ : ∃ p, q.1.2 p ≠ q'.1.2 p := by
      by_contra hc
      push Not at hc
      exact hf (funext hc)
    by_cases hs : p ∈ grp q.1.1
    · have hq : q.1.2 p = none := q.2 p hs
      have ht : p ∉ grp q'.1.1 := fun ht => hp (by rw [hq, q'.2 p ht])
      have hz : (∏ p ∈ grp q.1.1 \ grp q'.1.1, (if q'.1.2 p = none then ov D p else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hs, ht⟩)
          (by rw [if_neg (fun h => hp (by rw [hq, h]))])
      rw [hz]; ring
    · by_cases ht : p ∈ grp q'.1.1
      · have hq' : q'.1.2 p = none := q'.2 p ht
        have hz : (∏ p ∈ grp q'.1.1 \ grp q.1.1, (if q.1.2 p = none then ov D p else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨ht, hs⟩)
            (by rw [if_neg (fun h => hp (by rw [hq', h]))])
        rw [hz]; ring
      · have hz : (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ,
            (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (i := p) (Finset.mem_compl.mpr (by simp [hs, ht])) (by rw [if_neg hp])
        rw [hz]; ring

/-- (G6, first half) `IsBound (Nall D AAA) c → IsBound (MSI D AAA ∅ ∅) c`. -/
theorem MSI_empty_bound (D : Setup) (AAA : Matrix (State D) (State D) ℂ) {c : ℝ}
    (hN : IsBound (Nall D AAA) c) : IsBound (MSI D AAA ∅ ∅) c := by
  classical
  refine isBound_of_blocks (MSI D AAA ∅ ∅) (fun q => q.1.2) (fun q => q.1.2) hN.1 ?_ ?_
  · intro q q' hne
    rw [MSI_empty_entry, if_neg hne]
  · intro f
    have he : blk (MSI D AAA ∅ ∅) (fun q : Quad D => q.1.2) (fun q : Quad D => q.1.2) f f =
        (Nall D AAA).submatrix (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1)
          (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1) := by
      ext q q'
      simp only [blk, Matrix.submatrix_apply]
      rw [MSI_empty_entry, if_pos (q.2.trans q'.2.symm)]
    rw [he]
    have hinj : Function.Injective (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1) := by
      intro q q' h
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h (q.2.trans q'.2.symm)
    exact isBound_submatrix _ hN _ _ hinj hinj

/-- (G6) For every `Reg.Setup`, every `AAA` and every `B`:
`IsBound (Nall D AAA) c → IsBound (MB D AAA ∅ ∅ B) c`. -/
theorem MB_empty_bound (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ) {c : ℝ}
    (hN : IsBound (Nall D AAA) c) : IsBound (MB D AAA ∅ ∅ B) c :=
  isBound_submatrix _ (MSI_empty_bound D AAA hN) _ _ Subtype.val_injective Subtype.val_injective

/-- The block structure of `MB ∅ ∅` itself (useful for non-vacuity): its entries are the entries
of `Nall` when the excited data agree, and `0` otherwise. -/
theorem MB_empty_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ)
    (q q' : QuadB D B) :
    MB D AAA ∅ ∅ B q q' = if q.1.1.2 = q'.1.1.2 then Nall D AAA q.1.1.1 q'.1.1.1 else 0 :=
  MSI_empty_entry D AAA q.1 q'.1

end Cln
