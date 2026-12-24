module

public import CoreLean.LR2
public import CoreLean.DetPolymers
public import CoreLean.FieldBoundsCongr
public import CoreLean.GridDom1
public import CoreLean.PermCov

@[expose] public section

/-! # The Hölder numbers over the pairs of a set under a correspondence of sites

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "the grid map carries ... the norms, and the
moduli". The Hölder numbers of `def:local-divergence-form` and `def:pair-space` are suprema of the quotients
`(|x − x'|₁/a_j)^{−β}|Ad_{U(γ)}f(x') − f(x)|` over the pairs `(x, x')` with a property `P`, `x ≠ x'`, `|x − x'|₁ ≤ L^j`,
and the shortest paths `γ` from `x` to `x'` (`holderTermsOn`). A correspondence `ψ` of the sets `Q'` and `Q`
(`SiteCorr`) carries the shortest paths in `Q'` to shortest paths in `Q` with the same ends' images and holonomies
(`SiteCorr.isPath_map`, `SiteCorr.val_bond`). So if `P'` at a pair gives `P` at the images, the values of `f'` at the
ends are those of `f` at the images, and the shortest paths of the pairs with `P'` lie in `Q'`, then every quotient of
the second setting is one of the first (`SiteCorr.holderTermsOn_sub`). Two correspondences in opposite directions give
equal sets of quotients, so equal Hölder numbers (`holderNormOn_eq_of_sub`).
* `SiteCorr.holderTermsOn_sub`, `holderNormOn_eq_of_sub`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField

variable {N : ℕ} {S S' : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {Q' : Set (Site (SequenceAverages.N0 S'))}

namespace SiteCorr

variable (C : SiteCorr Q Q')

/-- **Every Hölder quotient of the second setting is one of the first** (see the module documentation). -/
theorem holderTermsOn_sub (hL : S'.L = S.L) {ι : Type*} (e : ι → ι) (j : ℕ) {U : Config N (SequenceAverages.N0 S)}
    {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → U' μ y = U (C.σ μ) (C.ψ y)) (β : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 S') → Matrix (Fin N) (Fin N) ℂ)
    (P : ι → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Prop)
    (P' : ι → Site (SequenceAverages.N0 S') → Site (SequenceAverages.N0 S') → Prop)
    (h : ∀ i y y', P' i y y' → Blocks.d1 y y' ≤ S'.L ^ j →
      y ∈ Q' ∧ y' ∈ Q' ∧ P (e i) (C.ψ y) (C.ψ y') ∧ f' i y = f (e i) (C.ψ y) ∧ f' i y' = f (e i) (C.ψ y'))
    (hpath : ∀ i y y' γ, P' i y y' → Blocks.d1 y y' ≤ S'.L ^ j → IsShortest y y' γ →
      ∀ b ∈ γ, b.site ∈ Q' ∧ b.plus ∈ Q') :
    holderTermsOn S'.L j U' β f' P' ⊆ holderTermsOn S.L j U β f P := by
  rintro _ ⟨i, y, y', γ, hP, hne, hd, hγ, rfl⟩
  obtain ⟨hyQ, hyQ', hPψ, hf, hf'⟩ := h i y y' hP hd
  have hpth := hpath i y y' γ hP hd hγ
  obtain ⟨hpm, hpe⟩ := C.isPath_map hpth hγ.1
  have hd1 := C.d1_eq hyQ hyQ'
  have hhol : U.hol (γ.map C.bond) = U'.hol γ := by
    unfold Config.hol
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    exact val_bond C hU (hpth b hb).1 (hpth b hb).2
  refine ⟨e i, C.ψ y, C.ψ y', γ.map C.bond, hPψ, fun he => hne (C.injOn hyQ hyQ' he), ?_, ⟨hpm, ?_, ?_⟩, ?_⟩
  · rw [hd1, ← hL]; exact hd
  · rw [hpe, hγ.2.1]
  · rw [List.length_map, hγ.2.2, hd1]
  · rw [hd1, hhol, hf, hf', hL]

end SiteCorr

/-- **Equal sets of quotients give equal Hölder numbers.** -/
theorem holderNormOn_eq_of_sub {n n' : ℕ} [NeZero n] [NeZero n'] {ι ι' : Type*} {L L' j : ℕ} {U : Config N n}
    {U' : Config N n'} {β : ℝ} {f : ι → Site n → Matrix (Fin N) (Fin N) ℂ}
    {f' : ι' → Site n' → Matrix (Fin N) (Fin N) ℂ} {P : ι → Site n → Site n → Prop}
    {P' : ι' → Site n' → Site n' → Prop}
    (h₁ : holderTermsOn L' j U' β f' P' ⊆ holderTermsOn L j U β f P)
    (h₂ : holderTermsOn L j U β f P ⊆ holderTermsOn L' j U' β f' P') :
    holderNormOn L' j U' β f' P' = holderNormOn L j U β f P := by
  unfold holderNormOn
  rw [Set.Subset.antisymm h₁ h₂]

end GridMaps
end CoreLean
