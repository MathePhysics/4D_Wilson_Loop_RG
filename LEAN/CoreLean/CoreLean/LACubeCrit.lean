module

public import CoreLean.RetainedCriticalCurrent
public import CoreLean.LAChartTransport
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LATripleTransport
public import CoreLean.GridDG13

@[expose] public section

/-! # The current of a support under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis of the uniqueness clause of
`thm:critical`(ii) that the move of the transported comparison solution is critical on the support. The criticality on a
support `W` pairs the test forms with the current `J_W(U) = D^*_U F_W(U)` of the plaquettes of `W`
(`supportCurrent`). The current is local: at a site `x` it reads the configuration on the box of the radius `4` about
`x` and the plaquettes of `W` at `x` and `x - e_ν`. So for a site `x` of `X` and
configurations agreeing on that box about `x` and `τ(x)`:
* `supportCurvature_ofs_map`: the plaquettes of `W` and of `τ(W)` at offsets of size at most `1` correspond
  (`plaqIn_ofs_map`), and so do the curvatures (`plaq_agree`);
* `supportCurrent_map`: the current of `τ(W)` at `τ(x)` is that of `W` at `x` (the link and the curvatures at `x` and
  `x - e_ν`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **The curvatures of the plaquettes of a support at an offset site and at its image agree**, for an offset of size
at most `1` from a site of `X` and configurations agreeing on the box of the radius `4`. -/
lemma supportCurvature_ofs_map [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hU : AgreeP G.τ.σ U U' x (G.τ.map x) 4)
    {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ 1) (ν μ : Fin 4) :
    supportCurvature G.T' hG (G.τ.map '' W) U' (G.τ.σ ν) (G.τ.σ μ) (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) =
      supportCurvature G.T hG W U ν μ (ofs x w) := by
  have hp := G.plaqIn_ofs_map hW hx hw ν μ
  have hU1 : AgreeP G.τ.σ U U' (ofs x w) (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) 3 := hU.shift w 3 (fun i => by have := hw i; omega)
  unfold supportCurvature
  split_ifs with h1 h2 h2
  · unfold curv
    rw [plaq_agreeP hU1 ν μ, G.aC_eq]
  · exact absurd (hp.2 h1) h2
  · exact absurd (hp.1 h2) h1
  · rfl

/-- **The currents of a support at a site of `X` and at its image agree** (see the module documentation). -/
lemma supportCurrent_map [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hU : AgreeP G.τ.σ U U' x (G.τ.map x) 4) (μ : Fin 4) :
    supportCurrent G.T' hG (G.τ.map '' W) U' (G.τ.σ μ) (G.τ.map x) = supportCurrent G.T hG W U μ x := by
  unfold supportCurrent Ds2
  refine (BoxAgree.sum_ne_perm' G.τ.σ μ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
  split_ifs with hνμ
  · beta_reduce
    unfold Dbw
    have h1 : ∀ i, |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => by
      by_cases hi : i = ν
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
    -- the link from `x` back along `e_ν`
    have hs : (Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) ∘ G.τ.σ.symm = Pi.single (G.τ.σ ν) (-1) :=
      single_comp_symm G.τ.σ ν (-1)
    have hs0 : (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 := rfl
    have hl : U'.val ⟨G.τ.map x, G.τ.σ ν, false⟩ = U.val ⟨x, ν, false⟩ := by
      have h := hU (Pi.single ν (-1)) (fun i => (h1 i).trans (by norm_num)) ν
      rw [hs] at h
      show (U' (G.τ.σ ν) (G.τ.map x - unit _ (G.τ.σ ν)))⁻¹ = (U ν (x - unit _ ν))⁻¹
      rw [sub_unit_eq_ofs, sub_unit_eq_ofs, h]
    have hc1 := G.supportCurvature_ofs_map hG hW hx hU h1 ν μ
    have hc0 := G.supportCurvature_ofs_map hG hW hx hU h0 ν μ
    rw [hs0, ofs_zero, ofs_zero] at hc0
    rw [hs] at hc1
    rw [sub_unit_eq_ofs, sub_unit_eq_ofs, hl, hc1, hc0, G.aC_eq]
  · rfl

end WGrid
end GridMaps
end CoreLean

end
