module

public import CoreLean.LABoxPairMem
public import CoreLean.LAChartTransport
public import CoreLean.LAPairGeom
public import CoreLean.LAVgCongr
public import CoreLean.PairTerms6
public import CoreLean.LAConsMapK3
public import CoreLean.PairTerms5

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` for a cube of the fourth term and its image, given the bounds of the forms

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind.
* `consMap3_last`: for a cube `□ ∈ F3(Y)` of `𝒢_{n+1}` and its image `consMap3 □ = □'`, the region data of `□`
  (`□̂₀ ⊂ Y`, the corner in `X̂`) and `□' = imgIdx □`.
* `KCube_grid_full`: `KCube_grid` with the numbers `𝖼^Z` of corresponding terms from `cubeBox_grid`, for forms `𝔥`,
  `A = cubeAp(Θ, H)`, `δA = cubeFieldA(Θ, ζ_□, H)` carried on `X̂` with values in `𝔤^c`, whose bounds on the bonds of the
  box of a contributing term of the scale `j` are `α_j`, `γ_j` with the chart bounds `K₀(α_j + γ_j) < 2c₂₀min{α₀, α₁}`,
  `K₀(α_j + γ_j) < C_dε_cube`.
* `consMap3_last`, `KCube_grid_full`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **A cube of `F3(Y)` and its image under `consMap3`** (see the module documentation). -/
theorem consMap3_last (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k})
    (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k})
    (hc : (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y)
    (e : consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' (Sum.inr ⟨Fin.last G.n, c⟩) = Sum.inr ⟨Fin.last G.n, c'⟩) :
    ∃ (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n c.1) ⊆ Y)
      (hkX : crd G.T 0 (kPt G.S G.n c.1) ∈ G.X), c'.1 = imgIdx hmM hvd hdN hdN' c.1 hkX := by
  obtain ⟨-, hsub⟩ := Finset.mem_filter.1 hc
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hd : DeepCube G (Fin.last G.n) c.1 := by
    intro w hw
    have hw' : ∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := hw
    exact deep_of_F3 hab hR c.1 hsub w fun ν => (hw' ν).trans (by linarith only [hP0])
  have hkX : crd G.T 0 (kPt G.S G.n c.1) ∈ G.X := by
    have := deep_of_F3 hab hR c.1 hsub 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  refine ⟨hsub, hkX, ?_⟩
  have e2 : consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' (Sum.inr ⟨Fin.last G.n, c⟩) =
      Sum.inr ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' c.1 hkX,
        isGood_imgIdx hmM hvd hdN hdN' hMs hMs' hsm hsm' (Fin.last G.n) c.1 c.2 hd⟩⟩ :=
    consMap3_inr hmM hvd hdN hdN' hMs hMs' hsm hsm' (by simp only [gidxMap, dif_pos hd])
  rw [e2] at e
  have e3 := Sum.inr.inj e
  rw [Sigma.mk.inj_iff] at e3
  have e4 := eq_of_heq e3.2
  rw [← e4]

end WGrid
end GridMaps
end CoreLean
