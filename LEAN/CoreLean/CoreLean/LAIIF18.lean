module

public import CoreLean.GridDG38A

@[expose] public section

/-! # `lem:derived-grid-maps` for one union of cubes

The derived configurations `U_{m,Z}(𝐔; U)` of one union `Z` of cubes of `π_{m−1}` (side `L^{a+m−1}a₀`) in `X̂` and of its
image `Z'` correspond (`derived_cube_map`): the proof of `derivedBoundsA_map` for one `Z` and the pair `(U, 𝐔)`, without
the quantifier over the subsets of `X` and without the pair `(U, U)`. Used for the condition (iv) of the representatives
of the cubes at the transported critical data (`cubeRep_transported`, `lem:layer-pair`(iv)) and for the derived
minimisers there.
* `derived_cube_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

namespace WGrid

/-- **The derived configurations of one union of cubes and of its image correspond** (see the module
documentation). -/
theorem derived_cube_map [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (P : DerivedConstants hG G.T.L), P.Good →
      C * P.C_d * P.aV1' ≤ P.C_d' * min P.aV1 r → (G.T.L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * P.aV1')) ≤ c * P.C_d' →
    ∀ {mc m : ℕ} (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT) (hm₁ : P.m₁ ≤ mc) {a : ℕ} (hmcM : mc + 1 ≤ a)
      (ha : a ≤ G.T.mT) (ha' : a ≤ G.T'.mT)
      (hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hm1 : 1 ≤ m) (hmn : m ≤ G.n + 1) (hmk : m ≤ G.T.k) (hmk' : m ≤ G.T'.k) (hSzm : GridSizesA G a mc m P.m₁)
      (hMesh : G.S.L * P.R₂ * G.S.L ^ P.m₁ ≤ G.S.L ^ mc) (hϱ : P.ϱ ≤ ((27 * G.S.L ^ mc : ℕ) : ℝ))
      (hTor : 10 * G.S.L ^ mc < G.S.L ^ G.T.mT) (hTor' : 10 * G.S.L ^ mc < G.S.L ^ G.T'.mT)
      {C : Set (Tor (ellT G.T.L G.T.mT))} {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
      (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a (m - 1)))
      (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a (m - 1)))
      (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C ⊆ G.X)
      (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C' = G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
      (U V : Config N (SequenceAverages.N0 G.T)) (U' V' : Config N (SequenceAverages.N0 G.T'))
      (hUZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ → U' (G.τ.σ μ) (G.τ.map x) = U μ x)
      (hVZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ → V' (G.τ.σ μ) (G.τ.map x) = V μ x)
      (hBl₀ : ∀ c, derivedDeviation G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)
        (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
          (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) U)
        (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
          (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) V) c ∈ Gg.lieC)
      (hD : DerivedHypotheses G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V),
      DerivedHypotheses G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V' ∧
        ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
          derivedMinimiser G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V' (G.τ.σ μ) (G.τ.map x) =
            derivedMinimiser G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V μ x := by
  obtain ⟨c, C, r, hc, hC1, hr0, hDGM⟩ := derived_grid_maps Gg hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC1, hr0, ?_⟩
  intro G hGh P hP hPC1 hPC2 mc m hmc hmc' hm₁ a hmcM ha ha' hvdn hm1 hmn hmk hmk' hSzm hMesh hϱ hTor hTor' C C' hC hC'
    hZX hZZ U V U' V' hUZ hVZ hBl₀ hD
  have hR₂5 : 5 ≤ P.R₂ := (by norm_num : 5 ≤ 6).trans ((Nat.le_add_left 6 _).trans hP.2.2.1)
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  obtain ⟨hZ, hZe⟩ := G.S.L_odd.pow (n := a + (m - 1))
  have hZo : 2 * hZ + 1 = G.S.L ^ (a + (m - 1)) := hZe.symm
  have habM : a + (m - 1) ≤ a + G.n := by omega
  have hRZ : 2 * hZ < SequenceAverages.N0 G.T := by have := hSzm.hL5; omega
  have hRZ' : 2 * hZ < SequenceAverages.N0 G.T' := by have := hSzm.hL5'; omega
  obtain ⟨hΩ, hΩX, hWide, hWide'⟩ := G.minimal_geometry (m₁ := P.m₁) (R₂ := P.R₂) (ha_le := ha) (ha_le' := ha')
    (hvd := vdA hvdn (by omega : mc + m ≤ a + G.n)) hmk hmk' hmc hmc' hm1 hmn hmcM hZo
    hSzm.hm0 hSzm.hm0' hSzm.hszD hSzm.hszD' hMesh hC hC' hZX hZZ
  -- the reblocked minimal sequences
  have hMesh' : G.S'.L * P.R₂ * G.S'.L ^ P.m₁ ≤ G.S'.L ^ mc := by rw [G.hL]; exact hMesh
  have hTor'' : 10 * G.S'.L ^ mc < G.S'.L ^ G.T'.mT := by rw [G.hL]; exact hTor'
  obtain ⟨hcol, hRM, -, -, -⟩ := reblock_facts (minimalSeq G.T P.m₁ mc
    (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) m hmk hmc) hm₁ hMesh le_rfl hTor hWide hR₂5
  obtain ⟨hcol', hRM', -, -, -⟩ := reblock_facts (minimalSeq G.T' P.m₁ mc
    (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') m hmk' hmc') hm₁ hMesh' le_rfl hTor'' hWide' hR₂5
  have hbZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
      G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') (G.τ.σ μ) := fun μ x hx => by
    rw [hZZ]; exact G.bondsOf_map hZX hx
  have hrel : ∀ (F : Config N (SequenceAverages.N0 G.T)) (F' : Config N (SequenceAverages.N0 G.T')),
      (∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
        F' (G.τ.σ μ) (G.τ.map x) = F μ x) →
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')
          (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁
            (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C'))
            (G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') F') (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C)
          (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁
            (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
            (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) F) μ x := by
    intro F F' hF μ x hx
    exact (support_config_value_on _ _ F' (G.τ.σ μ) _ (hbZ μ x hx)).trans
      ((hF μ x hx).trans (support_config_value_on _ _ F μ x hx).symm)
  obtain ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩ := hD
  obtain ⟨hCa, hcs⟩ := range_of_admissible (L := (G.T.L : ℝ)) P.one_le_C_d P.C_d'_pos hC1 hadm hB₃0 hPC1 hPC2
  have hDG := hDGM G hGh P hP hmk hmk' hmc hmc' _ _ hm₁ hZX hZZ.symm hΩ hΩX (by omega) hSzm.hsm hSzm.hsm'
    hSzm.hsz hSzm.hsz' hSzm.hrad hSzm.hrad3 hSzm.hr hMesh hϱ hTor hTor'' hWide hWide' _ _ _ _
    (hrel U U' hUZ) (hrel V V' hVZ) h0 hadm hCa hcs hmem hreg hBl₀ hsmall
  exact G.derived_transport_Z P hmk hmk' hmc hmc' _ _ hm₁ hZX hZZ.symm hΩ hΩX (by omega) hSzm.hsm hSzm.hsm'
    hSzm.hsz hSzm.hsz' hSzm.hrad hSzm.hrad3 hcol hcol' hRM hRM' U V U' V' hUZ hVZ hDG.1 hDG.2
    ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩

end WGrid

end GridMaps
end CoreLean
