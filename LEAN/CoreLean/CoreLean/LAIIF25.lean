module

public import CoreLean.LAGeom1
public import CoreLean.LAA2ConsTerm
public import CoreLean.LAIIF21
public import CoreLean.LAIIF17
public import CoreLean.LAIIF24

@[expose] public section

/-! # The data of a cube of the step at the transported critical data

BALABAN_CORE.tex, `lem:layer-pair`(iv) at the transported critical data of the second setting. For a good cube `□` of the
step deep in `X̂` (the box of the radius `12L^{m_M+n}` about its point in `X̂`) and its image cube `□'` (`imgIdx`), and the
critical data `𝐔^Y`, `U₀`, `F` of the first setting with the representative of `□₀` of `lem:layer-pair`(iv):
* `□₀` and `□'₀` are unions of cubes of `π_n` whose fine sites correspond (`isCubeUnion_tildeIter`, `cube0_map`);
* the derived configurations of `□₀` and `□'₀` (of the sequences `S`, `S'`) at the restricted data and at the
  transported restricted data correspond (`derived_cube_map_S`), and so do their bounds on `□₀^{∼−2}` and `□'^{∼−2}₀`
  (`bounds_transfer`);
* hence the transported restricted data are a representative of `□'₀` (`cubeRep_transported`, with the cubes of `π_n` as
  the cubes of the side `(2h + 1)a₀`, `2h + 1 = L^{m_M+n}`), and the derived minimisers correspond at the bonds of `□₀`
  (the input `hDM'` of `hder_transported`) (`cube_inputs_transported`).
The deviations of the derived data of `□₀` with values in `𝔤^c` (`hBl₀`) are the hypothesis of `derived_cube_map`; the
constants are those of `derived_cube_map_S`.
* `cube_inputs_transported`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative StepCubes

variable {N : ℕ} [NeZero N]

namespace WGrid

/-- **The representative of a cube and its derived minimiser at the transported critical data** (see the module
documentation). -/
theorem cube_inputs_transported (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h₀ →
    ∀ (hmM : G.S'.mM = G.S.mM) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT), Q.P.Good →
      C * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * Q.P.C_d * Q.P.aV1')) ≤ c * Q.P.C_d' →
    ∀ (hmcM : Q.mc + 1 ≤ G.S.mM) (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁)
      (hMesh : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc) (hϱ : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ))
      (hTor : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT) (hTor' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT)
      (k : Fin 4 → Fin (stepQ G.S G.n))
      (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
      (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
      (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T') {α₀ α₁ : ℝ}
      (UY U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T))
      (hrep : CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n k) α₀ α₁
        (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY))
        (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀) (restrictForm G.T (cube0 G.S G.n k) F))
      (hBl₀ : ∀ c, derivedDeviation G.T hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)
        (restrictSupport (derivedReblock G.T hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k))
          (SeqDom.ef (derivedReblock G.T hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)) ⁻¹'
            (cube0 G.S G.n k))
          (supportedConfigValue G.T (fineSet G.T (cube0 G.S G.n k)) (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀)))
        (restrictSupport (derivedReblock G.T hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k))
          (SeqDom.ef (derivedReblock G.T hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)) ⁻¹'
            (cube0 G.S G.n k))
          (pairConfig G.T (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY)))) c ∈ Gg.lieC),
      CubePairRep (Q.transport G.S' G.hL hmM hmcS) (G.n + 1) (by rw [G.hk]; exact G.hjk)
          (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) α₀ α₁
          (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT UY)
            (current (aC G.T') hG (G.cfgT UY)))
          (restrictSupport G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) (G.cfgT U₀))
          (restrictForm G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.τ.transportF1 G.X F)) ∧
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cube0 G.S G.n k) μ →
        derivedMinimiser G.S' hG (Q.P.recast G.hL) Q.mc (G.n + 1) (show G.n + 1 ≤ G.S'.k by rw [G.hk]; exact G.hjk) hmcS Q.m₁_le
            (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
            (supportedConfigValue G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
              (restrictSupport G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) (G.cfgT U₀)))
            (pairConfig G.T' (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT UY)
              (current (aC G.T') hG (G.cfgT UY)))) (G.τ.σ μ) (G.τ.map x) =
          derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)
            (supportedConfigValue G.T (fineSet G.T (cube0 G.S G.n k))
              (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀))
            (pairConfig G.T (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY))) μ x := by
  obtain ⟨c, C, r, hc, hC1, hr0, hDCM⟩ := derived_cube_map_S Gg hG hGc hconn h₀ hh
  refine ⟨c, C, r, hc, hC1, hr0, ?_⟩
  intro G hGh hmM hvd hdN hdN' h10 h10' Q hmcS hP hPC1 hPC2 hmcM hSz hMesh hϱ hTor hTor' k hd hkX hNj hNj' α₀ α₁
    UY U₀ F hrep hBl₀
  have hk : G.n + 1 ≤ G.S.k := G.hjk
  have hk' : G.n + 1 ≤ G.S'.k := by rw [G.hk]; exact hk
  -- `□₀` and `□'₀` are unions of cubes of `π_n`
  have hY : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (stepCube G.S G.n k) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S G.n k
    rw [e]
    exact isCubeUnion_scaleCube G.S (gridSide_pos G.S G.S.mM G.n) y hy
  have hU : IsCubeUnion G.T (piSide (S := G.T) G.S.mM G.n) (cube0 G.S G.n k) := isCubeUnion_tildeIter G.S hY 5
  have hY' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n)
      (stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)
    rw [e]
    exact isCubeUnion_scaleCube G.S' (gridSide_pos G.S' G.S'.mM G.n) y hy
  have hU' : IsCubeUnion G.T' (piSide (S := G.T') G.S.mM G.n) (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    obtain ⟨C₀, hC₀, e₀⟩ := isCubeUnion_tildeIter G.S' hY' 5
    have hs : gridSide G.S' (G.S'.L ^ G.S'.mM) G.n = piSide (S := G.T') G.S.mM G.n := gridSide_eq_piSideT' hmM G.n
    refine ⟨C₀, by rw [← hs]; exact hC₀, ?_⟩
    show cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) = cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) C₀
    rw [← hs]
    exact e₀
  obtain ⟨Cs, hCs, hCe⟩ := hU
  obtain ⟨Cs', hCs', hCe'⟩ := hU'
  obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs ⊆ G.X := by rw [← hCe]; exact hWX
  have hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs) := by
    rw [← hCe, ← hCe']; exact hWW.symm
  -- the data and their transports agree at the bonds of `□₀`
  have hbond : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) μ → G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (G.τ.σ μ) :=
    fun μ x hx => by rw [hZZ]; exact (supportBond_map_iff hZX (hZX hx.1) μ).2 hx
  have hUZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) μ →
      supportedConfigValue G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (restrictSupport G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (G.cfgT U₀)) (G.τ.σ μ)
        (G.τ.map x) =
      supportedConfigValue G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) (restrictSupport G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) U₀) μ x := by
    intro μ x hx
    rw [support_config_value_on _ _ _ (G.τ.σ μ) _ (hbond μ x hx), support_config_value_on _ _ _ μ _ hx,
      cfgT_map U₀ (hZX hx.1)]
  have hVZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) μ →
      pairConfig G.T' (restrictPair G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs') (G.cfgT UY) (current (aC G.T') hG (G.cfgT UY))) (G.τ.σ μ) (G.τ.map x) =
      pairConfig G.T (restrictPair G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs) UY (current (aC G.T) hG UY)) μ x := by
    intro μ x hx
    show supportedConfigValue G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (restrictSupport G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (G.cfgT UY)) (G.τ.σ μ)
        (G.τ.map x) = supportedConfigValue G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) (restrictSupport G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) UY) μ x
    rw [support_config_value_on _ _ _ (G.τ.σ μ) _ (hbond μ x hx), support_config_value_on _ _ _ μ _ hx,
      cfgT_map UY (hZX hx.1)]
  rw [hCe] at hBl₀
  have hD0 := hrep.derived_def
  rw [hCe] at hD0
  have hD : DerivedHypotheses G.T hG Q.P Q.mc (G.n + 1) hk Q.mc_le Q.m₁_le (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)
      (supportedConfigValue G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) (restrictSupport G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) U₀))
      (pairConfig G.T (restrictPair G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs) UY (current (aC G.T) hG UY))) := hD0
  have ha : G.S.mM ≤ G.T.mT := G.S.mM_le
  have ha' : G.S.mM ≤ G.T'.mT := by rw [← hmM]; exact G.S'.mM_le
  obtain ⟨hDH', hDM⟩ := hDCM G hGh Q.P hP hPC1 hPC2 (mc := Q.mc) (m := G.n + 1) Q.mc_le hmcS Q.m₁_le
    (a := G.S.mM) hmcM ha ha' hvd (by omega) le_rfl hk hk' hSz hMesh hϱ hTor hTor' hCs hCs' hZX hZZ
    (supportedConfigValue G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) (restrictSupport G.T (fineSet G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs)) U₀))
    (pairConfig G.T (restrictPair G.T (cubesOf G.T (piSide (S := G.T) G.S.mM G.n) Cs) UY (current (aC G.T) hG UY)))
    (supportedConfigValue G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (restrictSupport G.T' (fineSet G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs')) (G.cfgT U₀)))
    (pairConfig G.T' (restrictPair G.T' (cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) Cs') (G.cfgT UY) (current (aC G.T') hG (G.cfgT UY)))) hUZ hVZ hBl₀ hD
  -- the bounds of the derived minimisers on `□₀^{∼−2}` are carried
  obtain ⟨hZ, hZe⟩ := (G.S.L_odd.pow : Odd (G.S.L ^ (G.S.mM + G.n)))
  have hZo : 2 * hZ + 1 = G.S.L ^ (G.S.mM + G.n) := hZe.symm
  have hL5 : 5 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T := hSz.hL5
  have hL5' : 5 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T' := hSz.hL5'
  have hR : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T := by omega
  have hR' : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T' := by omega
  have hside : piSide (S := G.T) G.S.mM G.n = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hside' : piSide (S := G.T') G.S.mM G.n = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  have h3 : (3 : ℝ) ≤ ((2 * hZ + 1 : ℕ) : ℝ) := by
    have : 3 ≤ 2 * hZ + 1 := by
      rw [hZo]; exact le_trans G.S.three_le_L (Nat.le_self_pow (by omega) _)
    exact_mod_cast this
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have h5 : 5 * SequenceAverages.a0 G.T ≤ 2 * piSide (S := G.T) G.S.mM G.n := by
    rw [hside]
    have : (6 : ℝ) * SequenceAverages.a0 G.T ≤ 2 * (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := by
      have := mul_le_mul_of_nonneg_right h3 ha0.le
      linarith only [this]
    linarith only [this, ha0]
  have hp1 := hrep.derived_plaq
  have hc1 := hrep.derived_current
  rw [hCe] at hp1 hc1
  have hbt := G.bounds_transfer hG (a := G.S.mM) (b := G.n) hZo hSz.hab hSz.hab' hvd hCs hCs' hZX hZZ hR hR'
    _ _ hDM h5 hSz.hN hSz.hN' (aC G.T) (α₀ * (SequenceAverages.a0 G.S / sp G.S.L G.S.k (G.n + 1)) ^ 2) α₀
    (sp G.S.L G.S.k (G.n + 1) ^ 3) (fun μ ν x hμν hx => hp1 μ ν x hμν hx) (fun μ x hx => hc1 μ x hx)
  have ha0' : SequenceAverages.a0 G.S' = SequenceAverages.a0 G.S := a0_eq_real
  have hsp : sp G.S'.L G.S'.k (G.n + 1) = sp G.S.L G.S.k (G.n + 1) := by rw [G.hL, G.hk]
  -- the representative of `□'₀`
  rw [hCe, hCe']
  refine ⟨?_, hDM⟩
  have hgs : gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1 - 1) = piSide (S := G.T') G.S.mM G.n := by
    rw [gridSide_eq_piSide, hmM, Nat.add_sub_cancel]; rfl
  have hC2 : Cs ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := by
    rw [← hside]; exact hCs
  have hC2' : Cs' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') := by
    rw [← hside']; exact hCs'
  refine cubeRep_transported (Q' := Q.transport G.S' G.hL hmM hmcS) rfl hC2 hC2' (by rw [hside]) (by rw [hside'])
    hZX hZZ.symm hk hk' hNj hNj' UY U₀ F (G.cfgT UY) (G.cfgT U₀) (G.τ.transportF1 G.X F) ?_ ?_ ?_ ?_ hDH' ?_ ?_
  · intro x hx w hw
    have hx0 : G.T.ef x ∈ cube0 G.S G.n k := by rw [hCe]; exact hx
    have hR4 : (4 : ℤ) ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
      have : 4 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
        unfold cubeR; have := Nat.one_le_pow (G.n + 2) (2 * SequenceAverages.hS G.T + 1) (by omega); omega
      exact_mod_cast this
    have hxw := cube0_box k hd x hx0 w fun i => (hw i).trans hR4
    exact ⟨hxw, fun μ => cfgT_map UY hxw μ⟩
  · intro μ x hx; exact cfgT_map U₀ (hZX hx.1) μ
  · intro μ x hx; exact transportF1_apply_map (hZX hx.1) (hZX hx.1)
  · rw [hCe] at hrep; exact hrep
  · intro μ ν x hμν hx
    rw [ha0', hsp]
    rw [hgs] at hx
    exact hbt.1 μ ν x hμν hx
  · intro μ x hx
    rw [hsp]
    rw [hgs] at hx
    have h2 := hbt.2 μ x hx
    rw [← G.aC_eq] at h2
    exact h2

end WGrid
end GridMaps
end CoreLean
