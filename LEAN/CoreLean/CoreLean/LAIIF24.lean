module

public import CoreLean.LP4u
public import CoreLean.LAIIF18

@[expose] public section

/-! # The derived configuration on the torus of the walk sequence

The walk sequence `𝖶 = walkSeq S n M_w` of a sequence `S` has the torus, the lattice spacing, the scales and the
blocking of `S`; the minimal sequence of order `m` of a set `X` and its reblocking are the same for `𝖶` and for `S`, and
so are the data, the deviation and the hypotheses of `def:derived-minimiser` (`derivedHypotheses_walk`). The derived
configurations `U_{m,X}(𝐔; U)` of the two are defined each by a chosen chart, and the charts are those of one support
setting; by the uniqueness of `lem:layer-pair`(iv) (`derivedMinimiser_eq_chart`) the two agree on the bonds of `X`
(`derived_walk_eq`), in the range of the constants of `def:derived-minimiser` of `derived_grid_maps`.

For a grid map, `derived_cube_map` relates the derived configurations of the walk sequences of the two settings;
with `derived_walk_eq` in each setting it relates those of the sequences `S` and `S'` (`derived_cube_map_S`), the
deviation of the second setting being the carried deviation (`devRow_push'`) with values in `𝔤^c`. The constants are
the minimum and the maximum of those of the two lemmata, whose ranges are monotone (`pc_mono`).
* `pc_mono`, `derivedHypotheses_walk`, `derived_walk_eq`, `WGrid.derived_cube_map_S`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational WalkLocal
  RetainedUnit SequenceOperators PairConcrete LatticePaths Blocks RetainedGauge MultiscaleAverages BlockPaths
  RetainedAxialRepresentative

variable {N : ℕ}

/-- The ranges of the constants are monotone: a larger `C` and smaller `c`, `r` give the stronger conditions. -/
lemma pc_mono {Cd Cd' a1 a1' B L c c' C C' r r' : ℝ} (hCd : 0 ≤ Cd) (hCd' : 0 ≤ Cd') (ha : 0 ≤ a1') (hB : 0 ≤ B)
    (hC : C ≤ C') (hr : r' ≤ r) (hc : c' ≤ c) (h1 : C' * Cd * a1' ≤ Cd' * min a1 r')
    (h2 : L ^ 2 * (B * (C' * Cd * a1')) ≤ c' * Cd') :
    C * Cd * a1' ≤ Cd' * min a1 r ∧ L ^ 2 * (B * (C * Cd * a1')) ≤ c * Cd' := by
  have e1 : C * Cd * a1' ≤ C' * Cd * a1' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hCd) ha
  have e2 : Cd' * min a1 r' ≤ Cd' * min a1 r := mul_le_mul_of_nonneg_left (min_le_min_left a1 hr) hCd'
  have e3 : L ^ 2 * (B * (C * Cd * a1')) ≤ L ^ 2 * (B * (C' * Cd * a1')) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hB) (sq_nonneg L)
  have e4 : c' * Cd' ≤ c * Cd' := mul_le_mul_of_nonneg_right hc hCd'
  exact ⟨e1.trans (h1.trans e2), e3.trans (h2.trans e4)⟩

/-- The hypotheses of `def:derived-minimiser` on the walk sequence are those on the sequence. -/
theorem derivedHypotheses_walk [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (P : DerivedConstants hG S.L) {mc m : ℕ}
    (hm : m ≤ S.k) (hmc : mc ≤ S.mT) (hm₁ : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S))
    (hD : DerivedHypotheses (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X U V) :
    DerivedHypotheses S hG P mc m hm hmc hm₁ X U V := hD

/-- **The derived configuration of the walk sequence is that of the sequence** (see the module documentation). -/
theorem derived_walk_eq [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw),
      hS S = h → ∀ (P : DerivedConstants hG S.L), P.Good →
      C * P.C_d * P.aV1' ≤ P.C_d' * min P.aV1 r → (S.L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * P.aV1')) ≤ c * P.C_d' →
    ∀ {mc m : ℕ} (hm : m ≤ S.k) (hmc : mc ≤ S.mT) (hm₁ : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
      (hMesh : S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc) (hTor : 10 * S.L ^ mc < S.L ^ S.mT)
      (hWide : RetainedSupportWideCollar (minimalSeq (walkSeq S n mw hmw hC) P.m₁ mc X m hm hmc) P.m₁ P.R₂ X)
      (U V : Config N (SequenceAverages.N0 S))
      (hBl : ∀ c, derivedDeviation (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X
        (restrictSupport (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
          (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X) U)
        (restrictSupport (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
          (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X) V) c ∈ Gg.lieC)
      (hD : DerivedHypotheses (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X U V),
      ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
        derivedMinimiser (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X U V μ x =
          derivedMinimiser S hG P mc m hm hmc hm₁ X U V μ x := by
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart Gg hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular Gg hGc (2 * h + 1)
  have hComplex := AverageHolo.carrier_le_complexified Gg hGc hconn
  refine ⟨cax, CMD, rMD, hcax, by linarith only [hCMD], hrMD, ?_⟩
  intro S n mw hmw hC hSh P hP hPC1 hPC2 mc m hm hmc hm₁ X hMesh hTor hWide U V hBl hD μ x hx
  have hR₂5 : 5 ≤ P.R₂ := (by norm_num : 5 ≤ 6).trans ((Nat.le_add_left 6 _).trans hP.2.2.1)
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith only [this]
  obtain ⟨hcol, hRM, hRT, hTorA, hWideA⟩ :=
    reblock_facts (minimalSeq (walkSeq S n mw hmw hC) P.m₁ mc X m hm hmc) hm₁ hMesh le_rfl hTor hWide hR₂5
  obtain ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩ := hD
  obtain ⟨hCa, hcs⟩ := range_of_admissible (L := (S.L : ℝ)) P.one_le_C_d P.C_d'_pos
    (by linarith only [hCMD]) hadm hB₃0 hPC1 hPC2
  have hCd := P.one_le_C_d
  have hCdε : ε₁ ≤ P.C_d * ε₁ := le_mul_of_one_le_left h0 hCd
  have hCdε0 : 0 ≤ P.C_d * ε₁ := h0.trans hCdε
  have hCCd : P.C_d * ε₁ ≤ CMD * (P.C_d * ε₁) := le_mul_of_one_le_left hCdε0 (by linarith only [hCMD])
  have hCMDa : CMD * (P.C_d * ε₁) ≤ P.aV1 := hCa.trans (min_le_left _ _)
  have hεr : P.C_d * ε₁ ≤ rMD := hCCd.trans (hCa.trans (min_le_right _ _))
  have hAh : hS (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) = h := hSh
  have hAL2 : (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X).L = 2 * h + 1 := by
    rw [← hAh]; exact SequenceAverages.L_eq (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
  have hdataC : SupportedRegularData (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
      (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X)
      (derivedData (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X (restrictSupport (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X) U)) (P.C_d * ε₁) :=
    fun j μ ν y hp hc => (hreg j μ ν y hp hc).trans hCdε
  have hOrbC := hP.2.2.2.2.2.2 (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) rfl rfl hRT hTorA X hWide
  by_cases hN : Nonempty (DerivedChart S hG P mc m hm hmc hm₁ X
      (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) U)
      (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) V))
  · -- both are the moved configuration of the chosen chart of `S`
    have eS : derivedMinimiser S hG P mc m hm hmc hm₁ X U V = (Classical.choice hN).config := by
      show derivedMinimiserOn S hG P mc m hm hmc hm₁ X _ _ = _
      simp only [derivedMinimiserOn, hN, ↓reduceDIte]
    rw [eS, DerivedChart.config_eq]
    have hdw := (Classical.choice hN).toSupport.small
    have hρ0 : 0 < min (P.C_d * (Classical.choice hN).toSupport.ε₁) (P.C_d * ε₁) :=
      lt_min ((norm_nonneg _).trans_lt hdw) ((norm_nonneg _).trans_lt hsmall)
    exact derivedMinimiser_eq_chart hGc hComplex (walkSeq S n mw hmw hC) P mc m hm hmc hm₁ X U V hcol hRM
      (cax := cax) (fun W α hα hαc hW => hAxC (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) hAh hRM _ hcol W α hα hαc hW)
      (Classical.choice hN).toSupport hρ0 (min_le_left _ _)
      (fun B hB hBr => ⟨P.B₃ * (CMD * (P.C_d * ε₁)), by positivity, hcs,
        hOrbC _ (CMD * (P.C_d * ε₁)) (by positivity) hCMDa
          (hMD (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) hAL2 hRM X hWideA _ (P.C_d * ε₁) hCdε0 hεr hdataC hmem B
            (hB.le.trans (min_le_right _ _)) hBr).1
          (hMD (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) hAL2 hRM X hWideA _ (P.C_d * ε₁) hCdε0 hεr hdataC hmem B
            (hB.le.trans (min_le_right _ _)) hBr).2⟩)
      (lt_min hdw hsmall) hBl μ x hx
  · -- there is no chart for either, and both are trivial
    have hN' : ¬ Nonempty (DerivedChart (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X
        (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
          (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) U)
        (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
          (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) V)) :=
      fun ⟨d⟩ => hN ⟨SupportChart.toDerived (S := S) d.toSupport⟩
    show derivedMinimiserOn (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X _ _ μ x =
      derivedMinimiserOn S hG P mc m hm hmc hm₁ X _ _ μ x
    unfold derivedMinimiserOn
    split_ifs
    all_goals first
      | rfl
      | (exfalso; exact hN' ‹_›)
      | (exfalso; exact hN ‹_›)

namespace WGrid

/-- **`derived_cube_map` in the sequences of the two settings** (see the module documentation). -/
theorem derived_cube_map_S [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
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
      DerivedHypotheses G.S' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V' ∧
        ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) μ →
          derivedMinimiser G.S' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V' (G.τ.σ μ) (G.τ.map x) =
            derivedMinimiser G.S hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V μ x := by
  obtain ⟨c₁, C₁, r₁, hc₁, hC₁, hr₁, hDCM⟩ := derived_cube_map Gg hG hGc hconn h hh
  obtain ⟨c₂, C₂, r₂, hc₂, hC₂, hr₂, hWE⟩ := derived_walk_eq Gg hG hGc hconn h hh
  refine ⟨min c₁ c₂, max C₁ C₂, min r₁ r₂, lt_min hc₁ hc₂, hC₁.trans (le_max_left _ _), lt_min hr₁ hr₂, ?_⟩
  intro G hGh P hP hPC1 hPC2 mc m hmc hmc' hm₁ a hmcM ha ha' hvdn hm1 hmn hmk hmk' hSzm hMesh hϱ hTor hTor' C C' hC hC'
    hZX hZZ U V U' V' hUZ hVZ hBl₀ hD
  have hCd0 : 0 ≤ P.C_d := zero_le_one.trans P.one_le_C_d
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith only [this]
  obtain ⟨hPC1₁, hPC2₁⟩ := pc_mono hCd0 P.C_d'_pos.le P.aV1'_pos.le hB₃0 (le_max_left C₁ C₂) (min_le_left r₁ r₂)
    (min_le_left c₁ c₂) hPC1 hPC2
  obtain ⟨hPC1₂, hPC2₂⟩ := pc_mono hCd0 P.C_d'_pos.le P.aV1'_pos.le hB₃0 (le_max_right C₁ C₂) (min_le_right r₁ r₂)
    (min_le_right c₁ c₂) hPC1 hPC2
  obtain ⟨hDH', hDM⟩ := hDCM G hGh P hP hPC1₁ hPC2₁ hmc hmc' hm₁ hmcM ha ha' hvdn hm1 hmn hmk hmk' hSzm hMesh hϱ
    hTor hTor' hC hC' hZX hZZ U V U' V' hUZ hVZ hBl₀ hD
  have hDS' := derivedHypotheses_walk G.S' G.n G.mw G.hmw' G.hC' (P.recast G.hL) hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V' hDH'
  refine ⟨hDS', ?_⟩
  -- the geometry of the minimal sequences
  obtain ⟨hZ, hZe⟩ := G.S.L_odd.pow (n := a + (m - 1))
  have hZo : 2 * hZ + 1 = G.S.L ^ (a + (m - 1)) := hZe.symm
  obtain ⟨hΩ, hΩX, hWide, hWide'⟩ := G.minimal_geometry (m₁ := P.m₁) (R₂ := P.R₂) (ha_le := ha) (ha_le' := ha')
    (hvd := vdA hvdn (by omega : mc + m ≤ a + G.n)) hmk hmk' hmc hmc' hm1 hmn hmcM hZo
    hSzm.hm0 hSzm.hm0' hSzm.hszD hSzm.hszD' hMesh hC hC' hZX hZZ
  have hMesh' : G.S'.L * P.R₂ * G.S'.L ^ P.m₁ ≤ G.S'.L ^ mc := by rw [G.hL]; exact hMesh
  have hTor'' : 10 * G.S'.L ^ mc < G.S'.L ^ G.S'.mT := by rw [G.hL]; exact hTor'
  have hbZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) μ → G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.τ.σ μ) :=
    fun μ x hx => by rw [hZZ]; exact G.bondsOf_map hZX hx
  have hrel : ∀ (F : Config N (SequenceAverages.N0 G.T)) (F' : Config N (SequenceAverages.N0 G.T')),
      (∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) μ → F' (G.τ.σ μ) (G.τ.map x) = F μ x) →
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C'))
          (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C'))
            (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) F') (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
          (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) F) μ x := by
    intro F F' hF μ x hx
    exact (support_config_value_on _ _ F' (G.τ.σ μ) _ (hbZ μ x hx)).trans
      ((hF μ x hx).trans (support_config_value_on _ _ F μ x hx).symm)
  -- the deviation of the second setting is the carried deviation, with values in `𝔤^c`
  have hBl'T : ∀ c, derivedDeviation G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')
      (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C'))
        (SeqDom.ef (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) U')
      (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C'))
        (SeqDom.ef (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) V') c ∈ Gg.lieC := by
    intro c
    have e2 := G.devRow_push' hmk hmk' hmc hmc' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') hZX hΩ hΩX (by omega) hSzm.hsm hSzm.hsm' hSzm.hrad
      (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) U)
      (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) V) hZZ.symm
      (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) U')
      (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) V')
      (hrel U U' hUZ) (hrel V V' hVZ)
    have e1 : supportDeviation hG (minimalSeq G.T' P.m₁ mc (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') m hmk' hmc') (P.recast G.hL) hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) U') (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) V') =
        devRow (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) U') (restrictSupport (derivedReblock G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁ (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) (G.T'.ef ⁻¹' (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C')) V') := supportDeviation_eq _ _
    refine (congrArg (· ∈ Gg.lieC) (congrFun (e1.trans e2) c)).mpr ?_
    refine G.rowMap_mem hmk hmk' hmc hmc' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') hZX hΩ hΩX (by omega) hSzm.hsm hSzm.hsm' _
      (fun Y => Y ∈ Gg.lieC) (Gg.lie_subset_lieC Gg.zero_mem_lie) (fun c₀ => ?_) c
    have h0 := hBl₀ c₀
    have e0 := supportDeviation_eq (hG := hG) (Q := minimalSeq G.T P.m₁ mc (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) m hmk hmc) (P := P) (hm := hm₁)
      (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) U)
      (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) (G.T.ef ⁻¹' (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) V)
    exact (congrArg (· ∈ Gg.lieC) (congrFun e0 c₀)).mp h0
  -- the derived configurations of the walk sequences are those of the sequences
  have hW1 := hWE G.S G.n G.mw G.hmw G.hC hGh P hP hPC1₂ hPC2₂ hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) hMesh hTor hWide U V hBl₀ hD
  have hGh' : hS G.S' = h := by rw [← hGh]; exact G.hS_eq
  have hPC2₂' : (G.S'.L : ℝ) ^ 2 * (P.B₃ * (C₂ * P.C_d * P.aV1')) ≤ c₂ * P.C_d' := by
    rw [show (G.S'.L : ℝ) = (G.T.L : ℝ) by exact_mod_cast G.hL]; exact hPC2₂
  have hW2 := hWE G.S' G.n G.mw G.hmw' G.hC' hGh' (P.recast G.hL) (P.recast_good G.hL hP) hPC1₂ hPC2₂' hmk' hmc' hm₁
    (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') hMesh' hTor'' hWide' U' V' hBl'T hDH'
  intro μ x hx
  exact ((hW2 (G.τ.σ μ) (G.τ.map x) (hbZ μ x hx)).symm.trans (hDM μ x hx)).trans (hW1 μ x hx)

end WGrid

end GridMaps
end CoreLean
