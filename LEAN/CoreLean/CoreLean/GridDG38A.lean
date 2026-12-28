module

public import CoreLean.GridDG33
public import CoreLean.GridDG28
public import CoreLean.GridDG34
public import CoreLean.GridDG35
public import CoreLean.GridDG36
public import CoreLean.GridDG37

@[expose] public section

/-! # `lem:derived-grid-maps`, the condition (iv) for the grids of the step

BALABAN_CORE.tex, `lem:derived-grid-maps`, second statement, for the unions `Z` of cubes of `π_{m−1}` of the step, of
the side `L^{a+m−1}a₀` with `a = m_M` of the step, rather than those of the walk sequence (`GridDG38`, `a = m_w`). The
derived objects depend on the setting only through `L`, `k`, `m_𝕋` (`minimalSeq`, `derivedReblock`), so only the grid
of the unions changes: `DerivedBoundsA T a` is the condition (iv) with the cubes of the side `L^{a+m−1}a₀`, and
`DerivedBounds S = DerivedBoundsA S S.m_M` (`derivedBounds_iff_A`). The proof of `GridDG38` goes through with the
exponent `a`, the grid map carrying the lattices of the spacings `L^e a₀`, `e ≤ a + n`, by the hypothesis that its vector
is a multiple of `L^{a+n}` (`vdA`); for `a = m_M` of the step this follows from `def:grid-maps`, the vector being a
multiple of `Ma_{n+1} = L^{m_M+n+1}a₀`.
* `DerivedBoundsA`, `derivedBounds_iff_A`, `GridSizesA`, `vdA`, `WGrid.derivedBoundsA_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The condition (iv) of `def:pair-space` with the cubes of the side `L^{a+m−1}a₀`.** -/
def DerivedBoundsA [NeZero N] (S : SeqDom) {GG : GaugeGroup N} (hG : GG.LieInput) (a : ℕ) (P : DerivedConstants hG S.L)
    (mc : ℕ) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ : ℝ)
    (U V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
    IsCubeUnion S (gridSide S (S.L ^ a) (m - 1)) Z →
    DerivedHypotheses S hG P mc m hmk hmc hm Z U V ∧ DerivedHypotheses S hG P mc m hmk hmc hm Z U U ∧
    ∀ W : Config N (SequenceAverages.N0 S), (W = derivedMinimiser S hG P mc m hmk hmc hm Z U V ∨
        W = derivedMinimiser S hG P mc m hmk hmc hm Z U U) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ a) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq W μ ν x : Mat) - 1) ≤ sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ a) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG W μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀)

/-- `DerivedBounds S = DerivedBoundsA S S.m_M`. -/
theorem derivedBounds_iff_A [NeZero N] (S : SeqDom) {GG : GaugeGroup N} {hG : GG.LieInput}
    {P : DerivedConstants hG S.L} {mc : ℕ} {hmc : mc ≤ S.mT} {hm : P.m₁ ≤ mc} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ : ℝ} {U V : Config N (SequenceAverages.N0 S)} :
    DerivedBounds S P mc hmc hm j X α₀ U V ↔ DerivedBoundsA S hG S.mM P mc hmc hm j X α₀ U V := Iff.rfl

/-- The sizes of the two tori used at the order `m`, for the grid of the side `L^{a+m−1}a₀`: the tori are large against the cubes of `π_{m-1}`, of `π^{M_c}_m`,
and the radii of the averages. -/
structure GridSizesA (G : WGrid) (a mc m m₁ : ℕ) : Prop where
  hab : a + (m - 1) ≤ G.T.mT + G.T.k
  hab' : a + (m - 1) ≤ G.T'.mT + G.T'.k
  hL5 : 5 * G.S.L ^ (a + (m - 1)) < SequenceAverages.N0 G.T
  hL5' : 5 * G.S.L ^ (a + (m - 1)) < SequenceAverages.N0 G.T'
  hm0 : mc + m ≤ G.T.mT + G.T.k
  hm0' : mc + m ≤ G.T'.mT + G.T'.k
  hszD : 2 * (G.S.L ^ (mc + m) + 27 * G.S.L ^ (mc + m) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T
  hszD' : 2 * (G.S.L ^ (mc + m) + 27 * G.S.L ^ (mc + m) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T'
  hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T
  hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T'
  hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T
  hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T'
  hrad : ∀ i ≤ m, 2 * (radL (SequenceAverages.hS G.T) i 0 + 1) < SequenceAverages.N0 G.T ∧
    2 * (radL (SequenceAverages.hS G.T) i 0 + 1) < SequenceAverages.N0 G.T'
  hrad3 : ∀ i ≤ m, 2 * (radL (SequenceAverages.hS G.T) i 3 + 1) < SequenceAverages.N0 G.T ∧
    2 * (radL (SequenceAverages.hS G.T) i 3 + 1) < SequenceAverages.N0 G.T'
  hr : ∀ i < m, 2 * (radL (SequenceAverages.hS G.T) i (4 * SequenceAverages.hS G.T + 1) + 1) <
    SequenceAverages.N0 G.T ∧
    2 * (radL (SequenceAverages.hS G.T) i (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T'
  hN : 2 * 5 < SequenceAverages.N0 G.T
  hN' : 2 * 5 < SequenceAverages.N0 G.T'

namespace WGrid

/-- **The vector of the grid map is a multiple of `L^e`** for `e ≤ a + n` when it is a multiple of `L^{a+n}`. -/
lemma vdA {G : WGrid} {a e : ℕ} (hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (he : e ≤ a + G.n) : G.τ.isId = false → ∀ μ, ((G.S.L ^ e : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
  (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ he)).trans (hvdn h μ)

theorem derivedBoundsA_map [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (P : DerivedConstants hG G.T.L), P.Good →
      C * P.C_d * P.aV1' ≤ P.C_d' * min P.aV1 r → (G.T.L : ℝ) ^ 2 * (P.B₃ * (C * P.C_d * P.aV1')) ≤ c * P.C_d' →
    ∀ {mc j : ℕ} (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT) (hm₁ : P.m₁ ≤ mc) {a : ℕ} (_hmcM : mc + 1 ≤ a) (_ha : a ≤ G.T.mT) (_ha' : a ≤ G.T'.mT)
      (_hvdn : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (_hjn : j ≤ G.n + 1) (_hSz : ∀ m, 1 ≤ m → m ≤ j → GridSizesA G a mc m P.m₁)
      (_hMesh : G.S.L * P.R₂ * G.S.L ^ P.m₁ ≤ G.S.L ^ mc) (_hϱ : P.ϱ ≤ ((27 * G.S.L ^ mc : ℕ) : ℝ))
      (_hTor : 10 * G.S.L ^ mc < G.S.L ^ G.T.mT) (_hTor' : 10 * G.S.L ^ mc < G.S.L ^ G.T'.mT)
      {hX : ℕ} {CX : Set (Tor (ellT G.T.L G.T.mT))}
      (_hCX : CX ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
      (_hXX : G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX ⊆ G.X)
      {Xc' : Set (Tor (ellT G.T'.L G.T'.mT))}
      (_hXX' : G.T'.ef ⁻¹' Xc' =
        G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX))
      (α₀ : ℝ) (U V : Config N (SequenceAverages.N0 G.T)) (U' V' : Config N (SequenceAverages.N0 G.T'))
      (_hU : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        U' (G.τ.σ μ) (G.τ.map x) = U μ x)
      (_hV : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        V' (G.τ.σ μ) (G.τ.map x) = V μ x)
      (_hBl : ∀ m (hmk : m ≤ G.T.k) (Z : Set (Tor (ellT G.T.L G.T.mT))), 1 ≤ m → m ≤ j →
        Z ⊆ cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX →
        IsCubeUnion G.T (gridSide G.T (G.T.L ^ a) (m - 1)) Z →
        ∀ c, derivedDeviation G.T hG P mc m hmk hmc hm₁ Z
          (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ Z)
            (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ Z) ⁻¹' Z) U)
          (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ Z)
            (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ Z) ⁻¹' Z) V) c ∈ Gg.lieC),
      DerivedBoundsA G.T hG a P mc hmc hm₁ j (cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX)
          α₀ U V →
        DerivedBoundsA G.T' hG a (P.recast G.hL) mc hmc' hm₁ j Xc' α₀ U' V' := by
  obtain ⟨c, C, r, hc, hC1, hr0, hDGM⟩ := derived_grid_maps Gg hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC1, hr0, ?_⟩
  intro G hGh P hP hPC1 hPC2 mc j hmc hmc' hm₁ a hmcM ha ha' hvdn hjn hSz hMesh hϱ hTor hTor' hX CX hCX hXX Xc' hXX' α₀ U V U' V'
    hU hV hBl hDB m hm1 hmj hmk' Z' hZ'X hZ'c
  have hSzm := hSz m hm1 hmj
  have hmk : m ≤ G.T.k := by have e : G.T'.k = G.T.k := G.hk; omega
  have hmn : m ≤ G.n + 1 := hmj.trans hjn
  have hR₂5 : 5 ≤ P.R₂ := by have := hP.2.2.1; nlinarith
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  obtain ⟨hZ, hZe⟩ := G.S.L_odd.pow (n := a + (m - 1))
  have hZo : 2 * hZ + 1 = G.S.L ^ (a + (m - 1)) := hZe.symm
  have habM : a + (m - 1) ≤ a + G.n := by omega
  have hRZ : 2 * hZ < SequenceAverages.N0 G.T := by have := hSzm.hL5; omega
  have hRZ' : 2 * hZ < SequenceAverages.N0 G.T' := by have := hSzm.hL5'; omega
  obtain ⟨C', hC', rfl⟩ := hZ'c
  obtain ⟨C, hC, hZsub, hZX, hZZ⟩ := G.cubeUnion_pull (a := a) (b := m - 1) hZo hSzm.hab hSzm.hab' (vdA hvdn habM) hRZ hRZ'
    hCX hXX hXX' hC' hZ'X
  obtain ⟨hD1, hD2, hW⟩ := hDB m hm1 hmj hmk (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) hZsub ⟨C, hC, rfl⟩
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
  -- the bonds of `Z` are bonds of `X_c`, and their images bonds of `Z'`
  have hsubZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
      x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ :=
    fun μ x hx => ⟨hZsub hx.1, hZsub hx.2⟩
  have hbZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
      G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') (G.τ.σ μ) := fun μ x hx => by
    rw [hZZ]; exact G.bondsOf_map hZX hx
  -- one derived configuration
  have key : ∀ (V₀ : Config N (SequenceAverages.N0 G.T)) (V₀' : Config N (SequenceAverages.N0 G.T')),
      (∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX) μ →
        V₀' (G.τ.σ μ) (G.τ.map x) = V₀ μ x) →
      (∀ c, derivedDeviation G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)
        (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
          (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) ⁻¹'
            (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) U)
        (restrictSupport (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C))
          (SeqDom.ef (derivedReblock G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) ⁻¹'
            (cubesOf G.T (piSide (S := G.T) a (m - 1)) C)) V₀) c ∈ Gg.lieC) →
      DerivedHypotheses G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V₀ →
      DerivedHypotheses G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁
          (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V₀' ∧
        ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
          derivedMinimiser G.T' hG (P.recast G.hL) mc m hmk' hmc' hm₁
              (cubesOf G.T' (piSide (S := G.T') a (m - 1)) C') U' V₀' (G.τ.σ μ) (G.τ.map x) =
            derivedMinimiser G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V₀ μ x := by
    intro V₀ V₀' hV₀ hBl₀ hD
    have hUZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
        U' (G.τ.σ μ) (G.τ.map x) = U μ x := fun μ x hx => hU μ x (hsubZ μ x hx)
    have hVZ : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ →
        V₀' (G.τ.σ μ) (G.τ.map x) = V₀ μ x := fun μ x hx => hV₀ μ x (hsubZ μ x hx)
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
      (hrel U U' hUZ) (hrel V₀ V₀' hVZ) h0 hadm hCa hcs hmem hreg hBl₀ hsmall
    exact G.derived_transport_Z P hmk hmk' hmc hmc' _ _ hm₁ hZX hZZ.symm hΩ hΩX (by omega) hSzm.hsm hSzm.hsm'
      hSzm.hsz hSzm.hsz' hSzm.hrad hSzm.hrad3 hcol hcol' hRM hRM' U V₀ U' V₀' hUZ hVZ hDG.1 hDG.2
      ⟨ε₁, h0, hadm, hmem, hreg, hdef, hsmall⟩
  obtain ⟨hD1', hE1⟩ := key V V' hV (hBl m hmk _ hm1 hmj hZsub ⟨C, hC, rfl⟩) hD1
  obtain ⟨hD2', hE2⟩ := key U U' hU (fun c => by
    rw [derivedDeviation_self]; exact GaugeGroup.lie_subset_lieC Gg.zero_mem_lie) hD2
  -- the bounds
  have hR : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T := by have := hSzm.hL5; omega
  have hR' : 2 * ((2 * hZ + 1) * 2 + hZ) < SequenceAverages.N0 G.T' := by have := hSzm.hL5'; omega
  have h5 : 5 * SequenceAverages.a0 G.T ≤ 2 * piSide (S := G.T) a (m - 1) := by
    rw [piSide_eq_a0]
    have h3 : 3 ≤ G.T.L ^ (a + (m - 1)) :=
      le_trans G.T.three_le_L (Nat.le_self_pow (by omega) _)
    have h3' : (3 : ℝ) ≤ ((G.T.L ^ (a + (m - 1)) : ℕ) : ℝ) := by exact_mod_cast h3
    have := CoreLean.SequenceAverages.a0_pos G.T
    nlinarith
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hsp : sp G.T'.L G.T'.k = sp G.T.L G.T.k := by
    show sp G.S'.L G.S'.k = sp G.S.L G.S.k
    rw [G.hL, G.hk]
  have haC : aC G.T' = aC G.T := by unfold aC; rw [ha]
  refine ⟨hD1', hD2', fun W' hW' => ?_⟩
  rw [ha, hsp, haC]
  have htr := fun (W : Config N (SequenceAverages.N0 G.T)) (hEW : ∀ μ y,
      y ∈ bondsOf (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a (m - 1)) C) μ → W' (G.τ.σ μ) (G.τ.map y) = W μ y)
      (hWW : W = derivedMinimiser G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U V ∨
        W = derivedMinimiser G.T hG P mc m hmk hmc hm₁ (cubesOf G.T (piSide (S := G.T) a (m - 1)) C) U U) =>
    G.bounds_transfer hG (a := a) (b := m - 1) hZo hSzm.hab hSzm.hab' (vdA hvdn habM) hC hC' hZX hZZ hR hR' W W' hEW h5
      hSzm.hN hSzm.hN' (aC G.T) _ _ _ (hW W hWW).1 (hW W hWW).2
  rcases hW' with rfl | rfl
  · exact htr _ hE1 (Or.inl rfl)
  · exact htr _ hE2 (Or.inr rfl)

end WGrid

end GridMaps
end CoreLean
