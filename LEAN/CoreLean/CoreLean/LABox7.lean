module

public import CoreLean.BoxFunction5
public import CoreLean.BoxFunction6
public import CoreLean.LABox6

@[expose] public section

/-! # The numbers `𝖼^Z` of corresponding boxes, with the sizes and the differentiabilities discharged

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind: `boxInt_map`
with its hypotheses on the sizes and the differentiabilities proved, for a term `(j, X, z)` treated by its box
(`boxInt_map_full_triple`) and for an action term `(j, z)` (`boxInt_map_full_pair`). The constants `a`, `c₂₀`, `c₀`, `K₀`
are chosen before the sequences, the settings, and the forms.
* The box data: `boxB_line_sizes` (`lem:box-data`(i), (ii)) in each setting, with the bounds `a_j‖𝐀‖ ⩽ α`, `a_j‖𝔥‖ ⩽ γ` on
  the bonds of `Z`, `α + γ ⩽ c₀`; the bounds of the forms of the second setting on the bonds of `Z'` are those of the
  first at the corresponding bonds (the forms are carried, `supportBond_map_iff`, and `L`, `k` agree).
* The box functions: `lem:box-function`(i) (`box_function_term`, `box_function_action`) in each setting, holomorphic on
  the polydisc of the radius `2c₂₀min{α₀, α₁}`; the second setting is that of the same constants
  (`PairSetting.transport`: the numbers, the layer data, and `M_c` are those of `Q`).
* The correspondence of the box functions: `boxFn_triple_rowMap`, `boxFn_pair_rowMap` with `r = C_dε_cube`.
* The chart bounds `K₀(α + γ) < 2c₂₀min{α₀, α₁}` and `K₀(α + γ) < C_dε_cube` place `projL B^Z(t𝐀')` in both
  (`boxInt_map_sized`).
The remaining hypotheses are: the forms carried at the bonds of `Z` and with values in `𝔤^c`, their bounds, the
geometry of the boxes (the hypotheses of `zoneH_map`, `IsCubeUnion` and the depths of `lem:box-function` in each setting,
the fine sites of `X` with their boxes in `X̂`, the cube of the action term deep in `X̂`), the regular families of the
two settings with the correspondence `hE` of their terms at the pairs on `X`, and the chart bounds.
* `boxInt_map_full_triple`, `boxInt_map_full_pair`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- **The numbers `𝖼^Z` of corresponding boxes agree, for a term `(j, X, z)` treated by its box** (see the module documentation). -/
theorem boxInt_map_full_triple (hGc : IsClosed Gg.mats) (hconn : IsConnected (Gg.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₂₀ c₀ K₀ : ℝ, 0 < a ∧ 0 < c₂₀ ∧ 0 < c₀ ∧ 0 ≤ K₀ ∧
    ∀ (G : WGrid) [G.DirFixed] {j : ℕ}
    (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (Z') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hm₁n : Q.P.m₁ ≤ G.T.mM + G.n)
    (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj
        Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hΩDX : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q Z j hj) =
      G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (hΩW : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.T.ef ⁻¹' Z)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q Z j hj → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ i ≤ j, 2 * (Blocks.half G.T.L i : ℤ) + (radW (SequenceAverages.hS G.T) i : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ i ≤ j, (radL (SequenceAverages.hS G.T) i 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ i ≤ j, (G.S.L : ℤ) ^ (i - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ i : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le))
        G.T.mT G.T.k i : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (Z') j hj' hmcS))
        G.T'.mT G.T'.k i : ℤ))
    -- the setting
    (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {nd : ℕ} (hnk : nd ≤ G.S.k) (hnk' : nd ≤ G.S'.k) (hj1 : 1 ≤ j) (hjn : j ≤ nd)
    (hZ : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (j - 1)) Z)
    (hZ' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) Z')
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    -- the terms
    {E₀ κ : ℝ} (T : RegularTerms (S := G.S) Q j α₀ α₁ E₀ κ)
    (T' : RegularTerms (S := G.S') (Q.transport G.S' G.hL hSmM hmcS) j α₀ α₁ E₀ κ)
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S') (hET : E j = T.E) (hET' : E' j = T'.E)
    {X : Set (Tor (ellT G.S.L G.S.mT))} {X' : Set (Tor (ellT G.S'.L G.S'.mT))}
    (hXl : IsLocDomain G.S j X) (hXl' : IsLocDomain G.S' j X')
    (hfar : ∀ p ∈ X, ∀ w ∉ Z, gridSide G.S (G.S.L ^ G.S.mM) nd / 2 ≤ dist p w)
    (hfar' : ∀ p ∈ X', ∀ w ∉ Z', gridSide G.S' (G.S'.L ^ G.S'.mM) nd / 2 ≤ dist p w)
    (z : Tor (ellT G.S.L G.S.mT)) (z' : Tor (ellT G.S'.L G.S'.mT)) (hz : z ∈ G.S.TL j ∩ X)
    (hz' : z' ∈ G.S'.TL j ∩ X')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (hE : ∀ p : PairOn (N := N) G.T X, E' j X' (pairPush hXX hXX' p) z' = E j X p z)
    (hX4 : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X)
    -- the forms and their bounds
    (h A δA : Form1 N (SequenceAverages.N0 G.S)) (h' A' δA' : Form1 N (SequenceAverages.N0 G.S'))
    (hhA : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      h' μ (G.τ.map x) = h μ x ∧ A' μ (G.τ.map x) = A μ x ∧ δA' μ (G.τ.map x) = δA μ x)
    (hAl : ∀ μ x, A μ x ∈ Gg.lieC) (hhl : ∀ μ x, h μ x ∈ Gg.lieC)
    (hAl' : ∀ μ x, A' μ x ∈ Gg.lieC) (hhl' : ∀ μ x, h' μ x ∈ Gg.lieC)
    {α γ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hαγ : α + γ ≤ c₀)
    (hAb : ∀ μ x, x ∈ bondsOf (fineSet G.S Z) μ → sp G.S.L G.S.k j * ‖A μ x‖ ≤ α)
    (hhb : ∀ μ x, x ∈ bondsOf (fineSet G.S Z) μ → sp G.S.L G.S.k j * ‖h μ x‖ ≤ γ)
    -- the chart bounds
    (hρ2 : K₀ * (α + γ) < 2 * c₂₀ * min α₀ α₁) (hρr : K₀ * (α + γ) < Q.P.C_d * cubeEps G.S Q),
    boxInt (Q.transport G.S' G.hL hSmM hmcS) Z' hj' (boxFn E' (.triple j X' z') hj' c') h' A' δA' =
      boxInt Q Z hj (boxFn E (.triple j X z) hj c) h A δA := by
  obtain ⟨a, c₂₀, C₂₀, c', rB, ha, hc₂₀, -, -, -, hBF⟩ := box_function_term Gg hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_line_sizes Gg hG hGc R₀ P₀ hP₀
  refine ⟨a, c₂₀, c₀, K₀, ha, hc₂₀, hc₀, hK₀, ?_⟩
  intro G _ j Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN'
    hRR hRrad hRb hRs hRs' hNbig hNbig' hSL hSame hϱ hM hβd nd hnk hnk' hj1 hjn hZ hZ' α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ
    T T' E E' hET hET' X X' hXl hXl' hfar hfar' z z' hz hz' hXX hXX' hE hX4 h A δA h' A' δA' hhA hAl hhl hAl' hhl' α
    γ hγ hα hαγ hAb hhb hρ2 hρr
  -- the second setting
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hM' : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [G.hL, hSmM]; exact hM
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  -- the bounds of the forms of the second setting, carried from those of the first
  have hpre : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → ∃ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ ∧ G.τ.map x = x' :=
    fun μ x' hx' => by
      have hx'' : x' ∈ bondsOf (G.τ.map '' (G.T.ef ⁻¹' Z)) μ := by rw [hWW]; exact hx'
      obtain ⟨x, hxZ, rfl⟩ := hx''.1
      exact ⟨x, (supportBond_map_iff (G := G) hW (hW hxZ) μ).1 (by rw [G.σ_fix μ]; exact hx''), rfl⟩
  have hAb' : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → sp G.S'.L G.S'.k j * ‖A' μ x'‖ ≤ α := fun μ x' hx' => by
    obtain ⟨x, hx, rfl⟩ := hpre μ x' hx'
    rw [hsp, (hhA μ x hx).2.1]
    exact hAb μ x hx
  have hhb' : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → sp G.S'.L G.S'.k j * ‖h' μ x'‖ ≤ γ := fun μ x' hx' => by
    obtain ⟨x, hx, rfl⟩ := hpre μ x' hx'
    rw [hsp, (hhA μ x hx).1]
    exact hhb μ x hx
  -- the box data along the segments
  have hB1 := hBS G.S Q hSL hSame hϱ hM hj1 hj hZ h A hAl hhl hγ hα hαγ hAb hhb
  have hB2 := hBS G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hj1 hj' hZ' h' A' hAl' hhl' hγ hα hαγ hAb'
    hhb'
  -- the box functions
  have hFd : ∀ y, ‖y‖ ≤ K₀ * (α + γ) → DifferentiableAt ℂ (boxFn E (.triple j X z) hj c) y := fun y hy => by
    show DifferentiableAt ℂ (nearTerm c (E j) X z) y
    rw [hET]
    exact ((hBF G.S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ hα₀a hα₁a T z hz).1 y (lt_of_le_of_lt hy hρ2)).1.differentiableAt
  have hFd' : ∀ y, ‖y‖ ≤ K₀ * (α + γ) → DifferentiableAt ℂ (boxFn E' (.triple j X' z') hj' c') y := fun y hy => by
    show DifferentiableAt ℂ (nearTerm c' (E' j) X' z') y
    rw [hET']
    exact ((hBF G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hβd hnk' hj1 hjn hZ' c' hXl' hfar' hα₀ hα₁ hα₀a
        hα₁a T' z' hz').1 y (lt_of_le_of_lt hy hρ2)).1.differentiableAt
  exact G.boxInt_map_sized Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad _ _ (Q.P.C_d * cubeEps G.S Q)
    (fun y hy hyz => G.boxFn_triple_rowMap hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' E E' hXX hXX' z z' hE hX4 y hy hyz)
    h A δA h' A' δA' hhA (K₀ * (α + γ)) hρr hB1 hB2 hFd hFd'


/-- **The numbers `𝖼^Z` of corresponding boxes agree, for an action term `(j, z)`** (see the module documentation). -/
theorem boxInt_map_full_pair (hGc : IsClosed Gg.mats) (hconn : IsConnected (Gg.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₂₀ c₀ K₀ : ℝ, 0 < a ∧ 0 < c₂₀ ∧ 0 < c₀ ∧ 0 ≤ K₀ ∧
    ∀ (G : WGrid) [G.DirFixed] {j : ℕ}
    (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT)
    (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    -- the supports and their minimal sequences
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc (Z') i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc (Z) i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hm₁n : Q.P.m₁ ≤ G.T.mM + G.n)
    (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj
        Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T')
    -- the inner domains
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hΩDX : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.X)
    (hΩDD : G.τ.map '' (G.T.ef ⁻¹' zoneΩ G.S Q Z j hj) =
      G.T'.ef ⁻¹' zoneΩ G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
    (hΩW : G.T.ef ⁻¹' zoneΩ G.S Q Z j hj ⊆ G.T.ef ⁻¹' Z)
    -- the depth of the inner domain and the sizes
    (R : ℕ) (hR1 : 1 ≤ R)
    (hbox : ∀ y, G.T.ef y ∈ zoneΩ G.S Q Z j hj → ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ G.X)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hRR : ∀ i ≤ j, 2 * (Blocks.half G.T.L i : ℤ) + (radW (SequenceAverages.hS G.T) i : ℤ) + 1 ≤ (R : ℤ))
    (hRrad : ∀ i ≤ j, (radL (SequenceAverages.hS G.T) i 0 : ℤ) ≤ (R : ℤ))
    (hRb : ∀ i ≤ j, (G.S.L : ℤ) ^ (i - 1) *
      (((4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 : ℕ) : ℤ)
        + 1) + ((G.S.L ^ i : ℕ) : ℤ) ≤ (R : ℤ))
    (hRs : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T)
    (hRs' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le),
      2 * (G.S.L ^ (d.1.1 - 1) *
        (4 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 1 + 1)) <
        SequenceAverages.N0 G.T')
    (hNbig : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le))
        G.T.mT G.T.k i : ℤ))
    (hNbig' : ∀ d : LBond (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le), ∀ i < d.1.1,
      2 * ((7 * SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc (Z) j hj Q.mc_le) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (minimalSeq G.T' Q.P.m₁ Q.mc (Z') j hj' hmcS))
        G.T'.mT G.T'.k i : ℤ))
    -- the setting
    (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {nd : ℕ} (hnk : nd ≤ G.S.k) (hnk' : nd ≤ G.S'.k) (hj1 : 1 ≤ j) (hjn : j ≤ nd)
    (hZ : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (j - 1)) Z)
    (hZ' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (j - 1)) Z')
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    -- the terms
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (z : Site (SequenceAverages.N0 G.T))
    (hfar : ∀ p ∈ actSet G.S j z, ∀ w ∉ Z, gridSide G.S (G.S.L ^ G.S.mM) nd / 2 ≤ dist p w)
    (hfar' : ∀ p ∈ actSet G.S' j (G.τ.map z), ∀ w ∉ Z', gridSide G.S' (G.S'.L ^ G.S'.mM) nd / 2 ≤ dist p w)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X)
    (hcs : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hcs' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ))
    (hX3 : ∀ x ∈ DirectAction.cubeX G.T.L j z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X)
    -- the forms and their bounds
    (h A δA : Form1 N (SequenceAverages.N0 G.S)) (h' A' δA' : Form1 N (SequenceAverages.N0 G.S'))
    (hhA : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      h' μ (G.τ.map x) = h μ x ∧ A' μ (G.τ.map x) = A μ x ∧ δA' μ (G.τ.map x) = δA μ x)
    (hAl : ∀ μ x, A μ x ∈ Gg.lieC) (hhl : ∀ μ x, h μ x ∈ Gg.lieC)
    (hAl' : ∀ μ x, A' μ x ∈ Gg.lieC) (hhl' : ∀ μ x, h' μ x ∈ Gg.lieC)
    {α γ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < α) (hαγ : α + γ ≤ c₀)
    (hAb : ∀ μ x, x ∈ bondsOf (fineSet G.S Z) μ → sp G.S.L G.S.k j * ‖A μ x‖ ≤ α)
    (hhb : ∀ μ x, x ∈ bondsOf (fineSet G.S Z) μ → sp G.S.L G.S.k j * ‖h μ x‖ ≤ γ)
    -- the chart bounds
    (hρ2 : K₀ * (α + γ) < 2 * c₂₀ * min α₀ α₁) (hρr : K₀ * (α + γ) < Q.P.C_d * cubeEps G.S Q),
    boxInt (Q.transport G.S' G.hL hSmM hmcS) Z' hj' (boxFn E' (.pair j (G.τ.map z)) hj' c') h' A' δA' =
      boxInt Q Z hj (boxFn E (.pair j z) hj c) h A δA := by
  obtain ⟨a, c₁₅, c₂₀, C₂₀, rB, ha, -, hc₂₀, -, -, hBF⟩ := box_function_action Gg hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, K₀, hc₀, hK₀, hBS⟩ := boxB_line_sizes Gg hG hGc R₀ P₀ hP₀
  refine ⟨a, c₂₀, c₀, K₀, ha, hc₂₀, hc₀, hK₀, ?_⟩
  intro G _ j Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN'
    hRR hRrad hRb hRs hRs' hNbig hNbig' hSL hSame hϱ hM hβd nd hnk hnk' hj1 hjn hZ hZ' α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E'
    z hfar hfar' hdeep hcs hcs' hX3 h A δA h' A' δA' hhA hAl hhl hAl' hhl' α γ hγ hα hαγ hAb hhb hρ2 hρr
  -- the second setting
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hM' : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [G.hL, hSmM]; exact hM
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  -- the bounds of the forms of the second setting, carried from those of the first
  have hpre : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → ∃ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ ∧ G.τ.map x = x' :=
    fun μ x' hx' => by
      have hx'' : x' ∈ bondsOf (G.τ.map '' (G.T.ef ⁻¹' Z)) μ := by rw [hWW]; exact hx'
      obtain ⟨x, hxZ, rfl⟩ := hx''.1
      exact ⟨x, (supportBond_map_iff (G := G) hW (hW hxZ) μ).1 (by rw [G.σ_fix μ]; exact hx''), rfl⟩
  have hAb' : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → sp G.S'.L G.S'.k j * ‖A' μ x'‖ ≤ α := fun μ x' hx' => by
    obtain ⟨x, hx, rfl⟩ := hpre μ x' hx'
    rw [hsp, (hhA μ x hx).2.1]
    exact hAb μ x hx
  have hhb' : ∀ μ x', x' ∈ bondsOf (fineSet G.S' Z') μ → sp G.S'.L G.S'.k j * ‖h' μ x'‖ ≤ γ := fun μ x' hx' => by
    obtain ⟨x, hx, rfl⟩ := hpre μ x' hx'
    rw [hsp, (hhA μ x hx).1]
    exact hhb μ x hx
  -- the box data along the segments
  have hB1 := hBS G.S Q hSL hSame hϱ hM hj1 hj hZ h A hAl hhl hγ hα hαγ hAb hhb
  have hB2 := hBS G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hj1 hj' hZ' h' A' hAl' hhl' hγ hα hαγ hAb'
    hhb'
  -- the box functions
  have hFd : ∀ y, ‖y‖ ≤ K₀ * (α + γ) → DifferentiableAt ℂ (boxFn E (.pair j z) hj c) y := fun y hy =>
    ((hBF G.S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c z hfar hα₀ hα₁ hα₀a hα₁a).1 y (lt_of_le_of_lt hy hρ2)).1.differentiableAt
  have hFd' : ∀ y, ‖y‖ ≤ K₀ * (α + γ) → DifferentiableAt ℂ (boxFn E' (.pair j (G.τ.map z)) hj' c') y := fun y hy =>
    ((hBF G.S' (Q.transport G.S' G.hL hSmM hmcS) hSL' hSame hϱ hM' hβd hnk' hj1 hjn hZ' c' (G.τ.map z) hfar' hα₀ hα₁
        hα₀a hα₁a).1 y (lt_of_le_of_lt hy hρ2)).1.differentiableAt
  exact G.boxInt_map_sized Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad _ _ (Q.P.C_d * cubeEps G.S Q)
    (fun y hy hyz => G.boxFn_pair_rowMap hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' E E' z hdeep hcs hcs' hX3 y hy hyz)
    h A δA h' A' δA' hhA (K₀ * (α + γ)) hρr hB1 hB2 hFd hFd'


end WGrid
end GridMaps
end CoreLean

end
