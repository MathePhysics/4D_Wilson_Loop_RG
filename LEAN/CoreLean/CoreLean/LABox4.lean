import CoreLean.LABox3
import CoreLean.LACubeChartT
import CoreLean.CubeTerms2

/-! # The box functions at carried data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind, the box side:
the tools for `boxInt_map` (`LABox5`) and the box functions `𝖥̃^Z_τ` (`boxFn`) at carried data.
* `line_deriv_eq`: if `g'(x' + sv') = ρ(g(x + sv))` for `s` near `0`, `ρ` linear, then `Dg'(x')[v'] = ρ(Dg(x)[v])`.
* `boxB_zeroOff`, `fderiv_boxB_zeroOff`: `B^Z(𝐀)` and its derivatives vanish off the retained bonds of the support.
* `lieCProj_rowMap`, `zeroOff_projL`: the projection to `𝔤^c` commutes with the carrying `rowMap` and keeps the
  vanishing off the retained bonds; `dataL_projL_rowMap`: carried `𝔤^c`-data keep their values in `𝔤^c`.
* `boxFn_triple_rowMap`: for a triple `(j, X, z)` and its correspondent `(j, X', z')`, under the correspondence of the old
  families at the pairs on `X` (`hE`, as in `KDirect_carried`) and with the boxes of the radius `4` about the fine sites
  of `X` in `X̂`, `𝖥̃'_{τ'}(projL(rowMap y)) = 𝖥̃_τ(y)` for `𝔤^c`-data `y` vanishing off the retained bonds of `Z` with
  `‖y‖ < C_d ε_cube` (`nearTerm_map`, `zoneE_map`, `zoneH_map`).
* `boxFn_pair_rowMap`: the same for an action term `(j, z)` and `(j, τz)`, with the cube `X'` of `z` deep in `X̂`
  (`actionW_hBase_map`, `zoneE_map`, `zoneH_map`).
The geometry of the grid map and the sizes are hypotheses, in the style of `cube_comparison_transport`.
* `line_deriv_eq`, `boxB_zeroOff`, `fderiv_boxB_zeroOff`, `lieCProj_rowMap`, `zeroOff_projL`, `dataL_projL_rowMap`,
  `boxFn_triple_rowMap`, `boxFn_pair_rowMap`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Derivatives along corresponding lines**: if `g'(x' + sv') = ρ(g(x + sv))` for `s` near `0`, with `ρ` linear, then
`Dg'(x')[v'] = ρ(Dg(x)[v])`. -/
lemma line_deriv_eq {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (g : E → F) (g' : E' → F') (ρ : F →L[ℂ] F') (x v : E) (x' v' : E')
    (h : ∀ᶠ s in 𝓝 (0 : ℂ), g' (x' + s • v') = ρ (g (x + s • v)))
    (hg : DifferentiableAt ℂ g x) (hg' : DifferentiableAt ℂ g' x') :
    fderiv ℂ g' x' v' = ρ (fderiv ℂ g x v) := by
  have hl : ∀ (y w : E), HasDerivAt (fun s : ℂ => y + s • w) w 0 := fun y w => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
  have hl' : ∀ (y w : E'), HasDerivAt (fun s : ℂ => y + s • w) w 0 := fun y w => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
  have h1 : HasDerivAt (fun s : ℂ => ρ (g (x + s • v))) (ρ (fderiv ℂ g x v)) 0 :=
    (ρ.hasFDerivAt.comp x hg.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℂ) (hl x v) (by rw [zero_smul, add_zero])
  have h2 : HasDerivAt (fun s : ℂ => g' (x' + s • v')) (fderiv ℂ g' x' v') 0 :=
    hg'.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hl' x' v') (by rw [zero_smul, add_zero])
  exact h2.unique (h1.congr_of_eventuallyEq h)

variable {G : GaugeGroup N}

/-- **The box data vanish off the retained bonds of the support.** -/
lemma boxB_zeroOff {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S)) (c : LBond (zoneT S Q Z j hj))
    (hc : c ∉ BlockFormDirichlet.retainedLayerBonds (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef '' (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))) :
    boxB Q Z j hj h A c = 0 := by
  unfold boxB supportDeviation
  exact ite_eq_right_iff.2 fun h => absurd h hc

/-- **The derivatives of the box data vanish off the retained bonds of the support.** -/
lemma fderiv_boxB_zeroOff {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hd : DifferentiableAt ℂ (boxB Q Z j hj h) A) (c : LBond (zoneT S Q Z j hj))
    (hc : c ∉ BlockFormDirichlet.retainedLayerBonds (zoneT S Q Z j hj)
      ((zoneT S Q Z j hj).ef '' (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))) :
    fderiv ℂ (boxB Q Z j hj h) A δA c = 0 := by
  have e : (fun A' => boxB Q Z j hj h A' c) = fun _ => (0 : Mat) := funext fun A' => boxB_zeroOff Q Z hj h A' c hc
  have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q Z j hj) => Mat) c).hasFDerivAt.comp A
    hd.hasFDerivAt)
  have h2 : HasFDerivAt (fun A' => boxB Q Z j hj h A' c) (0 : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat) A := by
    rw [e]; exact hasFDerivAt_const _ _
  have := h1.unique h2
  have h3 := congrArg (fun L : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat => L δA) this
  simpa using h3

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k)
  (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT)))
  (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

omit [NeZero N] in
/-- **The projection to `𝔤^c` commutes with the carrying of the data**: for data `w` equal to the projection of `y`
bond by bond, `projL(rowMap y) = projL(rowMap w)` bond by bond. -/
lemma lieCProj_rowMap (y w : LBond (M) → Mat) (hw : ∀ c, w c = (lieCProj hG (y c) : Mat)) (c' : LBond (M')) :
    lieCProj hG (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' y c') =
      lieCProj hG (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' w c') := by
  unfold rowMap
  split_ifs
  · rw [hw]
    exact (Subtype.ext (lieCProj_coe hG (lieCProj hG _).2)).symm
  · rfl

omit [NeZero N] in
/-- **The projection to `𝔤^c` of data vanishing off the retained bonds vanishes there.** -/
lemma zeroOff_projL (y w : LBond (M) → Mat) (hy : zeroOff (M) W y = y)
    (hw : ∀ c, w c = (lieCProj hG (y c) : Mat)) :
    zeroOff (M) W w = w := by
  funext c
  unfold zeroOff
  split_ifs with hc
  · rfl
  · have h0 : y c = 0 := by rw [← hy]; unfold zeroOff; exact ite_eq_right_iff.2 fun h => absurd h hc
    rw [hw, h0, map_zero]
    rfl

end WGrid

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput}

omit [NeZero N] in
/-- **Carried data with values in `𝔤^c` keep them.** -/
lemma dataL_projL_rowMap {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
    (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
    {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (y : LBond (minimalSeq G.T m₁ mc Z m hm hmc) → Gg.lieCSubmodule hG) :
    dataL hG _ (projL hG (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (dataL hG _ y))) =
      G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (dataL hG _ y) := by
  funext c'
  rw [dataL_apply, projL_apply']
  unfold rowMap
  split_ifs
  · exact lieCProj_coe hG (y _).2
  · rw [map_zero]; rfl

/-- **The box functions of corresponding triples at carried data agree** (`nearTerm_map`, `zoneE_map`, `zoneH_map`). -/
theorem boxFn_triple_rowMap (hGc : IsClosed Gg.mats) {j : ℕ}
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
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    {X : Set (Tor (ellT G.S.L G.S.mT))} {X' : Set (Tor (ellT G.S'.L G.S'.mT))} (hXX : fineSet G.T X ⊆ G.X)
    (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (z : Tor (ellT G.S.L G.S.mT)) (z' : Tor (ellT G.S'.L G.S'.mT))
    (hE : ∀ p : PairOn (N := N) G.T X, E' j X' (pairPush hXX hXX' p) z' = E j X p z)
    (hX4 : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X)
    (y : LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG)
    (hy : ‖dataL hG (zoneT G.S Q Z j hj) y‖ < Q.P.C_d * cubeEps G.S Q)
    (hyz : zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) (dataL hG (zoneT G.S Q Z j hj) y) =
      dataL hG (zoneT G.S Q Z j hj) y) :
    boxFn E' (.triple j X' z') hj' c' (projL hG (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm'
      (dataL hG (zoneT G.S Q Z j hj) y))) =
      boxFn E (.triple j X z) hj c y := by
  show nearTerm c' (E' j) X' z' _ = nearTerm c (E j) X z y
  refine nearTerm_map c c' (E j) (E' j) hXX hXX' z z' y _ (hE _) fun x hx w hw => ⟨hX4 x hx w hw, fun μ => ?_⟩
  refine zoneE_map c c' _ _ ?_
  have e := G.dataL_projL_rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' y
  refine (congrArg (fun B => zoneH c' B μ (G.τ.map (ofs x w))) e).trans ?_
  exact G.zoneH_map hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN
        hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' (dataL hG _ y) hy (fun d => (y d).2) hyz
    (hX4 x hx w hw) μ

/-- **The action terms of corresponding base sites at carried data agree** (`actionW_hBase_map`, `zoneE_map`,
`zoneH_map`). -/
theorem boxFn_pair_rowMap (hGc : IsClosed Gg.mats) {j : ℕ}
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
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (z : Site (SequenceAverages.N0 G.T))
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X)
    (hcs : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hcs' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ))
    (hX3 : ∀ x ∈ DirectAction.cubeX G.T.L j z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X)
    (y : LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG)
    (hy : ‖dataL hG (zoneT G.S Q Z j hj) y‖ < Q.P.C_d * cubeEps G.S Q)
    (hyz : zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) (dataL hG (zoneT G.S Q Z j hj) y) =
      dataL hG (zoneT G.S Q Z j hj) y) :
    boxFn E' (.pair j (G.τ.map z)) hj' c' (projL hG (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm'
      (dataL hG (zoneT G.S Q Z j hj) y))) =
      boxFn E (.pair j z) hj c y := by
  show actionW (hBase G.S'.L j (G.τ.map z)) (zoneE (S := G.S') c' (dataL hG _ (projL hG _))) =
    actionW (hBase G.S.L j z) (zoneE (S := G.S) c (dataL hG _ y))
  refine G.actionW_hBase_map j z hdeep hcs hcs' _ _ fun x hx w hw => ⟨hX3 x hx w hw, fun μ => ?_⟩
  refine zoneE_map c c' _ _ ?_
  have e := G.dataL_projL_rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' y
  refine (congrArg (fun B => zoneH c' B μ (G.τ.map (ofs x w))) e).trans ?_
  exact G.zoneH_map hGc Q hj hj' hSmM hmcS Z Z' c c' hW hWW hΩ hΩX hmM hm₁n hsm hsm' hrad hRM hΩDX hΩDD hΩW R hR1 hbox hRN
        hRN' hRR hRrad hRb hRs hRs' hNbig hNbig' (dataL hG _ y) hy (fun d => (y d).2) hyz
    (hX3 x hx w hw) μ

end WGrid

end GridMaps
end CoreLean

end
