module

public import CoreLean.LABox4

@[expose] public section

/-! # The numbers `𝖼^Z` of corresponding boxes agree

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind:
`𝖼^Z_𝖥 = ∫₀¹ D𝖥̃^Z(B^Z(t𝐀'))[DB^Z(t𝐀')[δ𝐀]] dt` (`boxInt`). For corresponding boxes `Z`, `Z'`, forms `𝔥, 𝐀', δ𝐀` carried at
the bonds of `Z`, and box functions with `𝖥̃'(projL(rowMap y)) = 𝖥̃(y)` for `𝔤^c`-data `y` vanishing off the retained
bonds of the support with `‖y‖ < r` (`boxFn_triple_rowMap`, `boxFn_pair_rowMap` with `r = C_d ε_cube`), the numbers agree
(`boxInt_map`). The integrands agree at each `t ∈ [0, 1]` (`integrand_transport`, stated for a linear carrying `ρ`
of data over any finite index sets):
* `B'(x' + sv') = ρB(x + sv)` for all `s` (`boxB_map` at `x = t𝐀'`, `v = δ𝐀`), so with the differentiability of `B` at
  `x` and of `B'` at `x'`, `B'(x') = ρB(x)` and `DB'(x')[v'] = ρDB(x)[v]` (`line_deriv_eq`);
* `b = B(x)` and `d = DB(x)[v]` vanish off the retained bonds (`boxB_zeroOff`, `fderiv_boxB_zeroOff`), and so do the
  `𝔤^c`-data `projL b + s projL d` (`zeroOff_projL`); for `s` near `0` they have the norm `< r`, by continuity, if
  `projL b` has; so `𝖥̃'(projL(ρb) + s projL(ρd)) = 𝖥̃'(projL(ρ(projL b + s projL d))) = 𝖥̃(projL b + s projL d)`
  (`lieCProj_rowMap`), and `line_deriv_eq` with the differentiability of `𝖥̃` and `𝖥̃'` at the two points gives the
  equality of the integrands.
The differentiabilities and the size `‖projL B^Z(t𝐀')‖ < r` are hypotheses.
* `integrand_transport`, `zoneRowMapL`, `zoneRowMapL_apply`, `projL_zoneRowMapL`, `boxInt_map`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The integrands of `𝖼^Z` under a linear carrying of the data** (see the module documentation). -/
theorem integrand_transport {Gg : GaugeGroup N} {hG : Gg.LieInput} {ι ι' E E' : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (b : E → ι → Mat) (b' : E' → ι' → Mat)
    (ρ : (ι → Mat) →L[ℂ] (ι' → Mat)) (F : (ι → Gg.lieCSubmodule hG) → ℂ) (F' : (ι' → Gg.lieCSubmodule hG) → ℂ)
    (D : (ι → Gg.lieCSubmodule hG) →L[ℂ] (ι → Mat)) (hD : ∀ z c, D z c = (z c : Mat))
    (P : (ι → Mat) → Prop) (r : ℝ)
    (hρ : ∀ y w : ι → Mat, (∀ c, w c = (lieCProj hG (y c) : Mat)) → projL hG (ρ y) = projL hG (ρ w))
    (hP : ∀ y w : ι → Mat, P y → (∀ c, w c = (lieCProj hG (y c) : Mat)) → P w)
    (hF : ∀ z, ‖D z‖ < r → P (D z) → F' (projL hG (ρ (D z))) = F z)
    (x v : E) (x' v' : E') (hB : ∀ s : ℂ, b' (x' + s • v') = ρ (b (x + s • v)))
    (hPl : ∀ s : ℂ, P (b x + s • fderiv ℂ b x v)) (hsmall : ‖D (projL hG (b x))‖ < r)
    (hdB : DifferentiableAt ℂ b x) (hdB' : DifferentiableAt ℂ b' x')
    (hdF : DifferentiableAt ℂ F (projL hG (b x))) (hdF' : DifferentiableAt ℂ F' (projL hG (b' x'))) :
    fderiv ℂ F' (projL hG (b' x')) (projL hG (fderiv ℂ b' x' v')) =
      fderiv ℂ F (projL hG (b x)) (projL hG (fderiv ℂ b x v)) := by
  have hb0 : b' x' = ρ (b x) := by
    have := hB 0
    rwa [zero_smul, add_zero, zero_smul, add_zero] at this
  have hd : fderiv ℂ b' x' v' = ρ (fderiv ℂ b x v) :=
    line_deriv_eq _ _ _ _ _ _ _ (Eventually.of_forall hB) hdB hdB'
  have hcont : Continuous fun s : ℂ => ‖D (projL hG (b x) + s • projL hG (fderiv ℂ b x v))‖ :=
    continuous_norm.comp (D.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have h0 : ‖D (projL hG (b x) + (0 : ℂ) • projL hG (fderiv ℂ b x v))‖ < r := by
    rw [zero_smul, add_zero]; exact hsmall
  have hev := (hcont.tendsto 0).eventually (Iio_mem_nhds h0)
  have hline : ∀ᶠ s in 𝓝 (0 : ℂ),
      F' (projL hG (b' x') + s • projL hG (fderiv ℂ b' x' v')) =
      ContinuousLinearMap.id ℂ ℂ (F (projL hG (b x) + s • projL hG (fderiv ℂ b x v))) := by
    filter_upwards [hev] with s hs
    have hw : ∀ c, D (projL hG (b x) + s • projL hG (fderiv ℂ b x v)) c =
        (lieCProj hG ((b x + s • fderiv ℂ b x v) c) : Mat) := fun c => by
      rw [hD, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, projL_apply', projL_apply', map_add, map_smul]
    have e : projL hG (ρ (b x)) + s • projL hG (ρ (fderiv ℂ b x v)) = projL hG (ρ (b x + s • fderiv ℂ b x v)) := by
      rw [map_add, map_smul, map_add, map_smul]
    rw [hb0, hd, e, hρ _ _ hw, ContinuousLinearMap.id_apply]
    exact hF _ hs (hP _ _ (hPl s) hw)
  exact line_deriv_eq F F' (ContinuousLinearMap.id ℂ ℂ) _ _ _ _ hline hdF hdF'

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N]

/-- **The carrying of the data of the chart of `Z` to those of the chart of `Z'`**: `rowMapL` between the data spaces
of the box charts. -/
def zoneRowMapL {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T') : (LBond (zoneT G.S Q Z j hj) → Mat) →L[ℂ] (LBond (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') → Mat) :=
  G.rowMapL (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm'

lemma zoneRowMapL_apply {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T') (B : LBond (zoneT G.S Q Z j hj) → Mat) :
    G.zoneRowMapL Q hj hj' hSmM hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B = G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B :=
  rfl

/-- **The projection to `𝔤^c` commutes with the carrying of the data of the charts** (`lieCProj_rowMap`). -/
lemma projL_zoneRowMapL {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X)
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T') (y w : LBond (zoneT G.S Q Z j hj) → Mat)
    (hw : ∀ c, w c = (lieCProj hG (y c) : Mat)) :
    projL hG (G.zoneRowMapL Q hj hj' hSmM hmcS Z Z' hW hΩ hΩX hmM hsm hsm' y) = projL hG (G.zoneRowMapL Q hj hj' hSmM hmcS Z Z' hW hΩ hΩX hmM hsm hsm' w) :=
  funext fun c' => by
    rw [projL_apply', projL_apply']
    exact G.lieCProj_rowMap (hG := hG) (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm'
      y w hw c'

variable [G.DirFixed]

/-- **The numbers `𝖼^Z` of corresponding boxes agree** (see the module documentation). -/
theorem boxInt_map {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X) (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T')
    -- the box functions
    (F : (LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG) → ℂ)
    (F' : (LBond (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') → Gg.lieCSubmodule hG) → ℂ) (r : ℝ)
    (hF : ∀ y : LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG, ‖dataL hG (zoneT G.S Q Z j hj) y‖ < r →
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) (dataL hG (zoneT G.S Q Z j hj) y) =
        dataL hG (zoneT G.S Q Z j hj) y →
      F' (projL hG (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' (dataL hG (zoneT G.S Q Z j hj) y))) = F y)
    -- the forms
    (h Ap δA : Form1 N (SequenceAverages.N0 G.S)) (h' Ap' δA' : Form1 N (SequenceAverages.N0 G.S'))
    (hhA : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      h' μ (G.τ.map x) = h μ x ∧ Ap' μ (G.τ.map x) = Ap μ x ∧ δA' μ (G.τ.map x) = δA μ x)
    -- the sizes and the differentiabilities
    (hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖dataL hG (zoneT G.S Q Z j hj) (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap)))‖ < r)
    (hdB : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap))
    (hdB' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h') ((t : ℂ) • Ap'))
    (hdF : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ F (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap))))
    (hdF' : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ F'
      (projL hG (boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h' ((t : ℂ) • Ap')))) :
    boxInt (Q.transport G.S' G.hL hSmM hmcS) Z' hj' F' h' Ap' δA' = boxInt Q Z hj F h Ap δA := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hP : ∀ y w : LBond (zoneT G.S Q Z j hj) → Mat,
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) y = y →
      (∀ c, w c = (lieCProj hG (y c) : Mat)) →
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) w = w :=
    fun y w hy hw => G.zeroOff_projL (hG := hG) (m₁ := Q.P.m₁) (mc := Q.mc) (W := G.T.ef ⁻¹' Z) hj Q.mc_le Z y w hy hw
  have hB : ∀ s : ℂ, boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h' ((t : ℂ) • Ap' + s • δA') =
      G.zoneRowMapL Q hj hj' hSmM hmcS Z Z' hW hΩ hΩX hmM hsm hsm' (boxB Q Z j hj h ((t : ℂ) • Ap + s • δA)) := fun s =>
    G.boxB_map Q hj hj' hSmM hmcS Z Z' h _ h' _ hW hWW hΩ hΩX hmM hsm hsm' hrad fun μ x hx =>
      ⟨(hhA μ x hx).1, by
        show (t : ℂ) • Ap' μ (G.τ.map x) + s • δA' μ (G.τ.map x) = (t : ℂ) • Ap μ x + s • δA μ x
        rw [(hhA μ x hx).2.1, (hhA μ x hx).2.2]⟩
  have hPl : ∀ s : ℂ, zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z)
      (boxB Q Z j hj h ((t : ℂ) • Ap) + s • fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA) =
      boxB Q Z j hj h ((t : ℂ) • Ap) + s • fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA := fun s => by
    funext c
    unfold zeroOff
    split_ifs with hc
    · rfl
    · show 0 = boxB Q Z j hj h ((t : ℂ) • Ap) c + s • fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA c
      rw [CoreLean.RetainedSmallField.boxB_not_retained Q Z hj h _ c hc, fderiv_boxB_zeroOff Q Z hj h _ δA (hdB t ht) c hc, smul_zero, add_zero]
  exact integrand_transport (boxB Q Z j hj h) (boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h') _ F F'
    (dataL hG (zoneT G.S Q Z j hj)) (fun z c => dataL_apply hG _ z c) _ r
    (G.projL_zoneRowMapL Q hj hj' hSmM hmcS Z Z' hW hΩ hΩX hmM hsm hsm') hP hF _ _ _ _ hB hPl (hsmall t ht)
    (hdB t ht) (hdB' t ht) (hdF t ht) (hdF' t ht)

end WGrid
end GridMaps
end CoreLean

end
