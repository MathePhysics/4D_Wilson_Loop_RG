import CoreLean.P3B20
import CoreLean.MovedPlaquette

/-! # `lem:layer-pair`(i), P3B21: the plaquettes of `𝐔^Y` at the plaquettes of `Y^{∼-1}`

For every chart `d`: at a plaquette `p` of `Y^{∼-1}` with the unit `a = plaqUnit`, `|U₀(∂p) - id| ≤ B₃ε₁(a₀/a)²`
(P3B15), and at its corners, whose units are at least `a`, `a‖𝓗‖, a²‖∇𝓗‖ ≤ ρ = 2C_mm‖B‖_∞` (P3B20). So
`cor:moved-plaquette` (`moved_plaquette`, with `U₀`, `𝓗`, the unit `a`) gives
`|𝐔^Y(∂p) - U₀(∂p)| ≤ 10ρ(a₀/a)²` and `|𝐔^Y(∂p) - id| ≤ (B₃ε₁ + 10ρ)(a₀/a)²`.
* `plaqUnit_le`, `a0_le_plaqUnit`, `layerPair_critical_plaq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem a0_le_vectorBlockSpacing (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    SequenceAverages.a0 S ≤ vectorBlockSpacing S x := by
  unfold vectorBlockSpacing
  have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have h := SequenceAverages.a0_pos S
  nlinarith

theorem a0_le_plaqUnit (S : SeqDom) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    SequenceAverages.a0 S ≤ plaqUnit S μ ν x := by
  unfold plaqUnit
  exact le_min (le_min (a0_le_vectorBlockSpacing S _) (a0_le_vectorBlockSpacing S _))
    (le_min (a0_le_vectorBlockSpacing S _) (a0_le_vectorBlockSpacing S _))

/-- **The plaquettes of `𝐔^Y` on `Y^{∼-1}`** (see the module documentation). -/
theorem layerPair_critical_plaq (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom) (n : ℕ)
    (Q : PairSetting hG S) (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Y U V) {ε₁ : ℝ},
      RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Y U) Q.P.aV0 (Q.P.B₃ * ε₁) →
      (∀ c, supportDeviation hG SY Q.P Q.m₁_le Y U V c ∈ G.lieC) →
      0 ≤ Q.P.B₃ * ε₁ → Real.sqrt N * (Q.P.B₃ * ε₁) ≤ 1 / 512 →
      2 * Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Y U V‖ ≤ 1 / 512 →
      ∀ μ ν x, μ ≠ ν → PlaqIn Ym1 μ ν x →
        hs ((plaq d.critical μ ν x : Mat) - 1) ≤
          (Q.P.B₃ * ε₁ + 10 * (2 * Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Y U V‖)) *
            (a0 S / plaqUnit S μ ν x) ^ 2 := by
  intro SY TY Yf Ym1 U V d ε₁ hOrbit hBlie hα0 hsm hρs μ ν x hμν hx
  set ρ := 2 * Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Y U V‖ with hρdef
  set a := plaqUnit S μ ν x with hadef
  let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
  have hP0 := layerPair_U0_plaq G hG hGc hconn S n Q hn hS2 h27 hmc hM Y U V d hOrbit μ ν x hμν hx
  have hF := layerPair_field G hG S n Q hn hS2 h27 hmc hM Y U V d hBlie
  -- `U₀` is a gauge field
  have hcrit : SupportedCriticalField TY hG Yf d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  have hU0 : LatticeKappa.IsGField G U₀ := by
    intro ρ' z
    change supportedConfigValue TY Yf d.U₀ ρ' z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  -- the units of the corners
  have hvb (y : Site (SequenceAverages.N0 S)) (hy : y ∈ Ym1) (hay : a ≤ vectorBlockSpacing S y) :
      (∀ μ' : Fin 4, a * ‖d.field μ' y‖ ≤ ρ) ∧
        ∀ μ' ν' : Fin 4, a ^ 2 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
          (Ad (U₀ ν' y) (d.field μ' (y + unit _ ν')) - d.field μ' y)‖ ≤ ρ := by
    have ha0 : 0 ≤ a := (SequenceAverages.a0_pos S).le.trans (a0_le_plaqUnit S μ ν x)
    refine ⟨fun μ' => ?_, fun μ' ν' => ?_⟩
    · have h := hF y hy μ' μ'
      have h' : vectorBlockSpacing S y * ‖d.field μ' y‖ ≤ ρ := by
        rw [hρdef]; exact le_of_add_le_of_nonneg_left h (by positivity)
      exact (mul_le_mul_of_nonneg_right hay (norm_nonneg _)).trans h'
    · have h := hF y hy μ' ν'
      have h3 : a ^ 2 ≤ vectorBlockSpacing S y ^ 2 := pow_le_pow_left₀ ha0 hay 2
      have h' : vectorBlockSpacing S y ^ 2 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
          (Ad (U₀ ν' y) (d.field μ' (y + unit _ ν')) - d.field μ' y)‖ ≤ ρ := by
        rw [hρdef]
        have := vectorBlockSpacing_pos S y
        exact le_of_add_le_of_nonneg_right h (by positivity)
      exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h'
  have hax : a ≤ vectorBlockSpacing S x := (min_le_left _ _).trans (min_le_left _ _)
  have haxμ : a ≤ vectorBlockSpacing S (x + unit _ μ) := (min_le_left _ _).trans (min_le_right _ _)
  have haxν : a ≤ vectorBlockSpacing S (x + unit _ ν) := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hAx, hDx⟩ := hvb x hx.1 hax
  obtain ⟨hAxμ, -⟩ := hvb _ hx.2.1 haxμ
  obtain ⟨hAxν, -⟩ := hvb _ hx.2.2.1 haxν
  have hη := SequenceAverages.a0_pos S
  have hρ0 : 0 ≤ ρ := by
    have := Q.P.B₆_le
    have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
    positivity
  have hMP := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) U₀ hU0 d.field μ ν x
    hη (a0_le_plaqUnit S μ ν x) hα0 hρ0 hP0 (hAx μ) (hAxμ ν) (hAxν μ) (hAx ν) (hDx ν μ) (hDx μ ν) hsm hρs
  have hcm : d.critical = MovedPlaquette.move U₀ d.field (SequenceAverages.a0 S) := rfl
  rw [hcm]
  have htri : hs (((plaq (MovedPlaquette.move U₀ d.field (SequenceAverages.a0 S)) μ ν x : Matˣ) : Mat) - 1) ≤
      hs (((plaq (MovedPlaquette.move U₀ d.field (SequenceAverages.a0 S)) μ ν x : Matˣ) : Mat) -
        ((plaq U₀ μ ν x : Matˣ) : Mat)) + hs (((plaq U₀ μ ν x : Matˣ) : Mat) - 1) := by
    have := hs_add_le
      (((plaq (MovedPlaquette.move U₀ d.field (SequenceAverages.a0 S)) μ ν x : Matˣ) : Mat) -
        ((plaq U₀ μ ν x : Matˣ) : Mat)) (((plaq U₀ μ ν x : Matˣ) : Mat) - 1)
    rwa [sub_add_sub_cancel] at this
  calc _ ≤ _ := htri
    _ ≤ 10 * ρ * (a0 S / a) ^ 2 + Q.P.B₃ * ε₁ * (a0 S / a) ^ 2 := add_le_add (hMP.1.trans hMP.2) hP0
    _ = (Q.P.B₃ * ε₁ + 10 * ρ) * (a0 S / a) ^ 2 := by ring

end CoreLean.RetainedSmallField

end
