module

public import CoreLean.SS6h
public import CoreLean.LP5g
public import CoreLean.LP4y
public import CoreLean.P3B25

@[expose] public section

/-! # `prop:space-stability`(ii), SS6i: the crude bound `eq:stability-crude`

Proof of (ii), "The crude bound on the disc": "Finally, `w_τ` is the transformation of a gauged move [...]
`‖w_τ − id‖ ≤ LC_gmB₆‖B_τ‖_∞ ≤ 1/8` [...] hence `‖w_τ‖‖w_τ^{−1}‖ < 2`. The plaquettes and the current of
`(e^{ia₀𝓗_τ}U₀)^{w_τ}` are the conjugates by `w_τ(x)` of those of `e^{ia₀𝓗_τ}U₀` [...] we therefore have, on the disc
`|τ| < R`, `|P(τ)| ≤ C_stε₁(a₀/a_m)²`, `a_m³‖I(τ)‖ ≤ C_stε₁`." The configuration of a chart of the minimal sequence of
`Z` at `B` is `𝐔^Z(B) = (e^{ia₀𝓗_B}U₀)^{u_B}` (`chart_moved_eq_gauge`), with `u_B ∈ G^c` (the chart's move) and
`‖u_B − id‖ ≤ C·Lρ ≤ 1/8` (`chart_uB_bound`), so `‖Ad_{u_B(x)}Z‖ ≤ (9/7)‖Z‖` (`Ad_near_one`), and
`gauge_bounds_tildeNeg` on `Z^{∼−2}` with SS6g and SS6h gives
`|𝐔^Z(B)(∂p) − id| ≤ 2√N(β + 10ρ)(a₀/a_m)²` and `a_m³‖J(𝐔^Z(B))(b)‖ ≤ 2(β + ρ + 512N(2ρ(ρ + β) + ρ³))`, with
`β = B₃ε₁` and `ρ = C_mm‖B‖`, for every `B` of the polydisc with `ρ` small (`union_moved_crude`; the constants `r`, `C`
of `chart_uB_bound`).
* `union_moved_crude`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The crude bound `eq:stability-crude`** for the configuration of a chart of the minimal sequence of `Z` on
`Z^{∼−2}`. -/
theorem union_moved_crude (G : GaugeGroup N) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ S.k)
      {Z : Set (Tor (ellT S.L S.mT))}
      {U V : SupportedConfig (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) N}
      (d : SupportChart hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U V) {ε₁ : ℝ},
      RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (supportData hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U) Q.P.aV0 (Q.P.B₃ * ε₁) →
      hS (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) = h →
      SupportCollar (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) →
      2 * (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ≤ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).R * (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ^
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).mM →
      0 ≤ Q.P.B₃ * ε₁ → Real.sqrt N * (Q.P.B₃ * ε₁) ≤ 1 / 512 → Q.P.B₃ * ε₁ ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ 2 * r →
      ∀ B : LBond (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) → Mat, ‖B‖ < Q.P.C_d * d.ε₁ →
      (∀ c, B c ∈ G.lieC) → Q.P.Cmm * ‖B‖ ≤ 1 / 512 → Q.P.Cmm * ‖B‖ ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) * (Q.P.Cmm * ‖B‖) ≤ r / 2 → C * ((S.L : ℝ) * (Q.P.Cmm * ‖B‖)) ≤ 1 / 8 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z) μ ν x →
        hs ((plaq (d.moved B) μ ν x : Mat) - 1) ≤
          2 * Real.sqrt N * ((Q.P.B₃ * ε₁ + 10 * (Q.P.Cmm * ‖B‖)) * (a0 S / sp S.L S.k m) ^ 2)) ∧
      (∀ μ x, x ∈ bondsOf (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG (d.moved B) μ x‖ ≤
          2 * (Q.P.B₃ * ε₁ + Q.P.Cmm * ‖B‖ +
            512 * N * (2 * (Q.P.Cmm * ‖B‖) * (Q.P.Cmm * ‖B‖ + Q.P.B₃ * ε₁) + (Q.P.Cmm * ‖B‖) ^ 3))) := by
  obtain ⟨r, C, hr, hC, hBd⟩ := chart_uB_bound G hGc h hh
  refine ⟨r, C, hr, hC, ?_⟩
  intro hG S Q hM m hm1 hmk Z U V d ε₁ hOrbit hTh hcol hRM hβ0 hsm hhs hβr B hB hBl hρs hm0s hρr hρC
  have hcrit : SupportedCriticalField (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hG
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  -- the gauge `u_B`
  have hu : ∀ x, ‖(d.uB B x : Mat) - 1‖ ≤ 1 / 8 := fun x =>
    (hBd (hG := hG) (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le) (Y := Z) d hTh hcol
      hRM hβ0 hβr hreg B hB hBl hρr x).trans hρC
  have hgc : ∀ x, d.uB B x ∈ G.complexified := by
    obtain ⟨-, -, hAll⟩ := d.move
    exact fun x => ((hAll B hB hBl).2.2.1 x).2
  have hAd : ∀ x (W : Mat), ‖Ad (d.uB B x) W‖ ≤ 2 * ‖W‖ := fun x W => by
    have := (Ad_near_one (d.uB B x) (hu x) W).1
    linarith [norm_nonneg W]
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM
    have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    nlinarith
  obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg hG S (n := m - 1) (by omega) hmM Z (d.moved B) (d.criticalB B)
    (d.uB B) hgc hAd (fun μ x _ => rfl)
  have hsM := gridSide_pos S S.mM (m - 1)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (m - 1))) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := m - 1) (by have := S.mM_le; omega)
  have h21 : ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z →
      S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z :=
    fun y hy => tilde_tildeNeg_two S hsM hM0 hp Z (Or.inl hy)
  have hsqN : 0 ≤ 2 * Real.sqrt N := by positivity
  refine ⟨fun μ ν x hμν hx => ?_, fun μ x hx => ?_⟩
  · have h1 := (hDP μ ν x hx).2
    have h2 := union_critical_plaq hGc hconn S Q hM hm1 hmk d hOrbit hβ0 hsm B hB hBl hρs μ ν x hμν
      ⟨h21 _ hx.1, h21 _ hx.2.1, h21 _ hx.2.2.1, h21 _ hx.2.2.2⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hsqN)
  · have h1 : ‖current (aC S) hG (d.moved B) μ x‖ ≤ 2 * ‖current (aC S) hG (d.criticalB B) μ x‖ := (hDJ μ x hx).2
    have h2 := union_critical_current hGc hconn S Q hM hm1 hmk d hOrbit hβ0 hhs B hB hBl hm0s μ x hx
    have hsp3 : 0 ≤ sp S.L S.k m ^ 3 := by have := Lattices.sp_pos (k := S.k) S.Lpos m; positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hsp3
    linarith only [h3, h2]

end RetainedSmallField
end CoreLean

end
