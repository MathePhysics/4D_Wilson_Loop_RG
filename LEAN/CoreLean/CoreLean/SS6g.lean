module

public import CoreLean.SS6f
public import CoreLean.LP4l
public import CoreLean.LP5f
public import CoreLean.P3B21

@[expose] public section

/-! # `prop:space-stability`(ii), SS6g: the plaquettes of `e^{ia₀𝓗_B}U₀` on `Z^{∼−1}`

Proof of (ii), "The crude bound on the disc": "by `eq:background-bounds`, `a'‖𝓗_τ‖`, `a'²‖∇_{U₀}𝓗_τ‖`, and
`a'³‖D^*D𝓗_τ‖` are at most `ρ_𝓗 ≔ B₆‖B_τ‖_∞` [...] Corollary `cor:moved-plaquette`, with `a'` in the place of `a`,
`B₃ε₁` in the place of `α₀`, and `ρ_𝓗` in the place of `ρ` [...] gives `|(e^{ia₀𝓗_τ}U₀)(∂p) − id| ≤
(B₃ + 10B₆)ε₁(a₀/a')²`." For a chart of the minimal sequence of `Z` and `B` in its polydisc, with the field bounds
`chart_fieldB_bounds` (the constant `C_mm`, the units of the layers), the units `≥ a_m` at the corners of the
plaquettes of `Z^{∼−1}` (`unit_ge_of_mem`, `union_corner_mem`), the plaquettes of `U₀` (SS6f) and `moved_plaquette`:
`|𝐔^Z(B)(∂p) − id| ≤ (B₃ε₁ + 10C_mm‖B‖)(a₀/a_m)²` (`union_critical_plaq`).
* `unit_ge_of_mem`, `union_critical_plaq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A site of the domain `m` of a sequence has the unit `≥ a_m`. -/
theorem unit_ge_of_mem (T : SeqDom) {m : ℕ} (hm : m ≤ T.k) {y : Site (SequenceAverages.N0 T)}
    (hy : y ∈ T.toDomSeq.Ω m) : sp T.L T.k m ≤ vectorBlockSpacing T y := by
  have hsc := (T.toDomSeq.mem_iff y m).1 hy
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hpow : (T.L : ℝ) ^ m ≤ (T.L : ℝ) ^ T.toDomSeq.sc y := pow_le_pow_right₀ hL hsc
  unfold vectorBlockSpacing sp
  change (T.L : ℝ) ^ m * eta T.L T.k ≤ eta T.L T.k * (T.L : ℝ) ^ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hpow (eta_pos T.Lpos).le

/-- **The plaquettes of the critical configuration of a chart on `Z^{∼−1}`.** -/
theorem union_critical_plaq (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    {U V : SupportedConfig (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) N}
    (d : SupportChart hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U V) {ε₁ : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
      (supportData hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U) Q.P.aV0 (Q.P.B₃ * ε₁))
    (hα0 : 0 ≤ Q.P.B₃ * ε₁) (hsm : Real.sqrt N * (Q.P.B₃ * ε₁) ≤ 1 / 512)
    (B : LBond (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) → Mat) (hB : ‖B‖ < Q.P.C_d * d.ε₁)
    (hBl : ∀ c, B c ∈ G.lieC) (hρs : Q.P.Cmm * ‖B‖ ≤ 1 / 512) :
    ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z) μ ν x →
      hs ((plaq (d.criticalB B) μ ν x : Mat) - 1) ≤
        (Q.P.B₃ * ε₁ + 10 * (Q.P.Cmm * ‖B‖)) * (a0 S / sp S.L S.k m) ^ 2 := by
  intro μ ν x hμν hx
  obtain ⟨-, hF⟩ := chart_fieldB_bounds (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P)
    (hm := Q.m₁_le) (Y := Z) d B hB hBl
  have hcrit : SupportedCriticalField (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hG (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  have hU0 : LatticeKappa.IsGField G (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) := by
    intro ρ' z
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hP0 := (union_U0_bounds hGc hconn S Q hM hm1 hmk d hOrbit).1 μ ν x hμν hx
  have hk : m ≤ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).k := hmk
  have hunit : ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z →
      sp S.L S.k m ≤ vectorBlockSpacing (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) y := fun y hy =>
    unit_ge_of_mem (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hk (union_corner_mem S Q hM hm1 hmk hy).2
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hρ0 : 0 ≤ Q.P.Cmm * ‖B‖ := mul_nonneg hCmm (norm_nonneg _)
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos m
  have haj : a0 S ≤ sp S.L S.k m := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hA : ∀ y, S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z → ∀ i,
      sp S.L S.k m * ‖d.formB B i y‖ ≤ Q.P.Cmm * ‖B‖ := fun y hy i =>
    (mul_le_mul_of_nonneg_right (hunit y hy) (norm_nonneg _)).trans (hF y i i).1
  have hD : ∀ y, S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z → ∀ i ν',
      sp S.L S.k m ^ 2 * ‖Dfw (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)) (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν' (d.formB B i) y‖ ≤
        Q.P.Cmm * ‖B‖ := fun y hy i ν' =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp.le (hunit y hy) 2) (norm_nonneg _)).trans (hF y i ν').2.1
  have hMP := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
    (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) hU0 (d.formB B) μ ν x (a0_pos S)
    haj
    hα0 hρ0 hP0 (hA x hx.1 μ) (hA _ hx.2.1 ν) (hA _ hx.2.2.1 μ) (hA x hx.1 ν) (hD x hx.1 ν μ) (hD x hx.1 μ ν) hsm hρs
  have htri := hs_add_le ((plaq (d.criticalB B) μ ν x : Mat) -
      (plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ ν x : Mat))
    ((plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ ν x : Mat) - 1)
  rw [sub_add_sub_cancel] at htri
  have hcm : d.criticalB B = MovedPlaquette.move (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) (d.formB B)
      (a0 S) := rfl
  rw [hcm] at htri ⊢
  have e : (Q.P.B₃ * ε₁ + 10 * (Q.P.Cmm * ‖B‖)) * (a0 S / sp S.L S.k m) ^ 2 =
      10 * (Q.P.Cmm * ‖B‖) * (a0 S / sp S.L S.k m) ^ 2 + Q.P.B₃ * ε₁ * (a0 S / sp S.L S.k m) ^ 2 := by ring
  linarith only [htri, hMP.1, hMP.2, hP0, e]

end RetainedSmallField
end CoreLean

end
