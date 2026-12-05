import CoreLean.RetainedSupportedCriticalRegular
import CoreLean.RetainedSupportedMinimalOrbit
import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# Upstream's theorems on a support, in the form used here

Upstream formalises two theorems of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on the
variational problem on a support (`thm:support`): `lem:critical-regular`
(`CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`) and
`thm:minimiser`(i), (i′) (`CoreLean.RetainedVariational.retained_supported_minimal_orbit`).  Both
are stated with many constants, for a sequence `S : SeqDom` which serves only to fix the scale
factor `L`, and for the sets `S.ef ⁻¹' W` of fine sites of a set `W` of the torus with the wide
collar.  This file restates each of them once, with the hypotheses as
`CoreLean.WilsonLoop.UpstreamSupportAt` (`Core/SupportBridge.lean`) and with only the constants and
the properties of them that the proofs of this library use, so that those proofs do not take the
upstream statements apart by position.

## Main definitions

* `CoreLean.Lattices.SeqDom.torus L`: the sequence of domains with the scale factor `L`, one scale
  and the single domain `Ω₀ = 𝕋`.

## Main statements

* `CoreLean.WilsonLoop.exists_supportedCriticalRegular`: upstream's `lem:critical-regular` on a
  support: a critical field in `𝔘_W(ε₀) ∩ 𝔙_W(V)` lies in `𝔘_W(max {B_lc ε₁, ε₀/2})`.
* `CoreLean.WilsonLoop.exists_supportedMinimiser`: upstream's `thm:minimiser`(i), (i′) on a
  support: for data regular with `0 ≤ ε₁ ≤ a^v_1` there is a minimiser in `𝔘_W(B₃ ε₁)`, whose
  minimal fields are critical and form one orbit (`RetainedSupportedMinimalOrbitAt`).

## References

* Core, `lem:critical-regular`, `thm:minimiser`, `def:support`, `thm:support`.
-/

namespace CoreLean

open Lattices SequenceIndex RetainedVariational

namespace Lattices.SeqDom

/-- **The torus as a sequence of domains**: the scale factor `L`, one scale (`k = 0`, `m_𝕋 = 1`)
and the single domain `Ω₀ = 𝕋`.  Upstream's uniform theorems on a support
(`CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`, …) take a sequence
only to read its `L`; this one provides it.  Upstream builds the same sequence inline in
`CoreLean.RetainedVariational.retained_pair_operators_uniform` (`RetainedPairOperators.lean`) and
`retained_divergence_operator_uniform_chart` (`RetainedDivergenceOperatorChart.lean`). -/
def torus (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) : SeqDom where
  L := L
  L_odd := hodd
  three_le_L := hL
  k := 0
  mT := 1
  one_le_mT := le_rfl
  mM := 0
  mM_le := zero_le_one
  R := 1
  one_le_R := le_rfl
  Ω j := if j = 0 then Set.univ else ∅
  Ω_zero := rfl
  Ω_succ j := by simp
  Ω_top j hj := by simp [Nat.pos_iff_ne_zero.1 hj]
  cubes _ h₁ h₂ := absurd (h₁.trans h₂) (by decide)
  sep _ h₁ h₂ := absurd (h₁.trans_lt h₂) (by decide)

@[simp]
theorem torus_L (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) : (torus L hodd hL).L = L :=
  rfl

end Lattices.SeqDom

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace UpstreamSupportAt

variable {T : SeqDom} {L m₁ R₂ : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

omit [NeZero N] in
/-- **Upstream's support has the collar of the constraints** (`SupportCollar`, the remark after
`def:support`), for `R₂ ≥ 2`: upstream's `retained_support_test_collar`. -/
theorem supportCollar (h : UpstreamSupportAt T L m₁ R₂ X) (hR : 2 ≤ R₂) : SupportCollar T X := by
  obtain ⟨W, hW, rfl⟩ := h.exists_wideCollar
  exact retained_support_test_collar T m₁ R₂ hW hR

end UpstreamSupportAt

/-- **Upstream's `lem:critical-regular` on a support** (Core, l.6724, on a support by
`thm:support`; `CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`).  For
a gauge group with a Lie input, closed and connected, and an odd `L ≥ 3`, there is `m_min` such
that for every `m₁ ≥ m_min` and `R₁` there are `R₃ ≥ R₁`, `c_lc > 0` and `B_lc ≥ 1` with: on every
support satisfying upstream's hypotheses for `M₁ = L^{m₁}` and `R₃`, for data regular with
`ε₁ ≥ 0`, `B_lc ε₁ ≤ c_lc` and `0 ≤ ε₀ ≤ c_lc`, a critical field in `𝔘_W(ε₀) ∩ 𝔙_W(V)` lies in
`𝔘_W(max {B_lc ε₁, ε₀/2})`.  (Upstream also gives `𝔘_W(ε)` for every `ε ≥ B_lc ε₁`; it is not used
here.) -/
theorem exists_supportedCriticalRegular (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ mMin : ℕ, ∀ m₁ R₁ : ℕ, mMin ≤ m₁ → ∃ (R₃ : ℕ) (cLC BLC : ℝ), R₁ ≤ R₃ ∧ 0 < cLC ∧ 1 ≤ BLC ∧
      ∀ ⦃T : SeqDom⦄ ⦃X : Set (Site (SequenceAverages.N0 T))⦄, UpstreamSupportAt T L m₁ R₃ X →
      ∀ (U : SupportedConfig T X N) (V : LBond T → GLN) (ε₀ ε₁ : ℝ), 0 ≤ ε₀ → ε₀ ≤ cLC →
        0 ≤ ε₁ → BLC * ε₁ ≤ cLC → SupportedRegularData T X V ε₁ →
        U ∈ SupportedDataFibre T X V → SupportedCriticalField T hG X U →
        SupportedRegularField T hG X U ε₀ →
          SupportedRegularField T hG X U (max (BLC * ε₁) (ε₀ / 2)) := by
  obtain ⟨mMin, h⟩ :=
    retained_supported_critical_regular_at_least (SeqDom.torus L hodd hL) hG hGc hconn
  refine ⟨mMin, fun m₁ R₁ hm ↦ ?_⟩
  obtain ⟨R₃, cLC, BLC, hR₃, hcLC, hBLC, hup⟩ := h m₁ R₁ hm
  refine ⟨R₃, cLC, BLC, hR₃, hcLC, hBLC, ?_⟩
  rintro T _ ⟨hTL, hTm, hTR, W, hW, rfl⟩ U V ε₀ ε₁ hε₀ hε₀c hε₁ hε₁c hV hU hcrit hreg
  exact (hup T hTL hTm hTR W hW U V ε₀ ε₁ hε₀ hε₀c hε₁ hε₁c hV hU hcrit hreg).1

/-- **Upstream's `thm:minimiser`(i), (i′) on a support** (Core, l.6879, proof l.6887, on a support
by `thm:support`; `CoreLean.RetainedVariational.retained_supported_minimal_orbit`).  For a gauge
group with a Lie input, closed and connected, an odd `L ≥ 3` and every `m_min`, there are
`m₁ ≥ max {m_min, 2}`, `R₂ ≥ 21 L`, `a^v_0`, `a^v_1 > 0` and `B₃ ≥ 1` with: on every support
satisfying upstream's hypotheses for `M₁ = L^{m₁}` and `R₂`, of a sequence with `20 M₁ a_k < ℓ_𝕋`,
for data `V` with values in `G`, regular with `0 ≤ ε₁ ≤ a^v_1`, there is a field in `𝔘_W(B₃ ε₁)`
minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`, the minimal fields are critical, and the critical fields in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` are its gauge transforms by the transformations trivial on `𝐁`
(`RetainedSupportedMinimalOrbitAt`).  (Upstream's further constraints on the constants and its
covering bounds are not used here.) -/
theorem exists_supportedMinimiser (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hodd : Odd L) (hL : 3 ≤ L) (mMin : ℕ) :
    ∃ (m₁ R₂ : ℕ) (aV0 aV1 B₃ : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₂ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      ∀ ⦃T : SeqDom⦄ ⦃X : Set (Site (SequenceAverages.N0 T))⦄, UpstreamSupportAt T L m₁ R₂ X →
      10 * T.L ^ T.mM < T.L ^ T.mT → ∀ V : LBond T → GLN, (∀ c, V c ∈ G.carrier) →
      ∀ ε₁ : ℝ, 0 ≤ ε₁ → ε₁ ≤ aV1 → SupportedRegularData T X V ε₁ →
        RetainedSupportedMinimalOrbitAt hG T X V aV0 (B₃ * ε₁) := by
  obtain ⟨m₁, R₁, _, _, _, _, _, _, _, _, _, _, _, hm, hm₂, hR₁, -, -, -, -, h, -⟩ :=
    retained_supported_minimal_orbit (SeqDom.torus L hodd hL) hG hGc hconn mMin
  obtain ⟨R₂, aV0, aV1, B₃, hR₁₂, -, -, haV1, hB₃, -, -, -, -, -, -, -, -, -, hup⟩ := h
  refine ⟨m₁, R₂, aV0, aV1, B₃, hm, hm₂, hR₁.trans hR₁₂, haV1, hB₃, ?_⟩
  rintro T _ ⟨hTL, hTm, hTR, W, hW, rfl⟩ hT V hVG ε₁ hε₁ hε₁a hV
  exact (hup T hTL hTm hTR hT W hW V hVG ε₁ hε₁ hε₁a hV).orbit hG T W

end WilsonLoop

end CoreLean
