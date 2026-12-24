module

public import CoreLean.RetainedDerivedMinimiser

@[expose] public section

/-! # `lem:layer-pair`(i), P3B12: the constants of `def:derived-minimiser` with the orbit clause

`DerivedConstants` records only the uniform theorem of `lem:support-moved-minimiser`. `DerivedConstants.Good` adds the
facts which `retained_support_moved_minimiser` proves together with it: the orbit of the minimal configurations
(`thm:minimiser`(ii) on a support, via `thm:support`) for regular data with `ε ≤ a^v_1`, and the bounds of the
constants. `derivedConstants_exist_good` is `derivedConstants_exist` with these facts (FINDINGS, 9 Dec 2026, 19:58).
* `DerivedConstants.Good`, `derivedConstants_exist_good`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constants with the orbit clause** (see the module documentation). -/
def DerivedConstants.Good {hG : G.LieInput} {L : ℕ} (P : DerivedConstants hG L) : Prop :=
  2 ≤ P.m₁ ∧ 21 * L ≤ P.R₁ ∧ L * (20 + 5 * P.R₁) + 6 ≤ P.R₂ ∧ 0 < P.aV0 ∧ 0 < P.aV1 ∧ 1 ≤ P.B₃ ∧
    ∀ S : SeqDom, S.L = L → S.mM = P.m₁ → P.R₂ ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S P.m₁ P.R₂ W →
      ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ P.aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V P.aV0 (P.B₃ * ε)

/-- **The constants exist with the orbit clause**, for every `C_d ≥ 1`, `C'_d > 0`, and exponent `β_b ∈ (0, 1)`. -/
theorem derivedConstants_exist_good (R : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) {C_d C_d' : ℝ} (hC_d : 1 ≤ C_d)
    (hC_d' : 0 < C_d') {βb : ℝ} (hβb : 0 < βb) (hβb' : βb < 1) :
    ∃ P : DerivedConstants hG R.L, P.C_d = C_d ∧ P.C_d' = C_d' ∧ P.βb = βb ∧ mMin ≤ P.m₁ ∧ P.Good := by
  obtain ⟨m₁, R₁, R₂, aV0, aV1, B₃, δMax, hm, hm₂, hR₁, hR₂, haV0, haV1, hB₃, -, hOrb, -, hU⟩ :=
    retained_support_moved_minimiser R hG hGc hconn mMin hC_d hC_d' hβb hβb'
  obtain ⟨aV1', Cmm, B₆, B₆', δ, ϱ, haV1', haV1'', hB₆, hB₆', hCmm, hδ, hδ', hUniform⟩ := hU
  exact ⟨⟨m₁, R₁, R₂, aV0, aV1, B₃, C_d, C_d', δMax, aV1', Cmm, B₆, B₆', δ, ϱ, βb, hC_d, hC_d', haV1', haV1'',
    hB₆, hB₆', hCmm, hδ, hδ', hβb, hβb', hUniform⟩, rfl, rfl, rfl, hm, hm₂, hR₁, hR₂, haV0, haV1, hB₃, hOrb⟩

end CoreLean.RetainedSmallField

end
