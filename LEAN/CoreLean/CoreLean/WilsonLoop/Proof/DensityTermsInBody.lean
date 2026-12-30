module

public import CoreLean.WilsonLoop.Proof.FrameCoefficientBound
public import CoreLean.WilsonLoop.Proof.FrameFirstFamily
public import CoreLean.WilsonLoop.Proof.TermsInBody

/-!
# The regular terms and the `𝐑`-terms of a density of the construction in the body of a component

Core (`BALABAN_CORE.tex`), `prop:lumped-real` and `lem:component-cost`, "The terms of the label", for a term of a density of the construction (`StepFrame.IsStepDensity`): the conditions of `StepFrame.exists_norm_termsIn_le` on the families and on their coefficients are those of the density. The
reference length of the coefficients is at least `32 M a_k`, as in `thm:step-density`.

* `StepFrame.IsStepDensity.exists_norm_termsIn_le`: the statement.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The regular terms and the `𝐑`-terms of a term of a density in a set** (Core `prop:lumped-real`, "The terms attached to `Z`"; `lem:component-cost`, "The terms of the label"): at a configuration which reads them they are together at most the sum over the layers in the set with the weights of
`𝖤_n`. The numbers `ᾱ`, `τ`, and `B` depend on the constants of the construction, not on the cube system or the density. -/
theorem StepFrame.IsStepDensity.exists_norm_termsIn_le (hsimple : G.IsSimple) (R₀ : SeqDom) (hL : 49 ≤ R₀.L) {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ → ∃ m₀ : ℕ,
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ R₀.L ^ mc → m₀ ≤ eM →
    ∀ {ᾱ₀ ᾱ₁ κ E₀ : ℝ}, 0 < ᾱ₀ → 0 < ᾱ₁ → polarisationKappa ≤ κ → kappaC + 1 ≤ κ → 0 < E₀ → ∀ (ref : RefNumbers), ((R₀.L : ℝ) ^ eM)⁻¹ ≤ ref.δ₆ → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr →
    ∃ (ᾱ τ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ 0 < τ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG → Φ.Pd.HasNumbers P₀ βd Br mc →
        Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → 27 ≤ Φ.R₁ → Φ.c.κ = κ → Φ.c.ᾱ₀ = ᾱ₀ → Φ.c.ᾱ₁ = ᾱ₁ → Φ.c.E₀ = E₀ → Φ.ref = ref → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ →
        (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ → (∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ F, Φ.Sp.regularPairs Φ.c j hj F = pairSpace Φ.Pd j ((C.pi j hj).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) →
        32 * (C.M : ℝ) ≤ Φ.ℓr → Φ.ℓr ≤ ellT C.L C.mT →
      ∀ {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G n}, Φ.IsStepDensity Rf ϱ → (∀ i ≤ n, 24 ≤ C.R i) → (∀ i ≤ n, Φ.D₀.toSeqDom.Ω i = Set.univ) →
        (∀ i ≤ n, 0 < Φ.ρ.ρ₁ i ∧ Φ.ρ.ρ₁ i ≤ τ ∧ Φ.ρ.ρ₁ i ≤ τ * Φ.c.ᾱ₀ ∧ Φ.ρ.ρ₁ i ≤ Φ.c.ᾱ₁ ∧ Φ.ρ.ρ₀ i ≤ CJ * Φ.c.ᾱ₀ ∧ cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1 ∧ 0 < Φ.c.Ec i) →
      ∀ ℓ, (ϱ.term ℓ).label.Separated → ∀ {Y : Finset (Site C.size)} {U : GField G C.size}, Φ.ReadsTermsIn (ϱ.term ℓ).label (ϱ.term ℓ).action Y ᾱ U → ∀ β' ∈ Set.Ioc 0 βd,
        ‖(ϱ.term ℓ).action.regularPartIn ϱ.couplings (ϱ.term ℓ).label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig + (ϱ.term ℓ).action.rPartIn (ϱ.term ℓ).label (C.spacing 0 : ℂ) Φ.c.hG Y U.toConfig‖ ≤
          ∑ i : Fin n, B β' * (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * ((ϱ.term ℓ).layerCount (i + 1) ((ϱ.term ℓ).label.succ_le_k i) Y : ℝ) := by
  obtain ⟨Mc, H⟩ := StepFrame.exists_norm_termsIn_le (G := G) hsimple R₀ hL hLh hh
  obtain ⟨m₁, Hcov⟩ := StepFrame.exists_isCovariantFamily (G := G) (by omega : 28 ≤ R₀.L) hLh hh
  refine ⟨Mc, fun {P₀} hP₀ hpg => ?_⟩
  obtain ⟨m₂, H⟩ := H hP₀ hpg
  refine ⟨max m₁ m₂, fun {βd} hβd Br mc eM hMc hm {ᾱ₀ ᾱ₁ κ E₀} hᾱ₀ hᾱ₁ hκ hκ1 hE₀ ref href CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hδ : 0 ≤ ref.δ₆ := (inv_nonneg.2 (pow_pos hL0 _).le).trans href
  obtain ⟨Cβ, hCβ, hcoeff⟩ := StepFrame.exists_abs_coefficient_le G.lieInput_of_compactSpace (hsimple.simpleLie _) R₀ hP₀ eM ref hδ hᾱ₀ hᾱ₁
  obtain ⟨K₉, hK₉⟩ : ∃ K₉ : ℝ, K₉ = N * (ref.Cs * ((R₀.L : ℝ) ^ eM) ^ 6 * Cover.polC9 ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ᾱ₀ ᾱ₁ 1 ((R₀.L : ℝ) ^ eM)) := ⟨_, rfl⟩
  obtain ⟨ᾱ, τ, B, hᾱ, hτ, hB, H⟩ := H hβd Br mc eM hMc ((le_max_right _ _).trans hm) hᾱ₀ hᾱ₁ hκ hκ1 hE₀ K₉ CJ cρ cr Cβ hCJ hcρ hcρ1 hcr hCβ
  refine ⟨ᾱ, τ, B, hᾱ, hτ, hB, ?_⟩
  intro C hCL hCe Φ hcl hK hPn hϱ hM hR₁ hΦκ hΦ₀ hΦ₁ hΦE hΦr hΦJ hΦc h0 hmono hreg hℓ₁ hℓ₂ n Rf ϱ hϱd hR hΩ hrad ℓ hs Y U hU β' hβ'
  have hP := hPn.sameNumbers
  have hCM : (C.M : ℝ) = (R₀.L : ℝ) ^ eM := by
    rw [← hCL, ← hCe]
    exact Nat.cast_pow _ _
  have hκp : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := by
    have h1 := hκ
    rw [polarisationKappa] at h1
    linarith only [h1]
  have hCL0 : (0 : ℝ) < C.L := hCL ▸ hL0
  have hM0 : (0 : ℝ) < C.M := hCM ▸ pow_pos hL0 _
  obtain ⟨P₁, hP₁, hPS, hβ₁⟩ : ∃ P₁ : DerivedConstants Φ.Pd.setting.hG C.L, P₁.Good ∧ Φ.Pd.setting.consts.SameNumbers P₁ ∧ P₀.βb = P₁.βb := by
    have key : ∀ {L' : ℕ} (_ : L' = R₀.L) (Q : DerivedConstants Φ.Pd.setting.hG L'), Q.SameNumbers P₀ → ∃ P₁ : DerivedConstants Φ.Pd.setting.hG L', P₁.Good ∧ Q.SameNumbers P₁ ∧ P₀.βb = P₁.βb := by
      rintro L' rfl Q hQ
      exact ⟨P₀, hP₀, hQ, rfl⟩
    exact key hCL Φ.Pd.setting.consts hP
  refine H C hCL hCe Φ hcl hK hPn hP hϱ hM hR₁ hΦκ hΦ₀ hΦ₁ hΦJ hΦc h0 hmono (ϱ.term ℓ) (ϱ.term ℓ).formation hs hR hΩ (fun i hi => (hrad i hi).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
      h.imp_right fun h => h.imp_right le_of_lt) (ϱ.term ℓ).action ϱ.couplings (ℓr := (C.L : ℝ) ^ C.k * Φ.ℓr) ?_ ?_ (fun j => ?_) (fun j hj h1 h2 => hϱd.isDensity.regularC j hj h1 h2) (fun j hj h1 h2 => ?_) hU β' hβ'
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hℓ₁ (pow_pos hCL0 _).le
  · refine (mul_le_mul_of_nonneg_left hℓ₂ (pow_pos hCL0 _).le).trans_eq ?_
    show (C.L : ℝ) ^ C.k * (2 * (C.L : ℝ) ^ C.mT) = ((2 * C.L ^ (C.mT + C.k) : ℕ) : ℝ)
    push_cast
    ring
  · have hjn : (j : ℕ) + 1 ≤ n := j.2
    have hj := (ϱ.term ℓ).label.succ_le_k j
    have e1 : Φ.Sp.regularPairs Φ.c (j + 1) hj = fun X => pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ := funext fun X => hreg (j + 1) hj (Nat.succ_pos _) X
    have h1 := hϱd.isDensity.regular (j + 1) hj (Nat.succ_pos _) hjn
    have h2 := hϱd.isDensity.regular_sum (j + 1) hj (Nat.succ_pos _) hjn
    have h3 := hϱd.coefficient (j + 1) hjn (Nat.succ_pos _)
    have h4 := hϱd.coefficientC (j + 1) hjn (Nat.succ_pos _)
    rw [e1] at h1 h2
    have h5 := Hcov hP₀ hpg C hCL (hCe ▸ (le_max_left _ _).trans hm) Φ hP (hPn.βd_eq.trans_le hβd) hK (hΦ₀ ▸ hᾱ₀) (hΦ₁ ▸ hᾱ₁) h1 h2
    have h6 := StepFrame.IsCoefficient.isRefCoeff hsimple hP₁ hPS ((hPn.βd_eq.trans_le hβd).trans_eq hβ₁) (by omega) hK (by rw [hCM, hΦr]; exact href) (hΦE ▸ hE₀) (hΦ₀ ▸ hᾱ₀) (hΦ₁ ▸ hᾱ₁) (hΦκ ▸ hκp) h1 h5 h3
    have hc := fun {E' : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₁ β : ℝ} (h7 : 0 < E₁) (h8 : Φ.IsCoefficient E' E₁ β (j + 1) hj) => hcoeff C hCL hCe Φ hP hϱ hM
      ((hPn.βd_eq.trans_le hβd).trans_eq hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm) hΦr hΦ₀ hΦ₁ ((by positivity : (0 : ℝ) ≤ 32 * C.M).trans hℓ₁) (hΦκ ▸ hκp) (Nat.succ_pos _) h7 h8
    rw [hΦ₀, hΦ₁, hΦE, hΦκ] at h1
    rw [hΦr, hCM, hΦ₀, hΦ₁, hΦE, ← hK₉] at h6
    exact ⟨h1, h5, (hϱd.isDensity.term ℓ).cutoff (j + 1) hj (Nat.succ_pos _) hjn, h6, hΦE ▸ hc (hΦE ▸ hE₀) h3, hc (hrad _ hjn).2.2.2.2.2.2.2.2 h4⟩
  · rw [hϱd.rTerms_eq ℓ j hj h1 h2]
    exact hϱd.rFamilies j hj h1 h2

end CoreLean.WilsonLoop

end
