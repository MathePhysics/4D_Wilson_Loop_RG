module

public import CoreLean.DomainPair13
public import CoreLean.LASpaceChart
public import CoreLean.LAStepTop

@[expose] public section

/-! # The datum of a representative of (ii) at the step

BALABAN_CORE.tex, `prop:localised-action`(ii) with `lem:domain-pair`(i): a representative of the space of `Z` with the
forms of its second entry gives a datum `SpaceChoice` for every union `Y ⊂ Z` of cubes of `π_n`, with the same real part and
the same forms.
* `exists_spaceChoice` : the datum with prescribed `U`, `A'`, `K`, `ψ`, `p`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The datum of a representative with prescribed parts** (see the module documentation). -/
theorem exists_spaceChoice (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdp : ℝ, 0 < cdp ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      ∀ (hn : n < S.k) (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM), 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (Z Y : Set (Tor (ellT S.L S.mT))), Y ⊆ Z → Y ⊆ S.Ω (n + 1) → IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdp →
    ∀ (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) (A' : XBonds S Z → Mat)
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
      PairSpaceRep Q (n + 1) Z α₀ α₁ α₀ q U A' →
      (∀ B : CoverGridBox, PairBox S Z (n + 1) B →
        WalkFamilies.BoxGaugeG G S (supportedConfigValue S (fineSet S Z) U) (n + 1) B
          (boxSide S (n + 1) B / sp S.L S.k (n + 1) * Q.Br * α₀)) →
      DivergenceFormsOn S hG Q.βd Z (supportedConfigValue S (fineSet S Z) U) (n + 1) α₀ (formValue S Z q.2) K ψ p →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      ∃ c : SpaceChoice hG S n Q hn hmc hRS Y q α₀ α₁, c.Ux = U ∧ c.A'X = A' ∧ c.K = K ∧ c.ψ = ψ ∧ c.p = p := by
  obtain ⟨cdp, _, hcdp, -, H⟩ := domainPair_i_ii_v G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdp, hcdp, ?_⟩
  intro S n Q hSL hSame hϱ hn hRS hmc hMQ Z Y hYZ hYΩ hY α₀ α₁ hα₀ hα₁ hsm q U A' K ψ p hrep hbox hdiv hskew
  obtain ⟨d⟩ := spaceChart_of_univ Q hn hmc hRS hYΩ (supportedConfigValue S (fineSet S Z) U) (pairConfig S q)
    (H S n Q hSL hSame hϱ hn hRS hmc hMQ Z Y hYZ hY α₀ α₁ hα₀ hα₁ hsm q U A' hrep).1.1
  exact ⟨⟨U, A', hrep, hbox, K, ψ, p, hdiv, hskew, d⟩, rfl, rfl, rfl, rfl, rfl⟩

end RetainedUnit
end CoreLean
