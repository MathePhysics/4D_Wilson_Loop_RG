module

public import CoreLean.PropagatorsCorAnalyticWide
public import CoreLean.PropagatorsCorCovariance
public import CoreLean.PropagatorsCorPhysicalAssembly

@[expose] public section

/-! The conclusions of the propagator theorem on the retained spaces. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SFBounds SequenceAverages SequenceIndex SequenceOperators
  PairConcrete CompressedInverse ConcretePairing BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "valid" => fun _ : Matˣ => True
local notation "F" => Form0 N (SequenceAverages.N0 S)
local notation "J" => Form1 N (SequenceAverages.N0 S)

/-- Symmetry and strict positivity of the operators at a real gauge field. -/
def RetainedPropagatorPositivity {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let Δ₀ := DeltaP S valid logM U 1
  let G₀ := Gp S hG valid logM U 1 D
  let M := Mop G₀ (Qpseq S valid logM U) (QpseqStar S valid logM U)
  let P₁ := piF1 hG D
  let Δ₁ := DeltaAD S hG valid logM U 1 D (aC_ne S)
  let G₁ := cinv P₁ Δ₁
  (∀ f g, pairForm0 (aC S) (Δ₀ f) g = pairForm0 (aC S) f (Δ₀ g) ∧
    pairForm0 (aC S) (G₀ f) g = pairForm0 (aC S) f (G₀ g)) ∧
  (∀ μ ν, pairB S N (M μ) ν = pairB S N μ (M ν)) ∧
  (∀ f g, P₁ f = f → P₁ g = g → pairForm1 (aC S) (Δ₁ f) g = pairForm1 (aC S) f (Δ₁ g) ∧
    pairForm1 (aC S) (G₁ f) g = pairForm1 (aC S) f (G₁ g)) ∧
  (∀ f, piF0 hG D f = f → (∀ x, f x ∈ G.lie) → f ≠ 0 →
    0 < (pairForm0 (aC S) (Δ₀ f) f).re ∧ 0 < (pairForm0 (aC S) (G₀ f) f).re) ∧
  (∀ μ, piB S hG D μ = μ → (∀ b, μ b ∈ G.lie) → μ ≠ 0 → 0 < (pairB S N (M μ) μ).re) ∧
  ∀ f, P₁ f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
    0 < (pairForm1 (aC S) (G₁ f) f).re ∧ 0 < (pairForm1 (aC S) (Δ₁ f) f).re

/-- Clause (ii) on the physical operators, including the complementary projection. -/
def RetainedPropagatorAnalyticity {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (A : J) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V (p : J) := AverageHolo.moveC U (truncD S D p)
  (∀ f : F, AnalyticAt ℂ (fun p => Gp S hG valid logM (V p) 1 D f) A) ∧
  (∀ μ : BPt S → Mat, AnalyticAt ℂ (fun p => blockInvD S hG valid logM (V p) 1 D μ) A) ∧
  (∀ f : F, AnalyticAt ℂ (fun p => PsD S hG valid logM (V p) 1 D f) A) ∧
  (∀ f : F, AnalyticAt ℂ (fun p => RsD S hG valid logM (V p) 1 D f) A) ∧
  (∀ j : J, AnalyticAt ℂ (fun p => GsD S hG valid logM (V p) 1 D (aC_ne S) j) A)

/-- Gauge conjugation of the operators of clause (iii). -/
def RetainedPropagatorCovariance {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
  let D := S.ef ⁻¹' ΩD
  let V' := V.gauge u
  let T₀ := SFCov.AdL0 S u
  let T₁ := SFCov.AdL1 S u
  let T_B := SFCov.AdLB S u
  (∀ f : F, Gp S hG valid logM V' 1 D (T₀ f) = T₀ (Gp S hG valid logM V 1 D f)) ∧
  (∀ μ : BPt S → Mat, blockInvD S hG valid logM V' 1 D (T_B μ) =
    T_B (blockInvD S hG valid logM V 1 D μ)) ∧
  (∀ f : F, PsD S hG valid logM V' 1 D (T₀ f) = T₀ (PsD S hG valid logM V 1 D f)) ∧
  (∀ f : F, RsD S hG valid logM V' 1 D (T₀ f) = T₀ (RsD S hG valid logM V 1 D f)) ∧
  (∀ j : J, GsD S hG valid logM V' 1 D (aC_ne S) (T₁ j) =
    T₁ (GsD S hG valid logM V 1 D (aC_ne S) j)) ∧
  DeltaP S valid logM V' 1 * T₀ = T₀ * DeltaP S valid logM V 1 ∧
  DeltaAD S hG valid logM V' 1 D (aC_ne S) * T₁ =
    T₁ * DeltaAD S hG valid logM V 1 D (aC_ne S)

/-- The conclusions of the propagator theorem, with the same physical
operators in the wide-field and gauge-trivial alternatives. -/
structure RetainedPropagatorConclusion {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (A : J)
    (r β₀ ε B₀ Bβ B'₀ B'β : ℝ) : Prop where
  invertible : RetainedPropagatorInvertible hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A))
  positive : RetainedPropagatorPositivity hG ΩD U
  analytic : RetainedPropagatorAnalyticity hG ΩD U A
  covariant : RetainedPropagatorCovariance hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A))
  bounds : PhysicalPropagatorBounds hG ΩD U (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A))
    r β₀ ε B₀ Bβ B'₀ B'β

/-- The two-alternative propagator theorem in the retained model.
The grid hypothesis belongs to the wide-field walk alternative. -/
def RetainedPropagatorTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (c₄ : ℝ) : Prop :=
  ∃ m_sf mW R₁ : ℕ, 2 ≤ m_sf ∧ m_sf ≤ mW ∧ 10 ≤ L ^ mW ∧ 21 * L ≤ R₁ ∧
    ∃ a r B₀ : ℝ, 0 < a ∧ a ≤ 1 / (32 * (L : ℝ)) ∧
      a ≤ c₄ / (30 * Real.sqrt N * (L : ℝ) ^ 5) ∧ 0 < r ∧ 0 ≤ B₀ ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
    ∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
      0 ≤ Bβ β₀ ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β₀ ∧
      ∀ S : SeqDom, S.L = L → R₁ ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
        ((mW ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
          (m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedPropagatorConclusion hG ΩD U A r β₀ ε B₀ (Bβ β₀) (Bmix ε 0) (Bmix ε β₀)
-- Combine the thresholds of existence, positivity, holomorphy and the physical estimates.
/-- The wide-field branch of the retained propagator theorem. All
conclusions use the same regularity and size thresholds. -/
theorem retained_propagators_of_wide_regular (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, ∃ aW r B₀ : ℝ, 0 < aW ∧ aW ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧
      0 ≤ B₀ ∧ B_base ≤ B₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U →
          S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW →
          RetainedPropagatorConclusion hG ΩD U A r β₀ ε B₀ Bβ B'₀ B'β := by
  obtain ⟨mB, aB, r, B₀, haB, haBsf, hr, hrδ, hB₀, hBase, hBounds⟩ :=
    physical_propagator_bounds_of_wide_regular R G hGc hG hconn (B_base := B_base) hCn ha_sf hδ_base
  obtain ⟨mA, aA, haA, _, hAnalytic⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn R.L R.three_le_L ha_sf
  obtain ⟨mP, aP, haP, hPositive⟩ :=
    retained_propagators_positive_of_wide_gauge G hGc hG hconn R.L R.three_le_L
  obtain ⟨aC, haC, hCovariant⟩ :=
    retained_propagators_covariant_of_wide_regular G hGc hG hconn R.L R.three_le_L
  let mW := max mB (max mA (max mP 5))
  let aW := min aB (min aA (min aP aC))
  refine ⟨mW, aW, r, B₀, lt_min haB (lt_min haA (lt_min haP haC)),
    (min_le_left _ _).trans haBsf, hr, hrδ, hB₀, hBase, ?_⟩
  intro β₀ hβ₀ hβ₁
  obtain ⟨Bβ, hBβ, hε⟩ := hBounds β₀ hβ₀ hβ₁
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε₀ hε₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hB⟩ := hε ε hε₀ hε₁
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hm hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall
  obtain ⟨hmB, hmA, hmP, hm₅⟩ := (show mB ≤ S.mM ∧ mA ≤ S.mM ∧ mP ≤ S.mM ∧ 5 ≤ S.mM from
    by simpa only [mW, max_le_iff] using hm)
  obtain ⟨hSmallB, hSmallA, hSmallP, hSmallC⟩ :=
    (show (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aB ∧ (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aA ∧
       (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aP ∧ (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aC from
      by simpa only [aW, le_min_iff] using hSmall)
  have he : max 0 (0 + 4) ≤ S.mM - 1 := by omega
  have heM : S.mM - 1 + 1 ≤ S.mM := by omega
  obtain ⟨_, _, _, _, hM, hR₁₂, _, hn, _⟩ :=
    retained_walk_product_geometry S 0 0 (S.mM - 1) he heM hR hTor
  obtain ⟨hUnit, hPhysical⟩ := hB S hSL hmB hR hTor hM hR₁₂ (hGrid hM hR₁₂) hWide
    U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmallB
  have hPos := hPositive S hSL hmP hR hTor ΩD hGrid hWide U hU α₀ hα₀ hReg
    ((le_add_of_nonneg_right hα₁).trans hSmallP)
  refine ⟨hUnit, hPos.2.2.2, ?_, ?_, hPhysical⟩
  · exact hAnalytic S hSL hmA hR hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmallA
  · exact hCovariant S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmallC

end CoreLean.WalkLocal
