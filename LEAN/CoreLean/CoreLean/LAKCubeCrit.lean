module

public import CoreLean.LACubeHolo
public import CoreLean.LAKCubeV
public import CoreLean.LACritPair
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # `𝖪_□` at two representatives for an arbitrary field of the cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair". `KCube_rep_v_field`: the statement
`KCube_rep_v` for the data of a cube with an arbitrary field `𝓗` with values in `𝔤^c` and the bounds `eq:cube-field`
(the field is a datum of `CubeTermsData`, the gauge `𝔥` and the transformation `Θ` are not), with the field read through
the projection onto `𝔤^c` as in the functions of the constituents (`consKfP`): for such `𝓗` the projection fixes `𝓗` and
`Ad_u𝓗`, `u ∈ G^c`.
* `KCube_rep_v_field`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`𝖪_□` at two representatives for an arbitrary field of the cube** (see the module documentation). -/
theorem KCube_rep_v_field (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (H : Form1 N (SequenceAverages.N0 D.S)) (η : ℝ) (hη : 0 < η) (hHl : ∀ μ x, H μ x ∈ G.lieC)
      (hH : FieldBounds D.S (cube4 D.S D.m D.k) D.m (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J)) D.Q.βd η H),
      Cct * (η + D.γ₀) ≤ 1 → 1 ≤ (D.S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ (u : Site (SequenceAverages.N0 D.S) → Matˣ) (U' : SupportedConfig D.S (fineSet D.S (cube0 D.S D.m D.k)) N)
      (A'' : XBonds D.S (cube0 D.S D.m D.k) → Mat), (∀ x, u x ∈ G.complexified) →
      CubePairRep D.Q (D.m + 1) D.hm (cube0 D.S D.m D.k) D.α₀' D.α₁'
        (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'' →
    GoodConst G (u (baseSite D.S D.m D.k)) →
      KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ
          (D.g.h (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'')
          (cubeTheta D.g (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'') (formProj hG (AdF1 u H)) =
        KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ (formProj hG H) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hV⟩ := KCube_rep_v G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro D n hn hR hΩ hL OD hDm hgood hDζ E β cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH hC1 hC2 u U' A''
    hu hq' hgc
  have hAdl : ∀ μ x, AdF1 u H μ x ∈ G.lieC := fun μ x => GaugeGroup.Ad_mem_lieC hG (hu x) (hHl μ x)
  rw [formProj_of_mem hG hAdl, formProj_of_mem hG hHl]
  exact hV { D with H := H, η := η, hη := hη, hHl := hHl, hH := hH } hn hR hΩ hL OD hDm hgood hDζ E β cZ hα₀ hα₁ hα₀a
    hα₁a T hET hC1 hC2 u U' A'' hu hq' hgc

end RetainedSmallField
end CoreLean
