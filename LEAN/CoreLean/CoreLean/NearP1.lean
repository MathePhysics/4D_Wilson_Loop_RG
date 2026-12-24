module

public import CoreLean.NearCubeGeom
public import CoreLean.NearStep6

@[expose] public section

/-! # `prop:near-pairs`, "The plaquettes and the current at `τ = 1`"

"The data of `e^{ia₀𝔥} = 𝐔₀^{w_cg}` … on `𝖲_j` are `e^{iB(0)}`. … so that `e^{ia₀𝐡₁} = 𝐔₀^{θ}` with `θ = m w_cg` …
`|P₁(p)| ⩽ (1 + ½b)²(1 + 2b)α'₀(a₀/a_{n+1})²`, `a_{n+1}³‖J(e^{ia₀𝐡₁})‖ ⩽ (1 + 4b)α'₀`, the Hilbert–Schmidt norm
satisfying `|gYg^{−1}| ⩽ ‖g‖‖g^{−1}‖|Y|`."

With the data `B_j` of `e^{ia₀𝔥}` on `𝖲_j` (`nearBj`), step 6 (`near_theta`) gives `e^{ia₀𝓗(B_j)} = 𝐔₀^θ` on the bonds of
`□₀` with `θ = m w` and `‖m^{±1}‖ ⩽ (1 + Cβ)³`; the gauge of the cube factors as `w = w_r w_c` with `w_r ∈ G`,
`‖w_c − id‖ ⩽ ε'`; `theta_transfer_bound` carries the bounds of the derived configuration `𝐔₀` of the representative
(`def:pair-space`(iv) at the order `n + 1` on `□₀`, which hold on `□₀^{∼−2} ⊃ □^{∼3} ⊃ □^{∼2}`, `cube3_subset_tildeNeg`)
to `e^{ia₀𝓗(B_j)}` with the factor `(1 + Cβ)⁶(1 + ε')(1 − ε')^{−1}`.
* `near_P1`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative RetainedAdmissiblePair StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **The plaquettes and the current of `e^{ia₀𝓗(B_j)}` on `□^{∼2}`** (see the module documentation). -/
theorem near_P1 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r cs C : ℝ, 0 < r ∧ 0 < cs ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k),
      j ≤ n + 1 → ∀ (c : NearChart S Q n k j hj) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
      (J A' : XBonds S (cube0 S n k) → Mat) {α₀' α₁' : ℝ},
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      ‖CubeChart.B Q n hn k (cubeMkPair n k A' U J)‖ < r →
      (∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A' U J) cb ∈ G.lieC) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (c₀.w (cubeMkPair n k A' U J) U) μ x =
          expU ((Complex.I * aC S) • c₀.h (cubeMkPair n k A' U J) μ x)) →
    ∀ β : ℝ, 0 < β → β ≤ cs →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (c₀.h (cubeMkPair n k A' U J)) ≤ β →
    ∀ (wr wc : Site (SequenceAverages.N0 S) → GLN) (ε' : ℝ), 0 ≤ ε' → ε' < 1 → (∀ x, wr x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), c₀.w (cubeMkPair n k A' U J) U x = wr x * wc x ∧
        ‖((wc x : GLN) : Mat) - 1‖ ≤ ε') →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube2 S n k)) μ ν x →
        hs ((plaq (nearE (S := S) c (nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J)))) μ ν x :
          Mat) - 1) ≤
          (1 + C * β) ^ 3 * (1 + C * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) * (α₀' * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ∧
      (∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
        sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG
          (nearE (S := S) c (nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J)))) μ x‖ ≤
          (1 + C * β) ^ 3 * (1 + C * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) * α₀') := by
  obtain ⟨r, cs, C, hr, hcs, hC, h6⟩ := near_theta G hG hGc hconn R₀ P₀ hP₀
  refine ⟨r, cs, C, hr, hcs, hC, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k c₀ j hj hjn c U J A' α₀' α₁' hrep hBr hBl hgauge β hβ hβcs hland wr wc ε' hε'0
    hε' hwr hw
  obtain ⟨θ, m, hθc, hid, hθm, hmb⟩ := h6 S Q hSL hSame hϱ hM n hn k c₀ hj hjn c U J A' hrep.real_mem hrep.form_mem
    hBr hBl hgauge β hβ hβcs hland
  have hT := theta_transfer_bound (aC S) hG
    (nearE (S := S) c (nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J))))
    (cubeDerived Q n hn k (cubeMkPair n k A' U J) U) θ m (c₀.w (cubeMkPair n k A' U J) U) wr wc
    (fineSet S (cube0 S n k)) hθc hid hθm (fun x hx => (hw x hx).1) hwr (K := (1 + C * β) ^ 3) hmb hε'
    (fun x hx => (hw x hx).2)
  have hK0 : 0 ≤ (1 + C * β) ^ 3 * (1 + C * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) := by
    have : 0 < 1 - ε' := by linarith only [hε']
    positivity
  -- `□^{∼2} ⊂ □₀` and `□^{∼2} ⊂ □₀^{∼−2}`
  have h20 : fineSet S (cube2 S n k) ⊆ fineSet S (cube0 S n k) := fun x hx =>
    tildeIter_mono S _ _ (by norm_num : 2 ≤ 5) hx
  have h2N : fineSet S (cube2 S n k) ⊆
      fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (n + 1 - 1)) 2 (cube0 S n k)) := fun x hx => by
    rw [Nat.add_sub_cancel]
    exact cube3_subset_tildeNeg S (by omega) k (tildeIter_mono S _ _ (by norm_num : 2 ≤ 3) hx)
  refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨p0, p1, p2, p3⟩ := hP
    have h1 := hT.1 μ ν x ⟨h20 p0, h20 p1, h20 p2, h20 p3⟩
    have h2 := hrep.derived_plaq μ ν x hμν ⟨h2N p0, h2N p1, h2N p2, h2N p3⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  · have hsix : SupportCont.Six (PlaqIn (fineSet S (cube0 S n k))) μ x := fun ν hν => by
      obtain ⟨⟨a0', a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ := hx ν hν
      exact ⟨⟨h20 a0', h20 a1, h20 a2, h20 a3⟩, ⟨h20 b0, h20 b1, h20 b2, h20 b3⟩⟩
    have h1 := hT.2 μ x hsix
    -- the bond `(x, x + e_μ)` lies in `□^{∼2}`
    obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := by
      by_cases h : μ = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, fun e => h e.symm⟩
    obtain ⟨⟨a0', -, a2, -⟩, -⟩ := hx ν hν
    have hb : x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (n + 1 - 1)) 2 (cube0 S n k))) μ :=
      ⟨h2N a0', h2N a2⟩
    have h2 := hrep.derived_current μ x hb
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
    calc sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG
          (nearE (S := S) c (nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J)))) μ x‖
        ≤ sp S.L S.k (n + 1) ^ 3 * ((1 + C * β) ^ 3 * (1 + C * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) *
            ‖current (aC S) hG (cubeDerived Q n hn k (cubeMkPair n k A' U J) U) μ x‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + C * β) ^ 3 * (1 + C * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) *
            (sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG (cubeDerived Q n hn k (cubeMkPair n k A' U J) U) μ x‖) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK0

end RetainedSmallField
end CoreLean

end
