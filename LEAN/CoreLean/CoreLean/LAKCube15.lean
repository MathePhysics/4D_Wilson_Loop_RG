module

public import CoreLean.LAKCube14

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` at the gauges of the charts of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: `KCube_cube_grid` at the gauge
`𝔥 = g.h(q, U, A')`, `Θ = cubeTheta g q U A'` of the cube `□` and `𝔥' = g'.h(q', U', A'')`, `Θ' = cubeTheta g' q' U' A''` of
its image, the gauges being those of charts `c`, `c'` of the two cubes (`g.w = c.w`, `g.h = c.h`), with constants `αg₀`, `αg₁` of their own, the pairs `q`, `q'`
with corresponding configurations on `X̂`, and the forms `𝓗`, `𝓗'` carried on `X̂`: the three forms of `𝖼^{Z_τ}_τ`
correspond at the bonds of `X̂` (`cubeStep_forms_X`) (`KCube_cube_grid_chart`).
* `KCube_cube_grid_chart`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

/-- **`𝖪'_{□'} = 𝖪_□` at the gauges of the charts of corresponding cubes, at a small field** (see the module
documentation). -/
theorem KCube_cube_grid_chart {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct : ℝ, 0 < a ∧ 0 < Cct ∧
    ∀ (G : WGrid) [G.DirFixed] (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
      (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
      {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j α₀ α₁ E₀ κ)
        (T' : OldFamily (S := G.S') (Q.transport G.S' G.hL hmM hmcS) j α₀ α₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k),
        ZoneChart G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hj)
      {β β' : ℕ → ℝ} (hβ : ∀ j, β' j = β j)
      -- the charts and the gauges of the two cubes
      (c : CubeChart Q G.n G.hjk k)
      (c' : CubeChart (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX))
      (q : PairOn (N := N) G.S (cube0 G.S G.n k))
      (q' : PairOn (N := N) G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
      (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
      (hB : ‖CubeChart.B Q G.n G.hjk k q‖ < Q.P.C_d * cubeEps G.S Q)
      (hBl : ∀ d, CubeChart.B Q G.n G.hjk k q d ∈ Gg.lieC)
      {αg₀ αg₁ : ℝ} {xb : Site (SequenceAverages.N0 G.S)} {xb' : Site (SequenceAverages.N0 G.S')}
      (g : CubeGauge Q G.n G.hjk k αg₀ αg₁ xb)
      (g' : CubeGauge (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX) αg₀ αg₁ xb')
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hgw' : ∀ q U A', g'.w q U A' = c'.w q U)
      (hgh : ∀ q U A', g.h q U A' = c.h q) (hgh' : ∀ q U A', g'.h q U A' = c'.h q)
      (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
      (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
      (A' : XBonds G.S (cube0 G.S G.n k) → Mat)
      (A'' : XBonds G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) → Mat)
      -- the forms
      (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
      (hH : ∀ y ∈ G.X, ∀ ν, H' ν (G.τ.map y) = H ν y)
      {Uf : Config N (SequenceAverages.N0 G.S)} {βd η γ₀ : ℝ}
      (hFS : CubeFieldSmall Gg G.S G.n k Uf βd η H)
      (hGS : CubeGaugeSmall Gg G.S G.n k (cubeTheta g q U A') (g.h q U A') γ₀)
      (hΘC' : ∀ x ∈ fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)), cubeTheta g' q' U' A'' x ∈ Gg.complexified)
      (hhl' : ∀ μ x, g'.h q' U' A'' μ x ∈ Gg.lieC) (hHl' : ∀ μ x, H' μ x ∈ Gg.lieC)
      (hη : 0 < η) (hC1 : Cct * (η + γ₀) ≤ 1) (hC2 : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁),
      KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n)
          ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' (g'.h q' U' A'') (cubeTheta g' q' U' A'') H' =
        KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ (g.h q U A') (cubeTheta g q U A') H := by
  obtain ⟨a, Cct, ha, hCct, hK⟩ := KCube_cube_grid (hG := hG) hGc hconn R₀ P₀ hP₀
  refine ⟨a, Cct, ha, hCct, ?_⟩
  intro G _ hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt hR27 hΩ2 hL15 Q hmcS
    hSL hSame hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' β β' hβ c c' q q' hU hB hBl αg₀ αg₁ xb xb' g g' hgw hgw'
    hgh hgh' U U' A' A'' H H' hH Uf βd η γ₀ hFS hGS hΘC' hhl' hHl' hη hC1 hC2
  refine hK G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hR27 hΩ2 hL15 Q hmcS
    hSL hSame hϱ hM hβd hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' hβ _ _ H _ _ H' (fun μ x hx hx' => ?_) hFS hGS hΘC'
    hhl' hHl' hη hC1 hC2
  obtain ⟨e1, e2, e3⟩ := cubeStep_forms_X hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hsub hkX Q hmcS q q'
    hU hGc P₀ hP₀ hSame c c' hB hBl hk hk' g g' hgw hgw' U U' A' A'' H H' hH hx μ hx'
  refine ⟨?_, e2, e3⟩
  rw [hgh, hgh']
  exact e1

end WGrid
end GridMaps
end CoreLean
