module

public import CoreLean.BoxData2
public import CoreLean.NearPartLocal

@[expose] public section

/-! # `lem:box-data`(ii): the locality of the data of a box

BALABAN_CORE.tex (`959793639893`), `lem:box-data`(ii): "its value at a bond `c` of a layer `i` vanishes if `δ𝐀` vanishes
on `𝖡_c`", with the proof: "The value at `c` depends on `𝐀` on `𝖡_c` only, which gives the last statement of (ii)."

As `nearB_region_congr` and `nearB_deriv_local` for `□₀`, with the zone `Z`: the average at a bond of the scale `⩾ 1`
reads the configuration on the bonds of its region (`averaged_region_congr`), and the moved configuration `e^{ia₀A(𝐀)}`
at a bond reads `𝐀` at that bond (`moveC_nearA_congr`).
* `boxB_region_congr`, `boxB_deriv_local`;
* `boxB_apply_retained`, `boxB_congr_support`: (iii), the data of two boxes agree at the bonds retained by both. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge LevelsBridge AxialStraightLattice BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`B^Z(𝐀)(c)` reads `𝐀` on the bonds `𝖡_c` only** (as `nearB_region_congr`). -/
theorem boxB_region_congr {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (cb : LBond (zoneT S Q Z j hj))
    (hsc : 1 ≤ cb.scale) (h A A' : Form1 N (SequenceAverages.N0 S))
    (hAA : ∀ b ∈ regionBonds (zoneT S Q Z j hj) cb.scale cb.val.2.1 cb.val.2.2, A b.1 b.2 = A' b.1 b.2) :
    boxB Q Z j hj h A cb = boxB Q Z j hj h A' cb := by
  obtain ⟨d, hd⟩ : ∃ d, cb.scale = d + 1 := ⟨cb.scale - 1, by omega⟩
  have hjk : d + 1 ≤ (zoneT S Q Z j hj).k := hd ▸ cb.2.1
  have hcfg : layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj)
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))) cb =
      layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj)
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A')))) cb := by
    unfold layerData
    obtain ⟨⟨j', p, μ⟩, hLB⟩ := cb
    simp only [LBond.scale] at hd hsc hAA ⊢
    subst hd
    refine averaged_region_congr (zoneT S Q Z j hj) (by exact hmT) hjk μ (crd (zoneT S Q Z j hj) (d + 1) p) _ _
      fun ρ x hx hx' => ?_
    unfold supportedConfigValue
    by_cases hb : (ρ, img (hS (zoneT S Q Z j hj)) (baseOf (hS (zoneT S Q Z j hj)) (zoneT S Q Z j hj).mT
        (zoneT S Q Z j hj).k (fun σ => (crd (zoneT S Q Z j hj) (d + 1) p σ).val) (d + 1) 0) 0 x) ∈
        supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
    · simp only [hb, ↓reduceDIte]
      have e := hAA (ρ, img (hS (zoneT S Q Z j hj)) (baseOf (hS (zoneT S Q Z j hj)) (zoneT S Q Z j hj).mT
        (zoneT S Q Z j hj).k (fun σ => (crd (zoneT S Q Z j hj) (d + 1) p σ).val) (d + 1) 0) 0 x) ⟨x, hx, hx', rfl⟩
      unfold restrictSupport
      exact moveC_nearA_congr S h A A' ρ _ e
    · simp only [hb, ↓reduceDIte]
  unfold boxB supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj)
      (SeqDom.ef (zoneT S Q Z j hj) '' (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
  · simp only [hcb, ↓reduceIte]
    unfold supportDeviationMatrix supportData
    rw [hcfg]
  · simp only [hcb, ↓reduceIte]

/-- **`DB^Z(𝐀)[δ𝐀](c) = 0` if `δ𝐀` vanishes on `𝖡_c`** (`lem:box-data`(ii), the last statement; as `nearB_deriv_local`). If `B` is not differentiable at `𝐀` the derivative is `0`;
otherwise it is the derivative at `0` of `ε ↦ B(𝐀 + εδ𝐀)(c)`, which is constant by `boxB_region_congr`. -/
theorem boxB_deriv_local {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (cb : LBond (zoneT S Q Z j hj))
    (hsc : 1 ≤ cb.scale) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hδ : ∀ b ∈ regionBonds (zoneT S Q Z j hj) cb.scale cb.val.2.1 cb.val.2.2, δA b.1 b.2 = 0) :
    fderiv ℂ (boxB Q Z j hj h) A δA cb = 0 := by
  by_cases hd : DifferentiableAt ℂ (boxB Q Z j hj h) A
  · have hline : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA)) (fderiv ℂ (boxB Q Z j hj h) A δA) 0 := by
      have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
      have h2 : HasFDerivAt (boxB Q Z j hj h) (fderiv ℂ (boxB Q Z j hj h) A) (A + (0 : ℂ) • δA) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hc : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA) cb)
        (fderiv ℂ (boxB Q Z j hj h) A δA cb) 0 := hasDerivAt_pi.1 hline cb
    have hconst : (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA) cb) = fun _ => boxB Q Z j hj h A cb := by
      funext ε
      refine boxB_region_congr Q Z j hj hmT cb hsc h _ _ fun b hb => ?_
      have e := hδ b hb
      show A b.1 b.2 + ε • δA b.1 b.2 = A b.1 b.2
      rw [e, smul_zero, add_zero]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **`B^Z(𝐀)(c) = (1/i)log M^i(e^{ia₀A(𝐀)})(c)`** at a retained bond (the reference data of the trivial configuration
being `1`, and the restriction to the support not changing the data there). -/
theorem boxB_apply_retained {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S))
    (hcol : SupportCollar (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (cb : LBond (zoneT S Q Z j hj))
    (hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))) :
    boxB Q Z j hj h A cb = (-Complex.I) • Logarithm.principalLog
      ((layerData (zoneT S Q Z j hj) (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) := by
  have hsd : supportData hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj) cb = 1 :=
    congrFun (zoneV0_one (G := G) (hG := hG) S Q Z hj) cb
  have hM : supportDeviationMatrix hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) Q.P Q.m₁_le Z (zoneOne S Q Z j hj)
      (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) cb =
      (layerData (zoneT S Q Z j hj) (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A) :
          Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Mat) := by
    unfold supportDeviationMatrix
    rw [hsd, inv_one, Units.val_one, mul_one, supportSetting_restricted_data _ _ hcol hRM _ cb hcb]
  unfold boxB supportDeviation
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcb), hM]

/-- **The data of two boxes agree at the bonds which are retained layer bonds of both** (`lem:box-data`(iii), the last
statement, with `Z₁ = □₀` and `Z₂ = □^{∼4}`): both are `(1/i)log M^i(e^{ia₀A(𝐀)})(c)` (`boxB_apply_retained`), the
averages reading the lattice only. -/
theorem boxB_congr_support {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z₁ Z₂ : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S))
    (hcol₁ : SupportCollar (zoneT S Q Z₁ j hj) ((zoneT S Q Z₁ j hj).ef ⁻¹' Z₁))
    (hRM₁ : 2 * (zoneT S Q Z₁ j hj).L ≤ (zoneT S Q Z₁ j hj).R * (zoneT S Q Z₁ j hj).L ^ (zoneT S Q Z₁ j hj).mM)
    (hcol₂ : SupportCollar (zoneT S Q Z₂ j hj) ((zoneT S Q Z₂ j hj).ef ⁻¹' Z₂))
    (hRM₂ : 2 * (zoneT S Q Z₂ j hj).L ≤ (zoneT S Q Z₂ j hj).R * (zoneT S Q Z₂ j hj).L ^ (zoneT S Q Z₂ j hj).mM)
    (q : ℕ × Tor (ellT S.L S.mT) × Fin 4) (hq₁ : IsLayerBond (zoneT S Q Z₁ j hj) q)
    (hq₂ : IsLayerBond (zoneT S Q Z₂ j hj) q)
    (hr₁ : (⟨q, hq₁⟩ : LBond (zoneT S Q Z₁ j hj)) ∈
      retainedLayerBonds (zoneT S Q Z₁ j hj) ((zoneT S Q Z₁ j hj).ef '' ((zoneT S Q Z₁ j hj).ef ⁻¹' Z₁)))
    (hr₂ : (⟨q, hq₂⟩ : LBond (zoneT S Q Z₂ j hj)) ∈
      retainedLayerBonds (zoneT S Q Z₂ j hj) ((zoneT S Q Z₂ j hj).ef '' ((zoneT S Q Z₂ j hj).ef ⁻¹' Z₂))) :
    boxB Q Z₁ j hj h A ⟨q, hq₁⟩ = boxB Q Z₂ j hj h A ⟨q, hq₂⟩ := by
  rw [boxB_apply_retained Q Z₁ hj h A hcol₁ hRM₁ _ hr₁, boxB_apply_retained Q Z₂ hj h A hcol₂ hRM₂ _ hr₂]
  rfl

end RetainedSmallField
end CoreLean

end
