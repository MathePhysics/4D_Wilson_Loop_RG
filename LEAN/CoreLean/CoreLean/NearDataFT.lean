module

public import CoreLean.NearDataF
public import CoreLean.NearDataTrans
public import CoreLean.RetainedLandauBoxAverages

@[expose] public section

/-! # `lem:near-data-differences`: `B(c + e) = F_c(τ_eA)`

Proof of `lem:near-data-differences`, "Translations": "The average commutes with the translations by the vectors of
`T^{(j)}` (Lemma `lem:average`(iv), for each of the `j` steps), so that `B(c + e) = F_c(τ_eA)`."

For layer bonds `c` and `c'` of the same scale `⩾ 1` and direction whose points differ by a point `s` of `T^{(j)}`
(`p = p' + s`), and data `Y`, `Y'` with `Y'(b) = Y(b − s)` at the bonds `b` of the region of `c`, the deviations agree:
`F(Y)(c') = F(Y')(c)` (`nearF_translate`). The average of the trivial configuration is `id` at every bond
(`averaged_oneC`), so that the deviation is `(1/i)log M(U)(c)^{-1}`; the average of `U_Y(· − s)` at `c` is that of `U_Y`
at `c'` (`averaged_translate`), and `U_Y(· − s)` and `U_{Y'}` agree on the region of `c` (`averaged_region_congr`).
* `supportedConfigValue_mem`, `nearF_translate`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge LevelsBridge AxialStraightLattice BlockFormDirichlet MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
open Classical in
/-- The value of the continuation by `id` at a bond of the support is the supported configuration there. -/
theorem supportedConfigValue_mem (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (U : SupportedConfig T W N)
    {ρ : Fin 4} {z : Site (SequenceAverages.N0 T)} (h : (ρ, z) ∈ supportBondSet T W) :
    supportedConfigValue T W U ρ z = U ⟨(ρ, z), h⟩ := by
  unfold supportedConfigValue
  simp only [h, ↓reduceDIte]

open Classical in
/-- **`F(Y)(c') = F(Y')(c)` for the translate `Y'` of `Y` by `s`** (see the module documentation). -/
theorem nearF_translate {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT)
    (cb cb' : LBond (nearT S Q n k j hj)) (hsc : 1 ≤ cb.scale) (hsc' : cb'.scale = cb.scale)
    (hμ : cb'.val.2.2 = cb.val.2.2) (s : Site (SequenceAverages.N0 (nearT S Q n k j hj)))
    (hs : (nearT S Q n k j hj).ef s ∈ (nearT S Q n k j hj).TL cb.scale)
    (hpp : cb.val.2.1 = cb'.val.2.1 + (nearT S Q n k j hj).ef s)
    (hcb : cb ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)))
    (hcb' : cb' ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)))
    (Y Y' : NearData hG S Q n k j hj)
    (hYY : ∀ ρ z, (ρ, z) ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      ∃ (h₁ : (ρ, z) ∈ supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k))
        (h₂ : (ρ, z - s) ∈ supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
        (Y' ⟨_, h₁⟩ : Mat) = Y ⟨_, h₂⟩) :
    nearF Q n k j hj Y cb' = nearF Q n k j hj Y' cb := by
  obtain ⟨d, hd⟩ : ∃ d, cb.scale = d + 1 := ⟨cb.scale - 1, by omega⟩
  have hjk : d + 1 ≤ (nearT S Q n k j hj).k := hd ▸ cb.2.1
  have hsize := CoreLean.RetainedSmallField.level_size_all (nearT S Q n k j hj) hmT
  have hn2 : ∀ l, 4 * hS (nearT S Q n k j hj) + 2 ≤ nn (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT
      (nearT S Q n k j hj).k l := fun l => le_trans (by omega) (hsize l)
  -- the trivial configuration has the average `id`
  have hone : ∀ c : LBond (nearT S Q n k j hj), layerData (nearT S Q n k j hj)
      (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) c = 1 := fun c => by
    unfold layerData
    rw [nearOne_value, show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl, averaged_oneC]
    rfl
  -- the averages of the moved configurations at `c'` and `c`
  have hcfg : layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (supportMove (nearOne S Q n k j hj) fun b => (Y b : Mat))) cb' =
      layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (supportMove (nearOne S Q n k j hj) fun b => (Y' b : Mat))) cb := by
    obtain ⟨⟨j₁, p, μ⟩, hLB⟩ := cb
    obtain ⟨⟨j₂, p', μ'⟩, hLB'⟩ := cb'
    simp only [LBond.scale] at hd hsc hsc' hμ hpp hs hYY ⊢
    subst hsc' hμ hd
    unfold layerData
    simp only [LBond.scale]
    rw [← SignedPerm.averaged_translate (N := N) (nearT S Q n k j hj) hn2 _ hjk s hs hLB'.2.1 hpp hLB.2.1 μ']
    refine averaged_region_congr (nearT S Q n k j hj) (by exact hmT) hjk μ' (crd (nearT S Q n k j hj) (d + 1) p) _ _
      fun ρ x hx hx' => ?_
    obtain ⟨h₁, h₂, hval⟩ := hYY ρ _ ⟨x, hx, hx', rfl⟩
    refine ((supportedConfigValue_mem _ _ _ h₂).trans ?_).trans (supportedConfigValue_mem _ _ _ h₁).symm
    exact congrArg (fun v : Mat => expU ((Complex.I * aC (nearT S Q n k j hj)) • v) * 1) hval.symm
  unfold nearF supportDeviation
  simp only [hcb, hcb', ↓reduceIte]
  unfold supportDeviationMatrix supportData
  rw [hone cb', hone cb, hcfg]

end RetainedSmallField
end CoreLean

end
