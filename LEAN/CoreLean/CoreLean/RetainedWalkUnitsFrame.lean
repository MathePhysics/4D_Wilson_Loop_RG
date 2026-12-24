module

public import CoreLean.RetainedWalkUnitsMixedOutput
public import CoreLean.RetainedWalkUnitsMixedHolderComplete
public import CoreLean.RetainedWalkCubeComplete

@[expose] public section

/-! The clipped small-field configuration used by the scalar walk factors. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete SFBox
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "F" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

set_option maxHeartbeats 1300000 in
/-- On the retained bonds the cutoff frame agrees with the original field.
Outside those bonds it is the unitary gauge background. -/
theorem retained_walk_unit_collar_frame {G : GaugeGroup N}
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (B : F) (u : Fine → Matˣ)
    (hu : ∀ x, u x ∈ G.carrier)
    (hFrame : ∀ i x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ i ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U i x = (cfgX B).gauge u i x) :
    let T := cubeT hM hR hq hme heM
    let D := T.ef ⁻¹' cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) hq ΩD
    let V : Cfg := RelativeAverage.oneC.gauge u
    let W := AverageHolo.moveC V (truncD T D (AdF1 u B))
    (∀ i x, x ∈ nearD T D → U i x = W i x) ∧
    (∀ i x, x ∉ nearD T D → (W i x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) := by
  intro T D V W
  have hN := cube_small_field_clipped_near hM hR hme heM (r := 0) hq ΩD
  constructor
  · intro i x hx
    have hx₀ := hN x hx x (by have := dinf_self'' T x; omega)
    have hx₁ := hN x hx (x + unit _ i) ((dinf_add_unit x i).trans (by decide))
    have hMove := truncated_moveC_gauge T D RelativeAverage.oneC B u
    have hCfg : (AverageHolo.moveC RelativeAverage.oneC (truncD T D B)).gauge u i x =
        (cfgX B).gauge u i x := by
      have hTr : truncD T D B i x = B i x := truncD_of_mem hx
      simp only [Config.gauge, AverageHolo.moveC, RelativeAverage.oneC, cfgX, hTr, mul_one]
      rfl
    exact (hFrame i x hx₀ hx₁).trans (hCfg.symm.trans (congrFun (congrFun hMove i) x))
  · intro i x hx
    have hTr : truncD T D (AdF1 u B) i x = 0 := by simp [truncD, hx]
    have hw : W i x = V i x := by simp [W, AverageHolo.moveC, hTr]
    rw [hw]
    let z : Fine := x
    change (V i z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
    have h : V i z = u z * (u (z + unit (SequenceAverages.N0 S) i))⁻¹ := by
      simp [V, Config.gauge, RelativeAverage.oneC]
    rw [h]
    exact G.unitary _ (G.carrier.mul_mem (hu z) (G.carrier.inv_mem (hu (z + unit (SequenceAverages.N0 S) i))))

end

end CoreLean.WalkLocal
