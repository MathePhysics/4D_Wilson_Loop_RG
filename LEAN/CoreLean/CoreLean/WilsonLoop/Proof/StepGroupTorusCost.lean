module

public import CoreLean.WilsonLoop.Proof.StepGroupNetwork
public import CoreLean.WilsonLoop.Proof.TorusCoverCost

/-!
# Cost of wide clusters of step groups on torus covers

## Main statements

`StepGroup.torus_cost_le_of_dependence_diam` and `StepGroup.torus_cost_le_of_not_embeds`
bound the additive weight `a°(Γ)` below when the dependence set is wide.
`ParameterConstants.TubeSetting.Admits.cover_cost_le_of_isCluster` gives the bound
`c^Z ι_{T,k+1} L^m` for a cluster on any cover tested against the margin of cover `m`.

## Implementation notes

The set `X` is the union of the recorded networks `StepGroup.network`. Old members contribute
their bodies. Identifying this union with the recursive network `N(Γ)` of [WL] remains open.
Incompatible groups share a cube, so the diameter estimate for these networks saves the
extra cube side per group allowed in [WL]. We use the resulting factor two of slack to
give the cost in the form used by the torus comparison. Diameters are in fine units.

## References

[WL] `def:amplitude`, `lem:root-bound`, `eq:network-diameter`, `lem:locality`,
`lem:torus-condition`, `prop:torus-consistency`.
-/

public section

open Finset CoreLean.Blocks

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {r : ℕ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ r)
  (act : StepGroup hk' F P → ℂ) {Γ : Multiset (StepGroup hk' F P)}
  (hΓ : (gas act).IsCluster Γ)

include hF hP hγ hΓ

open scoped Classical in
/-- The cost of [WL] `def:amplitude` controls the diameter of the union of the recorded
networks (`eq:network-diameter`). In units of scale `k` this reads
`a°(Γ) ≥ 2 c^T_E (diam X / L^k)`, with `c^T_E = ν / (128 M L)`. This is the diameter bound
in `CubeSystem.torus_cost_le_of_dependence_diam`. It gives the cost bound of
`TorusGasSequence.nonempty_rootMatch_limitGas` at size `diam X / L^k` once the clusters of
the sequence are read as clusters of step groups, which is not formalised here. -/
theorem mul_dinfDiam_biUnion_network_le_mul_cost {ν : ℝ} (hν : 0 ≤ ν) :
    ν * dinfDiam (Γ.toFinset.biUnion network) ≤
      64 * C.M * C.L * (C.L : ℝ) ^ k *
        (ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum) := by
  set D := ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum
  have hD : 0 ≤ D := mul_nonneg (by positivity) (Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨A, -, rfl⟩ := Multiset.mem_map.1 hx
    exact zero_le_one.trans (A.toInsertionGroup.one_le_size C.M))
  have hs : (0 : ℝ) < (C.pi (k + 1) hk').side := Nat.cast_pos.2 (CubeGrid.side_pos _)
  have h := mul_dinfDiam_biUnion_network_le_cost hF hP hγ act hΓ hν
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hside : ((C.pi (k + 1) hk').side : ℝ) = C.M * C.L ^ k * C.L := by
    rw [CubeSystem.pi_side]; push_cast; ring
  have hML : (0 : ℝ) ≤ C.M * C.L ^ k * C.L * D := by positivity
  calc ν * (dinfDiam (Γ.toFinset.biUnion network) : ℝ)
      ≤ D * (32 * (C.pi (k + 1) hk').side) := h
    _ = 32 * (C.M * C.L ^ k * C.L * D) := by rw [hside]; ring
    _ ≤ 64 * (C.M * C.L ^ k * C.L * D) := by linarith
    _ = 64 * C.M * C.L * (C.L : ℝ) ^ k * D := by ring

open scoped Classical in
/-- A cluster whose recorded network has a dependence set of diameter at least `L I / 4`
in units of scale `k` costs at least `c^Z I` ([WL] `prop:torus-consistency`, "The other
clusters"). The margin `I` may come from a different torus. We assume the range bound
`hR` here, as in `lem:torus-condition`. -/
theorem torus_cost_le_of_dependence_diam {I ν : ℝ} (hν : 0 ≤ ν)
    (hR : 16 * C.dependenceRange k ≤ C.L * I)
    (hX : C.L * I * (C.L : ℝ) ^ k / 4 ≤
      dinfDiam (C.dependenceSet k (Γ.toFinset.biUnion network))) :
    ν / (512 * C.M) * I ≤ ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum :=
  CubeSystem.torus_cost_le_of_dependence_diam hν hR hX
    (mul_dinfDiam_biUnion_network_le_mul_cost hF hP hγ act hΓ hν)

open scoped Classical in
/-- A cluster whose recorded network fails the embedding test in its own torus costs at
least `c^Z ι_{T,k+1}` ([WL] `prop:torus-consistency`(i)), assuming the numerical condition
of `lem:torus-condition`. -/
theorem torus_cost_le_of_not_embeds (hk : k < C.mT + C.k) (hR : C.TorusCondition k)
    (hX : ¬C.Embeds k (Γ.toFinset.biUnion network)) {ν : ℝ} (hν : 0 ≤ ν) :
    ν / (512 * C.M) * C.torusMargin (k + 1) ≤
      ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size C.M).sum :=
  CubeSystem.torus_cost_le_of_not_embeds hk hR hX hν
    (mul_dinfDiam_biUnion_network_le_mul_cost hF hP hγ act hΓ hν)

end CoreLean.WilsonLoop.StepGroup

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

open StepGroup

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

open scoped Classical in
/-- The cost of a cluster of step groups on cover `n` whose recorded network fails the
diameter test of cover `m` ([WL] `prop:torus-consistency`(i)–(ii), `eq:torus-margin`).
For `n = m + 1` the cluster may still embed in its own torus. The bound uses the margin
of cover `m` on both sides of the comparison. -/
theorem Admits.cover_cost_le_of_isCluster (hS : S.Admits) (hL : 192 ≤ L)
    {k : ℕ} (hk : k + 1 ≤ S.k) (m n : ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond (S.cover n).cubeSystem.size)}
    {hk' : k + 1 ≤ (S.cover n).cubeSystem.k} {N : ℕ} {G : GaugeGroup N}
    {t : CoreTerm (S.cover n).cubeSystem G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset ((S.cover n).cubeSystem.pi (k + 1) hk').Idx)}
    {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
    {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {p : ℕ} [NeZero p] {hm : (S.cover n).cubeSystem.L ^ (k + 1) * p = (S.cover n).cubeSystem.size}
    {ℓ : κ → Loop p} {r : ℕ}
    (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ ((S.cover n).cubeSystem.L ^ (k + 1)) p hm ℓ Λ r)
    (act : StepGroup hk' F P → ℂ) {Γ : Multiset (StepGroup hk' F P)}
    (hΓ : (gas act).IsCluster Γ)
    (hX : L * (S.cover m).cubeSystem.torusMargin (k + 1) * (L : ℝ) ^ k / 4 ≤
      dinfDiam ((S.cover n).cubeSystem.dependenceSet k (Γ.toFinset.biUnion network))) :
    ν / (512 * S.cubeSystem.M) * S.cubeSystem.torusMargin (k + 1) * (L : ℝ) ^ m ≤
      ν / 32 * (Γ.map fun A ↦ A.toInsertionGroup.size (S.cover n).cubeSystem.M).sum := by
  refine hS.cover_cost_le_of_dependence_diam hL hk m n hν hX ?_
  have h := mul_dinfDiam_biUnion_network_le_mul_cost hF hP hγ act hΓ hν
  rwa [cubeSystem_L, cubeSystem_cover_M] at h

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
