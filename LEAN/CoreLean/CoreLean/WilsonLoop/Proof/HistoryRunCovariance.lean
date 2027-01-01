module

public import CoreLean.WilsonLoop.Proof.CoverFrames
public import CoreLean.WilsonLoop.Proof.HistoryRunCellIdentity
public import CoreLean.WilsonLoop.Proof.SecondFamilyCovariance

/-!
# The covariance of the second family of a history run

The densities of a history run carry, at every scale, a second family whose sums are covariant along
the open classes (Core `thm:step-density`(iii), property (iv) of `def:derived-terms`). Here this is
read on the frame of the run as `DensityConstants.IsCovariantFamily`, and the cell identity of the
second family on the covers no longer assumes it.

## Main statements

* `HistoryRun.StepWitness.isCovariantFamily_Ec`: the second family at scale `j + 1` of every density
  of order `n ≥ j + 1` of a run is a covariant family.
* `HistoryRun.exists_nearPair_mem_derivedOver_of_stepWorlds` gives one positive radius for all
  covers from the worlds at a single step and the common frame data.
* `HistoryRun.exists_nearPair_mem_derivedOver` takes the worlds from matching steps.
* `HistoryRun.cellIdentity_infiniteVolume_second_of_coverFrames`: the cell identity for the second
  family of the history runs on the covers, without a hypothesis on the covariance.
* `HistoryRun.cellIdentity_infiniteVolume_second_of_matchingSteps` also derives membership of
  the near pairs from the matching steps and the common frame data.

## Implementation notes

The regularity and the covariance of the sums are properties of the density
(`StepFrame.IsStepDensity.second`, `StepFrame.IsStepDensity.second_sum`) along the open classes of
the frame of the run. The pairs of the minimal configurations lie in the open classes of the frame
of the step. These classes are the same by `StepWitness.openOver_density_eq`. The step witness
contains the world of the step, which supplies the minimal orbit and the good numbers.

## References

Core `def:regular-terms`(iv), `eq:regular-covariance`, `def:derived-terms`(iv),
`thm:step-density`(iii), `lem:minimal-sums`(i). Supplement `lem:cell-identity`,
`lem:free-field-pairs`. [WL] `lem:infinite-volume`(i)–(ii), `eq:beta-definition`.
-/

public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The connectedness of the gauge group assumed in a step world, in the form used for
Supplement `lem:free-field-pairs` and `lem:cell-identity`(iii). -/
theorem StepWorld.connectedSpace {C : CubeSystem} {Φ : StepFrame C G} (𝒲 : StepWorld Φ) :
    ConnectedSpace G.carrier :=
  isConnected_iff_connectedSpace.1 𝒲.connected

namespace ParameterConstants.TubeSetting.HistoryRun

open RetainedSmallField Lattices

section

variable [ConnectedSpace G.carrier] {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- **The second family of a density of a run is a covariant family** (Core
`eq:regular-covariance`, property (iv) of `def:derived-terms`), at the scale `j + 1` of every
density of order `n ≥ j + 1`. The step witness `w` at the step `j + 1`, with its world, is assumed
here (expected from Core `thm:step-density`). It need not be matched with the density of the run. -/
theorem StepWitness.isCovariantFamily_Ec {R : S.HistoryRun G} {j : ℕ} {hj : j < S.k}
    (w : R.StepWitness hj) {n : ℕ} (hn : n ≤ S.k) (hjn : j + 1 ≤ n) :
    R.Φ.c.IsCovariantFamily hj ((R.density n hn).density.couplings.Ec (j + 1) hj) := by
  have hϱ := (R.isConstructed n hn).isStepDensity
  have hE := hϱ.second (j + 1) hj j.succ_pos hjn
  have hcov := hϱ.second_sum j hj hjn
  rw [w.openOver_density_eq hn (Nat.le_of_succ_le hjn) fun _ _ _ ↦ rfl] at hE hcov
  exact w.step.isCovariantFamily_of_sumCovariant
    ((R.isConstructed j hj.le).isStepDensity.isRFamily_atStep hj) hE hcov

end

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- Supplement `lem:free-field-pairs` over the trivial pair at scale `j + 1`. There is one
positive radius `ρ` for all covers such that every near pair of size `ρ` belongs to the derived
pairs of its step frame over the trivial gauge field. Here `IsNearSize` uses `ρ` for both the
field and the second entry.

We assume a world at this step on each cover and the common frame data (expected from Core
`thm:step-density`, `sec:labels` and [WL] `lem:infinite-volume`(i)). -/
theorem exists_nearPair_mem_derivedOver_of_stepWorlds
    (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {j : ℕ} (hj : j < S.k)
    (h𝒲 : ∀ m, Nonempty (StepWorld ((Rs m).Φ.atStep hj)))
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} {βd Br : ℝ} {mc : ℕ}
    {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames (C := S.cubeSystem) (fun m ↦ (Rs m).Φ) P₀ βd Br mc α₀ α₁ κ) :
    ∃ ρ > 0, ∀ m, ∀ X ∈ Cubes.domains (((S.cover m).cubeSystem).pi (j + 1) hj).num,
      ∀ {v : Form1 N (S.cover m).cubeSystem.size × Form1 N (S.cover m).cubeSystem.size},
      IsNearSize G (S.cover m).cubeSystem.toScales
        (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (S.cubeSystem.spacing 0 : ℂ) (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X)
          v.1 v.2, 1) ∈ ((Rs m).Φ.atStep hj).Sp.derivedOver (j + 1) hj X := by
  obtain ⟨𝒲₀⟩ := h𝒲 0
  have : ConnectedSpace G.carrier := 𝒲₀.connectedSpace
  obtain ⟨ρ, hρ, hnear⟩ := StepFrame.HasClass.exists_nearPair_mem_derivedOver
    (βd := βd) (Br := Br) (mc := mc) 𝒲₀.classes.le_L hΦ.good hΦ.α₀_pos hΦ.α₁_pos
  refine ⟨ρ, hρ, fun m X _ {v} hv ↦ ?_⟩
  obtain ⟨𝒲⟩ := h𝒲 m
  exact hnear ((Rs m).Φ.atStep hj) rfl 𝒲.classes (hΦ.hasNumbers m)
    (hΦ.ᾱ₀_eq m) (hΦ.ᾱ₁_eq m) hj X hv

/-- Supplement `lem:free-field-pairs` over the trivial pair, uniformly on the covers. At scale
`j + 1`, every near pair of size `ρ` belongs to the derived pairs of its step frame over the
trivial gauge field. The size is chosen from the common numbers before choosing the cover.

We assume matching steps `hm` before `n` (expected from Core `thm:step-density`) and the frame
data `hΦ` (expected from Core `sec:labels` and [WL] `lem:infinite-volume`(i)). -/
theorem exists_nearPair_mem_derivedOver (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    {j : ℕ} (hj : j < S.k) (hjn : j + 1 ≤ n)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} {βd Br : ℝ} {mc : ℕ}
    {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames (C := S.cubeSystem) (fun m ↦ (Rs m).Φ) P₀ βd Br mc α₀ α₁ κ) :
    ∃ ρ > 0, ∀ m, ∀ X ∈ Cubes.domains (((S.cover m).cubeSystem).pi (j + 1) hj).num,
      ∀ {v : Form1 N (S.cover m).cubeSystem.size × Form1 N (S.cover m).cubeSystem.size},
      IsNearSize G (S.cover m).cubeSystem.toScales
        (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (S.cubeSystem.spacing 0 : ℂ) (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X)
          v.1 v.2, 1) ∈ ((Rs m).Φ.atStep hj).Sp.derivedOver (j + 1) hj X :=
  exists_nearPair_mem_derivedOver_of_stepWorlds Rs hj
    (fun m ↦ (hm m j hjn).elim fun s ↦ ⟨s.left.world⟩) hΦ

/-- **Supplement `lem:cell-identity`(iii) for the second family of the history runs on the covers**,
with the action evaluated by (ii) and without a hypothesis on the covariance: this is
`cellIdentity_infiniteVolume_second_of_derivedOver` with the covariance from
`StepWitness.isCovariantFamily_Ec`, for the step witnesses contained in the matching steps `hm`.
These witnesses also give connectedness, simplicity and `49 ≤ L`. With common numbers and the
half-period reference lengths they give `hΦ` by `StepFrame.CoverFrames.ofStepWorlds`.

Assumed here:
* the hypotheses `hΦ` on the frames of the covers (`StepFrame.CoverFrames`) and the same bound of
  the second family on all covers, `hE` (expected from Core `sec:labels` and [WL]
  `lem:infinite-volume`(i));
* the matching steps `hm` and compatible operations `hop` of consecutive covers at the steps before
  `n` (expected from Core `thm:step-density` and `thm:r-operation`(iii));
* the pairs of the size `ρ`, one for all covers, over the gauge field `1` among the pairs of the
  constructions on the step frames, `hder` (Supplement `lem:free-field-pairs`, discharged by
  `exists_nearPair_mem_derivedOver` in the corollary below). -/
theorem cellIdentity_infiniteVolume_second_of_coverFrames
    (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} {βd Br : ℝ} {mc : ℕ}
    {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames (C := S.cubeSystem) (fun m ↦ (Rs m).Φ) P₀ βd Br mc α₀ α₁ κ)
    {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    (hop : ∀ a i (hi : i < n), (Rs a).OperationAgrees (Rs (a + 1)) (hi.trans_le hnk))
    {j : ℕ} (hj : j < S.k) (hjn : j + 1 ≤ n)
    {E₀ : ℝ} (hE : ∀ m, (Rs m).Φ.c.Ec (j + 1) = E₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hder : ∀ m, ∀ X ∈ Cubes.domains (((S.cover m).cubeSystem).pi (j + 1) hj).num,
      ∀ {v : Form1 N (S.cover m).cubeSystem.size × Form1 N (S.cover m).cubeSystem.size},
      IsNearSize G (S.cover m).cubeSystem.toScales
        (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (S.cubeSystem.spacing 0 : ℂ) (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X)
          v.1 v.2, 1) ∈ ((Rs m).Φ.atStep hj).Sp.derivedOver (j + 1) hj X)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((S.cover m).cubeSystem.pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj).affineCellTerm
        (Rs m).Φ.c.hG (S.cubeSystem.spacing 0) b o F F' X = H X) ∧
      HasSum H ((((Rs 0).density n hnk).density.couplings.βc (j + 1) : ℂ) *
        ((S.cubeSystem.M : ℂ) ^ 4 * (S.cubeSystem.spacing (j + 1) : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) :=
  cellIdentity_infiniteVolume_second_of_derivedOver Rs hnk hm hop hj hjn hΦ.good hΦ.βd_le
    hΦ.hasNumbers hΦ.constants_eq hE hρ hder
    (fun m ↦ (hm m j hjn).elim fun s ↦
      have : ConnectedSpace G.carrier := s.left.world.connectedSpace
      s.left.isCovariantFamily_Ec hnk hjn)
    hΦ.refLength_eq b o ho F F' hF hF' hs hs'

/-- Supplement `lem:cell-identity`(iii) for the second family of the runs on the covers, with the
action evaluated by (ii). The affine cell terms stabilise and sum to the coefficient on the first
cover times the action Hessian. The matching steps supply the class conditions for Supplement
`lem:free-field-pairs` on each cover.

We assume the frame data `hΦ` and the common bound `hE` (expected from Core `sec:labels` and
[WL] `lem:infinite-volume`(i)), and matching steps `hm` with compatible operations `hop` on
consecutive covers before `n` (expected from Core `thm:step-density` and `thm:r-operation`(iii)
for [WL] `lem:infinite-volume`(ii)). -/
theorem cellIdentity_infiniteVolume_second_of_matchingSteps
    (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} {βd Br : ℝ} {mc : ℕ}
    {α₀ α₁ κ : ℝ}
    (hΦ : StepFrame.CoverFrames (C := S.cubeSystem) (fun m ↦ (Rs m).Φ) P₀ βd Br mc α₀ α₁ κ)
    {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    (hop : ∀ a i (hi : i < n), (Rs a).OperationAgrees (Rs (a + 1)) (hi.trans_le hnk))
    {j : ℕ} (hj : j < S.k) (hjn : j + 1 ≤ n)
    {E₀ : ℝ} (hE : ∀ m, (Rs m).Φ.c.Ec (j + 1) = E₀)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((S.cover m).cubeSystem.pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj).affineCellTerm
        (Rs m).Φ.c.hG (S.cubeSystem.spacing 0) b o F F' X = H X) ∧
      HasSum H ((((Rs 0).density n hnk).density.couplings.βc (j + 1) : ℂ) *
        ((S.cubeSystem.M : ℂ) ^ 4 * (S.cubeSystem.spacing (j + 1) : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  obtain ⟨ρ, hρ, hder⟩ := exists_nearPair_mem_derivedOver Rs hnk hm hj hjn hΦ
  exact cellIdentity_infiniteVolume_second_of_coverFrames Rs hΦ hnk hm hop hj hjn hE hρ hder
    b o ho F F' hF hF' hs hs'

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop
