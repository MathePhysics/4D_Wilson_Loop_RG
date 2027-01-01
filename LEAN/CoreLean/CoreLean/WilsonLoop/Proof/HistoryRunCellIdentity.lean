module

public import CoreLean.WilsonLoop.Proof.AffineTwoRunsSecond
public import CoreLean.WilsonLoop.Proof.RunOpenClasses
import CoreLean.WilsonLoop.Proof.CoverFrames

/-!
# The cell identity for the second family of the history runs on the covers

Supplement `lem:cell-identity`(iii), for the second family (Core `def:derived-terms`) of one history
run on each torus `𝕋_m = L^m 𝕋`.

## Main statements

* `HistoryRun.density_βc_eq`: the coefficients of the second family are the same on all covers.
* `HistoryRun.cellIdentity_infiniteVolume_second`: the identity, with the pairs near the trivial
  pair in the open classes of the runs.
* `HistoryRun.cellIdentity_infiniteVolume_second_of_derivedOver`: the identity, with these pairs
  among the pairs of the constructions on the step frames.

## Implementation notes

`cellIdentity_infiniteVolume_of_familiesAgree` takes any families on the covers which agree on small
domains. Here the families are those of the densities of order `n` of the runs. Their agreement is
`HistoryRun.agree_of_steps`, conditional on matching steps and operations before `n`, and their
regularity and coefficients are properties of the densities (`StepFrame.IsStepDensity`).

## References

Supplement `lem:cell-identity`, `lem:affine-two-runs`, `lem:free-field-pairs`. [WL]
`lem:infinite-volume`(ii), `eq:beta-definition`. Core `thm:step-density`(ii)–(iii),
`lem:polarisation-covering`, `eq:small-domain-agreement`, `def:derived-terms`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterConstants.TubeSetting.HistoryRun

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- The runs on all covers have the same coefficients of the second family at the scales of the
densities of order `n` ([WL] `lem:infinite-volume`(ii), `eq:beta-definition`), since consecutive
covers agree. Matching steps and compatible operations before `n` are assumed here (expected from
Core `thm:step-density` and `thm:r-operation`(iii)). -/
theorem density_βc_eq (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G) {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    (hop : ∀ a i (hi : i < n), (Rs a).OperationAgrees (Rs (a + 1)) (hi.trans_le hnk))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (a : ℕ) :
    ((Rs a).density n hnk).density.couplings.βc i =
      ((Rs 0).density n hnk).density.couplings.βc i := by
  induction a with
  | zero => rfl
  | succ a ih =>
    exact (((Rs a).agree_of_steps (Rs (a + 1)) hnk (hm a) (hop a)).1.βc i hi hin).trans ih

/-- **Supplement `lem:cell-identity`(iii) for the second family of the history runs on the covers**,
with the action evaluated by (ii): the affine Hessians of the second family at scale `j + 1` of the
densities of order `n` stabilise along the covers, and their sum over a cell is that of the action
times the coefficient of the family. This coefficient is the same on all covers (`density_βc_eq`);
it is written for the run on the first torus.

The regularity of the families along the open classes and the coefficients are those of the
densities (`StepFrame.IsStepDensity.second`, `StepFrame.IsStepDensity.coefficientC`). The agreement
on small domains is [WL] `lem:infinite-volume`(ii) in the conditional form
`HistoryRun.agree_of_steps`, which reads the choices at the steps before `n` only.

The worlds of the step witnesses contained in the matching steps `hm` give the connected simple
group, `49 ≤ L`, the minimal orbits, the positive radii, the lower bound of the decay rate and the
choice of the block size (`StepFrame.CoverFrames.ofStepWorlds`).

Assumed here:
* the matching steps `hm` and compatible operations `hop` of consecutive covers at the steps before
  `n` (expected from Core `thm:step-density` and `thm:r-operation`(iii));
* the same constants and reference data on all covers, `hn` and `hE` (expected from Core
  `sec:labels`);
* the pairs of the size `ρ`, one for all covers, over the gauge field `1` in the open classes,
  `hmem` (expected from Supplement `lem:free-field-pairs`);
* the covariance `hcov` of the sum of each family (property (iv) of Core `def:derived-terms`);
* the reference length `href`, half the period (expected from [WL] `lem:infinite-volume`(i));
* the numbers `hP₀`, `hd`, `hP` of the derived constants. -/
theorem cellIdentity_infiniteVolume_second
    (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    (hop : ∀ a i (hi : i < n), (Rs a).OperationAgrees (Rs (a + 1)) (hi.trans_le hnk))
    {j : ℕ} (hj : j + 1 ≤ S.cubeSystem.k) (hjn : j + 1 ≤ n)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Rs m).Φ.Pd.HasNumbers P₀ βd Br mc)
    {α₀ α₁ E₀ κ : ℝ}
    (hn : ∀ m, (Rs m).Φ.c.ᾱ₀ = α₀ ∧ (Rs m).Φ.c.ᾱ₁ = α₁ ∧ (Rs m).Φ.c.κ = κ ∧
      (Rs m).Φ.ref = (Rs 0).Φ.ref)
    (hE : ∀ m, (Rs m).Φ.c.Ec (j + 1) = E₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmem : ∀ m, ∀ X ∈ Cubes.domains (((S.cover m).cubeSystem).pi (j + 1) hj).num,
      ∀ {v : Form1 N (S.cover m).cubeSystem.size × Form1 N (S.cover m).cubeSystem.size},
      IsNearSize G (S.cover m).cubeSystem.toScales
        (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (S.cubeSystem.spacing 0 : ℂ) (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X)
          v.1 v.2, 1) ∈
        torusOver (Rs m).Φ.D₀ hj ((Rs m).Φ.openOver ((Rs m).density n hnk).rTerms (j + 1)) X)
    (hcov : ∀ m, (Rs m).Φ.c.IsCovariantFamily hj
      (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj))
    (href : ∀ m, (Rs m).Φ.ℓr = ellT S.cubeSystem.L (S.cubeSystem.mT + m) / 2)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((S.cover m).cubeSystem.pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj).affineCellTerm
        (Rs m).Φ.c.hG (S.cubeSystem.spacing 0) b o F F' X = H X) ∧
      HasSum H ((((Rs 0).density n hnk).density.couplings.βc (j + 1) : ℂ) *
        ((S.cubeSystem.M : ℂ) ^ 4 * (S.cubeSystem.spacing (j + 1) : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  have h𝒲 (m : ℕ) : Nonempty (StepWorld ((Rs m).Φ.atStep hj)) :=
    (hm m j hjn).elim fun s ↦ ⟨s.left.world⟩
  have hΦ : StepFrame.CoverFrames (C := S.cubeSystem) (fun m ↦ (Rs m).Φ) P₀ βd Br mc α₀ α₁ κ :=
    .ofStepWorlds h𝒲 hP₀ hd hP hn href
  obtain ⟨𝒲⟩ := h𝒲 0
  have : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 𝒲.connected
  have hL : 49 ≤ S.cubeSystem.L := 𝒲.L49.trans_eq 𝒲.L_eq.symm
  refine hΦ.cellIdentity_infiniteVolume_of_familiesAgree (E₀ := E₀) 𝒲.simple hL hj
    (fun m ↦ ((Rs m).density n hnk).rTerms)
    (fun m ↦ ((Rs m).density n hnk).density.couplings) hjn
    (fun m ↦ ((Rs m).agree_of_steps (Rs (m + 1)) hnk (hm m) (hop m)).1)
    ?_ hρ hmem hcov ?_ b o ho F F' hF hF' hs hs'
  · intro m
    have := ((Rs m).isConstructed n hnk).isStepDensity.second (j + 1) hj (by omega) hjn
    rwa [hE m, (hn m).2.2.1] at this
  · intro m
    have := ((Rs m).isConstructed n hnk).isStepDensity.coefficientC (j + 1) hjn (by omega)
    rwa [hE m, density_βc_eq Rs hnk hm hop j.succ_pos hjn m] at this

/-- **Supplement `lem:cell-identity`(iii) for the second family of the history runs on the covers**,
with the pairs of the size `ρ` over the gauge field `1` among the pairs of the constructions on the
step frames instead of in the open classes. This is `hder`, assumed here with one `ρ` for all covers
(expected from Supplement `lem:free-field-pairs`). The pairs of the constructions do not read the
reference sequence, so those of a step frame are those of the frame of the run.

They lie in the open classes by `StepWitness.derivedOver_subset_density_openOver`, for the step
witnesses contained in the matching steps `hm`.

The other assumptions are those of `cellIdentity_infiniteVolume_second`: the matching steps `hm` and
compatible operations `hop`, the common data `hn` and `hE`, the numbers `hP₀`, `hd`, `hP` of the
derived constants, the covariance `hcov` and the reference length `href`. -/
theorem cellIdentity_infiniteVolume_second_of_derivedOver
    (Rs : ∀ a : ℕ, (S.cover a).HistoryRun G)
    {n : ℕ} (hnk : n ≤ S.k)
    (hm : ∀ a i (hi : i < n), (Rs a).HasMatchingStep (Rs (a + 1)) (hi.trans_le hnk))
    (hop : ∀ a i (hi : i < n), (Rs a).OperationAgrees (Rs (a + 1)) (hi.trans_le hnk))
    {j : ℕ} (hj : j < S.k) (hjn : j + 1 ≤ n)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace S.cubeSystem.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Rs m).Φ.Pd.HasNumbers P₀ βd Br mc)
    {α₀ α₁ E₀ κ : ℝ}
    (hn : ∀ m, (Rs m).Φ.c.ᾱ₀ = α₀ ∧ (Rs m).Φ.c.ᾱ₁ = α₁ ∧ (Rs m).Φ.c.κ = κ ∧
      (Rs m).Φ.ref = (Rs 0).Φ.ref)
    (hE : ∀ m, (Rs m).Φ.c.Ec (j + 1) = E₀)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hder : ∀ m, ∀ X ∈ Cubes.domains (((S.cover m).cubeSystem).pi (j + 1) hj).num,
      ∀ {v : Form1 N (S.cover m).cubeSystem.size × Form1 N (S.cover m).cubeSystem.size},
      IsNearSize G (S.cover m).cubeSystem.toScales
        (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (S.cubeSystem.spacing 0 : ℂ) (((S.cover m).cubeSystem.pi (j + 1) hj).unionSites X)
          v.1 v.2, 1) ∈ ((Rs m).Φ.atStep hj).Sp.derivedOver (j + 1) hj X)
    (hcov : ∀ m, (Rs m).Φ.c.IsCovariantFamily hj
      (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj))
    (href : ∀ m, (Rs m).Φ.ℓr = ellT S.cubeSystem.L (S.cubeSystem.mT + m) / 2)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((S.cover m).cubeSystem.pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (((Rs m).density n hnk).density.couplings.Ec (j + 1) hj).affineCellTerm
        (Rs m).Φ.c.hG (S.cubeSystem.spacing 0) b o F F' X = H X) ∧
      HasSum H ((((Rs 0).density n hnk).density.couplings.βc (j + 1) : ℂ) *
        ((S.cubeSystem.M : ℂ) ^ 4 * (S.cubeSystem.spacing (j + 1) : ℂ) ^ 4 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  refine cellIdentity_infiniteVolume_second Rs hnk hm hop hj hjn hP₀ hd hP hn hE hρ
    (fun m X hX _ hv ↦ ?_) hcov href b o ho F F' hF hF' hs hs'
  obtain ⟨s⟩ := hm m j hjn
  exact s.left.derivedOver_subset_density_openOver hnk hjn X (hder m X hX hv)

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop

end
