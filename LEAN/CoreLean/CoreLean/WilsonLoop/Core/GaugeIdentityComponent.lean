module

public import CoreLean.WalkBlockDirichlet
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The identity component of the gauge group — same Lie algebra, projection and operators

The Core (`sec:group`) takes `G` to be compact and connected.  This file passes from a compact
group to its identity component `G₀`, which is again compact, and connected.  The path `t ↦ e^{itA}`
starts at `1`, so `G₀` has the Lie algebra `𝔤` of `G` (`def:group`(i)), hence the same `𝔤^c` and
the same orthogonal projection `π` onto it (`def:group`(iii)).  The operators of a sequence of
domains (`def:operators`) depend on the group only through `𝔤^c`, so they are the same for `G₀`
and for `G`.  A bound on them proved for connected compact groups therefore holds for every compact
group, for configurations that satisfy its hypotheses with `G₀` in the place of `G`.  Statements
about fields or gauge transformations with values in `G` are not covered: applied to `G₀`, they
concern values in `G₀` only, and `G₀` is trivial for `G = {1, -1}`.

## Main definitions

* `CoreLean.GaugeGroup.identityComponent`: the identity component of a gauge group.

## Main statements

* `CoreLean.GaugeGroup.lie_identityComponent`, `CoreLean.GaugeGroup.lieC_identityComponent`,
  `CoreLean.GaugeGroup.lieInput_identityComponent_iff`: `G₀` and `G` have the same Lie algebra.
* The instances `CompactSpace` (for compact `G`) and `ConnectedSpace` on
  `G.identityComponent.carrier`.
* `CoreLean.piProj_congr`, `CoreLean.SequenceOperators.Gp_congr`, `CoreLean.SFBounds.GsD_congr`,
  `CoreLean.SFBounds.blockInvD_congr`, …: two gauge groups with the same `𝔤^c` have the same
  projection and the same operators.
* `CoreLean.SequenceOperators.Gp_identityComponent`, `CoreLean.SFBounds.GsD_identityComponent`,
  `CoreLean.SFBounds.blockInvD_identityComponent`, …: the case of `G₀` and `G`.

## References

* The Core, `sec:group`, `def:group`, `lem:lie-algebra`, `lem:norms`(iii), `def:hessian`,
  `def:operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The identity component -/

namespace GaugeGroup

variable (G : GaugeGroup N)

/-- **The identity component `G₀` of a gauge group `G`** (Core `sec:group`): the connected
component of `1` in `G`, as a group of unitary matrices. -/
def identityComponent : GaugeGroup N where
  carrier := (Subgroup.connectedComponentOfOne G.carrier).map G.carrier.subtype
  unitary := by
    rintro _ ⟨u, -, rfl⟩
    exact G.unitary _ u.2

/-- The units in `G₀` are the image of the connected component of `1` in `G`. -/
theorem coe_carrier_identityComponent :
    (G.identityComponent.carrier : Set GLN) =
      Subtype.val '' connectedComponent (1 : G.carrier) :=
  rfl

variable {G} in
theorem mem_carrier_identityComponent {U : GLN} :
    U ∈ G.identityComponent.carrier ↔
      ∃ hU : U ∈ G.carrier, (⟨U, hU⟩ : G.carrier) ∈ connectedComponent (1 : G.carrier) := by
  rw [← SetLike.mem_coe, coe_carrier_identityComponent]
  simp

/-- `G₀ ⊆ G`. -/
theorem carrier_identityComponent_le : G.identityComponent.carrier ≤ G.carrier :=
  Subgroup.map_subtype_le _

/-- The identity component is connected. -/
instance connectedSpace_identityComponent : ConnectedSpace G.identityComponent.carrier :=
  G.identityComponent.connectedSpace_iff_isConnected.2 <|
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- The identity component of a compact gauge group is compact. -/
instance compactSpace_identityComponent [CompactSpace G.carrier] :
    CompactSpace G.identityComponent.carrier :=
  isCompact_iff_compactSpace.1 <|
    (isClosed_connectedComponent (x := (1 : G.carrier))).isCompact.image continuous_subtype_val

/-- **The identity component has the Lie algebra of the group** (Core `def:group`(i)): for
`A ∈ 𝔤` the path `t ↦ e^{itA}` in `G` starts at `1`, so it stays in `G₀`. -/
@[simp]
theorem lie_identityComponent : G.identityComponent.lie = G.lie := by
  refine Set.Subset.antisymm
    (fun A hA ↦ ⟨hA.1, fun t ↦ G.carrier_identityComponent_le (hA.2 t)⟩) fun A hA ↦ ⟨hA.1, ?_⟩
  let γ : ℝ → G.carrier := fun t ↦ ⟨expU ((Complex.I * t) • A), hA.2 t⟩
  have hγ : Continuous γ := (continuous_expU.comp (by fun_prop)).subtype_mk _
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
  intro t
  exact mem_carrier_identityComponent.2 ⟨hA.2 t,
    (isPreconnected_range hγ).subset_connectedComponent ⟨0, hγ0⟩ ⟨t, rfl⟩⟩

/-- The identity component has the same complexified Lie algebra `𝔤^c` (Core `def:group`(i)). -/
@[simp]
theorem lieC_identityComponent : G.identityComponent.lieC = G.lieC := by
  simp only [lieC, lie_identityComponent]

/-- The identity component has the same complexified group `G^c` (Core `def:group`(i)). -/
@[simp]
theorem complexified_identityComponent : G.identityComponent.complexified = G.complexified := by
  simp only [complexified, lieC_identityComponent]

/-- The first sentence of `lem:lie-algebra` holds for `G₀` if and only if it holds for `G`. -/
theorem lieInput_identityComponent_iff : G.identityComponent.LieInput ↔ G.LieInput := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · simpa only [lie_identityComponent] using h.add_mem
  · simpa only [lie_identityComponent] using h.bracket_mem
  · simpa only [lie_identityComponent] using h.add_mem
  · simpa only [lie_identityComponent] using h.bracket_mem

/-- The stabiliser of `𝔤^c` is the same for `G₀` and for `G`; in particular it contains `G`
(`carrier_le_lieCStabilizer`). -/
@[simp]
theorem lieCStabilizer_identityComponent :
    G.identityComponent.lieCStabilizer = G.lieCStabilizer := by
  ext U
  simp only [mem_lieCStabilizer, lieC_identityComponent]

end GaugeGroup

/-! ### Groups with the same `𝔤^c` -/

section Congr

variable {G G' : GaugeGroup N} (hG : G.LieInput) (hG' : G'.LieInput)

include hG hG' in
/-- The projection `π` (Core `def:group`(iii)) depends on the group only through `𝔤^c`. -/
theorem piProj_congr (h : G'.lieC = G.lieC) : piProj hG' = piProj hG := by
  have hE : lieCE hG' = lieCE hG := by
    ext v
    rw [mem_lieCE', mem_lieCE', h]
  funext X
  simp only [piProj, hE]

variable [NeZero N] {n : ℕ} [NeZero n] (a : ℂ)

/-- The operator `Δ'(U)` of the Hessian (Core `def:hessian`) depends on the group only through
`𝔤^c`: its values lie in `𝔤^c`, and their pairings with `𝔤^c` are those of the Hessian form. -/
theorem hessOp'_congr (h : G'.lieC = G.lieC) (ha : a ≠ 0) (U : Config N n) :
    hessOp' a hG' U = hessOp' a hG U := by
  funext A μ x
  have hmem := h ▸ hessOp'_mem a hG' U A μ x
  refine congrArg Subtype.val (trPairing_injective hG
    (a₁ := ⟨_, hmem⟩) (a₂ := ⟨_, hessOp'_mem a hG U A μ x⟩) (LinearMap.ext fun Z ↦ ?_))
  exact mul_left_cancel₀ (pow_ne_zero 4 ha) ((hessOp'_spec a hG' ha U A μ x (h ▸ Z.2)).trans
    (hessOp'_spec a hG ha U A μ x Z.2).symm)

/-- The Hessian `Δ(U)` (Core `def:hessian`) depends on the group only through `𝔤^c`. -/
theorem hessLin_congr (h : G'.lieC = G.lieC) (ha : a ≠ 0) (U : Config N n) :
    hessLin a hG' ha U = hessLin a hG ha U :=
  LinearMap.ext fun A ↦ congrArg (Ds2 a U (D1 a U A) + ·)
    (congrFun (hessOp'_congr hG hG' a h ha U) A)

end Congr

/-! ### The operators of a sequence of domains -/

namespace SequenceOperators

open Lattices

variable {G G' : GaugeGroup N}

section Compressions

variable {n : ℕ} (hG : G.LieInput) (hG' : G'.LieInput)

/-- The compression of the functions on the sites depends on the group only through `𝔤^c`. -/
theorem piF0_congr [NeZero n] (h : G'.lieC = G.lieC) : piF0 (n := n) hG' = piF0 hG := by
  funext D
  ext1 f
  simp only [piF0, piProj_congr hG hG' h]

/-- The compression of the one-forms depends on the group only through `𝔤^c`. -/
theorem piF1_congr (h : G'.lieC = G.lieC) : piF1 (n := n) hG' = piF1 hG := by
  funext D
  ext1 A
  simp only [piF1, piProj_congr hG hG' h]

end Compressions

variable (S : SeqDom) (hG : G.LieInput)

/-- `G'` (Core `def:operators`(ii)) depends on the group only through `𝔤^c`. -/
theorem Gp_congr (hG' : G'.LieInput) (h : G'.lieC = G.lieC) : Gp S hG' = Gp S hG := by
  unfold Gp
  rw [piF0_congr hG hG' h]

/-- **`G'` is the same for the identity component and for the group** (Core `def:operators`(ii)). -/
theorem Gp_identityComponent (hG' : G.identityComponent.LieInput) : Gp S hG' = Gp S hG :=
  Gp_congr S hG hG' G.lieC_identityComponent

end SequenceOperators

namespace SFBounds

open Lattices SequenceOperators

variable [NeZero N] {G G' : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)

section Congr

variable (hG' : G'.LieInput)

/-- The compression of the functions on the determining set depends on the group only through
`𝔤^c`. -/
theorem piB_congr (h : G'.lieC = G.lieC) : piB S hG' = piB S hG := by
  funext D
  ext1 f
  simp only [piB, piProj_congr hG hG' h]

/-- The block inverse `(Q'G'²Q'^*)⁻¹` (Core `def:operators`(iii)) depends on the group only through
`𝔤^c`. -/
theorem blockInvD_congr (h : G'.lieC = G.lieC) : blockInvD S hG' = blockInvD S hG := by
  unfold blockInvD
  rw [piB_congr S hG hG' h, Gp_congr S hG hG' h]

/-- `P` (Core `def:operators`(iii)) depends on the group only through `𝔤^c`. -/
theorem PsD_congr (h : G'.lieC = G.lieC) : PsD S hG' = PsD S hG := by
  unfold PsD
  rw [piB_congr S hG hG' h, Gp_congr S hG hG' h]

/-- `R` (Core `def:operators`(iii)) depends on the group only through `𝔤^c`. -/
theorem RsD_congr (h : G'.lieC = G.lieC) : RsD S hG' = RsD S hG := by
  unfold RsD
  rw [piF0_congr hG hG' h, piB_congr S hG hG' h, Gp_congr S hG hG' h]

/-- `Δ_𝖺` (Core `def:operators`(iv)) depends on the group only through `𝔤^c`. -/
theorem DeltaAD_congr (h : G'.lieC = G.lieC) : DeltaAD S hG' = DeltaAD S hG := by
  funext inN log U aa D ha
  simp only [DeltaAD, hessLin_congr hG hG' _ h, RsD_congr S hG hG' h]

/-- `G = Δ_𝖺⁻¹` (Core `def:operators`(iv)) depends on the group only through `𝔤^c`. -/
theorem GsD_congr (h : G'.lieC = G.lieC) : GsD S hG' = GsD S hG := by
  unfold GsD
  rw [piF1_congr hG hG' h, DeltaAD_congr S hG hG' h]

end Congr

variable (hG' : G.identityComponent.LieInput)

/-- The compression of the functions on the determining set is the same for the identity component
and for the group. -/
theorem piB_identityComponent : piB S hG' = piB S hG :=
  piB_congr S hG hG' G.lieC_identityComponent

/-- **The block inverse `(Q'G'²Q'^*)⁻¹` is the same for the identity component and for the group**
(Core `def:operators`(iii)). -/
theorem blockInvD_identityComponent : blockInvD S hG' = blockInvD S hG :=
  blockInvD_congr S hG hG' G.lieC_identityComponent

/-- `P` is the same for the identity component and for the group (Core `def:operators`(iii)). -/
theorem PsD_identityComponent : PsD S hG' = PsD S hG :=
  PsD_congr S hG hG' G.lieC_identityComponent

/-- `R` is the same for the identity component and for the group (Core `def:operators`(iii)). -/
theorem RsD_identityComponent : RsD S hG' = RsD S hG :=
  RsD_congr S hG hG' G.lieC_identityComponent

/-- `Δ_𝖺` is the same for the identity component and for the group
(Core `def:operators`(iv)). -/
theorem DeltaAD_identityComponent : DeltaAD S hG' = DeltaAD S hG :=
  DeltaAD_congr S hG hG' G.lieC_identityComponent

/-- **`G = Δ_𝖺⁻¹` is the same for the identity component and for the group** (Core
`def:operators`(iv)). -/
theorem GsD_identityComponent : GsD S hG' = GsD S hG :=
  GsD_congr S hG hG' G.lieC_identityComponent

end SFBounds

namespace WalkLocal

open Lattices

variable [NeZero N] {G G' : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)

/-- The block inverse carried to the sites depends on the group only through `𝔤^c`. -/
theorem blockSiteInverse_congr (hG' : G'.LieInput) (h : G'.lieC = G.lieC) :
    blockSiteInverse hG' S = blockSiteInverse hG S := by
  unfold blockSiteInverse
  rw [SFBounds.blockInvD_congr S hG hG' h]

/-- The block inverse carried to the sites is the same for the identity component and for the
group. -/
theorem blockSiteInverse_identityComponent (hG' : G.identityComponent.LieInput) :
    blockSiteInverse hG' S = blockSiteInverse hG S :=
  blockSiteInverse_congr hG S hG' G.lieC_identityComponent

end WalkLocal

end CoreLean
