module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.ChainFieldDecay

/-!
# The fields of the chain on the body off the first enlargement of the component

The fields `𝐇₃`, `𝐇₂`, `𝐇₁` of the chain decay away from the union `𝒵` of all treated components
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:kept-anchors`(i);
`Core/ChainFieldDecay.lean`): `N(𝐇; z) + [𝐇]_β(z) ≤ K e^{-δ d(z, 𝒵)}`.  The bound of `ω'_T`
(`prop:lumped-real`) reads them on `𝖻_X^{∼k} ∖ X^{∼1}` only, the place of the outer bonds of the
links of the body (`Label.IsBodySeq.mem_bondsWithin_sdiff`).  This set has the distance `M R_n a_n`
from `X`, and from the other treated components since `X` is free
(`def:treated-components`(v)), so that there

`a_n ‖𝐇‖ ≤ K e^{-δ M R_n}`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.le_siteDist_treatedRegion`: the distance.
* `CoreLean.WilsonLoop.Label.AreSmallOld.spacing_mul_norm_le_of_unitDecaysFrom`: the bound.

## References

* Core, `prop:lumped-real`, `lem:kept-anchors`(i), `def:wilson-part`, `def:treated-components`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.Blocks

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X X' : Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ}

/-- **The domains of the body are far from the other components** (Core, `def:wilson-part`), at the
distance `M R_n a_n`.  By `def:treated-components`(v) the set `X^{∼(2c+2)}` with `c ≥ 3` meets no
other component, and `𝖻_X^{∼3} ⊆ X^{∼5}`. -/
theorem IsSmallOld.distGE_bodyDomain (hX : ℓ.IsSmallOld P X) (hX' : X' ∈ ℓ.largeComponents)
    (hne : X' ≠ X) (hk : k ≤ 3) :
    DistGE (C.M * C.R n * C.L ^ n) (ℓ.bodyDomain X k) ((C.pi n ℓ.ord_le).unionSites X') := by
  have hw := P.three_le_width
  have h := (C.r n ℓ.ord_le).distGE_enlargeSites_compl 1 (ℓ.componentNbhd X 5)
  rw [one_mul, CubeSystem.r_side] at h
  refine h.mono le_rfl (bodyDomain_subset_componentNbhd hk) fun x hx' ↦ mem_compl.2 fun hx ↦ ?_
  rw [componentNbhd, CubeGrid.enlargeSites_enlargeSites, ← hX.unionSites_cover,
    CubeGrid.enlargeSites_unionSites] at hx
  exact disjoint_left.1 (hX.free X' hX' hne)
    (Cubes.enlargeIter_mono_left (by omega) _ (CubeGrid.mem_unionSites.1 hx))
    (Cubes.subset_enlargeIter _ _ (CubeGrid.mem_unionSites.1
      (CubeGrid.unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X' hx')))

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
include h𝒳 hX

/-- **The body off `X^{∼1}` is far from the treated components** (Core, `prop:lumped-real`,
`def:distance`): the weighted distance of a sequence of the order `n` from a site of
`𝖻_X^{∼k} ∖ X^{∼1}` to the union `𝒵` of all treated components is at least `M R_n`. -/
theorem le_siteDist_treatedRegion {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} (hD : D.Ω (n + 1) = ∅) (hk : k ≤ 3) {z v : Site C.size}
    (hz : z ∈ ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) (hv : v ∈ ℓ.treatedRegion 𝒳) :
    (C.M * C.R n : ℝ) ≤ D.siteDist z v := by
  obtain ⟨hzB, hzX⟩ := mem_sdiff.1 hz
  obtain ⟨X', hX', hvX'⟩ := mem_treatedRegion.1 hv
  have key : C.M * C.R n * C.L ^ n ≤ dinf z v - 1 := by
    rcases eq_or_ne X' X with rfl | hne
    · have h := (C.r n ℓ.ord_le).distGE_enlargeSites_compl 1 ((C.pi n ℓ.ord_le).unionSites X')
      rw [one_mul, CubeSystem.r_side] at h
      rw [dinf_comm]
      exact h v hvX' z (mem_compl.2 hzX)
    · exact (h𝒳 X hX).distGE_bodyDomain (h𝒳 X' hX').mem_largeComponents hne hk z hzB v hvX'
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist hD z v)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) n)]
  exact_mod_cast key.trans (Nat.sub_le _ _)

/-- **The fields of the chain on the body off `X^{∼1}`** (Core, `prop:lumped-real`, the bound of
`ω'_T` in its proof; `lem:kept-anchors`(i)): let the field `Ad_u𝐇`, for a transformation `u` with
values in `G`, decay from the union of all treated components with the constant `K` at the rate `δ`,
as `Label.AreSmallOld.unitDecaysFrom_firstField` and its two companions state it for the fields of
the chain.  If the sequence of the field has its last domain `Ω_n` on `𝖻_X^{∼k} ∖ X^{∼1}`, then
there `a_n‖𝐇‖ ≤ K e^{-δMR_n}`. -/
theorem spacing_mul_norm_le_of_unitDecaysFrom {G : GaugeGroup N} {e e' e₁ R R' R₁ : ℕ}
    {he : e ≤ C.mT} {he' : e' ≤ C.mT} {he₁ : e₁ ≤ C.mT} [NeZero R₁]
    {𝔖 : LocalisedSetting he R he' R'} {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
    (hD₁ : D₁.Ω (n + 1) = ∅) (hD : 𝔖.D.Ω (n + 1) = ∅) (hk : k ≤ 3)
    (hΩ : ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 ⊆ 𝔖.D.Ω n) {V : Finset (Site C.size)}
    (hV : ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 ⊆ V) {β δ K : ℝ} {U : Config N C.size}
    {H : Form1 N C.size} {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x ∈ ℓ.bodyDomain X k \ ℓ.componentNbhd X 1, u x ∈ G.carrier)
    (h : 𝔖.UnitDecaysFrom D₁ V (ℓ.treatedRegion 𝒳) β δ K U (AdF1 u H)) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1)) :
    C.spacing n * ‖H b.1 b.2‖ ≤ K * Real.exp (-(δ * (C.M * C.R n))) := by
  have hz := (mem_bondsIn.1 hb).1
  have hsc : 𝔖.D.toDomSeq.sc b.2 = n :=
    DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (hΩ hz) (coe_eq_empty.2 hD)
  refine le_trans ?_ (h b.2 (hV hz) _ fun v hv ↦ h𝒳.le_siteDist_treatedRegion hX hD₁ hk hz hv)
  have hn := C.spacing_pos n
  have hcomp : ‖H b.1 b.2‖ ≤ ‖fun μ ↦ AdF1 u H μ b.2‖ := by
    refine Eq.trans_le ?_ (norm_le_pi_norm (fun μ ↦ AdF1 u H μ b.2) b.1)
    exact (G.opNorm_Ad (hu _ hz) _).symm
  rw [unitNorm, DomainSeq.spacingAt, hsc]
  refine (mul_le_mul_of_nonneg_left hcomp hn.le).trans ?_
  refine (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right 𝔖.unitHolder_nonneg)
  positivity

end AreSmallOld

end Label

end CoreLean.WilsonLoop
