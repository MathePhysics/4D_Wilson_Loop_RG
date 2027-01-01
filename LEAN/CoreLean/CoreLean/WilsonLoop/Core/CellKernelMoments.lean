module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellTotalMoments
public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The moments of the kernel of a cell — Core `lem:cell-energy`, "The moments"

The proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) concludes, for a
family whose polarisation has vanishing second moments, that the moments
`T_{μκ,νλ} = ∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)` of the kernel `K` of a cell vanish up to an
exponentially small error.  This file joins the steps: the coefficients of the part of a cell
(`HasNearBounds.exists_isDecayingCoeff`), the properties of their kernel
(`RegularFamily.IsInvariant.isCellKernel_partialKernel`), its second moments in the difference of
the bonds (`RegularFamily.IsInvariant.norm_polarisationPairMoment_cellTotal_le`) and the algebra of
the moments (`IsCellKernel.norm_pairMoment_le`).

## Main definitions

* `CubeSystem.cellPoint`: the centre of a cell as a point of `T^{(j+1)}`.
* `CubeSystem.cellPoints`: the `M⁴` points of `T^{(j+1)}` in a cell.

## Main statements

* `RegularFamily.IsInvariant.exists_norm_pairMoment_partialKernel_le`: if the second moments of the
  polarisation of a family are at most `η`, the moments of the kernel of a cell are at most `M⁴ η`
  up to exponentially small errors.

## Implementation notes

* The errors are explicit: `C M⁴ A e^{−(m/4 − 3)}`, `m = n/M`, for the domains outside the cubes
  `Q'_c` (`Core/CellTotalMoments.lean`), and `C (n + 2)¹³ M⁴ A e^{−ρ(n/2 − 2)}` from the seam of the
  torus, `n = ℓ_𝕋/a_{j+1}`.

## References

* Core `lem:cell-energy`, the proof, "The kernel of the cell" and "The moments".
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices
  SequenceIndex Polarisation RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

namespace CubeSystem

variable (C hj) in
/-- **The centre of a cell as a point of `T^{(j+1)}`** (Core `def:grids`): the centre of a cube of
`π_{j+1}` is the centre of a cell of `T^{(j+1)}`. -/
def cellPoint (a : (C.pi (j + 1) hj).Idx) :
    Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) :=
  (C.levelCellEquiv hj).symm ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre a))

variable (C hj) in
/-- The points of `T^{(j+1)}` in a cell. -/
def cellPoints (a : (C.pi (j + 1) hj).Idx) :
    Finset (Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))) :=
  ((C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites a)).map
    (C.levelCellEquiv hj).symm.toEmbedding

/-- A cell has `M⁴` points of `T^{(j+1)}`. -/
theorem card_cellPoints (a : (C.pi (j + 1) hj).Idx) : (C.cellPoints hj a).card = C.M ^ 4 := by
  rw [cellPoints, Finset.card_map, ← CubeGrid.unionSites_singleton,
    CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hj), Finset.card_singleton, one_mul,
    C.pi_side hj, C.toScales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]

/-- The points outside a cell have no domains of the cell. -/
theorem cellDomains_eq_empty_of_notMem_cellPoints {Λ : Finset (Site C.size)}
    {a : (C.pi (j + 1) hj).Idx} {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    (hy : y ∉ C.cellPoints hj a) : C.cellDomains hj Λ ((C.pi (j + 1) hj).sites a) y = ∅ :=
  cellDomains_eq_empty fun h ↦ hy <|
    Finset.mem_map.2 ⟨_, h, (C.levelCellEquiv hj).symm_apply_apply y⟩

/-- The points of a cell are within `M a_{j+1}` of its centre. -/
theorem dist_cellPoint_le {a : (C.pi (j + 1) hj).Idx}
    {y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))} (hy : y ∈ C.cellPoints hj a) :
    dist (levelPoint C.seqDom (j + 1) y) (levelPoint C.seqDom (j + 1) (C.cellPoint hj a)) /
      sp C.seqDom.L C.seqDom.k (j + 1) ≤ (C.seqDom.L : ℝ) ^ C.seqDom.mM := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
  rw [levelPoint_eq_emb_centre (hj := hj), levelPoint_eq_emb_centre (hj := hj), cellPoint,
    Equiv.coe_toEmbedding, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    CubeGrid.centre_cubeOf_centre (C.cells_side_dvd_pi hj)]
  refine div_le_of_le_mul₀ (Lattices.sp_pos (k := C.seqDom.k) C.seqDom.Lpos _).le
    (by positivity) ?_
  have h := CubeGrid.dinf_le_side_sub_one_of_mem_sites (CubeGrid.mem_pointsIn.1 hz)
    ((C.pi (j + 1) hj).centre_mem_sites a)
  rw [C.pi_side hj] at h
  have hd := C.toScales.dist_emb ((C.cells (j + 1) hj).centre z) ((C.pi (j + 1) hj).centre a)
  refine hd.trans_le ?_
  rw [show sp C.seqDom.L C.seqDom.k (j + 1) = C.spacing (j + 1) from C.toScales.sp_eq_spacing _,
    C.toScales.spacing_eq_pow_mul (j + 1), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (C.toScales.spacing_pos 0).le
  exact_mod_cast h.trans (Nat.sub_le _ _)

end CubeSystem

/-- **The moments of the kernel of a cell** (Core `lem:cell-energy`, the proof, "The moments"): for
a simple group there is a number `C_G`, which depends on the group only, with the following
property.  Let `𝐄` be a family which is invariant on sets of pairs which contain the small fields
(`RegularFamily.IsInvariant`, `HasSmallFields`), whose total at the minimal configurations is
invariant near `0` under the translations of `T^{(j+1)}` and has second moments of at most `η`.
Then the second derivative of the part of the cell `a` has coefficients `T` whose kernel about the
centre of the cell has the properties (W), (S), (Perm), (Dec) of `IsCellKernel`, with the constant
`C_G M⁴ A`, and whose moments `∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)` are at most `M⁴ η` up to
exponentially small errors. -/
theorem RegularFamily.IsInvariant.exists_norm_pairMoment_partialKernel_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k} {P : PairSpaceParams N C G}
      {P₀ : DerivedConstants hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
      {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
      {𝔘 : PairSets N (C.pi (j + 1) hj)},
      IsCellTorus P P₀ K hr he R hj →
      E.IsInvariant G 𝔘 → HasSmallFields hG (C.spacing 0 : ℂ) 𝔘 →
      ∀ {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ},
      HasNearBounds c E.toTermFamily r₁ A κ₁ δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ₁ →
      ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ δ → 2 * ρ * C.M ≤ 1 →
      (∀ s, E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj) ∘
            permField (GaugeGroup.LieSpace hG) (translateBond s) 1 =ᶠ[𝓝 0]
        E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)) →
      ∀ {η : ℝ}, (∀ μ ν κ' l, ‖polarisationMoment (E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)) μ ν κ' l‖ ≤ η) →
      ∀ a : (C.pi (j + 1) hj).Idx,
        ∃ T : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
            LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ,
          HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
            (C.cellDomains hj
              (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))) T ∧
          IsCellKernel (partialKernel T (C.cellPoint hj a)) (C_G * (C.M : ℝ) ^ 4 * A) ρ ∧
          ∀ μ κ' ν l, ‖pairMoment (partialKernel T (C.cellPoint hj a)) μ κ' ν l‖ ≤
            (C.M : ℝ) ^ 4 * (η + N * kernelDecayConst ρ *
              (A * Real.exp (-(((C.pi (j + 1) hj).num : ℝ) / 4 - 3))) * expMoment 4 2 (ρ / 2)) +
            10 * ((C.cellNum (j + 1) : ℝ) + 2) ^ 13 * (C_G * (C.M : ℝ) ^ 4 * A *
              Real.exp (-ρ * ((C.cellNum (j + 1) : ℝ) / 2 - 2))) := by
  have := hsimple.nontrivial_lieSpace hG
  obtain ⟨C_G, hC_G, hcoeff⟩ :=
    HasNearBounds.exists_isDecayingCoeff hG G.isClosed_mats (hsimple.simpleLie hG)
  refine ⟨C_G, hC_G, ?_⟩
  intro C j hj P P₀ r hr L K e he R _ E 𝔘 h𝕋 hE h𝔘 c r₁ A κ₁ δ hN
    hκ₁ ρ hρ hρδ hρM hF η hη a
  have hD := CubeSystem.cellDomains_subset (hj := hj)
    (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a)
  obtain ⟨T, hT, hdec⟩ := hcoeff hN hD (by linarith) hρ.le hρδ
    (by simpa [CubeSystem.M, C.seqDom_L] using hρM)
    (fun y hy ↦ CubeSystem.cellDomains_eq_empty_of_notMem_cellPoints hy)
    (fun y hy ↦ CubeSystem.dist_cellPoint_le hy)
  rw [CubeSystem.card_cellPoints, Nat.cast_pow] at hdec
  have hA := hN.nonneg
  have hKer : IsCellKernel (partialKernel T (C.cellPoint hj a)) _ ρ :=
    hE.isCellKernel_partialKernel hsimple h𝕋 h𝔘 hN a hT
    (by positivity) hρ.le hdec
  refine ⟨T, hT, hKer, fun μ κ' ν l ↦ ?_⟩
  have hn := (C.toScales.cellNum_eq_nn hj).symm
  have heven : Even (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) :=
    hn ▸ (even_two_mul _ : Even (C.cellNum (j + 1)))
  have key := hKer.norm_pairMoment_le heven hρ.le (η := (C.M : ℝ) ^ 4 * (η +
    N * kernelDecayConst ρ * (A * Real.exp (-(((C.pi (j + 1) hj).num : ℝ) / 4 - 3))) *
      expMoment 4 2 (ρ / 2))) (fun μ ν κ' l ↦ ?_) μ κ' ν l
  · rwa [show ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1) : ℕ) : ℝ) = C.cellNum (j + 1) from
      congrArg _ hn] at key
  have h₁ := hE.norm_polarisationPairMoment_cellTotal_le h𝕋 h𝔘 hN hκ₁ hρ hρδ
    hρM hF a μ ν κ' l
  rw [← hN.sum_partialKernel_eq (F := E.cellTotal (C.spacing 0 : ℂ) hG
    (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj) a) hD hn
    (hE.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
      h𝕋.good h𝕋.same h𝕋.le_L h𝕋.orbit h𝕋.fits h𝕋.le_R h𝕋.le_pow c h𝔘 _ _)
    hT (C.cellPoint hj a), norm_mul, Complex.norm_natCast] at h₁
  refine (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (NeZero.pos N))).trans
    (h₁.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hη μ ν κ' l) _) (by positivity)

/-- Special case of `RegularFamily.IsInvariant.exists_norm_pairMoment_partialKernel_le`. -/
theorem RegularFamily.IsRegular.exists_norm_pairMoment_partialKernel_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (hG : G.LieInput) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k} {P : PairSpaceParams N C G}
      {P₀ : DerivedConstants hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
      {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ},
      IsCellTorus P P₀ K hr he R hj →
      0 < α₀ → 0 < α₁ →
      E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      ∀ {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ},
      HasNearBounds c E.toTermFamily r₁ A κ₁ δ → 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ₁ →
      ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ δ → 2 * ρ * C.M ≤ 1 →
      (∀ s, E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj) ∘
            permField (GaugeGroup.LieSpace hG) (translateBond s) 1 =ᶠ[𝓝 0]
        E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)) →
      ∀ {η : ℝ}, (∀ μ ν κ' l, ‖polarisationMoment (E.torusTotal (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)) μ ν κ' l‖ ≤ η) →
      ∀ a : (C.pi (j + 1) hj).Idx,
        ∃ T : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
            LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ,
          HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
            (C.cellDomains hj
              (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))) T ∧
          IsCellKernel (partialKernel T (C.cellPoint hj a)) (C_G * (C.M : ℝ) ^ 4 * A) ρ ∧
          ∀ μ κ' ν l, ‖pairMoment (partialKernel T (C.cellPoint hj a)) μ κ' ν l‖ ≤
            (C.M : ℝ) ^ 4 * (η + N * kernelDecayConst ρ *
              (A * Real.exp (-(((C.pi (j + 1) hj).num : ℝ) / 4 - 3))) * expMoment 4 2 (ρ / 2)) +
            10 * ((C.cellNum (j + 1) : ℝ) + 2) ^ 13 * (C_G * (C.M : ℝ) ^ 4 * A *
              Real.exp (-ρ * ((C.cellNum (j + 1) : ℝ) / 2 - 2))) :=
  let ⟨C_G, hC_G, H⟩ := IsInvariant.exists_norm_pairMoment_partialKernel_le hsimple hG
  ⟨C_G, hC_G, fun h𝕋 hα₀ hα₁ hE ↦ H h𝕋 hE.isInvariant
    (hasSmallFields_pairSpace h𝕋.good h𝕋.same h𝕋.le_L _ hα₀ hα₁)⟩

end WilsonLoop

end CoreLean
