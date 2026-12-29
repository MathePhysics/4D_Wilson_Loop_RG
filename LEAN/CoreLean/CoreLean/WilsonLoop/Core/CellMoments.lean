module

public import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.WilsonLoop.Core.LargeDomainTerms
public import CoreLean.WilsonLoop.Core.PairSecondMoment
public import CoreLean.WilsonLoop.Core.PartialCovariance

/-!
# The second moments of the kernel of a cell — `lem:cell-energy`, (P)

The proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the second
moments `∑_{x,y} K(x, y) (n(y) − n(x))_κ (n(y) − n(x))_λ` of the kernel `K` of a cell by its
property (P): the sum of the translates of `K` is the polarisation of the family, up to an
exponentially small error.  This file proves the bound.

## Main definitions

* `RegularFamily.cellTotal`: the part of the sum of a family which belongs to a cell, the points in
  the cell and the domains in the cube `Q_c`.

## Main statements

* `HasNearBounds.sum_partialKernel_eq`: the second moments of the kernel of a part of the sum are
  the moments `polarisationPairMoment` of the part, up to the factor `N`.
* `RegularFamily.IsRegular.exists_cellTotal_translate`: the parts of two cells are translates of
  each other.
* `RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le`: the moments of the part of a
  cell are at most `M⁴` times those of the polarisation of the family and an error of the size
  `A e^{−m/4}`, `m = ℓ_𝕋/(M a_{j+1})`.

## Implementation notes

* **(P) for the moments.**  The Core states (P) for the kernels and then takes moments.  Only the
  moments are used, and the sum over both bonds does not change under a translation, so the
  statement is on the moments.
* **The error.**  Let `n = ℓ_𝕋/a_{j+1} = m M` (the `N` of the Core) be the number of the points of
  `T^{(j+1)}` in a direction.  The error is `C M⁴ A e^{−(m/4 − 3)} = C e³ M⁴ A e^{−n/(4M)}`, with
  `A` a multiple of `E₀`.  The Core has `C E₀ M⁸ n⁸ e^{−δ n}`, with a number `δ` which depends on
  the constants of the construction, among them `M`: it is a multiple of `δ₄ = ¼ min{δ₆, M⁻¹}` of
  `prop:polarisation`.  So the error here is at most that of the Core for every `δ ≤ 1/(4M)`,
  hence for `δ ≤ δ₄`; for a `δ` which does not depend on `M` it would not be, for large `n`.  The
  use of the lemma in `lem:cell-smooth`, with `n ≥ 32 M/h`, needs a multiple of `h^{4+β'}` only,
  with a constant which may depend on `M`, and has `e^{−n/(4M)} ≤ e^{−8/h}`.
* **No powers of `n`.**  The rest, the domains outside the cubes `Q_c` of their points, is one part
  of the sum over all base points.  Its polarisation decays in the distance of the bonds by itself
  (`HasNearBounds.isPolarisationDecay`), so its moments have no power of `n`.

## References

* Core `lem:cell-energy`, the proof, (P) and "The moments".
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices
  SequenceIndex Polarisation RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The second moments of the kernel of a part** about any site `p` (Core `lem:cell-energy`, the
proof, "The moments"): `N ∑_{x,y} n_κ(y − x) n_λ(y − x) K_{μν}(x, y)` are the moments
`polarisationPairMoment` of the part. -/
theorem HasNearBounds.sum_partialKernel_eq {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S}
    {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S}
    {r A κ δ : ℝ} (hN : HasNearBounds c E r A κ δ) [Nontrivial (GaugeGroup.LieSpace hG)]
    {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : ∀ B₁ B₂, partialForm S c E D B₁ B₂ = ∑ b, ∑ b', T b b' * Matrix.trace
      ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (p : Site (nn (hS S) S.mT S.k j)) (μ ν κ' l : Fin 4) :
    N * ∑ x, ∑ y, ((nc (y - x) κ' : ℝ) * (nc (y - x) l : ℝ)) • partialKernel T p μ ν x y =
      polarisationPairMoment F μ ν κ' l := by
  subst hn
  rw [polarisationPairMoment, Finset.mul_sum, ← Equiv.sum_comp (Equiv.subRight p)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft (x - p))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hN.polarisationCoeff_eq hD rfl hF hT, Equiv.coe_addLeft, Equiv.subRight_apply]
  beta_reduce
  rw [add_sub_cancel_left, mul_smul_comm, partialKernel, sub_add_cancel, add_right_comm (x - p) z p,
    sub_add_cancel]
  rfl

/-! ### The moments of a cell -/

section Cell

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- **The part of the sum of a family which belongs to a cell** (Core `eq:cell-energy`): for the
cube `a` of `π_{j+1}` with the centre `c`, `B ↦ ∑_{z ∈ a} 𝐄(Q_c, U(B), z)`, the sum over the points
`z` of `T^{(j+1)}` in `a` of the terms of the domains in `Q_c`, at configurations `U(B)`. -/
def RegularFamily.cellTotal (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (s : ℂ)
    (hG : G.LieInput) {V : Type*} (U : V → Config N C.size) (a : (C.pi (j + 1) hj).Idx) (B : V) :
    ℂ :=
  ∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites a),
    E.sumIn s hG (siteBox ((C.pi (j + 1) hj).centre a) (C.size / 4 - 1)) (U B) z

namespace RegularFamily.IsRegular

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
  {P₀ : DerivedConstants P.setting.hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
  {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}

/-- **The parts of the cells are translates of each other** (Core `lem:cell-energy`, the proof,
(P)): for two cubes `a`, `a'` of `π_{j+1}` the translation of the unit fields by `a' − a` takes the
part of `a'` at the minimal configurations to that of `a`, near `0`. -/
theorem exists_cellTotal_translate (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀)
    (hL : 28 ≤ C.L) (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) (a a' : (C.pi (j + 1) hj).Idx) :
    ∃ s, E.cellTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) a' ∘
          permField (GaugeGroup.LieSpace P.setting.hG) (translateBond s) 1 =ᶠ[𝓝 0]
      E.cellTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) a := by
  have hsite : (LatticeSymm.translation (a' - a)).site a = a' := by
    rw [LatticeSymm.translation_site, add_sub_cancel]
  have hΛ : (siteBox ((C.pi (j + 1) hj).centre a) (C.size / 4 - 1)).image
      ((C.pi (j + 1) hj).liftSymm (.translation (a' - a))).site =
        siteBox ((C.pi (j + 1) hj).centre a') (C.size / 4 - 1) := by
    rw [LatticeSymm.image_siteBox, ← CubeGrid.centre_site, hsite]
  have hS : ((C.pi (j + 1) hj).sites a).image
      ((C.pi (j + 1) hj).liftSymm (.translation (a' - a))).site = (C.pi (j + 1) hj).sites a' := by
    rw [← CubeGrid.unionSites_singleton, ← CubeGrid.unionSites_image_site, Finset.image_singleton,
      hsite, CubeGrid.unionSites_singleton]
  have key := hE.eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv hP₀ hP hL H hK hR hLe hα₀ hα₁
    (k := .translation (a' - a)) (fun _ ↦ rfl)
    (C.toScales.fitsHalfTorus_siteBox ((C.pi (j + 1) hj).centre a)) ((C.pi (j + 1) hj).sites a)
  rw [hΛ, hS, CubeGrid.refineSymm_translation (C.cells_side_dvd_pi hj),
    LatticeSymm.fieldEquiv_translation] at key
  exact ⟨_, key⟩

/-- **The second moments of the part of a cell** (Core `lem:cell-energy`, the proof, (P) and "The
moments"): let `F` be the total of the family at the minimal configurations, invariant near `0`
under the translations of `T^{(j+1)}`.  Then the moments `polarisationPairMoment` of the part of a
cell are at most `M⁴` times

`‖∑_x Π_{μν}(x) x_κ x_λ‖ + N C_ρ A e^{−(¼ m − 3)} ∑_{v ∈ ℤ⁴} |v|² e^{−½ρ|v|}`,

`Π` the polarisation of `F` and `m = ℓ_𝕋/(M a_{j+1})`.  The cells are translates of each other and
have the sum `F`, up to the domains which do not lie in the cube `Q_c` of their point; these are
large (`CubeSystem.le_linearSize_of_mem_outerDomains`).  One unit of the rate `κ` is spent for
them.  As `m = n/M`, `n = ℓ_𝕋/a_{j+1}`, the error is of the size `e^{−n/(4M)}`: at most the error
`M⁸ n⁸ e^{−δ n}` of the Core, up to a constant, for `δ ≤ 1/(4M)`. -/
theorem norm_polarisationPairMoment_cellTotal_le (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (H : K.IsMinimalOrbit hr P.setting.hG)
    (hK : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)) (hR : 27 ≤ R)
    (hLe : C.L ≤ C.L ^ e) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ}
    (hN : HasNearBounds c E.toTermFamily r₁ A κ₁ δ)
    (hκ₁ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ₁) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * C.M ≤ 1)
    (hF : ∀ s, E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) ∘
          permField (GaugeGroup.LieSpace P.setting.hG) (translateBond s) 1 =ᶠ[𝓝 0]
      E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj))
    (a : (C.pi (j + 1) hj).Idx) (μ ν κ' l : Fin 4) :
    ‖polarisationPairMoment (E.cellTotal (C.spacing 0 : ℂ) P.setting.hG
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj) a) μ ν κ' l‖ ≤
      (C.M : ℝ) ^ 4 * (‖polarisationMoment (E.torusTotal (C.spacing 0 : ℂ) P.setting.hG
          (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj)) μ ν κ' l‖ +
        N * kernelDecayConst ρ * (A * Real.exp (-(((C.pi (j + 1) hj).num : ℝ) / 4 - 3))) *
          expMoment 4 2 (ρ / 2)) := by
  have hpart := fun Λ S ↦ hE.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi hP₀ hP hL H hK
    hR hLe c hα₀ hα₁ Λ S
  have hn := (C.toScales.cellNum_eq_nn hj).symm
  set U := torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj
  set d₀ := ((C.pi (j + 1) hj).num : ℝ) / 4 - 3
  -- the rest, as a part of the sum of the large terms
  set F' : (Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG) → ℂ := fun B ↦
    partialPhi C.seqDom c (largeTerms E.toTermFamily (j + 1) d₀) (C.outerDomains hj)
      (zoneField C.seqDom P.setting.pair hj hn B)
  have hD' : ∀ y, C.outerDomains hj y ⊆ polDomains C.seqDom hj (levelPoint C.seqDom (j + 1) y) :=
    fun y ↦ Finset.sdiff_subset
  have hN' := hN.largeTerms (κ' := κ₁ - 1) (by linarith) d₀
  rw [sub_sub_cancel, neg_one_mul] at hN'
  have hdec := hN'.isPolarisationDecay hD' (by linarith) hρ hρδ (by
    simpa [CubeSystem.M, C.seqDom_L] using hρM) hn (F := F') (Eventually.of_forall fun _ ↦ rfl)
  have hrest : partialPhi C.seqDom c (largeTerms E.toTermFamily (j + 1) d₀) (C.outerDomains hj) =
      partialPhi C.seqDom c E.toTermFamily (C.outerDomains hj) :=
    partialPhi_largeTerms fun _ _ hX ↦ CubeSystem.le_linearSize_of_mem_outerDomains hj hX
  have hsum : ∀ᶠ B in 𝓝 0, E.torusTotal (C.spacing 0 : ℂ) P.setting.hG U B =
      ∑ a, E.cellTotal (C.spacing 0 : ℂ) P.setting.hG U a B + F' B := by
    filter_upwards [hpart Finset.univ Finset.univ, eventually_all.2 fun a : (C.pi (j + 1) hj).Idx ↦
      hpart (siteBox ((C.pi (j + 1) hj).centre a) (C.size / 4 - 1)) ((C.pi (j + 1) hj).sites a)]
      with B h₁ h₂
    rw [show E.torusTotal (C.spacing 0 : ℂ) P.setting.hG U B = _ by
      simpa [RegularFamily.torusTotal, CubeGrid.pointsIn] using h₁, CubeSystem.cellDomains_univ,
      CubeSystem.partialPhi_eq_sum_innerDomains]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ (h₂ a).symm) (congrFun hrest _).symm
  have key := norm_polarisationPairMoment_le_of_translates
    (fun a ↦ hN.contDiffAt_of_eventually_eq (CubeSystem.innerDomains_subset hj a) hn (hpart _ _))
    (hN'.contDiffAt_of_eventually_eq hD' hn (Eventually.of_forall fun _ ↦ rfl)) hsum hF
    (fun a a' ↦ hE.exists_cellTotal_translate hP₀ hP hL H hK hR hLe hα₀ hα₁ a a') hdec (half_pos hρ)
    a μ ν κ' l
  -- the number of the cells
  have hm : (0 : ℝ) < (C.pi (j + 1) hj).num := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hcard : (Fintype.card (C.pi (j + 1) hj).Idx : ℝ) = ((C.pi (j + 1) hj).num : ℝ) ^ 4 := by
    simp [CubeGrid.Idx, ZMod.card]
  have hnum : (C.cellNum (j + 1) : ℝ) = C.M * (C.pi (j + 1) hj).num := by
    have h₁ := (C.pi (j + 1) hj).side_mul_num.trans (C.cells (j + 1) hj).side_mul_num.symm
    rw [C.pi_side hj, C.toScales.cells_side, mul_assoc, mul_left_comm] at h₁
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left (pow_pos C.L_pos _) h₁).symm
  rw [hcard, hnum, mul_pow, mul_comm ((C.M : ℝ) ^ 4), mul_assoc] at key
  exact le_of_mul_le_mul_left key (by positivity)

end RegularFamily.IsRegular

end Cell

end WilsonLoop

end CoreLean
