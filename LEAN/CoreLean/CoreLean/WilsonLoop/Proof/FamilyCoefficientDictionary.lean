module

public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.RegularTermsLink
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting
public import CoreLean.WilsonLoop.Proof.PolarisationCoefficients
public import CoreLean.MinSums12
public import CoreLean.PolarisationProp

/-!
# The coefficient `β(𝐄)` of a family on the torus and of its terms on the sequences of domains

Core `def:polarisation` attaches to a family `𝐄` of regular terms of the scale `j` the coefficient
`β(𝐄) = Σ_x Π_{12}(x) x₁x₂`, the second moment of the kernel of the polarisation of
`Φ(B) = Σ_z 𝐄(𝕋, U_j(e^{iB}), z)`.  The library has two encodings of it.  The first reads `Φ` at our
minimal configurations and takes `D²Φ(0)` over the real fields, with the scalar product
`⟨X, Y⟩ = N⁻¹ Tr XY` of `𝔤` and the first two directions (`DensityConstants.familyCoeff`,
`polarisationBeta`).  The second reads the terms on a sequence of domains (`regularTermFamily`) at
the configurations `e^{ia₀ℋ(B)}` of a chart, takes the complex derivative, the trace form `Tr XY`
and the second and third directions (upstream's `polPhi`, `polForm`, `Cover.polBeta`).  This file
proves that the first is `N` times the second.

## Main statements

* `RetainedSmallField.polBeta_eq_sum_zero_one`: the coefficient does not depend on the plane, by the
  invariance of the coefficients under the permutations of the directions
  (Core `prop:polarisation`(ii)).
* `WilsonLoop.polarisationBeta_eq_mul_polBeta`: `β(F) = N β(P)` for a complex function `F` of the
  real fields which is `Φ` near `0`, if `P` are the coefficients of the polarisation of `Φ`.
* `WilsonLoop.DensityConstants.eventually_familyTotal_eq_polPhi`: the total of a family at our
  minimal configurations is `Φ` near `0`.
* `WilsonLoop.DensityConstants.familyCoeff_eq_mul_polBeta`: `β(𝐄) = N β(P)`.

## Implementation notes

* The identity is exact.  The moments of a kernel in two planes agree up to an exponentially small
  error for the general symmetries (Core `prop:polarisation`(iv)), as the reflections of the
  directions do not preserve the coordinates in `(-n/2, n/2]`; a permutation of the directions does.
* The minimal configurations are gauge transforms of those of the chart
  (`eventually_torusMovedMinimiser_eq_gauge_zoneE`), and the terms are gauge invariant at the pairs
  of the chart, which lie in every class of pairs for small fields (upstream's
  `minimal_sums_complete`).

## References

* Core `def:polarisation`, `prop:polarisation`, `def:regular-terms`, `lem:minimal-sums`.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The plane of the coefficient -/

namespace RetainedSmallField

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The coefficient of a kernel does not depend on the plane** (Core `prop:polarisation`(ii),
`eq:coefficient`): if the coefficients `P` are invariant under the isometries of the torus, then the
moment `Σ_x Π_{12}(x) x₁x₂` in the directions `1, 2 : Fin 4` (`Cover.polBeta`) is that in the
directions `0, 1`. -/
theorem polBeta_eq_sum_zero_one
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : IsIsometryInvariant S Q hj P) :
    Cover.polBeta S Q hj P =
      ∑ x, polK S Q hj P 0 1 x * ((Polarisation.nc x 0 : ℂ) * (Polarisation.nc x 1 : ℂ)) := by
  -- the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the directions
  let π : Equiv.Perm (Fin 4) := finRotate 4
  have hε : Polarisation.IsSign fun _ ↦ 1 := fun _ ↦ Or.inl rfl
  have hs : Polarisation.shiftv (fun _ ↦ 1) π 0 1 = 0 := by simp [Polarisation.shiftv]
  have hx (x : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
      Polarisation.rT (fun _ ↦ 1) hε π 0 x (π κ) = x κ := by
    simp [Polarisation.rT]
  rw [Cover.polBeta, ← (Polarisation.rT (fun _ ↦ 1) hε π 0).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := polK_sym S Q hj P hP hε π 0 1 x
  rw [hs] at h
  have h₁ := hx x 0
  have h₂ := hx x 1
  rw [show π 0 = 1 from by decide] at h h₁
  rw [show π 1 = 2 from by decide] at h h₂
  rw [h, Polarisation.nc, Polarisation.nc, h₁, h₂]
  simp [Polarisation.nc]

/-- **`Φ` is holomorphic at `0`** for a family of old terms in a setting of `prop:polarisation`; for
regular terms this is `RegularTerms.contDiffAt_polPhi`. -/
theorem OldFamily.contDiffAt_polPhi {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ}
    {hj : j ≤ S.k} {α₀ α₁ E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) (c : ZoneChart S Q univ j hj)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good)
    (hQ : Q.IsPolarisationSetting P₀) (hj1 : 1 ≤ j)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) : ContDiffAt ℂ 2 (polPhi S c T.E) 0 := by
  obtain ⟨hL, hSame, hϱ, hM, hβd⟩ := hQ
  obtain ⟨a₆, _, _, _, _, _, ha₆, -, -, -, -, -, hsums⟩ :=
    minimal_sums_complete G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨⟨ϱ, -, hϱ0, -, -, -, hT⟩, -⟩ := hsums S Q hL hSame hϱ hM hβd hj1 hj c (lt_min hα₀ ha₆)
    (lt_min hα₁ ha₆) (min_le_right _ _) (min_le_right _ _)
  exact ((hT (T.mono (min_le_left α₀ a₆) (min_le_left α₁ a₆))).1 0 (by rwa [norm_zero])).contDiffAt

end RetainedSmallField

namespace WilsonLoop

/-! ### The polarisation over the real fields -/

section Polarisation

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **The kernel of a complex function of the real fields is `N` times upstream's kernel** (Core
`def:polarisation`(ii)): if `F = Φ ∘ ι` near `0`, with `ι` the inclusion of the real fields
(`zoneField`), and `P` are the coefficients of the polarisation of `Φ` for the trace form `Tr XY`,
then `Π_{μν}(x) = N P(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)` for the scalar product `⟨X, Y⟩ = N⁻¹ Tr XY`.  For
real `F` this is `RegularTermsPresentation.polarisationKernel_eq`. -/
theorem polarisationKernel_eq_mul_polK [Nontrivial (GaugeGroup.LieSpace hG)]
    {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S}
    (hΦ : ContDiffAt ℂ 2 (polPhi S c E) 0) {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = polPhi S c E (zoneField S Q hj hn B))
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : IsPolarisationCoeff S c E P)
    (μ ν : Fin 4) (x : Site n) :
    polarisationKernel F μ ν x = N * polK S Q hj P μ ν (x.cast hn.symm) := by
  simpa only [polarisationKernel, polK, levelBondEquiv_apply, Site.cast_zero] using
    polarisationCoeff_eq_mul_of_zoneField hΦ hn hF hP (μ, 0) (ν, x)

/-- **The coefficient of a complex function of the real fields is `N` times upstream's** (Core
`eq:coefficient`): in the setting of `polarisationKernel_eq_mul_polK`, `β(F) = N β(P)` if the
coefficients `P` are invariant under the isometries of the torus. -/
theorem polarisationBeta_eq_mul_polBeta [Nontrivial (GaugeGroup.LieSpace hG)]
    {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S}
    (hΦ : ContDiffAt ℂ 2 (polPhi S c E) 0) {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = polPhi S c E (zoneField S Q hj hn B))
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : IsPolarisationCoeff S c E P)
    (hinv : IsIsometryInvariant S Q hj P) :
    polarisationBeta (d := 2) F = N * Cover.polBeta S Q hj P := by
  have hK := polarisationKernel_eq_mul_polK hΦ hn hF hP 0 1
  rw [polBeta_eq_sum_zero_one S Q hj hinv]
  subst hn
  rw [polarisationBeta, polarisationMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show polarisationKernel F 0 1 x = _ from hK x, Site.cast_rfl, Complex.real_smul]
  simp only [Polarisation.nc]
  push_cast
  ring

end Polarisation

/-! ### The total of a family at the minimal configurations -/

namespace DensityConstants

variable [CompactSpace G.carrier] {C : CubeSystem} (c : DensityConstants C G)
  {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM he R}
  (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj))
  {j : ℕ} (hj : j + 1 ≤ C.k)

/-- **The total of a family at the minimal configurations is upstream's `Φ` near `0`** (Core
`def:polarisation`, `lem:minimal-sums`): let `P₀` be good constants on a sequence `R₀`, `Q` a pair
setting of `prop:polarisation` at `P₀` on a sequence of domains `D` of the torus, and let the terms
of the family of the scale `j + 1` on `D` be those of a family of old terms.  Then for every chart
`ch` at the trivial pair and the real fields `B` near `0` the total `Σ_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)`
at our minimal configurations is `Φ(ι B)` (`polPhi`, `zoneField`).

The minimal configuration is a transform of `e^{ia₀ℋ(ιB)}` by a gauge transformation with values in
`G`, whose pairs lie in every class of pairs, and the terms are gauge invariant there. -/
theorem eventually_familyTotal_eq_polPhi (H : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L} (hP₀ : P₀.Good)
    {Q : PairSetting c.hG D.toSeqDom} (hQ : Q.IsPolarisationSetting P₀)
    (ch : ZoneChart D.toSeqDom Q univ (j + 1) hj) {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (T : OldFamily Q (j + 1) α₀ α₁ E₀ κ) (hT : T.E = regularTermFamily D E (j + 1)) :
    ∀ᶠ B in 𝓝 0, c.familyTotal hj (E (j + 1) hj) B =
      polPhi D.toSeqDom ch T.E
        (zoneField D.toSeqDom Q hj (D.cellNum_eq_nn hj).symm B) := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hR : 27 ≤ c.minimiser.R₂ := by
    have h₁ := c.minimiser.twentyOne_mul_le_R₂
    have h₂ := c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ c.eMc := by
    refine le_trans ?_ c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) c.minimiser.M₁_pos)
  obtain ⟨hL, hSame, hϱ, hM, hβd⟩ := hQ
  obtain ⟨a₆, _, _, _, _, _, ha₆, -, -, -, -, -, hsums⟩ :=
    minimal_sums_complete G c.hG G.isClosed_mats hconn R₀ P₀ hP₀
  -- the family with radii below those of upstream's theorem
  let T' := T.mono (min_le_left α₀ a₆) (min_le_left α₁ a₆)
  obtain ⟨⟨ϱ, -, hϱ0, hmem, -⟩, -⟩ := hsums D.toSeqDom Q hL hSame hϱ hM hβd
    (Nat.le_add_left 1 j) hj ch (lt_min hα₀ ha₆) (lt_min hα₁ ha₆) (min_le_right _ _)
    (min_le_right _ _)
  have hsmall : ∀ᶠ B in 𝓝 0, ‖zoneField D.toSeqDom Q hj (D.cellNum_eq_nn hj).symm B‖ < ϱ :=
    (tendsto_zoneField Q hj (D.cellNum_eq_nn hj).symm).norm.eventually_lt_const
      (by rwa [norm_zero])
  filter_upwards [hsmall, eventually_torusMovedMinimiser_mem_zoneFibre H (c.fits_torus hj) hR hLe
    R₀ hL P₀ hP₀ Q hSame hϱ hM, eventually_torusMovedMinimiser_eq_gauge_zoneE H (c.fits_torus hj)
    hR hLe R₀ hL P₀ hP₀ Q hSame hϱ hM ch] with B hB hUG hU
  obtain ⟨w, hw, hU⟩ := hU
  have hreal := real_of_gauge hw hU hUG.1.1
  -- the total is the sum of the terms on `D`, over the points of `T^{(j+1)}`
  refine ((finsum_regularSumAt_regularTermFamily D hj E c.hG _).symm.trans
    (sum_levelPoint _ hj _).symm).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [← hT]
  refine (congrArg (fun U ↦ regularSumAt c.hG (j + 1) T.E U _) hU).trans ?_
  exact T'.regularSumAt_gauge G.isClosed_mats hconn hreal (hmem _ hB) hw
    (levelPoint_mem_lattice D.toSeqDom hj y)

/-- **The coefficient of a family is `N` times upstream's** (Core `def:polarisation`,
`prop:polarisation`(ii)): in the setting of `eventually_familyTotal_eq_polPhi`, for a simple group
and a rate `κ` above the threshold of `prop:polarisation`, `β(𝐄) = N β(P)` for the coefficients `P`
of the polarisation of the terms (`polForm`, for the trace form `Tr XY`).  They exist and are unique
(upstream's `prop_polarisation`). -/
theorem familyCoeff_eq_mul_polBeta (H : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L} (hP₀ : P₀.Good)
    {Q : PairSetting c.hG D.toSeqDom} (hQ : Q.IsPolarisationSetting P₀)
    (ch : ZoneChart D.toSeqDom Q univ (j + 1) hj) {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE₀ : 0 < E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ)
    (T : OldFamily Q (j + 1) α₀ α₁ E₀ κ) (hT : T.E = regularTermFamily D E (j + 1))
    {P : LBond (zoneT D.toSeqDom Q univ (j + 1) hj) →
      LBond (zoneT D.toSeqDom Q univ (j + 1) hj) → ℂ}
    (hP : IsPolarisationCoeff D.toSeqDom ch T.E P) :
    c.familyCoeff hj (E (j + 1) hj) = N * Cover.polBeta D.toSeqDom Q hj P := by
  have := GaugeGroup.IsSimple.nontrivial_lieSpace hsimple c.hG
  obtain ⟨_, _, _, _, -, -, -, -, hpol⟩ :=
    prop_polarisation G c.hG G.isClosed_mats hconn R₀ P₀ hP₀ (hsimple.simpleLie c.hG)
  obtain ⟨P', -, huniq, -, -, hinv, -⟩ := hpol D.toSeqDom Q hQ.L_eq hQ.sameNumbers
    hQ.ϱ_le_layer hQ.blockSize_le hQ.βd_le_βb (Nat.le_add_left 1 j) hj ch hα₀ hα₁ hE₀ hκ T
  obtain rfl := huniq P hP
  rw [c.familyCoeff_eq_polarisationBeta_familyTotal]
  exact polarisationBeta_eq_mul_polBeta
    (T.contDiffAt_polPhi ch G.isClosed_mats hconn hP₀ hQ (Nat.le_add_left 1 j)
      hα₀ hα₁) (D.cellNum_eq_nn hj).symm
    (c.eventually_familyTotal_eq_polPhi E hj H hconn hP₀ hQ ch hα₀ hα₁ T hT) hP hinv

end DensityConstants

end WilsonLoop

end CoreLean
