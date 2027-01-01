module

public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.PolarisationConstants

/-!
# The decay of the polarisation of our families of regular terms — Core `prop:polarisation`(i)

Core `prop:polarisation`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the coefficients of
the polarisation of a family of regular terms: `|Π(b, b')| ≤ C₉ E₀ e^{−δ₄|b₋ − b'₋|/a_j}`.
Upstream's `prop_polarisation` proves it for its own families `RegularTerms`.  The families
`RegularFamily` of a cube system live on our spaces of pairs `pairSpace`, which are smaller, so they
are not among upstream's.  Here the bound is proved for them, from the facts of the single terms
(`HasNearBounds`, Core `prop:near-derivatives`, `exists_hasNearBounds_toTermFamily`), and for every
part of the sum over the domains and the base points.

## Main definitions

* `kernelDecayConst ρ`: the number `C_ρ` of the decay with the rate `½ ρ`.

## Main statements

* `polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp`: the polarisation of a complex function of
  the real fields which is a holomorphic function `Φ` of complex fields.
* `polarisationCoeff_eq_of_comp_zoneField`: `Π_F(b, b') = N T(b, b')` for a holomorphic function `F`
  of the chart with the coefficients `T`; `HasNearBounds.polarisationCoeff_eq`, for a part of the
  sum.
* `HasNearBounds.vanishesOnGradients`: the polarisation of a part of the sum vanishes on the
  gradients.
* `HasNearBounds.norm_partialForm_single_le_dist`: the decay of the form of a part of the sum in
  the distance of the two bonds.
* `HasNearBounds.isPolarisationDecay`: the decay of the coefficients.
* `exists_isPolarisationConstants_of_isSmallRegular`,
  `exists_isPolarisationConstants`: **`prop:polarisation`(i)**: constants `C₉`, `δ₄` for the
  families of regular terms of the cube systems (`IsPolarisationConstants`).

## Implementation notes

* The Core sums over the cubes nearest to one of the bonds; here, as upstream, the sum is over the
  base points `y`, from which the terms decay (`HasNearBounds.norm_iteratedFDeriv_single_le`).

## References

* Core `prop:polarisation`(i), `def:polarisation`, `prop:near-derivatives`, `eq:domain-sum`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  MultiscaleAverages

/-! ### The polarisation of a complex function of the fields -/

section Holomorphic

variable {V E W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] {F : V → W} {Φ : E → W}

/-- **The polarisation of a complex function which is holomorphic in complex fields** (Core
`def:polarisation`): if `F = Φ ∘ ι` near `0`, with `ι : V → E` real linear and `Φ` of class `C²` at
`0` in the complex sense, then `Π_F(B₁, B₂) = D²Φ(0)[ι B₁, ι B₂]`.  For real `F` this is
`ofReal_polarisation_eq_iteratedFDeriv`. -/
theorem polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp (ι : V →L[ℝ] E)
    (hΦ : ContDiffAt ℂ 2 Φ 0) (hF : ∀ᶠ B in 𝓝 0, F B = Φ (ι B)) (B₁ B₂ : V) :
    polarisation F B₁ B₂ = iteratedFDeriv ℂ 2 Φ 0 ![ι B₁, ι B₂] := by
  rw [polarisation_congr hF, polarisation_apply, iteratedFDeriv_two_apply]
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  -- the first derivative near `0`
  have h₁ : ∀ᶠ B in 𝓝 (0 : V), fderiv ℝ (fun B ↦ Φ (ι B)) B =
      ((fderiv ℂ Φ (ι B)).restrictScalars ℝ).comp ι := by
    filter_upwards [hι.eventually (hΦ.eventually_differentiableAt (by norm_num))] with B hB
    exact ((hB.hasFDerivAt.restrictScalars ℝ).comp B ι.hasFDerivAt).fderiv
  -- the derivative of `B ↦ DΦ(ι B) ∘ ι` at `0`
  have h₂ : HasFDerivAt (fderiv ℂ Φ) (fderiv ℂ (fderiv ℂ Φ) 0) (ι 0) := by
    rw [map_zero]
    exact (hΦ.differentiableAt_fderiv le_rfl).hasFDerivAt
  have h₃ := ((ContinuousLinearMap.compL ℝ V E W).flip ι ∘L
    ContinuousLinearMap.restrictScalarsL ℂ E W ℝ ℝ).hasFDerivAt.comp (0 : V)
      ((h₂.restrictScalars ℝ).comp 0 ι.hasFDerivAt)
  rw [EventuallyEq.fderiv_eq h₁]
  exact DFunLike.congr_fun (DFunLike.congr_fun h₃.fderiv B₁) B₂

/-- A function which is `Φ ∘ ι` near `0`, with `ι` real linear and `Φ` of class `C²` at `0` in the
complex sense, is of class `C²` at `0`.  For real `F` this is
`contDiffAt_of_eventuallyEq_comp`. -/
theorem contDiffAt_real_of_eventuallyEq_comp (ι : V →L[ℝ] E) (hΦ : ContDiffAt ℂ 2 Φ 0)
    (hF : ∀ᶠ B in 𝓝 0, F B = Φ (ι B)) : ContDiffAt ℝ 2 F 0 := by
  refine ContDiffAt.congr_of_eventuallyEq (f := Φ ∘ ι) ?_ hF
  refine ContDiffAt.comp 0 ?_ ι.contDiff.contDiffAt
  rw [map_zero]
  exact hΦ.restrict_scalars ℝ

end Holomorphic

/-- **The coefficients are bounded by the form**: if `‖Π(X 𝟙_b, Y 𝟙_{b'})‖ ≤ C ‖X‖ ‖Y‖`, then
`‖Π(b, b')‖ ≤ C`, as `Π(b, b')` is a mean over an orthonormal basis. -/
theorem norm_polarisationCoeff_le_of_forall {β E W : Type*} [Fintype β] [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : (β → E) → W} {b b' : β} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X Y : E, ‖polarisation F (Pi.single b X) (Pi.single b' Y)‖ ≤ C * (‖X‖ * ‖Y‖)) :
    ‖polarisationCoeff F b b'‖ ≤ C := by
  rw [polarisationCoeff, norm_smul, norm_inv, Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ ↦ h _ _) (by positivity)).trans ?_
  simp only [(stdOrthonormalBasis ℝ E).orthonormal.1, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hC inv_mul_le_one

/-! ### The decay -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The number `e² B_d (2/(1 − e^{−ρ/8}))⁴` in the decay of the polarisation at the rate `½ ρ`
(`HasNearBounds.norm_partialForm_single_le_dist`): `B_d` is the constant of the sum over the domains
of a point (Core `eq:domain-sum`, upstream's `domain_sum_point`), the last factor the sum over the
base points. -/
def kernelDecayConst (ρ : ℝ) : ℝ :=
  Real.exp 2 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4

theorem kernelDecayConst_nonneg (ρ : ℝ) : 0 ≤ kernelDecayConst ρ :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg zero_le_two _)
    (add_nonneg (pow_nonneg zero_le_two _) zero_le_one))) (Even.pow_nonneg (by decide) _)

/-! ### The coefficients of a function of the chart -/

section Chart

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **The polarisation at the real fields of two single bonds is given by the coefficients** (Core
`def:polarisation`(ii)): for `F = Φ ∘ ι` near `0`, `ι` the inclusion of the real fields
(`zoneField`), and `D²Φ(0)[B₁, B₂] = ∑_{b,b'} T(b, b') Tr B₁(b) B₂(b')`,
`Π_F(X 𝟙_b, Y 𝟙_{b'}) = N ⟨X, Y⟩ T(b, b')`, as `Tr XY = N ⟨X, Y⟩`. -/
theorem polarisation_single_eq_of_comp_zoneField
    {Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ} (hΦ : ContDiffAt ℂ 2 Φ 0)
    {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = Φ (zoneField S Q hj hn B))
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : HasTraceCoefficients (fun B₁ B₂ ↦ iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂]) T)
    (b b' : Fin 4 × Site n) (X Y : GaugeGroup.LieSpace hG) :
    polarisation F (Pi.single b X) (Pi.single b' Y) =
      T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') *
        ((N * inner ℝ X Y : ℝ) : ℂ) := by
  classical
  have key := polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp (F := F) (zoneField S Q hj hn) hΦ
  dsimp only [HasTraceCoefficients] at hT
  rw [key (hF.mono fun _ hB ↦ hB), hT, zoneField_single, zoneField_single,
    sum_sum_mul_trace_single, GaugeGroup.LieSpace.coe_toLieC, GaugeGroup.LieSpace.coe_toLieC,
    GaugeGroup.LieSpace.trace_val_mul_val]

/-- **The coefficients of the polarisation of a function of the chart** (Core
`def:polarisation`(ii)): `Π_F(b, b') = N T(b, b')`. -/
theorem polarisationCoeff_eq_of_comp_zoneField [Nontrivial (GaugeGroup.LieSpace hG)]
    {Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ} (hΦ : ContDiffAt ℂ 2 Φ 0)
    {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = Φ (zoneField S Q hj hn B))
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : HasTraceCoefficients (fun B₁ B₂ ↦ iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂]) T)
    (b b' : Fin 4 × Site n) :
    polarisationCoeff F b b' =
      N * T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') :=
  polarisationCoeff_eq_of_forall fun X Y ↦ by
    rw [polarisation_single_eq_of_comp_zoneField hΦ hn hF hT, Complex.real_smul]
    push_cast
    ring

/-- **The Ward identity in the coordinates of our torus** (Core `prop:polarisation`(iii)): if
`∑_b T(b, b') (λ(b₊) − λ(b₋)) = 0` for the functions `λ` of the sites, then the polarisation with
the coefficients `z T` vanishes on the gradients. -/
theorem vanishesOnGradients_of_coeff {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ} {z : ℂ}
    (hF : ∀ b b', polarisationCoeff F b b' =
      z * T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b'))
    (hT : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) b',
      ∑ b, T b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0) : VanishesOnGradients F := by
  subst hn
  intro l b'
  have := hT (fun y ↦ (l (crd S j (S.ef y)) : ℂ)) (levelBondEquiv S Q hj rfl b')
  rw [← (levelBondEquiv S Q hj rfl).sum_comp] at this
  rw [← mul_zero z, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨μ, x⟩ _ ↦ ?_
  rw [hF, levelBondEquiv_apply _ _ _ _ (μ, x), crd_bondPlus, crd_bondMinus, bondGradient_apply,
    Complex.real_smul, Complex.ofReal_sub]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

/-- The second moments of a function whose coefficients are `T` are those of upstream's kernel. -/
theorem polarisationMoment_eq_sum_polK {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hF : ∀ b b', polarisationCoeff F b b' =
      T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b')) (μ ν κ l : Fin 4) :
    polarisationMoment F μ ν κ l =
      ∑ x, polK S Q hj T μ ν x *
        ((Polarisation.nc x κ : ℂ) * (Polarisation.nc x l : ℂ)) := by
  subst hn
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.real_smul, mul_comm]
  congr 1
  · exact hF (μ, 0) (ν, x)
  · push_cast; rfl

end Chart

namespace HasNearBounds

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
  {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
  {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}

/-- **The decay of the form of a part in the distance of the two bonds** (Core
`prop:polarisation`(i), the proof): for every part of the terms, with any base points, the form at
the fields of two single bonds is at most `C_ρ A e^{−½ρ|b₋ − b'₋|/a_j} |Z| |Z'|`, for `2ρ ≤ δ`,
`2ρM ≤ 1` and `κ` beyond the threshold of `prop:polarisation`.  Half of the decay from the base
point (`norm_sum_iteratedFDeriv_single_le`) gives the distance of the bonds, the other half the sum
over the base points. -/
theorem norm_partialForm_single_le_dist [DecidableEq (LBond (zoneT S Q univ j hj))]
    (h : HasNearBounds c E r A κ δ) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1)
    (b b' : LBond (zoneT S Q univ j hj)) (Z Z' : G.lieCSubmodule hG) :
    ‖partialForm S c E D (Pi.single b Z) (Pi.single b' Z')‖ ≤
      kernelDecayConst ρ * A *
        Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) * (‖Z‖ * ‖Z'‖) := by
  have hA := h.nonneg
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  rw [kernelDecayConst]
  generalize hBd : (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = Bd
  have hBd0 : 0 ≤ Bd := hBd ▸
    mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  have hexp : ∀ y, Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
      dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) ≤
      Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
        Real.exp (-(ρ / 2 * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j))) := fun y ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₁ : dist b.val.2.1 b'.val.2.1 / sp S.L S.k j ≤
        dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
          dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle_left _ _ _) hsp.le
    have h₂ : 0 ≤ dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j :=
      div_nonneg dist_nonneg hsp.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ (half_pos hρ).le
    have h₄ := mul_nonneg (half_pos hρ).le h₂
    linarith only [h₃, h₄]
  have hb : b.val.2.1 ∈ S.TL j := by
    obtain ⟨y, κ, h⟩ : ∃ y κ, b = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj b⟩
    rw [h]
    exact levelPoint_mem_lattice S hj y
  rw [h.partialForm_eq_sum hD]
  calc _ ≤ ∑ y, Real.exp 2 * Bd * A *
          (Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
            Real.exp (-(ρ / 2 * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j)))) *
              (‖Z‖ * ‖Z'‖) := norm_sum_le_of_le _ fun y _ ↦ by
        refine (h.norm_sum_iteratedFDeriv_single_le hκ hρ.le hρδ hρM (hD y) b b' Z Z').trans ?_
        rw [hBd]
        gcongr
        exact hexp y
    _ = Real.exp 2 * Bd * A * (Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          ∑ y, Real.exp (-(ρ / 2 * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j)))) *
            (‖Z‖ * ‖Z'‖) := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.exp 2 * Bd * A * (Real.exp (-(ρ / 2) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) *
          (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4) * (‖Z‖ * ‖Z'‖) := by
        gcongr
        exact lattice_exp_sum S hj hb (half_pos hρ)
    _ = _ := by ring

/-- A part of the sum is of class `C²` at `0`. -/
theorem contDiffAt_partialPhi (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) :
    ContDiffAt ℂ 2 (partialPhi S c E D) 0 :=
  (Finset.analyticAt_fun_sum _ fun y _ ↦ Finset.analyticAt_fun_sum _ fun X hX ↦
    h.analyticAt y X (hD y hX) 0 (by simpa using h.pos)).contDiffAt

/-- A function which is a part of the sum near `0` is of class `C²` at `0`. -/
theorem contDiffAt_of_eventually_eq (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B)) :
    ContDiffAt ℝ 2 F 0 := by
  have key := contDiffAt_real_of_eventuallyEq_comp (F := F) (zoneField S Q hj hn)
    (h.contDiffAt_partialPhi hD)
  exact key (hF.mono fun _ hB ↦ hB)

/-- **The polarisation of a function which is a part of the sum near `0`** (Core
`def:polarisation`): `Π_F(B₁, B₂)` is `partialForm` at upstream's fields `ι B₁`, `ι B₂`
(`zoneField`). -/
theorem polarisation_eq_partialForm (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    (B₁ B₂ : Fin 4 × Site n → GaugeGroup.LieSpace hG) :
    polarisation F B₁ B₂ =
      partialForm S c E D (zoneField S Q hj hn B₁) (zoneField S Q hj hn B₂) := by
  have key := polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp (F := F) (zoneField S Q hj hn)
    (h.contDiffAt_partialPhi hD)
  exact key (hF.mono fun _ hB ↦ hB) B₁ B₂

/-- **The polarisation at the real fields of two single bonds is given by the coefficients** (Core
`def:polarisation`(ii)): if `T` are the coefficients of the part `D` of the terms and `F` is this
part near `0`, then `Π_F(X 𝟙_b, Y 𝟙_{b'}) = N ⟨X, Y⟩ T(b, b')`, as `Tr XY = N ⟨X, Y⟩`. -/
theorem polarisation_single_eq {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S}
    {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S}
    {r A κ δ : ℝ} (hN : HasNearBounds c E r A κ δ)
    {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm S c E D) T)
    (b b' : Fin 4 × Site n) (X Y : GaugeGroup.LieSpace hG) :
    polarisation F (Pi.single b X) (Pi.single b' Y) =
      T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') *
        ((N * inner ℝ X Y : ℝ) : ℂ) :=
  polarisation_single_eq_of_comp_zoneField (hN.contDiffAt_partialPhi hD) hn hF hT b b' X Y

/-- **The coefficients of the polarisation of a part of the sum** (Core `def:polarisation`(ii)):
`Π_F(b, b') = N T(b, b')`. -/
theorem polarisationCoeff_eq {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S}
    {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S}
    {r A κ δ : ℝ} (hN : HasNearBounds c E r A κ δ) [Nontrivial (GaugeGroup.LieSpace hG)]
    {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    {T : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm S c E D) T)
    (b b' : Fin 4 × Site n) :
    polarisationCoeff F b b' =
      N * T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') :=
  polarisationCoeff_eq_of_comp_zoneField (hN.contDiffAt_partialPhi hD) hn hF hT b b'

/-- **The polarisation of a part of the sum vanishes on the gradients** (Core
`prop:polarisation`(iii), `lem:ward`), for a simple group. -/
theorem vanishesOnGradients (h : HasNearBounds c E r A κ δ) (hGc : IsClosed G.mats)
    (hsimple : G.IsSimple) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B)) :
    VanishesOnGradients F := by
  have := hsimple.nontrivial_lieSpace hG
  obtain ⟨P, hP, hW, -⟩ := h.exists_wardCoefficients hGc (hsimple.simpleLie hG) hD
  exact vanishesOnGradients_of_coeff hn (h.polarisationCoeff_eq hD hn hF hP) hW

/-- **The decay of the polarisation of a part of the sum at the fields of two single bonds** (Core
`prop:polarisation`(i)), in the coordinates of our torus: the norm of `𝔤` is that of
`⟨X, Y⟩ = tr XY`, for which the operator norm is at most `√N ‖X‖`. -/
theorem norm_polarisation_single_le (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    (b b' : Fin 4 × Site n) (X Y : GaugeGroup.LieSpace hG) :
    ‖polarisation F (Pi.single b X) (Pi.single b' Y)‖ ≤
      N * kernelDecayConst ρ * A * Real.exp (-(ρ / 2) * ‖fun i ↦ ((b'.2 - b.2) i).valMinAbs‖) *
        (‖X‖ * ‖Y‖) := by
  classical
  -- the distance of the bonds
  have hd : ‖fun i ↦ ((b'.2 - b.2) i).valMinAbs‖ ≤
      dist (levelBondEquiv S Q hj hn b).val.2.1 (levelBondEquiv S Q hj hn b').val.2.1 /
        sp S.L S.k j := by
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
    change _ ≤ dist (levelPoint S j _) (levelPoint S j _) / _
    rw [RetainedUnit.dist_levelPoint S hj, mul_div_cancel_right₀ _ hsp.ne']
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i ↦ ?_
    subst hn
    have := Cover.abs_nc_le_dinf (b'.2 - b.2) i
    rw [Int.norm_eq_abs]
    refine this.trans_eq ?_
    simp [Blocks.dinf]
  have hX (X : GaugeGroup.LieSpace hG) : ‖GaugeGroup.LieSpace.toLieC hG X‖ ≤ √N * ‖X‖ :=
    (GaugeGroup.LieSpace.norm_toLieC X).trans_le (GaugeGroup.LieSpace.norm_val_le X)
  have hN : √(N : ℝ) * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [h.polarisation_eq_partialForm hD hn hF, zoneField_single, zoneField_single]
  refine (h.norm_partialForm_single_le_dist hD hκ hρ hρδ hρM _ _ _ _).trans ?_
  have hK0 := mul_nonneg (kernelDecayConst_nonneg ρ) h.nonneg
  rw [mul_assoc (N : ℝ)]
  generalize kernelDecayConst ρ * A = K at hK0 ⊢
  calc _ ≤ K * Real.exp (-(ρ / 2) * ‖fun i ↦ ((b'.2 - b.2) i).valMinAbs‖) *
          (√N * ‖X‖ * (√N * ‖Y‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <|
          mul_le_mul_of_nonpos_left hd (by linarith only [hρ])) hK0)
          (mul_le_mul (hX X) (hX Y) (norm_nonneg _) (by positivity)) (by positivity)
          (by positivity)
    _ = _ := by rw [mul_mul_mul_comm √(N : ℝ), hN]; ring

/-- **The polarisation of a part of the sum decays** (Core `prop:polarisation`(i)):
`‖Π_F(b, b')‖ ≤ N C_ρ A e^{−½ρ|b'₋ − b₋|_∞}` for a function `F` which is the part near `0`. -/
theorem isPolarisationDecay (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ} (hρ : 0 < ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B)) :
    IsPolarisationDecay F (N * kernelDecayConst ρ * A) (ρ / 2) := fun b b' ↦
  norm_polarisationCoeff_le_of_forall (by
    have := kernelDecayConst_nonneg ρ
    have := h.nonneg
    positivity) fun X Y ↦ h.norm_polarisation_single_le hD hκ hρ hρδ hρM hn hF b b' X Y

end HasNearBounds

/-! ### The families of a cube system -/

/-- **Core `prop:polarisation`(i) for the families of a cube system which are regular at the small
fields**: with a number `δ > 0`, which depends on the numbers `P₀` of the derived configurations
only, for every block size `M = L^{m₀}` and every `ρ₀ > 0` there is a number `C₉` such that `C₉` and
`δ₄ = ¼ min{δ, M⁻¹}` are constants of `prop:polarisation`(i) (`IsPolarisationConstants`) for the
families with the radius `ρ₀` (`RegularFamily.IsSmallRegular`) and any rate `κ ≥ κ₁`: the total of a
family with the bound `E₀` at the minimal configurations `U_{j+1}(e^{iB})` of the torus has
`‖Π(b, b')‖ ≤ C₉ E₀ e^{−δ₄|b'₋ − b₋|_∞}`. The numbers do not depend on the torus, the scale, the
family or the numbers of `thm:minimiser`; `C₉` depends on `M`, through `δ₄` only. -/
theorem exists_isPolarisationConstants_of_isSmallRegular [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ δ > (0 : ℝ), ∀ (m₀ : ℕ) {ρ₀ : ℝ}, 0 < ρ₀ → ∃ C₉ ≥ (0 : ℝ),
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L → C.eM = m₀ →
        P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → P.βd ≤ P₀.βb →
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L} {e : ℕ}
        {he : e ≤ C.mT} {R : ℕ} [NeZero R] {j : ℕ} {hj : j + 1 ≤ C.k},
        K.IsMinimalOrbit hr hG → K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj) →
        27 ≤ R → C.L ≤ C.L ^ e → ∀ {κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        IsPolarisationConstants (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)
          (fun (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) E₀ ↦
            E.IsSmallRegular P ρ₀ E₀ κ)
          C₉ (min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) := by
  obtain ⟨a, c₀, C₀, ha, hc₀, hC₀, hB⟩ := exists_hasNearBounds_of_isSmallRegular hG R₀ P₀ hP₀
  refine ⟨P₀.δ / 2, half_pos P₀.δ_pos, fun m₀ ρ₀ hρ₀ ↦ ?_⟩
  have hM : (0 : ℝ) < (R₀.L : ℝ) ^ m₀ := pow_pos (by exact_mod_cast R₀.Lpos) _
  set ρ := min (P₀.δ / 2) ((R₀.L : ℝ) ^ m₀)⁻¹ / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (lt_min (half_pos P₀.δ_pos) (inv_pos.2 hM))
  refine ⟨N * kernelDecayConst ρ * (C₀ / min ρ₀ a) ^ 2, mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (kernelDecayConst_nonneg _)) (sq_nonneg _), ?_⟩
  intro C P hCL hCM hP h28 hβ r hr L K e he R _ j hj H hK hR hLe κ hκ E E₀ hE
  obtain ⟨c⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom P.setting.pair hCL hP
    P.setting.layer_ϱb.ge (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (Nat.succ_pos j) hj
  obtain ⟨𝔘, hEi, h𝔘⟩ := hE.exists_isInvariant
  have hNB := hB P hCL hP h28 hβ c hρ₀ hE
  -- the total at the minimal configurations is upstream's function of the chart
  have hF : ∀ᶠ B in 𝓝 0, E.torusTotal (C.spacing 0 : ℂ) hG
      (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj) B =
        partialPhi C.seqDom c E.toTermFamily (C.cellDomains hj Finset.univ Finset.univ)
          (zoneField C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) := by
    have key : ∀ {L₀ : ℕ} {P₁ : DerivedConstants hG L₀}, C.L = L₀ → P₁.Good →
        P.setting.consts.SameNumbers P₁ → _ := fun {L₀ P₁} hL h₁ h₂ ↦ by
      subst hL
      exact hEi.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi h₁ h₂ h28 H hK hR hLe c h𝔘
    exact key hCL hP₀ hP
  have h₁ := min_le_left (P₀.δ / 2) ((R₀.L : ℝ) ^ m₀)⁻¹
  have h₂ := min_le_right (P₀.δ / 2) ((R₀.L : ℝ) ^ m₀)⁻¹
  have hM' : ((C.seqDom.L : ℕ) : ℝ) ^ C.seqDom.mM = (R₀.L : ℝ) ^ m₀ := by
    rw [← hCL, ← hCM]
    rfl
  have h := hNB.isPolarisationDecay
    (fun y ↦ CubeSystem.cellDomains_subset Finset.univ Finset.univ y) hκ hρ0 (by linarith) (by
      rw [hM', hρ, mul_div_cancel₀ _ two_ne_zero]
      exact (mul_le_mul_of_nonneg_right h₂ hM.le).trans_eq (inv_mul_cancel₀ hM.ne'))
    (C.toScales.cellNum_eq_nn hj).symm hF
  exact h.mono (by rw [mul_assoc _ (_ ^ 2)]) (by rw [hρ]; linarith)

/-- **Core `prop:polarisation`(i) for the families of regular terms of a cube system**: with a
number `δ > 0`, which depends on the numbers `P₀` of the derived configurations only, for every
block size `M = L^{m₀}` and all `α₀, α₁ > 0` there is a number `C₉` such that `C₉` and `δ₄ = ¼
min{δ, M⁻¹}` are constants of `prop:polarisation`(i) (`IsPolarisationConstants`) for the families of
regular terms on the spaces `𝔘^c_{j+1}(X; α₀, α₁)` with any rate `κ ≥ κ₁`: the total of a family
with the bound `E₀` at the minimal configurations `U_{j+1}(e^{iB})` of the torus has `‖Π(b, b')‖ ≤
C₉ E₀ e^{−δ₄|b'₋ − b₋|_∞}`. The numbers do not depend on the torus, the scale, the family or the
numbers of `thm:minimiser`; `C₉` depends on `M`, through `δ₄` only. -/
theorem exists_isPolarisationConstants [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ δ > (0 : ℝ), ∀ (m₀ : ℕ) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ C₉ ≥ (0 : ℝ),
      ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = R₀.L → C.eM = m₀ →
        P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → P.βd ≤ P₀.βb →
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K : MinimiserConstants G r L} {e : ℕ}
        {he : e ≤ C.mT} {R : ℕ} [NeZero R] {j : ℕ} {hj : j + 1 ≤ C.k},
        K.IsMinimalOrbit hr hG → K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj) →
        27 ≤ R → C.L ≤ C.L ^ e → ∀ {κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        IsPolarisationConstants (C.spacing 0 : ℂ) hG
          (torusMovedMinimiser hr hG C.toScales e he R K.a₀v K.a₁v j hj)
          (fun (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) E₀ ↦ E.IsRegular G
            (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
          C₉ (min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) := by
  obtain ⟨a, c, ha, hc, hsm⟩ := exists_isSmallRegular (G := G) hG R₀ P₀ hP₀
  obtain ⟨δ, hδ, H⟩ := exists_isPolarisationConstants_of_isSmallRegular (G := G) hG R₀ P₀ hP₀
  refine ⟨δ, hδ, fun m₀ α₀ α₁ hα₀ hα₁ ↦ ?_⟩
  obtain ⟨C₉, hC₉, H⟩ := H m₀ (mul_pos hc (lt_min (lt_min hα₀ hα₁) ha))
  refine ⟨C₉, hC₉, ?_⟩
  intro C P hCL hCM hP h28 hβ r hr L K e he R _ j hj hK hKf hR hLe κ hκ E E₀ hE
  exact H P hCL hCM hP h28 hβ hK hKf hR hLe hκ E E₀ (hsm P hCL hP h28 hα₀ hα₁ hE)

end WilsonLoop

end CoreLean
