module

public import CoreLean.LocalUnitsSource
public import CoreLean.P3B15
public import CoreLean.WilsonLoop.Core.FreeMinimiserFamily
public import CoreLean.WilsonLoop.Core.MinimiserFamilyOnBonds
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The action of the free minimiser with a weight, as a function of the field

For a weight `ζ` of the plaquettes and a field `V` on `T^{(n)}` with small plaquettes, the increment
`Ψ(B) = A_Z(ζ, U_{n,Z}(e^{iB} V)) - A_Z(ζ, U_{n,Z}(V))` is a holomorphic function of the fields `B`
with values in `𝔤^c` on the bonds of `T^{(n)}`, and its derivative in the direction of one bond is
exponentially small in the distance of the weight from the bond.  Core `prop:box-denominator`, "The
exponent", uses it for the weight `1 - ζ_X`, which lives far from the box; for the weight `1` it is
the function `Φ` of `prop:free-data` (`CubeTestParams.IsFreeDataAction`).

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsFreeWeightedAction`: `Ψ` is this function, with the bound of
  its gradient.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.norm_fderiv_plaquetteActionOn_fieldFamily_le_exp`: the bound of the
  gradient along a family of the minimisers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isFreeWeightedAction`: the function
  exists, with numbers chosen before the torus, the region, the field and the weight.

## Implementation notes

* All bonds of `T^{(n)}` are variables.  "The extension" of `prop:box-denominator` needs those off
  the box, on which the outer field is continued.  The bound of the gradient is that of
  `lem:data-action`(ii), for the bonds of the layer `n`.
* The site of a plaquette and the centre of its cell differ by less than one unit `a_n`, hence the
  `d - 1` in the exponent.  The factor `1/2` is lost in the sum over the plaquettes.
* The constant depends on `N`, `L` and the numbers `C`, `δ₂` of the family.  The condition on
  the block size `L^{eMc}` of the minimal sequence is that of `eq:summation`.

## References

* Core, `prop:box-denominator` ("The exponent", "The extension"), `prop:free-data` ("The function"),
  `lem:data-action`(ii), `eq:background-derivative`, `eq:summation`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex GaugeGroup Blocks PairConcrete

/-- The number `C` of `|DΦ_{1-ζ}(B)[δ]| ≤ C ε e^{-3δ₂ M R_n} ‖δ‖` (Core `prop:box-denominator`, "The
exponent"), for a family of minimisers with the bound `B₆` and the rate `δ₂`. -/
def boundaryGradientBound (N L : ℕ) (B₆ δ₂ : ℝ) : ℝ :=
  672 * B₆ * (Real.sqrt N * (L : ℝ) ^ 2 + 40 * B₆) * summationC1 L (1 / 2) δ₂

theorem boundaryGradientBound_nonneg (N L : ℕ) {B₆ : ℝ} (hB : 0 ≤ B₆) (δ₂ : ℝ) :
    0 ≤ boundaryGradientBound N L B₆ δ₂ := by
  have := summationC1_nonneg L (1 / 2) δ₂
  unfold boundaryGradientBound
  positivity

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {j : ℕ}

/-- **The weighted distance of a sequence with the last domain `Ω_j`**, from the cell of a fine site
`x` to a point of `T^{(j)}`, in the units `a_j` (Core `def:distance`): it is at least the
`ℓ^∞`-distance less one. -/
theorem div_sub_one_le_dF_centre (hj : j ≤ S.k) (hj₀ : 0 < j) (hΩ : D.Ω (j + 1) = ∅)
    (x : Site S.size) (y : Site (S.cellNum j)) :
    (dinf x ((S.cells j hj).centre y) : ℝ) / (S.L : ℝ) ^ j - 1 ≤
      D.toSeqDom.dF (SmallFieldBlocks.bc D.toSeqDom.toDomSeq (x.cast D.size_eq_N0))
        (SequenceAverages.crd D.toSeqDom 0 (S.emb ((S.cells j hj).centre y))) := by
  have hΩ' : D.toSeqDom.Ω (j + 1) = ∅ := by rw [toSeqDom_Ω, hΩ]; exact Scales.toTorus_empty
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) _
  let x' := x.cast D.size_eq_N0
  let z := (S.cells j hj).centre y
  rw [crd_zero_emb]
  refine le_trans ?_ (D.toSeqDom.dF_ge_dinf hΩ' _ _)
  have hsc : D.toSeqDom.toDomSeq.sc x' ≤ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact RetainedSmallField.sc_le_of_empty _ hΩ' _
  have hcell : dinf x' (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') ≤ S.L ^ j :=
    (WalkFamilies.dinf_bc_lt x').le.trans (Nat.pow_le_pow_right S.L_pos hsc)
  have htri := dinf_triangle x' (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') (z.cast D.size_eq_N0)
  rw [dinf_cast] at htri
  have h : (dinf x z : ℝ) ≤ (S.L : ℝ) ^ j +
      dinf (SmallFieldBlocks.bc D.toSeqDom.toDomSeq x') (z.cast D.size_eq_N0) := by
    exact_mod_cast htri.trans (Nat.add_le_add_right hcell _)
  change _ ≤ _ / (S.L : ℝ) ^ j
  rw [div_sub_one hL.ne']
  gcongr
  linarith

variable [NeZero N] {n : ℕ} {hn : n ≤ S.k}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {r : ℝ} {B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ} {Z : Finset (Site S.size)}

/-- **The derivative of a weighted action in the direction of a bond far from the weight** (Core
`prop:box-denominator`, "The exponent", as in `lem:data-action`(ii)), along a family of the
minimisers based at a field `U ∈ 𝔘_Z(α)`.  The weight is at most `1` and its plaquettes lie at a
distance of at least `d a_n` from the start of the bond, a bond of the last layer `n > 0`. -/
theorem norm_fderiv_plaquetteActionOn_fieldFamily_le_exp
    {W : Set (Site (SequenceAverages.N0 D.toSeqDom))} {a C C' δ₂ β α : ℝ}
    {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : SupportField G Z}
    (h : IsSupportedMinimiserFamily D.toSeqDom hG W a V₀
      ((U.extend 1).toConfig.cast D.size_eq_N0) r C C' δ₂ β φ)
    (hU : U ∈ regularFields D Z hG α) (hα : 0 ≤ α)
    (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hC : 0 ≤ C) (hδ₂ : 0 < δ₂)
    (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hn₀ : 0 < n) (hΩ : D.Ω (n + 1) = ∅) (hB : B ∈ rowPolydiscC G _ r)
    (hBs : C * ‖B‖ < 1 / 2048) {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ D.layerBonds n hn)
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} (hζ : ∀ p, |ζ p| ≤ 1) {d : ℝ}
    (hd : ∀ p ∈ plaquettesIn Z, ζ p ≠ 0 →
      d * (S.L : ℝ) ^ n ≤ dinf p.1 ((S.cells n hn).centre b.2))
    {X : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ b', X b' ∈ G.lieC)
    (hXb : ∀ b' ≠ b, X b' = 0) :
    ‖fderiv ℂ (fun B ↦ plaquetteActionOn Z ζ
        (expMul (S.spacing 0) (D.fieldFamily n hn φ B) (U.extend 1).toConfig)) B X‖ ≤
      boundaryGradientBound N S.L C δ₂ * (α + ‖B‖) * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖X b‖ := by
  let U' := (U.extend 1).toConfig.cast D.size_eq_N0
  let Z' := Z.map (Site.castEquiv D.size_eq_N0).toEmbedding
  let ζ' (p : Site (SequenceAverages.N0 D.toSeqDom) × Fin 4 × Fin 4) :=
    ζ (p.1.cast D.size_eq_N0.symm, p.2)
  let f (X : Form1 N (SequenceAverages.N0 D.toSeqDom)) :=
    plaquetteActionOn Z' ζ' (expMul (aC D.toSeqDom) X U')
  have hrow := straightRows_mem_rowPolydiscC (D := D) (hn := hn) hG hB
  have he : (fun B ↦ plaquetteActionOn Z ζ
      (expMul (S.spacing 0) (D.fieldFamily n hn φ B) (U.extend 1).toConfig)) =
        fun B ↦ f (φ (D.straightRows n hn B)) := by
    funext B
    simp only [f, U', expMul_straightRows]
    exact (plaquetteActionOn_cast D.size_eq_N0 Z ζ _).symm
  have hf : DifferentiableAt ℂ f (φ (D.straightRows n hn B)) :=
    (analyticAt_plaquetteActionOn_expMul Z' ζ' _ U' _).differentiableAt
  have hdiff := (hf.hasFDerivAt.comp _ (h.analytic _ hrow).differentiableAt.hasFDerivAt).comp B
    (D.straightRows n hn).hasFDerivAt
  rw [he]
  refine (congrArg (fun L ↦ ‖L X‖) hdiff.fderiv).trans_le ?_
  have hsum := summationC1_nonneg S.L (1 / 2) δ₂
  have hK := derivativeBounds_fieldFamily h hn₀ hΩ hB hb hX hXb
  refine (hK.norm_fderiv_plaquetteActionOn_le (W := Z') (α := α) (ρ := C * ‖B‖) (D := d - 1)
    ((LatticeKappa.isGField_cast _).2 (U.extend 1).isGField_toConfig) (fun i hi ↦ ?_) hα hαs
    ((h.norm_le _ hrow).trans (mul_le_mul_of_nonneg_left (norm_straightRows_le D n hn B) hC)) hBs
    hRM hC (norm_nonneg _) hδ₂ hs (fun p ↦ hζ _) (fun p hp hp0 ↦ ?_)).trans ?_
  · have := (plaqBoundHS_toSupported_iff α U hα i).2 (hU.1 i hi)
    rwa [show ((Z' : Finset _) : Set (Site (SequenceAverages.N0 D.toSeqDom))) =
      Site.cast D.size_eq_N0 '' (Z : Set (Site S.size)) by rw [Finset.coe_map]; rfl]
  · obtain ⟨x, k⟩ := p
    have hx := hd _ ((mem_plaquettesIn_map_iff _).1 hp) hp0
    have hL : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.L_pos) _
    have := D.div_sub_one_le_dF_centre hn hn₀ hΩ (x.cast D.size_eq_N0.symm) b.2
    rw [Site.cast_cast_symm] at this
    exact (sub_le_sub_right ((le_div_iff₀ hL).2 hx) 1).trans this
  · have hE := (Real.exp_pos (-(δ₂ * (d - 1) / 2))).le
    have h0 : 0 ≤ Real.sqrt N * (S.L : ℝ) ^ 2 := by positivity
    calc
      _ = 672 * C * (Real.sqrt N * (S.L : ℝ) ^ 2 * α + 40 * C * ‖B‖) *
          summationC1 S.L (1 / 2) δ₂ * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖X b‖ := by
        change 672 * C * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 40 * (C * ‖B‖)) *
          summationC1 S.L (1 / 2) δ₂ * _ * _ = _
        ring
      _ ≤ 672 * C * ((Real.sqrt N * (S.L : ℝ) ^ 2 + 40 * C) * (α + ‖B‖)) *
          summationC1 S.L (1 / 2) δ₂ * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖X b‖ := by
        gcongr
        nlinarith [mul_nonneg h0 (norm_nonneg B), mul_nonneg hC hα]
      _ = _ := by unfold boundaryGradientBound; ring

end DomainSeq

variable [CompactSpace G.carrier]

/-- **`Ψ` is the action with the weight `ζ` near `V` in exponential coordinates** (Core
`prop:box-denominator`, "The exponent", where `Φ_{1-ζ}` is this function for the weight `1 - ζ_X`):
`Ψ(B) = A_Z(ζ, U_{n,Z}(e^{iB}V)) - A_Z(ζ, U_{n,Z}(V))` for `B` with values in `𝔤`, `‖B‖ ≤ r`, on the
bonds of `T^{(n)}`; it is holomorphic in the `B` with values in `𝔤ᶜ`.  The number `α` is the bound
on the plaquettes of `U_{n,Z}(V)`. -/
structure CubeTestParams.IsFreeWeightedAction {C : CubeSystem} (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size))
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) (V : GField G (C.cellNum n)) (α r C₀ δ₂ : ℝ)
    (Ψ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ) : Prop where
  /-- `Ψ(0) = 0`. -/
  zero : Ψ 0 = 0
  /-- `Ψ` is holomorphic near each point of the closed polydisc. -/
  analytic : AnalyticOnNhd ℂ Ψ (rowPolydiscC G _ r)
  /-- At real `B` the minimiser of `e^{iB}V` is defined, and `Ψ` is the increment of its action with
  the weight `ζ`. -/
  real : ∀ B ∈ rowPolydisc G _ r, ∀ V' : GField G (C.cellNum n),
    (∀ b, (V' b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • B b) * V b.1 b.2) →
      P.IsFreeDefined 𝔱 n hn Z V' ∧
        Ψ B = plaquetteActionOn Z ζ ((P.freeMinimiser 𝔱 n hn Z V').extend 1).toConfig -
          plaquetteActionOn Z ζ ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig
  /-- The derivative in the direction of a single bond `b` of the layer `n`, for a weight which
  lives at a distance of at least `d a_n` from the start of `b`. -/
  gradient : ∀ B ∈ rowPolydiscC G _ r, ∀ b ∈ (P.freeSeq n hn Z).layerBonds n hn, ∀ d : ℝ,
    (∀ p ∈ plaquettesIn Z, ζ p ≠ 0 →
      d * (C.L : ℝ) ^ n ≤ dinf p.1 ((C.cells n hn).centre b.2)) →
    ∀ X, (∀ b', X b' ∈ G.lieC) → (∀ b' ≠ b, X b' = 0) →
      ‖fderiv ℂ Ψ B X‖ ≤ C₀ * (α + ‖B‖) * Real.exp (-(δ₂ * (d - 1) / 2)) * ‖X b‖

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The action of the free minimiser with a weight is a holomorphic function of the field** (Core
`prop:box-denominator`, "The exponent", from `lem:data-action`).  There are numbers, chosen before
the torus, such that for a field `V` on `T^{(n)}`, `n ≥ 1`, with plaquettes at most `ε ≤ ε_s` on a
union `Z` of cubes and a weight `|ζ| ≤ 1` the function exists on the polydisc of radius `r_s`, with
the size `α = B₃ ε` of the base. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isFreeWeightedAction [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs δ₂ Cb ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < δ₂ ∧ 0 ≤ Cb ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
    ∀ Z : Finset (Site C.size), (C.pi n hn).IsUnion Z →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), 0 ≤ ε → ε ≤ εs → C.PlaqSmallOn n hn Z ε V →
    ∀ ζ : Site C.size × Fin 4 × Fin 4 → ℝ, (∀ p, |ζ p| ≤ 1) →
    ∃ Ψ, (K.cubeTestParams hr hG C eMc heMc).IsFreeWeightedAction 𝔱 n hn Z ζ V
      (K.B₃ * ε) rs Cb δ₂ Ψ := by
  obtain ⟨ε₁, r₁, B₆, B₆', δ₂, CG, ϱ, hε₁, hr₁, hB₆, -, hδ₂, -, H⟩ :=
    hk.exists_freeMinimiser_family hL hbg hmK hR₂ hR ha ha₁ hB₃
  have hK := K.B₃_pos
  -- The radii at which the bound of the gradient holds.
  let q := 512 * (Real.sqrt N * (L : ℝ) ^ 2 + 1) * K.B₃
  have hq : 0 < q := by positivity
  have hs₂ : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * (1 / q))) ≤ 1 / 512 := by
    rw [show Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * (1 / q))) =
      Real.sqrt N * (L : ℝ) ^ 2 / (Real.sqrt N * (L : ℝ) ^ 2 + 1) * (1 / 512) by
        simp only [q]; field_simp]
    exact mul_le_of_le_one_left (by norm_num) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hs₃ : B₆ * (1 / (4096 * B₆)) < 1 / 2048 := by
    field_simp
    norm_num
  refine ⟨min ε₁ (1 / q), min r₁ (1 / (4096 * B₆)), δ₂, boundaryGradientBound N L B₆ δ₂,
    max ϱ (summationR1 L (1 / 2) δ₂), lt_min hε₁ (by positivity), lt_min hr₁ (by positivity), hδ₂,
    boundaryGradientBound_nonneg N L hB₆.le δ₂, ?_⟩
  intro eMc hMc hϱ C hCL heMc hM₂ 𝔱 n hn hn₀ Z hZ V ε hε hεs hp ζ hζ
  let P := K.cubeTestParams hr hG C eMc heMc
  obtain ⟨φ, -, hf, hreal⟩ := H eMc hMc ((le_max_left _ _).trans hϱ) C hCL heMc hM₂ 𝔱 n hn Z hZ V ε
    hε (hεs.trans (min_le_left _ _)) hp
  subst L
  have hf' := hf.mono (min_le_left r₁ (1 / (4096 * B₆)))
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hdef : P.IsFreeDefined 𝔱 n hn Z V :=
    (hreal 0 ⟨fun _ ↦ G.zero_mem_lie, by simpa using hr₁.le⟩ V fun b ↦ by simp).1
  have hH := hk.minimiserHyp_freeSeq (C := C) rfl heMc hMc' hM₂ hn hZ
  have hreg := CubeTestParams.freeMinimiser_mem_regularFields hH.minimalOrbit hK.le
    hH.a₁v_nonneg hdef hp hε (hZ.of_dvd (C.cells_side_dvd_pi hn))
  have hΩ : (P.freeSeq n hn Z).Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  let U := ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig
  refine ⟨fun B ↦ plaquetteActionOn Z ζ
      (expMul (C.spacing 0) ((P.freeSeq n hn Z).fieldFamily n hn φ B) U) -
        plaquetteActionOn Z ζ U, ?_, ?_, fun B hB V' hV' ↦ ?_, fun B hB b hb d hd X hX hXb ↦ ?_⟩
  · exact sub_eq_zero.2 (congrArg (plaquetteActionOn Z _) ((congrArg (expMul (C.spacing 0) · U)
      (DomainSeq.fieldFamily_zero hf'.zero)).trans (expMul_zero_left _ U)))
  · exact (DomainSeq.analyticOnNhd_plaquetteActionOn_fieldFamily hG hf'.analytic Z _ (C.spacing 0)
      U).sub analyticOnNhd_const
  · obtain ⟨hd, u, -, hu⟩ := hreal B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ V' hV'
    exact ⟨hd, congrArg (· - _) (plaquetteActionOn_eq_of_eqOnBondsIn_gauge hu)⟩
  · rw [fderiv_sub_const]
    refine DomainSeq.norm_fderiv_plaquetteActionOn_fieldFamily_le_exp hf' hreg
      (mul_nonneg hK.le hε) ?_ hB₆.le hδ₂ ?_ ((le_max_right _ _).trans hϱ) hn₀ hΩ hB ?_ hb hζ hd
      hX hXb
    · refine le_trans ?_ hs₂
      gcongr
      exact hεs.trans (min_le_right _ _)
    · change 4 * C.L ≤ 27 * C.L ^ eMc
      have h₁ : C.L ^ 2 ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos K.two_le_eM₁
      have h₂ : C.L ≤ C.L ^ 2 := Nat.le_self_pow two_ne_zero _
      have h₃ := (h₂.trans h₁).trans ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc')
      omega
    · exact (mul_le_mul_of_nonneg_left (hB.2.trans (min_le_right _ _)) hB₆.le).trans_lt hs₃

end CoreLean.WilsonLoop
