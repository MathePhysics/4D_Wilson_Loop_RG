module

public import CoreLean.WilsonLoop.Core.AffinePartVanishing
public import CoreLean.WilsonLoop.Core.BasePhaseSignedPerm
public import CoreLean.WilsonLoop.Core.FeynmanGaugeCosetFunctional
public import CoreLean.WilsonLoop.Core.InfiniteVolumeCovariance
public import CoreLean.WilsonLoop.Core.LatticeBubbleSignedPerm
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbolSymmetry
public import CoreLean.WilsonLoop.ForMathlib.Topology.Instances.Matrix.ContinuousOn

/-!
# The affine part of the polarisation of the Feynman gauge functional vanishes

Supplement, the remark after `S-lem:angular-coefficient` ("The affine part of `Ψ_F` vanishes"):
`Ψ_F(ξ) v̌(ξ) = 0` and `Ψ_F(R ξ) = R Ψ_F(ξ) R⁻¹` for the signed permutations `R`, so that the
steps of `S-lem:second-order-vanishing`(a) applied to the affine part `a₀ + a₁ ξ` of
`Ψ_F - 2κ (¼ ΔI_v - ½ ΔI_gh)` give `a₀ = 0` and `a₁ = 0`
(`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`, through
`Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO_mulVec`).  Then the expansion of
`Ψ_F` in its bubbles follows (`feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`).

The Lean `Ψ_F` (`feynmanGaugeSymbol`) is in the base phases, where the pure gauge amplitude is
`v(ξ)_μ = e^{iξ_μ} - 1` (`d1sym`) and a signed permutation `R` acts at the momentum `ξ` by
`ρ(R, ξ) = D(R ξ) P_R D(ξ)^*` (`basePhaseSignedPerm`), with `D(ξ) = diag(e^{iξ_μ/2})` and the
signed permutation matrix `P_R`: `ρ(R, ξ) v(ξ) = v(R ξ)`.

* **Transversality** is proved, up to `O(|ξ|²)`: the integral of the integrand of `-F_0`
  annihilates `v(ξ)` at every `ξ ≠ 0` in `(-π, π)^4`
  (`infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol_mulVec_d1sym`), being the bare symbol
  `Ψ_0` (Step 2 of `S-prop:bare-polarisation`, `bareSymbol_eq_infiniteVolumeIntegral`), which is
  transverse at the momenta of the tori (Step 4, `annihilates_bareSymbol`), and these are dense;
  `Ψ_F` differs from it by the integral of the factor `½ log det(1 + S_D 𝒲)`
  (`feynmanGaugeSymbol_mulVec_d1sym`), which is `O(|ξ|²)` (Step 3).
* **Covariance** of `Ψ_F` is the source's statement (`feynmanGaugeSymbol_signedPerm`).  It is
  proved from the covariance of the sums on the tori, where `B_F` is invariant under the lattice
  symmetries (`eventually_finiteVolumeSum_feynmanGaugeIntegrandSymbol_signedPerm`, from the
  invariance `feynmanGaugeCosetFunctional_comp_fieldEquiv`, from the covariance of the operators
  of the cosets, `cosetFeynmanGaugeOperator_fieldEquiv` and `cosetGhostOperator_fieldEquiv`), by
  continuity and density (`infiniteVolumeIntegral_comp_eq_of_eventually_finiteVolumeSum`): the
  integrand itself is not covariant pointwise.  The bubbles `I_v`, `I_gh` (in the midpoint phases)
  are covariant pointwise (`latticeBubble_vectorBubbleNumerator_signedPerm`,
  `Core/LatticeBubbleSignedPerm.lean`).

## Main statements

* `infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol_mulVec_d1sym`,
  `feynmanGaugeSymbol_mulVec_d1sym`: the transversality.
* `eventually_finiteVolumeSum_feynmanGaugeIntegrandSymbol_signedPerm`: the covariance of the sums
  on the tori.
* `feynmanGaugeSymbol_signedPerm`: the covariance of `Ψ_F`.
* `eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`: the affine part
  vanishes.
* `feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`,
  `feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`,
  `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`: the expansion of `Ψ_F` in its bubbles.

## References

* Supplement `S-lem:second-order-vanishing`(a) and its proof, `S-lem:angular-coefficient` and
  the remark after it, `S-prop:bare-polarisation` (Steps 2–4).
-/

@[expose] public section

open Filter Set Asymptotics Matrix CoreLean.MomentumSymbols
open scoped Topology Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### Transversality -/

section Transversality

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The integral of the integrand of `-F_0` is transverse near `0`** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 4): at every `ξ ≠ 0` in `(-π, π)^4`,
`(∫ 𝓜(ℓ, ξ) d⁴ℓ/(2π)⁴) v(ξ) = 0` for `𝓜 = bareFeynmanGaugeIntegrandSymbol` and
`v(ξ)_μ = e^{iξ_μ} - 1`.  At the momenta of the tori the integral is the bare symbol `Ψ_0`
(`bareSymbol_eq_infiniteVolumeIntegral`), which annihilates `v` (`annihilates_bareSymbol`); both
sides are continuous off the lattice `2πℤ⁴` (`continuousOn_infiniteVolumeIntegral`), and the
momenta of the tori are dense (`EuclideanSpace.dense_iUnion_cubicLattice_div`). -/
theorem infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol_mulVec_d1sym
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ0 : ξ ≠ 0) (hξπ : ∀ μ, |ξ μ| < π) :
    infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace) ξ *ᵥ
      d1sym ξ.ofLp = 0 := by
  set U := {ξ : EuclideanSpace ℝ (Fin 4) | ξ ≠ 0 ∧ ∀ μ, |ξ μ| < π}
  have hU : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact isOpen_ne.inter <| isOpen_iInter_of_finite fun μ ↦
      isOpen_lt ((PiLp.continuous_apply 2 _ μ).abs) continuous_const
  have hUd : U ⊆ {p | 0 < momentumDist p} := fun p hp ↦ by
    rw [mem_ofPred_eq, momentumDist_of_mem_cube fun μ ↦ (hp.2 μ).le]
    exact norm_pos_iff.2 hp.1
  have hM : ContinuousOn
      (infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace)) U :=
    (continuousOn_infiniteVolumeIntegral
      (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol _) (by norm_num)).mono hUd
  have hv : Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦ d1sym p.ofLp := by
    unfold d1sym
    fun_prop
  have hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) ↦
      infiniteVolumeIntegral (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace) p *ᵥ
        d1sym p.ofLp) U :=
    hM.matrix_mulVec hv.continuousOn
  have hzero : EqOn (fun p ↦ infiniteVolumeIntegral
      (bareFeynmanGaugeIntegrandSymbol G.lieInput_of_compactSpace) p *ᵥ d1sym p.ofLp) 0
      (U ∩ ⋃ N : ℕ+, (torusMomenta (Fin 4) N : Set _)) := by
    rintro p ⟨⟨hp0, hpπ⟩, hp⟩
    have hne := torusSides_singleton_neBot hp
    simp only [Pi.zero_apply]
    rw [← bareSymbol_eq_infiniteVolumeIntegral G hne
      (fun μ ↦ ⟨(abs_lt.1 (hpπ μ)).1, (abs_lt.1 (hpπ μ)).2.le⟩) hp0]
    exact (annihilates_bareSymbol G hsimple (ξ := p.ofLp) hne).mulVec_eq_zero
  exact hzero.of_subset_closure hf continuousOn_const inter_subset_left
    ((EuclideanSpace.dense_iUnion_cubicLattice_div Real.pi_pos).open_subset_closure_inter hU)
    ⟨hξ0, hξπ⟩

/-- **`Ψ_F` is transverse up to the factor** (Supplement `S-prop:bare-polarisation`, Steps 2–4):
at every `ξ ≠ 0` in `(-π, π)^4`, `Ψ_F(ξ) v(ξ) = -(∫ ½ 𝓜_{1 + S_D 𝒲}(ℓ, ξ) d⁴ℓ/(2π)⁴) v(ξ)`, the
integral of the factor being `O(|ξ|²)` (Step 3,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`), so that
`Ψ_F(ξ) v(ξ) = O(|ξ|³)`.  In the source, `Ψ_F v̌ = 0` exactly, by the gauge invariance of `B_F`;
the first order in `ξ` is all that the vanishing of the affine part uses. -/
theorem feynmanGaugeSymbol_mulVec_d1sym [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {ξ : EuclideanSpace ℝ (Fin 4)} (hξ0 : ξ ≠ 0) (hξπ : ∀ μ, |ξ μ| < π) :
    feynmanGaugeSymbol G.lieInput_of_compactSpace ξ *ᵥ d1sym ξ.ofLp =
      -(infiniteVolumeIntegral (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace) ξ *ᵥ
        d1sym ξ.ofLp) := by
  have hd : 0 < momentumDist ξ := by
    rw [momentumDist_of_mem_cube fun μ ↦ (hξπ μ).le]
    exact norm_pos_iff.2 hξ0
  have h := infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol_mulVec_d1sym G hsimple hξ0 hξπ
  rw [infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol _ hd, add_mulVec] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `|A v(ξ)| ≤ ‖A‖ |ξ|`, from `|e^{iξ_μ} - 1| ≤ |ξ_μ|`. -/
theorem norm_mulVec_d1sym_le (A : Matrix (Fin 4) (Fin 4) ℂ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖A *ᵥ d1sym ξ.ofLp‖ ≤ ‖A‖ * ‖ξ‖ := by
  have hv : ‖WithLp.toLp 2 (d1sym ξ.ofLp)‖ ≤ ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    gcongr with μ
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  refine (PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ d1sym ξ.ofLp)) i).trans ?_
  exact (A.l2_opNorm_mulVec (WithLp.toLp 2 (d1sym ξ.ofLp))).trans (by gcongr)

/-- `A(ξ) = O(|ξ|)` implies `A(ξ) v(ξ) = o(ξ)` as `ξ → 0`, `ξ ≠ 0`. -/
theorem isLittleO_mulVec_d1sym {A : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖) :
    (fun ξ ↦ A ξ *ᵥ d1sym ξ.ofLp) =o[𝓝[≠] 0] fun ξ ↦ ξ := by
  have h1 : (fun ξ ↦ A ξ *ᵥ d1sym ξ.ofLp) =O[𝓝[≠] 0] fun ξ ↦ ‖A ξ‖ * ‖ξ‖ :=
    isBigO_of_le' (c := 1) _ fun ξ ↦ by simpa using norm_mulVec_d1sym_le (A ξ) ξ
  have h2 : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ‖ξ‖) =o[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
    isLittleO_one_iff ℝ |>.2 <| by
      simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 4))).mono_left
        nhdsWithin_le_nhds
  refine (isLittleO_norm_right.1 ?_)
  simpa using h1.trans_isLittleO (hA.norm_left.mul_isLittleO h2)

end Transversality

/-! ### Covariance -/

section Covariance

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The sums on the tori of the integrand of `B_F` are covariant under the signed
permutations** (Supplement, the remark after `S-lem:angular-coefficient`, at the momenta of the
tori, where `B_F` is invariant under the lattice symmetries): at a momentum `ξ ≢ 0`, on the tori of
large side which have `ξ` among their momenta,
`Π^K(R ξ) = ρ(R, ξ) Π^K(ξ) ρ(R, ξ)^*` for the sums `Π^K = finiteVolumeSum` of the integrand
`feynmanGaugeIntegrandSymbol` off the multiples `ℤξ + 2π ℤ^4`, in the base phases
(`basePhaseSignedPerm`).

The proof: at a torus of large side `K` which has `ξ` among its momenta, `ξ` is the momentum of a
label `q ≠ 0` modulo `2π ℤ^4` (`exists_sub_torusMomentum_mem_cubicLattice`), and `R ξ` that of
`R q` (`torusMomentum_piLinearEquiv_sub_mem_cubicLattice`); the sums and `ρ(R, ·)` are periodic
(`finiteVolumeSum_add_of_mem_cubicLattice`, `basePhaseSignedPerm_add_of_mem_cubicLattice`).  The
sums are the symbols at the plane waves of the Feynman gauge functional on the cosets
(`eventually_planeWaveSymbol_feynmanGaugeCosetFunctional_eq_finiteVolumeSum`), which is invariant
under the lattice symmetry `LatticeSymm.ofSignedPerm R`
(`feynmanGaugeCosetFunctional_comp_fieldEquiv`), so that its symbols at `q` and `R q`
are conjugate by `ρ(R, p_q)` (`LatticeSymm.planeWaveSymbol_eq_of_comp_fieldEquiv`).

The identity is not one of the summands: the integrand is not covariant pointwise in the internal
momentum.  On a bond which `R` reverses the vertices of `𝐇` and of `D Dᵀ` pick up commutator terms
with `Ad(e^{-ib})`, which cancel between the two only after the shift `ℓ ↦ ℓ + ξ` of the internal
momentum: exactly in the sums off `ℤξ`, not term by term.  (Checked numerically against a
transcription of the definitions for `SU(2)`, on tori of sides `4`, `5`, `6`, `8`, for momenta
with components `π` among them: the sums off `ℤξ` are covariant to rounding, the sums off
`{0, -ξ}` only up to the terms of the zero modes, and the integrand pointwise not at all.) -/
theorem eventually_finiteVolumeSum_feynmanGaugeIntegrandSymbol_signedPerm
    (R : SignedPerm (Fin 4)) {ξ : EuclideanSpace ℝ (Fin 4)} (hξ : 0 < momentumDist ξ) :
    ∀ᶠ K : ℕ+ in torusSides {ξ},
      finiteVolumeSum (feynmanGaugeIntegrandSymbol hG) K (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
        basePhaseSignedPerm R ξ * finiteVolumeSum (feynmanGaugeIntegrandSymbol hG) K ξ *
          (basePhaseSignedPerm R ξ)ᴴ := by
  set M := feynmanGaugeIntegrandSymbol hG
  have hper (K : ℕ+) (p : EuclideanSpace ℝ (Fin 4)) {ℓ : EuclideanSpace ℝ (Fin 4)}
      (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) π) :
      finiteVolumeSum M K (p + ℓ) = finiteVolumeSum M K p :=
    finiteVolumeSum_add_of_mem_cubicLattice
      (isTorusSymbolOf_feynmanGaugeIntegrandSymbol hG).periodic_right K p hℓ
  filter_upwards [(eventually_planeWaveSymbol_feynmanGaugeCosetFunctional_eq_finiteVolumeSum
    hG).filter_mono (torusSides_le_atTop _), eventually_subset_torusMomenta {ξ}] with K hK hξK
  -- `ξ` is the momentum of a label `q ≠ 0` modulo `2π ℤ^4`, and `R ξ` that of `R q`
  obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubicLattice (hξK rfl)
  have hq₀ : q ≠ 0 := by
    rintro rfl
    refine momentumDist_pos_iff.1 hξ ?_
    simpa using hq
  set Rq := R.piLinearEquiv (ZMod K) (ZMod K) q
  have hRq₀ : Rq ≠ 0 := (map_ne_zero_iff _ (R.piLinearEquiv _ _).injective).2 hq₀
  have hRξ : R.linearIsometryEquiv 2 ℝ ℝ ξ - torusMomentum Rq ∈
      EuclideanSpace.cubicLattice (Fin 4) π := by
    have h₁ := R.linearIsometryEquiv_mem_cubicLattice_iff.2 hq
    rw [map_sub] at h₁
    convert sub_mem h₁ (torusMomentum_piLinearEquiv_sub_mem_cubicLattice R q) using 1
    abel
  -- the symbols of `B_F` at `q` and `R q` are carried into each other by `ofSignedPerm R`
  have hcov := (LatticeSymm.ofSignedPerm (n := K) R).planeWaveSymbol_eq_of_comp_fieldEquiv
    (hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional hG _).contDiffAt
    (feynmanGaugeCosetFunctional_comp_fieldEquiv hG _ q).eventuallyEq q
  simp only [LatticeSymm.linearPart_ofSignedPerm] at hcov
  have hξq := hper K (torusMomentum q) hq
  rw [add_sub_cancel] at hξq
  calc finiteVolumeSum M K (R.linearIsometryEquiv 2 ℝ ℝ ξ)
      = finiteVolumeSum M K (torusMomentum Rq) := by
        rw [← hper K (torusMomentum Rq) hRξ, add_sub_cancel]
    _ = planeWaveSymbol (feynmanGaugeCosetFunctional hG Rq) Rq := (hK Rq hRq₀).symm
    _ = basePhaseSignedPerm R (torusMomentum q) *
          planeWaveSymbol (feynmanGaugeCosetFunctional hG q) q *
            (basePhaseSignedPerm R (torusMomentum q))ᴴ := hcov
    _ = basePhaseSignedPerm R ξ * finiteVolumeSum M K ξ * (basePhaseSignedPerm R ξ)ᴴ := by
        rw [hK q hq₀, hξq, ← basePhaseSignedPerm_add_of_mem_cubicLattice R (torusMomentum q) hq,
          add_sub_cancel]

/-- **`Ψ_F` is covariant under the signed permutations** (Supplement, the remark after
`S-lem:angular-coefficient`: "`Ψ_F(Rξ) = RΨ_F(ξ)R⁻¹` for the signed permutations `R`"): at every
momentum `ξ ≢ 0`, `Ψ_F(R ξ) = ρ(R, ξ) Ψ_F(ξ) ρ(R, ξ)^*` in the base phases
(`basePhaseSignedPerm`).

The proof is that of the transversality
(`infiniteVolumeIntegral_bareFeynmanGaugeIntegrandSymbol_mulVec_d1sym`): the identity holds on the
tori (`eventually_finiteVolumeSum_feynmanGaugeIntegrandSymbol_signedPerm`, where `B_F` is
invariant under the lattice symmetries), and passes to the limits `Ψ_F`
(`infiniteVolumeIntegral_comp_eq_of_eventually_finiteVolumeSum`): `R` maps the momenta of each
torus to themselves and preserves `d(ξ) > 0` (`SignedPerm.linearIsometryEquiv_mem_cubicLattice_iff`,
`momentumDist_signedPerm`), and `ρ(R, ξ)` is continuous (`continuous_basePhaseSignedPerm`).  The
substitution `ℓ ↦ R ℓ` alone does not prove it: the integrand is not covariant pointwise. -/
theorem feynmanGaugeSymbol_signedPerm (R : SignedPerm (Fin 4)) {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : 0 < momentumDist ξ) :
    feynmanGaugeSymbol hG (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      basePhaseSignedPerm R ξ * feynmanGaugeSymbol hG ξ * (basePhaseSignedPerm R ξ)ᴴ := by
  have hρ := continuous_basePhaseSignedPerm R
  have hM := isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol hG
  exact infiniteVolumeIntegral_comp_eq_of_eventually_finiteVolumeSum hM (by norm_num)
    (by norm_num) hM (by norm_num) (by norm_num) (R.linearIsometryEquiv 2 ℝ ℝ).continuous
    (fun p hp ↦ (momentumDist_signedPerm R p).symm ▸ hp)
    (fun _ _ ↦ R.linearIsometryEquiv_mem_cubicLattice_iff.2)
    (Φ := fun p A ↦ basePhaseSignedPerm R p * A * (basePhaseSignedPerm R p)ᴴ)
    ((((hρ.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
      (hρ.comp continuous_fst).matrix_conjTranspose).continuousOn)
    (fun _ hp _ ↦ eventually_finiteVolumeSum_feynmanGaugeIntegrandSymbol_signedPerm hG R hp) hξ

end Covariance

/-! ### The vanishing of the affine part and the expansion of `Ψ_F` -/

section AffinePart

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The affine part of `Ψ_F` vanishes** (Supplement, the remark after
`S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): every affine part at `0`
(`HasAffinePart` at `0`, along `ξ → 0`, `ξ ≠ 0`) of `Ψ_F(ξ) - 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) -
I_gh(0)))` is `0`.  Here `Ψ_F = -½ (T_v - B_v) + (T_gh - B_gh)` near `0`, `ξ ≠ 0`
(`feynmanGaugeSymbol_eq_tadpole_sub_bubble`), and `2κ (¼ ΔI_v - ½ ΔI_gh)` carries its logarithm
(`S-lem:infrared`).

In the source: `Ψ_F(ξ) v̌(ξ) = 0`, with `v̌_μ(ξ) = 2i sin(ξ_μ/2)`, by the gauge invariance of `B_F`
and the vanishing of its first-order term (an invariant linear form on the simple Lie algebra),
and `Ψ_F(Rξ) = R Ψ_F(ξ) R⁻¹` for the signed permutations `R`; the steps of
`S-lem:second-order-vanishing`(a) which determine `T(0)` and `∇T(0)`, applied to the affine part
`a₀ + a₁ ξ`, give `a₀ = 0` and `a₁ = 0`, the logarithmic part being covariant and annihilating
`v̌` up to higher order.

The proof is that of the source, in the base phases
(`Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO_mulVec`, with the reflections in the
base phases `basePhaseSignedPerm`):
* **transversality to first order**: `Ψ_F(ξ) v(ξ) = O(|ξ|³)` (`feynmanGaugeSymbol_mulVec_d1sym`,
  from the transversality of `Ψ_0`, Step 4 of `S-prop:bare-polarisation`, and Step 3), and the
  logarithmic part is `O(|ξ|)`
  (`IsLatticeBubbleNumerator.isBigO_latticeBubble_sub_latticeBubble_zero`), so that it
  annihilates `v(ξ) = O(|ξ|)` up to `O(|ξ|²)`;
* **covariance to first order**: `Ψ_F` is covariant (`feynmanGaugeSymbol_signedPerm`),
  and the logarithmic part is covariant in the midpoint phases
  (`latticeBubble_vectorBubbleNumerator_signedPerm`,
  `latticeBubble_ghostBubbleNumerator_signedPerm`); in the base phases its covariance defect is
  `O(|ξ|) (ρ(R, ξ) - ρ(R, 0)) = o(|ξ|)`.

The hypotheses are those of `feynmanGaugeSymbol_sub_feynmanBubbles_isBigO`: the simplicity of
`G` makes the first-order term of `B_F` vanish, through `annihilates_bareSymbol`. -/
theorem eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {a₀ : Matrix (Fin 4) (Fin 4) ℂ}
    {a₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ}
    (h : HasAffinePart (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (-1 / 2 : ℝ) •
          (latticeTadpole (oneLoopTadpoleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₂) ξ -
            latticeBubble (oneLoopBubbleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator
            (bareGhostSymbols G.lieInput_of_compactSpace).s₂) ξ -
          latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols G.lieInput_of_compactSpace).s₁
            (bareGhostSymbols G.lieInput_of_compactSpace).s₁') ξ) -
        (2 * killingConstant G.lieInput_of_compactSpace) •
          ((4 : ℝ)⁻¹ •
              (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
            (2 : ℝ)⁻¹ •
              (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      a₀ a₁ 0 (𝓝[≠] 0)) :
    a₀ = 0 ∧ a₁ = 0 := by
  have := hsimple.neZero
  set hG := G.lieInput_of_compactSpace
  set L : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ := fun ξ ↦
    (2 * killingConstant hG) •
      ((4 : ℝ)⁻¹ • (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
        (2 : ℝ)⁻¹ •
          (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)) with hL
  -- the function is `Ψ_F - L` near `0`
  have hΨ : HasAffinePart (fun ξ ↦ feynmanGaugeSymbol hG ξ - L ξ) a₀ a₁ 0 (𝓝[≠] 0) :=
    h.congr' <| by
      filter_upwards [eventually_nhdsNE_zero_momentumDist_pos] with ξ hξ
      rw [feynmanGaugeSymbol_eq_tadpole_sub_bubble _ hξ]
  -- the logarithmic part `L` is `O(|ξ|)` and covariant in the midpoint phases
  have hLO : L =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ :=
    ((((isLatticeBubbleNumerator_vectorBubbleNumerator (ι := Fin 4)
      ).isBigO_latticeBubble_sub_latticeBubble_zero.const_smul_left (4 : ℝ)⁻¹).sub
        ((isLatticeBubbleNumerator_ghostBubbleNumerator (ι := Fin 4)
          ).isBigO_latticeBubble_sub_latticeBubble_zero.const_smul_left (2 : ℝ)⁻¹)).const_smul_left
            (2 * killingConstant hG)).mono nhdsWithin_le_nhds
  have hLR (R : SignedPerm (Fin 4)) (ξ : EuclideanSpace ℝ (Fin 4)) :
      L (R.linearIsometryEquiv 2 ℝ ℝ ξ) = R.toMatrix * L ξ * R.toMatrixᵀ := by
    have hv0 := latticeBubble_vectorBubbleNumerator_signedPerm R 0
    have hg0 := latticeBubble_ghostBubbleNumerator_signedPerm R 0
    rw [map_zero] at hv0 hg0
    simp only [hL, latticeBubble_vectorBubbleNumerator_signedPerm,
      latticeBubble_ghostBubbleNumerator_signedPerm]
    conv_lhs => rw [hv0, hg0]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- transversality: `(Ψ_F - L) v = -(∫ factor) v - L v`, both `O(|ξ|) v = o(ξ)`
  have hsq : (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ ‖ξ‖ ^ 2) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
      one_pos)] with ξ hξ
    rw [mem_closedBall_zero_iff] at hξ
    simpa [sq] using mul_le_mul_of_nonneg_right hξ (norm_nonneg ξ)
  have hv : (fun ξ ↦ (feynmanGaugeSymbol hG ξ - L ξ) *ᵥ fun μ ↦ Complex.exp (Complex.I * ξ μ) - 1)
      =o[𝓝[≠] 0] fun ξ ↦ ξ := by
    refine (isLittleO_mulVec_d1sym
      (((isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol G).trans hsq).neg_left.sub
        hLO)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds
      (0 : EuclideanSpace ℝ (Fin 4)) Real.pi_pos)] with ξ hξ0 hξπ
    have hξπ' (μ : Fin 4) : |ξ μ| < π := by
      rw [mem_ball_zero_iff] at hξπ
      simpa using (PiLp.norm_apply_le ξ μ).trans_lt hξπ
    rw [sub_mulVec, sub_mulVec, neg_mulVec, ← feynmanGaugeSymbol_mulVec_d1sym G hsimple hξ0 hξπ']
    rfl
  -- covariance: `ρ` cancels in `Ψ_F`, and the defect of `L` is `O(|ξ|) (ρ - P) = o(ξ)`
  have hcov (R : SignedPerm (Fin 4)) : (fun ξ ↦
      (feynmanGaugeSymbol hG (R.linearIsometryEquiv 2 ℝ ℝ ξ) - L (R.linearIsometryEquiv 2 ℝ ℝ ξ)) *
          basePhaseSignedPerm R ξ -
        basePhaseSignedPerm R ξ * (feynmanGaugeSymbol hG ξ - L ξ)) =o[𝓝[≠] 0] fun ξ ↦ ξ := by
    have hρ : (fun ξ ↦ basePhaseSignedPerm R ξ - R.toMatrix) =o[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 <| tendsto_sub_nhds_zero_iff.2 <| by
        simpa using ((continuous_basePhaseSignedPerm R).tendsto 0).mono_left nhdsWithin_le_nhds
    have hPLP : (fun ξ ↦ R.toMatrix * L ξ * R.toMatrixᵀ) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ := by
      simpa using ((isBigO_const_const R.toMatrix one_ne_zero _).mul hLO).mul
        (isBigO_const_const R.toMatrixᵀ one_ne_zero _)
    have key := (by simpa using hPLP.mul_isLittleO hρ :
        (fun ξ ↦ R.toMatrix * L ξ * R.toMatrixᵀ * (basePhaseSignedPerm R ξ - R.toMatrix))
          =o[𝓝[≠] 0] fun ξ ↦ ‖ξ‖).sub
      (by simpa using hρ.mul_isBigO hLO :
        (fun ξ ↦ (basePhaseSignedPerm R ξ - R.toMatrix) * L ξ) =o[𝓝[≠] 0] fun ξ ↦ ‖ξ‖)
    refine isLittleO_norm_right.1 (key.neg_left.congr' ?_ EventuallyEq.rfl)
    filter_upwards [eventually_nhdsNE_zero_momentumDist_pos] with ξ hξ
    rw [feynmanGaugeSymbol_signedPerm hG R hξ, hLR R ξ]
    simp only [mul_sub, sub_mul, mul_assoc, conjTranspose_basePhaseSignedPerm_mul,
      SignedPerm.transpose_toMatrix_mul_toMatrix, mul_one]
    abel
  exact hΨ.eq_zero_and_eq_zero_of_isLittleO_mulVec hv
    (ρ := fun l ↦ basePhaseSignedPerm (SignedPerm.reflection l))
    (fun l ↦ (continuous_basePhaseSignedPerm _).continuousAt)
    (fun l ↦ basePhaseSignedPerm_zero _) fun l ↦ hcov _

/-- **The vector half of `Ψ_F` and the affine part of its ghost half** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`; the remark after
`S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - κ D(ξ) I_gh(0) D(ξ)^*) = 2κ ¼ (I_v(ξ) - I_v(0)) + O(|ξ|²)`.

Here `T_v`, `B_v` are the tadpole and the bubble of the Feynman gauge family `𝐇 + D Dᵀ`
(`bareFeynmanGaugeSymbols`), `T_gh` the tadpole of the ghost family `Dᵀ D`, `I_v`, `I_gh` the
lattice bubbles of `vectorBubbleNumerator` and `ghostBubbleNumerator`, and
`D(ξ) = diag(e^{iξ_μ/2})` (`midpointPhase`).  The proof puts together two statements of the
source:
* the left side has an affine part at `0`: the tadpoles have one
  (`hasAffinePart_latticeTadpole`, their numerators being smooth,
  `contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols`,
  `contDiff_oneLoopTadpoleNumerator_bareGhostSymbols`), `κ D(ξ) I_gh(0) D(ξ)^*` is smooth
  (`contDiff_midpointPhase_mul_mul_conjTranspose`), and `B_v - κ (I_v(ξ) - I_v(0))` has one by the
  change of chart (`admitsAffinePart_vectorBubble_sub_increment`);
* this affine part is that of `Ψ_F - 2κ (¼ ΔI_v - ½ ΔI_gh)`, the two differing by `O(|ξ|²)`
  (`isBigO_ghostBubble_sub_increment`), which vanishes
  (`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`). -/
theorem feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (-1 / 2 : ℝ) •
          (latticeTadpole (oneLoopTadpoleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₂) ξ -
            latticeBubble (oneLoopBubbleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator
            (bareGhostSymbols G.lieInput_of_compactSpace).s₂) ξ -
          killingConstant G.lieInput_of_compactSpace •
            (midpointPhase ξ * latticeBubble ghostBubbleNumerator 0 * (midpointPhase ξ)ᴴ)) -
        (2 * killingConstant G.lieInput_of_compactSpace) •
          ((4 : ℝ)⁻¹ •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  set hG := G.lieInput_of_compactSpace
  set κ := killingConstant hG
  -- the affine parts of the tadpoles, of `κ D I_gh(0) D^*` and of `B_v - κ ΔI_v`
  have hTv := (hasAffinePart_latticeTadpole
    ((contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols hG).of_le (by norm_num))).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hTgh := (hasAffinePart_latticeTadpole
    ((contDiff_oneLoopTadpoleNumerator_bareGhostSymbols hG).of_le (by norm_num))).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hc := ((contDiff_midpointPhase_mul_mul_conjTranspose
    (latticeBubble ghostBubbleNumerator 0)).contDiffAt (x := 0)).hasAffinePart.mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨b₀, b₁, hB⟩ := admitsAffinePart_vectorBubble_sub_increment hG
  have h := ((hTv.sub hB).const_smul (-1 / 2 : ℝ)).add (hTgh.sub (hc.const_smul κ))
  -- it is the affine part of `Ψ_F - 2κ (¼ ΔI_v - ½ ΔI_gh)`, which vanishes
  have hgh := ((isBigO_ghostBubble_sub_increment hG).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  obtain ⟨h₀, h₁⟩ := eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles G
    hsimple (h.congr_of_isBigO (hgh.neg_left.congr (fun ξ ↦ by module) fun ξ ↦ by simp))
  rw [h₀, h₁, hasAffinePart_zero_zero_iff] at h
  exact h.congr (fun ξ ↦ by module) fun ξ ↦ by simp

/-- **The expansion of `Ψ_F` in its tadpoles and bubbles** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`, `S-eq:bubble` and the
vanishing of the affine part): as `ξ → 0`, `ξ ≠ 0`,
`-½ (T_v(ξ) - B_v(ξ)) + (T_gh(ξ) - B_gh(ξ)) =
2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`.

The ghost bubble is `B_gh(ξ) = κ D I_gh(0) D^* + κ (I_gh(ξ) - I_gh(0)) + O(|ξ|²)`
(`isBigO_ghostBubble_sub_increment`); the rest is
`feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO`. -/
theorem feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (-1 / 2 : ℝ) •
          (latticeTadpole (oneLoopTadpoleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₂) ξ -
            latticeBubble (oneLoopBubbleNumerator
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁
              (bareFeynmanGaugeSymbols G.lieInput_of_compactSpace).s₁') ξ) +
        (latticeTadpole (oneLoopTadpoleNumerator
            (bareGhostSymbols G.lieInput_of_compactSpace).s₂) ξ -
          latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols G.lieInput_of_compactSpace).s₁
            (bareGhostSymbols G.lieInput_of_compactSpace).s₁') ξ) -
        (2 * killingConstant G.lieInput_of_compactSpace) •
          ((4 : ℝ)⁻¹ •
              (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
            (2 : ℝ)⁻¹ •
              (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 :=
  ((feynmanGaugeVectorHalf_add_ghostAffinePart_isBigO G hsimple).sub
    ((isBigO_ghostBubble_sub_increment G.lieInput_of_compactSpace).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ)))).congr_left fun ξ ↦ by module


/-- **`Ψ_F` is the combination of the two bubbles of `B_F`, up to `O(|ξ|²)`** (Supplement
`S-lem:angular-coefficient`, step "Expansion", with `S-eq:chart-change`; `S-eq:bubble`; the remark
after `S-lem:angular-coefficient`: "The affine part of `Ψ_F` vanishes"): as `ξ → 0`, `ξ ≠ 0`,
`Ψ_F(ξ) = 2κ (¼ (I_v(ξ) - I_v(0)) - ½ (I_gh(ξ) - I_gh(0))) + O(|ξ|²)`, with the bubbles `I_v`,
`I_gh` of the numerators `vectorBubbleNumerator` and `ghostBubbleNumerator`.

The factor `2` is that of the polarisation, twice the part of second order
(`¼ Tr(G V¹_v G V¹_v) - ½ Tr(G V¹_gh G V¹_gh)`, step "Expansion"); the constant terms `I(0)` and
the one-propagator terms make up the affine part of `Ψ_F`, which vanishes.  `Ψ_F` is in base
phases, as `bareSymbol`, while `I_v` and `I_gh` are in the midpoint phases of the source: the
Lean bubble numerators are `D(ξ) N D(ξ)*` with `D(ξ) = diag(e^{iξ_μ/2})`, and these phases change
`Ψ_F` by `O(|ξ|²)` only: `D(ξ) - 1 = O(|ξ|)` and `I(ξ) - I(0) = O(|ξ|² ln(1/|ξ|))`, so that
conjugating `I(ξ) - I(0)` by `D(ξ)` costs `o(|ξ|²)`, while the constants `D(ξ) I(0) D(ξ)*` belong
to the affine part of `Ψ_F` in base phases, which vanishes.

The integrand of `B_F` is, for each of its two families, a tadpole minus a lattice bubble whose
numerator is the fibre trace of the vertices of first order
(`VertexSymbols.IsContinuous.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one`); the bubbles
have, after the change of chart and of phases, the quadratic parts of the vertex symbols
`vectorVertexSymbol` and `ghostVertexSymbol`, so that by the infrared lemma they give
`I(ξ) - I(0)` up to `O(|ξ|²)`; the tadpoles (smooth in `ξ`, `S-lem:infrared`, last assertion) and
the constants `I(0)` form the affine part of `Ψ_F`, which vanishes.

The proof: `feynmanGaugeSymbol_eq_tadpole_sub_bubble` at the momenta `ξ ≢ 0`, which are the
momenta near `0` other than `0` (`eventually_nhdsNE_zero_momentumDist_pos`), and the expansion of
the tadpoles and bubbles `feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO`
in which the ghost bubble is identified exactly with `κ D I_gh D^*`
(`latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`); the vector vertices are identified
through the change of chart (`exists_isLatticeBubbleNumerator_hasAffinePart_vectorBubble_sub`),
and the affine part vanishes by the transversality and the covariance of `Ψ_F`
(`feynmanGaugeSymbol_mulVec_d1sym`, `feynmanGaugeSymbol_signedPerm`,
`eq_zero_of_hasAffinePart_feynmanGaugeTadpoleBubble_sub_feynmanBubbles`). -/
theorem feynmanGaugeSymbol_sub_feynmanBubbles_isBigO [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ feynmanGaugeSymbol G.lieInput_of_compactSpace ξ -
      (2 * killingConstant G.lieInput_of_compactSpace) •
        ((4 : ℝ)⁻¹ •
            (latticeBubble vectorBubbleNumerator ξ - latticeBubble vectorBubbleNumerator 0) -
          (2 : ℝ)⁻¹ •
            (latticeBubble ghostBubbleNumerator ξ - latticeBubble ghostBubbleNumerator 0)))
      =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  refine (feynmanGaugeTadpoleBubble_sub_feynmanBubbles_isBigO G hsimple).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_nhdsNE_zero_momentumDist_pos] with ξ hξ
  rw [feynmanGaugeSymbol_eq_tadpole_sub_bubble _ hξ]

end AffinePart

end CoreLean.WilsonLoop
