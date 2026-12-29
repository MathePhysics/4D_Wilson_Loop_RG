module

public import CoreLean.UnitFormHolo
public import CoreLean.WilsonLoop.Core.LandauLineOperators
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimatesPi
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The Taylor coefficients of the current of the background

Supplement `S-lem:top-taylor`(i): the first two Taylor coefficients in `B` of the current
`J(U_{n+1}(B))` of the background, in the units of the top level, are bounded in the norm of the
supremum by the norm of the supremum of `B`, uniformly in the level and in the volume.  Along the
complex lines `τ ↦ τB` (`IsLandauLine`) the current is holomorphic, and it is small on a disc whose
radius depends on `L` and `G` only; Cauchy's estimate bounds the coefficients.

## Main statements

* `IsLandauLine.norm_smul_current_le`: the current of a line in the units of the top level.
* `exists_eventually_norm_fderiv_levelUnitCurrent_le`: `‖J^{[1]}[B]‖_∞ ≤ C ‖B‖_∞`.
* `exists_eventually_norm_fderiv_fderiv_levelUnitCurrent_le`:
  `‖J^{[2]}[B, B']‖_∞ ≤ C ‖B‖_∞ ‖B'‖_∞`.
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The scalar products of the projection onto `𝔤` of a holomorphic matrix function have
holomorphic extensions**: `⟪X, π_𝔤 g(t)⟫ = Re tr(X* g(t))`, bounded by the bound of `g` for
`‖X‖ ≤ 1`. -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.hasBoundedHolomorphicExtension_inner_proj
    {hG : G.LieInput} {f : ℝ → LieSpace hG} {g : ℂ → Matrix (Fin N) (Fin N) ℂ} {ρ M : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hM : ∀ τ ∈ ball (0 : ℂ) ρ, ‖g τ‖ ≤ M)
    (hf : ∀ᶠ t : ℝ in 𝓝 0, f t = LieSpace.proj hG (g t)) {X : LieSpace hG} (hX : ‖X‖ ≤ 1) :
    HasBoundedHolomorphicExtension (fun t ↦ ((inner ℝ X (f t) : ℝ) : ℂ)) 0 ρ M := by
  have h : HasBoundedHolomorphicExtension
      (fun t : ℝ ↦ ntr ((LieSpace.val X)ᴴ * g t)) 0 ρ M := by
    refine ⟨fun τ ↦ ntr ((LieSpace.val X)ᴴ * g τ), ?_, fun τ hτ ↦ ?_, .of_forall fun _ ↦ rfl⟩
    · rw [Complex.ofReal_zero]
      refine DifferentiableOn.congr (f := fun τ ↦ ntrL (N := N) ((LieSpace.val X)ᴴ * g τ)) ?_
        fun τ _ ↦ (ntrL_apply _).symm
      exact (ntrL (N := N)).differentiable.comp_differentiableOn
        ((differentiableOn_const _).mul hg)
    · rw [Complex.ofReal_zero] at hτ
      have hX' : hs (LieSpace.val X)ᴴ ≤ 1 := by
        rwa [hs_conjTranspose, ← LieSpace.norm_eq_hs]
      calc _ ≤ hs (LieSpace.val X)ᴴ * hs (g τ) := norm_ntr_mul_le _ _
        _ ≤ 1 * M := mul_le_mul hX' ((hs_le_opNorm (NeZero.pos N) _).trans (hM τ hτ))
          (hs_nonneg _) zero_le_one
        _ = M := one_mul M
  refine h.ofReal_re.congr ?_
  filter_upwards [hf] with t ht
  rw [ht, LieSpace.inner_proj, traceForm_apply]

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- The current in the units of a level, at the transport of a configuration of a lattice of
another name of the same size. -/
private theorem ofLp_levelUnitCurrent_cast (P : ZeroCouplingSetting G L) {n m k : ℕ} [NeZero k]
    (h : k = (P.chainScales n m).size) (U : Config N k) (j : ℕ)
    (b : Fin 4 × Site (P.levelSize n m 0)) :
    (P.levelUnitCurrent n m (U.cast h) j).ofLp b = LieSpace.proj h𝔤
      ((((L : ℝ) ^ j) ^ 3 : ℝ) • current 1 h𝔤 U b.1
        ((b.2.cast (P.chainScales n m).size_eq_nn.symm).cast h.symm)) := by
  have hc := current_cast (h.trans (P.chainScales n m).size_eq_nn) 1 h𝔤 U b.1
    ((b.2.cast (P.chainScales n m).size_eq_nn.symm).cast h.symm)
  rw [Site.cast_cast, Site.cast_cast, Site.cast_rfl] at hc
  rw [levelUnitCurrent, WithLp.ofLp_smul, Pi.smul_apply, LieSpace.ofLp_projForm1L2_apply, map_smul,
    towerConfig, Config.cast_cast, hc]

omit [NeZero N] in
/-- **The units of the current**: `r³ J₁ = (a₀ r)³ J_{a₀}`, for the currents `J₁` and `J_{a₀}` at
the spacings `1` and `a₀`. -/
private theorem norm_pow_smul_current_one {S : Lattices.SeqDom}
    (V : Config N (SequenceAverages.N0 S))
    {r : ℝ} (hr : 0 < r) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    ‖(r ^ 3 : ℝ) • current 1 h𝔤 V μ y‖ =
      (SequenceAverages.a0 S * r) ^ 3 * ‖current (PairConcrete.aC S) h𝔤 V μ y‖ := by
  have ha := SequenceAverages.a0_pos S
  have hc : current (PairConcrete.aC S) h𝔤 V =
      (PairConcrete.aC S ^ 3)⁻¹ • current 1 h𝔤 V := by
    conv_lhs => rw [← mul_one (PairConcrete.aC S)]
    rw [current_mul_spacing]
  rw [hc, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, norm_inv, norm_pow, norm_pow,
    PairConcrete.aC, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hr.le]
  field_simp

/-- **The current of a complex line of the background is small in the units of the top level**
(Supplement `S-lem:top-taylor`(i)): with `ε = B₆|τ|‖B‖_∞`, `L^{3(n+1)}|J(U(τ))| ≤ ε + O(ε²)`.
It is `IsLandauLine.vectorBlockSpacing_pow_mul_norm_current_le` on the torus. -/
theorem IsLandauLine.norm_smul_current_le {P : ZeroCouplingSetting G L} {n m : ℕ}
    {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤} {ρ B₆ : ℝ}
    {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}
    (hA : P.IsLandauLine n m B ρ B₆ A) {τ : ℂ} (hτ : τ ∈ ball (0 : ℂ) ρ)
    (h1 : B₆ * ‖τ‖ * ‖B‖ ≤ 1 / (48 * Real.sqrt N)) (μ : Fin 4)
    (y : Site (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))) :
    ‖(((L : ℝ) ^ (n + 1)) ^ 3 : ℝ) • current 1 h𝔤 (AverageHolo.moveC oneC
      (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A τ)) μ y‖ ≤
      B₆ * ‖τ‖ * ‖B‖ + 512 * N * (2 * (B₆ * ‖τ‖ * ‖B‖) ^ 2 + (B₆ * ‖τ‖ * ‖B‖) ^ 3) := by
  rw [norm_pow_smul_current_one _ (pow_pos (Nat.cast_pos.2 P.odd_L.pos) _)]
  have h := hA.vectorBlockSpacing_pow_mul_norm_current_le (P.levelTorus n m n le_rfl) hτ h1 μ y
  have hy : WalkLocal.vectorBlockSpacing (P.levelSeqDom n m n le_rfl) y =
      SequenceAverages.a0 (P.levelSeqDom n m n le_rfl) * (L : ℝ) ^ (n + 1) :=
    vectorBlockSpacing_levelSeqDom_top_eq_mul y
  rw [← hy]
  exact h

/-- The scalar products of the current of the background along the lines `t ↦ tB`, `‖B‖_∞ ≤ 1`,
have holomorphic extensions to a common disc, with the bound `1`. -/
private theorem exists_eventually_hasBoundedHolomorphicExtension_levelUnitCurrent
    [ConnectedSpace G.carrier] :
    ∃ ρ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤, ‖B‖ ≤ 1 →
      ∀ (b : Fin 4 × Site (P.levelSize n m 0)) (X : LieSpace h𝔤), ‖X‖ ≤ 1 →
        HasBoundedHolomorphicExtension (fun t : ℝ ↦ ((inner ℝ X
          ((P.levelUnitCurrent n m (P.chainLandauConfig n m (0 + t • B)) (n + 1)).ofLp b) : ℝ) : ℂ))
          0 ρ 1 := by
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  obtain ⟨ρ, hρ, hρρ₀, hsmall⟩ := exists_radius_landauLine N hρ₀ hB₆ one_pos
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hline] with P hP n m B hB b X hX
  obtain ⟨A, hA⟩ := hP n m B hB
  have hA' := hA.mono hρρ₀ le_rfl
  refine LieSpace.hasBoundedHolomorphicExtension_inner_proj
    (g := fun τ ↦ (((L : ℝ) ^ (n + 1)) ^ 3 : ℝ) • current 1 h𝔤
      (AverageHolo.moveC oneC (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A τ)) b.1
        ((b.2.cast (P.chainScales n m).size_eq_nn.symm).cast (P.size_eq_N0_levelSeqDom le_rfl)))
    (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ (hA'.norm_smul_current_le hτ (hsmall τ hτ _ (norm_nonneg B) hB).1 _ _).trans
      (hsmall τ hτ _ (norm_nonneg B) hB).2.le) ?_ hX
  · have h := analyticAt_current (1 : ℂ) h𝔤 (U := fun τ ↦ AverageHolo.moveC oneC
        (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A τ)) (p₀ := τ) fun μ x ↦
        AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const)
          ((hA'.analyticOnNhd τ hτ).fun_const_smul (c := _)) μ x
    exact ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h b.1) _).fun_const_smul
      (c := (((L : ℝ) ^ (n + 1)) ^ 3 : ℝ))).differentiableAt.differentiableWithinAt
  · filter_upwards [hA.eventually_chainLandauConfig_eq] with t ht
    rw [zero_add, ht]
    exact P.ofLp_levelUnitCurrent_cast _ _ _ b

/-- **The current of the background is bounded to first order**, `‖J^{[1]}[B]‖_∞ ≤ C ‖B‖_∞`
(Supplement `S-lem:top-taylor`(i)): the current `J(U_{n+1}(B))` in the units of the top level, with
a constant which depends on `L` and `G` only. -/
theorem exists_eventually_norm_fderiv_levelUnitCurrent_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
        (b : Fin 4 × Site (P.levelSize n m 0)),
        ‖(fderiv ℝ (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤 ↦
          P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B).ofLp b‖ ≤ C * ‖B‖ := by
  obtain ⟨ρ, hρ, h⟩ := exists_eventually_hasBoundedHolomorphicExtension_levelUnitCurrent
    (G := G) (L := L)
  refine ⟨1 / ρ, by positivity, ?_⟩
  filter_upwards [h] with P hP n m B b
  have h := norm_fderiv_apply_le_of_forall_inner (x := 0)
    (f := fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤 ↦
      P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) hρ (hP n m)
  exact h B b

/-- **The current of the background is bounded to second order**,
`‖J^{[2]}[B, B']‖_∞ ≤ C ‖B‖_∞ ‖B'‖_∞` (Supplement `S-lem:top-taylor`(i);
`exists_eventually_norm_fderiv_levelUnitCurrent_le`). -/
theorem exists_eventually_norm_fderiv_fderiv_levelUnitCurrent_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (B B' : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
        (b : Fin 4 × Site (P.levelSize n m 0)),
        ‖(fderiv ℝ (fderiv ℝ
          fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤 ↦
            P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0 B B').ofLp b‖ ≤
          C * ‖B‖ * ‖B'‖ := by
  obtain ⟨ρ, hρ, h⟩ := exists_eventually_hasBoundedHolomorphicExtension_levelUnitCurrent
    (G := G) (L := L)
  refine ⟨4 * 1 / ρ ^ 2, by positivity, ?_⟩
  filter_upwards [h] with P hP n m B B' b
  have h := norm_fderiv_fderiv_apply_le_of_forall_inner (x := 0)
    (f := fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤 ↦
      P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))
    (analyticAt_levelUnitCurrent (P.analyticAt_chainLandauConfig n m)).contDiffAt hρ (hP n m)
  exact h B B' b

end ZeroCouplingSetting

end CoreLean.WilsonLoop
