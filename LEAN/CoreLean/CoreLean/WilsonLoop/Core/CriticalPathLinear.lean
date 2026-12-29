module

public import CoreLean.BlockFormBumpCube
public import CoreLean.RetainedCriticalCurrentTorus
public import CoreLean.SFAnalyticG
public import CoreLean.SFAnalyticTorus
public import CoreLean.WilsonLoop.Core.BlockLineAverage
public import CoreLean.WilsonLoop.Core.CurrentDerivative
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOnto
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.KernelLimit

/-!
# The linearised Euler–Lagrange equation of a path of critical fields through `1`

A field `U` of a sequence of domains is *critical* (upstream's
`CoreLean.RetainedVariational.CriticalField`, Core `def:minimal`(i), `thm:minimiser`(ii)) if its
current `J(U)` is orthogonal to the forms `A` with values in `𝔤` with `Q(U) A = 0`.  Let
`t ↦ U(t) = e^{iX(t)}` be a path of critical fields through `U(0) = 1`, with `X` differentiable at
`0`.  Then `X'(0)` is critical for the linearised problem: `⟨∂X'(0), ∂δ⟩ = 0` for every `δ` with
values in `𝔤` and `Q(1) δ = 0` (`curvaturePairing_eq_zero_of_hasDerivAt_criticalField`).

The proof differentiates the criticality at `t = 0`.  The current is `J(e^{iX}) = D^*D X + O(X²)`
(`hasFDerivAt_current_expMul_oneC`, Core `lem:current-expansion`), and `D^*D` at `1`, paired with
`δ`, is `⟨∂X, ∂δ⟩` (`pairForm1_valForm_dStarD_oneC`).  The kernel of `Q(U(t))` moves continuously
with `t`: `Q(U(t))` is continuous in `t` (upstream's `CoreLean.SFBounds.Qseq_analyticAt_torus`),
maps the forms with values in `𝔤` to `𝔤` (upstream's
`CoreLean.BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes_uniform_active`), and `Q(1)` is
onto (`CoreLean.SequenceAverages.exists_Qseq_one_eq_of_forall_mem_lie`); so the
orthogonality passes to the derivative (`ContinuousLinearMap.ker_le_ker_of_hasDerivAt`).

## Main statements

* `SFBox.cfgX_eq_expMul`: `e^{iX} = e^{ia(a⁻¹X)} 1`.
* `curvaturePairing_formCast`, `Config.cast_toConfig_expField_one`: the transport along an
  equality of sizes.
* `eventually_Qseq_cfgX_mem_lie`: near `0`, `Q(e^{iX})` preserves the forms with values in `𝔤`.
* `curvaturePairing_eq_zero_of_hasDerivAt_criticalField`: the derivative at `0` of a path of
  critical fields `e^{iX(t)}` through `1` is critical for `⟨∂A, ∂A⟩` under the constraint
  `Q(1) A = 0`.

## References

* Core `def:minimal`(i), `thm:minimiser`(ii), `lem:current-expansion`, `sec:variational`.
* Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices RelativeAverage SequenceAverages SequenceIndex PairConcrete
  ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `e^{iX} = e^{ia(a⁻¹X)} 1` for `a ≠ 0`: upstream's `CoreLean.SFBox.cfgX` is the moved
configuration `CoreLean.expMul` of the trivial one. -/
theorem _root_.CoreLean.SFBox.cfgX_eq_expMul {n : ℕ} {a : ℂ} (ha : a ≠ 0) (X : Form1 N n) :
    SFBox.cfgX X = expMul a (a⁻¹ • X) oneC := by
  funext μ x
  simp [SFBox.cfgX, expMul, oneC, smul_smul, ha]

/-- `e^{iX}` is the trivial configuration moved by `X` (`AverageHolo.moveC`). -/
theorem _root_.CoreLean.SFBox.cfgX_eq_moveC_oneC {n : ℕ} (X : Form1 N n) :
    SFBox.cfgX X = AverageHolo.moveC oneC X := by
  funext μ x
  simp [SFBox.cfgX, AverageHolo.moveC, oneC]

/-- `e^{i0} = 1`. -/
@[simp]
theorem _root_.CoreLean.SFBox.cfgX_zero {n : ℕ} : SFBox.cfgX (0 : Form1 N n) = oneC := by
  funext μ x
  simp [SFBox.cfgX, oneC]

/-- **The transport of the forms along `n = n'` preserves the pairing of the curvatures.** -/
theorem curvaturePairing_formCast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (A A' : Fin 4 × Site n → E) :
    curvaturePairing E (formCast E h A) (formCast E h A') = curvaturePairing E A A' := by
  subst h
  rfl

/-- The transport of `e^{iY}` along `n = n'` is `e^{iY'}`, `Y'` the transport of `Y`. -/
theorem Config.cast_toConfig_expField_one {G : GaugeGroup N} (hG : G.LieInput) {n n' : ℕ}
    (h : n = n') (Y : Fin 4 × Site n → LieSpace hG) :
    (expField hG 1 Y).toConfig.cast h = SFBox.cfgX (valForm hG (formCast (LieSpace hG) h Y)) := by
  subst h
  funext μ x
  simp [toConfig_expField, AverageHolo.moveC, SFBox.cfgX, GField.toConfig_one]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The forms with values in `𝔤` on the fine lattice of a sequence `T`. -/
local notation "Fld[" T ", " hG "]" => Fin 4 × Site (SequenceAverages.N0 T) → LieSpace hG

/-- **Near `0` the linearised averages at `e^{iX}` preserve the forms with values in `𝔤`** (Core
`def:operators`(i), `prop:relative-average`(i)): on a sequence of domains with `RM ≥ 4L` and the
fine lattices of all levels of size at least `4h + 4`, for `X` with values in `𝔤` near `0` the
linearised average `Q(e^{iX})` maps the forms with values in `𝔤` to rows with values in `𝔤`.  The
plaquettes of `e^{iX}` tend to `1` with `X` (`SFAnalytic.plaq_cfgX_analyticAt`), and `e^{iX}` has
its values in `G` (upstream's
`CoreLean.BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes_uniform_active`). -/
theorem eventually_Qseq_cfgX_mem_lie (hGc : IsClosed G.mats) {T : SeqDom}
    (hRM : 4 * T.L ≤ T.R * T.L ^ T.mM)
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) :
    ∀ᶠ X in 𝓝 (0 : Fld[T, hG]), ∀ A : Form1 N (SequenceAverages.N0 T), (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (SFBox.cfgX (valForm hG X)) A c ∈
        G.lie := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hι : Tendsto (valForm hG (n := SequenceAverages.N0 T)) (𝓝 0) (𝓝 0) := by
    have h := (LinearMap.continuous_of_finiteDimensional
      (valForm hG (n := SequenceAverages.N0 T))).tendsto 0
    rwa [map_zero] at h
  obtain ⟨d, hd, hreal⟩ := BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes_uniform_active
    G hGc hG T.L T.three_le_L
  have hpos (j : ℕ) : 0 < d * (a0 T / Lattices.sp T.L T.k j) ^ 2 :=
    mul_pos hd (pow_pos (div_pos (a0_pos T) (Lattices.sp_pos T.Lpos j)) 2)
  -- the plaquettes of `e^{iX}` tend to `1`
  have hplaq (j : ℕ) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 T)) : ∀ᶠ X in 𝓝 (0 : Fld[T, hG]),
      hs (((plaq (SFBox.cfgX (valForm hG X)) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        d * (a0 T / Lattices.sp T.L T.k j) ^ 2 := by
    have hc := ((SFAnalytic.plaq_cfgX_analyticAt 0 μ ν x).continuousAt.tendsto.comp hι)
    have h0 : ((plaq (SFBox.cfgX (0 : Form1 N (SequenceAverages.N0 T))) μ ν x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) = 1 := by
      rw [SFBox.cfgX_zero, plaq_oneC]
      rfl
    rw [h0] at hc
    have ht := (hc.sub_const (1 : Mat)).norm
    rw [sub_self, norm_zero] at ht
    filter_upwards [ht.eventually (Iio_mem_nhds (hpos j))] with X hX
    exact (hs_le_opNorm hN _).trans hX.le
  have hall : ∀ᶠ X in 𝓝 (0 : Fld[T, hG]), ∀ j ∈ Finset.range (T.k + 1), ∀ μ ν x,
      hs (((plaq (SFBox.cfgX (valForm hG X)) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        d * (a0 T / Lattices.sp T.L T.k j) ^ 2 :=
    (Filter.eventually_all_finset _).2 fun j _ ↦ eventually_all.2 fun μ ↦
      eventually_all.2 fun ν ↦ eventually_all.2 fun x ↦ hplaq j μ ν x
  filter_upwards [hall] with X hX
  exact hreal T rfl hRM (fun l _ ↦ hn l) _ (fun μ x ↦ LieSpace.expU_mem (hG := hG) (X (μ, x)))
    hd.le le_rfl (fun j hj μ ν x _ ↦ hX j (Finset.mem_range.2 (by omega)) μ ν x)

/-- **The derivative of a path of critical fields through `1` is critical for the linearised
problem** (Core `def:minimal`(i), `thm:minimiser`(ii), `lem:current-expansion`; the linearised
Euler–Lagrange equation of Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i)): on a
sequence of domains with `RM ≥ 4L` and the fine lattices of all levels of size at least
`4h + 4`, let `X` be a path of forms with values in `𝔤`, differentiable at `0` with `X(0) = 0`,
such that `e^{iX(t)}` is critical for `t` near `0`.  Then `⟨∂X'(0), ∂δ⟩ = 0` for every form `δ`
with values in `𝔤` and `Q(1) δ = 0`. -/
theorem curvaturePairing_eq_zero_of_hasDerivAt_criticalField (hGc : IsClosed G.mats)
    {T : SeqDom} (hRM : 4 * T.L ≤ T.R * T.L ^ T.mM)
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    {X : ℝ → Fld[T, hG]} {X' : Fld[T, hG]}
    (hX : HasDerivAt X X' 0) (hX0 : X 0 = 0)
    (hcrit : ∀ᶠ t in 𝓝 0, RetainedVariational.CriticalField T hG (SFBox.cfgX (valForm hG (X t))))
    {δ : Fld[T, hG]}
    (hδ : Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC (valForm hG δ) = 0) :
    curvaturePairing (LieSpace hG) X' δ = 0 := by
  set a := aC T
  have ha : a ≠ 0 := aC_ne T
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set ι : Fld[T, hG] →L[ℝ] Form1 N (SequenceAverages.N0 T) := (valForm hG).toContinuousLinearMap
  set U : ℝ → Config N (SequenceAverages.N0 T) := fun t ↦ SFBox.cfgX (ι (X t)) with hU
  have hU0 : U 0 = oneC := by simp [hU, hX0, ι]
  have hιX : ContinuousAt (fun t ↦ ι (X t)) 0 := ι.continuous.continuousAt.comp hX.continuousAt
  have hιX0 : ι (X 0) = 0 := by rw [hX0, map_zero]
  -- the linearised averages along the path, read in `𝔤`
  set Q : ℝ → Fld[T, hG] →L[ℝ] (LBond T → LieSpace hG) := fun t ↦ LinearMap.toContinuousLinearMap
    ((LinearMap.pi fun c ↦ LieSpace.proj hG ∘ₗ LinearMap.proj c ∘ₗ
      ((Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U t)).restrictScalars ℝ)) ∘ₗ
        valForm hG)
  have hQ_apply (t : ℝ) (A : Fld[T, hG]) (c : LBond T) :
      Q t A c = LieSpace.proj hG (Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U t)
        (valForm hG A) c) := rfl
  -- the pairing with the current along the path
  set Φ : Form1 N (SequenceAverages.N0 T) →L[ℝ] (Fld[T, hG] →L[ℝ] ℂ) :=
    LinearMap.toContinuousLinearMap
    { toFun := fun J ↦ LinearMap.toContinuousLinearMap
        ((((pairForm1 a).flip J).restrictScalars ℝ).comp (valForm hG))
      map_add' := fun J J' ↦ by ext A; simp
      map_smul' := fun c J ↦ by ext A; simp }
  set g : ℝ → Fld[T, hG] →L[ℝ] ℂ := fun t ↦ Φ (current a hG (U t)) with hg
  -- the derivative of the pairing with the current: `J(e^{iX}) = D^*D X + O(X²)`
  have hι' : ∀ v μ x, (a⁻¹ • ι) v μ x ∈ G.lieC := fun v μ x ↦
    (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem a⁻¹
      ((G.mem_lieCSubmodule hG).2 (GaugeGroup.lie_subset_lieC (LieSpace.val_mem _))))
  have hcur : HasDerivAt (fun t ↦ current a hG (U t))
      ((((dStarD a oneC).restrictScalars ℝ).comp (a⁻¹ • ι)) X') 0 := by
    have h : HasFDerivAt (fun v ↦ current a hG (expMul a ((a⁻¹ • ι) v) oneC))
        (((dStarD a oneC).restrictScalars ℝ).comp (a⁻¹ • ι)) (X 0) := by
      rw [hX0]
      exact hasFDerivAt_current_expMul_oneC a hG ha (a⁻¹ • ι) hι'
    convert h.comp_hasDerivAt (0 : ℝ) hX using 1
    funext t
    simp only [hU, Function.comp_apply, SFBox.cfgX_eq_expMul ha, smul_apply]
  have hgd := Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcur
  have hg0 : g 0 = 0 := by simp only [hg, hU0, current_oneC, map_zero]
  -- `Q(U(t))` is continuous in `t`
  have hQc : ContinuousAt Q 0 := by
    have hh₀ : 1 ≤ hS T := by
      have := T.three_le_L
      unfold hS
      omega
    have hRM' : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * T.L ≤ T.R * T.L ^ T.mM)
    have hreg : SFBox.SeqDomBox.RegField (N := N) T 0 0 :=
      ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩
    obtain ⟨cc, hcc, hana⟩ := SFBounds.Qseq_analyticAt_torus (hS T) hh₀ G hGc hN
    refine continuousAt_clm_apply.2 fun A ↦ continuousAt_pi.2 fun c ↦ ?_
    have h := hana T rfl hRM' hn hreg le_rfl (by simpa using hcc.le) (valForm hG A) c
    exact (LieSpace.projL hG).continuous.continuousAt.comp (h.continuousAt.comp_of_eq hιX hιX0)
  -- `Q(1)` is onto
  have hQ0 : Function.Surjective (Q 0) := by
    intro ξ
    obtain ⟨A, hA, hQA⟩ := exists_Qseq_one_eq_of_forall_mem_lie T hG (inN := fun _ ↦ True)
      (log := fun W ↦ LogM (W : Mat)) (by rw [Units.val_one, LogM_one])
      fun c ↦ LieSpace.val_mem (ξ c)
    refine ⟨fun b ↦ LieSpace.mk (A b.1 b.2) (hA b.1 b.2), ?_⟩
    have hval : valForm hG (fun b ↦ LieSpace.mk (A b.1 b.2) (hA b.1 b.2)) = A := by
      funext μ x
      simp [LieSpace.val_mk]
    funext c
    rw [hQ_apply, hU0, hval, show (oneC : Config N (SequenceAverages.N0 T)) = 1 from rfl, hQA,
      LieSpace.proj_val]
  -- `Q(U(t))` maps the forms with values in `𝔤` to `𝔤` for `t` near `0`
  have hLie : ∀ᶠ t in 𝓝 0, ∀ A : Form1 N (SequenceAverages.N0 T), (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U t) A c ∈ G.lie :=
    (hX0 ▸ hX.continuousAt.tendsto).eventually (eventually_Qseq_cfgX_mem_lie hG hGc hRM hn)
  -- the criticality along the path
  have hker : ∀ᶠ t in 𝓝 0,
      LinearMap.ker (Q t : Fld[T, hG] →ₗ[ℝ] (LBond T → LieSpace hG)) ≤
        LinearMap.ker (g t : Fld[T, hG] →ₗ[ℝ] ℂ) := by
    filter_upwards [hcrit, hLie] with t ht hl A hA
    rw [LinearMap.mem_ker] at hA ⊢
    have hz : Qseq T (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U t) (valForm hG A) = 0 := by
      funext c
      have h1 : Q t A c = 0 := congrFun hA c
      rw [hQ_apply, LieSpace.proj_eq_mk (hl (valForm hG A) (fun i x ↦ LieSpace.val_mem _) c)] at h1
      simpa using congrArg LieSpace.val h1
    exact ht (valForm hG A) (fun μ x ↦ LieSpace.val_mem _) hz
  have hδQ : δ ∈ LinearMap.ker (Q 0 : Fld[T, hG] →ₗ[ℝ] (LBond T → LieSpace hG)) := by
    rw [LinearMap.mem_ker]
    funext c
    change Q 0 δ c = 0
    rw [hQ_apply, hU0, hδ]
    simp
  have h := LinearMap.mem_ker.1
    (ContinuousLinearMap.ker_le_ker_of_hasDerivAt hQc hQ0 hgd hg0 hker hδQ)
  change pairForm1 a (valForm hG δ) (dStarD a oneC (a⁻¹ • valForm hG X')) = 0 at h
  rw [map_smul, map_smul, pairForm1_valForm_dStarD_oneC a hG ha, smul_eq_mul] at h
  simpa [ha] using h

end CoreLean.WilsonLoop
