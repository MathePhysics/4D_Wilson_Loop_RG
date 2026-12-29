module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.MinimalBackgroundBase
public import CoreLean.WilsonLoop.Core.RegularFieldsMove
public import CoreLean.WilsonLoop.Core.ZeroCoupling
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The bases of upstream's background field for two sets of numbers, and the moved minimiser

These are the steps of the proof of `MinimiserConstants.exists_backgroundField_isMinimal`
(`Core/TorusMovedBackground.lean`, Core `thm:background-field`) from upstream's
`CoreLean.RetainedVariational.exists_backgroundField`.

Upstream's `CoreLean.RetainedVariational.exists_backgroundField` (`Core/BackgroundField.lean`,
Core `thm:background-field`) moves the minimal configuration of regular data at a base
(`RetainedVariational.IsBackgroundBase`): data with values in `G`, regular with a constant
`ε ≥ 0`, and a configuration in `𝔘(B₃ε)` which is minimal in `𝔘(a^v_0) ∩ 𝔙(V)` and critical.
On the torus our problem is upstream's (`Core/TorusProblemBridge.lean`), and a minimal
configuration of our problem on the torus, at numbers at which `thm:minimiser` holds
(`MinimalOrbit`), makes its data a base (`MinimalOrbit.isBackgroundBase`,
`Core/MinimalBackgroundBase.lean`).  This file compares the bases of two sets of numbers, reads
upstream's moved minimiser as ours, and bounds the rows of a move.

## Main statements

* `CoreLean.RetainedVariational.MinimalField.mono_class`,
  `CoreLean.RetainedVariational.IsBackgroundBase.mono_class`: the minimal configurations of
  two classes `𝔘(a^v_0)`, `𝔘(a'_0)` which contain each other's minimisers agree; so a base for our
  numbers is one for upstream's.
* `CoreLean.WilsonLoop.MinimalOrbit.isMinimal_of_minimalField`,
  `CoreLean.WilsonLoop.MinimalOrbit.isBackgroundBase_of_isBackgroundBase`: upstream's minimal
  configuration for its numbers is ours, and ours is a base for upstream's numbers.
* `CoreLean.WilsonLoop.GField.cast_toConfig_gauge_move`,
  `CoreLean.WilsonLoop.GField.cast_toConfig_gauge_spacing_move`,
  `CoreLean.WilsonLoop.MinimalOrbit.isMinimal_gauge_move_of_minimalField`: our moved configuration
  `(e^{iA}U)^w` is upstream's `(AverageHolo.moveC U A)^w`, and minimal in our class when it is in
  upstream's.
* `CoreLean.WilsonLoop.DomainSeq.norm_lieRows_le`, `DomainSeq.norm_formRows_le`: the rows of a
  move (`DomainSeq.lieRows`, whose moved data are upstream's by `DomainSeq.toLayer_expMul`; and
  `DomainSeq.formRows` of a form) are bounded by the move.

## Implementation notes

The file has no definitions: the moved data and their rows are `Data.expMul` and
`DomainSeq.lieRows` (`Core/BackgroundFieldAnalytic.lean`).  The side conditions are the smallness
`B₃ε ≤ a'_0`, `B'_3ε ≤ a^v_0` comparing the two classes, `a^v_0 ≤ c₂` and `ε ≤ α_M` under which our
torus problem is upstream's, and `2L ≤ RL^e`.

## References

* Core `thm:minimiser`(i), (ii), `thm:background-field`, `def:regular-data`, `def:minimal`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Lattices SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

/-! ### The rows of a move -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The rows of a move bounded by `ρ ≥ 0` are bounded by `ρ`**: the rows `DomainSeq.lieRows` of
a function `B` on the bonds of the lattices `T^{(j)}` with `‖B‖_∞ ≤ ρ`. -/
theorem DomainSeq.norm_lieRows_le (D : DomainSeq S e he R)
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ ρ) : ‖D.lieRows hG B‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg hρ).2 fun _ ↦ hB _ _

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The rows of a form with values in `𝔤` are bounded by its supremum norm** (`formRows`). -/
theorem DomainSeq.norm_formRows_le (D : DomainSeq S e he R) (j : ℕ) {B : Form1 N (S.cellNum j)}
    (hB : ∀ μ x, B μ x ∈ G.lie) : ‖D.formRows hG j B‖ ≤ ‖B‖ := by
  rw [formRows_apply, layerRows_apply]
  refine D.norm_lieRows_le (norm_nonneg _) fun i b ↦ ?_
  rcases eq_or_ne i j with rfl | hi
  · rw [Pi.single_eq_same, projForm_apply, LieSpace.proj_eq_mk (hB b.1 b.2), LieSpace.val_mk]
    exact (norm_le_pi_norm (B b.1) b.2).trans (norm_le_pi_norm B b.1)
  · rw [Pi.single_eq_of_ne hi]
    simp

/-! ### Changing the numbers of a base -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A minimal configuration for one class is minimal for another** (Core, `def:minimal`): if `U`
is minimal in `𝔘(α) ∩ 𝔙(V)`, a configuration `U'` is minimal in `𝔘(α') ∩ 𝔙(V)`, `U` lies in
`𝔘(α')` and `U'` in `𝔘(α)`, then `U` is minimal in `𝔘(α') ∩ 𝔙(V)`: each class contains the
minimiser of the other, so the two least actions agree.  This compares the minimal configurations
of our numbers `a^v_0` with those of upstream's existence of the minimiser. -/
theorem _root_.CoreLean.RetainedVariational.MinimalField.mono_class {T : SeqDom} {α α' : ℝ}
    {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U U' : Config N (SequenceAverages.N0 T)}
    (hU : RetainedVariational.MinimalField T hG α V U)
    (hU' : RetainedVariational.MinimalField T hG α' V U')
    (hUα' : RetainedGauge.RegularField T hG U α') (hU'α : RetainedGauge.RegularField T hG U' α) :
    RetainedVariational.MinimalField T hG α' V U :=
  ⟨hU.1, hUα', fun W hW hWr ↦ (hU.2.2 U' hU'.1 hU'α).trans (hU'.2.2 W hW hWr)⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A base for other numbers** (Core, `thm:minimiser`(i) at two sets of numbers): a base
`(V, U)` with the numbers `a^v_0`, `B₃` and the constant `ε` is a base with the numbers `a'_0`,
`B'_3` and a constant `ε' ≥ ε`, if `U ∈ 𝔘(B'_3ε')` and `U ∈ 𝔘(a'_0)`, and if `V` has a
configuration `U'` minimal in `𝔘(a'_0) ∩ 𝔙(V)` which lies in `𝔘(a^v_0)`
(`RetainedVariational.MinimalField.mono_class`). -/
theorem _root_.CoreLean.RetainedVariational.IsBackgroundBase.mono_class {T : SeqDom}
    {a₀ a₀' B₃' ε ε' : ℝ} {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U U' : Config N (SequenceAverages.N0 T)}
    (h : RetainedVariational.IsBackgroundBase T hG a₀ B₃ ε V U) (hε : ε ≤ ε')
    (hreg : RetainedGauge.RegularField T hG U (B₃' * ε'))
    (hUa : RetainedGauge.RegularField T hG U a₀')
    (hU' : RetainedVariational.MinimalField T hG a₀' V U')
    (hU'a : RetainedGauge.RegularField T hG U' a₀) :
    RetainedVariational.IsBackgroundBase T hG a₀' B₃' ε' V U :=
  ⟨h.nonneg.trans hε, h.regularData.mono hε, h.mem_carrier, hreg,
    h.minimalField.mono_class hU' hUa hU'a, h.criticalField⟩

/-! ### Our minimal configurations from upstream's -/

/-- **An upstream minimal configuration for another class is ours** (Core, `def:minimal`,
`thm:minimiser`(i)): at numbers at which `thm:minimiser` holds on the torus, for data `V` regular
with a constant `0 ≤ ε ≤ a^v_1` and `B₃ε ≤ a'_0`, a gauge field `X` whose configuration is
upstream's minimal configuration of `V` in the class `𝔘(a'_0)` and which lies in `𝔘(a^v_0)` is
minimal in our `𝔘(a^v_0) ∩ 𝔙(V)`: the minimiser of `thm:minimiser`(i) lies in `𝔘(a'_0)`
(`RetainedVariational.MinimalField.mono_class`). -/
theorem MinimalOrbit.isMinimal_of_minimalField (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hV : IsRegularData hr D Finset.univ V ε) {a₀' : ℝ} (hBa : B₃ * ε ≤ a₀')
    {X : GField G S.size}
    (hX : RetainedVariational.MinimalField D.toSeqDom hG a₀' (V.toLayer D)
      (X.toConfig.cast D.size_eq_N0))
    (hXa : RetainedGauge.RegularField D.toSeqDom hG (X.toConfig.cast D.size_eq_N0) a₀v) :
    IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ X) := by
  obtain ⟨U, hU, hmin⟩ := H.minimiserExists V ε hε hεa hV
  rw [← restrict_extend 1 U] at hU hmin
  refine (isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ X).2 (hX.mono_class
    ((isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ _).1 hmin) hXa
    ((restrict_univ_mem_regularFields_iff hG ((mul_nonneg hB₃ hε).trans hBa) _).1
      (regularFields_mono hBa hU)))

/-- **Our minimal configuration is a base for upstream's numbers** (Core, `thm:minimiser`(i) at
two sets of numbers, `thm:background-field`): at numbers `a^v_0`, `a^v_1`, `B₃` at which
`thm:minimiser` holds on the torus, if the data `V` (regular with `0 ≤ ε ≤ a^v_1`, `ε ≤ α_M`) have
upstream's base `U'` with the numbers `a'_0`, `B'_3`, and `B₃ε ≤ a'_0`, `B'_3ε ≤ a^v_0`, then our
minimal configuration `U` of `V` is a base with the numbers `a'_0`, `B'_3`.  `U'` is minimal in our
class (`MinimalOrbit.isMinimal_of_minimalField`), so `U` is a gauge transform of it (the orbit
(i′)) and lies in `𝔘(B'_3ε)`; and `U` is minimal in `𝔘(a'_0)`
(`RetainedVariational.IsBackgroundBase.mono_class`). -/
theorem MinimalOrbit.isBackgroundBase_of_isBackgroundBase (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hεa : ε ≤ a₁v)
    (hεM : ε ≤ avgDomainConst N r S.L) (hV : IsRegularData hr D Finset.univ V ε)
    {U : GField G S.size} (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U))
    {a₀' B₃' : ℝ} {U' : Config N (SequenceAverages.N0 D.toSeqDom)}
    (h' : RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀' B₃' ε (V.toLayer D) U')
    (hBa : B₃ * ε ≤ a₀') (hBa' : B₃' * ε ≤ a₀v) (hB₃' : 0 ≤ B₃') :
    RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀' B₃' ε (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) := by
  have hε := h'.nonneg
  have base := H.isBackgroundBase hRM hB₃ ha₀ hc₀ hε hεa hεM hV hU
  -- upstream's base as a gauge field
  set X := GField.ofConfig (G := G) (U'.cast D.size_eq_N0.symm)
    ((LatticeKappa.isGField_cast _).2 h'.minimalField.1.1)
  have hXc : X.toConfig.cast D.size_eq_N0 = U' := by
    rw [GField.toConfig_ofConfig, Config.cast_cast, Config.cast_rfl]
  have hU'a := RetainedVariational.retained_regularField_mono hG _ _ hBa' h'.regularField
  have hXmin := H.isMinimal_of_minimalField hRM hB₃ ha₀ hc₀ hε hεa hV hBa
    (hXc ▸ h'.minimalField) (hXc ▸ hU'a)
  -- `U` is a gauge transform of it, so it lies in `𝔘(B'_3ε)`
  obtain ⟨g, hg⟩ := H.isMinimal_orbit V ε hε hεa hV _ _ hXmin hU
  have hXreg : restrict Finset.univ X ∈ regularFields D Finset.univ hG (B₃' * ε) :=
    (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃' hε) X).2 (hXc ▸ h'.regularField)
  have hUreg : restrict Finset.univ U ∈ regularFields D Finset.univ hG (B₃' * ε) := by
    rw [← hg]
    exact gauge_mem_regularFields hXreg _
  exact base.mono_class le_rfl
    ((restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃' hε) U).1 hUreg)
    (RetainedVariational.retained_regularField_mono hG _ _ hBa base.regularField) h'.minimalField
    hU'a

/-! ### The moved configuration as upstream's -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- The transport of a multiple of a `1`-form is the multiple of its transport. -/
@[simp]
theorem _root_.CoreLean.Form1.cast_smul {n n' : ℕ} (h : n = n') (c : ℂ) (A : Form1 N n) :
    Form1.cast h (c • A) = c • Form1.cast h A :=
  map_smul (Form1.castₗ h) c A

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The moved configuration `(e^{iA}U)^w` is upstream's** (`eq:moved-minimiser`): the
configuration of the gauge field `(e^{iA}U)^w`, transported to another lattice of the same size, is
upstream's complex move `AverageHolo.moveC` of the transported configuration by the transported
form, gauge transformed by the transported `w`.  With `DomainSeq.toLayer_expMul`,
`MinimalOrbit.isBackgroundBase_of_isBackgroundBase` and `MinimalOrbit.isMinimal_of_minimalField` it
reads upstream's moved minimiser as ours (`MinimalOrbit.isMinimal_gauge_move_of_minimalField`). -/
theorem GField.cast_toConfig_gauge_move {n n' : ℕ} (h : n = n') (U : GField G n) (A : Form1 N n)
    (hA : ∀ μ x, A μ x ∈ G.lie) (w : Site n → G.carrier) :
    ((U.move A hA).gauge w).toConfig.cast h =
      (AverageHolo.moveC (U.toConfig.cast h) (Form1.cast h A)).gauge
        fun y ↦ (w (y.cast h.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  subst h
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The moved configuration `(e^{ia₀𝓗}U)^w` is upstream's**, for a form `𝓗` with values in `𝔤`,
the fine spacing `a₀`, and a transformation `w` of upstream's fine sites with values in `G`
(`GField.cast_toConfig_gauge_move` with `DomainSeq.a0_toSeqDom`). -/
theorem GField.cast_toConfig_gauge_spacing_move (D : DomainSeq S e he R) (U : GField G S.size)
    {Hf : Form1 N S.size} (hHf : ∀ μ x, Hf μ x ∈ G.lie)
    {w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) :
    (U.spacingMove hHf fun y ↦ ⟨w (y.cast D.size_eq_N0), hw _⟩).toConfig.cast D.size_eq_N0 =
        (AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
          (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w := by
  rw [GField.spacingMove, GField.cast_toConfig_gauge_move, Form1.cast_smul, PairConcrete.aC,
    D.a0_toSeqDom]
  congr 1
  funext y
  simp only [Site.cast_cast_symm]

/-- **Upstream's moved minimiser is ours** (Core, `eq:moved-minimiser`, `def:minimal`): at
numbers at which `thm:minimiser` holds on the torus, for data `V` regular with `0 ≤ ε ≤ a^v_1` and
`B₃ε ≤ a'_0`, if upstream's configuration `(e^{ia₀𝓗}U)^w` (`AverageHolo.moveC`, for a form `𝓗`
with values in `𝔤` and `w` with values in `G`) is minimal in upstream's class `𝔘(a'_0) ∩ 𝔙(V)`
and lies in `𝔘(a^v_0)`, then the gauge field `(e^{ia₀𝓗}U)^w` is minimal in our
`𝔘(a^v_0) ∩ 𝔙(V)` (`GField.cast_toConfig_gauge_spacing_move`,
`MinimalOrbit.isMinimal_of_minimalField`). -/
theorem MinimalOrbit.isMinimal_gauge_move_of_minimalField (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hV : IsRegularData hr D Finset.univ V ε) {a₀' : ℝ} (hBa : B₃ * ε ≤ a₀')
    (U : GField G S.size) {Hf : Form1 N S.size} (hHf : ∀ μ x, Hf μ x ∈ G.lie)
    (w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hw : ∀ x, w x ∈ G.carrier)
    (hmin : RetainedVariational.MinimalField D.toSeqDom hG a₀' (V.toLayer D)
      ((AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
        (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w))
    (hreg : RetainedGauge.RegularField D.toSeqDom hG
      ((AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
        (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w) a₀v) :
    IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ
      (U.spacingMove hHf fun y ↦ ⟨w (y.cast D.size_eq_N0), hw _⟩)) := by
  have e := GField.cast_toConfig_gauge_spacing_move D U hHf hw
  exact H.isMinimal_of_minimalField hRM hB₃ ha₀ hc₀ hε hεa hV hBa (e ▸ hmin) (e ▸ hreg)

end CoreLean.WilsonLoop
