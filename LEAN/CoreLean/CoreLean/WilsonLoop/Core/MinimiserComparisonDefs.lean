module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.CriticalFields
public import CoreLean.WilsonLoop.Core.FittingSequences
public import CoreLean.WilsonLoop.Core.LandauMoveFamily
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# The comparison of two minimisers: the statement — `prop:comparison`, `lem:two-moves-comparison`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:comparison`) takes two sequences of
domains `Ω'_j ⊆ Ω_j`, the second with a support `W`, the first with a support `W₁ ⊇ W` or none,
and a field `U` on `W₁` which is critical for the first sequence and lies in `𝔘_{W₁}(a^v_0)`.  Let
`V'₀` be the averages of `U` on the layers of the second sequence, regular on `W`.  Then

* (i) `U|_W` is a minimal configuration of the second sequence for `V'₀`;
* (ii) for a small row `B` with values in `𝔤^c`, the configuration of the second sequence for the
  moved data `e^{iB}V'₀` is `(e^{ia₀𝓗'(B)}U)^{w(B)}`, with a form `𝓗'(B)` of the size
  `2B₆ Σ_{c'} e^{-δ₂d'(y, c'_-)}‖B(c')‖` at the sites of the block of `y` (`eq:comparison`);
* (iii) for real `B` it is the minimal configuration for `e^{iB}V'₀` in the axial gauge of `U`;

and `lem:two-moves-comparison` compares the configurations of (ii) at two rows.

This file states the proposition: its numbers, the properties of the pair `(𝓗', w)` without its
construction, its hypotheses and its conclusions, and the proposition at a block size and a width.
The proof, from upstream's theorem, is in `Core/MinimiserComparison.lean`.  The statement is kept
apart from the proof so that `thm:minimiser` (`Core/Minimiser.lean`), whose numbers are bounded
below by those at which the proposition holds (`Core/MinimiserFloors.lean`), does not import the
proof.

## Main definitions

* `CoreLean.WilsonLoop.ComparisonConstants`: the numbers of the proposition and of
  `lem:two-moves-comparison`.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w`: the pair `(φ, w)` has
  the properties of `(𝓗', w)` at the numbers `Q` on the polydisc `‖B‖_∞ ≤ ρ`, on the support `W`.
* `CoreLean.WilsonLoop.IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε`: the hypotheses of the
  proposition on the two sequences, their supports, the critical field and its averages.
* `CoreLean.WilsonLoop.IsRestrictionComparison hG hr D W V Q ε`: the conclusions of the proposition
  for the restriction to `W` of the field `V`.
* `CoreLean.WilsonLoop.ComparisonConstants.Compares` (`Q.Compares hG hr D' W`): the conclusions
  in every setting of the proposition with the second sequence `D'` and the set `W`.
* `CoreLean.WilsonLoop.HasRestrictionComparison hG hr L m₁ R₂`: the proposition holds at the block
  size `M₁ = L^{m₁}` and the width `R₂`.

## Main statements

* `CoreLean.WilsonLoop.IsComparisonSetting.of_constants`, `….reblock`: the setting at other
  numbers with the same `a₀` and a larger `ε_max`, and for the reblocked second sequence.
* `CoreLean.WilsonLoop.HasRestrictionComparison.mono`: the proposition at larger numbers.
* `CoreLean.WilsonLoop.HasRestrictionComparison.of_not_odd`: the proposition for an even `L`, for
  which there are no sequences.

## Implementation notes

* **The radius.**  The Core states (ii) for `‖B‖_∞ ≤ C_dε₁`.  Here the radius `ρ` is a positive
  number which depends on `L` and `G` only, so that this holds for every `C_d` and
  `ε₁ ≤ ρ / C_d`.
* **The class.**  The Core takes `U ∈ 𝔘_{W₁}(a^v_0)` with the number `a^v_0` of `thm:minimiser`.
  Here the class is `𝔘_{W₁}(a₀)` with a number `a₀` of the proposition itself
  (`ComparisonConstants.a₀`); its use in `lem:localised-background` needs
  `U_{n+1} ∈ 𝔘_W(B₃ε')` only, which is in the class for `B₃ε' ≤ a₀`.
* **The constant `B₆`.**  Upstream has `B₆ + 48e^{4δ₂}` in the place of the Core's `B₆`: the second
  term is the contribution of the diagonal band of the form (Core, the last remark of
  `prop:comparison`).  Here `B₆` is an existentially quantified number, which includes that term.
* **The rows of the sum.**  The sums run over all bonds of the layers; the bonds with `B(c') = 0`
  do not contribute, so this is the Core's sum over `S`.
* **The block size.**  The Core reads a sequence with the block size `M ≥ M₁` as one with the block
  size `M₁` (the first remark after `thm:minimiser`).  Accordingly the proposition is stated for
  the block size `M₁ = L^{m₁}` and passed to every sequence which fits the block
  (`DomainSeq.FitsBlock`) by `DomainSeq.reblock`: the separation becomes `R L^{e - m₁}` and
  `R M = R L^{e - m₁} M₁` does not change (`IsRestrictionComparison.of_reblock`).
* **The orbit.**  `IsSupportedComparisonOn.minimalOrbit` is `thm:minimiser`(ii) on the support for
  the moved data (`thm:support`): the minimal configuration of (iii) is unique up to a gauge
  transformation which fixes the determining set, hence unique in the axial gauge.
* **The common part with the background field.**  The properties of `(𝓗', w)` which do not mention
  the support are those of a family of moves in the Landau gauge (`IsLandauMoveFamilyOn`), the
  common part of `lem:support-moved-minimiser` and `thm:background-field`.  The Landau gauge of
  `𝓗'(B)` is that of a wide domain `Ω`, the inner domain of upstream's construction.

## References

* Core, `prop:comparison`, `lem:two-moves-comparison`, `thm:minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet RelativeAverage SFBounds SmallFieldBlocks WalkFamilies
  RetainedAdmissiblePair

/-! ### The numbers of the proposition -/

/-- **The numbers of `prop:comparison`** and `lem:two-moves-comparison` (Core): the cutoff `a₀` of
the class of the critical field, the threshold `ε_max` of the regularity of its averages, the number
`B₃` of `thm:minimiser`(i), the radius `ρ` of the rows `B`, the constant `ε'` of the regularity of
the moved data `e^{iB}V'₀`, the numbers `B₆`, `δ₂` of `eq:comparison` and `C_tm` of
`lem:two-moves-comparison`, and the threshold `ϱ` of `R'M'`. -/
structure WilsonLoop.ComparisonConstants where
  /-- The cutoff `a₀` of the class `𝔘_{W₁}(a₀)` of the critical field. -/
  a₀ : ℝ
  /-- The threshold of the regularity of the averages of the critical field. -/
  εMax : ℝ
  /-- The number `B₃` of `thm:minimiser`(i). -/
  B₃ : ℝ
  /-- The radius of the rows `B` of (ii), (iii). -/
  ρ : ℝ
  /-- The constant of the regularity of the moved data, for real `B` with `‖B‖_∞ ≤ ρ`. -/
  ε' : ℝ
  /-- The number `B₆` of `eq:comparison`. -/
  B₆ : ℝ
  /-- The rate `δ₂` of `eq:comparison`. -/
  δ₂ : ℝ
  /-- The number `C_tm` of `lem:two-moves-comparison`. -/
  Ctm : ℝ
  /-- The threshold of `R'M'`. -/
  ϱ : ℝ
  a₀_pos : 0 < a₀
  εMax_pos : 0 < εMax
  one_le_B₃ : 1 ≤ B₃
  ρ_pos : 0 < ρ
  ε'_nonneg : 0 ≤ ε'
  B₆_nonneg : 0 ≤ B₆
  δ₂_pos : 0 < δ₂
  Ctm_pos : 0 < Ctm

/-- `B₃ ≥ 0`. -/
theorem WilsonLoop.ComparisonConstants.B₃_nonneg (Q : WilsonLoop.ComparisonConstants) :
    0 ≤ Q.B₃ :=
  zero_le_one.trans Q.one_le_B₃

/-- The numbers `a₀ = ε_max = B₃ = ρ = δ₂ = C_tm = 1` and `ε' = B₆ = ϱ = 0`. -/
instance : Inhabited WilsonLoop.ComparisonConstants :=
  ⟨{ a₀ := 1, εMax := 1, B₃ := 1, ρ := 1, ε' := 0, B₆ := 0, δ₂ := 1, Ctm := 1, ϱ := 0,
     a₀_pos := one_pos, εMax_pos := one_pos, one_le_B₃ := le_rfl, ρ_pos := one_pos,
     ε'_nonneg := le_rfl, B₆_nonneg := le_rfl, δ₂_pos := one_pos, Ctm_pos := one_pos }⟩

open WilsonLoop (ComparisonConstants)

/-! ### The pair `(𝓗', w)` on a sequence of the torus -/

namespace RetainedVariational

/-- **The moved configurations of a support, compared with the base** (Core, `prop:comparison`(ii),
(iii), `eq:comparison`, `lem:support-moved-minimiser`, `lem:two-moves-comparison`), at the numbers
`Q`: a family `φ(B)` of forms (the Core's `𝓗'(B)`) and a family `w(B)` of complex gauge
transformations of the rows `B` on the bonds of the layers of `S`, which is a family of moves of
`U₀` in the Landau gauge on a wide domain `Ω` (`IsLandauMoveFamilyOn`) such that, with
`U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}`,

* on the complex polydisc `‖B‖_∞ ≤ ρ` (`rowPolydiscC`): `φ(B)` has its values in `𝔤^c`, `U(B)` has
  the data `e^{iB}V₀` on the bonds of the layers in the support `W`, `φ(B)` satisfies
  `eq:comparison`, the differences `φ(B₂) - φ(B₁)` satisfy `eq:two-moves-comparison`, and `U(B₂)` is
  a small move of `U(B₁)` (`lem:two-moves-comparison`);
* on the real polydisc (`rowPolydisc`): `φ(B)` has its values in `𝔤`, the data `e^{iB}V₀` are
  regular on `W` with the constant `ε'`, `U(B)` is on `W` a minimal configuration for them in the
  class `𝔘_W(a₀)`, and the critical configurations of that class are its orbit and lie in
  `𝔘_W(B₃ε')`.

`IsBackgroundFieldOn` is the case without a support. -/
structure IsSupportedComparisonOn (S : SeqDom) (hG : G.LieInput)
    (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT))) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (Q : ComparisonConstants)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
    (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN) : Prop
    extends IsLandauMoveFamilyOn S hG Ω U₀ Q.ρ φ w where
  /-- The domain of the Landau gauge is wide. -/
  isWide : S.IsWide Ω
  /-- `𝓗'(B)` takes its values in `𝔤^c`. -/
  mem_lieC : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ μ x, φ B μ x ∈ G.lieC
  /-- `U(B)` has the moved data at the bonds of the layers in the support. -/
  layerData_eq : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ c ∈ retainedLayerBonds S (S.ef '' W),
    layerData S ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)) c =
      retainedBackgroundMovedData V₀ B c
  /-- The bound `eq:comparison` (ii). -/
  size_le : ∀ B ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ x,
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ φ B i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ (φ B) i x‖ +
        (sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Ds2 (aC S) U₀ (D1 (aC S) U₀ (φ B)) i x‖ +
          sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Lap (aC S) U₀ (φ B i) x‖) ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ B (blockPoint x)
  /-- The bound `eq:two-moves-comparison` of the difference of two forms. -/
  sub_size_le : ∀ B₁ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ B₂ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ x,
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ (φ B₂ - φ B₁) i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 *
          ‖fun i ↦ retainedBackgroundGradient U₀ (φ B₂ - φ B₁) i x‖ ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ (B₂ - B₁) (blockPoint x)
  /-- The second differences of the difference of two forms, with the same bound. -/
  sub_second_le : ∀ B₁ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ B₂ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ x,
    sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Ds2 (aC S) U₀ (D1 (aC S) U₀ (φ B₂ - φ B₁)) i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖fun i ↦ Lap (aC S) U₀ ((φ B₂ - φ B₁) i) x‖ ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ (B₂ - B₁) (blockPoint x)
  /-- `U(B₂)` is `(e^{ia₀A}U(B₁))^w`, `w = w_{B₂}w_{B₁}⁻¹`, with a small form `A` and `w` near `id`
  (`lem:two-moves-comparison`). -/
  exists_relative_move : ∀ B₁ ∈ rowPolydiscC G (LBond S) Q.ρ, ∀ B₂ ∈ rowPolydiscC G (LBond S) Q.ρ,
    ∃ A : Form1 N (SequenceAverages.N0 S),
      (AverageHolo.moveC U₀ (aC S • φ B₂)).gauge (w B₂) =
        (AverageHolo.moveC ((AverageHolo.moveC U₀ (aC S • φ B₁)).gauge (w B₁)) (aC S • A)).gauge
          (fun x ↦ w B₂ x * (w B₁ x)⁻¹) ∧
      ∀ x, sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ +
          ‖((w B₂ x * (w B₁ x)⁻¹ : GLN) : Mat) - 1‖ ≤
        Q.Ctm * (2 * Q.B₆ *
          retainedComparisonMoment S Q.δ₂ Finset.univ (B₂ - B₁) (blockPoint x))
  /-- At real `B`, `𝓗'(B)` takes its values in `𝔤`. -/
  mem_lie : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ, ∀ μ x, φ B μ x ∈ G.lie
  /-- At real `B`, `U(B)` is on the support a minimal configuration for the moved data (iii). -/
  minimalField : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ,
    SupportedMinimalField S hG W Q.a₀ (retainedBackgroundMovedData V₀ B)
      (restrictSupport S W ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)))
  /-- At real `B`, the moved data are regular on the support with the constant `ε'`. -/
  regularData : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ,
    SupportedRegularData S W (retainedBackgroundMovedData V₀ B) Q.ε'
  /-- At real `B`, the critical configurations for the moved data in the class `𝔘_W(a₀)` are the
  orbit of a minimal one, which lies in `𝔘_W(B₃ε')` (`thm:minimiser`(i), (ii) on a support,
  `thm:support`). -/
  minimalOrbit : ∀ B ∈ rowPolydisc G (LBond S) Q.ρ, RetainedSupportedMinimalOrbitAt hG S W
    (retainedBackgroundMovedData V₀ B) Q.a₀ (Q.B₃ * Q.ε')

namespace IsSupportedComparisonOn

variable {S : SeqDom} {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
  {Ω : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)} {Q : ComparisonConstants}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The moved configurations are regular** (Core, `prop:comparison`(iii) with
`thm:minimiser`(i)): at real `B`, `U(B)` lies on the support in `𝔘_W(B₃ε')`, for a group with
`G ⊆ G^c`. -/
theorem regularField (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    (hGc : G.carrier ≤ G.complexified) {B : LBond S → Mat}
    (hB : B ∈ rowPolydisc G (LBond S) Q.ρ) :
    SupportedRegularField S hG W
      (restrictSupport S W ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))) (Q.B₃ * Q.ε') := by
  have hmin := h.minimalField B hB
  have horb := h.minimalOrbit B hB
  exact horb.regular_of_critical hGc _ hmin.1 hmin.2.1 (horb.choose_spec.2.2.2 _ hmin)

/-- **The transformations `w_B` are near `id`**: `‖w_B(x) - id‖` is at most `C_tm` times the right
side of `eq:comparison` (`lem:two-moves-comparison` with `B₁ = 0`). -/
theorem norm_gauge_sub_one_le (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) Q.ρ)
    (x : Site (SequenceAverages.N0 S)) :
    ‖(w B x : Mat) - 1‖ ≤
      Q.Ctm * (2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ B (blockPoint x)) := by
  obtain ⟨A, -, hA⟩ := h.exists_relative_move 0 (zero_mem_rowPolydiscC Q.ρ_pos.le) B hB
  have := hA x
  rw [h.gauge_zero, Pi.one_apply, _root_.inv_one, mul_one, sub_zero] at this
  have h2 : 0 ≤ sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ :=
    mul_nonneg (Lattices.sp_pos S.Lpos _).le (norm_nonneg _)
  linarith

/-- **Such a pair of a reblocked sequence is one of the sequence**: no property reads the block
size and the separation of the sequence (`IsLandauMoveFamilyOn.of_retainedBaseReblock`). -/
theorem of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM} {hC : RetainedBaseCells S m}
    (h : IsSupportedComparisonOn (retainedBaseReblock S m hm hC) hG W Ω V₀ U₀ Q φ w) :
    IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w where
  toIsLandauMoveFamilyOn := h.toIsLandauMoveFamilyOn.of_retainedBaseReblock
  isWide := h.isWide
  mem_lieC := h.mem_lieC
  layerData_eq := h.layerData_eq
  size_le := h.size_le
  sub_size_le := h.sub_size_le
  sub_second_le := h.sub_second_le
  exists_relative_move := h.exists_relative_move
  mem_lie := h.mem_lie
  minimalField := h.minimalField
  regularData := h.regularData
  minimalOrbit := h.minimalOrbit

end IsSupportedComparisonOn

end RetainedVariational

/-! ### The proposition for our sequences of domains -/

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

open RetainedVariational Lattices Finset
open BlockFormDirichlet (retainedLayerBonds)

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

variable (hG : G.LieInput)

/-- **The setting of the comparison of two minimisers** (Core, `prop:comparison`), at the numbers
`Q`: two sequences of domains `D` and `D'` with `Ω'_j ⊆ Ω_j` for all `j`, `2L ≤ RM` for the first; a
set `W` for the second (its support) and a set `W₁ ⊇ W` for the first which contains the sites
within the distance `2 a₁` of `Ω₁` (a support of `D`, or the torus); a field `U` on `W₁`, critical
for the first sequence in the class `𝔘_{W₁}(a₀)`, for any data `V₁`; and a number `ε ≤ ε_max`, the
constant of the regularity on `W` of the averages of `U` as data of the second sequence. -/
structure IsComparisonSetting (hr : G.IsLogRadius r) [NeZero R] (D : DomainSeq S e he R)
    (W₁ : Finset (Site S.size)) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} (D' : DomainSeq S e' he' R')
    (W : Finset (Site S.size)) (V₁ : Data G S) (U : SupportField G W₁) (Q : ComparisonConstants)
    (ε : ℝ) : Prop where
  /-- `2L ≤ RM` for the first sequence. -/
  two_mul_L_le : 2 * S.L ≤ R * S.L ^ e
  /-- `Ω'_j ⊆ Ω_j` for all `j`. -/
  Ω_subset : ∀ j, D'.Ω j ⊆ D.Ω j
  /-- The set `W₁` contains the sites within the distance `2 a₁` of `Ω₁`. -/
  hasCollar : D.HasCollar W₁
  /-- `W ⊆ W₁`. -/
  W_subset : W ⊆ W₁
  /-- The field is critical for the first sequence, in the class `𝔘_{W₁}(a₀)`. -/
  isCritical : IsCritical hr D W₁ hG Q.a₀ V₁ U
  /-- The constant of the regularity is nonnegative. -/
  ε_nonneg : 0 ≤ ε
  /-- The constant of the regularity is at most `ε_max`. -/
  ε_le_εMax : ε ≤ Q.εMax
  /-- The averages of the field are regular data on `W` for the second sequence. -/
  isRegularData : IsRegularData hr D' W (Data.averages hr (U.extend 1)) ε

namespace IsComparisonSetting

variable {hG} {hr : G.IsLogRadius r} [NeZero R] {W₁ : Finset (Site S.size)} {e' : ℕ}
  {he' : e' ≤ S.mT} {R' : ℕ} {D' : DomainSeq S e' he' R'} {W : Finset (Site S.size)}
  {V₁ : Data G S} {U : SupportField G W₁} {Q Q' : ComparisonConstants} {ε : ℝ}

omit [NeZero N] in
/-- **The setting reads the numbers `a₀` and `ε_max` only**: it holds at the numbers `Q'` with the
same cutoff `a₀` and a larger threshold `ε_max`. -/
theorem of_constants (h : IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε) (ha₀ : Q'.a₀ = Q.a₀)
    (hε : Q.εMax ≤ Q'.εMax) : IsComparisonSetting hG hr D W₁ D' W V₁ U Q' ε where
  two_mul_L_le := h.two_mul_L_le
  Ω_subset := h.Ω_subset
  hasCollar := h.hasCollar
  W_subset := h.W_subset
  isCritical := ha₀ ▸ h.isCritical
  ε_nonneg := h.ε_nonneg
  ε_le_εMax := h.ε_le_εMax.trans hε
  isRegularData := h.isRegularData

omit [NeZero N] in
/-- **The setting does not read the block size of the second sequence** (the first remark after
`thm:minimiser`): it holds for the reblocked sequence (`DomainSeq.reblock`), which has the same
domains. -/
theorem reblock (h : IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε) {m : ℕ} (hm : m ≤ e') :
    IsComparisonSetting hG hr D W₁ (D'.reblock m hm) W V₁ U Q ε where
  two_mul_L_le := h.two_mul_L_le
  Ω_subset := h.Ω_subset
  hasCollar := h.hasCollar
  W_subset := h.W_subset
  isCritical := h.isCritical
  ε_nonneg := h.ε_nonneg
  ε_le_εMax := h.ε_le_εMax
  isRegularData := h.isRegularData

end IsComparisonSetting

/-- **The conclusions of the comparison of two minimisers** (Core, `prop:comparison`(i)–(iii),
`lem:two-moves-comparison`), at the numbers `Q`, for a sequence `D` with the support `W` and the
restriction to `W` of a field `V`, whose data are the averages `V'₀ = M^j(V)`, regular with the
constant `ε`: the restriction is a minimal configuration for `V'₀` in the class `𝔘_W(a₀)`, it lies
in `𝔘_W(B₃ε)`, and there is a pair `(𝓗', w)` of moves to the configurations of the data
`e^{iB}V'₀`, `‖B‖_∞ ≤ ρ`. -/
structure IsRestrictionComparison (hr : G.IsLogRadius r) [NeZero R] (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (V : GField G S.size) (Q : ComparisonConstants) (ε : ℝ) : Prop where
  /-- The restriction is minimal for its averages (i). -/
  isMinimal : IsMinimal hr D W hG Q.a₀ (Data.averages hr V) (SupportField.restrict W V)
  /-- The restriction lies in `𝔘_W(B₃ε)` (`thm:minimiser`(i) with (i)). -/
  restrict_mem_regularFields : SupportField.restrict W V ∈ regularFields D W hG (Q.B₃ * ε)
  /-- The moved configurations (ii), (iii), with `lem:two-moves-comparison`. -/
  exists_isSupportedComparisonOn :
    ∃ (Ω : Set (Tor (ellT S.L S.mT)))
      (φ : (SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w : (SequenceIndex.LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
        Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      IsSupportedComparisonOn D.toSeqDom hG
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω
        ((Data.averages hr V).toLayer D) (V.toConfig.cast D.size_eq_N0) Q φ w

/-- **The comparison does not read the block size**: the conclusions for a reblocked sequence are
those for the sequence (Core, the first remark after `thm:minimiser`). -/
theorem IsRestrictionComparison.of_reblock {hr : G.IsLogRadius r} [NeZero R] {m : ℕ} {hm : m ≤ e}
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants} {ε : ℝ}
    (h : IsRestrictionComparison hG hr (D.reblock m hm) W V Q ε) :
    IsRestrictionComparison hG hr D W V Q ε := by
  obtain ⟨hmin, hreg, Ω, φ, w, h⟩ := h
  exact ⟨hmin, hreg, Ω, φ, w,
    IsSupportedComparisonOn.of_retainedBaseReblock (S := D.toSeqDom) (hm := hm)
      (hC := WalkLocal.retained_base_cells hm) h⟩

/-- **The conclusions of `prop:comparison` in all its settings** (Core, `prop:comparison`), at the
numbers `Q`, for a sequence `D'` and a set `W`: for every sequence `D`, set `W₁`, data `V₁`, field
`U` on `W₁` and constant `ε` in the setting of the proposition (`IsComparisonSetting`), the field
`U`, continued by `1` off `W₁`, has the conclusions of the proposition on `W`
(`IsRestrictionComparison`). -/
def ComparisonConstants.Compares (Q : ComparisonConstants) (hr : G.IsLogRadius r) {e' : ℕ}
    {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] (D' : DomainSeq S e' he' R')
    (W : Finset (Site S.size)) : Prop :=
  ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄
    ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U : SupportField G W₁⦄ ⦃ε : ℝ⦄,
    IsComparisonSetting hG hr D W₁ D' W V₁ U Q ε →
    IsRestrictionComparison hG hr D' W (U.extend 1) Q ε

/-- **`prop:comparison` holds at the numbers `Q`, the block size `M₁ = L^{m₁}` and the width `R₂`**
(Core, `prop:comparison`, with `lem:two-moves-comparison`): the cutoff `a₀` and the threshold
`ε_max` are small, and on every support `W` for `M₁` and `R₂` of every sequence `D'` which fits
them (`HoldsOnSupportsAt`), with `R'M' ≥ ϱ`, in every setting of the proposition
(`IsComparisonSetting`: a sequence `D` with `Ω'_j ⊆ Ω_j`, a set `W₁ ⊇ W` with the collar `2 a₁`,
and a field `U` on `W₁`, critical for `D` in the class `𝔘_{W₁}(a₀)`, whose averages are regular data
on `W` with a constant `ε ≤ ε_max`), `U|_W` is a minimal configuration of `D'` for these averages,
lies in `𝔘_W(B₃ε)`, and has the moves `(𝓗', w)` to the minimal configurations of the data
`e^{iB}V'₀`, `‖B‖_∞ ≤ ρ` (`IsRestrictionComparison`, `ComparisonConstants.Compares`).

The field `U` is continued by `1` off `W₁`; the blocks read by the averages at the layers of `D'`
lie in `W`, except those of the bonds of the order `0`.  Keeping the numbers lets statements read
them, for instance the rate `Q.δ₂`. -/
structure ComparisonConstants.ComparesAt (Q : ComparisonConstants) (hr : G.IsLogRadius r)
    (L m₁ R₂ : ℕ) : Prop where
  /-- The cutoff `a₀` is at most the radius of the regular averages. -/
  a₀_le : Q.a₀ ≤ regAvgSmallConst G r L
  /-- The threshold `ε_max` is at most the radius of the averages. -/
  εMax_le : Q.εMax ≤ avgDomainConst N r L
  /-- The conclusions on every support. -/
  holdsOnSupportsAt : HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦
    Q.ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → Q.Compares hG hr D' W

/-- **`prop:comparison` holds at the block size `M₁ = L^{m₁}` and the width `R₂`** (Core,
`prop:comparison`, with `lem:two-moves-comparison`): it holds there at some numbers `Q`
(`ComparisonConstants.ComparesAt`).  The property is inherited by larger `m₁`, `R₂`
(`HasRestrictionComparison.mono`), and holds for some (`exists_hasRestrictionComparison`). -/
def HasRestrictionComparison (hr : G.IsLogRadius r) (L m₁ R₂ : ℕ) : Prop :=
  ∃ Q : ComparisonConstants, Q.ComparesAt hG hr L m₁ R₂

variable {hG} in
/-- **`prop:comparison` at larger numbers** (the first remark after `thm:minimiser`;
`HoldsOnSupportsAt.mono`), at the same numbers `Q`. -/
theorem ComparisonConstants.ComparesAt.mono {Q : ComparisonConstants} {hr : G.IsLogRadius r}
    {L m₁ m₁' R₂ R₂' : ℕ} (h : Q.ComparesAt hG hr L m₁ R₂) (hm : m₁ ≤ m₁') (hR : R₂ ≤ R₂') :
    Q.ComparesAt hG hr L m₁' R₂' :=
  ⟨h.a₀_le, h.εMax_le, h.holdsOnSupportsAt.mono (fun _ _ h ↦ h) hm hR⟩

variable {hG} in
/-- **`prop:comparison` for larger numbers** (the first remark after `thm:minimiser`;
`ComparisonConstants.ComparesAt.mono`). -/
theorem HasRestrictionComparison.mono {hr : G.IsLogRadius r} {L m₁ m₁' R₂ R₂' : ℕ}
    (h : HasRestrictionComparison hG hr L m₁ R₂) (hm : m₁ ≤ m₁') (hR : R₂ ≤ R₂') :
    HasRestrictionComparison hG hr L m₁' R₂' :=
  let ⟨Q, hQ⟩ := h
  ⟨Q, hQ.mono hm hR⟩

/-- There are no sequences of domains for an even scale factor (`Scales.odd_L`), so
`prop:comparison` holds for an even `L` at every block size and width. -/
theorem HasRestrictionComparison.of_not_odd (hr : G.IsLogRadius r) {L : ℕ} (hL : 0 < L)
    (hodd : ¬ Odd L) (m₁ R₂ : ℕ) :
    HasRestrictionComparison hG hr L m₁ R₂ := by
  let Q : ComparisonConstants :=
    { (default : ComparisonConstants) with
      a₀ := regAvgSmallConst G r L
      εMax := avgDomainConst N r L
      a₀_pos := regAvgSmallConst_pos G hr.pos hL
      εMax_pos := avgDomainConst_pos hr.pos hL }
  exact ⟨Q, le_rfl, le_rfl, .of_not_odd hodd⟩

end WilsonLoop

end CoreLean
