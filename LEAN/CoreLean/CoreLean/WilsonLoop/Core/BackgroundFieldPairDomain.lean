module

public import CoreLean.RetainedBackgroundHolomorphicIdentity
public import CoreLean.RetainedStepFamily
public import CoreLean.UnitLatticeStatements
public import CoreLean.WilsonLoop.Core.BackgroundField

/-!
# The background field in the domain of `thm:unit-lattice`(iii)

Supplement `S-lem:top-taylor`(ii) bounds the operators of a step at the configuration
`U(τ) = e^{ia₀𝓗(τB)}` uniformly on a complex disc of `τ`: by Core `thm:background-field`(ii) the
weighted norms `a_j|𝓗|`, `a_j²|∇𝓗|` and `a_j³|D^*D𝓗|` are at most `B₆|τ|‖B‖_∞`, so that the
pair `(𝓗(τB), 𝐉)` lies in the domain of Core `thm:unit-lattice`(iii), on which the kernels of the
step are holomorphic and bounded.  This file compares the norm of `eq:background-bounds`
(`RetainedVariational.backgroundFieldNorm`) of the sequence with that of the old sequence of a step
(whose spacings are smaller), shows that a bounded Landau family takes its values in `𝔤^c`
(Core `lem:real-points`(ii)), and places its field in upstream's domain `PairDomain` of
`thm:unit-lattice`(iii).

## Main statements

* `CoreLean.RetainedVariational.backgroundFieldNorm_oldSeq_le`: the norm of the old sequence of a
  step is at most that of the sequence.
* `CoreLean.RetainedUnit.mem_pairDomain_of_landauFieldNorm_lt`: a pair whose form has the field
  norm `< a` and whose current is within `a` of `J(U)` in the value norm of the order `-3` lies in
  `PairDomain U a`.
* `CoreLean.RetainedVariational.mem_lieForms_of_analyticOnNhd`,
  `IsBoundedLandauFamilyOn.mem_lieForms`: a family holomorphic on a complex polydisc of the rows and
  with values in `𝔤` at its real rows takes its values in `𝔤^c` on the polydisc (Core
  `lem:real-points`(ii)); so do the bounded Landau families.
* `CoreLean.RetainedVariational.IsBoundedLandauFamilyOn.mem_pairDomain`: for a bounded Landau
  family `φ` at the base `(V₀, U₀)`, the pair `(φ(Y), 𝐉)` lies in the domain of
  `thm:unit-lattice`(iii) about `U₀` of the old sequence of every step, with any `a > B₆‖Y‖`, if
  `𝐉` takes its values in `𝔤^c` and is within `a` of `J(U₀)` in the value norm of the order `-3`.

## References

* Core `thm:background-field`(ii) (`eq:background-bounds`), `thm:unit-lattice`(iii),
  `def:regular-pairs`, `lem:real-points`(ii).
* Supplement `S-lem:top-taylor`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The norm of the old sequence -/

namespace RetainedVariational

omit [NeZero N] in
/-- **The norm of the background field of the old sequence of a step is at most that of the
sequence**: the spacings of the old sequence are at most those of the sequence
(`vectorBlockSpacing_oldSeq_le`), and the three parts of the norm have nonpositive orders. -/
theorem backgroundFieldNorm_oldSeq_le (S : SeqDom) (n : ℕ) (V : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    backgroundFieldNorm (S := RetainedUnit.oldSeq S n) V A ≤ backgroundFieldNorm V A :=
  add_le_add (add_le_add (RetainedUnit.landauFieldNorm_oldSeq_le S n V A)
      (RetainedUnit.landauValueNorm_oldSeq_le S n (by norm_num) _))
    (RetainedUnit.landauValueNorm_oldSeq_le S n (by norm_num) _)

end RetainedVariational

/-! ### The domain of `thm:unit-lattice`(iii) -/

namespace RetainedUnit

open WalkLocal

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **A pair with small Landau norms lies in the domain of `thm:unit-lattice`(iii)** (Core,
`def:regular-pairs`): if the forms of `p = (A', 𝐉)` take their values in `𝔤^c`, the field norm of
`A'` (`sup a(x)|A'(x)|` and `sup a(x)²|∇_U A'(x)|`) is less than `a`, and the value norm of the
order `-3` of `𝐉 - J(U)` (`sup a(x)³|𝐉(x) - J(U)(x)|`) is less than `a`, then
`p ∈ PairDomain U a`. -/
theorem mem_pairDomain_of_landauFieldNorm_lt {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hlie : ∀ μ x, p.1 μ x ∈ G.lieC ∧ p.2 μ x ∈ G.lieC)
    (h₁ : landauFieldNorm U (fun _ ↦ 1) p.1 < a)
    (h₂ : landauValueNorm (S := S) (fun _ ↦ 1) (-3) (p.2 - current (aC S) hG U) < a) :
    p ∈ PairDomain hG S U a := by
  refine ⟨hlie, fun μ x ↦ ⟨(vectorBlockSpacing_mul_norm_le_landauFieldNorm U p.1 μ x).trans_lt h₁,
    ?_, fun ν ↦ (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm U p.1 ν μ x).trans_lt h₁⟩⟩
  have h := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm 3 (p.2 - current (aC S) hG U) μ x
  rw [Nat.cast_ofNat] at h
  exact h.trans_lt h₂

end RetainedUnit

namespace RetainedVariational

open WalkLocal

variable {G : GaugeGroup N}

/-! ### The values in `𝔤^c` -/

/-- **A family holomorphic on a complex polydisc of the rows and with values in `𝔤` at its real
rows takes its values in `𝔤^c` on the polydisc** (Core `lem:real-points`(ii), proved from (i)):
on the open ball, the identity `Q φ = φ`, `Q` the projection onto the forms with values in `𝔤^c`,
holds at the real rows, so on the complex rows (upstream's
`retained_background_extend_real_lie_identity`, the identity theorem (i) for functions holomorphic
at the complex rows only); on its sphere, by continuity, the forms with values in `𝔤^c` being
closed.  Upstream's `RealPoints.real_points_ii` does not apply directly: it asks holomorphy on an
open convex set of all the rows, while `φ` is holomorphic only at the rows with values in `𝔤^c`. -/
theorem mem_lieForms_of_analyticOnNhd (hG : G.LieInput) (hGc : IsClosed G.mats)
    {S : SeqDom} {r : ℝ} {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (han : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r))
    (hreal : ∀ Y ∈ rowPolydisc G (LBond S) r, ∀ μ x, φ Y μ x ∈ G.lie)
    {Y : LBond S → Mat} (hY : Y ∈ rowPolydiscC G (LBond S) r) :
    φ Y ∈ lieForms hG := by
  let Q := LinearMap.toContinuousLinearMap
    (SequenceOperators.piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))))
  -- the open ball, by the identity theorem
  have hball : ∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lieC) → ‖Y‖ < r → φ Y ∈ lieForms hG := by
    intro Y hY hYr
    have hEq := retained_background_extend_real_lie_identity hG hGc
      ((norm_nonneg Y).trans_lt hYr) (fun Y ↦ Q (φ Y)) φ
      (fun Y hY hYr ↦ (Q.analyticAt _).comp_of_eq (han Y ⟨hYr, hY.le⟩) rfl)
      (fun Y hY hYr ↦ han Y ⟨hYr, hY.le⟩)
      (fun Y hY hYr ↦ funext fun μ ↦ funext fun x ↦ by
        change SequenceOperators.piF1 hG Set.univ (φ Y) μ x = φ Y μ x
        rw [SFBounds.piF1_univ_apply S,
          RelativeAverage.piProj_self hG (G.lie_subset_lieC (hreal Y ⟨hYr, hY.le⟩ μ x))]) Y hYr hY
    rw [← hEq]
    exact (mem_lieForms hG).2 (QLieC.piF1_mem hG Set.univ (φ Y))
  obtain ⟨hYc, hYr⟩ := hY
  rcases hYr.lt_or_eq with hlt | heq
  · exact hball Y hYc hlt
  rcases eq_or_ne Y 0 with rfl | hY0
  · exact (mem_lieForms hG).2 fun μ x ↦ G.lie_subset_lieC
      (hreal 0 ⟨fun _ ↦ G.zero_mem_lie, hYr⟩ μ x)
  -- the sphere, by continuity along `t ↦ tY`, `t ↑ 1`
  have hlim : Tendsto (fun t : ℝ ↦ φ ((t : ℂ) • Y)) (𝓝[<] 1) (𝓝 (φ Y)) := by
    have hc : Tendsto (fun t : ℝ ↦ (t : ℂ) • Y) (𝓝[<] 1) (𝓝 Y) := by
      have h : Continuous fun t : ℝ ↦ (t : ℂ) • Y := by fun_prop
      exact (h.tendsto' 1 Y (by simp)).mono_left nhdsWithin_le_nhds
    exact (han Y ⟨hYc, hYr⟩).continuousAt.tendsto.comp hc
  refine (lieForms hG).isClosed_of_finiteDimensional.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  refine hball _ (fun c ↦ (G.lieCSubmodule hG).smul_mem (t : ℂ) (hYc c)) ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, ← heq]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hY0) ht.2

variable {hG : G.LieInput} {S : SeqDom} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)} {r B₆ : ℝ}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- **The forms of a bounded Landau family take their values in `𝔤^c`** on its complex polydisc
(`mem_lieForms_of_analyticOnNhd`): they are holomorphic there and take their values in `𝔤` at the
real rows, where they are Landau critical fields. -/
theorem IsBoundedLandauFamilyOn.mem_lieForms (h : IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ)
    (hGc : IsClosed G.mats) {Y : LBond S → Mat} (hY : Y ∈ rowPolydiscC G (LBond S) r) :
    φ Y ∈ lieForms hG :=
  mem_lieForms_of_analyticOnNhd hG hGc h.analyticOnNhd
    (fun Y hY ↦ (h.landauCriticalField Y hY).mem_lie) hY

/-- **The field of a bounded Landau family lies in the domain of `thm:unit-lattice`(iii)** (Core
`thm:background-field`(ii) and `thm:unit-lattice`(iii); the first step of the proof of Supplement
`S-lem:top-taylor`(ii)): for a bounded Landau family `φ` at the base `(V₀, U₀)` on the polydisc of
the radius `r` with the constant `B₆`, a row `Y` of the complex polydisc, and `a > B₆‖Y‖`, the
pair `(φ(Y), 𝐉)` lies in the domain `PairDomain U₀ a` of the old sequence of every step `n`, for
every current `𝐉` with values in `𝔤^c` and `a(x)³|𝐉(x) - J(U₀)(x)| < a` in the value norm of the
order `-3`, for a closed group `G` (the values of `φ(Y)` lie in `𝔤^c`,
`IsBoundedLandauFamilyOn.mem_lieForms`).  The weights of the domain are the spacings `a_j` of the
old sequence, at most those of the sequence (`backgroundFieldNorm_oldSeq_le`). -/
theorem IsBoundedLandauFamilyOn.mem_pairDomain (hφ : IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ)
    (n : ℕ) {Y : LBond S → Mat} (hY : Y ∈ rowPolydiscC G (LBond S) r) {a : ℝ}
    (ha : B₆ * ‖Y‖ < a) (hGc : IsClosed G.mats) {J : Form1 N (SequenceAverages.N0 S)}
    (hJlie : ∀ μ x, J μ x ∈ G.lieC)
    (hJ : landauValueNorm (S := RetainedUnit.oldSeq S n) (fun _ ↦ 1) (-3)
      (J - current (aC (RetainedUnit.oldSeq S n)) hG U₀) < a) :
    (φ Y, J) ∈ RetainedUnit.PairDomain hG (RetainedUnit.oldSeq S n) U₀ a :=
  RetainedUnit.mem_pairDomain_of_landauFieldNorm_lt hG
    (fun μ x ↦ ⟨(CoreLean.mem_lieForms hG).1 (hφ.mem_lieForms hGc hY) μ x, hJlie μ x⟩)
    (((landauFieldNorm_le_backgroundFieldNorm (S := RetainedUnit.oldSeq S n) U₀ (φ Y)).trans
      ((backgroundFieldNorm_oldSeq_le S n U₀ (φ Y)).trans (hφ.norm_le Y hY))).trans_lt ha) hJ

end RetainedVariational

end CoreLean
