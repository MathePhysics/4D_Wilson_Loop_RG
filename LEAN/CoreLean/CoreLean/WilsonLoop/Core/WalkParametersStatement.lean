module

public import CoreLean.WilsonLoop.Core.WalkParametersHolomorphy

/-!
# `lem:walk-expansion-parameters` in the form of upstream's statement

Upstream states Core `lem:walk-expansion-parameters` (`Continuum Limit Drafts/BALABAN_CORE.tex`,
§12.1) as the Prop `WalkFamilies.WalkExpansionParametersStatement`
(`CoreLean/WalkLemmaStatements.lean`), without a proof.  This file states the same conclusions for
upstream's families `(ω, b, K)` (`WalkFamilies.IsWalkFamily`) and derives them from
`Core/WalkParameters.lean` and `Core/WalkParametersHolomorphy.lean`, with the hypotheses which the
Core's setting provides and upstream's statement lacks, and with the holomorphy in the form of
upstream's (W2).

## Main statements

* `WalkFamilies.IsWalkFamily.walk_expansion_parameters`.
* `WalkFamilies.IsWalkFamily.opParam_gauge_YSigma_of_isMulAction`: the covariance clause of
  upstream's statement for outputs which need not be complete, under a linear group action.

## Implementation notes

Against upstream's `WalkExpansionParametersStatement`:
* **Added hypotheses**, all in the Core's setting (`def:block-bounds`, `def:walk-expansion`,
  `def:parameter-operators`(i)): the separation `27(20 + 2R_W)L ≤ R` of the old sequence (in
  `ParamSetting`), complete outputs, block norms of the outputs which are seminorms with locally
  uniform constants, restrictions of the inputs compatible with the inclusions, block norms of the
  inputs with locally uniform constants, gauge actions on the outputs which are continuous and
  linear, and local domains which are open (`IsLocalDomains`).  `Core/BlockSeminormKinds.lean`
  proves the hypotheses on the kinds for `dataKind`, `sourceKind`, `sourceKind1`, `fieldKind`,
  `fieldKind1`, `fieldLapKind` and `divKind`.  For `pointDataKind` it proves compatible
  restrictions and linear actions, and that its block norms dominate the norm (`IsBlockNorm`) only
  if every site is a point of `𝐁` (`pointDataKind_isBlockNorm_iff`), that is, if every block is a
  single site (`pointDataKind_isBlockNorm_iff_sc_eq_zero`), so that the theorem does not apply to
  the families with inputs or outputs in `pointDataKind` as soon as the domain `Ω_1` contains a
  site of the fine lattice.
* **The holomorphy** is stated as upstream's (W2) states that of a term: along every complex-linear
  family `w ↦ v + φw` of entries with values in `𝔤^c`.  Upstream's statement asks it in all
  matrix-valued entries, which (W2) does not give.  It is stated for the operator `K(s)`, as in the
  Core, the series of operators summed in the operator norm, and for `K(s)f`, as in upstream's
  statement.
* **The covariance** is stated for every `s` vanishing off `σ`, as in upstream's statement; the
  Core states the lemma under its standing hypothesis `|s(Δ)| ≤ e^{κ₁}`, but in its setting that
  bound only sets the constant of the block bound, and the series converges for every `s`
  (`WalkTermFamily.IsFamily.summable_opParam`).  The proof uses complete outputs and a
  continuous linear action.  A sufficient condition which needs neither completeness nor block
  norms is a linear group action on the outputs (`ObjKind.IsMulAction`, which every concrete kind
  has): `IsWalkFamily.opParam_gauge_YSigma_of_isMulAction`.

## References

* Core, `def:parameter-operators`, `def:walk-expansion`, `lem:walk-expansion-parameters`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WilsonLoop

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **`lem:walk-expansion-parameters`** (Core, l. 9743), with the conclusions of upstream's
`WalkExpansionParametersStatement`: in the setting of `def:parameter-operators`(i), for a family of
walk terms `(ω, b, K)` on local domains `𝔔` with the constants `(B, p, δ)`, `κ₁ ≥ 0` and
`δM ≥ 2¹⁴κ₁`,
(i) at every quadruple on the bonds of `Y` the block norms of the terms of `K(s)f` have one
summable majorant for all the `s` with `|s(Δ)| ≤ e^{κ₁}` at which `K(s)` is defined, and for each
such `s` the series of `K(s)` converges in the operator norm and at every input, and `K(s)` has
the block bound `(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y`;
(ii) if `s` vanishes off `σ ⊆ σ₀`, every term with `s_ι ≠ 0` has `X(ω(ι)) ⊆ Y(σ)`, and at every
admissible quadruple on `Y(σ)` `K(s)` is defined, its outputs vanish off `Y(σ)`, it reads its input
on `Y(σ)`, and it is covariant, with no bound on `s` (for outputs which need not be complete:
`IsWalkFamily.opParam_gauge_YSigma_of_isMulAction`); the operator `K(s)`, the sum of the series
of operators, and `K(s)f` are holomorphic in the parameters `|t(Δ)| < e^{κ₁}` on `σ` and in the
entries with values in `𝔤^c`;
(iii) if the family is an expansion of `K` at an admissible quadruple on the torus, `K(s)` is
defined there for every `s`, and `K(1, …, 1) = K`.
See the module docstring for the hypotheses beyond upstream's statement. -/
theorem IsWalkFamily.walk_expansion_parameters {G : GaugeGroup N} {m n : ℕ}
    (hP : ParamSetting S RW m n) (Yc : Set (Tor (ellT S.L S.mT))) {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [CompleteSpace E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    (hκ₁ : κ₁.IsBlockNorm) (hκ₁r : κ₁.RestCompat) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockSeminorm) (hκ₂u : κ₂.IsLocallyUniform)
    (hκ₂a : κ₂.IsLinearAction) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : IsLocalDomains G 𝔔) {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂} (hF : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    {κ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m) :
    -- (i)
    (∀ (Y : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) f (y : WalkLocal.Bp S),
      ∃ maj : I → ℝ, Summable maj ∧ ∀ s : Tor (ellT S.L S.mT) → ℂ,
        (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) →
        ParamDefined m n Yc 𝔔 ω s Y Φ →
          ∀ ι, κ₂.blk Φ.U (walkParam m n Yc s (ω ι) • K ι Φ f) y ≤ maj ι) ∧
    (∀ s : Tor (ellT S.L S.mT) → ℂ, (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) →
      ∀ (Y : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N), ParamDefined m n Yc 𝔔 ω s Y Φ →
        Summable (fun ι ↦ walkParam m n Yc s (ω ι) • K ι Φ) ∧
        (∀ f, Summable fun ι ↦ walkParam m n Yc s (ω ι) • K ι Φ f) ∧
        HasBlockBound κ₁ κ₂ Φ.U (opParam m n Yc ω K s Φ) Y (Real.exp (16 * κ) * countND RW * B)
          p (δ / 2)) ∧
    -- (ii)
    (∀ σ : Finset (Tor (ellT S.L S.mT)),
      (∀ s : Tor (ellT S.L S.mT) → ℂ, (∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) →
        (∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ YSigma (S := S) m n Yc σ) ∧
        ∀ Φ, Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ →
          ParamDefined m n Yc 𝔔 ω s (YSigma (S := S) m n Yc σ) Φ ∧
          (∀ f (y : WalkLocal.Bp S), y.1 ∉ YSigma (S := S) m n Yc σ →
            κ₂.blk Φ.U (opParam m n Yc ω K s Φ f) y = 0) ∧
          (∀ f, opParam m n Yc ω K s Φ f =
            opParam m n Yc ω K s Φ (κ₁.rest (YSigma (S := S) m n Yc σ) f)) ∧
          ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.complexified) →
            Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Φ.gauge u) → ∀ f,
              opParam m n Yc ω K s (Φ.gauge u) (κ₁.act u f) =
                κ₂.act u (opParam m n Yc ω K s Φ f)) ∧
      ∀ (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
        (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
        (∀ c, ‖t c‖ < Real.exp κ) → (∀ w, LieCQuad G (v + φ w)) →
        Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v) →
        AnalyticAt ℂ (fun q : (σ → ℂ) × W ↦ ∑' ι,
          walkParam m n Yc (extendParam σ q.1) (ω ι) • K ι (Quad.move U (v + φ q.2))) (t, 0) ∧
        ∀ f, AnalyticAt ℂ (fun q : (σ → ℂ) × W ↦
          opParam m n Yc ω K (extendParam σ q.1) (Quad.move U (v + φ q.2)) f) (t, 0)) ∧
    -- (iii)
    ∀ (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂), Admissible hD RW 𝔔 Set.univ Φ →
      IsWalkExpansion K Φ Kop →
        (∀ s, ParamDefined m n Yc 𝔔 ω s Set.univ Φ) ∧
          ∀ f, opParam m n Yc ω K (fun _ ↦ 1) Φ f = Kop f := by
  let F : WalkTermFamily hD RW N E₁ E₂ := ⟨I, ω, b, K⟩
  have hFF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ := hF
  replace hκ₂ := hκ₂u.isContinuousBlockSeminorm hκ₂
  refine ⟨fun Y Φ f y ↦ hFF.exists_majorant_opParam hκ₁ hκ₂.toIsBlockNorm hP hκ hδ hδM Y Φ f y,
    fun s hs Y Φ hdef ↦ ⟨hFF.summable_walkParam_smul_term hκ₁ (hκ₁u.exists_le_mul_norm Φ.U)
      hκ₂.toIsBlockNorm hP.sep hδ.le hdef,
      hFF.summable_opParam hκ₁ hκ₂.toIsBlockNorm hP.sep hδ.le hdef,
      hFF.hasBlockBound_opParam hκ₁ hκ₁r hκ₂ hP hκ hδ hδM hs hdef⟩,
    fun σ ↦ ⟨fun s hσ ↦ ⟨fun ι h ↦ RWalk.X_subset_YSigma hσ h, fun Φ hΦ ↦
      ⟨F.paramDefined_YSigma hσ hΦ, (hFF.opParam_YSigma hκ₁r hκ₂ hσ hΦ).1,
        (hFF.opParam_YSigma hκ₁r hκ₂ hσ hΦ).2, fun u hu hΦu f ↦
          hFF.opParam_gauge_YSigma hκ₁ hκ₂.toIsBlockNorm hκ₂a hP.sep hδ.le hσ hΦ hu hΦu f⟩⟩,
      fun U t v W _ _ φ ht hφ hadm ↦
        ⟨hFF.analyticAt_opParamCLM h𝔔 hκ₁ hκ₁u hκ₂.toIsBlockNorm hκ₂u hP hκ hδ hδM ht hφ hadm,
          hFF.analyticAt_opParam h𝔔 hκ₁ hκ₁u hκ₂.toIsBlockNorm hκ₂u hP hκ hδ hδM ht hφ hadm⟩⟩,
    fun Φ Kop hΦ hK ↦ ⟨F.paramDefined_univ hΦ, ?_⟩⟩
  intro f
  rw [← WalkTermFamily.IsExpansion.opParamWith_one (F := F) hK f]
  simp only [opParam, WalkTermFamily.opParamWith, walkParam_one]
  rfl

/-- **`lem:walk-expansion-parameters`(ii), the covariance, in the form of upstream's statement**
(Core, l. 9743; upstream's `WalkExpansionParametersStatement`(ii)): for a family of walk terms
whose gauge transformations act on the outputs by a linear group action (every kind of
`Core/BlockSeminormKinds.lean`: `*_isLinearAction`, `*_isMulAction`), for every set `σ` of cubes
and every `s` vanishing on the cubes of `σ₀` outside `σ`, `K(s)` is covariant under the complex
gauge transformations which map a quadruple admissible on `Y(σ)` to one admissible on `Y(σ)`.
There is no bound on `s`, as in upstream's statement, and no hypothesis on the outputs or the
block norms: where the series diverge both sides are `0` (`WalkTermFamily.IsFamily.opParam_gauge`).
For complete outputs, the minimal form of the same covariance under a continuous linear action is
`WalkTermFamily.IsFamily.opParam_gauge_YSigma` (block norms dominating the norm, the separation
of the old sequence and `δ ≥ 0`); `walk_expansion_parameters` contains it. -/
theorem IsWalkFamily.opParam_gauge_YSigma_of_isMulAction {G : GaugeGroup N} {m n : ℕ}
    {Yc : Set (Tor (ellT S.L S.mT))} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {κ₂ : ObjKind (N := N) (S := S) E₂} (hκ₂ : κ₂.IsLinearAction) (hκ₂m : κ₂.IsMulAction)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (hF : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) {σ : Set (Tor (ellT S.L S.mT))}
    {s : Tor (ellT S.L S.mT) → ℂ} (hσ : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0)
    {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Φ.gauge u)) (f : E₁) :
    opParam m n Yc ω K s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (opParam m n Yc ω K s Φ f) :=
  WalkTermFamily.IsFamily.opParam_gauge_YSigma_of_isMulAction (F := ⟨I, ω, b, K⟩) hF hκ₂ hκ₂m
    hσ hΦ hu hΦu f

end CoreLean.WalkFamilies
