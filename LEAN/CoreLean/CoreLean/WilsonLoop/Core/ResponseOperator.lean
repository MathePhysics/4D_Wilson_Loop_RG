module

public import CoreLean.WilsonLoop.Core.CompressedDrazinDeriv
public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.FirstFixedPoint
public import CoreLean.WilsonLoop.Core.RetainedLayerInverse
public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Core.SupportInnerDomain

/-!
# The response to a field on a Dirichlet domain

## Main definitions

* `responseOperator` is `𝓡 = H₁Q` on the domain. `continuedResponseOperator` restricts the
  input to the domain and continues the response by the original field off the domain.
* `responseRemainder` is `𝒞 = G₁ - H₁QG₁`. `HasResponseOperators` collects the inputs at a pair.
* `innerCut0`, `innerCut1` and `innerCut2` multiply by the three indicators `𝟏₁`.

## Main statements

* `responseOperator_piF1` removes the restriction in the response to a `𝔤^c`-valued field.
  `continuedResponseOperator_sub_eq_zero` shows that the change vanishes off the bonds
  with an end in `Ω₁`.
* `responseOperator_eq` expands the response. The vanishing statements for `𝒞`, `RG'` and `R`
  describe which part of the source each reads. `responseRemainder_gradient_of_current`
  deduces `𝒞DR = DG'R` from the current clauses of the Landau operator theorem.
* The five boundary identities replace the input by its restriction near `Ω₁`.

The existence clause of `lem:collar-kernels` remains open here. At a base `W` with
`t, τ ≤ ϑ_k` one needs `HasResponseOperators` and the gauge identities at `(W, J(W))`.
The Core uses `lem:reference-setting` (i) to apply the propagator and Landau operator theorems.

## Implementation notes

The proof of `eq:response-identity` for abstract additive maps in `CoreLean.CollarKernels`
requires an inverse on the whole space. Here `G₁` inverts the Dirichlet operator only on
the range of `P₁`. Likewise the layer inverse acts on the retained, projected rows.

The restriction argument uses `2L ≤ RM` for `lem:layer-bonds` (ii). This holds for the
localised sequence with separation `27` and block size `M_c ≥ L`. The continuation
and its exterior identity use no separation bound.

We identify `𝒞` with the compressed `Gtop`. By symmetry it suffices to prove the support
statements on outputs, using that averages at scale zero are the identity. Forms on the
enlarged domain can be extended arbitrarily to the fine lattice with values in `𝔤^c`.

## References

Core `lem:collar-kernels` (i) and (ii), `eq:response-operator`, `eq:response-remainder`,
`eq:response-identity`, `eq:response-cut`, `eq:gauge-fixing-identities`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  SFBounds CompressedInverse BlockFormDirichlet SmallFieldBlocks ConcretePairing RetainedVariational
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Two" => Form2 N (SequenceAverages.N0 S)
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))

/-- Core `eq:response-operator` on the bonds of the Dirichlet domain, before continuation. -/
def responseOperator (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Cfg) (J : Forms) :
    Module.End ℂ Forms :=
  dirichletH1 hG ΩD V J ∘ₗ Qseq S (fun _ ↦ True) logM V

/-- Core `eq:response-operator` with continuation. For the restriction `p` to bonds of `Y'`,
extended by zero, this is `H₁Qp + (I - p)` on the ambient lattice. -/
def continuedResponseOperator (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Cfg)
    (J : Forms) : Module.End ℂ Forms :=
  (responseOperator hG ΩD V J - LinearMap.id) ∘ₗ
    (Form1.restrictOn (fun x ↦ S.ef x ∈ ΩD)).toLinearMap + LinearMap.id

/-- Core `eq:response-remainder`. The fluctuation covariance of `def:fluctuation-propagator`
subtracts a further gauge term. -/
def responseRemainder (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Cfg) (J : Forms) :
    Module.End ℂ Forms :=
  dirichletG1 hG ΩD V J - responseOperator hG ΩD V J ∘ₗ dirichletG1 hG ΩD V J

/-- Inputs to Core `lem:collar-kernels` (i) and (ii) at a pair. In the conclusion of
`retained_divergence_operators_with_chart`, the chart gives `complex` and `vectorAverage`.
`RetainedPairOperatorsAt` gives the propagator inverses of `def:operators`, the fine inverse
`G₁` and the layer inverse of `def:landau-operators` (iv). -/
structure HasResponseOperators (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Cfg)
    (J : Forms) : Prop where
  mem_complexified : ∀ μ x, V μ x ∈ G.complexified
  invertible : RetainedPropagatorInvertible hG ΩD V
  green : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))
  layer : IsUnit (ckern (piFunOn hG (retainedLayerBonds S ΩD))
    (Qseq S (fun _ ↦ True) logM V ∘ₗ dirichletG1 hG ΩD V J ∘ₗ QseqStar S (fun _ ↦ True) logM V))
  average : SupportedAveragesLieC hG ΩD V

variable {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
local notation "Dset" => (S.ef ⁻¹' ΩD)
local notation "P₁" => piF1 hG (S.ef ⁻¹' ΩD)
local notation "P₀" => piF0 hG (S.ef ⁻¹' ΩD)
local notation "ΠL" => piFunOn hG (retainedLayerBonds S ΩD)
local notation "Qv" => Qseq S (fun _ ↦ True) logM V
local notation "Qs" => QseqStar S (fun _ ↦ True) logM V
local notation "Qp" => Qpseq S (fun _ ↦ True) logM V
local notation "Rr" => RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "G'" => Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "F₁" => dirichletG1 hG ΩD V J
local notation "𝒞" => responseRemainder hG ΩD V J
local notation "𝓡" => continuedResponseOperator hG ΩD V J
local notation "cut" => Form1.restrictOn (fun x ↦ S.ef x ∈ ΩD)

/-- Extract the inputs for `lem:collar-kernels` from the chart of a background and the
pair operators there (`prop:divergence-operators`, `prop:pair-operators`). -/
theorem HasResponseOperators.of_chart {L : ℕ} {P : RetainedPropagatorCorollaryParameters L}
    {U : Cfg} {X : Forms} {α₀ α₁ a θ CQ κ γb CT CP CR δ Bg Bb γ : ℝ}
    (hc : RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κ γb CT CP CR)
    (hp : RetainedPairOperatorsAt hG ΩD U X J δ Bg θ Bb κ γb CT α₁ γ) :
    HasResponseOperators hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J where
  mem_complexified := hc.complex
  invertible := hp.1.1
  green := hp.1.2.2.1
  layer := (isUnit_kerLin_retainedLayerGreenKernel_iff hG ΩD _ _).mp hp.2.1.2.2.1.unit
  average := hc.vectorAverage

/-! ### Restriction and continuation in Core `eq:response-operator` -/

open BlockFormDirichlet.LayerBump

/-- The two blocks of a positive-scale layer bond lie in the wide domain. At scale one
use the distance to an end in `Ω₁`, at higher scales use Core `lem:layer-bonds` (ii). -/
private theorem Xc_subset_of_pos {D : Set Fine} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hW : WideDom S D) {j : ℕ} {y : Fine} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S) (hj : 0 < j)
    {x : Fine} (hx : x ∈ Xc S j y μ) : x ∈ D := by
  classical
  by_cases h : j = 1
  · subst j
    obtain ⟨hl, hr⟩ := dinf_Xc S hx
    rw [pow_one] at hl hr
    rcases (Finset.mem_filter.mp hq).2.2.2.1 with he | he
    · exact hW x y he (by omega)
    · apply hW x (ynext S 1 y μ) _ (by omega)
      rw [ef_ynext]
      exact he
  · have hs := Xc_scale S (by exact_mod_cast hRM) hq hx
    exact (hW.hwide x (S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff x 1).mpr (by omega)))).1

/-- Core `eq:response-operator`. A retained row of `Q` reads only bonds of the wide domain. -/
theorem Qseq_congr_of_mem_retainedLayerBonds (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hW : WideDom S Dset) {f g : Forms} (he : ∀ μ, ∀ x ∈ bondsOf Dset μ, f μ x = g μ x)
    {b : LBond S} (hb : b ∈ retainedLayerBonds S ΩD) : Qv f b = Qv g b := by
  rcases Nat.eq_zero_or_pos b.scale with h₀ | hp
  · rw [Qseq_scale_zero _ _ _ _ _ _ h₀, Qseq_scale_zero _ _ _ _ _ _ h₀]
    exact he _ _ ((mem_retainedLayerBonds_iff_of_scale_eq_zero h₀).mp hb)
  rw [qseq_rowIndex, qseq_rowIndex]
  refine Qat_congrB_active S (fun _ hl ↦ RetainedInteriorAveragesStep.level_size S hl)
    V f g (rowIndex_mem S b) fun e he' ↦ ?_
  obtain ⟨ha, hz⟩ := (Finset.mem_filter.mp he').2
  exact he _ _ ⟨Xc_subset_of_pos hRM hW (rowIndex_mem S b) hp ha,
    Xc_subset_of_pos hRM hW (rowIndex_mem S b) hp hz⟩

/-- In Core `eq:response-operator`, agreement on the bonds of `Y'` suffices for equal responses. -/
theorem responseOperator_congr (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset)
    {f g : Forms} (he : ∀ μ, ∀ x ∈ bondsOf Dset μ, f μ x = g μ x) :
    responseOperator hG ΩD V J f = responseOperator hG ΩD V J g := by
  have hQ : retainedLayerRestrictL ΩD (Qv f) = retainedLayerRestrictL ΩD (Qv g) :=
    funext fun b ↦ Qseq_congr_of_mem_retainedLayerBonds hRM hW he b.property
  rw [responseOperator, LinearMap.comp_apply, LinearMap.comp_apply,
    ← dirichletH1_extend_restrict hG V J (Qv f), hQ, dirichletH1_extend_restrict]

/-- Core `eq:response-operator`. For a `𝔤^c`-valued form the compression `P₁` in the input
can be dropped, since it preserves the values on all bonds read by the retained rows. -/
theorem responseOperator_piF1 (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset)
    {c : Forms} (hc : ∀ μ x, c μ x ∈ G.lieC) :
    responseOperator hG ΩD V J (P₁ c) = responseOperator hG ΩD V J c := by
  refine responseOperator_congr hRM hW fun μ x hx ↦ ?_
  rw [SFBounds.piF1_apply_mem S hG c hx.1 hx.2, RelativeAverage.piProj_self hG (hc μ x)]

/-- On the bonds of `Y'` the continuation in Core `eq:response-operator` is the response
to the restricted field. -/
@[simp]
theorem continuedResponseOperator_apply_of_mem (c : Forms) {μ : Fin 4} {x : Fine}
    (hx : x ∈ bondsOf Dset μ) : 𝓡 c μ x = responseOperator hG ΩD V J (cut c) μ x := by
  change responseOperator hG ΩD V J (cut c) μ x - cut c μ x + c μ x = _
  rw [Form1.restrictOn_apply_of_mem (P := fun y ↦ S.ef y ∈ ΩD) c hx, sub_add_cancel]

/-- On the bonds of `Y'` the continued response of Core `eq:response-operator` is the response to
the field itself, as the retained rows of `Q` read only bonds of `Y'`. With `responseOperator_eq` it
gives `eq:response-identity` for the continued response. -/
theorem continuedResponseOperator_apply_eq_responseOperator (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hW : WideDom S Dset) (c : Forms) {μ : Fin 4} {x : Fine} (hx : x ∈ bondsOf Dset μ) :
    𝓡 c μ x = responseOperator hG ΩD V J c μ x := by
  rw [continuedResponseOperator_apply_of_mem c hx, responseOperator_congr hRM hW fun _ _ hy ↦
    Form1.restrictOn_apply_of_mem (P := fun y ↦ S.ef y ∈ ΩD) c hy]

/-- On the fields supported in `Y'` with values in `𝔤^c` the continuation in Core
`eq:response-operator` changes nothing. -/
theorem continuedResponseOperator_eq_responseOperator {f : Forms} (hf : P₁ f = f) :
    𝓡 f = responseOperator hG ΩD V J f := by
  have hc : cut f = f := by
    funext μ x
    by_cases hx : x ∈ bondsOf Dset μ
    · exact Form1.restrictOn_apply_of_mem (P := fun y ↦ S.ef y ∈ ΩD) f hx
    · exact (Form1.restrictOn_apply_of_notMem (P := fun y ↦ S.ef y ∈ ΩD) f hx).trans
        (eq_zero_of_piF1_eq_of_not_bondOf hf hx).symm
  change responseOperator hG ΩD V J (cut f) - cut f + f = _
  rw [hc, sub_add_cancel]

/-- The Dirichlet operator `G₁` of Core `eq:response-operator` takes values supported
on the bonds of the domain. -/
theorem piF1_dirichletG1 (f : Forms) : P₁ (F₁ f) = F₁ f :=
  P_cinv (piF1_idem hG _) f

/-- Off the bonds of `Y'` the continuation in Core `eq:response-operator` is the input. -/
@[simp]
theorem continuedResponseOperator_apply_of_notMem (c : Forms) {μ : Fin 4} {x : Fine}
    (hx : x ∉ bondsOf Dset μ) : 𝓡 c μ x = c μ x := by
  have hp : P₁ (responseOperator hG ΩD V J (cut c)) = responseOperator hG ΩD V J (cut c) :=
    piF1_dirichletG1 (J := J) (ΩD := ΩD) (V := V) (hG := hG)
      (Qs (retainedLayerInverseL hG ΩD V F₁ (Qv (cut c))))
  change responseOperator hG ΩD V J (cut c) μ x - cut c μ x + c μ x = _
  rw [eq_zero_of_piF1_eq_of_not_bondOf hp hx,
    Form1.restrictOn_apply_of_notMem (P := fun y ↦ S.ef y ∈ ΩD) c hx, sub_zero, zero_add]

/-- The remark after Core `eq:response-operator`. On every bond with no end in `Ω₁`,
the continued response agrees with the input, by `QH₁ = I` on the scale-zero row. -/
theorem continuedResponseOperator_apply_of_exterior (h : HasResponseOperators hG ΩD V J)
    {c : Forms} {μ : Fin 4} {x : Fine} (hc : c μ x ∈ G.lieC)
    (hx : (μ, x) ∉ supportInteriorBonds S) : 𝓡 c μ x = c μ x := by
  by_cases hd : x ∈ bondsOf Dset μ
  · have hb : supportZeroBond S μ x hx ∈ retainedLayerBonds S ΩD := by
      change S.ef x ∈ ΩD ∧ S.bend 0 (S.ef x) μ ∈ ΩD
      rw [← ef_add_unit]
      exact hd
    have hl := (isUnit_kerLin_retainedLayerGreenKernel_iff hG ΩD V _).mpr h.layer
    have he := dirichletH1_averages h.green hl h.average (Qv (cut c)) ⟨_, hb⟩
    rw [continuedResponseOperator_apply_of_mem c hd]
    simpa only [responseOperator, LinearMap.comp_apply, support_Qseq_exterior,
      Form1.restrictOn_apply_of_mem (P := fun y ↦ S.ef y ∈ ΩD) c hd,
      RelativeAverage.piProj_self hG hc] using he
  · exact continuedResponseOperator_apply_of_notMem c hd

/-- The change in Core `eq:response-operator` vanishes off the bonds with an end in `Ω₁`,
including on the added bonds of the enlarged domain. -/
theorem continuedResponseOperator_sub_eq_zero (h : HasResponseOperators hG ΩD V J)
    {c : Forms} (hc : ∀ μ x, c μ x ∈ G.lieC) {μ : Fin 4} {x : Fine}
    (hx : (μ, x) ∉ supportInteriorBonds S) : (𝓡 c - c) μ x = 0 :=
  sub_eq_zero.mpr (continuedResponseOperator_apply_of_exterior h (hc μ x) hx)

/-- Core `eq:response-remainder` as a compressed Green operator on the retained rows. -/
theorem responseRemainder_eq_Gtop : 𝒞 = Gtop ΠL F₁ Qv Qs := by
  dsimp only [responseRemainder, responseOperator, dirichletH1]
  rw [retainedLayerInverseL_eq_cinv]
  rfl

/-- The symmetry in Core `def:landau-operators` passes to `𝒞` of `eq:response-remainder`. -/
theorem responseRemainder_symm (h : HasResponseOperators hG ΩD V J) (A B : Forms) :
    pairForm1 (aC S) (𝒞 A) B = pairForm1 (aC S) A (𝒞 B) := by
  have hs := constrainedGreen_symm (pairForm1_symm (aC S)) (pairLB_symm S N)
    (piFunOn_idem (hG := hG) (retainedLayerBonds S ΩD)) (piFunOn_symm _ _)
    (fun X Y ↦ dirichletG1_symm hG h.invertible J X Y h.green)
    (QseqStar_spec S (fun _ ↦ True) logM V) h.layer A B
  rw [constrainedGreen, hdrazin_eq_Hop_of_isUnit h.layer] at hs
  rw [responseRemainder_eq_Gtop]
  exact hs

/-- The averages of the remainder vanish on every layer, by the inverse of `QG₁Q^*`
and the support of `G₁` (Core `lem:collar-kernels` (i)). -/
theorem Qseq_responseRemainder (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD)) (f : Forms) :
    Qv (𝒞 f) = 0 := by
  have hP : P₁ (𝒞 f) = 𝒞 f := by
    rw [responseRemainder_eq_Gtop, Gtop, Hop]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, piF1_dirichletG1]
  have hz : ΠL (Qv (𝒞 f)) = 0 := by
    rw [responseRemainder_eq_Gtop]
    exact Q_Gtop (piFunOn_idem _) h.layer f
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · have he := congrFun hz c
    rwa [piFunOn_apply_of_mem _ hc, RelativeAverage.piProj_self hG (h.average _ hP ⟨c, hc⟩)] at he
  · exact retained_landau_Qseq_zero_off_layer hG ΩD hRM hW V _ hP c hc

/-- Core `lem:collar-kernels` (i), `𝒞Q^* = 0` for arbitrary layer data. -/
theorem responseRemainder_QseqStar (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD)) (μ : LBond S → Mat) :
    𝒞 (Qs μ) = 0 := by
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  rw [responseRemainder_symm h, QseqStar_spec, Qseq_responseRemainder h hRM hW, map_zero]

/-- Core `eq:response-identity` for any supported form, by `def:operators` (iv),
`def:landau-operators` (iv) and `lem:hessian` (ii). -/
theorem responseOperator_eq (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD)) {f : Forms} (hf : P₁ f = f) :
    responseOperator hG ΩD V J f = f - 𝒞 (Ds2 (aC S) V (D1 (aC S) V f)) -
      𝒞 (D0 (aC S) V (Rr (Ds1 (aC S) V f))) -
      𝒞 (hessOp' (aC S) hG V f -
        dirichletDeltaPi S hG (retainedFunctionalData ΩD V J) f -
        dirichletDelta2pi hG ΩD V J f) := by
  have hi := cinv_T_P (piF1_idem hG _) h.green f
  rw [hf] at hi
  have he : 𝒞 (dirichletG1Operator hG ΩD V J f) = f - responseOperator hG ΩD V J f := by
    unfold responseRemainder
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, dirichletG1, hi]
  simp only [dirichletG1Operator, DeltaAD, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, constraintOp, map_add, map_sub, responseRemainder_QseqStar h hRM hW] at he
  refine (sub_sub_cancel f _).symm.trans ?_
  rw [← he]
  simp only [hessLin, D0L, Ds1L, LinearMap.coe_mk, AddHom.coe_mk, hessOp, map_add, map_sub]
  abel

omit [NeZero N] in
/-- Fields with disjoint supports pair to zero, for any weight. It is used to read off which part of
the source the operators of Core `lem:collar-kernels` see (`responseRemainder_eq_zero` and the
statements after it). -/
theorem _root_.CoreLean.ConcretePairing.wpair_eq_zero_of_disjoint {ι : Type*} [Fintype ι]
    {w : ι → ℂ} {f g : ι → Mat} (h : ∀ i, f i ≠ 0 → g i = 0) : wpair w f g = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : f i = 0
  · simp [hi, ntr]
  · simp [h i hi, ntr]

/-- Core `lem:collar-kernels` (i). Only bonds with an end in `Ω₁` contribute to `𝒞g`. -/
theorem responseRemainder_eq_zero (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD)) {g : Forms}
    (hg : ∀ μ x, (μ, x) ∈ supportInteriorBonds S → g μ x = 0) : 𝒞 g = 0 := by
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  rw [responseRemainder_symm h, pairForm1_apply']
  refine Finset.sum_eq_zero fun μ _ ↦ wpair_eq_zero_of_disjoint fun x hx ↦ ?_
  have hz := support_Qseq_exterior S V (𝒞 A) μ x (mt (hg μ x) hx)
  rw [Qseq_responseRemainder h hRM hW] at hz
  exact hz.symm

/-! ### The three indicators of Core `lem:collar-kernels` -/

/-- Sites in `Ω₁` or with a neighbour in `Ω₁`, for Core `eq:response-cut`. -/
def innerCutSites (S : SeqDom) : Set (Site (SequenceAverages.N0 S)) :=
  {x | S.ef x ∈ S.Ω 1 ∨ ∃ μ, S.ef (x + unit _ μ) ∈ S.Ω 1 ∨ S.ef (x - unit _ μ) ∈ S.Ω 1}

/-- Base points of plaquettes with a corner in `Ω₁`, for Core `eq:response-cut`. -/
def innerCutPlaquettes (S : SeqDom) (μ ν : Fin 4) : Set (Site (SequenceAverages.N0 S)) :=
  {x | S.ef x ∈ S.Ω 1 ∨ S.ef (x + unit _ μ) ∈ S.Ω 1 ∨ S.ef (x + unit _ ν) ∈ S.Ω 1 ∨
    S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω 1}

section

variable (S)

/-- Core `eq:response-cut`, multiplication by `𝟏₁` on sites. -/
def innerCut0 (φ : Scalars) : Scalars := (innerCutSites S).indicator φ

/-- Core `eq:response-cut`, multiplication by `𝟏₁` on bonds. -/
def innerCut1 (f : Forms) : Forms := fun μ ↦
  {x | (μ, x) ∈ supportInteriorBonds S}.indicator (f μ)

/-- Core `eq:response-cut`, multiplication by `𝟏₁` on plaquettes. -/
def innerCut2 (F : Two) : Two := fun μ ν ↦ (innerCutPlaquettes S μ ν).indicator (F μ ν)

end

omit [NeZero N] in
@[simp]
theorem innerCut0_apply_of_mem (φ : Scalars) {x : Fine} (hx : x ∈ innerCutSites S) :
    innerCut0 S φ x = φ x := Set.indicator_of_mem hx φ

omit [NeZero N] in
@[simp]
theorem innerCut1_apply_of_mem (f : Forms) {μ : Fin 4} {x : Fine}
    (hx : (μ, x) ∈ supportInteriorBonds S) : innerCut1 S f μ x = f μ x :=
  Set.indicator_of_mem (s := {z | (μ, z) ∈ supportInteriorBonds S}) hx (f μ)

omit [NeZero N] in
@[simp]
theorem innerCut2_apply_of_mem (F : Two) {μ ν : Fin 4} {x : Fine}
    (hx : x ∈ innerCutPlaquettes S μ ν) : innerCut2 S F μ ν x = F μ ν x :=
  Set.indicator_of_mem hx (F μ ν)

/-! ### The scalar operators -/

local notation "d₀" => retainedFunctionalData ΩD V 0

/-- Core `lem:collar-kernels` (i), the transpose of the assertion on `RG'`. The compressed
equation `π_B Q'G'R = 0` suffices, since the block of an exterior site is a singleton. -/
theorem Gp_RsD_apply_eq_zero (h : HasResponseOperators hG ΩD V J)
    (ψ : Scalars) {x : Fine} (hx : S.ef x ∉ S.Ω 1) : G' (Rr ψ) x = 0 := by
  have hs := Nat.eq_zero_of_not_pos (mt (S.toDomSeq.mem_iff x 1).mpr hx)
  have hd := mem_detB_of_sc_eq_zero S.toDomSeq hs
  have hp := congrFun (Gp_supp S hG V 1 Dset (fun _ ↦ True) logM (Rr ψ)).1 x
  rw [piF0_eq_piFunOn] at hp
  by_cases hD : x ∈ Dset
  · have hb : x ∈ BD S Dset := by
      refine (mem_BD S).2 ⟨hd, fun y hy ↦ ?_⟩
      rw [hs] at hy
      have he : Blocks.cen S.L 0 y = x := (Finset.mem_filter.mp hy).2
      rw [cen_zero S] at he
      rwa [he]
    have hz : piB S hG Dset (Qp (G' (Rr ψ))) = 0 :=
      Q_G_Rop (cinv_P (piF0_idem hG _)) (piB_idem S hG _) h.invertible.2.1 ψ
    have he := congrFun hz (toBP S x hd)
    rw [piB_apply, ptOfBP_toBP, ite_eq_left hb, Qpseq_scale_zero S _ _ _ _ _ hs] at he
    rw [piFunOn_apply_of_mem _ hD] at hp
    change piProj hG (G' (Rr ψ) (crd S 0 (S.ef x))) = 0 at he
    rwa [crd_zero_emb, hp] at he
  · rw [piFunOn_apply_of_notMem _ hD] at hp
    exact hp.symm

/-- Core `lem:collar-kernels` (i). Only sites of `Ω₁` contribute to `RG'φ`. -/
theorem RsD_Gp_eq_zero (h : HasResponseOperators hG ΩD V J)
    {φ : Scalars} (hφ : ∀ x, S.ef x ∈ S.Ω 1 → φ x = 0) : Rr (G' φ) = 0 := by
  apply (pairForm0_nondegenerate (a0_pos S)).1
  intro ψ
  refine (RsD_symm S hG d₀ h.invertible.1 h.invertible.2.1 _ _).trans ?_
  refine (SequenceSymmetry.Gp_symm S hG d₀ h.invertible.1 φ (Rr ψ)).trans ?_
  change pairForm0 (aC S) φ (G' (Rr ψ)) = 0
  exact wpair_eq_zero_of_disjoint fun x hx ↦
    Gp_RsD_apply_eq_zero h ψ (mt (hφ x) hx)

/-- The scalar constraint of `def:operators` reads just the site itself at scale zero. -/
private theorem constraintOp0_eq_zero_of_scale_zero {v : Scalars} {x : Fine}
    (hx : S.ef x ∉ S.Ω 1) (hv : v x = 0) :
    constraintOp0 S (fun _ ↦ True) logM V 1 v x = 0 := by
  have hs := Nat.eq_zero_of_not_pos (mt (S.toDomSeq.mem_iff x 1).mpr hx)
  have hd := mem_detB_of_sc_eq_zero S.toDomSeq hs
  have he : Qp v (toBP S x hd) = 0 := by
    rw [Qpseq_scale_zero S _ _ _ _ _ hs]
    exact (congrArg v (crd_zero_emb S x)).trans hv
  rw [constraintOp0, LinearMap.comp_apply, LinearMap.comp_apply, QpseqStar_eq, QpStar,
    (mem_detB_iff_bc_eq S.toDomSeq x).mp hd, extB, dite_eq_left hd]
  simp [mulW, he, Ad]

/-- Core `lem:collar-kernels` (i). Applying the scalar precision to `G'Rψ` enlarges the
support by at most one lattice step. -/
theorem RsD_apply_eq_zero (h : HasResponseOperators hG ΩD V J)
    (ψ : Scalars) {x : Fine} (hx : x ∉ innerCutSites S) : Rr ψ x = 0 := by
  classical
  simp only [innerCutSites, Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨hx, hn⟩ := hx
  let v := G' (Rr ψ)
  have hv : v x = 0 := Gp_RsD_apply_eq_zero h ψ hx
  have hl : Lap (aC S) V v x = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hp : v (x + unit _ μ) = 0 := Gp_RsD_apply_eq_zero h ψ (hn μ).1
    have hm : v (x - unit _ μ) = 0 := Gp_RsD_apply_eq_zero h ψ (hn μ).2
    simp [Dbw, Dfw, sub_add_cancel, hv, hp, hm, Ad]
  have hi : P₀ (DeltaP S (fun _ ↦ True) logM V 1 v) = Rr ψ :=
    (P_T_cinv (piF0_idem hG _) h.invertible.1 (Rr ψ)).trans
      (retainedFluctuation_RsD_supported hG ΩD V ψ)
  rw [← hi, piF0_eq_piFunOn, piFunOn_apply, Set.indicator_apply]
  change (if x ∈ Dset then piProj hG (Lap (aC S) V v x +
    constraintOp0 S (fun _ ↦ True) logM V 1 v x) else 0) = 0
  simp [hl, constraintOp0_eq_zero_of_scale_zero hx hv, piProj]

/-- Core `lem:collar-kernels` (i). Only sites of `Ω₁` and their neighbours contribute to `Rφ`. -/
theorem RsD_eq_zero (h : HasResponseOperators hG ΩD V J)
    {φ : Scalars} (hφ : ∀ x ∈ innerCutSites S, φ x = 0) : Rr φ = 0 := by
  apply (pairForm0_nondegenerate (a0_pos S)).1
  intro ψ
  refine (RsD_symm S hG d₀ h.invertible.1 h.invertible.2.1 φ ψ).trans ?_
  change pairForm0 (aC S) φ (Rr ψ) = 0
  exact wpair_eq_zero_of_disjoint fun x hx ↦ RsD_apply_eq_zero h ψ (mt (hφ x) hx)

/-- Core `lem:collar-kernels` (i), `𝒞DR = DG'R`, from the two retained identities
`G₁DR = DG'R` and `QG₁DR = 0` (`eq:gauge-fixing-identities`, `thm:landau-operators` (iv)). -/
theorem responseRemainder_gradient (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset)
    (hD : F₁ ∘ₗ retainedLandauD hG ΩD V ∘ₗ Rr = retainedLandauD hG ΩD V ∘ₗ G' ∘ₗ Rr)
    (hQ : retainedLandauQ hG ΩD V ∘ₗ F₁ ∘ₗ retainedLandauD hG ΩD V ∘ₗ Rr = 0)
    (φ : Scalars) : 𝒞 (D0 (aC S) V (Rr φ)) = D0 (aC S) V (G' (Rr φ)) := by
  -- The supported and ambient gradients agree on the output of G'R.
  let D := retainedLandauD hG ΩD V
  let u := G' (Rr φ)
  have hDu : D u = D0 (aC S) V u := by
    have hu : P₀ u = u := (Gp_supp S hG V 1 Dset _ _ _).1
    have hv := QLieC.piF0_mem hG Dset u
    rw [hu] at hv
    change P₁ (D0L (aC S) V (P₀ u)) = D0L (aC S) V u
    rw [hu]
    refine piF1_eq_self_of_forall_notMem (D0L_apply_mem_lieC hG h.mem_complexified hv)
      fun i x hx ↦ ?_
    have hn := retained_nested_outside_scale_zero ΩD hW i x hx
    have h₀ : u x = 0 := Gp_RsD_apply_eq_zero h φ fun e ↦ hn (.inl e)
    have h₁ : u (x + unit _ i) = 0 :=
      Gp_RsD_apply_eq_zero h φ fun e ↦ hn (.inr e)
    change Dfw (aC S) V i u x = 0
    simp [Dfw, h₀, h₁, Ad]
  -- On the input side it is G₁ that absorbs the projection.
  have hi : F₁ (D (Rr φ)) = F₁ (D0 (aC S) V (Rr φ)) := by
    change F₁ (P₁ (D0L (aC S) V (P₀ (Rr φ)))) = _
    rw [retainedFluctuation_RsD_supported]
    exact cinv_P (piF1_idem hG _) _
  have hg₁ : F₁ (D (Rr φ)) = D u := LinearMap.congr_fun hD φ
  -- The layer inverse reads only the retained, projected averages.
  have hz : retainedLandauQ hG ΩD V (F₁ (D (Rr φ))) = 0 := LinearMap.congr_fun hQ φ
  have hproj : ΠL (Qv (F₁ (D (Rr φ)))) = 0 := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · have he := congrFun hz c
      simp only [retainedLandauQ, LinearMap.comp_apply, retainedLayerExtendL_eq,
        extendLayerData, dite_eq_left hc] at he
      rw [piFunOn_apply_of_mem _ hc, ← piF1_dirichletG1 (D (Rr φ))]
      exact he
    · exact piFunOn_apply_of_notMem _ hc
  have hinv := cinv_P (piFunOn_idem (hG := hG) (retainedLayerBonds S ΩD))
    (T := Qv ∘ₗ F₁ ∘ₗ Qs) (Qv (F₁ (D (Rr φ))))
  rw [hproj, map_zero] at hinv
  rw [responseRemainder_eq_Gtop, Gtop, Hop]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ← hi, ← hinv, map_zero, sub_zero]
  exact hg₁.trans hDu

/-- Core `lem:collar-kernels` (i) from the gauge identities for the supported Green operator. -/
theorem responseRemainder_gradient_of_gaugeIdentities (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset)
    (hg : RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J))
    (φ : Scalars) : 𝒞 (D0 (aC S) V (Rr φ)) = D0 (aC S) V (G' (Rr φ)) :=
  responseRemainder_gradient h hW hg.1 hg.2.2.1 φ

/-- At the current, the fourth conjunct of `RetainedLandauCurrentClauses` supplies the gauge
identities for `G₁` used in Core `lem:collar-kernels` (i), by `thm:landau-operators` (iv). -/
theorem responseRemainder_gradient_of_current (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset) (hc : RetainedLandauCurrentClauses hG ΩD V J)
    (hJ : J = current (aC S) hG V) (φ : Scalars) :
    𝒞 (D0 (aC S) V (Rr φ)) = D0 (aC S) V (G' (Rr φ)) :=
  responseRemainder_gradient_of_gaugeIdentities h hW (hc hJ).2.2.2.1 φ

/-! ### The boundary identities -/

private theorem mem_innerCutPlaquettes {i j μ : Fin 4} {x y : Fine}
    (hx : (μ, x) ∈ supportInteriorBonds S) (hc : Contains i j y μ x) :
    y ∈ innerCutPlaquettes S i j := by
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hx.imp_right Or.inl
  · refine Or.inr (Or.inr ?_)
    rw [add_right_comm]
    exact hx
  · exact Or.inr (hx.imp_right Or.inr)
  · exact hx.imp_right fun h ↦ Or.inr (.inl h)

private theorem piF1_eq_of_near (hW : WideDom S Dset) {f : Forms} (hf : ∀ μ x, f μ x ∈ G.lieC)
    (μ : Fin 4) {x z : Fine} (hz : S.ef z ∈ S.Ω 1) (hx : Blocks.dinf x z ≤ 3) :
    P₁ f μ x = f μ x := by
  have := S.three_le_L
  have := WalkLocal.dinf_add_unit_le S x z μ
  rw [SFBounds.piF1_apply_mem S hG f (hW x z hz (by omega)) (hW _ z hz (by omega)),
    RelativeAverage.piProj_self hG (hf μ x)]

/-- The restriction in Core `eq:response-cut` agrees with the field on the four bonds
of every plaquette with a corner in `Ω₁`. -/
private theorem piF1_plaquette (hW : WideDom S Dset) {f : Forms} (hf : ∀ μ x, f μ x ∈ G.lieC)
    {i j : Fin 4} {x : Fine} (hx : x ∈ innerCutPlaquettes S i j) :
    P₁ f i x = f i x ∧ P₁ f j (x + unit _ i) = f j (x + unit _ i) ∧
      P₁ f i (x + unit _ j) = f i (x + unit _ j) ∧ P₁ f j x = f j x := by
  obtain ⟨z, hz, he⟩ : ∃ z, S.ef z ∈ S.Ω 1 ∧ Blocks.dinf x z ≤ 2 := by
    rcases hx with h | h | h | h
    · exact ⟨_, h, by rw [dinf_self'']; omega⟩
    · exact ⟨_, h, by rw [Blocks.dinf_comm]; exact (dinf_add_unit x i).trans (by omega)⟩
    · exact ⟨_, h, by rw [Blocks.dinf_comm]; exact (dinf_add_unit x j).trans (by omega)⟩
    · refine ⟨_, h, ?_⟩
      rw [Blocks.dinf_comm]
      exact (WalkLocal.dinf_add_unit_le S _ x j).trans (Nat.add_le_add_right (dinf_add_unit x i) 1)
  have hp (μ) {y} := piF1_eq_of_near (hG := hG) hW hf μ (x := y) hz
  have hn (μ) := (WalkLocal.dinf_add_unit_le S x z μ).trans (Nat.add_le_add_right he 1)
  exact ⟨hp i (by omega), hp j (hn i), hp i (hn j), hp j (by omega)⟩

/-- To compare `𝒞D^*F` it suffices to compare `F` on the plaquettes cut out by `𝟏₁`
(Core `lem:collar-kernels` (ii)). -/
theorem responseRemainder_Ds2_congr (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset) {F F' : Two}
    (he : ∀ i j, ∀ x ∈ innerCutPlaquettes S i j, F i j x = F' i j x) :
    𝒞 (Ds2 (aC S) V F) = 𝒞 (Ds2 (aC S) V F') := by
  rw [← sub_eq_zero, ← map_sub]
  refine responseRemainder_eq_zero h hRM hW fun μ x hx ↦ sub_eq_zero.mpr ?_
  refine Ds2_congr_stencil (fun _ _ ↦ rfl) fun ν _ ↦ ⟨he ν μ x ?_, he ν μ _ ?_⟩
  · exact mem_innerCutPlaquettes hx (.inr ⟨rfl, .inr rfl⟩)
  · exact mem_innerCutPlaquettes hx (.inr ⟨rfl, .inl (sub_add_cancel _ _)⟩)

/-- The curl identity in Core `eq:response-cut`. -/
theorem responseRemainder_curl_cut (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset)
    {f : Forms} (hf : ∀ μ x, f μ x ∈ G.lieC) :
    𝒞 (Ds2 (aC S) V (D1 (aC S) V (P₁ f))) =
      𝒞 (Ds2 (aC S) V (innerCut2 S (D1 (aC S) V f))) := by
  refine responseRemainder_Ds2_congr h hRM hW fun i j x hx ↦ ?_
  obtain ⟨ha, hb, hc, hd⟩ := piF1_plaquette (hG := hG) hW hf hx
  rw [innerCut2_apply_of_mem _ hx]
  simp only [D1, Dfw, ha, hb, hc, hd]

/-- The Hessian identity in Core `eq:response-cut`, by `lem:hessian` (ii). -/
theorem responseRemainder_hessian_cut (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset)
    {f : Forms} (hf : ∀ μ x, f μ x ∈ G.lieC) :
    𝒞 (hessOp' (aC S) hG V (P₁ f)) = 𝒞 (innerCut1 S (hessOp' (aC S) hG V f)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine responseRemainder_eq_zero h hRM hW fun μ x hx ↦ sub_eq_zero.mpr ?_
  rw [innerCut1_apply_of_mem _ hx]
  exact hessOp'_local _ hG (aC_ne S) V V _ _ μ x (fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩)
    fun _ _ _ _ hc ↦ piF1_plaquette hW hf (mem_innerCutPlaquettes hx hc)

/-- Core `lem:collar-kernels` (ii), moving the plaquette cut past `D^*` under `𝒞`. -/
theorem responseRemainder_two_cut (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S Dset) (F : Two) :
    𝒞 (Ds2 (aC S) V (innerCut2 S F)) = 𝒞 (innerCut1 S (Ds2 (aC S) V F)) := by
  refine (responseRemainder_Ds2_congr h hRM hW (F' := F)
    fun _ _ _ hx ↦ innerCut2_apply_of_mem F hx).trans ?_
  rw [← sub_eq_zero, ← map_sub]
  exact responseRemainder_eq_zero h hRM hW fun μ x hx ↦
    sub_eq_zero.mpr (innerCut1_apply_of_mem _ hx).symm

omit [NeZero N] in
private theorem Ds1_congr_at {f g : Forms} {x : Fine}
    (he : ∀ μ, f μ x = g μ x ∧ f μ (x - unit _ μ) = g μ (x - unit _ μ)) :
    Ds1 (aC S) V f x = Ds1 (aC S) V g x := by
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Dbw, Dbw, (he μ).1, (he μ).2]

/-- The divergence identity in Core `eq:response-cut`. -/
theorem RsD_divergence_cut (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset) {f : Forms} (hf : ∀ μ x, f μ x ∈ G.lieC) :
    Rr (Ds1 (aC S) V (P₁ f)) = Rr (innerCut0 S (Ds1 (aC S) V f)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine RsD_eq_zero h fun x hx ↦ sub_eq_zero.mpr ?_
  rw [innerCut0_apply_of_mem _ hx]
  obtain ⟨z, hz, he⟩ : ∃ z, S.ef z ∈ S.Ω 1 ∧ Blocks.dinf x z ≤ 1 := by
    rcases hx with h | ⟨μ, h | h⟩
    · exact ⟨_, h, by rw [dinf_self'']; omega⟩
    · exact ⟨_, h, by rw [Blocks.dinf_comm]; exact dinf_add_unit _ _⟩
    · exact ⟨_, h, by rw [Blocks.dinf_comm]; exact dinf_sub_unit _ _⟩
  refine Ds1_congr_at fun μ ↦ ⟨piF1_eq_of_near hW hf μ hz (by omega),
    piF1_eq_of_near hW hf μ hz ?_⟩
  have := WalkLocal.dinf_sub_unit_le S x z μ
  omega

/-- Core `lem:collar-kernels` (ii), moving the bond cut past `D^*` under `RG'`. -/
theorem RsD_Gp_cut (h : HasResponseOperators hG ΩD V J) (ν : Forms) :
    Rr (G' (Ds1 (aC S) V (innerCut1 S ν))) =
      Rr (G' ((S.ef ⁻¹' S.Ω 1).indicator (Ds1 (aC S) V ν))) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine RsD_Gp_eq_zero h fun x hx ↦ sub_eq_zero.mpr ?_
  rw [Set.indicator_of_mem (show x ∈ S.ef ⁻¹' S.Ω 1 from hx)]
  refine Ds1_congr_at fun μ ↦ ⟨innerCut1_apply_of_mem ν (.inl hx), innerCut1_apply_of_mem ν ?_⟩
  exact .inr (by rw [sub_add_cancel]; exact hx)

end CoreLean.WilsonLoop
