module

public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.RetainedFluctuationPropagatorRealCurrent
public import CoreLean.RetainedLandauOperatorsLayerWide
public import CoreLean.RetainedFunctionalData
public import CoreLean.RetainedLandauOperatorsMovedPlaquettes
public import CoreLean.WilsonLoop.Core.ReblockInvariance
public import CoreLean.WilsonLoop.GaugeGroup.Connected

@[expose] public section

/-!
# The operators of the Landau gauge preserve `𝔤` at a gauge field — `thm:landau-operators`(iv)

In the proof of `thm:landau-operators`(iv) of the Balaban Core ("A gauge field"), at a gauge field
`U` the operators `Δ_𝖺 - Δ'_π` and `Δ_𝖺 - Δ'_π - Δ^{(2)}_π` "map the forms with values in `𝔤` to
such forms, since `λ_A`, the commutators `i[·, ·]` of elements of `𝔤`, the averages of gauge fields,
and the logarithms of their elements near `id` preserve `𝔤`", and so do their inverses `G_π` and
`G₁`. This file states this realness of the Landau operators at a pair (`RetainedLandauRealAt`),
proves it from upstream's realness of the precisions (`retainedFluctuation_first_precision_real`,
`retainedFluctuation_corrected_precision_real`, `retainedFluctuation_cinv_mem_real`), and derives it
at every pair which is regular on the wide class with a small constant, where the conclusion of
`thm:landau-operators` holds, from upstream's realness of the averages
(`retained_landau_moved_real_geometry`).

## Main definitions

* `CoreLean.WalkLocal.RetainedLandauRealAt`: `Q(V)` maps the forms with values in `𝔤` to `𝔤`, and
  `G_π`, `G₁` at the pair `(V, J)` map the real supported forms to real supported forms.

## Main statements

* `CoreLean.WalkLocal.retainedLandauRealAt_retainedBaseReblock_iff`: the realness does not depend
  on the block size of the sequence.
* `CoreLean.WalkLocal.RetainedLandauRealAt.of_isGField`: the realness at a gauge field `V` and a
  hermitian `J`, from the realness of the averages and the invertibility of clause (i).
* `CoreLean.WalkLocal.exists_retainedLandauRealAt_of_regWide`: the realness at the pairs regular on
  the wide class with a small constant at which `thm:landau-operators` holds.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): `thm:landau-operators`(i), (iv) and the
  proof of (iv) ("A gauge field"), `def:landau-operators`, `def:group`(i), `lem:lie-algebra`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SequenceAverages SequenceOperators PairConcrete SFBounds CompressedInverse
  BlockFormDirichlet SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-- **The operators of the Landau gauge preserve `𝔤` at a pair** (Core, `thm:landau-operators`(iv),
the proof "A gauge field"): at the pair `(V, J)` on the Dirichlet domain `ΩD`, the average `Q(V)`
maps the `1`-forms with values in `𝔤` to functions with values in `𝔤` on the bonds of the layers,
and the Green operators `G_π` and `G₁` map the real supported forms (`retainedRealForms`) to real
supported forms.

The clauses on `G_π` and `G₁` carry content only together with the invertibility of
`thm:landau-operators`(i) (the first clause of `RetainedLandauOperatorsAt`): `G_π` and `G₁` are
compressed inverses (`CompressedInverse.cinv`), which are `0` where the operator is not
invertible. -/
structure RetainedLandauRealAt (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- `Q(V)` maps the forms with values in `𝔤` to functions with values in `𝔤`. -/
  Qseq_mem_lie : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
    ∀ c, Qseq S (fun _ ↦ True) logM V A c ∈ G.lie
  /-- `G_π` maps the real supported forms to real supported forms. -/
  dirichletGpi_mem : ∀ A ∈ retainedRealForms hG ΩD,
    dirichletGpi S hG (retainedFunctionalData ΩD V J) A ∈ retainedRealForms hG ΩD
  /-- `G₁` maps the real supported forms to real supported forms. -/
  dirichletG1_mem : ∀ A ∈ retainedRealForms hG ΩD,
    dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD

/-- The realness of the Landau operators as the conjunction of its three clauses. -/
theorem retainedLandauRealAt_iff {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} :
    RetainedLandauRealAt hG ΩD V J ↔
      (∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ ↦ True) logM V A c ∈ G.lie) ∧
      (∀ A ∈ retainedRealForms hG ΩD,
        dirichletGpi S hG (retainedFunctionalData ΩD V J) A ∈ retainedRealForms hG ΩD) ∧
      ∀ A ∈ retainedRealForms hG ΩD, dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The realness of the Landau operators does not depend on the block size of the sequence: it is
the same for a sequence and for the sequence regarded with the block size `L^m`
(`retainedBaseReblock`). -/
theorem retainedLandauRealAt_retainedBaseReblock_iff (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) :
    RetainedLandauRealAt (S := retainedBaseReblock S m hm hC) hG ΩD V J ↔
      RetainedLandauRealAt (S := S) hG ΩD V J := by
  refine retainedLandauRealAt_iff.trans (Iff.trans ?_ retainedLandauRealAt_iff.symm)
  rw [dirichletGpi_retainedBaseReblock, dirichletG1_retainedBaseReblock]
  rfl

/-- **The realness of the Landau operators at a gauge field** (Core, `thm:landau-operators`(iv),
"A gauge field"): at a gauge field `V` whose averages are real (`Q(V)` and the second-order part
`C^{(2)}(V)` preserve `𝔤`, the transports `W(V)` are unitary, the remainder of the average is `C²`;
the values of `V` lie in the complexification `G^c`, as they do for a compact connected `G`) and a
hermitian `J`, where the operators of clause (i) are invertible, `G_π` and `G₁` preserve the
real supported forms. The operators `P(Δ_𝖺 - Δ'_π)P` and `P(Δ_𝖺 - Δ'_π - Δ^{(2)}_π)P` preserve them
(upstream's `retainedFluctuation_first_precision_real`,
`retainedFluctuation_corrected_precision_real`), and so do their compressed inverses
(`retainedFluctuation_cinv_mem_real`). -/
theorem RetainedLandauRealAt.of_isGField (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (hV : LatticeKappa.IsGField G V)
    (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ ↦ True) logM V A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ ↦ True) logM V c) 0)
    (hC₂ : ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
      (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ ↦ True) logM V A B c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hπ : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG (retainedFunctionalData ΩD V J))))
    (hπL : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V
        (dirichletGpi S hG (retainedFunctionalData ΩD V J)) (ΩD := ΩD))))
    (h₁ : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    RetainedLandauRealAt hG ΩD V J :=
  ⟨hQ, retainedFluctuation_cinv_mem_real hG ΩD V _ hπ
      (retainedFluctuation_first_precision_real hG ΩD V J hV hW hUnits hQ hJ),
    retainedFluctuation_green_mem_real hG ΩD V J h₁
      (retainedFluctuation_corrected_precision_real hG ΩD V J hV hVc hW hUnits hQ hJ h₂ hC₂ hπ
        hπL)⟩

/-- **The Landau operators preserve `𝔤` at the regular gauge fields** (Core,
`thm:landau-operators`(iv), "A gauge field"): for a compact connected `G` there is a number `a > 0`,
depending on `L` and `G` only, such that for every sequence with the scale factor `L`,
`R ≥ 21 L` and the averaging depth `nn(h, m_𝕋, k, l) ≥ 4h + 4` at every level `l` (upstream's
hypothesis on the depth of the averages, which `SFBounds.hn_of_mM` gives for `m_M ≥ 2`), every
wide Dirichlet domain, every gauge field `U` regular on the wide class with the
constant `α₀` and every `X` regular with the constant `α₁`, with `L^{m_M} α₀ + α₁ ≤ a`, at which
the moved field `V = U e^{i a₀ X}` is a gauge field, and every hermitian `J` at which the
conclusion of `thm:landau-operators` holds, the Landau operators at `(V, J)` preserve `𝔤`.

The averages of `V` are real by upstream's `retained_landau_moved_real_geometry` and
`Qseq_analyticAt_and_good_of_wide_regular`, and the invertibility is clause (i) of the
conclusion. -/
theorem exists_retainedLandauRealAt_of_regWide [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
        LatticeKappa.IsGField G (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) →
      ∀ (J : Form1 N (SequenceAverages.N0 S)), (∀ i x, (J i x).conjTranspose = J i x) →
      ∀ {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ},
        RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix →
        RetainedLandauRealAt hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J := by
  obtain ⟨aG, haG, hGeo⟩ := retained_landau_moved_real_geometry G G.isClosed_mats hG L hL
  obtain ⟨aQ, haQ, hGood⟩ :=
    LayerBump.Qseq_analyticAt_and_good_of_wide_regular G G.isClosed_mats L hL
  refine ⟨min aG aQ, lt_min haG haQ, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall hV J hJ γ δ B Bβ Bmix hAt
  have hGood := (hGood S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX
    (hSmall.trans (min_le_right _ _))).1
  obtain ⟨hWR, hQR, hC₂⟩ := hGeo S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX
    (hSmall.trans (min_le_left _ _)) hV
  obtain ⟨hUnits, hπ, h₁, hπL, -⟩ := hAt.1
  exact .of_isGField hG ΩD _ J hV
    (fun i x ↦ G.carrier_le_complexified (hV i x))
    (fun y hy x _ ↦ G.unitary _ (hWR y hy x)) hQR (fun c ↦ (hC₂ c (hGood c)).1)
    (fun A A' hA hA' c ↦ (hC₂ c (hGood c)).2 A A' hA hA') hJ hUnits hπ hπL h₁

end WalkLocal

end CoreLean
