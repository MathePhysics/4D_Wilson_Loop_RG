module

public import CoreLean.WilsonLoop.Core.ExplicitConditionsStep

/-!
# Our pairs as upstream's `PairData`, and our moves as upstream's fields of a move

Upstream's sets `𝔈_j(X; ρ)`, `𝔈_j(X; θρ)` of Core `def:evaluation-pairs`
(`Continuum Limit Drafts/BALABAN_CORE.tex`), `EvalPair 𝓡` (`Core/EvaluationPairs.lean`), are
sets of `PairData` on a `SeqDom`: the configuration, the second entry and the gauge field on the
whole fine lattice, with a scale, a sequence of sets of the continuum torus and a set `X`.  Their
conditions are `PairData.IsExplicit` (the explicit conditions with the radii of a `StepRadii`) and,
for the moves of the kind (iii), `IsMoveField` (the five numbers of `eq:shift-domain` of the field
and the function of the move).  This file reads our pairs and our moves in these terms, on the
sequence of domains `C.seqDom` of a cube system:

* a pair `q` on `X` with the gauge field `U` of its base, for a label `Ω` and a scale `j`, is the
  datum `PairOn.toPairData`, its entries continued by `1` and `0` off `X` and transported to the
  lattice of `C.seqDom`, on the closed unions of the cells (`Scales.toTorus`);
* our explicit conditions with the bounds `LayerBounds.explicit` are upstream's `IsExplicit`
  (`PairOn.isExplicit_toPairData_iff`), in particular with our radii `ρ⁺` and `θρ`
  (`EvaluationRadii.plusBounds`, `scaledBounds`) for the radii `EvaluationRadii.toStepRadii`;
* a shift of the size `ρ` (`IsShiftOfSize`), in particular our move `IsMoveBy`, gives upstream's
  `IsMoveField` (`IsMoveBy.isMoveField`).

## Main definitions

* `CoreLean.WilsonLoop.PairOn.toPairData`: a pair with its gauge field, label and scale, as
  upstream's `PairData` on `C.seqDom`.

## Main statements

* `CoreLean.WilsonLoop.PairOn.isSeparated_toPairData_iff`: the datum is separated if and only if
  the label is (`Scales.IsStepSeparated`).
* `CoreLean.WilsonLoop.IsLayerPairRep.isExplicit_toPairData`,
  `CoreLean.WilsonLoop.PairOn.isExplicit_toPairData_iff`: our explicit conditions with the bounds
  `LayerBounds.explicit` with the factors of a `StepRadii` are upstream's `PairData.IsExplicit`;
  `PairOn.isExplicit_large_toPairData_iff`, `PairOn.isExplicit_strict_toPairData_iff` for the
  radii `ρ⁺` and `θρ`.
* `CoreLean.WilsonLoop.IsShiftOfSize.isMoveField`,
  `CoreLean.WilsonLoop.PairOn.IsMoveBy.isMoveField`: the field and the function of our moves are
  upstream's fields of a move.

## Implementation notes

* The datum keeps the scale and the label as given, without asking `j ≤ k`; the conditions read
  the entries on the closed unions of the cells of `X` only.
* Our sizes are pointwise bounds on the bonds, plaquettes and sites of `X`, upstream's are suprema
  (`sup1On`, `supGradOn`, `sup0On`) and restricted Hölder numbers (`holderGradOn`, `holder0On`);
  they agree for a nonnegative bound `ρ`, which upstream's suprema need even for an empty `X`.

## References

* Core `def:evaluation-pairs`, `eq:shift-domain`, `eq:moved-pair`, `prop:membership-step`,
  `eq:holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths
  Blocks LayerBounds

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N}

/-! ### The pairs as upstream's data -/

namespace PairOn

/-- **A pair as upstream's `PairData`** on the sequence of domains `C.seqDom` (Core
`def:evaluation-pairs`): the scale `j`, the closed unions of the cells of the label `Ω` and of `X`,
the configuration of `q` continued by `1` and its second entry continued by `0` off the bonds of
`X`, and the gauge field `U` of its base continued by `1`, transported to the lattice of
`C.seqDom`. -/
@[simps]
def toPairData (Ω : ℕ → Finset (Site C.size)) (j : ℕ) {X : Finset (Site C.size)}
    (q : PairOn N X) (U : SupportField G X) : PairData C.seqDom N where
  j := j
  Ω l := C.toTorus (Ω l)
  X := C.toTorus X
  Ub := q.toConfig.cast C.size_eq_N0
  J := Form1.cast C.size_eq_N0 q.toForm
  U := (U.extend 1).toConfig.cast C.size_eq_N0

omit [NeZero N] in
/-- **The separated labels are upstream's separated data** (Core `prop:membership-step`): the
datum of a pair at the scale `j` is separated (`PairData.IsSeparated`) if and only if its label is
separated up to `j` (`Scales.IsStepSeparated`), as the labels of `def:labels` are
(`Label.isStepSeparated`). -/
theorem isSeparated_toPairData_iff {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
    {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X} :
    (q.toPairData Ω j U).IsSeparated ↔ C.IsStepSeparated Ω j := by
  have hsp (i : ℕ) : sp C.seqDom.L C.seqDom.k i = C.spacing i := C.sp_eq_spacing i
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨C.toTorus_injective (h0.trans Scales.toTorus_univ.symm), ?_⟩,
    fun ⟨h0, h⟩ ↦ ⟨(congrArg C.toTorus h0).trans Scales.toTorus_univ, ?_⟩⟩
  · exact fun i hi y hy z hz ↦ h i hi y hy z (by rwa [hsp])
  · exact fun i hi y hy z hz ↦ h i hi y hy z (by rwa [← hsp])

end PairOn

section Explicit

variable {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
  {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}

/-- **Our explicit conditions are upstream's `PairData.IsExplicit`** (Core `def:evaluation-pairs`):
a complex pair with our explicit conditions with the bounds `LayerBounds.explicit` with the factors
of the radii `ρ` of the size `s`, as a datum on `C.seqDom`, satisfies upstream's explicit
conditions with the radii `ρ` of the size `s`. -/
theorem IsLayerPairRep.isExplicit_toPairData (ρ : StepRadii) (s : PairSize)
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G P.βd P.Br Ω j
      (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ (ρ.factor s j) (ρ.gaugeFactor s)) q U A' F)
    (hq : ∀ b, q.U b ∈ G.complexified) :
    (q.toPairData Ω j U).IsExplicit P.setting.pair ρ s :=
  ⟨h.layerGauges (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)), _, _, _, _,
    h.explicitConditions_seqDom hq⟩

/-- **Upstream's explicit conditions are ours** (Core `def:evaluation-pairs`): a pair whose datum
on `C.seqDom` satisfies upstream's explicit conditions with the radii `ρ` of the size `s`, and whose
second entry lies in `𝔤^c`, satisfies our explicit conditions with the bounds
`LayerBounds.explicit` with the factors of `ρ` of the size `s`, if they are nonnegative. -/
theorem PairOn.hasExplicitConditions_of_isExplicit_toPairData {ρ : StepRadii} {s : PairSize}
    (h : (q.toPairData Ω j U).IsExplicit P.setting.pair ρ s) (hJ : ∀ b, q.J b ∈ G.lieC)
    (hbd : (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ (ρ.factor s j) (ρ.gaugeFactor s)).NonnegUpTo j) :
    HasExplicitConditions P Ω
      (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ (ρ.factor s j) (ρ.gaugeFactor s)) j q U := by
  obtain ⟨hG, A', K, ψ, p, hE⟩ := h
  exact ⟨_, _, IsLayerPairRep.of_explicitConditions_seqDom (F := ⟨K, ψ, p⟩) hE
    ((layerGauges_toTorus_iff (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _))).1
      hG) hJ hbd⟩

/-- **Our explicit conditions are upstream's `PairData.IsExplicit`, both ways** (Core
`def:evaluation-pairs`): for a complex pair whose second entry lies in `𝔤^c`, our explicit
conditions with the (nonnegative) bounds `LayerBounds.explicit` with the factors of the radii `ρ`
of the size `s` hold if and only if its datum on `C.seqDom` satisfies upstream's explicit conditions
with the radii `ρ` of the size `s`. -/
theorem PairOn.isExplicit_toPairData_iff {ρ : StepRadii} {s : PairSize}
    (hq : ∀ b, q.U b ∈ G.complexified) (hJ : ∀ b, q.J b ∈ G.lieC)
    (hbd : (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ (ρ.factor s j) (ρ.gaugeFactor s)).NonnegUpTo j) :
    (q.toPairData Ω j U).IsExplicit P.setting.pair ρ s ↔
      HasExplicitConditions P Ω
        (LayerBounds.explicit ρ.ρ₀ ρ.ρ₁ ρ.CJ (ρ.factor s j) (ρ.gaugeFactor s)) j q U :=
  ⟨fun h ↦ q.hasExplicitConditions_of_isExplicit_toPairData h hJ hbd,
    fun ⟨_, _, h⟩ ↦ h.isExplicit_toPairData ρ s hq⟩

variable {R : EvaluationRadii} {Cα c : ℝ}

/-- **The pairs with the explicit conditions with the radii `ρ⁺`** (Core `def:evaluation-pairs`):
for a complex pair whose second entry lies in `𝔤^c`, our explicit conditions with the radii `ρ⁺`
(`EvaluationRadii.plusBounds`) are upstream's with the radii `EvaluationRadii.toStepRadii` of the
large size. -/
theorem PairOn.isExplicit_large_toPairData_iff (hq : ∀ b, q.U b ∈ G.complexified)
    (hJ : ∀ b, q.J b ∈ G.lieC) :
    (q.toPairData Ω j U).IsExplicit P.setting.pair (R.toStepRadii P.β Cα c) .large ↔
      HasExplicitConditions P Ω (R.plusBounds P.β j) j q U :=
  isExplicit_toPairData_iff hq hJ (R.nonnegUpTo_plusBounds P.β_pos.le P.β_lt_one.le)

/-- **The pairs with the explicit conditions with the radii `θρ`** (Core `def:evaluation-pairs`):
for a complex pair whose second entry lies in `𝔤^c`, our explicit conditions with the radii `θρ`
(`EvaluationRadii.scaledBounds`) are upstream's with the radii `EvaluationRadii.toStepRadii` of the
strict size. -/
theorem PairOn.isExplicit_strict_toPairData_iff (hq : ∀ b, q.U b ∈ G.complexified)
    (hJ : ∀ b, q.J b ∈ G.lieC) :
    (q.toPairData Ω j U).IsExplicit P.setting.pair (R.toStepRadii P.β Cα c) .strict ↔
      HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U :=
  isExplicit_toPairData_iff hq hJ (R.nonnegUpTo_scaledBounds P.β_lt_one.le)

end Explicit

/-! ### The fields of the moves -/

section Move

variable {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM he R)
  {hG : G.LieInput} (Q : PairSetting hG D.toSeqDom) {V : Config N C.size}
  {X : Finset (Site C.size)} {i : ℕ} {ρ : ℝ} {A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **A shift of the size `ρ` is upstream's field of a move** (Core `eq:shift-domain`): a field
`𝐀` and a function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain` at the scale
`i` on `X`, with the transports of `V`, are at most `ρ ≥ 0`, transported to the lattice of
`D.toSeqDom`, satisfy upstream's bounds of a field of a move at the scale `i` on the closed union of
the cells of `X`. -/
theorem IsShiftOfSize.isMoveField (h : IsShiftOfSize C.toScales V X i Q.βd ρ A ψ) (hρ : 0 ≤ ρ)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) :
    IsMoveField Q i (C.toTorus X) (V.cast D.size_eq_N0) ρ (Form1.cast D.size_eq_N0 A)
      (Form0.castₗ D.size_eq_N0 ψ) := by
  have hX := D.ef_preimage_toTorus X
  set e := D.size_eq_N0
  have hsp : 0 < sp D.toSeqDom.L D.toSeqDom.k i := by
    rw [D.sp_toSeqDom]
    exact C.spacing_pos i
  have hsp2 := pow_pos hsp 2
  have hρ2 : 0 ≤ ρ / sp D.toSeqDom.L D.toSeqDom.k i ^ 2 := div_nonneg hρ hsp2.le
  have hK := h.forms.K_holder
  rw [plaqCell_eq_squareOffsets] at hK
  have hψ' := h.forms.ψ_holder
  rw [siteCell_eq_siteOffsets] at hψ'
  have h0 (q : Fin 4 × Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets q.1 q.2 := by
    simp [squareOffsets]
  have h0' : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
  refine ⟨fun μ y ↦ ?_, fun y ↦ ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    rw [Form1.cast_apply_cast]
    exact hA μ x
  · obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    rw [Form0.castₗ_apply_cast]
    exact hψ x
  · -- `a_i ‖𝐀‖_∞ ≤ ρ`
    refine (le_div_iff₀' hsp).1 ((supOn_le_iff (div_nonneg hρ hsp.le)).2 ?_)
    rintro ⟨μ, y⟩ hy
    obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    rw [le_div_iff₀' hsp, Form1.cast_apply_cast, D.sp_toSeqDom]
    exact h.A_le (μ, x) ((cast_mem_bondsOf_fineSet_iff hX).1 hy)
  · -- `a_i² ‖∇_U 𝐀‖_∞ ≤ ρ`
    refine (le_div_iff₀' hsp2).1 ((supOn_le_iff hρ2).2 ?_)
    rintro ⟨μ, ν, y⟩ hp
    obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hp
    rw [le_div_iff₀' hsp2, D.sp_toSeqDom]
    change C.spacing i ^ 2 *
      ‖Dfw (PairConcrete.aC D.toSeqDom) _ μ (Form1.cast e A ν) (x.cast e)‖ ≤ _
    rw [D.aC_toSeqDom, Dfw_cast]
    exact h.forms.K_le x (hpx (mem_plaqCorners_self x μ ν)) μ ν hpx
  · -- `a_i² ‖∇_U 𝐀‖^{(i)}_{β,X} ≤ ρ`
    refine (le_div_iff₀' hsp2).1 ((holderNormOn_le_iff hρ2).2 ?_)
    intro q y y' γ hB hne hd hγ
    obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    obtain ⟨x', rfl⟩ := Site.cast_surjective e y'
    rw [D.sp_toSeqDom]
    exact D.holderTerm_le_of_holderBoundOn h0
      (fun q x ↦ by rw [gradU, D.aC_toSeqDom, Dfw_cast]; rfl) hK q hB
      (D.mem_of_pairBox_subset_toTorus (h0 q) hB) hne hd hγ
  · -- `a_i² ‖ψ'‖_∞ ≤ ρ`
    refine (le_div_iff₀' hsp2).1 ((supOn_le_iff hρ2).2 ?_)
    intro y hy
    obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    have hx : x ∈ X := D.ef_cast_mem_toTorus_iff.1 hy
    rw [le_div_iff₀' hsp2, D.sp_toSeqDom, Form0.castₗ_apply_cast]
    exact h.forms.ψ_le x hx hx
  · -- `a_i² ‖ψ'‖^{(i)}_{β,X} ≤ ρ`
    refine (le_div_iff₀' hsp2).1 ((holderNormOn_le_iff hρ2).2 ?_)
    intro q y y' γ hB hne hd hγ
    obtain ⟨x, rfl⟩ := Site.cast_surjective e y
    obtain ⟨x', rfl⟩ := Site.cast_surjective e y'
    rw [D.sp_toSeqDom]
    exact D.holderTerm_le_of_holderBoundOn (fun _ ↦ h0') (fun _ x ↦ Form0.castₗ_apply_cast e ψ x)
      hψ' q hB (D.mem_of_pairBox_subset_toTorus h0' hB) hne hd hγ

/-- **The field and the function of our move are upstream's field of a move** (Core
`def:evaluation-pairs`(iii), `eq:shift-domain`): for a move `q'` of `q` by `(𝐀, ψ')` of the size
`ρ ≥ 0` at the scale `i` on `X`, with the gauge field `U` of the base, the transported field and
function satisfy upstream's `IsMoveField` at the scale `i` on the closed union of the cells of `X`,
with the transported gauge field continued by `1`. -/
theorem PairOn.IsMoveBy.isMoveField {U : SupportField G X} {q q' : PairOn N X}
    (hm : q.IsMoveBy C hG Q.βd ρ i U q' A ψ) (hρ : 0 ≤ ρ) :
    IsMoveField Q i (C.toTorus X) ((U.extend 1).toConfig.cast D.size_eq_N0) ρ
      (Form1.cast D.size_eq_N0 A) (Form0.castₗ D.size_eq_N0 ψ) :=
  hm.size.isMoveField D Q hρ hm.A_mem hm.ψ_mem

end Move

end WilsonLoop

end CoreLean
