module

public import CoreLean.AgreeOnSupport
public import CoreLean.LAPairIndepZ
public import CoreLean.LAIII16

@[expose] public section

/-! # The old terms read the pair inside the support of the step

BALABAN_CORE.tex, `prop:localised-action`(vi). A term `(j, X, z)` has `X ⊂ Λ_j ⊂ Ω_j` with `j ≥ 1`, and the bonds of
`Ω_j` are interior bonds of the support (`SupportCollar.interior`); an action term `(j, z)` reads the configuration in
its cube, which lies in `W` (`cubeX_sub_support`). So the functions of the constituents of the first two kinds in `Y`
are the same for pairs which agree on `Y` in `W` (`AgreeOnSupport`).
* `consKfP_congr_support`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The functions of the constituents of the first two kinds in `Y` read the pair on `Y` in the support only** (see
the module documentation). -/
theorem consKfP_congr_support (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {G : GaugeGroup N} (hG : G.LieInput) (Q : RetainedSmallField.PairSetting hG S)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y : Finset (Tor (ellT (TT).L (TT).mT))} {Z Z' : Set (Tor (ellT S.L S.mT))}
    {q : RetainedSmallField.PairOn (N := N) S Z} {q' : RetainedSmallField.PairOn (N := N) S Z'}
    {W : Set (Site (SequenceAverages.N0 S))} (hq : AgreeOnSupport S W (centreYc S n mw hmw' hC Y) q q')
    (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hML : S.L ^ 2 ≤ S.L ^ S.mM) (hW : RetainedSmallField.SupportNear S W)
    {T : Finset (RetainedSmallField.OldTerm S)} (hT : ∀ τ ∈ T, τ.Mem OD)
    (i : RetainedSmallField.ConsIdx S n) (hi12 : i ∈ RetainedSmallField.consK12 OD T)
    (hi : consCc S n mw hmw' hC hmn i ⊆ Y) :
    RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z' X q')
        (RetainedSmallField.pairConfig S q') (fun _ _ => 0) (fun _ _ _ => 1) i =
      RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i := by
  have hY : ∀ Xs : Set (Tor (ellT (TT).L (TT).mT)), hatCells S n mw hmw' hC hmn Xs ⊆ Y →
      ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs → (TT).ef x ∈ centreYc S n mw hmw' hC Y := fun Xs h x hx =>
    Set.biUnion_subset_biUnion_left (fun y hy => h hy) (ef_mem_centreYc_hat S n mw hmw' hC hmn Xs x hx)
  have hM3 : 3 ≤ S.L ^ S.mM := (S.three_le_L.trans (Nat.le_self_pow (by norm_num) S.L)).trans hML
  obtain ⟨⟨τ, i'⟩, hτ, rfl⟩ := Finset.mem_map.1 hi12
  have hmem : τ.Mem OD := hT τ (Finset.mem_filter.1 (Finset.mem_product.1 hτ).1).1
  rcases τ with ⟨j, Xs, z⟩ | ⟨j, z⟩
  · -- the bonds of `X ⊂ Ω_j` are interior bonds of the support
    obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := hmem
    have hΩ : Xs ⊆ S.Ω j := hXΛ.trans (OD.Λ_sub j hj1 hjn).2
    have hint : ∀ b : RetainedSmallField.XBonds S Xs, RetainedSmallField.IsInteriorBond S W b.val.1 b.val.2 := fun b =>
      (hW.collar hM3).interior hj1 (hΩ b.2.1) (hΩ b.2.2)
    have e : RetainedSmallField.restrictPairTo S Z' Xs q' = RetainedSmallField.restrictPairTo S Z Xs q :=
      Prod.ext (funext fun b => (hq.fst _ _ (hY Xs hi _ b.2.1) (hY Xs hi _ b.2.2) (hint b).1.1 (hint b).1.2).symm)
        (funext fun b => (hq.snd _ _ (hY Xs hi _ b.2.1) (hY Xs hi _ b.2.2) (hint b)).symm)
    funext H
    exact congrArg (fun r => RetainedSmallField.KDirect (n := n) hG (E j) z i' r (RetainedSmallField.formProj hG H)) e
  · -- the cube of an action term lies in the support
    funext H
    exact RetainedSmallField.KAction_congr_U_in (βo j) (OD.φ j) j z i' (fun μ y hy hy' =>
      (hq.fst μ y (hY _ hi y ⟨y, hy, rfl⟩) (hY _ hi _ ⟨_, hy', rfl⟩)
        (RetainedSmallField.cubeX_sub_support S hn hR hML hW OD hmem hy)
        (RetainedSmallField.cubeX_sub_support S hn hR hML hW OD hmem hy')).symm) H

end RetainedUnit
end CoreLean
