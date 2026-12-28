/-
The arguments of the classes on the domains whose hat cells lie in `Y` (`prop:pairs-machinery` of BALABAN_CORE.tex).

* `PairArgs.hat`: the condition on the domains `X ⊆ Y` of the old terms gives the one on the domains with `X̂ ⊆ Y`, since `X` lies in the union of its
  hat cells (`cubeUnion_sub_centre_hat_le`);
* `PairArgs.restrict`, `PairArgs.cells`: the restrictions of the pair with its real part.
-/
module

public import CoreLean.LAIIFC9
public import CoreLean.OldFamilyFull
public import CoreLean.LAConsKfCongr

@[expose] public section

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

theorem _root_.CoreLean.RetainedSmallField.PairArgs.hat {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}
    {OD : OldTermData S n} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {C : Finset (Tor (ellT (TT).L (TT).mT))}
    {Z : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N}
    (h : PairArgs OD T (centreYc S n mw hmw' hC C) q U) :
    ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ C →
      (restrictPairTo S Z X q, restrictRealTo S Z X U) ∈ (T j).dom.arg X := by
  intro j X z hτ hsub
  refine h j X z hτ ?_
  obtain ⟨-, hjn, -, hXl, -, -⟩ := hτ
  have hXc : IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := by
    have h0 := hXl.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  exact (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc).trans (Set.biUnion_subset_biUnion_left fun x hx => hsub hx)

theorem _root_.CoreLean.RetainedSmallField.PairArgs.restrict {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}
    {OD : OldTermData S n} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {Y Z : Set (Tor (ellT S.L S.mT))} (hYZ : Y ⊆ Z)
    {q : PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : PairArgs OD T Y q U) :
    PairArgs OD T Y (restrictPairTo S Z Y q) (restrictSupport S (fineSet S Y) (supportedConfigValue S (fineSet S Z) U)) := by
  intro j X z hτ hXY
  have h1 := h j X z hτ hXY
  have e : restrictRealTo S Y X (restrictSupport S (fineSet S Y) (supportedConfigValue S (fineSet S Z) U)) = restrictRealTo S Z X U :=
    funext fun b => support_config_value_on S (fineSet S Y) (supportedConfigValue S (fineSet S Z) U) b.val.1 b.val.2 ⟨hXY b.2.1, hXY b.2.2⟩
  rw [e, ← restrictPairTo_trans (S := S) hXY hYZ q]
  exact h1

theorem _root_.CoreLean.RetainedSmallField.PairArgs.anti {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}
    {OD : OldTermData S n} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {Y Y' Z : Set (Tor (ellT S.L S.mT))} (hY : Y' ⊆ Y)
    {q : PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : PairArgs OD T Y q U) : PairArgs OD T Y' q U :=
  fun j X z hτ hX => h j X z hτ (hX.trans hY)

/-- The restriction to a smaller set of a pair on `Y` with the real part `U|_Y`. -/
theorem _root_.CoreLean.RetainedSmallField.PairArgs.cells {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}
    {OD : OldTermData S n} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {Y Y' : Set (Tor (ellT S.L S.mT))} (hY : Y' ⊆ Y)
    {r : PairOn (N := N) S Y} {U : Config N (SequenceAverages.N0 S)} (h : PairArgs OD T Y r (restrictSupport S (fineSet S Y) U)) :
    PairArgs OD T Y' (restrictPairTo S Y Y' r) (restrictSupport S (fineSet S Y') U) := by
  have e : restrictSupport S (fineSet S Y') (supportedConfigValue S (fineSet S Y) (restrictSupport S (fineSet S Y) U)) =
      restrictSupport S (fineSet S Y') U :=
    funext fun b => support_config_value_on S (fineSet S Y) U b.val.1 b.val.2 ⟨hY b.2.1, hY b.2.2⟩
  exact e ▸ (h.anti hY).restrict hY

end RetainedUnit
end CoreLean

end
