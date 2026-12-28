module

public import CoreLean.WilsonLoop.Core.SplitCut
public import CoreLean.WilsonLoop.Core.ComponentRemainder

@[expose] public section

/-!
# The terms of the weights as parts of a boundary term

Core, `lem:component-weight`(iv), (v), and the proof of `thm:step-density`: the terms `ℜ(X)` and `𝔚(X)`, for potentials `𝐍^u(Y)` of the uncut walks which are read through a
splitting.

* `ActStep.remPot`, `ActStep.isSplitPotential_rem`: the potentials `𝐍^c(Y) + 𝐍^u(Y)` of `ℜ`.
* `ActStep.chgPot`, `ActStep.isSplitPotential_chg`: the potentials of `𝔚`, with the small factor of the lemma of Schwarz; `ActStep.chgPot_eq`: their values.
* `isReadPart_remainderTerm`: the sum over the domains `Y` with `Y' = X`.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps WalkFamilies
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx}
  {Nu : SplitArgs N (TT) → ℂ} {D₁ : Set (Site (SequenceAverages.N0 (TT)))} {𝒟 : Set (SplitArgs N (TT))} {t bu : ℝ}

namespace WalkFamilies.ActStep

variable (Sb comp Yc Y Nu) in
/-- **The potentials of `ℜ`**: those of the cut and of the uncut walks. -/
def remPot (y : SplitArgs N (TT)) : ℂ := A.cutPot Sb comp Yc Y y.quad y.φ + Nu y

variable (Sb comp Yc Y Nu) in
/-- Half of the pairing of the outer field with the kernels of the weights at the pair. -/
def kerPot (y : SplitArgs N (TT)) : ℂ := A.cutPot Sb (fun _ => ()) (fun _ => ∅) Y y.quad y.φ + -1 * A.remPot Sb comp Yc Y Nu y

variable (Sb comp Yc Y Nu) in
/-- **The potentials of `𝔚`**: the difference of the pairings at the outer fields `φ` and `φ - δ`. -/
def chgPot (y : SplitArgs N (TT)) : ℂ := -1 * (A.kerPot Sb comp Yc Y Nu (y.line (-1)) - A.kerPot Sb comp Yc Y Nu (y.line 0))

section Split

variable (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hle : G.carrier ≤ G.complexified) {ℓ₀ κ : ℝ}
  (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c'))
  (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (TT).dF (WalkFamilies.cm c) x) (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hW : ∀ μ x, x ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → x + unit _ μ ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → IsInteriorBond (TT) D₁ μ x) (ht : 0 ≤ t)
  (h𝒟 : 𝒟 ⊆ A.cutDom Sb Y t) (hNu : IsSplitPotential G D₁ (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) 𝒟 Nu bu)

include hRX hγr hSb hle h1 h2 hκ hκM hW ht h𝒟 hNu

/-- **The potentials of `ℜ` are read through a splitting.** -/
theorem isSplitPotential_rem : IsSplitPotential G D₁ (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) 𝒟 (A.remPot Sb comp Yc Y Nu) (A.cutBound ℓ₀ κ t (A.cubes.linSize Y) + bu) :=
  ((A.isSplitPotential_cut hRX hγr hSb hle h1 h2 hκ hκM hW ht).mono h𝒟 le_rfl).add hNu

theorem isSplitPotential_ker : IsSplitPotential G D₁ (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) 𝒟 (A.kerPot Sb comp Yc Y Nu)
    (A.cutBound (-1) κ t (A.cubes.linSize Y) + (A.cutBound ℓ₀ κ t (A.cubes.linSize Y) + bu)) := by
  have a1 := (A.isSplitPotential_cut (comp := fun _ => ()) (Yc := fun _ => ∅) (ℓ₀ := -1) hRX hγr hSb hle (fun c _ c' _ h => absurd rfl h)
    (fun c _ x _ => neg_one_lt_zero.trans_le (dF_nonneg _ _ _)) hκ hκM hW ht).mono h𝒟 le_rfl
  refine (a1.add ((A.isSplitPotential_rem hRX hγr hSb hle h1 h2 hκ hκM hW ht h𝒟 hNu).const_mul (-1))).mono subset_rfl (le_of_eq ?_)
  rw [norm_neg, norm_one, one_mul]

/-- **The potentials of `𝔚` are read through a splitting**, with the small factor `ρ⁻¹` if the fields `φ + sδ`, `|s| < ρ`, are in the domain (the lemma of Schwarz). -/
theorem isSplitPotential_chg {ρ : ℝ} (hρ : 1 < ρ) :
    IsSplitPotential G D₁ (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) {y | ∀ s : ℂ, ‖s‖ < ρ → y.line s ∈ 𝒟} (A.chgPot Sb comp Yc Y Nu)
      (2 * (A.cutBound (-1) κ t (A.cubes.linSize Y) + (A.cutBound ℓ₀ κ t (A.cubes.linSize Y) + bu)) / ρ) := by
  have h3 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  refine (((A.isSplitPotential_ker hRX hγr hSb hle h1 h2 hκ hκM hW ht h𝒟 hNu).schwarz (s₁ := -1) (by rwa [h3])).const_mul (-1)).mono subset_rfl (le_of_eq ?_)
  rw [h3, one_mul, mul_one]

end Split

/-- **The value of the potentials of `𝔚`**: where the uncut potentials are those of quadruples `Ψ_ι` and matrices `u_ι`, they are the potentials of the change of the weights
for the outer field `φ - δ` and its change `δ`. -/
theorem chgPot_eq {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb)) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {y : SplitArgs N (TT)} (hΦ : A.AdmOn Y y.quad) {Ψ : A.outerI Sb → Quad (TT) N}
    {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : A.IsUncut Sb Yc Y y.quad Ψ u ε η)
    (h0 : Nu (y.line 0) = A.uncutPot Sb comp Yc Y y.quad Ψ u (y.line 0).φ) (h1 : Nu (y.line (-1)) = A.uncutPot Sb comp Yc Y y.quad Ψ u (y.line (-1)).φ) :
    A.chgPot Sb comp Yc Y Nu y = A.changePot Sb comp Yc Y Ψ u (y.φ - y.δ) y.δ := by
  have e0 : (y.line 0).φ = y.φ := by
    change y.φ + (0 : ℂ) • y.δ = _
    rw [zero_smul, add_zero]
  have e1 : (y.line (-1)).φ = y.φ - y.δ := by
    change y.φ + (-1 : ℂ) • y.δ = _
    rw [neg_one_smul, sub_eq_add_neg]
  rw [A.changePot_eq hb hcx hε hη0 hη1 hΦ h, sub_add_cancel, A.linPair_weightData_eq hb hγr hSb hcx hε hη0 hη1 hΦ h, A.linPair_weightData_eq hb hγr hSb hcx hε hη0 hη1 hΦ h]
  unfold chgPot kerPot remPot
  rw [h0, h1, e0, e1]
  change -1 * (A.cutPot Sb (fun _ => ()) (fun _ => ∅) Y y.quad _ + -1 * (A.cutPot Sb comp Yc Y y.quad _ + _) -
    (A.cutPot Sb (fun _ => ()) (fun _ => ∅) Y y.quad _ + -1 * (A.cutPot Sb comp Yc Y y.quad _ + _))) = _
  ring

end WalkFamilies.ActStep

namespace WilsonLoop

variable {j : ℕ} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j} {P : Type*}

/-- **The terms `ℜ(X)` and `𝔚(X)` are parts of a boundary term**: the sum over the domains `Y` with `Y' = X` of potentials which are read through a splitting. -/
theorem isReadPart_remainderTerm (hGc : IsClosed G.mats) (hg : 0 < g) (H : CubeGrid (SequenceAverages.N0 (TT))) (X : Finset H.Idx)
    {D₁ D₂ : Finset A.cubes.Idx → Set (Site (SequenceAverages.N0 (TT)))} {𝒟 : Finset A.cubes.Idx → ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (SplitArgs N (TT))}
    {V : Finset A.cubes.Idx → ScaleForms N (SequenceAverages.N0 (TT)) → P → SplitArgs N (TT) → ℂ} {b : Finset A.cubes.Idx → ℝ}
    (hV : ∀ Y ∈ domains A.cubes.num, CubeGrid.activityCentre A.cubes H Y = X → ∀ f p, IsSplitPotential G (D₁ Y) (D₂ Y) (𝒟 Y f p) (V Y f p) (b Y))
    {Y₀ W : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))} {An : Finset (Site (SequenceAverages.N0 (TT)))}
    (hD : ∀ Y ∈ domains A.cubes.num, CubeGrid.activityCentre A.cubes H Y = X → (∀ y ∈ D₁ Y, y ∈ Y₀ ∩ W) ∧ (∀ y ∈ D₂ Y, y ∈ Y₀ ∩ W) ∧
      ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ D₂ Y → fineRec hmw hC b ∈ Rb i) :
    IsReadPart (Y := Y₀) (P := P) G W Rb An
      (fun f p => {t | ∀ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes H Y = X),
        t ∈ sysDat G Y₀ W (SplitSys A g ϑ Sc Tc Bo i (𝒟 Y)) (PairConcrete.aC (TT)) f p})
      (fun f p t => ∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes H Y = X),
        sysPart G Y₀ W (SplitSys A g ϑ Sc Tc Bo i (𝒟 Y)) (PairConcrete.aC (TT)) (splitSysE (V Y)) f p t)
      (∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes H Y = X), b Y) :=
  IsReadPart.sum _ fun Y hY => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hY
    obtain ⟨h3, h4, h5⟩ := hD Y h1 h2
    exact (isReadPart_ofSplit hGc hg (hV Y h1 h2) h3 h4 h5).1

end WilsonLoop

end CoreLean

end
