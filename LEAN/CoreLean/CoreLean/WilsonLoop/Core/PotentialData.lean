module

public import CoreLean.WilsonLoop.Core.FinerPotentials
public import CoreLean.RemRowsLocal

/-!
# The potentials read the function `A` in their domain

`prop:cauchy-potentials`(iv) and `prop:r-potentials`(ii) (Core, `BALABAN_CORE.tex`): the form `𝓗°(s)` with the centre `X`
and the parameters of the cubes of `Z` reads the function `A` at the bonds with both ends in `X ∪ Z` only
(`rowsQ_local`), so that the potential of a set `Y` reads it at the bonds in `Y`.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ}
  {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)} {X Y Z : Finset (scaleGrid S n).Idx}

/-- The form with parameters reads `A` at the bonds of `T^{(n)}` in `X ∪ Z`. -/
theorem rangedField_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (q : Quad (TT) N) (hA : ∀ μ z, levelPoint S n z ∈ gset S n (X ∪ Z) → levelPoint S n (z + unit _ μ) ∈ gset S n (X ∪ Z) →
      A₁ μ z = A₂ μ z) (p : (scaleGrid S n).Idx → ℂ) :
    rangedField O q g A₁ X Z p = rangedField O q g A₂ X Z p := by
  have e : centreYc S n mw hmw' hC (gT X) ∪ ⋃ c ∈ ((gT Z : Finset (Tor (ellT (TT).L (TT).mT))) : Set _),
      cell (piSide (S := TT) S.mM n) c = gset S n (X ∪ Z) := by
    rw [gset_eq_gcells, gcells_union, Finset.set_biUnion_union]
    rfl
  have h := rowsQ_local S n mw hmw' hC hj hlev O.hD h3L hR8 hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc) rM g
    (m := S.mM) (Yc := centreYc S n mw hmw' hC (gT X)) (σ := gT Z) q.U q.U (fun _ _ _ _ => rfl) A₁ A₂
    (fun μ z hz hz' => hA μ z (e ▸ hz) (e ▸ hz')) q q rfl rfl
  unfold rangedField rangedFieldOf centreField
  rw [h]

/-- **The potential of `Y` is a function of `A` on the bonds in `Y`.** -/
theorem constituentPot_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z)
    {ι : Type*} (T : Finset ι) (c : ι → StepConstituent N S n) :
    constituentPot O q g A₁ T c Y = constituentPot O q g A₂ T c Y := by
  rw [constituentPot_filter (T := T) (A := A₁) q, constituentPot_filter (T := T) (A := A₂) q]
  unfold constituentPot
  have h : ∀ i ∈ T.filter (fun i => (c i).X ⊆ Y), (c i).fn O q g A₁ Y = (c i).fn O q g A₂ Y := fun i hi => by
    have hX := (Finset.mem_filter.1 hi).2
    funext s
    refine congrArg (c i).K (rangedField_congr_data h3L hR8 hlev q (fun μ z hz hz' => ?_) _)
    rw [Finset.union_sdiff_of_subset hX] at hz hz'
    exact hA μ z hz hz'
  unfold rangedPotential
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (fun F => _ • term (E := ℂ) Finset.univ.toList σ F 0) (h i hi)

/-- **`prop:r-potentials`(ii)**: `𝐕_𝐑(Y; A)` is a function of `A` on the bonds in `Y`. -/
theorem finerPot_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z)
    (V : Config N (SequenceAverages.N0 S)) (T : Finset (FinerIdx hj.le))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) :
    finerPot O q g A₁ V T f hT Y = finerPot O q g A₂ V T f hT Y :=
  constituentPot_congr_data h3L hR8 hlev q hA _ _

end CoreLean.WilsonLoop

end
