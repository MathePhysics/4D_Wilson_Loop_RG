module

public import CoreLean.BoxData3
public import CoreLean.ChartLog
public import CoreLean.NearZoneReal

@[expose] public section

/-! # `lem:nested-boxes`: the data of the larger box on the smaller one, the top layer

BALABAN_CORE.tex (`959793639893`), `lem:nested-boxes`: "for the bonds `c` of the layers `i` of `𝐁_j(Z)`, let
`𝓡(B)(c) ≔ (1/i)log M^i(W^{Z'}_j(B))(c)`. (i) `𝓡(B)` is defined …, `𝓡(B)(c) = B(c)` for the bonds `c` of the layer `j` of
`𝐁_j(Z)`", with the proof: "Theorem `thm:background-field` on the support `Z'` … gives `𝓗(B)` and `w_B`, holomorphic in
`B`, and `W ≔ W^{Z'}_j(B) = (e^{ia₀𝓗(B)})^{w_B}` with `M^j(W)(c) = e^{iB(c)}` at the bonds of the layer `j` of `𝖲'_j`. …
A bond `c` of the layer `j` of `𝐁_j(Z)` is a bond of `T^{(j)}` in `Z`, hence a bond of the layer `j` of `𝖲'_j`, and
`𝓡(B)(c) = B(c)`, since `‖B(c)‖ < log 2` (Lemma `lem:logarithm`(i))."

The configuration `W = (e^{ia₀𝓗(B)})^{w_B}` of the chart of `Z'` (`zoneW`) has the data `e^{iB}` at the retained bonds of
`Z'` for every `B` of the polydisc of the chart (the clause of `RetainedSupportMovedMinimiserAt`). The data of `W` on the
smaller box are `𝓡(B)` (`nestR`) on the retained bonds of `Z`. A retained bond of `Z` of the scale `j` is a retained
layer bond of `Z'` with the same triple (`Ω_j(Z) ⊂ Ω_j(Z')`, `minimalDomain_mono_set`, and `Ω_{j+1} = ∅`), the averages
read the lattice only, and `log e^{iB(c)} = iB(c)` for `‖B(c)‖ < log 2` (`LogM_exp`, `principalLog_eq_LogM`):
`nestR_top`.
* `zoneW`, `zoneW_def`, `nestR`, `topBond`, `nestR_top`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`W^{Z'}_j(B) = (e^{ia₀𝓗(B)})^{w_B}`**, the configuration of the chart of `Z'`. -/
def zoneW {Q : PairSetting hG S} {Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) : Config N (SequenceAverages.N0 S) :=
  (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))).gauge (zoneGauge c' B)

open Classical in
/-- **`𝓡(B)(c) = (1/i)log M^i(W^{Z'}_j(B))(c)`** on the retained bonds of `Z` (`0` on the others). -/
def nestR {Q : PairSetting hG S} {Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c' : ZoneChart S Q Z' j hj) (Z : Set (Tor (ellT S.L S.mT))) (B : LBond (zoneT S Q Z' j hj) → Mat) :
    LBond (zoneT S Q Z j hj) → Mat :=
  fun cb => if cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))
    then (-Complex.I) • principalLog
      ((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat)
    else 0

/-- A bond of the layer `j` of `Z` is a bond of the layer `j` of `Z' ⊇ Z`. -/
lemma topBond_isLayer (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} (hZZ : Z ⊆ Z') {j : ℕ} (hj : j ≤ S.k)
    (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j) : IsLayerBond (zoneT S Q Z' j hj) cb.val := by
  obtain ⟨⟨i, y, μ⟩, h1, h2, h3, h4, h5⟩ := cb
  simp only [LBond.scale] at hsc
  subst hsc
  have hsub : (zoneT S Q Z i hj).Ω i ⊆ (zoneT S Q Z' i hj).Ω i := by
    show (if i ≤ i then minimalDomain S Q.P.m₁ Q.mc Z i else ∅) ⊆
      (if i ≤ i then minimalDomain S Q.P.m₁ Q.mc Z' i else ∅)
    rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl), ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
    exact minimalDomain_mono_set S Q.P.m₁ Q.mc hZZ i
  refine ⟨h1, h2, h3.imp (fun h => hsub h) (fun h => hsub h), ?_, ?_⟩
  · rw [zoneT_Ω_empty Q Z' hj (Nat.lt_succ_self i)]; exact fun h => h
  · rw [zoneT_Ω_empty Q Z' hj (Nat.lt_succ_self i)]; exact fun h => h

/-- The bond of the layer `j` of `Z'` with the triple of a bond of the layer `j` of `Z`. -/
def topBond (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} (hZZ : Z ⊆ Z') {j : ℕ} (hj : j ≤ S.k)
    (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j) : LBond (zoneT S Q Z' j hj) :=
  ⟨cb.val, topBond_isLayer Q hZZ hj cb hsc⟩

/-- A retained bond of `Z` is retained for `Z' ⊇ Z`. -/
lemma topBond_retained (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} (hZZ : Z ⊆ Z') {j : ℕ}
    (hj : j ≤ S.k) (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j)
    (hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))) :
    topBond Q hZZ hj cb hsc ∈
      retainedLayerBonds (zoneT S Q Z' j hj) ((zoneT S Q Z' j hj).ef '' ((zoneT S Q Z' j hj).ef ⁻¹' Z')) := by
  obtain ⟨⟨x₁, hx₁, e₁⟩, ⟨x₂, hx₂, e₂⟩⟩ := hcb
  exact ⟨⟨x₁, hZZ hx₁, e₁⟩, ⟨x₂, hZZ hx₂, e₂⟩⟩

/-- `zoneW` unfolded. -/
lemma zoneW_def (Q : PairSetting hG S) {Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj : j ≤ S.k)
    (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) :
    (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) =
      (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))).gauge (zoneGauge c' B) := rfl

/-- **`𝓡(B)(c) = B(c)` at the retained bonds of the layer `j` of `Z`** (see the module documentation). -/
theorem nestR_top (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} (hZZ : Z ⊆ Z') {j : ℕ} (hj : j ≤ S.k)
    (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) (hBr : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, B cb ∈ G.lieC) (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j)
    (hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)))
    (hlog : ‖B (topBond Q hZZ hj cb hsc)‖ < Real.log 2) :
    nestR c' Z B cb = B (topBond Q hZZ hj cb hsc) := by
  classical
  obtain ⟨-, -, hAll⟩ := c'.move
  obtain ⟨-, -, -, -, -, -, -, hdata, -⟩ := hAll B hBr hBl
  have hV0 := zoneV0_one (G := G) (hG := hG) S Q Z' hj
  have hd : layerData (zoneT S Q Z' j hj)
      ((zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))).gauge (zoneGauge c' B))
      (topBond Q hZZ hj cb hsc) = retainedBackgroundMovedData (zoneV0 S Q Z' j hj) B (topBond Q hZZ hj cb hsc) :=
    hdata (topBond Q hZZ hj cb hsc) (topBond_retained Q hZZ hj cb hsc hcb)
  rw [hV0] at hd
  have hl : layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
      expU (Complex.I • B (topBond Q hZZ hj cb hsc)) := by
    have e : layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
        layerData (zoneT S Q Z' j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj)))
          (topBond Q hZZ hj cb hsc) := rfl
    rw [e, zoneW_def]
    refine hd.trans ?_
    show expU (Complex.I • B (topBond Q hZZ hj cb hsc)) * 1 = _
    rw [mul_one]
  have hIB : ‖Complex.I • B (topBond Q hZZ hj cb hsc)‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hlog
  unfold nestR
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcb), hl]
  show (-Complex.I) • principalLog (NormedSpace.exp (Complex.I • B (topBond Q hZZ hj cb hsc))) = _
  rw [principalLog_eq_LogM (norm_exp_sub_one_lt_one hIB), LogM_exp hIB, smul_smul,
    show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]

end RetainedSmallField
end CoreLean

end
