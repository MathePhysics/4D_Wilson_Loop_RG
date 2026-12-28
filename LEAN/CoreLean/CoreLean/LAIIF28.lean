module

public import CoreLean.DPA1
public import CoreLean.LACritQuad
public import CoreLean.GridDG34
public import CoreLean.GridDG3
public import CoreLean.LARepMove
public import CoreLean.LAPairDef
public import CoreLean.SecondEntry25
public import CoreLean.PairTerms3
public import CoreLean.LAA2Final
public import CoreLean.LAIIF21
public import CoreLean.LAIIF27
public import CoreLean.LARepQuadPush

@[expose] public section

/-! # The inputs of `eq:potentials-transported` at representatives and charts

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps (l. 11620): the facts about the representatives
of a pair, their charts, and the critical quadruples which the steps (b) and (c) of the proof of
`eq:potentials-transported` use (`VspaceDef_grid_b`, `VspaceDef_grid_c`): the quadruples take their values in `𝔤^c`
(`repQuad_lieCQuad`, `critQuad_lieCQuad`), the admissibility of the moved quadruples (`adm_crit_move`, `adm_crit_mk`,
`adm_rep_move`, `space_adm_grid`), the holonomy bound in the side `π_n` (`hol_piSide`), the transports of the second
setting (`transportNL_mem_lieC`, `unitT_cases`, `goodConst_of_near`, `transT_chart`), the neighbourhoods `Y^{∼−k}` under
the grid map (`centre_tildeNeg_map`), and the correspondence of the quadruples (`quadCorr_crit`, `quadCorrR_rep`).
* `repQuad_lieCQuad`, `SpaceChoice.pair_mem_complexified`, `critQuad_lieCQuad`, `adm_crit_move`, `adm_crit_mk`,
  `hol_piSide`, `adm_rep_move`, `transportNL_mem_lieC`, `unitT_cases`, `goodConst_of_near`, `transT_chart`,
  `centre_tildeNeg_map`, `quadCorr_crit`, `quadCorrR_rep`, `space_adm_grid`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The forms of the quadruple `q₁` of a representative lie in `𝔤^c`** when the forms `K`, `ψ` of its second entry
take their values in `𝔤^c` at every place (`repQuad_restr_mem` without the restriction of the forms). -/
theorem repQuad_lieCQuad {G : GaugeGroup N} (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {Z : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z} (hqG : ∀ b, q.1 b ∈ G.complexified)
    {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier)
    {A' : RetainedSmallField.XBonds S Z → Matrix (Fin N) (Fin N) ℂ} (hA' : ∀ b, A' b ∈ G.lieC) {βd γ : ℝ} {j : ℕ}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hdiv : RetainedSmallField.DivergenceFormsOn S hG βd Z (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      j γ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (hK : ∀ μ ν x, K μ ν x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) :
    LieCQuad (S := WalkFamilies.walkSeq S n mw hmw' hC) G
      (RetainedSmallField.formValue S Z A', K, ψ, (repQuad S n mw hmw' hC q U K ψ p).p) := by
  have hUc : ∀ μ x, supportedConfigValue S (RetainedSmallField.fineSet S Z) U μ x ∈ G.complexified := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hComplex (hU _)
    · exact G.complexified.one_mem
  have hPc : ∀ μ x, RetainedSmallField.pairConfig S q μ x ∈ G.complexified := fun μ x =>
    RetainedSmallField.pairConfig_mem S hqG μ x
  refine ⟨fun μ x => ?_, fun μ ν x => hK μ ν x, fun x => hψ x, fun μ x => ?_⟩
  · show RetainedSmallField.formValue S Z A' μ x ∈ G.lieC
    unfold RetainedSmallField.formValue
    split_ifs with h
    · exact hA' _
    · exact (G.lieCSubmodule hG).zero_mem
  · show (if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x then
        p μ x + (Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) K μ x -
            Ds2 (aC S) (RetainedSmallField.pairConfig S q) K μ x) +
          (D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) ψ μ x -
            D0 (aC S) (RetainedSmallField.pairConfig S q) ψ μ x)
      else 0) ∈ G.lieC
    split_ifs with hI
    · have h1 := hdiv.p_mem μ x hI
      have h2 := Ds2_mem (aC S) hG hUc hK μ x
      have h3 := Ds2_mem (aC S) hG hPc hK μ x
      have h4 := WalkFamilies.Dfw_mem_lieC hG (aC S) hUc hψ μ x
      have h5 := WalkFamilies.Dfw_mem_lieC hG (aC S) hPc hψ μ x
      exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem h1 ((G.lieCSubmodule hG).sub_mem h2 h3))
        ((G.lieCSubmodule hG).sub_mem h4 h5)
    · exact (G.lieCSubmodule hG).zero_mem

/-- The configuration of a pair with a representative lies in `G^c` (`𝐔 = e^{ia₀A'}U`). -/
theorem SpaceChoice.pair_mem_complexified {G : GaugeGroup N} {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified)
    {S : SeqDom} {n : ℕ} {Q : RetainedSmallField.PairSetting hG S} {hn : n < S.k} {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R}
    {Yt Z : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z} {α₀ α₁ : ℝ}
    (c : SpaceChoice hG S n Q hn hmc hRS Yt q α₀ α₁) (b : RetainedSmallField.XBonds S Z) : q.1 b ∈ G.complexified := by
  rw [c.rep.rep b]
  refine G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • c.A'X b,
    (G.lieCSubmodule hG).smul_mem _ (c.rep.form_mem b), ?_⟩) (hComplex (c.rep.real_mem b))
  rw [mul_smul]

omit [NeZero N] in
/-- The critical quadruple `(0, 0, 0, p(𝐔))` has its forms in `𝔤^c` when the current of `𝐔` has. -/
lemma critQuad_lieCQuad {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} (W : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (hJ : ∀ μ x, current (aC S) hG U μ x ∈ G.lieC) :
    LieCQuad G ((0 : Form1 N (SequenceAverages.N0 S)), (0 : Form2 N (SequenceAverages.N0 S)),
      (0 : Form0 N (SequenceAverages.N0 S)), critP S hG W U) :=
  ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
    fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => by
      show critP S hG W U μ x ∈ G.lieC
      unfold critP
      split_ifs
      · exact hJ μ x
      · exact (G.lieCSubmodule hG).zero_mem⟩

section DPAForms

open RetainedSmallField

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ (WalkFamilies.walkSeq S n mw hmw' hC).mM} {hR : 12 * (WalkFamilies.walkSeq S n mw hmw' hC).L ≤ (WalkFamilies.walkSeq S n mw hmw' hC).R}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} {hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw' hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := (WalkFamilies.walkSeq S n mw hmw' hC)) (hM := hM) (hR := hR) (N := N)} {Yc : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}

omit [NeZero N] in
/-- The admissibility of `lem:domain-pair-admissible` in the form of the potentials: on `Y^{∼−k}` with the side
`π = L^{m_M+n}a₀` of the walk sequence, at the quadruple `(0, 0, 0, p)` moved to `U` (`critQuad_move`). -/
theorem adm_crit_move (k : ℕ)
    (h : WalkFamilies.Admissible hD RW 𝔔 ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) k Yc)
      ⟨U, 0, 0, fun μ x => if IsInteriorBond (WalkFamilies.walkSeq S n mw hmw' hC) ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' Yc) μ x then current (aC (WalkFamilies.walkSeq S n mw hmw' hC)) hG U μ x else 0⟩) :
    WalkFamilies.Admissible hD RW 𝔔 ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg (WalkFamilies.walkSeq S n mw hmw' hC) (piSide (S := (WalkFamilies.walkSeq S n mw hmw' hC)) S.mM n) k Yc)
      (Quad.move U ((0 : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))), (0 : Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))),
        (0 : Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))), critP (WalkFamilies.walkSeq S n mw hmw' hC) hG ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' Yc) U)) := by
  rw [critQuad_move, ← GridMaps.gridSide_eq_piSide]
  exact h

omit [NeZero N] in
/-- `adm_crit_move` at the quadruple `(U, 0, 0, p)`. -/
theorem adm_crit_mk (k : ℕ)
    (h : WalkFamilies.Admissible hD RW 𝔔 ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) k Yc)
      ⟨U, 0, 0, fun μ x => if IsInteriorBond (WalkFamilies.walkSeq S n mw hmw' hC) ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' Yc) μ x then current (aC (WalkFamilies.walkSeq S n mw hmw' hC)) hG U μ x else 0⟩) :
    WalkFamilies.Admissible hD RW 𝔔 ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg (WalkFamilies.walkSeq S n mw hmw' hC) (piSide (S := (WalkFamilies.walkSeq S n mw hmw' hC)) S.mM n) k Yc)
      ⟨U, 0, 0, critP (WalkFamilies.walkSeq S n mw hmw' hC) hG ((WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' Yc) U⟩ := by
  rw [← GridMaps.gridSide_eq_piSide]
  exact h

omit hG in
/-- The holonomy bound of `lem:domain-pair-admissible` on `Y^{∼−1}` in the form of the potentials, weakened to `2`
(`hol_bound_two`). -/
theorem hol_piSide
    (h : ∀ γ' : List (Bond (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))),
      (∀ b ∈ γ', (WalkFamilies.walkSeq S n mw hmw' hC).ef b.site ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Yc ∧
        (WalkFamilies.walkSeq S n mw hmw' hC).ef b.plus ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Yc) →
      γ'.length ≤ S.L ^ n → ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U.hol γ') Z‖ ≤ Real.exp (1 / 4) * ‖Z‖) :
    ∀ γ' : List (Bond (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))),
      (∀ b ∈ γ', b.site ∈ (WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg (WalkFamilies.walkSeq S n mw hmw' hC) (piSide (S := (WalkFamilies.walkSeq S n mw hmw' hC)) S.mM n) 1 Yc ∧
        b.plus ∈ (WalkFamilies.walkSeq S n mw hmw' hC).ef ⁻¹' tildeNeg (WalkFamilies.walkSeq S n mw hmw' hC) (piSide (S := (WalkFamilies.walkSeq S n mw hmw' hC)) S.mM n) 1 Yc) →
      γ'.length ≤ S.L ^ n → ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  intro γ' hγ hl Z
  rw [← GridMaps.gridSide_eq_piSide] at hγ
  exact RetainedSmallField.hol_bound_two (h γ' hγ hl Z)

end DPAForms

/-- **The admissibility of the quadruple of a representative on a region of sites of `Z^−`**, in the form `Quad.move`
(`repQuad_eq_move`). -/
theorem adm_rep_move (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ (WalkFamilies.walkSeq S n mw hmw' hC).mM}
    {hR : 12 * (WalkFamilies.walkSeq S n mw hmw' hC).L ≤ (WalkFamilies.walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} {hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw' hC) hM hR ΩD} [Fact (S.IsWide ΩD)]
    {RW : ℕ} {𝔔 : DomFamily (S := WalkFamilies.walkSeq S n mw hmw' hC) (hM := hM) (hR := hR) (N := N)}
    {Z : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z}
    {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N} {A' : RetainedSmallField.XBonds S Z → Matrix (Fin N) (Fin N) ℂ}
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    {W : Set (Site (SequenceAverages.N0 S))}
    (h : WalkFamilies.Admissible hD RW 𝔔 {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y}
      (repQuad S n mw hmw' hC q U K ψ p))
    (hW : W ⊆ {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y}) :
    WalkFamilies.Admissible hD RW 𝔔 W (Quad.move (S := WalkFamilies.walkSeq S n mw hmw' hC)
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      (RetainedSmallField.formValue S Z A', K, ψ, (repQuad S n mw hmw' hC q U K ψ p).p)) := by
  rw [← repQuad_eq_move S n mw hmw' hC q U A' hrep K ψ p]
  exact h.mono hW

end RetainedUnit

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp BlockFormDirichlet RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `τ_*A` has its values in `𝔤^c` when `A` has. -/
lemma transportNL_mem_lieC {G : WGrid} {Gg : GaugeGroup N} (hG : Gg.LieInput)
    {A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)} (hA : ∀ ν z, A ν z ∈ Gg.lieC) (ν : Fin 4) (z) :
    G.transportNL A ν z ∈ Gg.lieC := by
  show G.transportN A ν z ∈ Gg.lieC
  unfold transportN
  split_ifs
  · exact hA _ _
  · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG

omit [NeZero N] in
/-- A property of the values of `w` and of `1` holds at the values of the transported transformation. -/
lemma unitT_cases {G : WGrid} (w : Site (SequenceAverages.N0 G.T) → Matˣ) (P : Matˣ → Prop) (h1 : P 1)
    (hw : ∀ x, P (w x)) (y : Site (SequenceAverages.N0 G.T')) : P (G.unitT w y) := by
  unfold unitT GridMap.transport
  split_ifs
  · exact hw _
  · exact h1

/-- **`w'⁻¹w` is a constant of `lem:cube-terms`(v)** when `w`, `w'` are within `t ⩽ 1/128` of the identity with
logarithms in `i𝔤^c` (`grid_v_exp`, with the factor `1` in `G`). -/
lemma goodConst_of_near {Gg : GaugeGroup N} (hG : Gg.LieInput) {w w' : Matˣ} {t : ℝ} (ht : 128 * t ≤ 1)
    (hw : ‖(w : Mat) - 1‖ ≤ t) (hw' : ‖(w' : Mat) - 1‖ ≤ t) (hl : (-Complex.I) • LogM (w : Mat) ∈ Gg.lieC)
    (hl' : (-Complex.I) • LogM (w' : Mat) ∈ Gg.lieC) : RetainedSmallField.GoodConst Gg (w'⁻¹ * w) := by
  obtain ⟨μ, hμ, hμn, e⟩ := CoreLean.RetainedSmallField.chart_v_exp hG (by linarith only [ht]) hw hw' hl hl'
  exact ⟨1, μ, Gg.carrier.one_mem, hμ, by linarith only [ht, hμn], by rw [one_mul]; exact e⟩

omit [NeZero N] in
/-- `T' = vT_t` with `v = w'⁻¹w_t` and `T_t = w_t⁻¹(w'T')`. -/
lemma transT_chart {G : WGrid} (wt w' Tr' : Site (SequenceAverages.N0 G.T') → Matˣ) (x : Site (SequenceAverages.N0 G.T')) :
    Tr' x = ((w' x)⁻¹ * wt x) * G.transT wt (fun y => w' y * Tr' y) x := by
  unfold transT
  group

omit [NeZero N] in
/-- **The image of `Y^{∼−k}` is `τ(Y)^{∼−k}`, and `Y^{∼−k}` lies in `X̂`** (the argument of `admissible_tildeNeg_push`, for
every `k`): the cells of `Y` and of `τ(Y)` correspond (`cells_image`) and `tildeNeg_fine_map` carries `Y^{∼−k}`. -/
theorem centre_tildeNeg_map {G : WGrid} (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (G.S.mM + G.n)) (k : ℕ)
    (hR2 : 2 * ((2 * hZ + 1) * k + hZ) < SequenceAverages.N0 G.T)
    (hR2' : 2 * ((2 * hZ + 1) * k + hZ) < SequenceAverages.N0 G.T') :
    G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) k
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) k (centreYc G.S G.n G.mw G.hmw G.hC Y)) ∧
    G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) k (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X := by
  have hYX := ySites_X hR.marg11
  have hpos : 0 < piSide (S := G.T) G.S.mM G.n := by
    rw [piSide_eq_a0]; have := CoreLean.SequenceAverages.a0_pos G.T; have := pow_pos G.T.Lpos (G.S.mM + G.n); positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (G.S.mM + G.n)) := by have := G.T.Lpos; positivity
  have hp := ellT_eq_piSide G.T hmn
  have hA : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) k (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X :=
    fun x hx => hYX (mem_of_dist_tildeNeg G.T hpos hM hp hx (by rw [sub_self, norm_zero]; positivity))
  have hC : (↑Y : Set (Tor (ellT G.T.L G.T.mT))) ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) :=
    fun c hc => hR.lat c hc
  have hcells := cells_image hmM hmn hR.lat hR.deepP hsmP hsmP'
  have hside' : piSide (S := G.T') G.S'.mM G.n = piSide (S := G.T') G.S.mM G.n := by rw [hmM]
  have hC' : (↑(Y.image G.cellMap) : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆
      Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    exact G.cellMap_lat hvd hdN hdN' (hR.lat d hd) (hR.good d hd).2
  have hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) ↑(Y.image G.cellMap) =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) ↑Y) := by
    have e := hcells.symm
    rw [hside'] at e
    exact e
  have hAA' := G.tildeNeg_fine_map hZo hmn hmn' hvd hC hC' hYX hZZ k hR2 hR2'
  refine ⟨?_, hA⟩
  have e1 : centreYc G.S G.n G.mw G.hmw G.hC Y = cubesOf G.T (piSide (S := G.T) G.S.mM G.n) ↑Y := rfl
  rw [e1, hAA']
  unfold centreYc
  rw [hside']
  rfl

/-- **The critical quadruples of a configuration and of its transport correspond** (`cfgT_map`, `critP_map`). -/
theorem quadCorr_crit {G : WGrid} {Gg : GaugeGroup N} (hG : Gg.LieInput) {W : Set (Site (SequenceAverages.N0 G.T))}
    (hW : W ⊆ G.X) {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : W' = G.τ.map '' W)
    (C : Config N (SequenceAverages.N0 G.T))
    (hbox : ∀ x ∈ W, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X)
    {W₀ : Set (Tor (ellT G.T.L G.T.mT))} (hg : G.BgGood W₀ C) :
    G.QuadCorr W₀ (Quad.move C ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)),
        (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG W C))
      (Quad.move (G.cfgT C) ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')),
        (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG W' (G.cfgT C))) := by
  subst hW'
  rw [critQuad_move, critQuad_move]
  refine ⟨fun x hx => ?_, hg⟩
  exact ⟨fun μ => cfgT_map C hx μ, fun μ ν => rfl, rfl, fun μ => critP_map hG hW C (G.cfgT C)
    (fun y hy w hw => ⟨hbox y hy w hw, fun ν => cfgT_map C (hbox y hy w hw) ν⟩) hx μ⟩

/-- **The quadruples of a representative and of its transport correspond on the fine sites of `Z`** (`repQuad_push`),
in the form `Quad.move` (`repQuad_eq_move`). -/
theorem quadCorrR_rep {G : WGrid} {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') {q : PairOn (N := N) G.T X}
    (r : PairOn (N := N) G.T X)
    {A'₁ : XBonds G.S X → Mat} (hrep : ∀ b, q.1 b = expU ((Complex.I * PairConcrete.aC G.S) • A'₁ b) * r.1 b)
    {K : Form2 N (SequenceAverages.N0 G.T)} {ψ : Form0 N (SequenceAverages.N0 G.T)} {p : Form1 N (SequenceAverages.N0 G.T)}
    {U' : SupportedConfig G.S' (fineSet G.S' X') N} {A'₂ : XBonds G.S' X' → Mat}
    {K' : Form2 N (SequenceAverages.N0 G.T')} {ψ' : Form0 N (SequenceAverages.N0 G.T')}
    {p' : Form1 N (SequenceAverages.N0 G.T')} (hU' : U' = (pairPush hXX hXX' r).1)
    (hK' : K' = fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (hψ' : ψ' = G.τ.transport (fineSet G.T X) 0 ψ)
    (hp' : p' = fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)))
    (hrep' : ∀ b, (pairPush hXX hXX' q).1 b = expU ((Complex.I * PairConcrete.aC G.S') • A'₂ b) * U' b)
    {W₀ : Set (Tor (ellT G.T.L G.T.mT))} (hg : G.BgGood W₀ (Quad.move (S := G.T) (supportedConfigValue G.S (fineSet G.S X) r.1)
      (formValue G.S X A'₁, K, ψ, (repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p).p)).U) :
    G.QuadCorrR W₀ (fineSet G.T X)
      (Quad.move (S := G.T) (supportedConfigValue G.S (fineSet G.S X) r.1)
        (formValue G.S X A'₁, K, ψ, (repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p).p))
      (Quad.move (S := G.T') (supportedConfigValue G.S' (fineSet G.S' X') U')
        (formValue G.S' X' A'₂, K', ψ', (repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) U' K' ψ' p').p)) := by
  subst hU' hK' hψ' hp'
  have e1 : Quad.move (S := G.T) (supportedConfigValue G.S (fineSet G.S X) r.1)
      (formValue G.S X A'₁, K, ψ, (repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p).p) =
      repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p :=
    (repQuad_eq_move G.S G.n G.mw G.hmw G.hC q r.1 A'₁ hrep K ψ p).symm
  have e2 : Quad.move (S := G.T') (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1)
      (formValue G.S' X' A'₂, (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))), G.τ.transport (fineSet G.T X) 0 ψ,
        (repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) (pairPush hXX hXX' r).1
          (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (G.τ.transport (fineSet G.T X) 0 ψ)
          (fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)))).p) =
      repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) (pairPush hXX hXX' r).1
        (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (G.τ.transport (fineSet G.T X) 0 ψ)
        (fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ))) :=
    (repQuad_eq_move G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) _ A'₂ hrep' _ _ _).symm
  rw [e1] at hg ⊢
  rw [e2]
  refine ⟨fun x hx => ?_, hg⟩
  obtain ⟨h1, h2, h3⟩ := repQuad_push hXX hXX' q r K ψ p hx
  exact ⟨h1, fun hR => ⟨(h2 hR).1, (h2 hR).2, h3⟩⟩

/-- **The quadruple of a representative is admissible on the cells of `Y`** for the domains `𝔔` and `𝔔_X`
(`lem:space-admissible`, `space_admissible_T`, on the sites of `Z^−`, which contain the cells of `Y` by `Y^∼ ⊂ Z`,
`sites_sub_Zminus`), in the form of `VpairQ_grid_crit3R`. -/
theorem space_adm_grid {Gg : GaugeGroup N} (hG : Gg.LieInput) {G : WGrid} {Q : PairSetting hG G.S}
    {hmc : Q.mc ≤ G.S.mM} {hRS : 27 ≤ G.S.R} {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {q : PairOn (N := N) G.T Z} {αl₀ αl₁ : ℝ}
    (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁)
    (hL28 : 28 ≤ G.S.L) (hΩ2 : G.S.Ω (G.n + 2) = ∅) {RW : ℕ}
    (hRWM : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) {ccube cE cGam cGam' γ β : ℝ} {RX : ℕ}
    (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube) (hc48 : ccube ≤ 1 / 48)
    (hγ0 : 0 < γ) (hβp : 0 < β) (hββ : β = Q.βd) (hZΩ : Z ⊆ G.S.Ω (G.n + 1))
    (hZc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z) (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁)
    (hsa1 : 4 * (G.S.L : ℝ) ^ G.S.mM * Q.Br * αl₀ + 2 * αl₁ < G.S.L * cGam') (hsa2 : 7 * αl₀ < γ)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT G.S.L G.S.mT = Mz * sz)
    (haz : SequenceAverages.a0 G.S ≤ sz) (hYc : IsCubeUnion G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y))
    (hYZt : tilde G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ Z) :
    WalkFamilies.Admissible G.hD RW (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (G.T.ef ⁻¹' (⋃ y ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) y)) (Quad.move (S := G.T) (supportedConfigValue G.S (fineSet G.S Z) c.Ux) (formValue G.S Z c.A'X, c.K, c.ψ, (repQuad G.S G.n G.mw G.hmw G.hC q c.Ux c.K c.ψ c.p).p)) ∧
    WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX γ β) (G.T.ef ⁻¹' (⋃ y ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) y)) (Quad.move (S := G.T) (supportedConfigValue G.S (fineSet G.S Z) c.Ux) (formValue G.S Z c.A'X, c.K, c.ψ, (repQuad G.S G.n G.mw G.hmw G.hC q c.Ux c.K c.ψ c.p).p)) := by
  have hsaT := WalkFamilies.space_admissible_T Gg hG G.S G.n hL28 G.hn hΩ2 G.mw RW G.hmw hRWM G.hC G.hM G.hR G.hD
    ccube cE cGam cGam' γ β Q.βd RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp (le_of_eq hββ) Q.βd_lt_one Z hZΩ hZc αl₀ αl₁ αl₀
    Q.Br hαl₀ hαl₁ hαl₀ Q.one_le_Br hsa1 hsa2 q c.Ux c.A'X c.K c.ψ c.p c.rep.rep c.rep.real_mem c.boxesG
    c.rep.form_mem c.rep.form_sup c.rep.form_grad c.div c.skew
  have hZm := sites_sub_Zminus G.S hsz hMz hpz haz hYc hYZt
  exact ⟨adm_rep_move G.S G.n G.mw G.hmw G.hC c.rep.rep hsaT.1 hZm,
    adm_rep_move G.S G.n G.mw G.hmw G.hC c.rep.rep hsaT.2.1 hZm⟩

end WGrid
end GridMaps
end CoreLean
