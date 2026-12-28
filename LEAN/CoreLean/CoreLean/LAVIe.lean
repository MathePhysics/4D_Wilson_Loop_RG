module

public import CoreLean.DPA1
public import CoreLean.LACritQuad
public import CoreLean.LAPairRepInst

@[expose] public section

/-! # `prop:localised-action`(vi), the quadruple of the pair

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "the quadruples": "By Lemma `lem:argument-admissible`(ii), with
the old sequence as both of its sequences, `Y^♯ ≔ Y`, and the numbers `t`, `n'`, and `γ'₀` [...], the quadruple
`q ≔ (𝐔, K, ψ, p'')` of the pair, with the form `p''` of Lemma `lem:argument-admissible`, is admissible for `𝔔_{ΓX}` on
`Y`. It takes the place of the quadruple `q₁` of the kind (b)."

The potential is formed at the quadruple `repQuad` of the restriction of the pair to `Y^♯` (the set `Y` of the core):
its configuration is `e^{ia₀A'}U` on the bonds of `Y^♯`, and its last entry is `p''` at the interior bonds of `Y^♯` and
`0` elsewhere, as is the last entry of the quadruple of `lem:argument-admissible`(ii); the two agree on `Y^♯`
(`Ds2_D0_interior`: `D^*_UK` and `D_Uψ` at an interior bond read `U` on the bonds of the set), and admissibility for
`𝔔_X` depends on the quadruple on the set only (`admissible_QXT_eqOn`); `𝔔_{ΓX}` lies in `𝔔_X` (`qGam'_sub_qY`).
* `admissible_QXT_of_QGamXT`, `repQuad_admissible_of_argument`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Admissibility for `𝔔_{ΓX}` implies admissibility for `𝔔_X`.** -/
theorem admissible_QXT_of_QGamXT {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (T.IsWide ΩD)] {RW : ℕ} (G : GaugeGroup N)
    {ccube cE cGam cGam' γ β : ℝ} {RX n : ℕ} (h12 : cGam' ≤ cE) (h3 : cE ≤ ccube)
    {Y : Set (Site (SequenceAverages.N0 T))} {Φ : Quad T N}
    (h : WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β) Y Φ) :
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Y Φ :=
  fun q r hq hr hY =>
  ⟨qGam'_sub_qY G h12 h3 q r (h q r hq hr hY).1, (h q r hq hr hY).2⟩

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The quadruple of the restriction of the pair to `Y^♯` is admissible on `Y^♯`** (see the module
documentation). -/
theorem repQuad_admissible_of_argument {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} {hD : GridDirichlet (TT) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} (G : GaugeGroup N)
    {ccube cE cGam cGam' γ β : ℝ} {RX : ℕ} (h12 : cGam' ≤ cE) (h3 : cE ≤ ccube)
    {Ysh : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))} (hWs : IsWalkSupport S n mw RW ΩD W)
    (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (q : RetainedSmallField.PairOn (N := N) S Ysh) (Ux : SupportedConfig S (RetainedSmallField.fineSet S Ysh) N)
    (Ax : RetainedSmallField.XBonds S Ysh → Mat) (hUx : ∀ b, Ux b = U b.val.1 b.val.2)
    (hAx : ∀ b, Ax b = A' b.val.1 b.val.2) (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b)
    (h : WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' γ β)
      (RetainedSmallField.fineSet S Ysh)
      (⟨moveC U (aC S • A'), K, ψ, fun μ x =>
        if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (Ysh ∩ latSupport S W)) μ x then
          p μ x + (Ds2 (aC S) U K μ x - Ds2 (aC S) (moveC U (aC S • A')) K μ x) +
            (D0 (aC S) U ψ μ x - D0 (aC S) (moveC U (aC S • A')) ψ μ x)
        else 0⟩ : Quad (TT) N)) :
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (RetainedSmallField.fineSet S Ysh)
      (repQuad S n mw hmw' hC q Ux K ψ p) := by
  -- the configurations agree on the bonds of `Y^♯`
  have hcfg : ∀ μ y, y ∈ RetainedSmallField.fineSet S Ysh → y + unit _ μ ∈ RetainedSmallField.fineSet S Ysh →
      RetainedSmallField.pairConfig S q μ y = moveC U (aC S • A') μ y := fun μ y h0 h1 => by
    have hbd : (μ, y) ∈ supportBondSet S (RetainedSmallField.fineSet S Ysh) := ⟨h0, h1⟩
    show supportedConfigValue S (RetainedSmallField.fineSet S Ysh) q.1 μ y = _
    rw [RetainedSmallField.configValue_on S q.1 hbd, hrep, hAx, hUx]
    show expU ((Complex.I * aC S) • A' μ y) * U μ y = expU (Complex.I • (aC S • A' μ y)) * U μ y
    rw [mul_smul]
  have hUx' : ∀ μ y, y ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Ysh) μ →
      supportedConfigValue S (RetainedSmallField.fineSet S Ysh) Ux μ y = U μ y := fun μ y hy => by
    rw [RetainedSmallField.configValue_on S Ux hy]; exact hUx _
  have hq' : ∀ μ y, y ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Ysh) μ →
      RetainedSmallField.pairConfig S q μ y = moveC U (aC S • A') μ y := fun μ y hy => hcfg μ y hy.1 hy.2
  refine fun c r hc hr hsub => admissible_QXT_eqOn (Φ' := repQuad S n mw hmw' hC q Ux K ψ p) G ccube cE RX γ β
    ((admissible_QXT_of_QGamXT G h12 h3 h).mono hsub)
    ⟨fun _ _ => rfl, fun μ y hy hy' => ⟨hcfg μ y (hsub hy) (hsub hy'), ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩ c r hc hr
    Set.Subset.rfl
  show (if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Ysh) μ y then
      p μ y + (Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Ysh) Ux) K μ y -
          Ds2 (aC S) (RetainedSmallField.pairConfig S q) K μ y) +
        (D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Ysh) Ux) ψ μ y -
          D0 (aC S) (RetainedSmallField.pairConfig S q) ψ μ y)
    else 0) = (if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (Ysh ∩ latSupport S W)) μ y then
      p μ y + (Ds2 (aC S) U K μ y - Ds2 (aC S) (moveC U (aC S • A')) K μ y) +
        (D0 (aC S) U ψ μ y - D0 (aC S) (moveC U (aC S • A')) ψ μ y)
    else 0)
  by_cases hI : RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Ysh) μ y
  · -- the star of a bond of the enlargement of a walk cube lies in `W`
    have hI' := interior_inter_latSupport hI (hWs.near_enl hc hr hy) (hWs.near_enl hc hr hy')
    rw [ite_eq_left hI, ite_eq_left hI']
    obtain ⟨e1, e2⟩ := RetainedSmallField.Ds2_D0_interior S hUx' hI K ψ
    obtain ⟨e3, e4⟩ := RetainedSmallField.Ds2_D0_interior S hq' hI K ψ
    rw [e1, e2, e3, e4]
  · have hI' : ¬ RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (Ysh ∩ latSupport S W)) μ y :=
      fun h' => hI (RetainedSmallField.interior_mono S
        (fun x (hz : x ∈ RetainedSmallField.fineSet S (Ysh ∩ latSupport S W)) => hz.1) h')
    rw [ite_eq_right hI, ite_eq_right hI']

end Inst

end RetainedUnit
end CoreLean

end
