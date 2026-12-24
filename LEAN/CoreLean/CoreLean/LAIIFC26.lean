module

public import CoreLean.LADirectFamily
public import CoreLean.LADirectCut
public import CoreLean.LAA2FieldQReal

@[expose] public section

/-! # The constituents of the first kind along a family of pairs, at the fields of the lifts

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": `KDirect_fieldQ_analyticAt` along a family of
pairs on the domain `X` of a term, jointly in the parameter and the field. For a family `e ↦ q(e)` with differentiable
coordinates on an open set `V` (those of the second entry at the interior bonds of `X` only, `LADirectCut`), with representatives of `𝔘^c_j(X; ½α₀, ½α₁)` of one real part `U_rep` which agrees with
`U` on the bonds of `X`, and a quadruple `(e^{ia₀v₁}U, …)` whose form has the bounds of `lem:step-field`(iii) at
`α ≤ 1/88` on `X`, the function `(e, 𝓗) ↦ 𝖪_𝔠(q(e); P𝓗)` is holomorphic at `(e₀, 𝓗°)` for `e₀ ∈ V` and the field
`𝓗°` of every lift: the field has the bounds `eq:direct-field` at `2η < h` (`fieldQ_fieldBounds_real`), the fields
near it those at `h/c` for some `c > 1` (`FieldBounds.of_near`), and `KDirect_family_analyticAt` applies.
* `KDirect_fieldQ_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`KDirectP_analyticAt` along a family of pairs**: with a field `H₀` with the bounds at `η < h`, the constituent
of the first kind is holomorphic jointly in the parameter and the field at `(e₀, H₀)`. -/
theorem KDirectP_family_analyticAt {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) (hDC : DirectTermsCut G hG R₀ P₀ a₆ c₁₅) {S : SeqDom} (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) {n : ℕ} (i : GIdx S n) (hζ : ZetaBounds S X j c (zetaSite i))
    {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (qf : Wp → PairOn (N := N) S X) {Vw : Set Wp} (hVw : IsOpen Vw)
    (hqf : ∀ e ∈ Vw, DifferentiableAt ℂ (fun e' => pairCoords S (cutSecond S X (qf e'))) e)
    {U : SupportedConfig S (fineSet S X) N}
    (hrepF : ∀ e ∈ Vw, ∃ A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ,
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf e) U A')
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hN4 : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) (hβd : 0 ≤ Q.βd)
    {Ub : Config N (SequenceAverages.N0 S)} (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (hUU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = supportedConfigValue S (fineSet S X) U μ x)
    {η : ℝ} (hη0 : 0 ≤ η) (hηh : η < h) {H₀ : Form1 N (SequenceAverages.N0 S)} (hH₀l : ∀ μ x, H₀ μ x ∈ G.lieC)
    (hF : FieldBounds S X j Ub Q.βd η H₀) {e₀ : Wp} (he₀ : e₀ ∈ Vw) :
    AnalyticAt ℂ (fun e : Wp × Form1 N (SequenceAverages.N0 S) =>
      KDirect (n := n) hG T.E z i (qf e.1) (formProj hG e.2)) (e₀, H₀) := by
  set K := fbConst S j Q.βd with hKdef
  set δ := (h - η) / 2 with hδ
  set cs := 2 * h / (h + η) with hcsd
  have hhη : 0 < h + η := by linarith
  have hcs : 1 < cs := by rw [hcsd, lt_div_iff₀ hhη]; linarith
  have hhcs : h / cs = η + δ := by rw [hcsd, hδ]; field_simp; ring
  have hP0 : formProj hG H₀ = H₀ := formProj_of_mem hG hH₀l
  have hcont : Continuous fun e : Wp × Form1 N (SequenceAverages.N0 S) => K * ‖formProj hG e.2 - H₀‖ :=
    continuous_const.mul ((((formProj hG).continuous.comp continuous_snd).sub
      (continuous_const (y := H₀))).norm)
  have hW : IsOpen ((Prod.fst ⁻¹' Vw) ∩ {e : Wp × Form1 N (SequenceAverages.N0 S) | K * ‖formProj hG e.2 - H₀‖ < δ}) :=
    (hVw.preimage continuous_fst).inter (isOpen_lt hcont (continuous_const (y := δ)))
  have hmem : (e₀, H₀) ∈ (Prod.fst ⁻¹' Vw) ∩
      {e : Wp × Form1 N (SequenceAverages.N0 S) | K * ‖formProj hG e.2 - H₀‖ < δ} := by
    refine ⟨he₀, ?_⟩
    show K * ‖formProj hG H₀ - H₀‖ < δ
    rw [hP0, sub_self, norm_zero, mul_zero, hδ]; linarith
  -- the bounds of the fields near `H₀`
  have hWF : ∀ e ∈ (Prod.fst ⁻¹' Vw) ∩ {e : Wp × Form1 N (SequenceAverages.N0 S) | K * ‖formProj hG e.2 - H₀‖ < δ},
      ∃ A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ, PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf e.1) U A' ∧
        FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (h / cs) (formProj hG e.2) := fun e he => by
    obtain ⟨A', hq⟩ := hrepF e.1 he.1
    refine ⟨A', hq, ?_⟩
    have h1 := FieldBounds.of_near (H' := formProj hG e.2) hUbG hβd hF
    have h2 : η + K * ‖formProj hG e.2 - H₀‖ ≤ h / cs := by
      rw [hhcs]; have : K * ‖formProj hG e.2 - H₀‖ < δ := he.2; linarith
    exact FieldBounds.congr_config hN4 hUU ⟨h1.sup.trans h2, h1.grad.trans h2, h1.holder.trans h2⟩
  have hhle : h / cs ≤ h := div_le_self hh.le hcs.le
  -- the constituent at the pairs with the second entry cut off
  refine (KDirect_family_analyticAt hDT Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα i hζ
    (fun e => cutSecond S X (qf e)) hN hcs hW (fun e he => hqf e.1 he.1)
    (fun e he => (hWF e he).elim fun A' h => ⟨U, A', h.1.cutSecond, h.2⟩) hmem).congr ?_
  filter_upwards [hW.mem_nhds hmem] with e he
  obtain ⟨A', hq, hFe⟩ := hWF e he
  exact (hDC S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα i hζ hN hq (formProj_mem hG e.2)
    ⟨hFe.sup.trans hhle, hFe.grad.trans hhle, hFe.holder.trans hhle⟩).symm

end RetainedSmallField

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The constituent of the first kind along a family of pairs is holomorphic at the fields of the lifts** (see the
module documentation). -/
theorem KDirect_fieldQ_family_analyticAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    {X : Set (Tor (ellT (TT).L (TT).mT))} {j : ℕ}
    (hN4 : 4 * ((TT).L ^ j + 2) < SequenceAverages.N0 (TT))
    (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (hβ1 : β ≤ 1)
    -- the inputs of `cor:direct-terms`(i)
    {R₀ : SeqDom} {P₀ : RetainedSmallField.DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ} (hDT : RetainedSmallField.DirectTermsI G hG R₀ P₀ a₆ c₁₅)
    (hDC : RetainedSmallField.DirectTermsCut G hG R₀ P₀ a₆ c₁₅)
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hjk : j ≤ S.k)
    {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : RetainedSmallField.RegularTerms Q j α₀ α₁ E₀ κ) (hX : RetainedSmallField.IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (i : RetainedSmallField.GIdx S n)
    (hζ : RetainedSmallField.ZetaBounds S X j c (RetainedSmallField.zetaSite i))
    -- the family of pairs on `X`, with representatives of the real part `Urep`
    {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (qf : Wp → RetainedSmallField.PairOn (N := N) S X) {Vw : Set Wp} (hVw : IsOpen Vw)
    (hqf : ∀ e ∈ Vw, DifferentiableAt ℂ (fun e' => RetainedSmallField.pairCoords S (RetainedSmallField.cutSecond S X (qf e'))) e)
    {Urep : SupportedConfig S (RetainedSmallField.fineSet S X) N}
    (hrepF : ∀ e ∈ Vw, ∃ A'rep : RetainedSmallField.XBonds S X → Mat,
      RetainedSmallField.PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf e) Urep A'rep)
    -- the form of the quadruple on `X`
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hA1 : ∀ μ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k j * ‖v.1 μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k j ^ 2 * ‖Dfw ((a0 (TT) : ℝ) : ℂ) U κ (v.1 μ) y‖ ≤ α)
    (hN2 : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) (hβd : 0 ≤ Q.βd) (hββ : β = Q.βd)
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X) Urep μ x)
    (hηh : 2 * η < h)
    (p : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hp : ∀ c, ‖p c‖ < Real.exp κ₁) {e₀ : Wp} (he₀ : e₀ ∈ Vw) :
    AnalyticAt ℂ (fun e : Wp × Form1 N (SequenceAverages.N0 S) =>
        RetainedSmallField.KDirect (n := n) hG T.E z i (qf e.1) (RetainedSmallField.formProj hG e.2))
      (e₀, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p) := by
  have hU : U.IsGaugeField := fun μ x => G.unitary _ (hUG μ x)
  have hN : 4 * (TT).L ^ j < SequenceAverages.N0 (TT) := by omega
  have hAd := RetainedSmallField.moved_hol_le_two (S := TT) (X := X) (i := j) hU hα0 hα hA1
  obtain ⟨hlie, hF⟩ := fieldQ_fieldBounds_real S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v A
    hPF hv hskew σ' hadm h𝔟s hC₁₉ hL h27 hθ hr hlayer hBb0 hBb hc1 hL9 hβ hN hN4 hj hAd hη
    (Ub := U) (fun _ _ _ => rfl) p hp hU hβ1 hα0 hα hA1 hA2
  have hη0 : 0 ≤ 2 * η := by
    have h1 : 0 ≤ 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb := by positivity
    linarith only [h1, hη]
  subst hββ
  exact RetainedSmallField.KDirectP_family_analyticAt hDT hDC Q hSL hSame hϱ hM' hjk hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα
    i hζ qf hVw hqf hrepF hN2 hN4 hβd hUG hUU hη0 hηh hlie ⟨hF.sup, hF.grad, hF.holder⟩ he₀

end RetainedUnit
end CoreLean
