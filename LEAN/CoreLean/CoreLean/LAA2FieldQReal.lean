module

public import CoreLean.LAFieldQBounds
public import CoreLean.LAIVBox
public import CoreLean.LAConsKinds
public import CoreLean.LAA2FieldUniformReal

@[expose] public section

/-! # The field of a lift with the bounds of `eq:direct-field` at the real part

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": the field
`𝓗 = 𝓗°(q; s; a)` satisfies the first three bounds of `eq:direct-field`, which Corollary `cor:direct-terms` forms with
the real part `U` of the representative, "by Lemma `lem:step-field`(ii) and (iii)". `fieldQ_fieldBounds_real` is
`fieldQ_fieldBounds` with the bounds with respect to the real part `U` of the configuration `𝐔 = e^{ia₀v₁}U` of the
quadruple, and with `2η` (`fieldBounds_uniform_real`), read at any configuration which agrees with `U` on the bonds of
`X` (`FieldBounds.congr_config`).
`KDirect_fieldQ_analyticAt`: with the restriction of the pair to the domain `X` of a term a representative of
`𝔘^c_j(X; ½α₀, ½α₁)` whose real part agrees with `U` on the bonds of `X`, the function `𝖪_𝔠 ∘ P` of the constituent of
the first kind is holomorphic at the field of every lift (`KDirectP_analyticAt`, Corollary `cor:direct-terms`(i)).
`pairRep_form_bounds`: the bounds of the form `A'` of the representative (`PairSpaceRep.form_sup`, `form_grad`) at the
bonds and at the plaquettes of `X` are those `lem:step-field`(iii) asks for.
* `fieldQ_fieldBounds_real`, `pairRep_form_bounds`, `KDirect_fieldQ_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The field of a lift has the bounds `eq:direct-field` with respect to the real part `U` of the configuration**
(`fieldQ_fieldBounds` with `fieldBounds_uniform_real`): the number is `2η`. -/
theorem fieldQ_fieldBounds_real {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    {X : Set (Tor (ellT (TT).L (TT).mT))} {i : ℕ}
    (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ i + 2) < SequenceAverages.N0 (TT))
    (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    {Ub : Config N (SequenceAverages.N0 (TT))}
    (hUb : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet (TT) X) μ → U μ x = Ub μ x)
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hs : ∀ c, ‖s c‖ < Real.exp κ₁)
    (hU : U.IsGaugeField) (hβ1 : β ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hA1 : ∀ μ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k i * ‖v.1 μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k i ^ 2 * ‖Dfw ((a0 (TT) : ℝ) : ℂ) U κ (v.1 μ) y‖ ≤ α) :
    (∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s μ x ∈
      G.lieC) ∧
    RetainedSmallField.FieldBounds (TT) X i Ub β (2 * η)
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s) := by
  have hσ : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := by
    rw [← centreSigma0_coe S n mw hmw' hC hmn C]
    exact_mod_cast finT_sub σ'
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  have hFB := fieldBounds_uniform_real hG hPF hC₁₉ hL h27 hθ hr (finT σ') hσ U (restrLift σ' s) v hv hskew hadm
    (fun c => hs _) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) (fun c => rowsProj_mem hG _ _) h𝔟s hlayer hBb0 hBb
    hc1 hL9 hβ hN hj hAd hU hβ1 hα0 hα hN4 hA1 hA2
  refine ⟨fun μ x => ?_, ?_⟩
  · unfold fieldQ
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))
  · have h2η : 2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb) ≤ 2 * η := by
      linarith only [hη]
    exact (⟨hFB.sup.trans h2η, hFB.grad.trans h2η, hFB.holder.trans h2η⟩ :
      RetainedSmallField.FieldBounds (TT) X i U β (2 * η) _).congr_config hN4 hUb

/-- **The form and the real part of a representative of the pair space bound the form of a quadruple which agrees
with them on the bonds of `X`**: `a_j|A| ⩽ α₁` at the bonds of `X` and `a_j²|∇_UA| ⩽ α₁` at the plaquettes of `X`
(`PairSpaceRep.form_sup`, `PairSpaceRep.form_grad`, `le_supOn`). -/
theorem pairRep_form_bounds {hG : G.LieInput} {Q : RetainedSmallField.PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : RetainedSmallField.PairOn (N := N) S X}
    {Urep : SupportedConfig S (RetainedSmallField.fineSet S X) N} {A'rep : RetainedSmallField.XBonds S X → Mat}
    (hq : RetainedSmallField.PairSpaceRep Q j X α₀ α₁ γ₀ q Urep A'rep) {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X) Urep μ x)
    (hAX : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      A μ x = RetainedSmallField.formValue S X A'rep μ x) :
    (∀ μ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ μ ∈ RetainedSmallField.fineSet S X →
      sp S.L S.k j * ‖A μ y‖ ≤ α₁) ∧
    (∀ μ κ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ κ ∈ RetainedSmallField.fineSet S X →
      y + unit _ μ ∈ RetainedSmallField.fineSet S X → y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet S X →
      sp S.L S.k j ^ 2 * ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U κ (A μ) y‖ ≤ α₁) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  refine ⟨fun μ y hy hy' => ?_, fun μ κ y h1 h2 h3 h4 => ?_⟩
  · rw [hAX μ y ⟨hy, hy'⟩]
    have hle : ‖RetainedSmallField.formValue S X A'rep μ y‖ ≤
        RetainedSmallField.sup1On S X (RetainedSmallField.formValue S X A'rep) :=
      RetainedSmallField.le_supOn (P := fun r : Fin 4 × Site (SequenceAverages.N0 S) =>
        r.2 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) r.1)
        (f := fun r => ‖RetainedSmallField.formValue S X A'rep r.1 r.2‖) (a := (μ, y)) ⟨hy, hy'⟩
    exact (mul_le_mul_of_nonneg_left hle hsp.le).trans hq.form_sup
  · have e : Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U κ (A μ) y = Transports.gradU (PairConcrete.aC S)
        (supportedConfigValue S (RetainedSmallField.fineSet S X) Urep) (RetainedSmallField.formValue S X A'rep)
        (κ, μ) y := by
      simp only [Transports.gradU, Dfw, hUU κ y ⟨h1, h2⟩, hAX μ y ⟨h1, h3⟩, hAX μ (y + unit _ κ) ⟨h2, h4⟩]
    rw [e]
    have hle := RetainedSmallField.le_supOn (P := fun r : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (RetainedSmallField.fineSet S X) r.1 r.2.1 r.2.2)
      (f := fun r => ‖Transports.gradU (PairConcrete.aC S) (supportedConfigValue S (RetainedSmallField.fineSet S X) Urep)
        (RetainedSmallField.formValue S X A'rep) (r.1, r.2.1) r.2.2‖) (a := (κ, μ, y)) ⟨h1, h2, h3, h4⟩
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans hq.form_grad

/-- **The functions of the constituents of the first kind are holomorphic at the fields of the lifts**: the proof of
`prop:localised-action`, "The constituents of the first two kinds": the pair of `q`, restricted to the domain `X` of the
term, is a representative of `𝔘^c_j(X; ½α₀, ½α₁)` with the real part `U_X` and the form `A'`, the quadruple
`(e^{ia₀v₁}U, …)` agrees with it on the bonds of `X` (`U = U_X`, `v₁ = A'`; `pairRep_form_bounds`, `½α₁ ⩽ 1/88`), the field `𝓗°(q; s; a)` satisfies the first three bounds of `eq:direct-field` with
respect to `U` with `2η < h` (`fieldQ_fieldBounds_real`, `lem:step-field`(ii), (iii); the transports of the
configuration of the quadruple bounded by `moved_hol_le_two`), and by Corollary
`cor:direct-terms`(i) `𝖪_𝔠 ∘ P` is holomorphic there (`KDirectP_analyticAt`). -/
theorem KDirect_fieldQ_analyticAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hjk : j ≤ S.k)
    {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : RetainedSmallField.RegularTerms Q j α₀ α₁ E₀ κ) (hX : RetainedSmallField.IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (i : RetainedSmallField.GIdx S n)
    (hζ : RetainedSmallField.ZetaBounds S X j c (RetainedSmallField.zetaSite i))
    {q : RetainedSmallField.PairOn (N := N) S X} {Urep : SupportedConfig S (RetainedSmallField.fineSet S X) N}
    {A'rep : RetainedSmallField.XBonds S X → Mat}
    (hq : RetainedSmallField.PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q Urep A'rep) (hα₁88 : α₁ / 2 ≤ 1 / 88)
    (hAX : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      v.1 μ x = RetainedSmallField.formValue S X A'rep μ x)
    (hN2 : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) (hβd : 0 ≤ Q.βd) (hββ : β = Q.βd)
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X) Urep μ x)
    (hηh : 2 * η < h)
    (p : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hp : ∀ c, ‖p c‖ < Real.exp κ₁) :
    AnalyticAt ℂ (fun H => RetainedSmallField.KDirect (n := n) hG T.E z i q (RetainedSmallField.formProj hG H))
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p) ∧
    (∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p μ x ∈
      G.lieC) ∧
    RetainedSmallField.FieldBounds S X j U Q.βd (2 * η)
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p) := by
  have hU : U.IsGaugeField := fun μ x => G.unitary _ (hUG μ x)
  obtain ⟨hA1, hA2⟩ := pairRep_form_bounds S hq hUU hAX
  have hα0 : 0 ≤ α₁ / 2 := by linarith only [hα₁]
  have hN : 4 * (TT).L ^ j < SequenceAverages.N0 (TT) := by omega
  have hAd := RetainedSmallField.moved_hol_le_two (S := TT) (X := X) (i := j) hU hα0 hα₁88 hA1
  obtain ⟨hlie, hF⟩ := fieldQ_fieldBounds_real S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v A
    hPF hv hskew σ' hadm h𝔟s hC₁₉ hL h27 hθ hr hlayer hBb0 hBb hc1 hL9 hβ hN hN4 hj hAd hη
    (Ub := U) (fun _ _ _ => rfl) p hp hU hβ1 hα0 hα₁88 hA1 hA2
  have hη0 : 0 ≤ 2 * η := by
    have h1 : 0 ≤ 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb := by positivity
    linarith only [h1, hη]
  subst hββ
  exact ⟨RetainedSmallField.KDirectP_analyticAt hDT Q hSL hSame hϱ hM' hjk hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα i hζ hq
    hN2 hN4 hβd hUG hUU hη0 hηh hlie ⟨hF.sup, hF.grad, hF.holder⟩, hlie, ⟨hF.sup, hF.grad, hF.holder⟩⟩

end RetainedUnit
end CoreLean
