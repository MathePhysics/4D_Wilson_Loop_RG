module

public import CoreLean.LACubeScaleSites
public import CoreLean.LAConsGood
public import CoreLean.WilsonLoop.Core.StepPoint
public import CoreLean.LACentres
public import CoreLean.LAOldConstituents
public import CoreLean.LACritKFamily

@[expose] public section

/-! # The hypotheses on the constituents at the background

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": for a constituent `𝔠` formed at
the background quadruple, `f_𝔠(s) = 𝖪_𝔠` at the field `𝓗°(q_b; s; a)` with the centre `Y_𝔠` "is holomorphic in `s` […]
and bounded […]. The field is read on a subset of the centre". `consGood_bg`: every constituent of `consK12 ∪ consK3`
satisfies `ConsGood` with its centre `consCc` (the cubes of `π_n` containing the image of a site of `X`, of `X'`, or of
`□₀`, `hatCells`):
* the first kind by `consGood_of_fieldBounds` with `X` the domain of the term at the scale `j` (`KDirectP_formP`, the
  sites of `X ⊂ Λ_j ⊂ Ω_j` having scales at least `j`), given the holomorphy of `𝖪_𝔠 ∘ P` at the fields with the bounds
  of a size `η₁` (`direct_term_bg`);
* the second kind by `consGood_of_analytic` (`KAction_formP_sites`, `KAction_analyticAt`);
* the third kind by `consGood_of_fieldBounds` with `X = □^{∼4}` at the scale `m` (`KCubeP_formP`, `cube4_scale_good`),
  given the holomorphy of `𝖪_□ ∘ P` at the fields with the bounds of a size `η₃` (`KCube_analytic_bg`);
with `η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟 ⩽ η₁, η₃` for a bound `B_𝔟` of `a_c‖𝔟(c)‖` on the rows (`fieldBounds_uniform`).
For `prop:localised-action`(iv), each constituent is moreover continuous in a parameter of the terms and the weights
(`ParamCont`) at the differences of the fields of its lifts: the first and the third kind by the same continuity at the
fields with the bounds (the second conjunct of `consGood_of_fieldBounds`), the second kind by
`KAction_param_continuous`.
* `consCc`, `consGood_bg`. -/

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

section Bg

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The centres of the constituents** (`def:constituents`): `X̂`, `X̂'`, `□̂₀`. -/
def consCc (hmn : S.mM + n ≤ (TT).mT + (TT).k) :
    RetainedSmallField.ConsIdx S n → Finset (Tor (ellT (TT).L (TT).mT))
  | .inl (.triple _ X _, _) => hatCells S n mw hmw' hC hmn X
  | .inl (.pair j z, _) => hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)
  | .inr ⟨m, k⟩ => hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)

/-- The scale of the walk sequence at a site of `Ω_j`, `j ⩽ n`, is at least `j`. -/
theorem le_sc_walk {j : ℕ} (hjn : j ≤ n) {x : Site (SequenceAverages.N0 (TT))} (hx : S.ef x ∈ S.Ω j) :
    j ≤ ((TT).toDomSeq).sc x := by
  have h : (TT).ef x ∈ (TT).Ω j := by
    show S.ef x ∈ (if j ≤ n then S.Ω j else ∅)
    rw [if_pos hjn]; exact hx
  rw [← SeqDom.mem_toDomSeq_Ω] at h
  exact (Blocks.DomSeq.mem_iff _ x j).1 h

/-- **The hypotheses on the constituents at the background** (see the module documentation). -/
theorem consGood_bg {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U' v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A c ∈ G.lieC)
    (h𝔟s : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
        (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A)) ≤ c₁₂)
    -- the background and the numbers of `fieldBounds_uniform`
    {U₀ : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U' v).U = U₀) (hU₀G : ∀ μ x, U₀ μ x ∈ G.carrier)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      c.val.ac * ‖rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    -- the old terms
    (Q : RetainedSmallField.PairSetting hG S) (OD : RetainedSmallField.OldTermData S n)
    (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βs : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L)
    (T : Finset (RetainedSmallField.OldTerm S)) (hT : ∀ τ ∈ T, τ.Mem OD)
    -- the holomorphy of the constituents at the fields with bounds
    {η₁ η₃ α₀ α₁ E₀ κ : ℝ} {𝔡 : ∀ j : ℕ, RetainedSmallField.TermDomain Q j α₀ α₁}
    (hη₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁)
    (hη₃ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₃)
    (hA1 : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 S)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds S X j U₀ β η₁ H₀ →
      AnalyticAt ℂ (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U₀ hc Θc (.inl (.triple j X z, i))) H₀ ∧
      RetainedSmallField.ParamCont 𝔡 E₀ κ
        (fun E' β' => RetainedSmallField.consKf (S := S) hG Q OD E' β' cZ U₀ hc Θc (.inl (.triple j X z, i))) H₀)
    (hA3 : ∀ x : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      1 ≤ (x.1 : ℕ) → (∃ y, RetainedSmallField.zetaSite (S := S) (n := n) (some ⟨x.1, x.2⟩) y ≠ 0) →
      ∀ H₀ : Form1 N (SequenceAverages.N0 S), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S x.1 x.2.1) x.1 U₀ β η₃ H₀ →
      AnalyticAt ℂ (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U₀ hc Θc (.inr x)) H₀ ∧
      RetainedSmallField.ParamCont 𝔡 E₀ κ
        (fun E' β' => RetainedSmallField.consKf (S := S) hG Q OD E' β' cZ U₀ hc Θc (.inr x)) H₀) :
    ∀ i ∈ RetainedSmallField.consK12 OD T ∪ RetainedSmallField.consK3 S n,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U' v) A κ₁ κp
        (consCc S n mw hmw' hC hmn i) (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U₀ hc Θc i) ∧
      ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) →
      ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
        RetainedSmallField.ParamCont 𝔡 E₀ κ
          (fun E' β' => RetainedSmallField.consKf (S := S) hG Q OD E' β' cZ U₀ hc Θc i)
          ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam σ t) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ)
                (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A))).val -
            (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam σ t) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ) 0)).val) := by
  have hLpos := S.Lpos
  have hNi : ∀ i ≤ n, 4 * (TT).L ^ i < SequenceAverages.N0 (TT) ∧
      2 * ((TT).L ^ i + 2) < SequenceAverages.N0 (TT) := fun i hi => by
    have h1 : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right hLpos hi
    show 4 * S.L ^ i < SequenceAverages.N0 S ∧ 2 * (S.L ^ i + 2) < SequenceAverages.N0 S
    constructor <;> omega
  intro i hi
  rcases Finset.mem_union.1 hi with h | h
  · obtain ⟨⟨τ, i'⟩, hτ, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨hτT, -⟩ := Finset.mem_product.1 hτ
    obtain ⟨hτT, hbox⟩ := Finset.mem_filter.1 hτT
    have hmem := hT τ hτT
    rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
    · -- the first kind
      obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := id hmem
      obtain ⟨hG1, hG2⟩ := consGood_of_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        (hatCells S n mw hmw' hC hmn X) cset bset rM g U' v
        (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U₀ hc Θc (.inl (.triple j X z, i'))) A (hPF _) hc₁₂ hκ1
        hκ₁ hv hskew
        (hadm.mono (Set.subset_univ _)) h𝔟 (fun σ _ => h𝔟s _) _ subset_rfl
        (fun Xf => RetainedSmallField.KDirectP_formP hG (E j) z i' _
          (fun x hx => ef_mem_centreYc_hat S n mw hmw' hC hmn X x hx) Xf)
        (X := X) (i := j) (fun x hx => ef_mem_centreYc_hat S n mw hmw' hC hmn X x hx) hUe hU₀G hC₁₉ hL h27 hθ hr
        (fun σ _ => hlayer _) hBb0 (fun σ _ => hBb _) hc1 hL9 hβ (hNi j hjn).1 (hNi j hjn).2
        (fun x hx => ⟨le_sc_walk S n mw hmw' hC hjn ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx)),
          le_trans hj1 (le_sc_walk S n mw hmw' hC hjn ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx)))⟩) hη₁
        (fun H₀ hH₀ hF => (hA1 j X z hmem hbox i' H₀ hH₀ ⟨hF.sup, hF.grad, hF.holder⟩).1)
      refine ⟨hG1, fun σ hσ t ht => ?_⟩
      obtain ⟨hl, hF⟩ := hG2 σ hσ t ht
      exact (hA1 j X z hmem hbox i' _ hl ⟨hF.sup, hF.grad, hF.holder⟩).2
    · -- the second kind
      refine ⟨consGood_of_analytic S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z)) cset bset rM g U' v _ A (hPF _) hc₁₂ hκ1
        hκ₁ hv hskew (hadm.mono (Set.subset_univ _)) h𝔟 (fun σ _ => h𝔟s _) _ subset_rfl
        (fun Xf => RetainedSmallField.KAction_formP_sites (βs j) (OD.φ j) j z i' U₀
          (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) y ⟨y, hy, rfl⟩) Xf)
        (fun σ _ t _ => RetainedSmallField.KAction_analyticAt (βs j) (OD.φ j) j z i' U₀ _), fun σ _ t _ => ?_⟩
      exact ⟨fun {_} _ Ef βf Tf _ _ hβc _ Hc hHc y₀ _ => ((RetainedSmallField.KAction_param_continuous (hβc j) (OD.φ j) j z i' _).comp
        (continuous_id.prodMk hHc)).continuousAt, RetainedSmallField.KAction_linRel (OD.φ j) j z i' _ _⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨-, hm1, hζ⟩ := Finset.mem_filter.1 hx
    have hmn' : (x.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 x.1.2
    have hmk : (x.1 : ℕ) ≤ S.k := by omega
    have hsite : ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ RetainedSmallField.cube4 S x.1 x.2.1 →
        S.ef y ∈ S.Ω ((x.1 : ℕ) + 1) := fun y hy =>
      RetainedSmallField.cube4_sub_Omega S hmk x.2.1 x.2.2 hy
    obtain ⟨hG1, hG2⟩ := consGood_of_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S x.1 x.2.1)) cset bset rM g U' v
      (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U₀ hc Θc (.inr x)) A (hPF _) hc₁₂ hκ1
      hκ₁ hv hskew (hadm.mono (Set.subset_univ _)) h𝔟 (fun σ _ => h𝔟s _) _ subset_rfl
      (fun Xf => RetainedSmallField.KCubeP_formP hn hRS hΩ hLS Q OD E βs x.1 x.2 cZ _ _
        (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn _ y (RetainedSmallField.cube4_sub_cube0 S hmk x.2.1 hy))
        Xf)
      (X := RetainedSmallField.cube4 S x.1 x.2.1) (i := x.1)
      (fun y hy => ef_mem_centreYc_hat S n mw hmw' hC hmn _ y (RetainedSmallField.cube4_sub_cube0 S hmk x.2.1 hy))
      hUe hU₀G hC₁₉ hL h27 hθ hr (fun σ _ => hlayer _) hBb0 (fun σ _ => hBb _) hc1 hL9 hβ (hNi x.1 hmn').1
      (hNi x.1 hmn').2
      (fun y hy => ⟨le_sc_walk S n mw hmw' hC hmn' (S.Ω_anti (Nat.le_succ _) (hsite y hy)),
        le_trans hm1 (le_sc_walk S n mw hmw' hC hmn' (S.Ω_anti (Nat.le_succ _) (hsite y hy)))⟩) hη₃
      (fun H₀ hH₀ hF => (hA3 x hm1 hζ H₀ hH₀ ⟨hF.sup, hF.grad, hF.holder⟩).1)
    refine ⟨hG1, fun σ hσ t ht => ?_⟩
    obtain ⟨hl, hF⟩ := hG2 σ hσ t ht
    exact (hA3 x hm1 hζ _ hl ⟨hF.sup, hF.grad, hF.holder⟩).2

end Bg

end RetainedUnit
end CoreLean
