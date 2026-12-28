module

public import CoreLean.CoverPolarisation
public import CoreLean.LAVgFamily
public import CoreLean.LAConsRepFamily
public import CoreLean.LAConsMoveFamily
public import CoreLean.LACritQuadFamily
public import CoreLean.LATransFamily

@[expose] public section

/-! # The potential at a pair along a holomorphic family of representatives and critical pairs

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "The quadruples `q₁` depend holomorphically on
[the parameter], and so do the form `𝓗(𝔟_B)` of the critical pair, its current, and the transports `T` […]. All the
functions from which the four terms are formed are holomorphic in these and in `a`". `VpairQ_family_analyticAt`: the
potential `eq:potential-pair` formed at
* the quadruples `q₁(t)` of a holomorphic family of representatives with the real part `U` (`repQuad`), whose forms lie
  in `lieCQuadSub` on an open set `V` of parameters,
* the quadruples `Quad.move U₀ (𝓗(t), 0, 0, p″(t))` of the critical pairs `e^{ia₀𝓗(t)}U₀` (`critQuad_eq_move`), `𝓗(t)`
  holomorphic and `𝔤^c`-valued and the critical configurations `G^c`-valued on `V`,
* the functions `Kf₁(t)`, `Kf₃(t)` of the constituents and the transported function `A^T = transA (T(t)) A`,
is holomorphic in `(t, A)` at `(t₀, A₀)`. The inputs are: the holomorphy of `V_g` and `V_J` along linear families
(`remainder_local`(ii), `hHol`), that of the terms `f_{𝔠,σ}` along linear families with a parameter-dependent function
(`consTQ_family_analyticAt`, `hT`, for every centre, set of cells, and base configuration), and, for every constituent
which enters at `Y`, the holomorphy of its function in the parameter and the field on a product of an open set of
parameters with the fields of an open set of quadruples (`h₁₂`, `h₃`), with the admissibility at the base point.
`VpairQ_family_analyticAt_Y` asks the hypothesis on the constituents of the third kind only where
`VpairQ_analyticAt_of_terms` reads them: for the unions `Y₀` with `Y₀^{∼2} = Y`, the constituents `□` with `Ĉ_□ ⊂ Y₀`, and
the lift `Y₀ ∖ Ĉ_□` (for a cube outside `Y^{∼−2}` the data of `lem:layer-pair`(iv) are not available).
* `VpairQ_family_analyticAt_Y`, `VpairQ_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))

local notation "XA" => Form1 N (nn (hS S) S.mT S.k n)

local notation "HF" => Form1 N (SequenceAverages.N0 (TT))

/-- **A set of cells lies in its enlargement** `Y₀ ⊂ Y₀^{∼2}`: the cells of `Y₀` lie in `centreYc Y₀ ⊂ (centreYc Y₀)^{∼2}`. -/
theorem sub_enl2Cells (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y₀ : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY₀ : Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset) : Y₀ ⊆ enl2Cells S n mw hmw' hC hmn Y₀ := by
  intro c hc
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hY₀ hc, fun x hx => ?_⟩
  have h1 : x ∈ centreYc S n mw hmw' hC Y₀ := Set.mem_iUnion₂.2 ⟨c, hc, hx⟩
  exact Or.inl (Or.inl h1)

/-- **The potential at a pair along a holomorphic family, the third kind at `Y`** (see the module documentation). -/
theorem VpairQ_family_analyticAt_Y {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] HF)
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] HF)
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      HF) →L[ℂ] HF)
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    -- the holomorphy of `V_g`, `V_J` along linear families
    (Adm : Quad (TT) N → Prop) (r : ℝ)
    (hHol : ∀ (U : Config N (SequenceAverages.N0 (TT))) (v : Q4)
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ w₀ : W, Adm (Quad.move U (v + φ w₀)) →
      ∀ A₀ : XA, ‖(g : ℂ) • A₀‖ < r →
      AnalyticAt ℂ (fun p : W × XA => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun p : W × XA => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n)
        (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀))
    -- the holomorphy of the terms `f_{𝔠,σ}` along linear families
    (Pσ : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Type) (Good : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Quad (TT) N → XA → Prop)
    (fld : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Quad (TT) N → XA → Pσ C σ → HF) (Disc : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Set (Pσ C σ))
    (hT : ∀ (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (U₀ : Config N (SequenceAverages.N0 (TT))) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × XA)), IsOpen O' → ∀ (F : W × XA → HF → ℂ),
      (∀ p : W × XA, Good C σ (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc C σ,
        AnalyticAt ℂ (fun q : (W × XA) × HF => F q.1 q.2) (p, fld C σ (Quad.move U₀ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₀ : XA), Good C σ (Quad.move U₀ (0 + φ w₀)) A₀ → (w₀, A₀) ∈ O' →
      AnalyticAt ℂ (fun p : W × XA => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g
        (Quad.move U₀ (0 + φ p.1)) (F p) σ p.2) (w₀, A₀))
    -- the family of representatives
    {Z : Set (Tor (ellT S.L S.mT))} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (qf : E → RetainedSmallField.PairOn (N := N) S Z) (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) {V : Set E} (hV : IsOpen V)
    (hrep : ∀ t ∈ V, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * Ux b)
    (hmem : ∀ t ∈ V, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : E} (ht₀ : t₀ ∈ V) (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀)
    (hp : AnalyticAt ℂ pf t₀)
    -- the family of critical pairs and transports
    (Wc : Set (Site (SequenceAverages.N0 (TT)))) (U₀ : Config N (SequenceAverages.N0 (TT))) (Ff : E → HF)
    (hFl : ∀ t ∈ V, ∀ μ x, Ff t μ x ∈ G.lieC)
    (hUY : ∀ t ∈ V, ∀ μ x, AverageHolo.moveC U₀ (aC (TT) • Ff t) μ x ∈ G.complexified)
    (hFf : AnalyticAt ℂ Ff t₀) (Trf : E → Site (SequenceAverages.N0 (TT)) → GLN)
    (hTr : ∀ x, AnalyticAt ℂ (fun t => ((Trf t x : GLN) : Mat)) t₀)
    -- the functions of the constituents
    (Kf₁ Kf₃ : E → ι → HF → ℂ) (A₀ : XA)
    (hadm : Adm (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀))) (hA₀ : ‖(g : ℂ) • A₀‖ < r)
    (h₁ : ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₁₂ →
      ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ Y → Cc i ⊆ Y₀ → σ = Y₀ \ Cc i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × XA), IsOpen O ∧ (⟨_, hmem t₀ ht₀⟩, A₀) ∈ O ∧
        Good (Cc i) σ (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ V, ∀ (w : lieCQuadSub (S := TT) G hG) (A : XA), (w, A) ∈ O →
          Good (Cc i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A →
          ∀ s ∈ Disc (Cc i) σ, AnalyticAt ℂ (fun q : (E × XA) × HF => Kf₁ q.1.1 i q.2)
            ((t, A), fld (Cc i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s))
    (h₃ : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      ∀ i ∈ K₃, Cc i ⊆ Y₀ → i ∉ K₁₂ → ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y₀ \ Cc i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × XA), IsOpen O ∧
        (⟨_, critVec_mem hG Wc (hFl t₀ ht₀) (hUY t₀ ht₀)⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        Good (Cc i) σ (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Q4))
          (transA S n (Trf t₀) A₀) ∧
        ∀ t ∈ V, ∀ (w : lieCQuadSub (S := TT) G hG) (A : XA), (w, A) ∈ O → Good (Cc i) σ (Quad.move U₀ (w : Q4)) A →
          ∀ s ∈ Disc (Cc i) σ, AnalyticAt ℂ (fun q : E × HF => Kf₃ q.1 i q.2)
            (t, fld (Cc i) σ (Quad.move U₀ (w : Q4)) A s)) :
    AnalyticAt ℂ (fun p : E × XA => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC (qf p.1) Ux (Kf p.1) (ψf p.1) (pf p.1))
      (Quad.move U₀ ((Ff p.1, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff p.1))) : Q4))
      K₁₂ K₃ Cc (Kf₁ p.1) (Kf₃ p.1) Y p.2 (transA S n (Trf p.1) p.2)) (t₀, A₀) := by
  have hrepE : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * Ux b :=
    Filter.eventually_of_mem (hV.mem_nhds ht₀) hrep
  have hmemE : ∀ᶠ t in nhds t₀, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG :=
    Filter.eventually_of_mem (hV.mem_nhds ht₀) hmem
  obtain ⟨hVg, hVJ⟩ := VgVJ_family_analyticAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Y Adm r
    hHol qf Ux A'f hrepE Kf ψf pf hmemE hA hK hψ hp hadm A₀ hA₀
  -- the terms of the constituents at `q₁`
  have hrepT : ∀ i (Y₀ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₁₂ → Y₀ ⊆ Y → Cc i ⊆ Y₀ → AnalyticAt ℂ (fun p : E × XA => consTQ S n mw hmw' hC hD ωH KH ω0 K0
      ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (repQuad S n mw hmw' hC (qf p.1) Ux (Kf p.1) (ψf p.1) (pf p.1))
      (Kf₁ p.1 i) (Y₀ \ Cc i) p.2) (t₀, A₀) := by
    intro i Y₀ hi hY₀Y hCi
    obtain ⟨O, hO, hO₀, hgood, hF⟩ := h₁ i (Y₀ \ Cc i) hi Y₀ hY₀Y hCi rfl
    set σ := Y₀ \ Cc i with hσ
    exact cons_rep_family_analyticAt S n mw hmw' hC (G := G) (hG := hG)
      (fun q F A => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q F σ A)
      (Good (Cc i) σ) (fld (Cc i) σ) (Disc (Cc i) σ) (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux)
      (fun φ hφ hφs O' hO' F hF w₀ A₀ hg hO'₀ => hT (Cc i) σ _ φ hφ hφs O' hO' F hF w₀ A₀ hg hO'₀)
      qf Ux rfl A'f Kf ψf pf hV hrep hmem ht₀ hA hK hψ hp (fun p H => Kf₁ p.1 i H) hO hF A₀ hO₀ hgood
  refine VpairQ_analyticAt_of_terms S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
    (fun p : E × XA => repQuad S n mw hmw' hC (qf p.1) Ux (Kf p.1) (ψf p.1) (pf p.1))
    (fun p : E × XA => Quad.move U₀ ((Ff p.1, (0 : Form2 N (SequenceAverages.N0 (TT))),
      (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff p.1))) : Q4))
    K₁₂ K₃ Cc (fun p => Kf₁ p.1) (fun p => Kf₃ p.1) Y (fun p => p.2) (fun p => transA S n (Trf p.1) p.2)
    hVg hVJ (fun i hi hCY => hrepT i Y hi subset_rfl hCY) (fun Y₀ hY₀ hYe i hi hCi => ?_)
  by_cases h12 : i ∈ K₁₂
  · simp only [h12, ite_true]
    refine hrepT i Y₀ h12 ?_ hCi
    rw [← hYe]
    exact sub_enl2Cells S n mw hmw' hC hmn hY₀
  · simp only [h12, ite_false]
    obtain ⟨O, hO, hO₀, hgood, hF⟩ := h₃ Y₀ hY₀ hYe i hi hCi h12 (Y₀ \ Cc i) rfl
    have hmemY : ∀ t ∈ V, ((Ff t, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff t))) : Q4) ∈ lieCQuadSub (S := TT) G hG :=
      fun t ht => critVec_mem hG Wc (hFl t ht) (hUY t ht)
    exact cons_move_family_analyticAt (S := TT) (G := G) (hG := hG)
      (fun q F A => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q F (Y₀ \ Cc i) A)
      (Good (Cc i) (Y₀ \ Cc i)) (fld (Cc i) (Y₀ \ Cc i)) (Disc (Cc i) (Y₀ \ Cc i)) U₀
      (fun φ hφ hφs O' hO' F hF w₀ A₀ hg hO'₀ => hT (Cc i) (Y₀ \ Cc i) U₀ φ hφ hφs O' hO' F hF w₀ A₀ hg hO'₀)
      _ hV hmemY ht₀ (critVec_family_analyticAt hG Wc U₀ Ff hFf) (fun p => transA S n (Trf p.1) p.2)
      (transA_family_analyticAt S n Trf hTr A₀) (fun t H => Kf₃ t i H) hO hF hO₀ hgood

/-- **The potential at a pair along a holomorphic family**, with `h₃` for every constituent and lift (a corollary of
`VpairQ_family_analyticAt_Y`). -/
theorem VpairQ_family_analyticAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] HF)
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] HF)
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      HF) →L[ℂ] HF)
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    -- the holomorphy of `V_g`, `V_J` along linear families
    (Adm : Quad (TT) N → Prop) (r : ℝ)
    (hHol : ∀ (U : Config N (SequenceAverages.N0 (TT))) (v : Q4)
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ w₀ : W, Adm (Quad.move U (v + φ w₀)) →
      ∀ A₀ : XA, ‖(g : ℂ) • A₀‖ < r →
      AnalyticAt ℂ (fun p : W × XA => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun p : W × XA => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n)
        (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀))
    -- the holomorphy of the terms `f_{𝔠,σ}` along linear families
    (Pσ : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Type) (Good : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Quad (TT) N → XA → Prop)
    (fld : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Quad (TT) N → XA → Pσ C σ → HF) (Disc : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Set (Pσ C σ))
    (hT : ∀ (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (U₀ : Config N (SequenceAverages.N0 (TT))) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × XA)), IsOpen O' → ∀ (F : W × XA → HF → ℂ),
      (∀ p : W × XA, Good C σ (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc C σ,
        AnalyticAt ℂ (fun q : (W × XA) × HF => F q.1 q.2) (p, fld C σ (Quad.move U₀ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₀ : XA), Good C σ (Quad.move U₀ (0 + φ w₀)) A₀ → (w₀, A₀) ∈ O' →
      AnalyticAt ℂ (fun p : W × XA => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g
        (Quad.move U₀ (0 + φ p.1)) (F p) σ p.2) (w₀, A₀))
    -- the family of representatives
    {Z : Set (Tor (ellT S.L S.mT))} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (qf : E → RetainedSmallField.PairOn (N := N) S Z) (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) {V : Set E} (hV : IsOpen V)
    (hrep : ∀ t ∈ V, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * Ux b)
    (hmem : ∀ t ∈ V, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : E} (ht₀ : t₀ ∈ V) (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀)
    (hp : AnalyticAt ℂ pf t₀)
    -- the family of critical pairs and transports
    (Wc : Set (Site (SequenceAverages.N0 (TT)))) (U₀ : Config N (SequenceAverages.N0 (TT))) (Ff : E → HF)
    (hFl : ∀ t ∈ V, ∀ μ x, Ff t μ x ∈ G.lieC)
    (hUY : ∀ t ∈ V, ∀ μ x, AverageHolo.moveC U₀ (aC (TT) • Ff t) μ x ∈ G.complexified)
    (hFf : AnalyticAt ℂ Ff t₀) (Trf : E → Site (SequenceAverages.N0 (TT)) → GLN)
    (hTr : ∀ x, AnalyticAt ℂ (fun t => ((Trf t x : GLN) : Mat)) t₀)
    -- the functions of the constituents
    (Kf₁ Kf₃ : E → ι → HF → ℂ) (A₀ : XA)
    (hadm : Adm (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀))) (hA₀ : ‖(g : ℂ) • A₀‖ < r)
    (h₁ : ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₁₂ →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × XA), IsOpen O ∧ (⟨_, hmem t₀ ht₀⟩, A₀) ∈ O ∧
        Good (Cc i) σ (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ V, ∀ (w : lieCQuadSub (S := TT) G hG) (A : XA), (w, A) ∈ O →
          Good (Cc i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A →
          ∀ s ∈ Disc (Cc i) σ, AnalyticAt ℂ (fun q : (E × XA) × HF => Kf₁ q.1.1 i q.2)
            ((t, A), fld (Cc i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s))
    (h₃ : ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₃ → i ∉ K₁₂ →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × XA), IsOpen O ∧
        (⟨_, critVec_mem hG Wc (hFl t₀ ht₀) (hUY t₀ ht₀)⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        Good (Cc i) σ (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Q4))
          (transA S n (Trf t₀) A₀) ∧
        ∀ t ∈ V, ∀ (w : lieCQuadSub (S := TT) G hG) (A : XA), (w, A) ∈ O → Good (Cc i) σ (Quad.move U₀ (w : Q4)) A →
          ∀ s ∈ Disc (Cc i) σ, AnalyticAt ℂ (fun q : E × HF => Kf₃ q.1 i q.2)
            (t, fld (Cc i) σ (Quad.move U₀ (w : Q4)) A s)) :
    AnalyticAt ℂ (fun p : E × XA => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC (qf p.1) Ux (Kf p.1) (ψf p.1) (pf p.1))
      (Quad.move U₀ ((Ff p.1, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG Wc (AverageHolo.moveC U₀ (aC (TT) • Ff p.1))) : Q4))
      K₁₂ K₃ Cc (Kf₁ p.1) (Kf₃ p.1) Y p.2 (transA S n (Trf p.1) p.2)) (t₀, A₀) :=
  VpairQ_family_analyticAt_Y S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g K₁₂ K₃ Cc Y Adm r hHol Pσ Good fld Disc hT qf Ux A'f Kf ψf pf hV hrep hmem ht₀ hA hK hψ hp Wc U₀ Ff hFl hUY hFf Trf hTr Kf₁ Kf₃ A₀ hadm hA₀ (fun i σ hi _ _ _ _ => h₁ i σ hi)
    (fun _ _ _ i hi _ h12 σ _ => h₃ i σ hi h12)

end RetainedUnit
end CoreLean
