module

public import CoreLean.HoloOsgood5
public import CoreLean.LACritKJ
public import CoreLean.LACritKPair

@[expose] public section

/-! # `𝖪_□` at the critical pairs of a holomorphic family is holomorphic

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": along a family `t ↦ F(t)` of forms, holomorphic on
an open set `O`, the constituents of the third kind at the critical pairs `(e^{ia₀F(t)}U₀, J)` with the real part `U₀`
are holomorphic jointly in `t` and the field.
* `CritCubeData`: the data of the cube at the restriction of one critical pair to `□₀` (the hypotheses of
  `critK_pair_differentiable`).
* `critK_family_analyticAt`: if the data hold at every `t ∈ O` and the field bounds at every `(t, 𝓗) ∈ O × W`, then
  `(t, 𝓗) ↦ critK(e^{ia₀F(t)}U₀, U₀, F(t), 𝓗)` is holomorphic on `O × W` (at each point, `critK_eq_J0` with the current of
  that point and `critK_pair_differentiable`, composed with `(t, 𝓗) ↦ (P𝓗, F(t)|_{□₀})`; Osgood,
  `analyticOnNhd_of_differentiableOn`). At the critical pair of `t₀`, the function is moreover continuous in a parameter
  of the old terms and the field (`ParamCont`, `prop:localised-action`(iv)), by the last conjunct of
  `critK_pair_differentiable`.
* `CritCubeData`, `ParamCont`, `critK_family_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data of the cube at the restriction of the critical pair `(UY, J(UY))` to `□₀`**, with the real part `U₀`
and the form `F|_{□₀}`: the hypotheses of `critK_pair_differentiable` at one critical pair. -/
def CritCubeData {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {n : ℕ} (m : Fin (n + 1))
    (hm : (m : ℕ) + 1 ≤ S.k) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {α₀' α₁' : ℝ} (C₁₇ : ℝ)
    (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1)) (U₀ UY : Config N (SequenceAverages.N0 S))
    (F : Form1 N (SequenceAverages.N0 S)) : Prop :=
  (CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ∧
  (sp S.L S.k (m + 1) * sup1On S (cube4 S m k.1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ∧
  (sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k.1) (fun _ _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ∧
  (sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k.1) (m + 1) (fun _ _ => 1) Q.βd (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ∧
  (landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)) (fun _ _ => 1)
        (fun _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ∧
  (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
        (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))).gauge (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) μ x = expU ((Complex.I * aC S) • g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F) μ x))

/-- **Continuity in a parameter** (`prop:localised-action`(iv)): for every family `y ↦ T(y)` of regular terms with the
constants `α₀, α₁, E₀, κ` on the class of pairs `𝔡`, continuous in `y` at the real pairs of the class, coefficients `y ↦ β(y)` continuous in
`y`, and every continuous family of fields `y ↦ 𝓗(y)` with `𝓗(y₀) = 𝓗₀`, the function `y ↦ K(E(y), β(y), 𝓗(y))` is
continuous at `y₀`; and every linear relation between such families and coefficients holds for `K` at `𝓗₀` (`LinRel`). -/
def ParamCont {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {α₀ α₁ : ℝ} (𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁) (E₀ κ : ℝ)
    (K : (ℕ → TermFamily (N := N) S) → (ℕ → ℝ) → Form1 N (SequenceAverages.N0 S) → ℂ)
    (H₀ : Form1 N (SequenceAverages.N0 S)) : Prop :=
  (∀ {Y : Type} [TopologicalSpace Y] (Ef : Y → ℕ → TermFamily (N := N) S) (βf : Y → ℕ → ℝ)
    (Tf : Y → ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ y j, Ef y j = (Tf y j).E) → (∀ y j, (Tf y j).dom = 𝔡 j) →
    (∀ j, Continuous fun y => βf y j) →
    (∀ j X, IsLocDomain S j X → ∀ z, ∀ q, (∀ y, q ∈ (Tf y j).dom.set X) → (∀ b, q.1 b ∈ G.carrier) →
      (∀ b, q.2 b ∈ G.lie) → Continuous fun y => (Tf y j).E X q z) →
    ∀ (Hc : Y → Form1 N (SequenceAverages.N0 S)), Continuous Hc → ∀ y₀, Hc y₀ = H₀ →
      ContinuousAt (fun y => K (Ef y) (βf y) (Hc y)) y₀) ∧
  LinRel 𝔡 E₀ κ (fun E' β' => K E' β' H₀)

/-- **The two properties at a pair `q`**: `ParamCont` if `q` is real, and the linearity in the old terms at every `q`. -/
def RealCont {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    {α₀ α₁ : ℝ} (𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁) (E₀ κ : ℝ)
    (K : (ℕ → TermFamily (N := N) S) → (ℕ → ℝ) → Form1 N (SequenceAverages.N0 S) → ℂ)
    (H₀ : Form1 N (SequenceAverages.N0 S)) : Prop :=
  ((∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → ParamCont 𝔡 E₀ κ K H₀) ∧ LinRel 𝔡 E₀ κ (fun E' β' => K E' β' H₀)

theorem ParamCont.real {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {X : Set (Tor (ellT S.L S.mT))}
    (q : PairOn (N := N) S X) {α₀ α₁ : ℝ} {𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁} {E₀ κ : ℝ}
    {K : (ℕ → TermFamily (N := N) S) → (ℕ → ℝ) → Form1 N (SequenceAverages.N0 S) → ℂ}
    {H₀ : Form1 N (SequenceAverages.N0 S)} (h : ParamCont 𝔡 E₀ κ K H₀) : RealCont q 𝔡 E₀ κ K H₀ :=
  ⟨fun _ _ => h, h.2⟩

open Classical in
/-- **`𝖪_□` at the critical pairs of a holomorphic family is holomorphic** (see the module documentation). -/
theorem critK_family_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
      (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k) (hm1 : 1 ≤ (m : ℕ)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
      (c : CubeChart Q m hm k.1) {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
      (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ) (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1))
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
      (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
      (hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k.1), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
      (hgh : ∀ q U A', g.h q U A' = c.h q)
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] (U₀ : Config N (SequenceAverages.N0 S))
      (Ff : T → Form1 N (SequenceAverages.N0 S)) {O : Set T} (hO : IsOpen O) (hFf : ∀ t ∈ O, AnalyticAt ℂ Ff t)
      {W : Set (Form1 N (SequenceAverages.N0 S))} (hW : IsOpen W)
      (hD : ∀ t ∈ O, CritCubeData Q m hm k C₁₇ g U₀ (AverageHolo.moveC U₀ (aC S • Ff t)) (Ff t))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T' : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T' j).E) →
    ∀ (η : ℝ), 0 < η →
      (∀ t ∈ O, ∀ H ∈ W, (∀ μ x, formProj hG H μ x ∈ G.lieC) ∧
        FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • Ff t)) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • Ff t))))) Q.βd η (formProj hG H)) →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ {t₀ : T} {H₀ : Form1 N (SequenceAverages.N0 S)}, t₀ ∈ O → H₀ ∈ W →
      AnalyticAt ℂ (fun p : T × Form1 N (SequenceAverages.N0 S) =>
        critK Q OD E β m k cZ g (AverageHolo.moveC U₀ (aC S • Ff p.1)) U₀ (Ff p.1) p.2) (t₀, H₀) ∧
      ParamCont (fun j => (T' j).dom) E₀ κ (fun E' β' H => critK Q OD E' β' m k cZ g (AverageHolo.moveC U₀ (aC S • Ff t₀)) U₀ (Ff t₀) H)
        H₀ := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hKP⟩ := critK_pair_differentiable.{0} G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec hgh T _ _ _ U₀ Ff O hO hFf W hW hD α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET η hη hHW hC1 hC2 t₀ H₀ ht₀ hH₀
  -- `A ↦ A|_{□₀}` is linear
  set RL : Form1 N (SequenceAverages.N0 S) →L[ℂ] (XBonds S (cube0 S m k.1) → Mat) :=
    LinearMap.toContinuousLinearMap
      { toFun := restrictForm S (cube0 S m k.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } with hRL
  refine ⟨(HoloOsgood.analyticOnNhd_of_differentiableOn (hO.prod hW) ?_) (t₀, H₀) ⟨ht₀, hH₀⟩, ?_⟩
  swap
  · -- the continuity at `(t₀, 𝓗₀)`: the last conjunct of `critK_pair_differentiable` at `P𝓗₀`
    obtain ⟨hq, hh1, hh2, hh3, hland, hgauge⟩ := hD t₀ ht₀
    obtain ⟨hHl, hFB⟩ := hHW t₀ ht₀ H₀ hH₀
    have hP := (hKP S Q hSL hSame hϱ hM hβd h10 hM6 hn hR hΩ hL OD E β cZ m hm hm1 k c hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
      hdec U₀ _ (Ff t₀) rfl hq hh1 hh2 hh3 hland hgauge hα₀ hα₁ hα₀a hα₁a T' hET (formProj hG H₀) η hη hHl hFB hC1
      hC2).2
    exact ⟨fun {Y} _ Ef βf Tf hETf hdom hβc hEc Hc hHc y₀ hy₀ => hP.1 Ef βf Tf hETf hβc hEc Hc hHc y₀ (by rw [hy₀]),
      hP.2 _ H₀ rfl⟩
  intro p hp
  obtain ⟨ht, hH⟩ := hp
  obtain ⟨hq, hh1, hh2, hh3, hland, hgauge⟩ := hD p.1 ht
  obtain ⟨hHl, hFB⟩ := hHW p.1 ht p.2 hH
  have hd := hKP S Q hSL hSame hϱ hM hβd h10 hM6 hn hR hΩ hL OD E β cZ m hm hm1 k c hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec U₀ _ (Ff p.1) rfl hq hh1 hh2 hh3 hland hgauge hα₀ hα₁ hα₀a hα₁a T' hET (formProj hG p.2) η hη hHl hFB hC1 hC2
    |>.1
  have hcomp : DifferentiableAt ℂ (fun p' : T × Form1 N (SequenceAverages.N0 S) =>
      (formProj hG p'.2, RL (Ff p'.1))) p :=
    ((formProj hG).differentiableAt.comp p differentiableAt_snd).prodMk
      (RL.differentiableAt.comp p ((hFf p.1 ht).differentiableAt.comp p differentiableAt_fst))
  have hfun : (fun p' : T × Form1 N (SequenceAverages.N0 S) =>
      critK Q OD E β m k cZ g (AverageHolo.moveC U₀ (aC S • Ff p'.1)) U₀ (Ff p'.1) p'.2) =
      (fun r : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S m k.1) → Mat) =>
        KCube Q OD E β m k cZ
          (g.h (cubeMkPair m k.1 r.2 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • Ff p.1)))))
            (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) r.2)
          (cubeTheta g (cubeMkPair m k.1 r.2 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • Ff p.1)))))
            (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) r.2) r.1) ∘
      (fun p' : T × Form1 N (SequenceAverages.N0 S) => (formProj hG p'.2, RL (Ff p'.1))) :=
    funext fun p' => critK_eq_J0 Q OD E β m k cZ g c hgw hgh U₀ (Ff p'.1)
      (restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • Ff p.1)))) p'.2
  rw [hfun]
  exact (hd.comp p hcomp).differentiableWithinAt

end RetainedSmallField
end CoreLean
