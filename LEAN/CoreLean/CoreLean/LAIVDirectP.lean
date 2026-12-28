module

public import CoreLean.GridU17
public import CoreLean.LACritKFamily
public import CoreLean.LAIVDirect

@[expose] public section

/-! # `prop:localised-action`(iv): `𝖪_𝔠` of the first kind is continuous in the parameter at a real pair

BALABAN_CORE.tex, proof of `prop:localised-action`(iv), the constituents of the first kind: with `F_h(𝐀)` the value of
`𝐄^{(j)}_h(X, ·, z)` at the moved pair, "`D_{X,ζ_□}(t)` is continuous in `h`, uniformly in `t ∈ [0, 1]`, and so is
`𝖪_𝔠`". At a real representative `q` of `𝔘^c_j(X; ½α₀, ½α₁)` and a field `𝓗₀` with values in `𝔤^c` and the bounds
`FieldBounds` at `η < c₁₅ min{α₀, α₁}` (at a configuration equal to the real part of `q` on the bonds of `X`), the
restriction of `P𝓗₀` to `X` lies in the domain `shiftDom` of `directInt_param_continuousOn` with `α₂ = c₁₅ min{α₀, α₁}`;
the bound and the holomorphy of `F_h` on that domain, uniform in `h`, are `shifted_term` (`prop:space-stability`(ii))
for the regular terms `T(h)` with the fixed constants `α₀, α₁, E₀, κ`. So `(h, 𝓗) ↦ 𝖪_𝔠` is continuous at `(h₀, 𝓗₀)`,
and `y ↦ 𝖪_𝔠(E(y), 𝓗(y))` at `y₀` for every continuous family of fields with `𝓗(y₀) = 𝓗₀`.
* `KDirect_paramCont`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **`𝖪_𝔠` of the first kind is continuous in the parameter at a real pair** (see the module documentation). -/
theorem KDirect_paramCont (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → ∀ {E₀ κ : ℝ} (𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁)
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X → ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {n : ℕ} (i : GIdx S n) {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
      {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}, (𝔡 j).ArgRep X q U A' →
      0 ≤ Q.βd →
      2 * (S.L ^ j + 2) < SequenceAverages.N0 S → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {Ub : Config N (SequenceAverages.N0 S)},
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = supportedConfigValue S (fineSet S X) U μ x) →
    ∀ {η : ℝ}, η < c₁₅ * min α₀ α₁ → ∀ {H₀ : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H₀ μ x ∈ G.lieC) →
      FieldBounds S X j Ub Q.βd η H₀ →
      RealCont q 𝔡 E₀ κ (fun E' _ H => KDirect (n := n) hG (E' j) z i q (formProj hG H)) H₀ := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ 𝔡 X hX z hz n i q U A' hq hβd hN2 hN4 Ub hUU
    η hηc H₀ hH₀l hF
  -- the field `𝓗₀` lies in the open domain
  have hUG : ∀ μ x, supportedConfigValue S (fineSet S X) U μ x ∈ G.carrier :=
    supportedConfigValue_mem_G hq.rep.real_mem
  have hRc : Continuous (fun H : Form1 N (SequenceAverages.N0 S) =>
      ofForm S hG hGc (restrictH X (formProj hG H))) := by
    have h := (ofForm S hG hGc).continuous.comp ((restrictHL S X).continuous.comp (formProj hG).continuous)
    simpa only [Function.comp_def, restrictHL_apply] using h
  have hDopen := isOpen_shiftDom S hGc X j hUG hβd (c₁₅ * min α₀ α₁)
  have hmem₀ : ofForm S hG hGc (restrictH X (formProj hG H₀)) ∈
      shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) := by
    show toForm S hGc (ofForm S hG hGc (restrictH X (formProj hG H₀))) ∈
      {A | ∃ ρ < c₁₅ * min α₀ α₁, FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd ρ A}
    rw [toForm_ofForm S hG hGc (restrictH_lie hG (formProj_mem hG H₀)), formProj_of_mem hG hH₀l]
    exact ⟨η, hηc, (hF.congr_config hN4 hUU).congr hN2 fun μ x hx => (restrictH_eq H₀ hx).symm⟩
  suffices hLin : LinRel 𝔡 E₀ κ (fun E' _ => KDirect (n := n) hG (E' j) z i q (formProj hG H₀)) by
    refine ⟨fun hq₁ hq₂ => ⟨fun {Y} _ Ef βf Tf hETf hdom _ hEc Hc hHc y₀ hy₀ => ?_, hLin⟩, hLin⟩
    have hc : 0 < c₁₅ * min α₀ α₁ := mul_pos hc₁₅ (lt_min hα₀ hα₁)
    -- the bound and the holomorphy of `F_h` on the domain (`shifted_term`), uniform in the parameter
    have hS := fun y => hST S Q hSL hSame hϱ hM hjk hα₀.le hα₁.le hα₀a hα₁a (Tf y j) hX hz
    have hbd : ∀ y, ∀ x ∈ shiftQuads (𝔡 j) X (c₁₅ * min α₀ α₁),
        movedPair S hG x.1 x.2.1 x.2.2 ∈ (𝔡 j).set X ∧
        ‖Ef y j X (movedPair S hG x.1 x.2.1 x.2.2) z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) := by
      intro y x hx
      rw [← hdom y j] at hx ⊢
      rw [hETf y j]
      exact (hS y).1 x hx
    have hhol : ∀ y, ∀ {O : Set (BondField S G hGc)}, IsOpen O →
        ∀ Af : BondField S G hGc → Form1 N (SequenceAverages.N0 S), DifferentiableOn ℂ Af O →
        (∀ w ∈ O, (q, Af w, (0 : Form0 N (SequenceAverages.N0 S))) ∈ shiftQuadsAt (𝔡 j) X U (c₁₅ * min α₀ α₁)) →
        DifferentiableOn ℂ (fun w => Ef y j X (movedPair S hG q (Af w) 0) z) O := by
      intro y O hO Af hAf hmem
      rw [← hdom y j] at hmem
      rw [hETf y j]
      exact (hS y).2.1 hO (fun _ => q) Af (fun _ => 0) (differentiableOn_const _) hAf (differentiableOn_const _) U hmem
    have hE : ∀ q' ∈ (𝔡 j).set X, (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
        Continuous (fun y => Ef y j X q' z) := by
      intro q' hq' h1 h2
      simp only [hETf]
      exact hEc j X hX z q' (fun y => by rw [hdom]; exact hq') h1 h2
    have hCO := directInt_param_continuousOn (P := Y) hG hGc Q hc hq hq₁ hq₂ hβd (fun y => Ef y j) z hbd hhol hE
      (zetaSite i)
    have hDo : IsOpen (univ ×ˢ {H : Form1 N (SequenceAverages.N0 S) | ofForm S hG hGc (restrictH X (formProj hG H)) ∈
        shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁)}) :=
      (isOpen_univ : IsOpen (univ : Set Y)).prod ((isOpen_shiftDom S hGc X j hUG hβd _).preimage hRc)
    have hmem : (y₀, H₀) ∈ univ ×ˢ {H : Form1 N (SequenceAverages.N0 S) |
        ofForm S hG hGc (restrictH X (formProj hG H)) ∈
          shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁)} := ⟨mem_univ _, hmem₀⟩
    have hat := hCO.continuousAt (hDo.mem_nhds hmem)
    have hpath : Continuous (fun y : Y => (y, Hc y)) := continuous_id.prodMk hHc
    have h := hat.comp_of_eq hpath.continuousAt (by rw [hy₀])
    change ContinuousAt (fun y => KDirect (n := n) hG (Ef y j) z i q (formProj hG (Hc y))) y₀
    unfold KDirect
    exact h
  intro ι s c Ef βf Tf hETf hdom hrE _
  -- the linearity: each term is holomorphic on the domain, which contains the segment to `𝓗₀`
  set v := ofForm S hG hGc (restrictH X (formProj hG H₀)) with hv
  set w := ofForm S hG hGc (zetaField S (zetaSite i) (restrictH X (formProj hG H₀))) with hw
  have hAn : ∀ i', AnalyticOnNhd ℂ (fun B : BondField S G hGc => Ef i' j X (movedPair S hG q (toForm S hGc B) 0) z)
      (shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁)) := fun i' => by
    refine HoloOsgood.analyticOnNhd_of_differentiableOn hDopen ?_
    rw [hETf i' j]
    refine (hST S Q hSL hSame hϱ hM hjk hα₀.le hα₁.le hα₀a hα₁a (Tf i' j) hX hz).2.1 hDopen (fun _ => q) (toForm S hGc)
      (fun _ => 0) (differentiableOn_const _) (toForm S hGc).differentiable.differentiableOn (differentiableOn_const _)
      U fun B hB => ?_
    rw [hdom i' j]
    exact quads_of_shiftDom hGc Q hq hB
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) • v ∈
      shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) := fun t ht =>
    smul_mem_shiftDom S hGc X j _ Q.βd _ hmem₀ ht
  have hdir : ∀ i', ∀ t ∈ Icc (0 : ℝ) 1, directTerm S hG (Ef i' j) z q (restrictH X (formProj hG H₀)) (zetaSite i) t =
      fderiv ℂ (fun B : BondField S G hGc => Ef i' j X (movedPair S hG q (toForm S hGc B) 0) z) ((t : ℂ) • v) w :=
    fun i' t ht => directTerm_eq_fderiv hG hGc (Ef i' j) z q (restrictH_lie hG (formProj_mem hG H₀)) (zetaSite i) t
      (hAn i' _ (hseg t ht)).differentiableAt
  have hint : ∀ i', IntervalIntegrable (fun t : ℝ => directTerm S hG (Ef i' j) z q (restrictH X (formProj hG H₀))
      (zetaSite i) t) MeasureTheory.volume 0 1 := fun i' => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.congr (fun t ht => ?_) (hdir i')
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) • v) t :=
      (Complex.continuous_ofReal.smul continuous_const).continuousAt
    exact ((ContinuousAt.comp_of_eq (hAn i' _ (hseg t ht)).fderiv.continuousAt h1 rfl).clm_apply
      continuousAt_const).continuousWithinAt
  change ∑ i' ∈ s, c i' * KDirect (n := n) hG (Ef i' j) z i q (formProj hG H₀) = 0
  unfold KDirect
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i' _ => (hint i').const_mul (c i')]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at ht
  refine (Finset.sum_congr rfl fun i' _ => congrArg (c i' * ·) (hdir i' t ht)).trans ?_
  have hd := HasFDerivAt.fun_sum fun i' (_ : i' ∈ s) =>
    (hAn i' _ (hseg t ht)).differentiableAt.hasFDerivAt.const_mul (c i')
  have h0 := hd.unique ((hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq (Eventually.of_forall fun B => hrE j X _ z))
  have h1 := congrArg (fun L => L w) h0
  simpa only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] using h1

end RetainedSmallField
end CoreLean
