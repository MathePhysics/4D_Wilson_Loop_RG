module

public import CoreLean.LAPairStepHolo
public import CoreLean.WilsonLoop.Core.CreatedFunction
public import CoreLean.WilsonLoop.Core.CreatedSettingOf
public import CoreLean.WilsonLoop.Core.StepRegularPolymers

@[expose] public section

/-!
# The new `𝐑`-term at the background

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: "At the background the function of the pair is the term of the step". For a polymer `X'` in `Λ^{∼-1}` the
function `𝖤^ã(X')` of the inner integral, whose potentials are those of the localised action and of the old `𝐑`-terms at the background, is
`𝖤(X') + 𝐑^{(n+1)}(X', q)` with the restriction `q` of the background and its current to `X'`.

* `StepGeometry.YIn.restrictPairTo_innerPair`: a domain `Y` with `Y^∼ ⊆ Z` reads the second entry at interior bonds of `Z`.
* `FluctStep.innerE_eq_E_add_createdR`: the value at the background.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid RetainedVariational LatticePaths
  RelativeAverage
open CoreLean.WilsonLoop (createdTerm createdPot layerPot layerPot_transform_pair LayerSetting FinerIdx pairFn FormReads)

variable {N : ℕ} [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **A domain `Y` with `Y^∼ ⊆ Z` reads the second entry at interior bonds of `Z`.** -/
theorem restrictPairTo_innerPair (hm1 : 1 ≤ 𝒢.S.mM) {Y Z : Set 𝒢.Tr} (hY : 𝒢.YIn Y Z) (q : PairOn (N := N) 𝒢.S Z) :
    restrictPairTo 𝒢.S Z Y (innerPair q) = restrictPairTo 𝒢.S Z Y q := by
  have hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.step.lt_k; have := 𝒢.S.mM_le; omega
  have hs : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hM : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
  have ha : SequenceAverages.a0 𝒢.S < 𝒢.side := (a0_le_half_gridSide 𝒢.S hm1 n).trans_lt (half_lt_self hs)
  have hsub : Y ⊆ Z := subset_union_left.trans hY.2
  refine Prod.ext (funext fun b => rfl) (funext fun b => ?_)
  have hb : (b.1.1, b.1.2) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := bond_mem_of_subset (S := 𝒢.S) hsub b
  show formValue 𝒢.S Z (innerPair q).2 b.1.1 b.1.2 = formValue 𝒢.S Z q.2 b.1.1 b.1.2
  rw [formValue_on 𝒢.S (innerPair q).2 hb, formValue_on 𝒢.S q.2 hb]
  exact ite_eq_left (c := InnerBond (S := 𝒢.S) ⟨(b.1.1, b.1.2), hb⟩)
    (bond_interior_of_tilde 𝒢.S hs hM (ellT_eq_gridSide 𝒢.S hmn) ha hY.1.isCubeUnion hY.2 b.2)

variable {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (I : X.CreatedInput O)

/-- The function of the forms which the potentials of an old term read at the background. -/
def bgFn (i : FinerIdx 𝒢.step.lt_k.le) : Form1 N (SequenceAverages.N0 𝒢.S) → ℂ := pairFn hG (CoreLean.WilsonLoop.quadPair X.qBg) (I.f i)

variable {X I}

/-- **The values of a chart at the background**: its quadruple has the configuration and, at the interior bonds, the second entry of the quadruple of the background. -/
theorem CreatedFam.quad_bg {X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (g : CreatedFam I X' m D) {z : Fin m → ℂ} (hz : z ∈ D)
    (e : g.q z = innerPair (𝒢.bg (X.gs X'))) :
    (∀ μ x, (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) → (g.quad z).U μ x = X.qBg.U μ x) ∧
      ∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) μ x → (g.quad z).J μ x = X.qBg.J μ x := by
  have r₁ := g.rep z hz
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hqb : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U⟩ := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have hcfg : ∀ μ x, (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) → pairConfig 𝒢.S (g.q z) μ x = 𝒢.D.U μ x := fun μ x hb => by
    rw [e]; exact (currentPair_values hG (S := 𝒢.S) 𝒢.D.U (W := X.gs X') hb).1
  have hsec : ∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) μ x →
      formValue 𝒢.S (X.gs X') (g.q z).2 μ x = current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U μ x := fun μ x hb => by
    refine Eq.trans ?_ (currentPair_values hG (S := 𝒢.S) 𝒢.D.U (W := X.gs X') hb.1).2
    rw [e, formValue_on 𝒢.S (innerPair (𝒢.bg (X.gs X'))).2 hb.1, formValue_on 𝒢.S (currentPair 𝒢.S hG (X.gs X') 𝒢.D.U).2 hb.1]
    exact ite_eq_left (c := InnerBond (S := 𝒢.S) ⟨(μ, x), hb.1⟩) hb
  have hU : ∀ μ x, (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) → (g.quad z).U μ x = X.qBg.U μ x := fun μ x hb => by
    rw [hqb]; exact hcfg μ x hb
  have hJ : ∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) μ x → (g.quad z).J μ x = X.qBg.J μ x := fun μ x hb => by
    rw [hqb]
    exact ((X.J_rep r₁ hb).trans (hsec μ x hb)).trans (congrFun (congrFun (quad_J (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U
      (current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U)) μ) x).symm
  exact ⟨hU, hJ⟩

theorem bg_reads (X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : ∀ i ∈ I.on X', CoreLean.WilsonLoop.Cubes.IsConn i.2 ∧ FormReads i.dom (bgFn X I i) := fun i hi =>
  ⟨(I.reads_on X' i hi).1, (I.reads_on X' i hi).2.formReads_pairFn hG _⟩

/-- **The hypotheses of `prop:r-potentials` hold for the old terms at the background**, if the background has a representative in the domain of the new terms: the terms read the pair only, which is that of the
representative, and the background is an argument of the walks of its own operators. -/
theorem CreatedFam.bgSetting (hU₀ : U₀ = 𝒢.D.U) {X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (g : CreatedFam I X' m D) {z : Fin m → ℂ} (hz : z ∈ D)
    (e : g.q z = innerPair (𝒢.bg (X.gs X'))) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : (scaleGrid 𝒢.S n).Conn Y) (hYX : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X')
    {B : Fd N 𝒢.S n} (hB : B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t)) :
    LayerSetting O X.qBg.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))), X.qBg.K, X.qBg.ψ, X.qBg.p) 𝒞.g B (g.V z) (g.B₁ z) I.α
      (I.on X') (bgFn X I) (fun _ => n) κ I.Bb I.η I.m.ts I.cζ I.ϱ Y := by
  subst hU₀
  obtain ⟨hU, hJ⟩ := g.quad_bg hz e
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z) = g.quad z := g.pt_coord hz
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hqb : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U⟩ := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have s0 := g.setting.setting z hz Y hY hYX B hB
  have s1 := s0.layerSetting
  have h7 : Quad.move X.qBg.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))), X.qBg.K, X.qBg.ψ, X.qBg.p) = X.qBg := quad_eq_move X.qBg
  have h8 : (Quad.move 𝒢.D.U (bgV hG (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U) : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N) = X.qBg := (move_bgV hG (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U).trans hqb.symm
  have hv : ((0 : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))), X.qBg.K, X.qBg.ψ, X.qBg.p) = bgV hG (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U := by
    rw [hqb]; rfl
  have hdomi : ∀ i : FinerIdx 𝒢.step.lt_k.le, i ∈ I.on X' → RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs X') := fun i hi =>
    preimage_mono (CreatedInput.dom_subset (CreatedInput.mem_on.1 hi).2)
  have hΦ : ∀ i ∈ I.on X', bgFn X I i = pairFn hG (CoreLean.WilsonLoop.quadPair (Quad.move (X.Ur g.U) (liftQ hG (g.coord z)))) (I.f i) := fun i hi => funext fun H =>
    (I.reads_on X' i hi).2.pairMove
      (fun μ x hx => (hU μ x ⟨hdomi i hi hx.1, hdomi i hi hx.2⟩).symm.trans (congrArg (fun q => q.U μ x) e₁.symm))
      (fun μ x hx => (hJ μ x (isInteriorBond_mono (hdomi i hi) hx)).symm.trans (congrArg (fun q => q.J μ x) e₁.symm)) fun _ _ _ => rfl
  have hrow : ∀ i ∈ I.on X', i.hat ⊆ Y → ∀ W ⊆ Y \ i.hat,
      rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (CoreLean.WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC i.hat)) (CoreLean.WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC W))
          (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g X.qBg B) =
        rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (CoreLean.WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC i.hat)) (CoreLean.WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC W))
          (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move (X.Ur g.U) (liftQ hG (g.coord z))) B) := fun i hi hiY W hW => funext fun b => by
    obtain ⟨mid, hmid⟩ : ∃ mid : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N, mid = ⟨X.qBg.U, (g.quad z).K, (g.quad z).ψ, (g.quad z).p⟩ := ⟨_, rfl⟩
    have hsub' : gset 𝒢.S n (i.hat ∪ W) ⊆ X.gs X' := fun x hx =>
      (yIn_of_covers (X := X) hY subset_rfl hYX).2 (subset_union_left (gset_mono (Finset.union_subset hiY (hW.trans Finset.sdiff_subset)) hx))
    have h6 : (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z)).gauge (fun _ => 1) = g.quad z := (Quad.gauge_one _).trans e₁
    have h3 := I.rows (u := fun _ => 1) (U' := mid.U) (v' := (0, mid.K, mid.ψ, mid.p)) (fun _ => G.carrier.one_mem) ((s0.data i hi hiY).mono hW)
      hB.1 hB.2.2 (by
        rw [quad_eq_move, hmid]
        show Quad.EqOn _ ((pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z)).gauge fun _ => 1) _
        rw [h6]
        exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(hU μ x ⟨hsub' h1, hsub' h2⟩).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩) b
    have hAd : ∀ B : Fd N 𝒢.S n, AdF ((fun _ => 1) ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) B = B := fun B => funext fun μ => funext fun x => Ad_one (B μ x)
    rw [hAd, quad_eq_move, hmid] at h3
    refine Eq.trans ?_ (h3.trans (Ad_one _))
    unfold rowsQ
    rfl
  exact { s1 with
    data := fun i hi hiY => by
      have hd := s1.data i hi hiY
      refine ⟨hv ▸ O.bg.lie, hv ▸ O.bg.skew, (congrArg (fun q : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N => Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
        ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n (i.hat ∪ (Y \ i.hat))) q) (h7.trans h8.symm)).mpr (O.bg.adm.mono (subset_univ _)), fun W hW => ?_, hd.disj⟩
      rw [h7, hrow i hi hiY W hW]
      exact hd.small W hW
    nums := I.nums _ _ B hB.2.2
    pair := fun i hi => by
      have hp := s1.pair i hi
      refine ⟨fun μ y h1 h2 => Eq.trans ?_ (hp.eq μ y h1 h2), hp.sup, hp.grad⟩
      exact (congrArg (fun q => q.U μ y) h7).trans ((hU μ y ⟨hdomi i hi h1, hdomi i hi h2⟩).symm.trans (congrArg (fun q => q.U μ y) e₁.symm))
    reads := fun i hi => (bg_reads X' i hi).2
    term := fun i hi => by rw [hΦ i hi]; exact s1.term i hi }

/-- **The potentials of the old terms at a chart of the background** are those at the background (`prop:r-potentials-pairs`(ii)). -/
theorem CreatedFam.createdPot_bg (hU₀ : U₀ = 𝒢.D.U) {X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (g : CreatedFam I X' m D) {z : Fin m → ℂ} (hz : z ∈ D)
    (e : g.q z = innerPair (𝒢.bg (X.gs X'))) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : (scaleGrid 𝒢.S n).Conn Y) (hYX : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X')
    {B : Fd N 𝒢.S n} (hB : B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t)) :
    createdPot O (X.Ur g.U) g.coord 𝒞.g (I.on X') I.f (I.reads_on X') X' Y z B = layerPot O X.qBg 𝒞.g B (I.on X') (bgFn X I) (bg_reads X') Y := by
  have hset := g.bgSetting hU₀ hz e hY hYX hB
  obtain ⟨hU, hJ⟩ := g.quad_bg hz e
  have r₁ := g.rep z hz
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z) = g.quad z := g.pt_coord hz
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hqb : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U⟩ := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have kb : VOk G X.qBg := by rw [hqb]; exact ⟨fun μ x => X.lieC (hUG μ x), fun _ _ _ => neg_zero.symm⟩
  have hAd : ∀ B : Fd N 𝒢.S n, AdF ((fun _ => 1) ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) B = B := fun B => funext fun μ => funext fun x => Ad_one (B μ x)
  have s1 := (g.setting.setting z hz Y hY hYX B hB).layerSetting
  have hsub : (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y ⊆ (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S (n + 1) X' := fun x hx =>
    (gset_subset_iff 𝒢.step.lt_k).2 hYX (CoreLean.WilsonLoop.gset_enlarge_subset 𝒢.step.lt_k Y
      ((gset_subset_iff 𝒢.step.lt_k.le).2 (CoreLean.WilsonLoop.Cubes.subset_enlargeIter 3 Y) hx))
  have hdomi : ∀ i : FinerIdx 𝒢.step.lt_k.le, i ∈ I.on X' → RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs X') := fun i hi =>
    preimage_mono (CreatedInput.dom_subset (CreatedInput.mem_on.1 hi).2)
  unfold createdPot
  rw [ite_eq_left hYX]
  have h6 : (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z)).gauge (fun _ => 1) = g.quad z := (Quad.gauge_one _).trans e₁
  have h7 : Quad.move X.qBg.U ((0 : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))), X.qBg.K, X.qBg.ψ, X.qBg.p) = X.qBg := quad_eq_move X.qBg
  have h5 := layerPot_transform_pair (u := fun _ => 1) s1 I.κp_pos ((by norm_num : 3 ≤ 4).trans X.walks.2.1) hset X.lieC (fun _ => G.carrier.one_mem)
    ((congrArg (VOk G) e₁).mpr (X.ok_rep r₁)) ((congrArg (VOk G) h7).mpr kb)
    (fun μ x h1 h2 => (congrArg (fun q => q.U μ x) h7).trans ((hU μ x ⟨hsub h1, hsub h2⟩).symm.trans (congrArg (fun q => q.U μ x) h6.symm)))
    (fun μ x hx => (congrArg (fun q => q.J μ x) h7).trans ((hJ μ x (isInteriorBond_mono hsub hx)).symm.trans (congrArg (fun q => q.J μ x) h6.symm)))
    (g.rows_le z hz Y hY hYX B hB) (fun i hi hiY b => ?_) (fun i hi hiY H _ _ _ _ _ => ?_)
  · refine Eq.trans ?_ (h5.symm.trans ?_)
    · exact CoreLean.WilsonLoop.layerPot_congr_quad rfl rfl _ _
    · exact CoreLean.WilsonLoop.layerPot_congr_quad h7 rfl _ _
  · obtain ⟨mid, hmid⟩ : ∃ mid : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N, mid = ⟨X.qBg.U, (g.quad z).K, (g.quad z).ψ, (g.quad z).p⟩ := ⟨_, rfl⟩
    have hsub' : gset 𝒢.S n (i.hat ∪ (Y \ i.hat)) ⊆ X.gs X' := by
      rw [Finset.union_sdiff_of_subset hiY]
      exact fun x hx => (yIn_of_covers (X := X) hY subset_rfl hYX).2 (subset_union_left hx)
    have h3 := I.rows (u := fun _ => 1) (U' := mid.U) (v' := (0, mid.K, mid.ψ, mid.p)) (fun _ => G.carrier.one_mem) ((g.setting.setting z hz Y hY hYX B hB).data i hi hiY)
      hB.1 hB.2.2 (by
        rw [quad_eq_move, hmid]
        show Quad.EqOn _ ((pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z)).gauge fun _ => 1) _
        rw [h6]
        exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(hU μ x ⟨hsub' h1, hsub' h2⟩).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩) b
    rw [hAd] at h3
    refine Eq.trans ?_ h3
    rw [quad_eq_move, quad_eq_move]
    unfold rowsQ
    rw [hmid]
  · rw [CoreLean.WilsonLoop.AdF1_one]
    exact (I.reads_on X' i hi).2.pairMove
      (fun μ x hx => (hU μ x ⟨hdomi i hi hx.1, hdomi i hi hx.2⟩).symm.trans (congrArg (fun q => q.U μ x) e₁.symm))
      (fun μ x hx => (hJ μ x (isInteriorBond_mono (hdomi i hi) hx)).symm.trans (congrArg (fun q => q.J μ x) e₁.symm)) fun _ _ _ => rfl

/-- **`𝖤^ã(X') = 𝖤(X') + 𝐑^{(n+1)}(X', ·)` at the background**, away from the outer field: the potentials of the inner integral at the domains in `X'` are those of the
localised action and those of the old terms at the background. -/
theorem innerE_eq_E_add_createdR {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {r CA T₂ η : ℝ}
    {X₀ X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {U : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))}
    {w : Pr → QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)} {f : Pr → LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) → Matrix (Fin N) (Fin N) ℂ}
    (h : X.A.IsInnerSystem 𝒢.bs r X₀ 𝓛 CA I.t T₂ η U w f) (hX : X' ⊆ X₀) (hX' : X' ⊆ X.ΛF) (hXc : (scaleGrid 𝒢.S (n + 1)).Conn X')
    (hCA : 1 ≤ CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ)) {E₁ ε : ℝ} {V : Finset (scaleGrid 𝒢.S n).Idx → Pr → Fd N 𝒢.S n → ℂ}
    (hP : IsPot G X.ΛF 𝒢.bs 𝓛 κ E₁ ε (5 / 3 * I.t) (X.A.innerV 𝒢.bs r X₀ U w f V)) {l : Pr} (hl : l ∈ 𝓛) (hq : pt hG U (w l) = X.qBg)
    (hf : ∀ c, cm c ∈ X.A.nearX 𝒢.bs r X' → f l c = 0)
    -- the background on `X'` is a pair of the space, and it lies in the domain of the new term
    {Br : ℝ} (hBr : 1 ≤ Br) (hBQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    {U' : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) N} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (hrep : 𝒢.StepRep Br hBr (X.gs X') a₀ a₁ (𝒢.bg (X.gs X')) U' 0 K ψ p) (hdom : 𝒢.bg (X.gs X') ∈ createdDom I X')
    (hU₀ : U₀ = 𝒢.D.U)
    (hV : ∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t),
      V Y l B = (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V B + layerPot O X.qBg 𝒞.g B (I.on X') (bgFn X I) (bg_reads X') Y) :
    X.A.innerE 𝒢.bs r X₀ U w f I.t_pos hP l X' = X.E 𝒱 X' + createdR 𝒱 I hX' hXc (𝒢.bg (X.gs X')) := by
  obtain ⟨c⟩ := id hdom
  have hz := c.mem
  have e := c.at_eq
  rw [createdR_eq 𝒱 hX' hXc hdom c.f hz e]
  generalize c.f = g at hz e ⊢
  generalize c.z₀ = z at hz e ⊢
  have r₁ := g.rep z hz
  have ht : 0 < 5 / 3 * I.t := by linarith only [I.t_pos]
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur g.U) (g.coord z) = g.quad z := g.pt_coord hz
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hqb : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U⟩ := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have hadm : Admissible X.A.hD 𝔫.F.RW (𝔫.F.dom G 𝔫.γ (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) n (hM := X.A.hM) (hR := X.A.hR)) (X.A.Zm X') X.qBg := by
    have h2 := X.adm X' 1 1 (by rw [norm_one, one_mul]; exact one_le_pow₀ X.one_le_M)
    rwa [mixW_one] at h2
  obtain ⟨hU, hJ⟩ := g.quad_bg hz e
  have kb : VOk G X.qBg := by rw [hqb]; exact ⟨fun μ x => X.lieC (hUG μ x), fun _ _ _ => neg_zero.symm⟩
  have hs : X.A.SamePair X' (X.qBg.gauge fun _ => 1) (g.quad z) := by
    rw [Quad.gauge_one]
    exact ⟨kb, X.ok_rep r₁, hadm, (X.adm_rep hX' g.radii r₁).1, fun μ x h1 h2 => hU μ x ⟨X.Zm_fine X' h1, X.Zm_fine X' h2⟩, fun μ x hx => hJ μ x (X.Zm_interior X' hx)⟩
  have hAd : ∀ B : Fd N 𝒢.S n, AdF ((fun _ => 1) ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) B = B := fun B => funext fun μ => funext fun x => Ad_one (B μ x)
  have hχ : ∀ b, ∀ M ∈ G.lie, ∀ v ∈ G.carrier, X.cut.χ b (𝒞.g * ‖Ad v M‖) = X.cut.χ b (𝒞.g * ‖M‖) := fun b M _ v hv => by rw [GaugeGroup.opNorm_Ad hv]
  -- the potentials of the localised action
  have hVd : ∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t),
      (g.dat 𝒱 hX' hXc).V Y z B = (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V B := fun Y hY hYX B hB => by
    have hYi : 𝒢.YIn (gset 𝒢.S n Y) (X.gs X') := yIn_of_covers (X := X) hY subset_rfl hYX
    have hBr' : 𝒢.IsRealField 𝒞.g 𝔫.εf B := isRealField_of_small 𝒞.g_pos X.εf_pos subset_rfl (I.t_eq ▸ hB)
    have hE : restrictPairTo 𝒢.S (X.gs X') (gset 𝒢.S n Y) (𝒢.bg (X.gs X')) = 𝒢.bg (gset 𝒢.S n Y) :=
      restrictPairTo_currentPair hG (subset_union_left.trans hYi.2) 𝒢.D.U
    have ha : PairArgs 𝒢.OD 𝒞.T (X.gs X') (𝒢.bg (X.gs X')) U' := by
      obtain rfl : U' = restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs X')) 𝒢.D.U := funext fun b => by
        have h1 := hrep.rep.rep b
        rw [Pi.zero_apply, smul_zero, expU_zero, one_mul] at h1
        exact h1.symm
      exact X.bgArgs.pair subset_rfl
    rw [CreatedFam.dat_V]
    unfold Wp
    rw [ite_eq_left hYi, e, restrictPairTo_innerPair (le_trans (by have := X.walks.2.1; omega) X.hmw) hYi, hE]
    exact ((𝒱.clauses 𝒢).2.2.1 𝒞 Br hBr hBQ a₀ a₁ (hr.loc hBr) (X.gs X') (X.zcond hX' hXc) _ hYi).2.2 _ _ _ _ hrep (ha.anti (subset_union_left.trans hYi.2)) B hBr'
  -- the function `𝖤^ã(X')` with the mean `0`
  unfold CreatedFam.val createdTerm
  obtain ⟨a1, -, a3, -⟩ := addW_fields (g.dat 𝒱 hX' hXc) (g.dat_shift 𝒱 hX' hXc) (g.isFurther (I := I)) X.hE I.εW_pos I.εW_le I.cond.εV0
  generalize (g.dat 𝒱 hX' hXc).addW (g.dat_shift 𝒱 hX' hXc) (g.isFurther (I := I)) X.hE I.εW_pos I.εW_le I.cond.εV0 = dR at a1 a3 ⊢
  have hχd : ∀ b M, (g.dat 𝒱 hX' hXc).χ b M = X.cut.χ b (𝒞.g * ‖M‖) := g.dat_χ 𝒱 hX' hXc
  have hχR : ∀ b M, dR.χ b M = X.cut.χ b (𝒞.g * ‖M‖) := fun b M => by rw [a1]; exact hχd b M
  have h1 := ActStep.innerE_eq_Em_zero (A := X.A) X.walks.2.2.2.2.le X.bs_sub X.lieC hCA h hX I.t_pos hP ht dR
    (fun b M _ => ((hχR b M).trans (I.cut b _ (norm_nonneg M))).symm) hl (l' := z) hf fun Y hY hYX B hB => by
      rw [a3, hVd Y hY hYX B hB, one_mul, g.createdPot_bg hU₀ hz e hY hYX hB]
      exact hV Y hY hYX B hB
  have h2 := CoreLean.WilsonLoop.Em_zero_gauge X.A X.hRX X.lieC X.bs_sub ht dR dR (u := fun _ => 1) (fun _ => G.carrier.one_mem)
    (fun b M hM v hv => by rw [hχR, hχR]; exact hχ b M hM v hv) (l₁ := z) (l₂ := z) (X' := X') (fun Y _ _ B _ => by rw [hAd]) hadm hs
  have h3 := CoreLean.WilsonLoop.Em_zero_gauge X.A X.hRX X.lieC X.bs_sub ht (g.dat 𝒱 hX' hXc) (g.dat 𝒱 hX' hXc) (u := fun _ => 1) (fun _ => G.carrier.one_mem)
    (fun b M hM v hv => by rw [hχd, hχd]; exact hχ b M hM v hv) (l₁ := z) (l₂ := z) (X' := X') (fun Y _ _ B _ => by rw [hAd]) hadm hs
  have d1 : ∀ b M, (X.dBg 𝒱).χ b M = X.cut.χ b (𝒞.g * ‖M‖) := fun _ _ => rfl
  have d2 : ∀ Y B, (X.dBg 𝒱).V Y 0 B = (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V B := fun _ _ => rfl
  have h5 := X.E_eq_Em 𝒱 hX'
  rw [h1, hq, e₁, h2, h3, h5]
  clear h1 h2 h3 h5
  generalize g.dat 𝒱 hX' hXc = d at hχd hVd ⊢
  generalize X.dBg 𝒱 = dB at d1 d2 ⊢
  have h4 := X.A.Em_zero_congr X.lieC X.bs_sub (div_pos X.εf_pos 𝒞.g_pos) d dB (l₁ := z) (l₂ := (0 : Fin 0 → ℂ)) (X' := X') (fun b M _ => (hχd b M).trans (d1 b M).symm)
    (fun Y hY hYX B hB => (hVd Y hY hYX B (by rw [I.t_eq]; exact hB)).trans (d2 Y B).symm) hadm fun b M hM v hv => by rw [d1, d1]; exact hχ b M hM v hv
  rw [h4, add_sub_cancel]

end FluctStep

end WalkFamilies
end CoreLean

end
