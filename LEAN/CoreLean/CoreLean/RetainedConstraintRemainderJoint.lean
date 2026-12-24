module

public import CoreLean.RetainedConstraintRemainderLocal
public import CoreLean.RetainedConstraintRemainderJointStep
public import CoreLean.RetainedConstraintRemainderBounds
public import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes
public import CoreLean.PairDirichletQuadraticAnalytic

@[expose] public section

/-! Joint analyticity of the physical perturbation and background through the layer recursion. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  RelativeAverage RegularAverages MultiscaleAverages BoxGeometry
  AxialStraightLattice BlockFormDirichlet BlockFormDirichlet.LayerBump
  SFBounds SFAnalytic LatticePaths AverageHolo
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "unitLog" => (fun U : Matˣ => LogM (U : Mat))
local notation "Nₗ[" S "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- Place the analytic one-step charts on the actual multiscale recursion,
using the already proved size bound at each level. -/
theorem constraintRemainderRow_joint (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (V : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ i x, AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀) →
      ∀ c : LBond S, (∀ l, 4 * hS S + 4 ≤ Nₗ[S] l) →
      SFCov.QGood1 (hS S) S.mT S.k (V p₀) c.scale c.val.2.2 (crd S c.scale c.val.2.1) →
      ∀ e : ℝ, 0 ≤ e → e ≤ ε → LayerAverageLevelData S (V p₀) c e →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) =>
        remMap S (fun _ => True) unitLog (V p.1) c p.2) (p₀,A) := by
  obtain ⟨εF, hεF, hSize⟩ := constraintLayerForm_analytic (N := N) h hh
  choose r hr hJoint using fun ρ : Fin 4 => relLog_core_analyticAt_family (N := N) h ρ
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).2 fun ρ _ => hr ρ
  let ε := min εF (r₀ / 4)
  have hεF' : ε ≤ εF := min_le_left _ _
  have hεr : ε ≤ r₀ / 4 := min_le_right _ _
  refine ⟨ε, lt_min hεF (by positivity), ?_⟩
  intro S hSame E _ _ V p₀ hV c hn hGood e he heε d A t ht htε hA
  subst h
  let h := hS S
  let j := c.scale
  let μ := c.val.2.2
  let base := layerChartBase S c
  let F (p : E × Form1 N (SequenceAverages.N0 S)) := constraintLayerForm (V p.1) p.2
  let U (p : E) (l : ℕ) := Mpow h S.mT S.k (fun _ => True) unitLog (V p) l
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hInv (l : ℕ) : (L ^ (j - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hrR (ρ : Fin 4) : r₀ ≤ r ρ := Finset.inf'_le r (Finset.mem_univ ρ)
  have hf := hSize S rfl (V p₀) c hn e he (heε.trans hεF') d A t ht (htε.trans hεF') hA
  have hAn : ∀ l ≤ j, ∀ ρ x, RB h j μ l x ρ →
      SFCov.QGood1 h S.mT S.k (V p₀) l ρ (img h (base l) l x) →
      AnalyticAt ℂ (fun p => F p l ρ (img h (base l) l x)) (p₀,A) := by
    intro l
    induction l with
    | zero =>
      intro _ ρ x _ _
      let z : Site (SequenceAverages.N0 S) := img h (base 0) 0 x
      let P := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) z).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ρ)
      have hBase : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) => aC S • p.2) (p₀,A) :=
        analyticAt_snd.fun_const_smul (c := aC S)
      exact (P.analyticAt (aC S • A)).comp_of_eq hBase rfl
    | succ l ih =>
      intro hl ρ x hx hQ
      have hlj : l < j := hl
      let y := img h (base l) l x
      let P := restrictBoxL (N := N) y h ρ
      have hUp : up h S.mT S.k l (img h (base (l + 1)) (l + 1) x) = y :=
        LevelsBridge.up_img h S.mT S.k base l (hlj.trans_le c.property.1)
          (LevelsBridge.base_up h S.mT S.k (c0Of S (initialFine_inLat S c)) j l hlj
            (hlj.trans_le c.property.1)) x hx.1
      obtain ⟨-, -, -, hRec⟩ := hQ
      rw [hUp] at hRec
      have hV' (ν : Fin 4) (z : Site (Nₗ[S] l)) (hz : BoxBond y h ρ ν z) :
          AnalyticAt ℂ (fun p => (U p l ν z : Mat)) p₀ :=
        Mpow_analyticAt V hV hn l (hlj.le.trans c.property.1) ν z (hRec ν z hz)
      have hEq₀ (ν : Fin 4) (z : Site (Nₗ[S] l)) (hz : BoxBond y h ρ ν z) :
          U p₀ l ν z = moveC (d.reference l) (d.relative l) ν z := by
        obtain ⟨v, hv, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 hz
        exact d.agrees l hlj ν v ⟨hv,h₁,h₂⟩
      have hProbe : ‖restrictF (F (p₀,A) l) (InBoxB y h ρ)‖ < r ρ := by
        have hM : 0 ≤ 2 * t * (L ^ (j - l))⁻¹ := by positivity
        have hv (ν : Fin 4) (z : Site (Nₗ[S] l)) (hz : BoxBond y h ρ ν z) :
            ‖F (p₀,A) l ν z‖ ≤ 2 * t * (L ^ (j - l))⁻¹ := by
          obtain ⟨v, hv, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 hz
          change ‖constraintLayerForm (V p₀) A l ν (img h (base l) l v)‖ ≤ _
          exact (hf l hlj.le ν v ⟨hv,h₁,h₂⟩).1
        have h₂ := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) (hInv l)
        refine (norm_restrictF_box_le hM hv).trans_lt (h₂.trans_lt ?_)
        linarith only [htε.trans hεr, hrR ρ, hr ρ]
      obtain ⟨hPlaq,hRel⟩ := d.boxBounds l hlj ρ x hx
      obtain ⟨hCurv,hRelSize,hSmall⟩ := d.small l hlj
      have hSmall' : d.curvature l + d.size l ≤ e := hSmall.trans (mul_le_of_le_one_right he (hInv l))
      have hCurv' : d.curvature l ≤ r ρ := by linarith only [hSmall', hRelSize, heε.trans hεr, hrR ρ, hr ρ]
      have hRelSize' : d.size l ≤ r ρ := by linarith only [hSmall', hCurv, heε.trans hεr, hrR ρ, hr ρ]
      have hOne := hJoint ρ (d.reference l) (d.isGaugeField l) (hn l) y (d.curvature l) (d.size l)
        hCurv hRelSize hCurv' hRelSize' hPlaq (d.relative l) (P (F (p₀,A) l)) hRel
        (by change ‖restrictF (restrictF (F (p₀,A) l) (InBoxB y h ρ)) (InBoxB y h ρ)‖ < _
            rw [restrictF_restrictF]; exact hProbe) (fun p => U p l) hV' hEq₀
      have hInput : AnalyticAt ℂ (fun p => P (F p l)) (p₀,A) := by
        refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
        change AnalyticAt ℂ (fun p => restrictF (F p l) (InBoxB y h ρ) ν z) (p₀,A)
        simp only [restrictF]
        split_ifs with hz
        · have hQ' := hRec ν z hz
          obtain ⟨v, hv, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 hz
          exact ih hlj.le ν v ⟨hv,h₁,h₂⟩ hQ'
        · exact analyticAt_const
      have he (p : E × Form1 N (SequenceAverages.N0 S)) : F p (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          relLog (U p.1 l) (P (F p l)) y ρ h := by
        change relLog (U p.1 l) (F p l) (up h S.mT S.k l (img h (base (l + 1)) (l + 1) x)) ρ h = _
        rw [hUp]
        exact LocalLevels.relLog_restrict ((by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hn l))
          (U p.1 l) (F p l) y ρ
      exact (hOne.comp_of_eq (analyticAt_fst.prod hInput) rfl).congr
        (Filter.Eventually.of_forall fun p => (he p).symm)
  have hBase := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at hBase
  change crd S j c.val.2.1 = base j at hBase
  have hTop : img h (base j) j 0 = crd S j c.val.2.1 := (img_top S j _).trans hBase.symm
  rw [← hTop] at hGood
  have hb := hAn j le_rfl μ 0 (RB_top S j μ) hGood
  rw [hTop] at hb
  exact hb

theorem constraintLinearRow_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : E → Cfg) (c : LBond S) (X : E) (A : Forms)
    (hV : ∀ B : Forms,
      AnalyticAt ℂ (fun p => Qseq S (fun _ => True) unitLog (V p) B c) X) :
    AnalyticAt ℂ (fun p : E × Forms => RemainderLink.Lseq S (fun _ => True) unitLog (V p.1) c p.2) (X,A) := by
  let M (p : E) : Module.End ℂ (Forms × Mat) :=
    (0 : (Forms × Mat) →ₗ[ℂ] Forms).prod
      ((RemainderLink.Lseq S (fun _ => True) unitLog (V p) c).toLinearMap.comp (LinearMap.fst ℂ Forms Mat))
  have hM (z : Forms × Mat) : AnalyticAt ℂ (fun p => M p z) X := by
    have h := (hV z.1).fun_const_smul (c := (c.ac : ℂ))
    simp only [← RemainderLink.Lseq_apply] at h
    exact analyticAt_const.prod h
  have hMc := eclm_analyticAt hM
  have hMpair : AnalyticAt ℂ (fun p : E × Forms => eclm (M p.1)) (X,A) :=
    hMc.comp_of_eq analyticAt_fst rfl
  have hInput : AnalyticAt ℂ (fun p : E × Forms => (p.2, (0 : Mat))) (X,A) :=
    analyticAt_snd.prod analyticAt_const
  exact analyticAt_snd.comp_of_eq (clm_apply_analyticAt hMpair hInput) rfl

/-- On the physical regular-pair chart the nonlinear retained constraint is
jointly analytic in its background coordinate and perturbing field. -/
theorem retained_constraint_remainder_joint_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      (2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ → (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A ≤ ε →
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        retainedConstraintRemainder ΩD (moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2) (X,A) := by
  obtain ⟨ε, hε, hJoint⟩ := constraintRemainderRow_joint (N := N) ((L - 1) / 2) (by omega)
  obtain ⟨aD, haD, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL hε
  obtain ⟨aQ, haQ, hGood⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  refine ⟨min aD aQ, ε, lt_min haD haQ, hε, ?_⟩
  intro S hSL hm hR hRM ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hXc hX hSmall A hA
  have hn := CoreLean.SFBounds.hn_of_mM S hm
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  let V (p : Form1 N (SequenceAverages.N0 S)) := moveC U (truncD S (S.ef ⁻¹' ΩD) p)
  have hv := truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U X
  have hg := hGood S hSL hR hn hWide' U α₀ hα₀ hU hReg X α₁ hα₁ hX (hSmall.trans (min_le_right _ _))
  have hd := hData S hSL hR hn hWide' U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX (hSmall.trans (min_le_left _ _))
  have hSame : hS S = (L - 1) / 2 := by simp [hS, hSL]
  refine analyticAt_pi_iff.2 fun c => ?_
  have hA₀ := constraintSize_nonneg A
  have hRem := hJoint S hSame V X hv c.val hn (hg.1 c.val) ε hε.le le_rfl (Classical.choice (hd c.val))
    A _ hA₀ hA (constraintSize_le_on_support hRM A c.val)
  have hQ (B : Form1 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun p => Qseq S (fun _ => True) unitLog (V p) B c.val) X :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c.val).analyticAt _).comp_of_eq (hg.2 B) rfl
  exact (hRem.sub (constraintLinearRow_joint V c.val X A hQ)).fun_const_smul (c := (c.val.ac : ℂ)⁻¹)

end

end CoreLean.WalkLocal
