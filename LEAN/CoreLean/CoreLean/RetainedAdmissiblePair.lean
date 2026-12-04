import CoreLean.RetainedAdmissibleSize
import CoreLean.RetainedAdmissibleTransformationReal
import CoreLean.RetainedAdmissiblePrincipalSeries
import CoreLean.RetainedAxialRepresentative

/-! The admissible transformation of a move over a complex configuration. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  LatticeKappa RelativeAverage PairConcrete RetainedGauge WalkLocal Set AverageHolo
  RetainedInteriorParentChain RetainedChainTransport BlockPaths AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The canonical transformation of a move by H over the complex
configuration obtained from the real reference by the move A. -/
def pairTransformation (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S]) : Fine[S] → GLN :=
  let U := moveC U₀ (aC S • A)
  admissibleTransformation S .mean U (moveC U (aC S • H))

/-- A gauge changes a fine form by conjugation at the beginning of each bond. -/
def gaugeForm (S : SeqDom) (v : Fine[S] → GLN) (A : Forms[S]) : Forms[S] :=
  fun μ x => Ad (v x) (A μ x)

/-- Agreement of fine forms on the bonds of a determining block. -/
def AgreesOnBlockForms (S : SeqDom) (p : BPt S) (A B : Forms[S]) : Prop :=
  ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → A μ x = B μ x

/-- The bound on the move and base parameters in the complex-pair lemma. -/
def pairSizeConstant (c₄ C₁ C₂ : ℝ) : ℝ :=
  max (32 * C₁ + 4 * C₂) (128 * (2 * C₂ + 5) / c₄)

/-- The three clauses and the scale-zero assertion of the complex-pair lemma. -/
structure AdmissiblePairAt (G : GaugeGroup N) (S : SeqDom) (U₀ : Cfg[S])
    (A H : Forms[S]) (c₄ C₁ C₂ : ℝ) : Prop where
  defined : IsAdmissibleRepresentative S .mean (moveC U₀ (aC S • A))
    (moveC (moveC U₀ (aC S • A)) (aC S • H)) (pairTransformation S U₀ A H)
  local_data : ∀ (p : BPt S) (U₀' : Cfg[S]) (A' H' : Forms[S]),
    AgreesOnDeterminingBlock S p 0 U₀ U₀' → AgreesOnBlockForms S p A A' →
    AgreesOnBlockForms S p H H' → ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
      pairTransformation S U₀ A H x = pairTransformation S U₀' A' H' x
  holomorphic : ∀ x : Fine[S],
    AnalyticAt ℂ (fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat))
      (A, H)
  real : (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    ∀ x : Fine[S], pairTransformation S U₀ A H x ∈ G.carrier
  zero_move : H = 0 → ∀ x : Fine[S], pairTransformation S U₀ A H x = 1
  covariant : ∀ (v : Fine[S] → GLN), (∀ x, v x ∈ G.carrier) →
    (moveC U₀ (aC S • A)).gauge v = moveC (U₀.gauge v) (aC S • gaugeForm S v A) ∧
    ∀ x : Fine[S], pairTransformation S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) x =
      v x * pairTransformation S U₀ A H x * (v x)⁻¹
  size : ∀ p : BPt S, 1 ≤ p.val.1 →
    let t := admissibleBlockFieldSize S p H
    let t' := admissibleBlockFieldSize S p A
    pairSizeConstant c₄ C₁ C₂ * t ≤ 1 → pairSizeConstant c₄ C₁ C₂ * t' ≤ 1 →
    ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
      let u := pairTransformation S U₀ A H x
      ‖(u : Mat) - 1‖ ≤ 12 * C₁ * t ∧ ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * t ∧
      ∀ X : Mat, ‖Ad u X‖ ≤ (1 + 36 * C₁ * t) * ‖X‖ ∧
        ‖Ad u⁻¹ X‖ ≤ (1 + 36 * C₁ * t) * ‖X‖
  scale_zero : ∀ p : BPt S, p.val.1 = 0 → ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
    pairTransformation S U₀ A H x = 1
  principal : ∀ x : Fine[S],
    let U := moveC U₀ (aC S • A)
    let W := moveC U (aC S • H)
    principalAdmissibleTransformation S .mean U W x = pairTransformation S U₀ A H x
  mean_transports : (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, H μ x ∈ G.lie) →
    let U := moveC U₀ (aC S • A)
    let W := moveC U (aC S • H)
    RetainedAxialRepresentative.AxialTransportData G S .mean U ∧
      RetainedAxialRepresentative.AxialTransportData G S .mean W
  open_charts : ∀ p : BPt S,
    let U := moveC U₀ (aC S • A)
    let W := moveC U (aC S • H)
    AdmissibleTransformationAnalyticChart S .mean U W p

/-- The constants may be fixed for the group and the block scale. The
background has the small-field plaquette bounds on the sequence. -/
def RetainedAdmissiblePairStatement (G : GaugeGroup N) (h : ℕ) : Prop :=
  ∃ c₄ c₄' cSmall C₁ C₂ : ℝ, 0 < c₄ ∧ 0 < c₄' ∧ 0 < cSmall ∧ 0 < C₁ ∧ 0 < C₂ ∧
    cSmall ≤ c₄' / (((2 * h + 1 : ℕ) : ℝ)) ∧ cSmall ≤ 1 / 64 ∧
    cSmall ≤ (4 * (((2 * h + 1 : ℕ) : ℝ)) * C₂)⁻¹ ∧
    ∀ (S : SeqDom), hS S = h → 11 ≤ S.L →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ cSmall →
        IsGField G U₀ →
        (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
          hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
        (∀ μ x, A μ x ∈ G.lieC ∧ H μ x ∈ G.lieC) →
        (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall / 4 ∧
          vectorBlockSpacing S x * ‖H μ x‖ ≤ cSmall / 4) →
        AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧
          ∀ x : Fine[S], pairTransformation S U₀ A H x ∈ G.complexified

private theorem pairLevelSize (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1) :
    4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
  (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
    (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))

/-- The transformation depends only on fine bonds within the chosen block. -/
theorem pairTransformation_local (S : SeqDom) (U₀ U₀' : Cfg[S])
    (A H A' H' : Forms[S]) (p : BPt S) (hU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hA : AgreesOnBlockForms S p A A') (hH : AgreesOnBlockForms S p H H')
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    pairTransformation S U₀ A H x = pairTransformation S U₀' A' H' x := by
  have hBase : AgreesOnDeterminingBlock S p 0 (moveC U₀ (aC S • A)) (moveC U₀' (aC S • A')) := by
    intro μ y hy hy'
    simp only [moveC, Pi.smul_apply, hU μ y hy hy', hA μ y hy hy']
  exact admissibleTransformation_congr_on_determining_block S .mean p
    (fun _ hj => pairLevelSize S p hj) hBase
    (fun μ y hy hy' => by
      simp only [moveC, Pi.smul_apply, hU μ y hy hy', hA μ y hy hy', hH μ y hy hy']) x hx

private theorem admissibleStepFactor_refl (S : SeqDom) (t : TransportRule) (U : Cfg[S]) (j : ℕ)
    (y : Site (nn (hS S) S.mT S.k (j + 1))) :
    admissibleStepFactor S t U j (averaged S U j) y = 1 := by
  simp only [admissibleStepFactor, expMeanLog, mul_inv_cancel, Units.val_one, AxialReference.LogM_one,
    Finset.sum_const_zero, smul_zero, expU_zero]

private theorem admissibleFactorData_identity (S : SeqDom) (t : TransportRule) (U : Cfg[S]) :
    ∀ j ≤ S.k, (admissibleFactorData S t U U j).2 = fun _ => 1 := by
  intro j
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro hj
    have hv := ih (Nat.le_of_succ_le hj)
    have hc : (admissibleFactorData S t U U j).1 = averaged S U j := by
      rw [averaged_eq_gauge_factorData S t U U j (Nat.le_of_succ_le hj), hv]
      funext μ x
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    funext y
    change (admissibleFactorData S t U U j).2 (up (hS S) S.mT S.k j y) *
      admissibleStepFactor S t U j (admissibleFactorData S t U U j).1 y = 1
    rw [hv, hc, admissibleStepFactor_refl, mul_one]

/-- With zero perturbation the pair transformation is the identity. -/
theorem pairTransformation_zero (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (x : Fine[S]) :
    pairTransformation S U₀ A 0 x = 1 := by
  let U := moveC U₀ (aC S • A)
  have hW : moveC U (aC S • (0 : Forms[S])) = U := by
    rw [smul_zero, RelativeAverage.moveC_zero]
  change admissibleTransformation S .mean U (moveC U (aC S • (0 : Forms[S]))) x = 1
  rw [hW]
  let p := determiningBlockOfFine S x
  unfold admissibleTransformation
  change admissibleBlockRepresentative S .mean U U p 0 x = 1
  unfold admissibleBlockRepresentative
  have hTop := admissibleFactorData_identity S .mean U p.val.1 p.property.1
  rw [hTop]
  symm
  refine Axial.rep_unique (p := parent S) (fun _ _ => (1 : GLN)) ?_ ?_ 0 x
  · intros
    exact (_root_.inv_one : (1 : GLN)⁻¹ = 1).symm
  · intros
    simp only [one_mul, _root_.inv_one, mul_one]

/-- A block at level zero has a single point and no chain steps. -/
theorem pairTransformation_scale_zero (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S])
    (p : BPt S) (hp : p.val.1 = 0) (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    pairTransformation S U₀ A H x = 1 := by
  unfold pairTransformation
  rw [admissibleTransformation, determiningBlockOfFine_eq S x p hx]
  unfold admissibleBlockRepresentative
  rw [Axial.rep_of_ge (by omega), show ∀ y : Site (nn (hS S) S.mT S.k p.val.1),
      (admissibleFactorData S .mean (moveC U₀ (aC S • A))
        (moveC (moveC U₀ (aC S • A)) (aC S • H)) p.val.1).2 y = 1 from by
        rw [hp]; intros; rfl, _root_.inv_one]

/-- The two moves preserve the existing joint analytic chart. -/
theorem pairTransformation_analyticAt_of_chart (S : SeqDom) (U₀ : Cfg[S])
    (A H : Forms[S]) (p : BPt S)
    (hChart : AdmissibleTransformationAnalyticChart S .mean (moveC U₀ (aC S • A))
      (moveC (moveC U₀ (aC S • A)) (aC S • H)) p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat))
      (A, H) := by
  refine admissibleTransformation_move_analyticAt_on_determining_block S .mean p
    (fun _ hj => pairLevelSize S p hj)
    (fun z : Forms[S] × Forms[S] => moveC U₀ (aC S • z.1)) Prod.snd (A, H) ?_ ?_ hChart x hx
  · intro μ y _ _
    have hA : AnalyticAt ℂ (fun q : Forms[S] × Forms[S] => aC S • q.1) (A, H) :=
      analyticAt_fst.fun_const_smul (c := aC S)
    exact (RelativeAverage.moveC_analyticAt U₀ (aC S • A) μ y).comp_of_eq hA rfl
  · intro μ y _ _
    let eval : Forms[S] →L[ℂ] Mat :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) y).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) μ)
    exact (eval.analyticAt H).comp_of_eq analyticAt_snd rfl

private theorem expMeanLog_conj (S : SeqDom) (g : GLN) (T : Pts (hS S) → GLN) :
    expMeanLog S (fun q => g * T q * g⁻¹) = g * expMeanLog S T * g⁻¹ := by
  have e (q : Pts (hS S)) : LogM ((g * T q * g⁻¹ : GLN) : Mat) = Ad g (LogM (T q : Mat)) :=
    LogM_conj g (T q : Mat)
  unfold expMeanLog
  rw [Finset.sum_congr rfl (fun q _ => e q), ← Ad_sum, ← Ad_smul, expU_Ad]

set_option maxHeartbeats 900000 in
-- Elaborate the restrictions of the fine transformation on the two lattices.
private theorem averaged_blockTransport_unitary_gauge (S : SeqDom) (U : Cfg[S])
    (g : Fine[S] → GLN) (hg : ∀ x, IsU (g x))
    (p : BPt S) {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (hChart : BlockTransportChart S .mean p j (averaged S U j)) (q : Pts (hS S)) :
    let z := embedSite[S] j y
    let x := ofs z (offP (hS S) q)
    blockTransport .mean (averaged S (U.gauge g) j) z (hS S) q =
      g (liftSite[S] (j + 1) y) * blockTransport .mean (averaged S U j) z (hS S) q *
        (g (liftSite[S] j x))⁻¹ := by
  intro z x
  have hEq : averaged S (U.gauge g) j = (averaged S U j).gauge (g ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ U g j (hj.trans_le p.property.1).le
  rw [hEq]
  exact blockTransport_unitary_covariant .mean (averaged S U j) (g ∘ liftSite[S] j) z (hS S) q
    (hg (liftSite[S] j z)) (fun _ i => ((hChart y hy).expsG_le q i).trans (by norm_num))

set_option maxHeartbeats 1500000 in
-- Recover the normalized field locally from its raw average and accumulated factor.
private theorem pairFactorData_unitary_gauge (S : SeqDom) (U W : Cfg[S])
    (g : Fine[S] → GLN) (hg : ∀ x, IsU (g x)) (p : BPt S)
    (hChart : AdmissibleTransformationAnalyticChart S .mean U W p) :
    ∀ j ≤ p.val.1, ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
      (admissibleFactorData S .mean (U.gauge g) (W.gauge g) j).2 y =
        g (liftSite[S] j y) * (admissibleFactorData S .mean U W j).2 y * (g (liftSite[S] j y))⁻¹ := by
  intro j
  induction j with
  | zero =>
    intro _ y _
    change (1 : GLN) = _ * 1 * _⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ j ih =>
    intro hj y hy
    have hjp : j < p.val.1 := by omega
    have hjk := hjp.trans_le p.property.1
    let z := embedSite[S] j y
    let F := admissibleFactorData S .mean U W j
    let F' := admissibleFactorData S .mean (U.gauge g) (W.gauge g) j
    let w := g ∘ liftSite[S] j
    have hGf (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
        F'.2 x = w x * F.2 x * (w x)⁻¹ := ih hjp.le x hx
    have hRaw : F'.1.gauge F'.2 = (F.1.gauge F.2).gauge w := by
      dsimp only [F', F]
      rw [← averaged_eq_gauge_factorData S .mean (U.gauge g) (W.gauge g) j hjk.le,
        ← averaged_eq_gauge_factorData S .mean U W j hjk.le]
      exact SFCov.Mpow_gauge _ _ _ W g j hjk.le
    have hLink (μ : Fin 4) (x : Level[S,j]) (hx : Bm z (hS S) x)
        (hx' : Bm z (hS S) (x + unit _ μ)) : F'.1 μ x = (F.1.gauge w) μ x := by
      let x' := x + unit _ μ
      have hL := congrFun (congrFun hRaw μ) x
      change F'.2 x * F'.1 μ x * (F'.2 x')⁻¹ =
        w x * (F.2 x * F.1 μ x * (F.2 x')⁻¹) * (w x')⁻¹ at hL
      rw [hGf x (bm_mem_determining_block S p hjp y hy x hx),
        hGf x' (bm_mem_determining_block S p hjp y hy x' hx')] at hL
      calc
        _ = (w x * F.2 x * (w x)⁻¹)⁻¹ *
            ((w x * F.2 x * (w x)⁻¹) * F'.1 μ x * (w x' * F.2 x' * (w x')⁻¹)⁻¹) *
            (w x' * F.2 x' * (w x')⁻¹) := by group
        _ = _ := by rw [hL]; change _ = w x * F.1 μ x * (w x')⁻¹; group
    have hT (q : Pts (hS S)) : blockTransport .mean F'.1 z (hS S) q =
        w z * blockTransport .mean F.1 z (hS S) q * (w (ofs z (offP (hS S) q)))⁻¹ := by
      rw [blockTransport_congr_on_block .mean (pairLevelSize S p hjp) hLink]
      exact blockTransport_unitary_covariant _ _ _ _ _ _ (hg _)
        (fun _ i => (((hChart j hjp).2.2.2.2.2.1 y hy).expsG_le q i).trans (by norm_num))
    have hT₀ (q : Pts (hS S)) :
        blockTransport .mean (averaged S (U.gauge g) j) z (hS S) q =
          w z * blockTransport .mean (averaged S U j) z (hS S) q *
            (w (ofs z (offP (hS S) q)))⁻¹ :=
      averaged_blockTransport_unitary_gauge S U g hg p hjp y hy (hChart j hjp).2.2.2.1 q
    have hStep : admissibleStepFactor S .mean (U.gauge g) j F'.1 y =
        w z * admissibleStepFactor S .mean U j F.1 y * (w z)⁻¹ := by
      change expMeanLog S _ = w z * expMeanLog S _ * (w z)⁻¹
      rw [← expMeanLog_conj]
      congr 1
      funext q
      change blockTransport .mean F'.1 z (hS S) q *
        (blockTransport .mean (averaged S (U.gauge g) j) z (hS S) q)⁻¹ =
          w z * (blockTransport .mean F.1 z (hS S) q *
            (blockTransport .mean (averaged S U j) z (hS S) q)⁻¹) * (w z)⁻¹
      rw [hT, hT₀]
      group
    have hz : levelPoint S j z ∈ S.Δy p.val := by
      change levelPoint S j (embedSite[S] j y) ∈ _
      rwa [levelPoint_up S hjk]
    change F'.2 z * admissibleStepFactor S .mean (U.gauge g) j F'.1 y =
      w z * (F.2 z * admissibleStepFactor S .mean U j F.1 y) * (w z)⁻¹
    rw [hGf z hz, hStep]
    group

/-- The canonical pair transformation commutes with pointwise unitary
gauge changes on the actual domain of its means. -/
theorem admissibleTransformation_unitary_gauge_of_chart (S : SeqDom) (U W : Cfg[S])
    (g : Fine[S] → GLN) (hg : ∀ x, IsU (g x)) (p : BPt S)
    (hChart : AdmissibleTransformationAnalyticChart S .mean U W p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    admissibleTransformation S .mean (U.gauge g) (W.gauge g) x =
      g x * admissibleTransformation S .mean U W x * (g x)⁻¹ := by
  let w : ∀ j, Level[S,j] → GLN := fun j z => g (liftSite[S] j z)
  let a := transportFromParent S .mean U
  let b := transportFromParent S .mean W
  let top : ∀ j, Level[S,j] → GLN :=
    fun _ _ => ((admissibleFactorData S .mean U W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹
  have ha (V : Cfg[S]) (j : ℕ) (hj : j < p.val.1) (y : Level[S,j])
      (hy : levelPoint S j y ∈ S.Δy p.val)
      (hV : BlockTransportChart S .mean p j (averaged S V j)) :
      transportFromParent S .mean (V.gauge g) j y =
        w (j + 1) (parent S j y) * transportFromParent S .mean V j y * (w j y)⁻¹ := by
    have he := averaged_blockTransport_unitary_gauge S V g hg p hj (parent S j y)
      (parent_mem_determining_block S p hj y hy) hV (parentCoordinate S j y)
    dsimp only at he
    rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) y] at he
    exact he
  have hf := pairFactorData_unitary_gauge S U W g hg p hChart p.val.1 le_rfl
    (crd S p.val.1 p.val.2) (determining_centre_mem S p)
  unfold admissibleTransformation
  rw [determiningBlockOfFine_eq S x p hx]
  have hRep : admissibleBlockRepresentative S .mean (U.gauge g) (W.gauge g) p 0 x =
      Axial.rep p.val.1 (parent S) (fun j z => w j z * top j z * (w j z)⁻¹)
        (fun j z => w (j + 1) (parent S j z) * a j z * (w j z)⁻¹)
        (fun j z => w (j + 1) (parent S j z) * b j z * (w j z)⁻¹) 0 x := by
    unfold admissibleBlockRepresentative
    refine Axial.rep_local _ _ _ _ _ _ _ _
      (fun j => {z | j ≤ p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val})
      (fun _ hj z hz => ⟨Nat.succ_le_of_lt hj, parent_mem_determining_block S p hj z hz.2⟩)
      ?_ ?_ 0 x ⟨Nat.zero_le _, hx⟩
    · intro j hj z hz
      exact ⟨ha U j hj z hz.2 (hChart j hj).2.2.2.1, ha W j hj z hz.2 (hChart j hj).2.2.2.2.1⟩
    · intro j hj z hz
      have he : j = p.val.1 := le_antisymm hz.1 hj
      subst j
      have he := at_top_eq_centre S p z hz.2
      subst z
      dsimp only [top, w]
      rw [hf]
      group
  rw [hRep]
  exact Axial.rep_conj (j := p.val.1) (p := parent S) (top := top) (a := a) (b := b) w 0 x

private theorem moveC_gaugeForm (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) (v : Fine[S] → GLN) :
    (moveC U (aC S • A)).gauge v = moveC (U.gauge v) (aC S • gaugeForm S v A) := by
  rw [← moveC_gauge]
  congr 1
  funext μ x
  exact Ad_smul _ _ _

/-- Clause (ii) in the canonical mean chart. -/
theorem pairTransformation_covariant_of_chart {G : GaugeGroup N} (S : SeqDom)
    (U₀ : Cfg[S]) (A H : Forms[S]) (g : Fine[S] → GLN) (hg : ∀ x, g x ∈ G.carrier)
    (hChart : ∀ p : BPt S, AdmissibleTransformationAnalyticChart S .mean (moveC U₀ (aC S • A))
      (moveC (moveC U₀ (aC S • A)) (aC S • H)) p) :
    (moveC U₀ (aC S • A)).gauge g = moveC (U₀.gauge g) (aC S • gaugeForm S g A) ∧
    ∀ x : Fine[S], pairTransformation S (U₀.gauge g) (gaugeForm S g A) (gaugeForm S g H) x =
      g x * pairTransformation S U₀ A H x * (g x)⁻¹ := by
  refine ⟨moveC_gaugeForm S U₀ A g, ?_⟩
  intro x
  let p := determiningBlockOfFine S x
  unfold pairTransformation
  rw [← moveC_gaugeForm, ← moveC_gaugeForm]
  exact admissibleTransformation_unitary_gauge_of_chart S _ _ g
    (fun y => G.unitary _ (hg y)) p (hChart p) x (mem_determiningBlockOfFine S x)

end

end CoreLean.RetainedAdmissiblePair
