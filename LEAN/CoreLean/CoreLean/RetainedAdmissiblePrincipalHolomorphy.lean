module

public import CoreLean.RetainedAdmissiblePrincipalRepresentative

@[expose] public section

/-! Locality and joint holomorphy of the principal-log representative. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage PairConcrete RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "slitLog" => (fun W : GLN => Logarithm.principalLog (W : Mat))

private theorem admissibleFactorDataWith_congr_on_determining_block (S : SeqDom)
    (t : TransportRule) (log : GLN → Mat) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ U₀' W W' : Cfg[S]} (hUU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hWW : AgreesOnDeterminingBlock S p 0 W W') :
    let F := admissibleFactorDataWith S t log U₀ W
    let F' := admissibleFactorDataWith S t log U₀' W'
    ∀ j ≤ p.val.1, AgreesOnDeterminingBlock S p j (F j).1 (F' j).1 ∧
      ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val → (F j).2 y = (F' j).2 y := by
  intro F F' j
  induction j with
  | zero => exact fun _ => ⟨hWW, fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    obtain ⟨hField, hFactor⟩ := ih hlt.le
    let r := admissibleStepFactorWith S t log U₀ j (F j).1
    let r' := admissibleStepFactorWith S t log U₀' j (F' j).1
    have hStep (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
        r y = r' y := by
      have hT := blockTransport_congr_on_block t (hSize j hlt) (fun μ z hz hz' =>
        hField μ z (bm_mem_determining_block S p hlt y hy z hz)
          (bm_mem_determining_block S p hlt y hy _ hz'))
      have hT₀ := averaged_transport_congr_on_determining_block S t p hSize hUU hlt y hy
      dsimp only [r, r', admissibleStepFactorWith]
      simp only [hT, hT₀]
    have hAvg := one_step_average_congr_on_determining_block S p hlt (hSize j hlt) hField
    refine ⟨?_, ?_⟩
    · intro μ y hy hy'
      let next := Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : GLN => LogM (W : Mat)) j
      have he : next (F j).1 μ y = next (F' j).1 μ y := hAvg μ y hy hy'
      change ((next (F j).1).gauge (fun w => (r w)⁻¹)) μ y =
        ((next (F' j).1).gauge (fun w => (r' w)⁻¹)) μ y
      simp only [Config.gauge, hStep y hy, hStep (y + unit _ μ) hy', he]
    · intro y hy
      have hy₀ : levelPoint S j (embedSite[S] j y) ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hlt.trans_le p.property.1)]
      change (F j).2 (embedSite[S] j y) * r y = (F' j).2 (embedSite[S] j y) * r' y
      rw [hFactor _ hy₀, hStep y hy]

/-- The representative depends only on the input bonds of its determining
block for either logarithm branch. -/
theorem admissibleTransformationWith_congr_on_determining_block (S : SeqDom) (t : TransportRule)
    (log : GLN → Mat) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ U₀' W W' : Cfg[S]} (hUU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hWW : AgreesOnDeterminingBlock S p 0 W W') (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    admissibleTransformationWith S t log U₀ W x = admissibleTransformationWith S t log U₀' W' x := by
  have hTop := (admissibleFactorDataWith_congr_on_determining_block S t log p hSize hUU hWW
    p.val.1 le_rfl).2 _ (determining_centre_mem S p)
  have hFine : levelPoint S 0 x ∈ S.Δy p.val := hx
  unfold admissibleTransformationWith
  rw [determiningBlockOfFine_eq S x p hx]
  unfold admissibleBlockRepresentativeWith
  exact Axial.rep_local _ _ _ _ _ _ _ _
    (fun j => {y | levelPoint S j y ∈ S.Δy p.val})
    (fun _ hj y hy => parent_mem_determining_block S p hj y hy)
    (fun _ hj y hy => ⟨transportFromParent_congr_on_determining_block S t p hSize hUU hj y hy,
      transportFromParent_congr_on_determining_block S t p hSize hWW hj y hy⟩)
    (fun _ _ _ _ => congrArg Inv.inv hTop) 0 x hFine

/-- The principal representative on a determining block reads the
reference field and physical form only on the bonds of that block. -/
theorem principalAdmissibleTransformation_move_congr_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ U₀' : Cfg[S]} {A A' : Forms[S]}
    (hU : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (hA : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val → A μ z = A' μ z)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    principalAdmissibleTransformation S t U₀ (AverageHolo.moveC U₀ (aC S • A)) x =
      principalAdmissibleTransformation S t U₀' (AverageHolo.moveC U₀' (aC S • A')) x := by
  apply admissibleTransformationWith_congr_on_determining_block S t slitLog p hSize hU ?_ x hx
  intro μ z hz hz'
  exact congrArg₂ (· * ·) (congrArg expU (by simp only [Pi.smul_apply, hA μ z hz hz']))
    (hU μ z hz hz')

/-- The averages and transports stay in their open charts. The site-factor
ratios may lie anywhere in the principal logarithm domain. -/
def PrincipalAdmissibleTransformationAnalyticChart (S : SeqDom) (t : TransportRule)
    (U₀ W : Cfg[S]) (p : BPt S) : Prop :=
  ∀ j < p.val.1,
    let F := (principalAdmissibleFactorData S t U₀ W j).1
    BlockAveragingChart S p j (averaged S U₀ j) ∧
    BlockAveragingChart S p j (averaged S W j) ∧
    BlockAveragingChart S p j F ∧
    BlockTransportOpenChart S t p j (averaged S U₀ j) ∧
    BlockTransportOpenChart S t p j (averaged S W j) ∧
    BlockTransportOpenChart S t p j F ∧
    ∀ (y : Level[S,j + 1]), levelPoint S (j + 1) y ∈ S.Δy p.val →
      ∀ x : Pts (hS S), spectrum ℂ
        ((blockTransport t F (embedSite[S] j y) (hS S) x *
          (blockTransport t (averaged S U₀ j) (embedSite[S] j y) (hS S) x)⁻¹ : GLN) : Mat) ⊆
        Complex.slitPlane

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem principalAdmissibleFactorData_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    {U₀ W : E → Cfg[S]} {e₀ : E}
    (hU₀ : AnalyticOnDeterminingBlockAt S p 0 U₀ e₀)
    (hW : AnalyticOnDeterminingBlockAt S p 0 W e₀)
    (hChart : PrincipalAdmissibleTransformationAnalyticChart S t (U₀ e₀) (W e₀) p) :
    let F := fun e => principalAdmissibleFactorData S t (U₀ e) (W e)
    ∀ j ≤ p.val.1, AnalyticOnDeterminingBlockAt S p j (fun e => (F e j).1) e₀ ∧
      ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
        AnalyticAt ℂ (fun e => ((F e j).2 y : Mat)) e₀ := by
  intro F j
  induction j with
  | zero => exact fun _ => ⟨hW, fun _ _ => analyticAt_const⟩
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    obtain ⟨hField, hFactor⟩ := ih hlt.le
    obtain ⟨_, _, hMean, hTrans₀, _, hTrans, hLog⟩ := hChart j hlt
    have hBase := averaged_analyticAt_on_determining_block S p hSize hU₀
      (fun l hl => (hChart l hl).1) j hlt.le
    let r (e : E) := principalAdmissibleStepFactor S t (U₀ e) j (F e j).1
    have hStep (y : Level[S,j + 1]) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
        AnalyticAt ℂ (fun e => (r e y : Mat)) e₀ := by
      let z := embedSite[S] j y
      let T₀ (e : E) (x : Pts (hS S)) := blockTransport t (averaged S (U₀ e) j) z (hS S) x
      let T (e : E) (x : Pts (hS S)) := blockTransport t (F e j).1 z (hS S) x
      have h₀ x := blockTransport_analyticAt_on_determining_block_of_open_chart
        S t p hlt (hSize j hlt) hBase hTrans₀ y hy x
      have h₁ x := blockTransport_analyticAt_on_determining_block_of_open_chart
        S t p hlt (hSize j hlt) hField hTrans y hy x
      change AnalyticAt ℂ (fun e => (expMeanLogWith S slitLog (fun x => T e x * (T₀ e x)⁻¹) : Mat)) e₀
      refine expMeanLogWith_principal_analyticAt S (fun e x => T e x * (T₀ e x)⁻¹)
        e₀ (fun x => ?_) (hLog y hy)
      simp only [Units.val_mul]
      exact (h₁ x).fun_mul (inv_analyticAt (h₀ x))
    have hAvg := one_step_average_analyticAt_on_determining_block S p hlt (hSize j hlt) hField hMean
    refine ⟨?_, ?_⟩
    · intro μ y hy hy'
      simp only [F, admissibleFactorDataWith, Config.gauge, Units.val_mul]
      exact ((inv_analyticAt (hStep y hy)).fun_mul (hAvg μ y hy hy')).fun_mul (hStep _ hy')
    · intro y hy
      have hy₀ : levelPoint S j (embedSite[S] j y) ∈ S.Δy p.val := by
        rwa [levelPoint_up S (hlt.trans_le p.property.1)]
      simp only [F, admissibleFactorDataWith, Units.val_mul]
      exact (hFactor _ hy₀).fun_mul (hStep y hy)

/-- The full principal representative is jointly analytic in the input
configurations on the block chart. -/
theorem principalAdmissibleTransformation_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (U₀ W : E → Cfg[S]) (e₀ : E)
    (hU₀ : AnalyticOnDeterminingBlockAt S p 0 U₀ e₀)
    (hW : AnalyticOnDeterminingBlockAt S p 0 W e₀)
    (hChart : PrincipalAdmissibleTransformationAnalyticChart S t (U₀ e₀) (W e₀) p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (principalAdmissibleTransformation S t (U₀ e) (W e) x : Mat)) e₀ := by
  have hTop := (principalAdmissibleFactorData_analyticAt_on_determining_block S t p hSize
    hU₀ hW hChart p.val.1 le_rfl).2 _ (determining_centre_mem S p)
  let P := fun j => ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
    AnalyticAt ℂ (fun e => (admissibleBlockRepresentativeWith S t slitLog (U₀ e) (W e) p j y : Mat)) e₀
  have hRep : P 0 := by
    refine Nat.decreasingInduction' (motive := P) ?_ (Nat.zero_le p.val.1) ?_
    · intro j hj _ ih y hy
      let z := parent S j y
      let w := parentCoordinate S j y
      have hz := parent_mem_determining_block S p hj y hy
      have hU := averaged_analyticAt_on_determining_block S p hSize hU₀ (fun l hl => (hChart l hl).1) j hj.le
      have hW' := averaged_analyticAt_on_determining_block S p hSize hW (fun l hl => (hChart l hl).2.1) j hj.le
      have hA := blockTransport_analyticAt_on_determining_block_of_open_chart
        S t p hj (hSize j hj) hU (hChart j hj).2.2.2.1 z hz w
      have hB := blockTransport_analyticAt_on_determining_block_of_open_chart
        S t p hj (hSize j hj) hW' (hChart j hj).2.2.2.2.1 z hz w
      have he e : admissibleBlockRepresentativeWith S t slitLog (U₀ e) (W e) p j y =
          (transportFromParent S t (U₀ e) j y)⁻¹ *
          admissibleBlockRepresentativeWith S t slitLog (U₀ e) (W e) p (j + 1) z *
          transportFromParent S t (W e) j y := by
        unfold admissibleBlockRepresentativeWith
        rw [Axial.rep_of_lt hj]
      simp only [he, Units.val_mul]
      exact ((inv_analyticAt hA).fun_mul (ih z hz)).fun_mul hB
    · intro y _
      have he e : admissibleBlockRepresentativeWith S t slitLog (U₀ e) (W e) p p.val.1 y =
          ((principalAdmissibleFactorData S t (U₀ e) (W e) p.val.1).2
            (crd S p.val.1 p.val.2))⁻¹ := by
        unfold admissibleBlockRepresentativeWith
        rw [Axial.rep_of_ge (le_refl p.val.1)]
      simp only [he]
      exact inv_analyticAt hTop
  have hx' : levelPoint S 0 x ∈ S.Δy p.val := hx
  have he (e : E) : principalAdmissibleTransformation S t (U₀ e) (W e) x =
      admissibleBlockRepresentativeWith S t slitLog (U₀ e) (W e) p 0 x :=
    admissibleTransformationWith_on_block S t slitLog (U₀ e) (W e) p (Nat.zero_le _) x hx'
  simpa only [he] using hRep x hx'

/-- Joint holomorphy of the full principal admissible transformation
in the physical reference field and perturbation. -/
theorem principalAdmissibleTransformation_move_analyticAt_on_determining_block
    (S : SeqDom) (t : TransportRule) (p : BPt S)
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (U₀ : E → Cfg[S]) (A : E → Forms[S]) (e₀ : E)
    (hU₀ : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => (U₀ e μ z : Mat)) e₀)
    (hA : ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e => A e μ z) e₀)
    (hChart : PrincipalAdmissibleTransformationAnalyticChart S t (U₀ e₀)
      (AverageHolo.moveC (U₀ e₀) (aC S • A e₀)) p)
    (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
    AnalyticAt ℂ (fun e => (principalAdmissibleTransformation S t (U₀ e)
      (AverageHolo.moveC (U₀ e) (aC S • A e)) x : Mat)) e₀ := by
  refine principalAdmissibleTransformation_analyticAt_on_determining_block S t p hSize U₀
    (fun e => AverageHolo.moveC (U₀ e) (aC S • A e)) e₀ hU₀ ?_ hChart x hx
  intro μ z hz hz'
  simp only [AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply]
  exact ((NormedSpace.exp_analytic _).comp_of_eq
    (((hA μ z hz hz').fun_const_smul (c := aC S)).fun_const_smul (c := Complex.I)) rfl).fun_mul
      (hU₀ μ z hz hz')

end Analytic

end

end CoreLean.RetainedGauge
