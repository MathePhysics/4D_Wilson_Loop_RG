module

public import CoreLean.WilsonLoop.Core.OperationSeedCount
public import CoreLean.WilsonLoop.Core.SeedIdentificationLocal
public import CoreLean.WilsonLoop.Core.SeedIdentificationMass

/-!
# Exponentiation on the retained fields of a seed

Core, `lem:operation-seeds`, `prop:seed-exponentiation`(iii).
The retained fields form a measurable subspace on each orientation part.
For the mass estimate we use the full nonnegative integral, so discarding
fields can only improve the bound.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop.StepFrame.Run

open Cubes CubeGrid Label OperationTerms Density.HistoryIndexing.Seed
open PolymerGrid (NotSim C7 kappa2)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Φ : StepFrame C G} {hL : 28 ≤ C.L}
  {op : ℕ → ROperationParams} {ν : LumpedNumbers} {K : StepConsts G}
  {𝓡 : Φ.Run op hL ν K n hk.le} {ϱ : IndexedDensity C G (n + 1) hk}
  {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' CM e α κ' : ℝ} {𝔠 : CreditData}
  {J : 𝓡.SeedTermData heM₁ E₁ β' CM e α κ' ϱ}

local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams (op (n + 1)))

namespace SeedRepresentative

/-- The fields retained in `lem:operation-seeds` at a fixed pair. Each part
has the domain conditions of the component integral. -/
structure RetainedSeed {σ : 𝕊} (D : SeedRepresentative J σ)
    (q : BdArgs N C.size (n + 1) univ) where
  part : SignedPerm (Fin 4) → Set ((ϱ.form D.i).RField (op (n + 1)) D.choice.choice σ.1.component)
  measurable : ∀ R, MeasurableSet (part R)
  box : ∀ R, (ϱ.density.term D.i).label.IsBoxWeightMeasurable (op (n + 1)) σ.1.component
    (Φ.c.stageNumbers Φ.s.g) ((D.r R).extend σ.1.component) ν.smallness
  args : ∀ R,
    let t := ϱ.formed D.i
    let ρ := D.choice.choice
    let T := J.terms D.i (D.r R, D.choice)
    let X : ρ.treated := ⟨σ.1.component, D.treated⟩
    let y := replaceField (t := t) (ρ := ρ) (op (n + 1))
      ⟨X.1, ρ.treated_subset X.2⟩ D.x D.V
    let F := fun ψ : part R ↦ t.1.fluct (y ψ.1).1
    let p := fun ψ : part R ↦ operationPending t (op (n + 1)) ρ (y ψ.1).1 (y ψ.1).2
    (∀ ψ : part R, Φ.IsOperationPoint hL op ν t (D.r R).extend ρ (y ψ.1).1 (y ψ.1).2) ∧
    (∀ ψ : part R, (q.1.restrict (subset_univ _), q.2) ∈ T.lumpedArguments Φ hL op X (F ψ) (p ψ)) ∧
    (T.lumped X).term.IsSeedRead G {(T.lumped X).cube} F p (fun _ : part R ↦ (q.1.restrict (subset_univ _), q.2))

variable {q : BdArgs N C.size (n + 1) univ}

namespace RetainedSeed

variable {σ : ϱ.indexing.Seed Density.OperationMarks.historyMark (op (n + 1)).toOperationParams}
  {D : SeedRepresentative J σ} (U : D.RetainedSeed q)

def retained : Set D.Space := {w | w.2 ∈ U.part w.1}

def retainedWeight (w : U.retained) : ℂ := D.weight q w

/-- The component coordinates prescribed in every family by a single seed. -/
def retainedValue (w : U.retained) : ϱ.SeedValue σ.1.component where
  i := D.i
  mem := D.choice.choice.treated_subset D.treated
  old := w.1.2.1
  V := GField.glue _ w.1.2.2 D.V
  r := w.1.1

theorem measurable_retained : MeasurableSet U.retained := by
  exact (MeasurableSpace.measurableSet_iInf
    (m := fun R ↦ MeasurableSpace.map (Sigma.mk R) inferInstance)).2 U.measurable

theorem measurable_retainedWeight :
    Measurable U.retainedWeight := by
  intro Z hZ
  apply MeasurableSet.of_subtype_image
  apply (MeasurableSpace.measurableSet_iInf
    (m := fun R ↦ MeasurableSpace.map (Sigma.mk R) inferInstance)).2
  intro R
  have hR := (J.borel D.i (D.r R, D.choice)).measurable_seedWeight
    (Φ := Φ) (hL := hL) (ν := ν) (r := (D.r R).extend)
    ⟨σ.1.component, D.treated⟩ D.x D.V (U.box R)
    (measurable_subtype_coe : Measurable (Subtype.val : U.part R → _)) (fun ψ ↦ (q.1.restrict (subset_univ _), q.2))
    (U.args R).1 (U.args R).2.1 (U.args R).2.2
  change MeasurableSet (Sigma.mk R ⁻¹' (Subtype.val '' (U.retainedWeight ⁻¹' Z)))
  have he : Sigma.mk R ⁻¹' (Subtype.val '' (U.retainedWeight ⁻¹' Z)) =
      Subtype.val '' ((fun ψ : U.part R ↦ D.weight q ⟨R, ψ⟩) ⁻¹' Z) := by
    ext ψ
    constructor
    · rintro ⟨⟨z, hz⟩, hw, he⟩
      change z = ⟨R, ψ⟩ at he
      subst z
      exact ⟨⟨ψ, hz⟩, hw, rfl⟩
    · rintro ⟨⟨z, hz⟩, hw, rfl⟩
      exact ⟨⟨⟨R, z⟩, hz⟩, hw, rfl⟩
  rw [he]
  exact (U.measurable R).subtype_image (hR hZ)

end RetainedSeed

variable [Fintype (ϱ.indexing.Seed Density.OperationMarks.historyMark (op (n + 1)).toOperationParams)]

/-- The system of `lem:operation-seeds` with the retained spaces, allowing
an empty part and even an empty space of fields for a seed. -/
def retainedSystem (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (i₀ : ϱ.density.Index) (D : ∀ σ : 𝕊, SeedRepresentative J σ)
    (U : ∀ σ, (D σ).RetainedSeed q) :
    SeedSystem (C.pi (n + 1) hk).num (fun σ ↦ ↥(U σ).retained) where
  toSeedFamilies := Density.HistoryIndexing.seedFamilies Density.OperationMarks.historyMark
    (op (n + 1)).toOperationParams i₀ hnext.isConstructed.isLocal.2.1.labelsLocal
    hnext.isConstructed.isLocal.2.2
  measure σ := (D σ).seedMeasureSpace.comap (Subtype.val : (U σ).retained → (D σ).Space)
  sigmaFinite σ := by
    refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
    rw [map_comap_subtype_coe (U σ).measurable_retained]
    infer_instance
  majorant σ w := ‖(U σ).retainedWeight w‖₊
  measurable_majorant σ := ((U σ).measurable_retainedWeight).nnNorm
  mass σ := (D σ).mass q
  lintegral_majorant_le σ := by
    rw [(D σ).mass_eq hnext hΦ q]
    refine le_trans ?_ (setLIntegral_le_lintegral (μ := (D σ).seedMeasureSpace)
      (U σ).retained (fun z ↦ ENNReal.ofReal ‖(D σ).weight q z‖))
    rw [← lintegral_subtype_comap (U σ).measurable_retained]
    exact lintegral_mono fun w ↦ (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm.le
  terms F := (Cubes.domains (C.pi (n + 1) hk).num).filter fun Y ↦
    ∃ σ ∈ F, NotSim Y (σ.1.body (op (n + 1)).width)
  isConn_of_mem_terms _ _ _ hY := Cubes.mem_domains.1 (mem_filter.1 hY).1
  exists_notSim_of_mem_terms _ _ _ hY := (mem_filter.1 hY).2
  mem_terms_union_iff F E _ _ Y _ hfar := by
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, hσ, hy⟩
      exact ⟨σ, (mem_union.1 hσ).resolve_right (fun he ↦ hfar σ he hy), hy⟩
    · rintro ⟨σ, hσ, hy⟩
      exact ⟨σ, mem_union_left _ hσ, hy⟩

/-- Sum the masses of all marked seeds in one box. The history weights of
their representatives sum to at most one (Core, `lem:operation-seeds`(iii)). -/
theorem seedMassSup_bound (hnext : 𝓡.IsNext hk ϱ)
    (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    {b : ℝ} (hc : (op (n + 1)).IsActive C (n + 1) →
      CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e ≤ b)
    (D : ∀ σ : 𝕊, SeedRepresentative J σ) (q : BdArgs N C.size (n + 1) univ) :
    (seedMassSup (fun σ ↦ (D σ).mass q) : ℝ) ≤ Real.exp (b - 𝔠.reserve Φ.s (n + 1)) := by
  let z := Real.exp (b - 𝔠.reserve Φ.s (n + 1))
  change seedMassSup (fun σ ↦ (D σ).mass q) ≤ (⟨z, (Real.exp_pos _).le⟩ : ℝ≥0)
  refine Finset.sup_le fun X _ ↦ ENNReal.coe_le_coe.1 ?_
  have h := sum_seedMarkWeight hΦ hb hnext (fun σ ↦ (D σ).i)
    (fun σ ↦ (D σ).choice.treated_subset (D σ).treated) (fun σ ↦ (D σ).marks) X
  rw [ENNReal.ofNNReal_finsetSum]
  refine le_trans ?_ ((mul_le_mul' (le_refl (ENNReal.ofReal z)) h).trans_eq
    ((mul_one _).trans (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le)))
  rw [mul_sum]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [(D σ).mass_eq hnext hΦ q]
  have ha := ((D σ).choice.treatsSmallOld _ (D σ).treated).isActive
  exact ((D σ).weighted_seed_integral hnext hΦ q).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub (hc ha) le_rfl))) le_rfl)

/-- **The data for exponentiation and the logarithm** (Core, `lem:operation-seeds`,
`prop:seed-exponentiation`(iii)). The numerical hypotheses are the conclusions
of `forSmall_count`, `forSmall_seedChainCost` and
`exists_forSmall_operationSeedConditions_two`. -/
theorem operation_seeds (hnext : 𝓡.IsNext hk ϱ)
    (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    {CS C₁₄ κ : ℝ} (hc : (op (n + 1)).IsActive C (n + 1) →
      CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e ≤
      4 * CS * logInv (Φ.s.ĝ (n + 1)) ^ e * CreditData.stepsToTreatment C op (n + 1) +
        2 * C₁₄ * (C.M : ℝ) ^ 5 + 2)
    (hnumbers : SeedConditions (operationSeedSize (op (n + 1)).width (C.R (n + 1)))
      (operationSeedTau (op (n + 1)).width (CreditData.stepsToTreatment C op (n + 1)) C.M
        CS C₁₄ 𝔠.cstar e 𝔠.pstar (logInv (Φ.s.ĝ (n + 1)))) (2 * α) κ κ')
    (i₀ : ϱ.density.Index) {B : Finset (Finset (C.pi (n + 1) hk).Idx)}
    (b : ∀ X ∈ B, ϱ.SeedValue X) (D : ∀ σ : 𝕊, SeedRepresentative J σ)
    (U : ∀ σ, (D σ).RetainedSeed q)
    (R : IndexedDensity.SeedReadings J.identification i₀ b (fun σ ↦ (U σ).retainedValue)
      J.terms q (retainedSystem hnext hΦ i₀ D U)) :
    let g := C.pi (n + 1) hk
    let M := operationSeedSize (op (n + 1)).width (C.R (n + 1))
    let τ := operationSeedTau (op (n + 1)).width (CreditData.stepsToTreatment C op (n + 1)) C.M
      CS C₁₄ 𝔠.cstar e 𝔠.pstar (logInv (Φ.s.ĝ (n + 1)))
    let S := retainedSystem hnext hΦ i₀ D U
    let w := seedFamilyWeight (fun σ ↦ (U σ).retainedWeight)
    let f := R.difference
    let Ξ := S.partitionFunction w f
    let L := fun X ↦ polymerLog (domains g.num) (fun Z ↦ S.activity w f Z) X
    S.IsBounded M τ ∧ S.IsLocalData (g.seedTermBound (2 * α) κ') w f ∧ Ξ ≠ 0 ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Set.Icc 0 1) ∧ l 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (l t) =
          polymerSum (domains g.num) fun Z ↦ (t : ℂ) * S.activity w f Z) ∧
        Complex.exp (l 1) = Ξ ∧ l 1 = ∑ X ∈ domains g.num, L X) ∧
      (∀ X, L X ≠ 0 → IsConn X ∧ ∃ σ, S.body σ ⊆ X) ∧
      ∀ X, ‖L X‖ ≤ C7 * seedEpsilon M τ κ * Real.exp (-(κ - 1 - kappa2) * g.linSize X) := by
  intro g M τ S w f Ξ L
  have hsize : S.IsBounded M τ := by
    have h := isBounded_operationSeed (I := ϱ.indexing)
      (m := Density.OperationMarks.historyMark) (P := (op (n + 1)).toOperationParams)
      S (fun _ ↦ rfl)
    refine ⟨h.card_body_le, fun Q ↦ (h.sum_mass_le Q).trans ?_⟩
    have hsup := seedMassSup_bound hnext hΦ hb hc D q
    unfold CreditData.reserve CreditData.gain at hsup
    rw [show 𝔠.cstar * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar / 4 =
        𝔠.cstar / 4 * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar by ring] at hsup
    exact mul_le_mul_of_nonneg_left hsup (by positivity)
  have hw := hΦ.toIsCreditSystem.width_ge (n + 1) n.succ_pos hk
  have hα : 0 ≤ α := by linarith only [hnumbers.alpha_nonneg]
  have hlocal : S.IsLocalData (g.seedTermBound (2 * α) κ') w f :=
    R.isLocalData J.isLocal J.agree J.borel hnext.isConstructed.stateLocal hw hα (fun _ ↦ rfl)
      (fun σ ↦ (U σ).retainedWeight) (fun σ ↦ (U σ).measurable_retainedWeight)
      (fun _ _ ↦ rfl)
  exact ⟨hsize, hlocal, g.seed_exponentiation hsize hnumbers hlocal⟩

end SeedRepresentative

end CoreLean.WilsonLoop.StepFrame.Run

end
