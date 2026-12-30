module

public import CoreLean.WilsonLoop.Core.OperationSeedMeasurable
public import CoreLean.WilsonLoop.Core.SeedIdentificationTerms

/-!
# The mass estimate for a specified family of local terms

Core, `prop:r-local-terms`, `lem:operation-seeds`(iii).
The mass estimate must use the same terms as the comparison of assigned
terms. We therefore keep the family of functions explicit throughout.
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

/-- The clauses of Core `prop:r-local-terms`, with one identification for the
whole density and the Borel assertions for the terms on their domains. -/
structure SeedTermData (𝓡 : Φ.Run op hL ν K n hk.le)
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' CM e α κ' : ℝ)
    (ϱ : IndexedDensity C G (n + 1) hk) where
  hn : n + 1 ≤ Φ.D₀.toSeqDom.k
  terms : ∀ i (p : ϱ.Choice (op (n + 1)) i),
    OperationTerms (ϱ.formed i) (op (n + 1)) p.2.choice
  identification : ϱ.SeedIdentification (op (n + 1)).width
  isLocal : ∀ i p, (terms i p).IsLocal Φ hL op ν K.𝔫.F.γr ϱ.density.couplings
    p.1.extend p.2.treatsSmallOld hn α κ'
  agree : identification.SeedLocality terms
  borel : ∀ i p, (terms i p).IsSeedBorel
  mass : ∀ i (p : ϱ.Choice (op (n + 1)) i) (l : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index), 𝓡.IsLineage l →
    Φ.IsStepChild K (Φ.stepFactor ϱ) (l n le_rfl) i → ∀ X : p.2.choice.treated,
    ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n,
    ∃ Y : ((𝓡.after _ hh).density.term (l _ hh)).label.largeComponents,
      (C.pi _ (hh.trans hk.le)).unionSites Y.1 =
        (ϱ.density.term i).label.Z ((op (n + 1)).oldOrder (n + 1)) ∩
          (C.pi (n + 1) hk).unionSites X.1 ∧
      (terms i p).MassLe Φ hL op ν p.1.extend X
        (Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (l _ hh)) Y *
          ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) *
            logInv (Φ.s.ĝ (n + 1)) ^ e)))

variable {J : 𝓡.SeedTermData heM₁ E₁ β' CM e α κ' ϱ}

local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams (op (n + 1)))

/-- A representative of a seed with its marks, orientations and exterior fields.
The argument of the lumped term is the restriction of the common pair. -/
structure SeedRepresentative (J : 𝓡.SeedTermData heM₁ E₁ β' CM e α κ' ϱ) (σ : 𝕊) where
  i : ϱ.density.Index
  marks : ∀ q (hq : q.sites ⊆ (C.r (n + 1) hk).unionSites σ.1.cubes),
    ϱ.index i q = σ.1.marks ⟨q, hq⟩
  choice : (ϱ.density.term i).label.SmallOldChoice (op (n + 1)).toOperationParams
    (ϱ.oldComponents (op (n + 1)) i)
  treated : σ.1.component ∈ choice.choice.treated
  first : σ.1.component ∈ choice.choice.first
  r : SignedPerm (Fin 4) → (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op (n + 1)) i)
  orientation : ∀ R, (r R).extend σ.1.component = R
  x : (ϱ.density.term i).Field
  V : GField G (C.cellNum (n + 1))

namespace SeedRepresentative

variable {σ : ϱ.indexing.Seed Density.OperationMarks.historyMark (op (n + 1)).toOperationParams}
  (D : SeedRepresentative J σ)

abbrev Space : Type := Σ _ : SignedPerm (Fin 4),
  (ϱ.form D.i).RField (op (n + 1)) D.choice.choice σ.1.component

def seedMeasureSpace : Measure D.Space :=
  seedMeasure (ϱ.formed D.i) (op (n + 1)) D.choice.choice ⟨σ.1.component, D.treated⟩ D.x

instance : SigmaFinite D.seedMeasureSpace := by
  have hs (t : FormedTerm C G (n + 1)) (P : ROperationParams) (ρ : t.1.label.RChoice)
      (X : ρ.treated) (x : t.1.Field) : SigmaFinite (seedMeasure t P ρ X x) := inferInstance
  exact hs (ϱ.formed D.i) (op (n + 1)) D.choice.choice ⟨σ.1.component, D.treated⟩ D.x

def weight (q : BdArgs N C.size (n + 1) univ) (w : D.Space) : ℂ :=
  (J.terms D.i (D.r w.1, D.choice)).seedWeight Φ hL op ν (D.r w.1).extend
    ⟨σ.1.component, D.treated⟩ D.x D.V w.2 (q.1.restrict (subset_univ _), q.2)

/-- The majorant from the chain of the actual representative of a seed
(Core, `lem:operation-seeds`(iii), `prop:summed-factors`). -/
theorem weighted_seed_integral (hnext : 𝓡.IsNext hk ϱ)
    (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠) (q : BdArgs N C.size (n + 1) univ) :
    ∫⁻ z, ENNReal.ofReal ‖D.weight q z‖ ∂D.seedMeasureSpace ≤
      ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e -
        𝔠.reserve Φ.s (n + 1))) *
      stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)
        D.i ⟨σ.1.component, D.choice.choice.treated_subset D.treated⟩ := by
  let X : D.choice.choice.treated := ⟨_, D.treated⟩
  obtain ⟨l, hi, hch⟩ := 𝓡.exists_lineage_of_index n le_rfl (hnext.isStepOf.parent D.i).1
  have hl := isLineage_of_eq_parent (𝓡 := 𝓡) hch
  have hc : Φ.IsStepChild K (Φ.stepFactor ϱ) (l n le_rfl) D.i := by
    rw [hi]
    exact hnext.isStepOf.isStepChild D.i
  let b := CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e
  let d := 100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e
  let W := stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)
    D.i ⟨X.1, D.choice.choice.treated_subset X.2⟩
  let z := b + d - 𝔠.reserve Φ.s (n + 1)
  unfold seedMeasureSpace seedMeasure
  erw [Measure.lintegral_sigma, tsum_fintype]
  refine (sum_le_sum (g := fun _ ↦ (384 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp z) * W)) ?_).trans_eq ?_
  · intro R _
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num)]
    rw [show ((384 : ℝ≥0) : ℝ≥0∞) = 384 by norm_num]
    obtain ⟨hh, Y, hY, hm⟩ := J.mass D.i (D.r R, D.choice) l hl hc X
    have hw := creditWeight_mul_exp_le_stepWeight hΦ.toIsCreditSystem hnext
      (creditWeight_le_chainWeight hΦ 𝓡) hch hi (D.choice.treated_subset X.2)
      (D.choice.choice.treated_subset X.2) hh Y hY
    have h1 := MassLe.lintegral_seedWeight_le hm D.x D.V
      (fun _ ↦ (q.1.restrict (subset_univ _), q.2))
    have hμ : (ϱ.form D.i).refMeasure (op (n + 1)) D.choice.choice (fun _ ↦ R) X.1 =
        (ϱ.form D.i).refMeasure (op (n + 1)) D.choice.choice (D.r R).extend X.1 := by
      unfold DensityTerm.ComponentForm.refMeasure
      rw [D.orientation]
    erw [hμ]
    refine mul_le_mul' le_rfl (h1.trans (le_trans ?_ (mul_le_mul' le_rfl hw)))
    have hr₁ := hΦ.toIsCreditSystem.reserve_le_credit (hh.trans hk.le) Y.1
      (sInf {u | 𝓡.clocks _ hh (l _ hh) Y u})
    have hr₂ := hΦ.reserve_anti _ _ (Nat.le_succ_of_le hh) hk
    have cost (F : ℝ≥0∞) (c : ℝ) (h : 𝔠.reserve Φ.s (n + 1) ≤ c) :
        F * ENNReal.ofReal (Real.exp b) ≤ ENNReal.ofReal (Real.exp z) *
          (F * ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-d))) := by
      rw [mul_comm (ENNReal.ofReal (Real.exp z)), mul_assoc F, mul_assoc F,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      unfold z
      linarith only [h]
    exact cost _ _ (hr₂.trans hr₁)
  · rw [sum_const, card_univ, card_signedPerm, nsmul_eq_mul, ← mul_assoc]
    change _ * (ENNReal.ofReal (Real.exp z) * W) = ENNReal.ofReal (Real.exp z) * W
    norm_num [ENNReal.mul_inv_cancel]

/-- The full nonnegative integral used to bound the mass on any retained part. -/
def mass (q : BdArgs N C.size (n + 1) univ) : ℝ≥0 :=
  (∫⁻ z, ENNReal.ofReal ‖D.weight q z‖ ∂D.seedMeasureSpace).toNNReal

theorem mass_eq (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (q : BdArgs N C.size (n + 1) univ) :
    (D.mass q : ℝ≥0∞) = ∫⁻ z, ENNReal.ofReal ‖D.weight q z‖ ∂D.seedMeasureSpace := by
  have hn (j : ℕ) (hj : j ≤ n) : ∀ i X, 𝓡.chainWeight 𝔠.e j hj i X ≠ ∞ := by
    induction j with
    | zero => intro i X; simp [chainWeight]
    | succ j ih =>
      intro i X
      rw [chainWeight, operationWeight, stepWeight]
      refine ENNReal.mul_ne_top ?_
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun Y _ ↦
          ih (Nat.le_of_succ_le hj) _ Y))
      split <;> norm_num
  refine ENNReal.coe_toNNReal (ne_top_of_le_ne_top ?_ (D.weighted_seed_integral hnext hΦ q))
  unfold stepWeight
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun Y _ ↦ hn n le_rfl _ Y))

end SeedRepresentative

end CoreLean.WilsonLoop.StepFrame.Run

end
