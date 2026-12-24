module

public import CoreLean.RetainedAdmissibleCauchy
public import CoreLean.BlockFormDirichletProjection

@[expose] public section

/-! Algebraic and support properties for the admissibility remainder. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open RelativeAverage SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

private lemma exteriorDeterminingPoint (S : SeqDom) (D : Set (Fine[S]))
    (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ D) (b : BPt S)
    (hbD : ptOfBP S b ∉ BD S D) : b.val.1 = 0 ∧ ptOfBP S b ∉ D := by
  classical
  let y := ptOfBP S b
  obtain ⟨hy, hb⟩ := ptOfBP_spec S b
  have hbc (x : Fine[S]) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) : bc S.toDomSeq x = y := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy
    have hz' : bc S.toDomSeq z = y := hz
    exact ((fiber_eq S.toDomSeq z x).mpr (by rw [hz']; exact (Finset.mem_filter.mp hx).2)).trans hz'
  have hsc (x : Fine[S]) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
      S.toDomSeq.sc x = S.toDomSeq.sc y := by rw [← sc_bc S.toDomSeq x, hbc x hx]
  have hy₀ : S.toDomSeq.sc y = 0 := by
    by_contra hn
    apply hbD
    refine (mem_BD S).mpr ⟨hy, fun x hx => hD x ?_⟩
    exact S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff x 1).mpr (by rw [hsc x hx]; omega))
  refine ⟨?_, ?_⟩
  · rw [← hb]
    exact hy₀
  · intro hyD
    apply hbD
    refine (mem_BD S).mpr ⟨hy, fun x hx => ?_⟩
    have he := hbc x hx
    have hz := (hsc x hx).trans hy₀
    have hxy : x = y := by
      have hc : Blocks.cen S.toDomSeq.L 0 x = x := by
        funext i
        simp [Blocks.cen, Blocks.cen1, Blocks.half]
      simpa only [bc, hz, hc] using he
    exact hxy ▸ hyD

/-- At a fine determining point the admissibility logarithm is the gauge
parameter itself, so that its nonlinear remainder vanishes. -/
lemma admissibilityRemainder_scale_zero (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (y : BPt S) (hy : y.val.1 = 0)
    (hlam : ‖lam (crd S 0 y.val.2)‖ < Real.log 2) :
    admissibilityRemainder S U₀ A lam y = 0 := by
  have hFactor (A' : Forms[S]) : determiningSiteFactor S U₀ A' y = 1 := by
    obtain ⟨⟨j, point⟩, _⟩ := y
    change j = 0 at hy
    subst j
    rfl
  have hNorm : ‖Complex.I • lam (crd S 0 y.val.2)‖ < Real.log 2 := by
    simpa [norm_smul] using hlam
  change admissibilityLog S U₀ A lam y - Qpseq S (fun _ => True) logUnit U₀ lam y = 0
  rw [Qpseq_scale_zero S _ _ U₀ lam y hy]
  simp only [admissibilityLog, admissibilityProduct, hFactor, _root_.inv_one, one_mul, mul_one,
    expU_val, LogM_exp hNorm, smul_smul]
  rw [show (1 / Complex.I : ℂ) * Complex.I = 1 by field_simp, one_smul, sub_self]

/-- At points outside the coarse Dirichlet set the remainder vanishes
because the block is a fine singleton and the parameter is zero there. -/
theorem admissibilityRemainder_zero_outside (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Fine[S])) (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ D)
    (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S]) (hLam : piF0 hG D lam = lam)
    (y : BPt S) (hyD : ptOfBP S y ∉ BD S D) :
    admissibilityRemainder S U₀ A lam y = 0 := by
  obtain ⟨hy, hOut⟩ := exteriorDeterminingPoint S D hD y hyD
  have he : D.indicator (fun x => piProj hG (lam x)) (ptOfBP S y) = lam (ptOfBP S y) :=
    congrFun hLam _
  rw [Set.indicator_of_notMem hOut] at he
  apply admissibilityRemainder_scale_zero S U₀ A lam y hy
  change ‖lam (ptOfBP S y)‖ < Real.log 2
  rw [← he, norm_zero]
  exact Real.log_pos (by norm_num)

/-- The group chart for the two site factors gives a real admissibility
logarithm, and with the real scalar average this gives the supported real
coarse remainder. -/
theorem admissibilityRemainder_supported_real_of_logChart (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) {δ : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ δ →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (D : Set (Fine[S])) (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ D)
    (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S]) (hLam : piF0 hG D lam = lam)
    (hNear : ∀ y, ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ ≤ δ)
    (hMem : ∀ y, admissibilityProduct S U₀ A lam y ∈ G.carrier)
    (hQ : ∀ y, Qpseq S (fun _ => True) logUnit U₀ lam y ∈ G.lie) :
    piB S hG D (admissibilityRemainder S U₀ A lam) = admissibilityRemainder S U₀ A lam ∧
      ∀ y, admissibilityRemainder S U₀ A lam y ∈ G.lie := by
  have hReal (y : BPt S) : admissibilityRemainder S U₀ A lam y ∈ G.lie := by
    have hΥ : admissibilityLog S U₀ A lam y ∈ G.lie :=
      hLog _ (hMem y) (hNear y)
    change admissibilityLog S U₀ A lam y - Qpseq S (fun _ => True) logUnit U₀ lam y ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ hΥ _ (G.neg_mem_lie (hQ y))
  refine ⟨?_, hReal⟩
  funext y
  rw [piB_apply]
  by_cases hyD : ptOfBP S y ∈ BD S D
  · rw [ite_eq_left hyD, piProj_self hG (G.lie_subset_lieC (hReal y))]
  · rw [ite_eq_right hyD, admissibilityRemainder_zero_outside S hG D hD U₀ A lam hLam y hyD]

/-- Choose the real logarithm chart for the supported admissibility remainder. -/
theorem admissibilityRemainder_supported_real_of_product (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Set (Fine[S])), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ D) →
      ∀ (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S]), piF0 hG D lam = lam →
      (∀ y, ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ ≤ δ) →
      (∀ y, admissibilityProduct S U₀ A lam y ∈ G.carrier) →
      (∀ y, Qpseq S (fun _ => True) logUnit U₀ lam y ∈ G.lie) →
      piB S hG D (admissibilityRemainder S U₀ A lam) = admissibilityRemainder S U₀ A lam ∧
        ∀ y, admissibilityRemainder S U₀ A lam y ∈ G.lie := by
  obtain ⟨δ, hδ, _, hLog⟩ := log_mem_lie G hGc
  exact ⟨δ, hδ, admissibilityRemainder_supported_real_of_logChart S hG
    (fun W hW hNear => (hLog W hW δ hNear le_rfl).1)⟩

/-- A zero of the concrete admissibility equation gives the admissibility
condition required by the Landau correction. -/
theorem admissible_of_admissibilityRemainder_eq (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (u₁ : Fine[S] → GLN)
    (hGauge : (AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge
        (fun x => (expU (Complex.I • lam x))⁻¹) =
      AverageHolo.moveC U₀ (PairConcrete.aC S • correctedField S U₀ A lam))
    (hAdmissible : Admissible S .mean U₀ u₁)
    (hAx : InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (PairConcrete.aC S • A)).gauge u₁))
    (hDomain : ∀ y, AdmissibilityBlockDomain S U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • A)) u₁ y)
    (hDomain' : ∀ y, AdmissibilityBlockDomain S U₀
      (AverageHolo.moveC U₀ (PairConcrete.aC S • correctedField S U₀ A lam))
      (fun x => u₁ x * expU (Complex.I • lam x)) y)
    (hNear : ∀ y, ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ < 1)
    (hEq : Qpseq S (fun _ => True) logUnit U₀ lam + admissibilityRemainder S U₀ A lam = 0) :
    Admissible S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)) := by
  intro y
  have he := congrFun hEq y
  change _ + (admissibilityLog S U₀ A lam y - _) = 0 at he
  have hZero : admissibilityLog S U₀ A lam y = 0 := by
    calc
      _ = Qpseq S (fun _ => True) logUnit U₀ lam y +
        (admissibilityLog S U₀ A lam y - Qpseq S (fun _ => True) logUnit U₀ lam y) := by abel
      _ = 0 := he
  rw [← admissibilityProduct_eq_averagedGauge S U₀ A lam u₁ y hGauge hAdmissible hAx
    (hDomain y) (hDomain' y), ← exp_admissibilityLog S U₀ A lam y (hNear y), hZero]
  simp

end

end CoreLean.RetainedGauge
