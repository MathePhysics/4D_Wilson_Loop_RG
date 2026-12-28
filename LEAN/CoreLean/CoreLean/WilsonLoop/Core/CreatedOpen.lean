module

public import CoreLean.WilsonLoop.Core.CreatedFunction
public import CoreLean.WilsonLoop.Core.OpenDomains
public import CoreLean.WilsonLoop.Core.PairSpaceChart

@[expose] public section

/-!
# The domains of the new terms are open

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii). A chart of representatives at a pair covers the pairs near it: the logarithm gives the coordinates
`(A', 𝐉)` of every pair with values in `G^c` and `𝔤^c` near the given one, over the same gauge field, and these coordinates lie in the open set of the chart.

* `exists_coords_nhds`: the coordinates of the pairs near a given pair (`lem:logarithm`).
* `FluctStep.createdDom_nhds`: the domain of a new term contains the pairs near each of its pairs.
* `WilsonLoop.PairOn.isRelOpen_of_nhds`: the same for the pairs of the density.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices in
/-- **A set which contains the pairs near each of its pairs** is open in the set of the pairs with values in `G^c` and `𝔤^c`. -/
theorem PairOn.isRelOpen_of_nhds {N n : ℕ} [NeZero n] {G : GaugeGroup N} {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
    {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))
    {D : Set (RetainedSmallField.PairOn (N := N) S' X')}
    (hD : ∀ q ∈ D, ∀ᶠ a in 𝓝 (pairCoords S' q), ∀ q' : RetainedSmallField.PairOn (N := N) S' X', pairCoords S' q' = a → q' ∈ PairManifold S' G X' → q' ∈ D) :
    PairOn.IsRelOpen G {q : PairOn N X | pairOnEquiv hX q ∈ D} := by
  intro q hq _
  have hco : ∀ p : PairOn N X, (pairCoordsEquivAmbient hX).symm p.toAmbient = pairCoords S' (pairOnEquiv hX p) := fun p => by
    rw [ContinuousLinearEquiv.symm_apply_eq, pairCoordsEquivAmbient_pairCoords, Equiv.symm_apply_apply]
  have h1 : Tendsto (pairCoordsEquivAmbient (N := N) hX).symm (𝓝 q.toAmbient) (𝓝 (pairCoords S' (pairOnEquiv hX q))) := by
    rw [← hco]; exact (pairCoordsEquivAmbient (N := N) hX).symm.continuous.tendsto _
  refine (h1.eventually (hD _ hq)).mono fun a ha q' hq' hc => ha _ ?_ ?_
  · rw [← hq', hco]
  · rw [mem_pairManifold_iff hX, Equiv.symm_apply_apply]
    exact hc

end WilsonLoop

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The coordinates `(A', 𝐉)` of the pairs near a given pair**, over one gauge field. -/
theorem exists_coords_nhds (hGc : IsClosed G.mats) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier) {q₀ : PairOn (N := N) S Z} {z₀ : PairTerms.PCX hG S Z}
    (hz₀ : ∀ b, ‖PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 / 1024) (h0 : PairTerms.mkPair hG S U z₀ = q₀) :
    ∃ e : PairCoords (N := N) S Z → PairTerms.PCX hG S Z, ContinuousAt e (pairCoords S q₀) ∧ e (pairCoords S q₀) = z₀ ∧
      ∀ᶠ a in 𝓝 (pairCoords S q₀), ∀ q : PairOn (N := N) S Z, pairCoords S q = a → q ∈ PairManifold S G Z → PairTerms.mkPair hG S U (e a) = q := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have ha0 : Complex.I * PairConcrete.aC S ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hln : (1 / 1024 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  obtain ⟨W, hW⟩ : ∃ W : XBonds S Z → PairCoords (N := N) S Z → Matrix (Fin N) (Fin N) ℂ,
      W = fun b a => a.1 b * (((U b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hWv : ∀ b (q : PairOn (N := N) S Z), W b (pairCoords S q) = (((q.1 b * (U b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) :=
    fun b q => by rw [hW]; rfl
  have hW₀ : ∀ b, W b (pairCoords S q₀) = NormedSpace.exp (Complex.I • (PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ))) := fun b => by
    rw [hWv, ← h0]
    show ((expU ((Complex.I * PairConcrete.aC S) • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)) * U b * (U b)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [mul_inv_cancel_right, expU_val, mul_smul]
  have hs : ∀ b, ‖Complex.I • (PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ))‖ < Real.log 2 := fun b => by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (hz₀ b).trans_lt hln
  have h1 : ∀ b, ‖W b (pairCoords S q₀) - 1‖ < 1 := fun b => by rw [hW₀]; exact norm_exp_sub_one_lt_one (hs b)
  have hWc : ∀ b, Continuous (W b) := fun b => by
    rw [hW]; exact ((continuous_apply b).comp continuous_fst).mul continuous_const
  refine ⟨fun a => (fun b => projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b a)), fun b => projC hG (a.2 b)), ?_, ?_, ?_⟩
  · refine ContinuousAt.prodMk (continuousAt_pi.2 fun b => ?_) (continuousAt_pi.2 fun b => ?_)
    · exact (projC hG).continuous.continuousAt.comp (((analyticOnNhd_LogM _ (h1 b)).continuousAt.comp (hWc b).continuousAt).const_smul (Complex.I * PairConcrete.aC S)⁻¹)
    · exact ((projC hG).continuous.comp ((continuous_apply b).comp continuous_snd)).continuousAt
  · refine Prod.ext (funext fun b => Subtype.ext ?_) (funext fun b => Subtype.ext ?_)
    · show ((projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b (pairCoords S q₀))) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [hW₀, LogM_exp (hs b), smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, one_smul]
      exact projC_of_mem hG (z₀.1 b).2
    · show ((projC hG (q₀.2 b) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [← h0]
      exact projC_of_mem hG (z₀.2 b).2
  · have h2 : ∀ᶠ a in 𝓝 (pairCoords S q₀), ∀ b, ‖W b a - 1‖ < 1 ∧
        ∀ g ∈ G.complexified ⊔ G.carrier, (g : Matrix (Fin N) (Fin N) ℂ) = W b a → LogM (W b a) ∈ G.lieC := by
      refine eventually_all.2 fun b => ?_
      have hcb := (hWc b).continuousAt (x := pairCoords S q₀)
      refine (hcb.eventually ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (h1 b))).and
        (hcb.eventually (p := fun M => ∀ g ∈ G.complexified ⊔ G.carrier, (g : Matrix (Fin N) (Fin N) ℂ) = M → LogM M ∈ G.lieC) ?_)
      rw [hW₀]
      exact GaugeGroup.eventually_logM_mem_lieC_nhds_exp G ((G.lieCSubmodule hG).smul_mem _ (z₀.1 b).2) (hz₀ b)
    filter_upwards [h2] with a hv q hqa hq
    subst hqa
    refine Prod.ext (funext fun b => Units.ext ?_) (funext fun b => projC_of_mem hG (hq b).2)
    have h3 : LogM (W b (pairCoords S q)) ∈ G.lieC := (hv b).2 _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left (hq b).1)
      (Subgroup.mem_sup_right (G.carrier.inv_mem (hU b)))) (hWv b q).symm
    show ((expU ((Complex.I * PairConcrete.aC S) • ((projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b (pairCoords S q))) : G.lieCSubmodule hG) :
      Matrix (Fin N) (Fin N) ℂ)) * U b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [projC_of_mem hG ((G.lieCSubmodule hG).smul_mem _ h3), smul_smul, mul_inv_cancel₀ ha0, one_smul, Units.val_mul, expU_val, exp_LogM (hv b).1, hWv,
      ← Units.val_mul, inv_mul_cancel_right]

/-- The operation `q ↦ innerPair q` in the ambient coordinates. -/
def innerCoords (S : SeqDom) (W : Set (Tor (ellT S.L S.mT))) (a : PairCoords (N := N) S W) : PairCoords (N := N) S W :=
  (a.1, fun b => if InnerBond b then a.2 b else 0)

omit [NeZero N] in
theorem continuous_innerCoords {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))} : Continuous (innerCoords (N := N) S W) := by
  refine continuous_fst.prodMk (continuous_pi fun b => ?_)
  by_cases h : InnerBond b
  · simp only [ite_eq_left h]; exact (continuous_apply b).comp continuous_snd
  · simp only [ite_eq_right h]; exact continuous_const

namespace FluctStep

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {I : X.CreatedInput O}
  {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- **The domain of a new term contains the pairs near each of its pairs** with values in `G^c` and `𝔤^c`. -/
theorem createdDom_nhds (hGc : IsClosed G.mats) {q : PairOn (N := N) 𝒢.S (X.gs Z)} (hq : q ∈ createdDom I Z) :
    ∀ᶠ a in 𝓝 (pairCoords 𝒢.S q), ∀ q' : PairOn (N := N) 𝒢.S (X.gs Z), pairCoords 𝒢.S q' = a → q' ∈ PairManifold 𝒢.S G (X.gs Z) → q' ∈ createdDom I Z := by
  obtain ⟨c⟩ := hq
  obtain ⟨e, he, he₀, hev⟩ := exists_coords_nhds hGc (U := c.f.U) (c.f.rep c.z₀ c.mem).rep.real_mem (q₀ := innerPair q)
    (z₀ := innerC hG 𝒢.S (X.gs Z) (c.E c.z₀)) (fun b => (c.small b).le) ((c.fam _ c.mem).symm.trans c.at_eq)
  have hin : Tendsto (innerCoords (N := N) 𝒢.S (X.gs Z)) (𝓝 (pairCoords 𝒢.S q)) (𝓝 (pairCoords 𝒢.S (innerPair q))) :=
    continuous_innerCoords.tendsto (pairCoords 𝒢.S q)
  -- the coordinates of the chart
  obtain ⟨y, hy⟩ : ∃ y : PairCoords (N := N) 𝒢.S (X.gs Z) → Fin c.m → ℂ, y = fun a =>
      c.E.symm (innerC hG 𝒢.S (X.gs Z) (e (innerCoords 𝒢.S (X.gs Z) a)) + (c.E c.z₀ - innerC hG 𝒢.S (X.gs Z) (c.E c.z₀))) := ⟨_, rfl⟩
  have hEy : ∀ a, c.E (y a) = innerC hG 𝒢.S (X.gs Z) (e (innerCoords 𝒢.S (X.gs Z) a)) + (c.E c.z₀ - innerC hG 𝒢.S (X.gs Z) (c.E c.z₀)) := fun a => by
    rw [hy]; exact c.E.apply_symm_apply _
  have hyt : Tendsto y (𝓝 (pairCoords 𝒢.S q)) (𝓝 c.z₀) := by
    have h1 : Tendsto (fun a => innerC hG 𝒢.S (X.gs Z) (e (innerCoords 𝒢.S (X.gs Z) a)) + (c.E c.z₀ - innerC hG 𝒢.S (X.gs Z) (c.E c.z₀)))
        (𝓝 (pairCoords 𝒢.S q)) (𝓝 (c.E c.z₀)) := by
      have h2 := (((innerC hG 𝒢.S (X.gs Z)).continuous.tendsto _).comp (he.tendsto.comp hin)).add_const (c.E c.z₀ - innerC hG 𝒢.S (X.gs Z) (c.E c.z₀))
      rw [he₀, innerC_innerC, add_sub_cancel] at h2
      exact h2
    have h3 := (c.E.symm.continuous.tendsto (c.E c.z₀)).comp h1
    rw [c.E.symm_apply_apply] at h3
    rw [hy]; exact h3
  have hsm : ∀ᶠ a in 𝓝 (pairCoords 𝒢.S q), ∀ b, ‖PairConcrete.aC 𝒢.S • (((c.E (y a)).1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024 := by
    refine eventually_all.2 fun b => ?_
    have h1 : Continuous fun z : Fin c.m → ℂ => ‖PairConcrete.aC 𝒢.S • (((c.E z).1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)‖ :=
      ((continuous_subtype_val.comp ((continuous_apply b).comp (continuous_fst.comp c.E.continuous))).const_smul (PairConcrete.aC 𝒢.S)).norm
    exact ((h1.tendsto c.z₀).comp hyt).eventually_lt_const (c.small b)
  filter_upwards [hyt.eventually (c.f.isOpen.mem_nhds c.mem), hin.eventually hev, hsm] with a h1 h2 h3 q' hq' hm
  refine ⟨{ c with z₀ := y a, mem := h1, small := h3, at_eq := ?_ }⟩
  have h4 : innerC hG 𝒢.S (X.gs Z) (c.E (y a)) = innerC hG 𝒢.S (X.gs Z) (e (innerCoords 𝒢.S (X.gs Z) a)) := by
    rw [hEy, map_add, map_sub, innerC_innerC, innerC_innerC, sub_self, add_zero]
  have h5 := h2 (innerPair q') (by rw [← hq']; rfl) (innerPair_mem_manifold hG hm)
  rw [c.fam _ h1, h4, ← innerPair_mkPair, h5, innerPair_innerPair]

end FluctStep

end WalkFamilies
end CoreLean

end
