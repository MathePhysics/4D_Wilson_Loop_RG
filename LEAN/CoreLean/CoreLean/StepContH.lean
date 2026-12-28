module

public import Mathlib.Analysis.Normed.Group.Tannery
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
public import CoreLean.StepNewTerms
public import CoreLean.StepActCont

@[expose] public section

/-! # The continuity of the new terms in the couplings

BALABAN_CORE.tex, `thm:small-field-step`(v). Let `g(h)`, `β_j(h)`, and `𝐄^{(j)}_h` depend on a parameter `h` of a metric space as in
`prop:localised-action`(iv), and let the cut-off function be continuous outside a null set. Then `h ↦ 𝐄^{(n+1)}_h(X, q, z)` is
continuous at the real pairs `q` of the space of `X`.
* `norm_ae`: a property of almost every number holds for the norm of almost every value of a linear map which is not `0`.
* `polyE_tendsto`: the function `𝖤(X)` is continuous in its activities, by dominated convergence.
* `Hp_tendsto`: the activity at a real pair is continuous in `h` (`lem:activity-parameters`(ii)).
* `newE_tendsto`: the statement; `𝖤^d` and `𝖹` do not depend on `h`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

/-- **A property of almost every number holds for the norm of almost every value which is not `0`** of a linear map. -/
theorem norm_ae {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (Fin d → ℝ) →ₗ[ℝ] E) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume : Measure ℝ), p t) : ∀ᵐ z ∂(volume : Measure (Fin d → ℝ)), L z = 0 ∨ p ‖L z‖ := by
  letI : MeasurableSpace (LinearMap.range L) := borel _
  haveI : BorelSpace (LinearMap.range L) := ⟨rfl⟩
  rcases subsingleton_or_nontrivial (LinearMap.range L) with h | h
  · exact Eventually.of_forall fun z => Or.inl (congrArg Subtype.val (Subsingleton.elim (L.rangeRestrict z) 0))
  · have h1 := (quasiMeasurePreserving_norm (Measure.addHaar : Measure (LinearMap.range L))).ae hp
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
    have h2 := (ae_comp_linearMap_mem_iff L.rangeRestrict volume (Measure.addHaar : Measure (LinearMap.range L))
      L.surjective_rangeRestrict hs2.compl).2 (compl_mem_ae_iff.2 hs3)
    filter_upwards [h2] with z hz
    exact Or.inr (Classical.byContradiction fun hc => hz (hs1 hc))

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep
  Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **The cut-off at almost every value of the field is continuous in the coupling.** -/
theorem cut_tendsto {G : GaugeGroup N} (hG : G.LieInput) {H : Type*} [TopologicalSpace H] {g : H → ℝ} (hg : Continuous g) {h₀ : H}
    (h0 : 0 < g h₀) {χ : ℝ → ℝ} (hχ : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt χ t) :
    ∀ᵐ z ∂(volume : Measure (Fin (Module.finrank ℝ (HS hG)) → ℝ)),
      Tendsto (fun h => χ (g h * ‖lieOf hG z‖)) (𝓝 h₀) (𝓝 (χ (g h₀ * ‖lieOf hG z‖))) := by
  let L : (Fin (Module.finrank ℝ (HS hG)) → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun z => g h₀ • lieOf hG z
      map_add' := fun z z' => by
        rw [← smul_add]
        refine congrArg (g h₀ • ·) ?_
        unfold lieOf
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.add_apply, Complex.ofReal_add, add_smul]
      map_smul' := fun r z => by
        rw [RingHom.id_apply, smul_comm r]
        refine congrArg (g h₀ • ·) ?_
        unfold lieOf
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
        exact Complex.coe_smul r _ }
  filter_upwards [norm_ae L hχ] with z hz
  have hn : ‖L z‖ = g h₀ * ‖lieOf hG z‖ := by
    show ‖g h₀ • lieOf hG z‖ = _
    rw [norm_smul, Real.norm_of_nonneg h0.le]
  by_cases h1 : lieOf hG z = 0
  · simp only [h1, norm_zero, mul_zero]
    exact tendsto_const_nhds
  · have h2 : 0 < g h₀ * ‖lieOf hG z‖ := mul_pos h0 (norm_pos_iff.2 h1)
    have h3 : ContinuousAt χ (g h₀ * ‖lieOf hG z‖) := by
      rcases hz with h | h
      · rw [h, norm_zero] at hn
        exact absurd hn h2.ne
      · rw [hn] at h
        exact h h2
    exact h3.tendsto.comp ((hg.tendsto h₀).mul_const _)

/-- **`𝖤(W)` is continuous in the activities** under a uniform bound. -/
theorem polyE_tendsto {S : SeqDom} {n : ℕ} {T : Type*} {𝓕 : Filter T} {H : T → Finset (scaleGrid S (n + 1)).Idx → ℂ}
    {H₀ : Finset (scaleGrid S (n + 1)).Idx → ℂ} {κr ε : ℝ} (hκr : PolymerGrid.kappa2 ≤ κr) (hε0 : 0 ≤ ε)
    (hε : ε ≤ PolymerGrid.c7 * Real.exp (-3 * κr))
    (hH : ∀ t, ∀ Z, (scaleGrid S (n + 1)).Conn Z → ‖H t Z‖ ≤ ε * Real.exp (-(κr * (scaleGrid S (n + 1)).d Z ∅)))
    {W : Finset (scaleGrid S (n + 1)).Idx}
    (hHt : ∀ Z, (scaleGrid S (n + 1)).Conn Z → Z ⊆ W → Tendsto (fun t => H t Z) 𝓕 (𝓝 (H₀ Z))) :
    Tendsto (fun t => polyE S n (H t) W) 𝓕 (𝓝 (polyE S n H₀ W)) := by
  have hs := gridSide_pos S S.mM (n + 1)
  obtain ⟨P, hPd⟩ : ∃ P : Finset (Finset (scaleGrid S (n + 1)).Idx),
    P = Finset.univ.filter fun Z => (scaleGrid S (n + 1)).Conn Z ∧ Z ⊆ W := ⟨_, rfl⟩
  have hP : ∀ Z ∈ P, PolymerGrid.IsConn Z := fun Z hZ => by rw [hPd] at hZ; exact (Finset.mem_filter.1 hZ).2.1
  have hPW : ∀ Z ∈ P, Z ⊆ W := fun Z hZ => by rw [hPd] at hZ; exact (Finset.mem_filter.1 hZ).2.2
  obtain ⟨hε'0, -, hrefl, hsymm, hKP⟩ := PolymerGrid.setup hs P hP hκr hε0 hε
  have hw : ∀ Z : P, 0 ≤ ε * Real.exp (3 * κr) *
      Real.exp (-PolymerGrid.kappa2 * size (gridSide S (S.L ^ S.mM) (n + 1)) (scaleGrid S (n + 1)).n Z.1) :=
    fun Z => mul_nonneg hε'0 (Real.exp_pos _).le
  have hsum := TreeGraph.summable_clusterTerm hrefl hsymm _ _ hw hKP Finset.univ
  unfold polyE
  rw [← hPd]
  unfold TreeGraph.EX
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) (Eventually.of_forall fun t k =>
    TreeGraph.norm_unionTerm_le Subtype.val _ (fun Z : P => H t Z.1) (fun Z => ((hH t Z.1 (hP Z.1 Z.2)).trans
      (le_of_eq (by rw [d_eq_size, neg_mul]))).trans (PolymerGrid.bound_le_hbar hs P hκr hε0 Z)) W k)
  unfold TreeGraph.unionTerm
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun Z _ => ?_)
  split_ifs
  · exact Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ => hHt (Z i).1 (hP _ (Z i).2) (hPW _ (Z i).2))
  · exact tendsto_const_nhds

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Pm : Type} [MetricSpace Pm]
  {𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : ∀ h, FluctStep 𝔫 𝒢 (𝒞 h))
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (hcont : Couplings.Cont 𝒢 𝒞)
  {c : StepCut (Bd 𝒢.S n) 𝔫.εf} (hcut : ∀ h, (X h).cut = c) (hχ : ∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (c.χ b) t)
  {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ}

include hcont hcut hχ hBr hQ in
/-- **The activity at a real pair is continuous in the couplings.** -/
theorem Hp_tendsto (hR : ∀ h, (X h).Radii Br a₀ a₁) (h₀ : Pm) {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ (X h₀).ΛF)
    (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {q : PairOn (N := N) 𝒢.S ((X h₀).gs Z)} (hq₁ : ∀ b, q.1 b ∈ G.carrier)
    (hq₂ : ∀ b, q.2 b ∈ G.lie) {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S ((X h₀).gs Z)) N}
    {A' : XBonds 𝒢.S ((X h₀).gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (r : 𝒢.StepRep Br hBr ((X h₀).gs Z) a₀ a₁ q U A' K ψ p) (ha : ∀ h, PairArgs 𝒢.OD (𝒞 h).T ((X h₀).gs Z) q U) :
    Tendsto (fun h => (X h).Hp 𝒱 hZ hZc q) (𝓝 h₀) (𝓝 ((X h₀).Hp 𝒱 hZ hZc q)) := by
  have e : ∀ h, (X h).Hp 𝒱 hZ hZc q = (X h₀).A.actH ((RepFam.one (X h) hBr hQ (hR h) r (ha h)).data 𝒱 hZ hZc) ∅ Z
      (pt hG ((X h₀).Ur U) ((X h₀).repW q U A' K ψ p)) 0 := fun h =>
    ((X h).Hp_rep 𝒱 hZ hZc (RepFam.one (X h) hBr hQ (hR h) r (ha h)) (mem_univ 0)).trans
      (congrArg (fun Φ => (X h).A.actH ((RepFam.one (X h) hBr hQ (hR h) r (ha h)).data 𝒱 hZ hZc) ∅ Z Φ 0) ((X h).pt_repW r).symm)
  rw [e h₀]
  refine (tendsto_congr e).2 ?_
  refine actH_tendsto (X h₀).A (X h₀).act ((X h₀).Ur_mem r.rep.real_mem) (X h₀).bs_sub isOpen_univ (fun h => (X h).cond.1)
    (fun h => (RepFam.one (X h) hBr hQ (hR h) r (ha h)).data 𝒱 hZ hZc) (fun h => funext fun g => g.elim) (fun h g => g.elim)
    ((X h₀).adm_repW hZ (hR h₀) r) (mem_univ 0) (fun b => ?_) (fun Y _ B hB => ?_) (fun g => g.elim) ∅
  · have h1 := cut_tendsto hG hcont.1 (𝒞 h₀).g_pos (hχ b)
    filter_upwards [h1] with z hz
    have e1 : ∀ h, (X h).cut.χ b = c.χ b := fun h => by rw [hcut h]
    show Tendsto (fun h => (X h).cut.χ b ((𝒞 h).g * ‖lieOf hG z‖)) _ (𝓝 ((X h₀).cut.χ b ((𝒞 h₀).g * ‖lieOf hG z‖)))
    simp only [e1]
    exact hz
  · show Tendsto (fun h => ((X h).Wp 𝒱 Z q Y).V B) _ (𝓝 (((X h₀).Wp 𝒱 Z q Y).V B))
    have hA : 𝒢.IsRealField (𝒞 h₀).g 𝔫.εf B := isRealField_of_small (𝒞 h₀).g_pos (X h₀).εf_pos subset_rfl hB.self_of_nhds
    unfold Wp
    by_cases hY : 𝒢.YIn (gset 𝒢.S n Y) ((X h₀).gs Z)
    · simp only [hY, ite_true]
      exact ((𝒱.clauses 𝒢).2.1 𝒞 hcont h₀ B hA).2.1 Br hBr hQ a₀ a₁ ((hR h₀).loc hBr) ((X h₀).gs Z) ((X h₀).zcond hZ hZc) _ hY
        q U A' K ψ p r (fun h => (ha h).anti (subset_union_left.trans hY.2)) hq₁ hq₂
    · simp only [hY, ite_false]
      exact tendsto_const_nhds

include hcont hcut hχ hBr hQ in
/-- **`𝖤(W; q)` at a real pair of the space is continuous in the couplings.** -/
theorem Ep_tendsto (hR : ∀ h, (X h).SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) (h₀ : Pm)
    {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ (X h₀).ΛF) {q : PairOn (N := N) 𝒢.S ((X h₀).gs W)}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S ((X h₀).gs W)) N} {A' : XBonds 𝒢.S ((X h₀).gs W) → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) ((X h₀).gs W) a₀ a₁ a₀ q U A') (ha : ∀ h, PairArgs 𝒢.OD (𝒞 h).T ((X h₀).gs W) q U) (hq₁ : ∀ b, q.1 b ∈ G.carrier) (hq₂ : ∀ b, q.2 b ∈ G.lie) :
    Tendsto (fun h => (X h).Ep 𝒱 hW q) (𝓝 h₀) (𝓝 ((X h₀).Ep 𝒱 hW q)) := by
  have hε0 : 0 ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) := (X h₀).eps_nonneg.trans (X h₀).thr₁
  refine polyE_tendsto (X h₀).kap_le.1 hε0 le_rfl (fun h' Z _ => ((X h').HW_le 𝒱 hW q Z).trans
    (mul_le_mul_of_nonneg_right (X h').thr₁ (Real.exp_pos _).le)) fun Z hZc hZ => ?_
  have hs := h.restrict (gset_mono hZ) 𝒢.step.lt_k
  obtain ⟨K, ψ, p, r'⟩ := (hR h₀).exists_stepRep hBr hr hγ hs
  have h1 := Hp_tendsto X 𝒱 hcont hcut hχ hBr hQ (fun h' => (hR h').radii_of hBr) h₀ (hZ.trans hW) hZc
    (fun b => (congrArg (· ∈ G.carrier) (dite_eq_left (bond_mem_of_subset 𝒢.S (gset_mono hZ) b))).mpr (hq₁ _))
    (fun b => (congrArg (· ∈ G.lie) (dite_eq_left (bond_mem_of_subset 𝒢.S (gset_mono hZ) b))).mpr (hq₂ _)) r'
    fun h' => ((ha h').anti (gset_mono hZ)).restrict (gset_mono hZ)
  have e : ∀ h', (X h').HW 𝒱 hW q Z = (X h').Hp 𝒱 (hZ.trans hW) hZc (restrictPairTo 𝒢.S ((X h₀).gs W) ((X h₀).gs Z) q) :=
    fun h' => dite_eq_left ⟨hZc, hZ⟩
  rw [e h₀]
  exact (tendsto_congr e).2 h1

attribute [local irreducible] ActStep.IL ActStep.ωL ActStep.KL

include hcont hcut hχ hBr hQ in
/-- **`thm:small-field-step`(v), the continuity in the couplings**: at the real pairs `q` of the space of `Z` the term
`𝐄^{(n+1)}_h(Z, q, z)` is continuous in the parameter `h`. -/
theorem newE_continuous (hR : ∀ h, (X h).SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3)
    {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z) (hZΛ : Z ⊆ 𝒢.Λ) {q : PairOn (N := N) 𝒢.S Z}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ}
    (hq : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A') (ha : ∀ h, PairArgs 𝒢.OD (𝒞 h).T Z q U) (hq₁ : ∀ b, q.1 b ∈ G.carrier) (hq₂ : ∀ b, q.2 b ∈ G.lie) (z : 𝒢.Tr) :
    Continuous fun h => (X h).newE 𝒱 Br hBr Z q z := by
  refine continuous_iff_continuousAt.2 fun h₀ => ?_
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨W, hW, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ (X h₀).ΛF ∧ Z = (X h₀).gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, e.symm⟩
    rw [e, (X h₀).gset_ΛF]
    exact hZΛ
  refine Tendsto.const_mul _ ?_
  have h1 := Ep_tendsto X 𝒱 hcont hcut hχ hBr hQ hR hr hγ h₀ hW hq ha hq₁ hq₂
  have e : ∀ h, (X h).stepSum 𝒱 Br hBr ((X h₀).gs W) q = (X h).Ep 𝒱 hW q + (X h₀).Ed Br hBr ((X h₀).gs W) q +
      (X h₀).Zd Br hBr ((X h₀).gs W) q := fun h =>
    congrArg (· + (X h₀).Ed Br hBr ((X h₀).gs W) q + (X h₀).Zd Br hBr ((X h₀).gs W) q) (congrFun ((X h).Et_gs 𝒱 hW) q)
  rw [e h₀]
  exact (tendsto_congr e).2 ((h1.add_const _).add_const _)

end FluctStep

end WalkFamilies

end CoreLean

end

end
