module

public import CoreLean.StepSymMap
public import CoreLean.WilsonLoop.Core.ClassSymmetry
public import CoreLean.WilsonLoop.Core.CreatedGood
public import CoreLean.WilsonLoop.Core.CreatedTermsCorr
public import CoreLean.WilsonLoop.Core.SmallLiftOfFits
public import CoreLean.WilsonLoop.Core.StepWalksCorr

@[expose] public section

/-!
# The new `𝐑`-terms under the isometries of the grid

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii): for the step on the torus, `𝐑^{(n+1)}(hZ, h_*q) = 𝐑^{(n+1)}(Z, q)` for the translations `h` which preserve
the grid `𝗋_{n+1}`, if `Z` fits in half the torus, and for the coordinate permutations at the real pairs.

* `exists_symmStepMap`: the map of the step to itself given by an isometry.
* `exists_createdR_symm`: the map of the step to itself given by `h`, and the equality of the new terms.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (gridLatSym gridLatSym_of_perm gridLatSym_of_shift FinerIdx CubeGrid LatticeSymm FitsHalfTorus stepGrid MoveNums smallLift_of_fitsHalfTorus)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The classes of the pairs of the old terms are symmetric** under the isometries of the grid which preserve a grid `ρ'`: every pair of a class has a representative
over a gauge field over which it is formed, and the transports by the coordinate permutations, and by the translations of a set which fits in half the torus, lie in the
classes if they have a representative. -/
def FluctStep.OverSymmetric {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
    {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (_ : FluctStep 𝔫 𝒢 𝒞)
    (ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)) : Prop :=
  ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' →
    h.perm = 1 ∧ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) ∨ h.shift = 0 ∧ h.perm ≠ 1 → ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ gset 𝒢.S (n + 1) W, IsLocDomain 𝒢.S j Y →
      ∀ p ∈ (𝒞.T j).dom.set Y, ∃ V B, PairSpaceRep 𝒢.Q j Y α₀ α₁ α₀ p V B ∧ (p, V) ∈ (𝒞.T j).dom.over Y ∧
        ∀ B', PairSpaceRep 𝒢.Q j ((gridLatSym 𝒢.step.lt_k h).E '' Y) α₀ α₁ α₀ ((gridLatSym 𝒢.step.lt_k h).pair p) ((gridLatSym 𝒢.step.lt_k h).real V) B' →
          ((gridLatSym 𝒢.step.lt_k h).pair p, (gridLatSym 𝒢.step.lt_k h).real V) ∈ (𝒞.T j).dom.over ((gridLatSym 𝒢.step.lt_k h).E '' Y)

/-- **The map of the step to itself given by an isometry of the grid**: a translation on a set which fits in half the torus, or a coordinate permutation other
than the identity. -/
theorem exists_symmStepMap (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}, X.OverSymmetric ρ' →
      ∀ {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' → ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ X.ΛF →
      h.perm = 1 ∧ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites Z) ∨ h.shift = 0 ∧ h.perm ≠ 1 →
      ∃ (m : StepMap X X 𝒱 Z) (g : LatSym 𝒢.S), m.τ.σ = h.perm ∧ (∀ x, m.τ.map x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x) ∧
        g.σ = h.perm ∧ ∀ x, g.e x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_transStepMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_permStepMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM hΛ hχ hRo ρ' hover h hh' Z hZ hc
  have hsg := (CubeGrid.mem_gridSymms.1 hh').1
  have hco := hover hh' hc
  have hsite : ∀ x ν, ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x ν = x (h.perm.symm ν) + (stepGrid 𝒢.S 𝒢.step.lt_k).centre h.shift ν := fun x ν => by
    show (if h.sign (h.perm.symm ν) then (1 : ZMod _) else -1) * x (h.perm.symm ν) + _ = _
    rw [hsg, ite_eq_left rfl, one_mul]
    rfl
  rcases hc with ⟨hp, hf⟩ | ⟨h0, hp⟩
  · obtain ⟨m, h1, h2⟩ := H₁ X 𝒱 (hγ.trans (min_le_left _ _)) hϱ hM hΛ hχ hRo hZ (smallLift_of_fitsHalfTorus 𝒢.step.lt_k hf)
      ((stepGrid 𝒢.S 𝒢.step.lt_k).centre h.shift) (CubeGrid.inLat_centre rfl h.shift) (by rwa [gridLatSym_of_perm 𝒢.step.lt_k hp] at hco)
    have e : ∀ x, x + (stepGrid 𝒢.S 𝒢.step.lt_k).centre h.shift = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x := fun x => funext fun ν => by
      rw [hsite, hp]
      rfl
    exact ⟨m, transSym 𝒢.S ((stepGrid 𝒢.S 𝒢.step.lt_k).centre h.shift), h1.trans hp.symm, fun x => (h2 x).trans (e x), hp.symm, e⟩
  · obtain ⟨m, h1, h2⟩ := H₂ X 𝒱 (hγ.trans (min_le_right _ _)) hϱ hM hΛ hχ hRo hZ ⟨h.perm, fun _ => false⟩ (fun _ => rfl) hp (by rwa [gridLatSym_of_shift 𝒢.step.lt_k h0] at hco)
    have e : ∀ x, (⟨h.perm, fun _ => false⟩ : SignedPerm).apply x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x := fun x => funext fun ν => by
      rw [hsite, h0, show (stepGrid 𝒢.S 𝒢.step.lt_k).centre 0 ν = 0 from WilsonLoop.blockCtr_zero, add_zero]
      exact one_mul _
    exact ⟨m, permSym 𝒢.S ⟨h.perm, fun _ => false⟩ fun _ => rfl, h1, fun x => (h2 x).trans (e x), rfl, e⟩

/-- **The covariance of the new terms of a step on the torus** (`cor:step-r-invariance`(ii)). -/
theorem exists_createdR_symm (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
      {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ t : ℝ} {ϱ : Fin (n + 1) → ℝ}
      (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ) (hs : X.StepSource O t Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb t ϱ),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → StepMap.GridNums X F γ C₁₉ hGc hP₀ →
      𝒢.Λ = univ → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      (∀ {Z Z' : Set 𝒢.Tr} (D : StepGrid 𝒢 𝒢 O O Z Z'), D.WalksCorr cΓ) →
      -- the old terms are given on the torus
      ∀ {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}, P.side ∣ ρ'.side → X.OverSymmetric ρ' → X.ArgsSymmetric 𝒱 ρ' →
      (∀ i ∈ P.T, ∀ Y, WilsonLoop.Cubes.IsConn Y → (⟨i.1, Y⟩ : FinerIdx 𝒢.step.lt_k.le) ∈ P.T) →
      ∀ {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' →
      ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z),
      h.perm = 1 ∧ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites Z) ∨ h.shift = 0 ∧ h.perm ≠ 1 →
      ∃ (m : StepMap X X 𝒱 Z), m.τ.σ = h.perm ∧ (∀ x, m.τ.map x = ((stepGrid 𝒢.S 𝒢.step.lt_k).liftSymm h).site x) ∧
        ∀ q ∈ FluctStep.createdDom (FluctStep.createdInput P hs ν') Z, h.perm = 1 ∨ 𝒢.PairReal q →
          m.push (Finset.Subset.refl Z) q ∈ FluctStep.createdDom (FluctStep.createdInput P hs ν') (m.im Z) →
            FluctStep.createdR 𝒱 (FluctStep.createdInput P hs ν') (m.im_sub (Finset.Subset.refl Z)) ((m.im_conn (Finset.Subset.refl Z)).2 hZc)
              (m.push (Finset.Subset.refl Z) q) = FluctStep.createdR 𝒱 (FluctStep.createdInput P hs ν') hZ hZc q := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_symmStepMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨γ₃, hγ₃, H₃⟩ := StepMap.exists_goodAt G hGc R₀ hh
  refine ⟨min γ₁ γ₃, lt_min hγ₁ hγ₃, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 F γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O mv Bb cΓ t ϱ P hs ν' hγ hϱ hM H hΛ hχ hRo hW
    ρ' hside hover hsymm hT h hh' Z hZ hZc hc
  obtain ⟨m, -, hσ, hτ, -⟩ := H₁ X 𝒱 (hγ.trans (min_le_left _ _)) hϱ hM hΛ hχ hRo hover hh' hZ hc
  refine ⟨m, hσ, hτ, fun q hq hr hq' => ?_⟩
  have hI : m.InputCorr (FluctStep.createdInput P hs ν') (FluctStep.createdInput P hs ν') :=
    m.inputCorr_symm P hs ν' hh' hσ hτ hside hT (hc.imp_right And.left)
  refine m.createdR_map (Finset.Subset.refl Z) H hconn hh hPG hI hZc ((m.im_conn (Finset.Subset.refl Z)).2 hZc) (fun D => hW D) hq hq' ?_ fun U hU => hsymm m hh' hσ hτ (hc.symm.imp And.left And.right) (Finset.Subset.refl Z) _ U hU
  rcases hr with hp | hr
  · exact Or.inl (hσ.trans hp)
  · obtain ⟨c⟩ := id hq
    have h1 := c.f.rep c.z₀ c.mem
    rw [c.at_eq] at h1
    refine H₃ m (hγ.trans (min_le_right _ _)) H.mc_le (Finset.Subset.refl Z) c.f.radii h1 ⟨hr.1, fun b => ?_⟩
    show (if InnerBond b then q.2 b else 0) ∈ G.lie
    by_cases hb : InnerBond b
    · rw [ite_eq_left hb]; exact hr.2 b
    · rw [ite_eq_right hb]; exact G.zero_mem_lie

end WalkFamilies
end CoreLean

end
