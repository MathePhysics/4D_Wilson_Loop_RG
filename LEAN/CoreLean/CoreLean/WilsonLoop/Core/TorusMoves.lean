module

public import CoreLean.WilsonLoop.Core.TorusForms
public import CoreLean.WilsonLoop.Core.CreatedLocal
public import CoreLean.WilsonLoop.Core.CreatedTransport

@[expose] public section

/-!
# The Pairs at Which a New Term Is Formed, on Two Tori

The set `localDom` of the pairs at which a new `𝐑`-term is formed is given by conditions on the set of the term: a representative with small radii, the condition that the pairs moved over it lie in the
domains of the old terms, and the condition on the arguments of the old regular terms. A map between the grids of two steps carries each of them, if it carries the domains of the old terms and the
classes of the arguments.

## Main Statements

* `StepMap.dom_image`: the map carries the set of an old term onto the set of its image.
* `StepMap.localDom_push`: **the map carries the pairs at which a new term is formed**.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps
open CoreLean.WilsonLoop (FinerIdx PairsCorr SameScales BaseForms MovesInto)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

namespace StepMap

variable (m : StepMap X X' 𝒱 W) {I : X.CreatedInput O} {I' : X'.CreatedInput O'}

/-- **The set of an old term is carried onto the set of its image**, for the terms which the set `W` contains. -/
theorem dom_image {i : FinerIdx 𝒢.step.lt_k.le} (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W) :
    m.τ.map '' RetainedSmallField.fineSet 𝒢.S i.dom = RetainedSmallField.fineSet 𝒢'.S (i.map m.τ : FinerIdx 𝒢'.step.lt_k.le).dom := by
  have hsub : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S i.dom, x ∈ gfine 𝒢.S (n + 1) W := fun x hx => i.dom_subset_coarse hi hx
  have hnear : ∀ x, 𝒢.S.ef x ∈ gset 𝒢.S n i.natural → x ∈ gfine 𝒢.S (n + 1) W := fun x hx =>
    gset_mono hi (WilsonLoop.gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))
  have hiff : ∀ {x}, x ∈ gfine 𝒢.S (n + 1) W → (𝒢'.S.ef (m.τ.map x) ∈ (i.map m.τ : FinerIdx 𝒢'.step.lt_k.le).dom ↔ 𝒢.S.ef x ∈ i.dom) := fun {x} hx =>
    FinerIdx.mem_dom_map m.τ (StepGrid.k_same 𝒢 𝒢') (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') 𝒢.step.lt_k 𝒢.wide 𝒢'.wide hnear hx
  have hi' : coarseSet 𝒢'.S 𝒢'.step.lt_k (i.map m.τ : FinerIdx 𝒢'.step.lt_k.le).hat ⊆ m.im W := by
    rw [m.finerMap_hat hi, m.im_coarse (Finset.Subset.refl W) hi]
    exact Finset.image_subset_image hi
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hiff (hsub x hx)).2 hx
  · obtain ⟨x, hx, rfl⟩ := m.D.image_gfine.ge (FinerIdx.dom_subset_coarse _ hi' hy)
    exact ⟨x, (hiff hx).1 hy, rfl⟩

/-- **The pairs at which a new term is formed are carried** by a map between two steps with the same constants, if the domains of the old `𝐑`-terms and the classes of the arguments of the old regular
terms are. -/
theorem localDom_push (hs : SameScales 𝒢.S 𝒢'.S n) {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hI : m.InputCorr I I')
    (h𝔇 : ∀ i ∈ I.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → ∀ Q ∈ I.𝔇 i, ∀ Q', PairsCorr m.τ i.dom Q Q' → Q' ∈ I'.𝔇 (i.map m.τ)) {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3)
    {Br : ℝ} (hBr : 1 ≤ Br) {c₀ c₁ : ℝ} (hR : X.SpaceRadii Br c₀ c₁) {q : PairOn (N := N) 𝒢.S (X.gs W)}
    (hargs : ∀ U, PairArgs 𝒢.OD 𝒞.T (X.gs W) (innerPair q) U → ArgsCarried 𝒞' m.τ (X'.gs (m.im W)) (innerPair q) U) (hq : q ∈ FluctStep.localDom I hBr c₀ c₁ W) :
    m.push (Finset.Subset.refl W) q ∈ FluctStep.localDom I' hBr c₀ c₁ (m.im W) := by
  obtain ⟨a₀, a₁, U, A', hra, hrep, hmv, harg⟩ := hq
  have hZ := Finset.Subset.refl W
  have hRa := hR.mono hBr hra
  obtain ⟨K, ψ, p, h⟩ := hRa.exists_stepRep hBr hr hγ hrep
  obtain ⟨hc0, hc1⟩ := H.radii Br a₀ a₁ hBr (hRa.radii_of hBr)
  have h' := m.rep_map hGc hconn hP₀ hh hPG H.ϱ_le H.mc_le hZ hBr hra.1 hra.2.1 hc0 hc1 h
  have hWW : m.τ.map '' RetainedSmallField.fineSet 𝒢.S (X.gs W) = RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im W)) := m.D.image_gfine
  have hin := m.innerPair_push hZ q
  have hcU := m.push_corr hZ (U, A')
  have hcq := m.push_corr hZ (innerPair q)
  refine ⟨a₀, a₁, (m.push hZ (U, A')).1, (m.push hZ (U, A')).2, hra, ?_, ?_, ?_⟩
  · rw [hin]; exact h'.rep
  · intro i' hi'
    obtain ⟨h1, h2⟩ := FluctStep.CreatedInput.mem_on.1 hi'
    obtain ⟨i, hi, hiW, rfl⟩ := hI.surj i' h1 h2
    obtain ⟨P, hA, hJ, hM⟩ := hmv i (FluctStep.CreatedInput.mem_on.2 ⟨hi, hiW⟩)
    have hWi : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ gfine 𝒢.S (n + 1) W := fun x hx => i.dom_subset_coarse hiW hx
    have hWWi := m.dom_image hiW
    -- the bonds of the set of the term
    have hb : ∀ {μ x}, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ → x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet 𝒢.S (X.gs W)) μ := fun {μ x} hx => ⟨hWi hx.1, hWi hx.2⟩
    have hb' : ∀ {μ x}, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ → m.τ.map x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im W))) (m.τ.σ μ) := fun {μ x} hx =>
      (WilsonLoop.bond_map_iff m.τ hs subset_rfl hWW (hWi hx.1)).2 (hb hx)
    have hV : ∀ μ, ∀ x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ, X'.Ur (m.push hZ (U, A')).1 (m.τ.σ μ) (m.τ.map x) = X.Ur U μ x := fun μ x hx =>
      (configValue_on 𝒢'.S (m.push hZ (U, A')).1 (hb' hx)).trans ((hcU μ x (hb hx) (hb' hx)).1.trans (configValue_on 𝒢.S U (hb hx)).symm)
    obtain ⟨-, e2⟩ := P.push_pair m.τ hs hWi hWWi hV
    refine ⟨P.push m.τ i.dom, fun μ' y hy => ?_, fun μ' y hy => ?_, ?_⟩
    · obtain ⟨μ, rfl⟩ := m.τ.σ.surjective μ'
      obtain ⟨x, hx, rfl⟩ := hWWi.ge hy.1
      have hx' := (WilsonLoop.bond_map_iff m.τ hs hWi hWWi (hWi hx)).1 hy
      rw [(P.push_apply m.τ hWi hx).1 μ, hA μ x hx', formValue_on 𝒢.S A' (hb hx')]
      exact ((formValue_on 𝒢'.S (m.push hZ (U, A')).2 (hb' hx')).trans (hcU μ x (hb hx') (hb' hx')).2).symm
    · obtain ⟨μ, rfl⟩ := m.τ.σ.surjective μ'
      obtain ⟨x, hx, rfl⟩ := hWWi.ge hy.1.1
      have hx' := (WilsonLoop.interior_map_iff m.τ hs hWi hWWi (hWi hx)).1 hy
      rw [e2 μ x hx', hJ μ x hx', formValue_on 𝒢.S (innerPair q).2 (hb hx'.1), hin]
      exact ((formValue_on 𝒢'.S (m.push hZ (innerPair q)).2 (hb' hx'.1)).trans (hcq μ x (hb hx'.1) (hb' hx'.1)).2).symm
    · rw [hI.mv]
      exact hM.push m.τ hs hWi hWWi hG (isCubeUnion_gset ((Nat.lt_succ_iff.1 i.1.2).trans 𝒢.step.lt_k.le) _) (isCubeUnion_gset ((Nat.lt_succ_iff.1 i.1.2).trans 𝒢'.step.lt_k.le) _) hV
        fun Q hQ Q' h1 h2 => h𝔇 i hi hiW Q hQ Q' ⟨h1, h2⟩
  · rw [hin]
    exact hargs U harg _ _ hcq fun μ x hx hx' => (hcU μ x hx hx').1

end StepMap

end WalkFamilies
end CoreLean

end
