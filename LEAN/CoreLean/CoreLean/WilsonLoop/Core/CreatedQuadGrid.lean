module

public import CoreLean.StepActGridPair
public import CoreLean.WilsonLoop.Core.PairPotGrid
public import CoreLean.WilsonLoop.Core.CreatedFunction

@[expose] public section

/-!
# The quadruples of corresponding representatives near `Z`

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii), "the quadruples": the potentials `𝐕_𝐑(Y)` read the walks near `Y`, and the grid map of the step is extended
to a neighbourhood of `Z`. The quadruple of a representative is trivial off `Z`, hence the quadruples of a representative and of its transport correspond on the whole
neighbourhood.

* `FluctStep.NearGood`: the averages of the configuration of a pair near the domains `Y` with `Y^{∼3} ⊂ Z` do not depend on the first path.
* `StepMap.quadCorr`: the correspondence of the quadruples.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}

/-- **The averages near the domains `Y` with `Y^{∼3} ⊂ Z`**: the condition of `BgGood` for the configuration of a pair on `Z`. -/
def FluctStep.NearGood (X : FluctStep 𝔫 𝒢 𝒞) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (q : PairOn (N := N) 𝒢.S (X.gs Z)) : Prop :=
  ∀ Y : Finset (scaleGrid 𝒢.S n).Idx, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ x : Site (SequenceAverages.N0 𝒢.S), 𝒢.S.ef x ∈ gset 𝒢.S n Y →
    ∀ z : Site (SequenceAverages.N0 𝒢.S), (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((𝒢.S.L ^ (𝔫.mw + n) : ℕ) : ℤ)) →
      SGoodC (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (pairConfig 𝒢.S q) z ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc z + 1)

variable {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'} {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

namespace StepMap

/-- **The quadruples of a representative on `Z` and of its transport correspond on the neighbourhood of `Z`** on which the extended grid map is defined: they
correspond on `Z`, and they are trivial at the other bonds, plaquettes, and sites. -/
theorem quadCorr (m : StepMap X X' 𝒱 W) {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W)
    (D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z))) (hσ : D.τ.σ = m.τ.σ)
    (hmap : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), D.τ.map x = m.τ.map x) (q r : PairOn (N := N) 𝒢.S (X.gs Z))
    (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : Form1 N (SequenceAverages.N0 𝒢.S))
    (hgood : m.τ.σ = 1 ∨ X.NearGood Z q) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) :
    D.W.QuadCorr (gset 𝒢.S n Y) (X.repQ q r.1 K ψ p)
      (X'.repQ (m.push hZ q) (m.push hZ r).1 (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
        ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
        (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ)))) := by
  have key := m.quad_map hZ q r K ψ p
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N, Φ = X.repQ q r.1 K ψ p := ⟨_, rfl⟩
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : Quad (walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) N, Φ' = X'.repQ (m.push hZ q) (m.push hZ r).1
      (fun μ ν => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (K ((m.D.restr hZ).W.τ.σ.symm μ) ((m.D.restr hZ).W.τ.σ.symm ν)))
      ((m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 ψ)
      (fun μ => (m.D.restr hZ).W.τ.transport (gfine 𝒢.S (n + 1) Z) 0 (p ((m.D.restr hZ).W.τ.σ.symm μ))) := ⟨_, rfl⟩
  -- the values off `Z`
  have u1 : ∀ μ x, x ∉ bondsOf (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ → Φ.U μ x = 1 := fun μ x h => by rw [hΦ]; exact dite_eq_right h
  have u2 : ∀ μ x, x ∉ bondsOf (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) μ → Φ'.U μ x = 1 := fun μ x h => by rw [hΦ']; exact dite_eq_right h
  have k1 : ∀ μ ν x, ¬(μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x) → Φ.K μ ν x = 0 := fun μ ν x h => by rw [hΦ]; exact ite_eq_right h
  have k2 : ∀ μ ν x, ¬(μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) μ ν x) → Φ'.K μ ν x = 0 := fun μ ν x h => by rw [hΦ']; exact ite_eq_right h
  have s1 : ∀ x, x ∉ RetainedSmallField.fineSet 𝒢.S (X.gs Z) → Φ.ψ x = 0 := fun x h => by rw [hΦ]; exact ite_eq_right h
  have s2 : ∀ x, x ∉ RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z)) → Φ'.ψ x = 0 := fun x h => by rw [hΦ']; exact ite_eq_right h
  have p1 : ∀ μ x, x ∉ bondsOf (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ → Φ.p μ x = 0 := fun μ x h => by rw [hΦ]; exact ite_eq_right fun h' => h h'.1
  have p2 : ∀ μ x, x ∉ bondsOf (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) μ → Φ'.p μ x = 0 := fun μ x h => by
    rw [hΦ']; exact ite_eq_right fun h' => h h'.1
  rw [← hΦ, ← hΦ'] at key ⊢
  have hon : D.τ.map '' RetainedSmallField.fineSet 𝒢.S (X.gs Z) = RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z)) := D.onto
  have hsub : RetainedSmallField.fineSet 𝒢.S (X.gs Z) ⊆ nearZ 𝒢.S n (X.gs Z) := sub_nearZ _ _ _
  refine ⟨fun x hx => ?_, ?_⟩
  · by_cases hxZ : x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z)
    · have hy : m.τ.map x ∈ (m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z := ⟨x, hxZ, rfl⟩
      obtain ⟨t1, t2, t3, t4⟩ := (m.D.restr hZ).W.τ.transportQuad_map Φ hxZ hxZ
      have hb := fun μ => WGrid.supportBond_map_iff (G := (m.D.restr hZ).W) (W := gfine 𝒢.S (n + 1) Z) Set.Subset.rfl hxZ μ
      have hp := fun μ ν => (m.D.restr hZ).W.plaqIn_map (W := gfine 𝒢.S (n + 1) Z) Set.Subset.rfl hxZ μ ν
      have him : (m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z = gfine 𝒢'.S (n + 1) (m.im Z) := (m.D.restr hZ).image_gfine
      have e : D.W.τ.map x = m.τ.map x := hmap x hxZ
      have eσ : D.W.τ.σ = m.τ.σ := hσ
      rw [e, eσ]
      refine ⟨fun μ => ?_, fun μ ν' => ?_, ?_, fun μ => ?_⟩
      · by_cases h : x ∈ bondsOf (gfine 𝒢.S (n + 1) Z) μ
        · exact ((key.2.1 (m.τ.σ μ) _ hy ((hb μ).2 h).2).1).trans (t1 μ)
        · exact (u2 _ _ fun h' => h ((hb μ).1 (him ▸ h'))).trans (u1 _ _ h).symm
      · by_cases h : μ ≠ ν' ∧ PlaqIn (gfine 𝒢.S (n + 1) Z) μ ν' x
        · obtain ⟨-, h2, h3, h4⟩ := (hp μ ν').1 h.2
          exact (key.2.2 (m.τ.σ μ) (m.τ.σ ν') _ hy h2 h3 h4).trans (t2 μ ν')
        · exact (k2 _ _ _ fun h' => h ⟨fun h0 => h'.1 (congrArg _ h0), (hp μ ν').2 (him ▸ h'.2)⟩).trans (k1 _ _ _ h).symm
      · exact (key.1 _ hy).trans t3
      · by_cases h : x ∈ bondsOf (gfine 𝒢.S (n + 1) Z) μ
        · exact ((key.2.1 (m.τ.σ μ) _ hy ((hb μ).2 h).2).2).trans (t4 μ)
        · exact (p2 _ _ fun h' => h ((hb μ).1 (him ▸ h'))).trans (p1 _ _ h).symm
    · have hy : D.τ.map x ∉ RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z)) := fun h => by
        obtain ⟨z, hz, e⟩ := hon.ge h
        exact hxZ (D.τ.injOn (hsub hz) hx e ▸ hz)
      exact ⟨fun μ => (u2 _ _ fun h => hy h.1).trans (u1 _ _ fun h => hxZ h.1).symm, fun μ ν' => (k2 _ _ _ fun h => hy h.2.1).trans (k1 _ _ _ fun h => hxZ h.2.1).symm,
        (s2 _ hy).trans (s1 _ hxZ).symm, fun μ => (p2 _ _ fun h => hy h.1).trans (p1 _ _ fun h => hxZ h.1).symm⟩
  · exact hgood.imp hσ.trans fun h x hx z hz => by rw [hΦ]; exact h Y hY x hx z hz

end StepMap

end WalkFamilies
end CoreLean

end
