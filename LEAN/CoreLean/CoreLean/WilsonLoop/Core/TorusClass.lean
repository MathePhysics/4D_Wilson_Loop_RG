module

public import CoreLean.WilsonLoop.Core.CollectedClass
public import CoreLean.WilsonLoop.Core.CreatedSymm
public import CoreLean.WilsonLoop.Core.RegionClass

@[expose] public section

/-!
# The Classes of the Old Terms in a Step on the Torus

A step on the torus reads the old terms of the second family on the classes `moveArgs (pairClass 𝒟)`. This file derives the three conditions of the family of the
new `𝐑`-terms (`exists_newR`) on these classes from the data of the open classes.

## Main Statements

* `OpenClassData.isPairClass_arg`: the sets of the arguments are open classes.
* `OpenClassData.pairArgs_of_large`: **the pairs joined within the larger numbers are arguments of the old terms**.
* `argsSymmetric_of_collected`: **the arguments are carried by the symmetries of the grid**, if the sets `𝒟_m` are.
-/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)}
  {𝒟 : ℕ → RealPairSets S N} {n : ℕ} {α₀ α₁ : ℝ}

/-- The sets of the arguments are open classes. -/
theorem OpenClassData.isPairClass_arg (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) {E₀ κ : ℝ} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (fun X => (T j).dom.arg X) = moveArgs Q j (min α₀ α₁) (pairClass Q (min α₀ α₁) 𝒟 j)) :
    ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (T j).dom.arg X := fun j h1 hj => by
  rw [hT j h1 hj]
  exact (h.isPairClass j hj).moveArgs h.complex (h.numbers j hj).scale (h.numbers j hj).torus

/-- **The pairs joined within the larger numbers are arguments of the old terms.** -/
theorem OpenClassData.pairArgs_of_large (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L)
    (hr₀ : ∀ i ≤ n, 4 * ρ.ρ₀ i ≤ r₀) (hr₁ : ∀ i ≤ n, 4 * ρ.ρ₁ i ≤ r₁) {E₀ κ : ℝ} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (fun X => (T j).dom.arg X) = moveArgs Q j (min α₀ α₁) (pairClass Q (min α₀ α₁) 𝒟 j)) (OD : OldTermData S n)
    {p : PairData S N × BaseForms N S} (hp : JoinedToReal G (formedSet Q ρ 𝓡 .large) p) (hint : p.1.IsInterior) (hsep : p.1.IsSeparated) (hj : p.1.j = n + 1) :
    PairArgs OD T p.1.X (restrictPair S p.1.X p.1.Ub p.1.J) (restrictSupport S (fineSet S p.1.X) p.1.U) := by
  intro j X z hz hX
  obtain ⟨h1, hjn, -⟩ := hz
  have hjP : j < p.1.j := by rw [hj]; exact Nat.lt_succ_of_le hjn
  obtain ⟨_, _, _, hin, -⟩ := hp.mem.1
  have hB : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X (p.1.restrict j p.1.Ω X) :=
    JoinedToReal.isMoveBase_third (P := p.1) (F := p.2) hL hρ hp hsep hjP hX
    (hint.restrict hsep.anti hjP.le hX) (hint.layerGauges hL hρ hsep.anti hin.explicit hjP hX)
    (fun i hi => hr₀ i (hi.trans hjn)) fun i hi => hr₁ i (hi.trans hjn)
  have h2 := h.base_mem hjn hB
  have e1 : restrictPairTo S p.1.X X (restrictPair S p.1.X p.1.Ub p.1.J) = restrictPair S X p.1.Ub p.1.J := by
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · exact configValue_on S _ (⟨hX b.2.1, hX b.2.2⟩ : (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S p.1.X))
    · exact formValue_on S _ (⟨hX b.2.1, hX b.2.2⟩ : (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S p.1.X))
  have e2 : restrictRealTo S p.1.X X (restrictSupport S (fineSet S p.1.X) p.1.U) = restrictSupport S (fineSet S X) p.1.U :=
    funext fun b => configValue_on S _ (⟨hX b.2.1, hX b.2.2⟩ : (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S p.1.X))
  show (_, _) ∈ (fun X => (T j).dom.arg X) X
  rw [hT j h1 hjn, e1, e2]
  exact h2

section Step

/-- The pairs of the class of the scale `j` which have a representative over the gauge field. -/
def openClass (Q : PairSetting hG S) (α₀ α₁ : ℝ) (𝒟 : ℕ → RealPairSets S N) (j : ℕ) : RealPairSets S N := fun X =>
  {p | p ∈ pairClass Q (min α₀ α₁) 𝒟 j X ∧ ∃ A', PairSpaceRep Q j X α₀ α₁ α₀ p.1 p.2 A'}

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ} {ρ : RefNumbers} {E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒟 : ℕ → RealPairSets 𝒢.S N}

/-- **The arguments of the old terms are carried by the symmetries of the grid**, if the sets `𝒟_m` are. -/
theorem argsSymmetric_of_collected (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (hOD : 𝒢.OD.IsTorus)
    (hT : ∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞.T j).dom.arg X) = moveArgs 𝒢.Q j (min α₀ α₁) (pairClass 𝒢.Q (min α₀ α₁) 𝒟 j))
    {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}
    (h𝒟 : ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' →
      h.shift = 0 ∨ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) → ∀ m ≤ n, CarriedOn (gridLatSym 𝒢.step.lt_k h) (gset 𝒢.S (n + 1) W) m (𝒟 m)) :
    X.ArgsSymmetric 𝒱 ρ' := by
  refine argsSymmetric_of_carriedOn X 𝒱 hOD fun {W} τ {h} hh hσ hτ hc j h1 hj => ?_
  have hN4 := StepGrid.four_lt 𝒢 𝒢.step.lt_k
  have hLn : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
  have hLj : 𝒢.S.L ^ j ≤ 𝒢.S.L ^ n := Nat.pow_le_pow_right 𝒢.S.Lpos hj
  have hg : KeepsDomains (gridLatSym 𝒢.step.lt_k h) n := (keepsDomains_gridLatSym 𝒢.step.lt_k h).mono (Nat.le_succ n)
  have hN : 7 ≤ SequenceAverages.N0 𝒢.S := by omega
  rw [hT j h1 hj]
  exact (carriedOn_pairClass (Q := 𝒢.Q) (h := min α₀ α₁) τ hσ hτ (Subset.refl _) hg hN (by omega) (h𝒟 hh hc) j hj).moveArgs τ hσ hτ (Subset.refl _) hg hj hN (by omega)

/-- **The open classes are symmetric**: the transport of a pair of the class of a scale by a symmetry of the grid lies in the class if it has a representative. -/
theorem overSymmetric_of_collected (X : FluctStep 𝔫 𝒢 𝒞)
    (hover : ∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞.T j).dom.over X) = openClass 𝒢.Q α₀ α₁ 𝒟 j)
    (hset : ∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ p ∈ (𝒞.T j).dom.set Y, ∃ U, (p, U) ∈ (𝒞.T j).dom.over Y)
    {ρ' : CubeGrid (SequenceAverages.N0 𝒢.S)}
    (h𝒟 : ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {h : LatticeSymm (stepGrid 𝒢.S 𝒢.step.lt_k).num}, h ∈ (stepGrid 𝒢.S 𝒢.step.lt_k).gridSymms ρ' →
      h.shift = 0 ∨ FitsHalfTorus ((stepGrid 𝒢.S 𝒢.step.lt_k).unionSites W) → ∀ m ≤ n, CarriedOn (gridLatSym 𝒢.step.lt_k h) (gset 𝒢.S (n + 1) W) m (𝒟 m)) :
    X.OverSymmetric ρ' := by
  intro W h hh hc j h1 hj Y hYW hY p hp
  obtain ⟨U, hU⟩ := hset j h1 hj Y p hp
  obtain ⟨hU1, B, hB⟩ := (congrFun (hover j h1 hj) Y).subset hU
  refine ⟨U, B, hB, hU, fun B' hB' => (congrFun (hover j h1 hj) _).superset ⟨?_, B', hB'⟩⟩
  obtain ⟨τ, hσ, hτ⟩ : ∃ τ : GridMap 𝒢.S 𝒢.S n (gfine 𝒢.S (n + 1) W), τ.σ = (gridLatSym 𝒢.step.lt_k h).σ ∧ ∀ x, τ.map x = (gridLatSym 𝒢.step.lt_k h).e x := by
    rcases hc with ⟨hp, hf⟩ | ⟨h0, -⟩
    · rw [gridLatSym_of_perm 𝒢.step.lt_k hp]
      exact exists_transMap 𝒢.S 𝒢.step.lt_k (isCubeUnion_gset (S := 𝒢.S) 𝒢.step.lt_k W) (smallLift_of_fitsHalfTorus 𝒢.step.lt_k hf) (CubeGrid.inLat_centre rfl h.shift)
    · rw [gridLatSym_of_shift 𝒢.step.lt_k h0]
      exact exists_permMap 𝒢.S ⟨h.perm, fun _ => false⟩ n (fun _ => rfl) _
  have hN4 := StepGrid.four_lt 𝒢 𝒢.step.lt_k
  have hLn : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
  have hg : KeepsDomains (gridLatSym 𝒢.step.lt_k h) n := (keepsDomains_gridLatSym 𝒢.step.lt_k h).mono (Nat.le_succ n)
  have hN : 7 ≤ SequenceAverages.N0 𝒢.S := by omega
  exact carriedOn_pairClass (Q := 𝒢.Q) (h := min α₀ α₁) τ hσ hτ (Subset.refl _) hg hN (by omega) (h𝒟 hh (hc.symm.imp And.left And.right)) j hj Y hYW hY p U hU1

end Step

end CoreLean.WilsonLoop

end
