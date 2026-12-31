module

public import CoreLean.WilsonLoop.Core.JoinedUsers
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

@[expose] public section

/-!
# The trivial pair in the domain of the new term

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii). The trivial pair `(1, 0)` on a set is a pair of the constructions which is its own real point, since it is formed from
the trivial root. So it is joined to real pairs by a constant family, and the domain of the new term contains its orbit under the gauge transformations with values in `G`.

* `joined_trivial`: the trivial pair, with the forms zero, for the sequence of the whole torus.
* `FluctStepRead.trivial_mem_of_families`: the orbit of the trivial pair in the sets which contain the pairs of the families.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

section

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii}

/-- The field zero over the trivial pair is a free field. -/
theorem isFreeField_zero (hρ : ρ.IsValid N S.L) (i : ℕ) (X : Set (Tor (ellT S.L S.mT))) : IsFreeField Q ρ i X 1 0 0 := by
  have hz : 0 ≤ ρ.ρ₂ i := mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg i)
  have hA : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  exact
    { form_mem := fun _ _ => G.lie_subset_lieC G.zero_mem_lie
      form_sup := (mul_nonpos_of_nonneg_of_nonpos (Lattices.sp_pos S.Lpos i).le ((supOn_le_iff le_rfl).2 fun _ _ => by simp)).trans hz
      form_grad := (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        ((supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, hA])).trans hz
      second := isOfSize_zero hG _ _ _ _ (div_nonneg (hρ.ρ₀_nonneg i) (zero_le_one.trans hρ.one_le_CJ)) }

/-- **The trivial pair is joined to real pairs** within `𝔈_i(X; ρ)`, by the constant family. -/
theorem joined_trivial (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {𝓡 : Set (Root S N)} {k' : ℕ} (h𝓡 : trivialRoot S N k' ∈ 𝓡) {i : ℕ} (hi : i ≤ k')
    (X : Set (Tor (ellT S.L S.mT))) :
    JoinedToReal G (formedSet Q ρ 𝓡 .large) (⟨i, fun _ => Set.univ, X, 1, 0, 1⟩, (⟨0, 0, 0, 0, 0⟩ : BaseForms N S)) := by
  have hCJ : 0 ≤ ρ.CJ := zero_le_one.trans hρ.one_le_CJ
  obtain ⟨hJ0, K, ψ, p, hK⟩ := isOfSize_zero hG Q.βd X (1 : Config N (SequenceAverages.N0 S)) i (div_nonneg (div_nonneg (hρ.ρ₀_nonneg i) hCJ) zero_le_two)
  have h1 := ((isFreeField_zero (Q := Q) hρ i X).explicit_trivial hρ hJ0 hK).zero_second fun l hl =>
    hρ.factor_mul_nonneg .large hl (div_nonneg (hρ.ρ₀_nonneg l) hCJ)
  rw [show expMul (aC S) (0 : Form1 N (SequenceAverages.N0 S)) 1 = 1 from expMul_zero' _ _] at h1
  have hE : (⟨i, fun _ => Set.univ, X, 1, 0, 1⟩ : PairData S N).IsExplicit Q ρ .large :=
    ⟨layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun l => mul_nonneg zero_le_one (hρ.ρ₀_nonneg l), 0, 0, 0, 0, h1⟩
  have hF : Formed Q ρ 𝓡 (trivialRoot S N k') false ⟨i, fun _ => Set.univ, X, 1, 0, 1⟩ ⟨i, fun _ => Set.univ, X, 1, 0, 1⟩ :=
    .root (r := trivialRoot S N k') (j := i) (Ω := fun _ => Set.univ) (X := X) h𝓡
      ⟨hi, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, Set.subset_univ X⟩
  refine JoinedToReal.of_real ⟨⟨_, _, _, ⟨hF, hE, baseCurrent_of_explicit hc hρ hE fun μ x _ => ?_⟩, Root.hasBaseForm_zero hρ rfl rfl (isLayerRegular_one hρ.one_le_Kreg (fun l => mul_nonneg (by norm_num) (hρ.reg_nonneg l)) rfl)⟩, h1⟩ (fun μ x => ⟨G.carrier.one_mem, G.zero_mem_lie⟩)
    ⟨fun _ _ _ => G.zero_mem_lie, fun _ _ _ _ _ => G.zero_mem_lie, fun _ _ => G.zero_mem_lie, fun _ _ _ => G.zero_mem_lie, fun _ _ _ => G.zero_mem_lie⟩
  exact (congrFun (congrFun (WilsonLoop.current_one (aC S) hG) μ) x).symm

end

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {I : X.CreatedInput O}
  {Λ ts : ℝ} {ϱ : Fin (n + 1) → ℝ} {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le 𝒢.Q.βd κ Λ ϱ} {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)}
  {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}

/-- **The orbit of the trivial pair lies in the sets `𝒰(Z)`** which contain the orbits of the pairs of the families, thus in the domain of the new term. -/
theorem trivial_mem_of_families {𝒰 : ∀ Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx, Set (RetainedSmallField.PairOn (N := N) 𝒢.S (X.gs Z))} (hc : G.carrier ≤ G.complexified) {ρs : StepRadii} (hρs : ρs.IsValid N 𝒢.S.L) {𝓡 : Set (Root 𝒢.S N)} {k' : ℕ}
    (h𝓡 : trivialRoot 𝒢.S N k' ∈ 𝓡) (hk' : n + 1 ≤ k')
    -- `PairFam.IsFormed.movesOver`, `exists_localDom`
    (hmem : ∀ (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (f : X.PairFam Z), f.IsFormed P rg ts hBr a₀ a₁ →
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → gaugePair 𝒢.S w (f.q Complex.I) ∈ 𝒰 Z)
    -- `exists_joined_family`
    (hfam : ∀ (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (p : PairData 𝒢.S N × BaseForms N 𝒢.S), JoinedToReal G (formedSet 𝒢.Q ρs 𝓡 .large) p →
      p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
        ∃ f : X.PairFam Z, f.IsFormed P rg ts hBr a₀ a₁ ∧ f.q Complex.I = innerPair (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J))
    (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hw : ∀ x, w x ∈ G.carrier) :
    gaugePair 𝒢.S w (restrictPair 𝒢.S (X.gs Z) 1 0) ∈ 𝒰 Z := by
  obtain ⟨f, hf, hq⟩ := hfam Z _ (joined_trivial (Q := 𝒢.Q) hc hρs h𝓡 hk' (X.gs Z)) (fun _ _ _ _ => Set.mem_univ _) ⟨rfl, fun _ _ _ _ _ _ => Set.mem_univ _⟩ rfl rfl
  have h := hmem Z f hf w hw
  rw [hq] at h
  rwa [show innerPair (restrictPair 𝒢.S (X.gs Z) (1 : Config N (SequenceAverages.N0 𝒢.S)) 0) = restrictPair 𝒢.S (X.gs Z) 1 0 from
    Prod.ext rfl (funext fun b => ite_self _)] at h

end WilsonLoop

end CoreLean

end
