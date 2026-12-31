module

public import CoreLean.WilsonLoop.Core.CollectedStep

@[expose] public section

/-!
# The Open Classes of the Second Family Satisfy the Conditions of the Step

The classes `pairClass` of the scales `m ⩽ n`, formed from open classes `𝒟_m` which contain the pairs of the constructions, are classes of families of terms
(`TermClass`), and those of the scales `j ⩽ n + 1` satisfy the conditions `IsStepClass` of the step.

## Main Statements

* `OpenClassData`: the hypotheses; `OpenClassData.termClass`: the class of the scale `j`.
* `OpenClassData.baseArgs_subset`, `OpenClassData.orbitOver_subset`: it contains the pairs of the constructions, and its arguments contain the arguments of the
  constructions.
* `OpenClassData.isStepClass`: **the conditions of the step.**
-/

open Set Topology Metric MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section

variable {S : SeqDom} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {𝒟 : ℕ → RealPairSets S N} {n : ℕ} {α₀ α₁ : ℝ}

/-- **The hypotheses on the sets `𝒟_m`, the numbers, and the roots** for the open classes of the scales `m ⩽ n`. -/
structure OpenClassData (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (𝒟 : ℕ → RealPairSets S N) (n : ℕ) (α₀ α₁ : ℝ) : Prop where
  complex : G.carrier ≤ G.complexified
  numbers : ∀ j ≤ n, IsDerivedNumbers S N ρ r₀ r₁ c j α₀ α₁
  repGauge : ∀ j ≤ n, RepGauge Q j α₀ α₁
  trivial : ∀ j ≤ n, ∀ X, IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X (trivialData hG j X)
  /-- The sets `𝒟_m` are open classes. -/
  isOpen : ∀ m ≤ n, IsPairClass G (𝒟 m)
  /-- The sets `𝒟_m` contain the pairs of the constructions. -/
  joined : ∀ m ≤ n, ∀ (X : Set (Tor (ellT S.L S.mT))) (p : PairData S N × BaseForms N S), JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p →
    (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ 𝒟 m X

namespace OpenClassData

theorem isPairClass (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) : ∀ m ≤ n, IsPairClass G (pairClass Q (min α₀ α₁) 𝒟 m) :=
  isPairClass_pairClass h.complex (fun j hj => ⟨(h.numbers j hj.le).scale, (h.numbers j hj.le).torus⟩) h.isOpen

theorem mem_of_joined (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) : ∀ m ≤ n, ∀ (X : Set (Tor (ellT S.L S.mT))) (p : PairData S N × BaseForms N S),
    JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} p →
      (restrictPair S X p.1.Ub p.1.J, restrictSupport S (fineSet S X) p.1.U) ∈ pairClass Q (min α₀ α₁) 𝒟 m X :=
  joined_mem_pairClass h.complex (h.numbers n le_rfl).scale (fun j hj => h.numbers j hj.le) (h.numbers n le_rfl).min_le h.isOpen h.joined

theorem base_mem (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) {j : ℕ} (hj : j ≤ n) {X : Set (Tor (ellT S.L S.mT))} {P : PairData S N}
    (hP : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X P) :
    (restrictPair S X P.Ub P.J, restrictSupport S (fineSet S X) P.U) ∈ moveArgs Q j (min α₀ α₁) (pairClass Q (min α₀ α₁) 𝒟 j) X :=
  hP.mem_moveArgs_of h.complex (h.isPairClass j hj) (h.numbers j hj) (h.numbers j hj).min_le (h.mem_of_joined j hj)

/-- **The class of the scale `j`.** -/
def termClass (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) (j : ℕ) (hj : j ≤ n) : TermClass Q j α₀ α₁ :=
  (h.isPairClass j hj).termClass Q h.complex (h.numbers j hj).scale (h.numbers j hj).torus (h.repGauge j hj) fun X => h.base_mem hj (h.trivial j hj X)

theorem mem_of_gauge {𝒪 : RealPairSets S N} (h𝒪 : IsPairClass G 𝒪) {X : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {w : Site (SequenceAverages.N0 S) → GLN} (hw : ∀ x, w x ∈ G.carrier) (h : (gaugePair S w q, supportGauge U w) ∈ 𝒪 X) :
    (q, U) ∈ 𝒪 X := by
  have h2 := h𝒪.gauge X _ _ h (fun x => (w x)⁻¹) fun x => G.carrier.inv_mem (hw x)
  rw [RetainedUnit.gaugePair_gaugePair, supportGauge_supportGauge] at h2
  simp only [inv_mul_cancel] at h2
  rwa [RetainedUnit.gaugePair_one, supportGauge_id] at h2

/-- **The arguments of the constructions are arguments of the class.** -/
theorem baseArgs_subset (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) {j : ℕ} (hj : j ≤ n) (X : Set (Tor (ellT S.L S.mT))) :
    baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ j X ⊆ (h.termClass j hj).arg X := by
  rintro ⟨q, U⟩ ⟨w, hw, P, hP, h1, h2, h3⟩
  have hB : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ j X P := hP.elim id fun e => e ▸ h.trivial j hj X
  have hM := (h.isPairClass j hj).moveArgs (Q := Q) h.complex (h.numbers j hj).scale (h.numbers j hj).torus (h := min α₀ α₁)
  refine mem_of_gauge hM hw ?_
  have h4 : (gaugePair S w q, restrictSupport S (fineSet S X) P.U) ∈ moveArgs Q j (min α₀ α₁) (pairClass Q (min α₀ α₁) 𝒟 j) X :=
    hM.interior X _ _ (h.base_mem hj hB) _ h1 h2
  exact Set.mem_of_eq_of_mem (congrArg (Prod.mk (gaugePair S w q)) h3) h4

/-- **The pairs of the constructions belong to the class.** -/
theorem orbitOver_subset (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) {j : ℕ} (hj : j ≤ n) (X : Set (Tor (ellT S.L S.mT))) :
    orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ⊆ (h.termClass j hj).over X := by
  rintro ⟨q, U⟩ ⟨w, hw, P, F, hF, h1, h2, h3, A', hrep⟩
  refine ⟨mem_of_gauge (h.isPairClass j hj) hw ?_, ?_⟩
  · have h4 : (gaugePair S w q, restrictSupport S (fineSet S X) P.U) ∈ pairClass Q (min α₀ α₁) 𝒟 j X :=
      (h.isPairClass j hj).interior X _ _ (h.mem_of_joined j hj X (P, F) hF) _ h1 h2
    exact Set.mem_of_eq_of_mem (congrArg (Prod.mk (gaugePair S w q)) h3) h4
  · obtain ⟨A'', h5⟩ := h.repGauge j hj X _ _ _ hrep (fun x => (w x)⁻¹) fun x => G.carrier.inv_mem (hw x)
    rw [RetainedUnit.gaugePair_gaugePair, supportGauge_supportGauge] at h5
    simp only [inv_mul_cancel] at h5
    rw [RetainedUnit.gaugePair_one, supportGauge_id] at h5
    exact ⟨A'', h5⟩

end OpenClassData

end

/-- **The open classes satisfy the conditions of the step**, if the roots contain the minimal configurations for small real data. -/
theorem OpenClassData.isStepClass (G : GaugeGroup N) {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom}
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (hϱ : P₀.ϱ ≤ ν.layer.ϱb) (hM : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM)
    (hβd : ν.βd ≤ P₀.βb) {α₀ α₁ : ℝ} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root 𝒢.S N)} {𝒟 : ℕ → RealPairSets 𝒢.S N}
    (h : OpenClassData 𝒢.Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 (n + 1) α₀ α₁) (hr : 0 < ρ.θ * r₀) (hreps : SelfReps 𝒢 α₀ α₁) {ε₃ : ℝ} (hε₃ : 0 < ε₃)
    (h𝓡 : HasSmallMinimisers 𝒢.Q {r | r ∈ 𝓡₀ ∧ IsLayerRegular hG 𝒢.S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) r.P} (n + 1) 𝒢.step.lt_k ε₃) : IsStepClass 𝒢 h.termClass where
  args Z _ q U hq j hj1 hj Y hY hYl := (mem_pairClass.1 hq.1).2 j (Nat.lt_succ_of_le hj) hj1 Y hY hYl
  minimisers := by
    obtain ⟨ε, hε, H⟩ := HasSmallMinimisers.mem_baseArgs (𝓡 := 𝓡) G hGc hconn hP₀ hϱ hM hβd h.complex (fun j hj => h.numbers j (Nat.le_succ_of_le hj)) hr hreps hε₃ h𝓡
    obtain ⟨ε', hε', H'⟩ := HasSmallMinimisers.mem_orbitOver (𝓡 := 𝓡) G hGc hconn hP₀ hϱ hM hβd h.complex (h.numbers (n + 1) le_rfl) hr hreps hε₃ h𝓡
    exact ⟨min ε ε', lt_min hε hε', fun W hW => ⟨fun j hj1 hj X hX => h.baseArgs_subset _ X (H W (hW.mono (min_le_left _ _)) j hj1 hj X hX),
      fun Z hZ => h.orbitOver_subset _ Z (H' W (hW.mono (min_le_right _ _)) Z hZ)⟩⟩

end CoreLean.WilsonLoop

end
