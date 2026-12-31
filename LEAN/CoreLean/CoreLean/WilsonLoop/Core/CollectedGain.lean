module

public import CoreLean.StepGain
public import CoreLean.WilsonLoop.Core.SmallMinimisers
public import CoreLean.WilsonLoop.Core.TermClass

/-!
# The increment by the second family

Core (`BALABAN_CORE.tex`), `thm:collected-step`(i), (iii) for the family `𝐄_g^{(n+1)}`. The theorem `GainTheorem` of the step on the torus
(`small_field_step`) is stated for a class of pairs. Here the first family is a family of regular terms `𝐄^{(j)}`, restricted to classes `𝔠 j` (`TermClass`),
and the second one consists of families `𝐄_c^{(j)}` on these classes (`TermsOn`).

* `gauge_mem_baseArgs`, `restrict_mem_baseArgs`: the arguments of the constructions contain their transforms and the restrictions of the pairs of the coarser scales.
* `HasSmallMinimisers.trivial_root`: the trivial configuration is a root.
* `HasSmallMinimisers.mem_baseArgs`: the pairs of the minimal configurations for small real data are arguments of the constructions.
* `IsStepClass`, `firstOnClass`, `secondCouplings`: the conditions on the classes, and the couplings with the two families.
* `gain_on_class`: **the statement.**
-/

@[expose] public section

open Set Topology Metric MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Args

variable {S : SeqDom} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {α₀ α₁ : ℝ}

/-- The transforms of an argument are arguments. -/
theorem gauge_mem_baseArgs {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} (h : (q, U) ∈ baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ j X) {v : Site (SequenceAverages.N0 S) → GLN}
    (hv : ∀ x, v x ∈ G.carrier) : (gaugePair S v q, supportGauge U v) ∈ baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ j X := by
  obtain ⟨w, hw, P, hP, h1, h2, h3⟩ := h
  have e : gaugePair S (fun x => w x * (v x)⁻¹) (gaugePair S v q) = gaugePair S w q := by
    rw [RetainedUnit.gaugePair_gaugePair]; simp only [inv_mul_cancel_right]
  have e' : supportGauge (supportGauge U v) (fun x => w x * (v x)⁻¹) = supportGauge U w := by
    rw [supportGauge_supportGauge]; simp only [inv_mul_cancel_right]
  exact ⟨fun x => w x * (v x)⁻¹, fun x => G.carrier.mul_mem (hw x) (G.carrier.inv_mem (hv x)), P, hP, by rw [e]; exact h1, by rw [e]; exact h2,
    e'.trans h3⟩

/-- **The restrictions of the pairs of the constructions at the scale `m` are arguments of the class at the finer scales.** -/
theorem restrict_mem_baseArgs {m j : ℕ} (hm : m ≤ S.k) (hj : j < m) {Y Z : Set (Tor (ellT S.L S.mT))} (hY : Y ⊆ Z)
    {q : RetainedSmallField.PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : (q, U) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ Z) :
    (restrictPairTo S Z Y q, restrictRealTo S Z Y U) ∈ baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ j Y := by
  obtain ⟨w, hw, P, F, hF, hq1, hq2, hU, -⟩ := h
  have hb := fun b : XBonds S Y => bond_mem_of_subset S hY b
  refine ⟨w, hw, P, .inl (.coarse F m Z hF hm hj hY), ?_, fun b hbI => ?_, ?_⟩
  · rw [← restrictPairTo_gaugePair hY]
    funext b
    exact (configValue_on S _ (hb b)).trans (congrFun hq1 ⟨b.val, hb b⟩)
  · rw [← restrictPairTo_gaugePair hY]
    exact (formValue_on S _ (hb b)).trans (hq2 ⟨b.val, hb b⟩ (isInteriorBond_mono (preimage_mono hY) hbI))
  · rw [← restrictRealTo_supportGauge hY]
    funext b
    exact (configValue_on S _ (hb b)).trans (congrFun hU ⟨b.val, hb b⟩)

/-- The trivial configuration is a minimal configuration for small data. -/
theorem smallMin_one {m : ℕ} (hm : m ≤ S.k) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) : SmallMin hG S a m hm ε (1 : Config N (SequenceAverages.N0 S)) := by
  refine ⟨0, fun _ => G.zero_mem_lie, fun _ => by rw [Pi.zero_apply, norm_zero]; exact hε, ?_⟩
  have e : (fun c => expU (Complex.I • (0 : LBond (fullSeq S m hm) → Mat) c)) = 1 :=
    funext fun c => Units.ext (by rw [Pi.zero_apply, smul_zero, expU_val, NormedSpace.exp_zero]; rfl)
  rw [e]
  exact minimalField_one (fullSeq S m hm) hG ha

/-- **The trivial pair on the torus is a root**, if the roots contain the minimal configurations for small data. -/
theorem HasSmallMinimisers.trivial_root {m : ℕ} {hm : m ≤ S.k} {ε : ℝ} (h : HasSmallMinimisers Q 𝓡₀ m hm ε) (ha : 0 ≤ Q.P.aV0) (hε : 0 ≤ ε) :
    ∃ rt ∈ 𝓡₀, rt.P = trivialData hG m univ :=
  (h 1 (smallMin_one hm ha hε)).imp fun _ h => ⟨h.1, h.2.1⟩

end Args

section Step

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρr : RefNumbers} {α₀ α₁ E₀ E₁ : ℝ}
  {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root 𝒢.S N)}

/-! ### The step with the two families -/

/-- **The conditions on the classes `𝔠 j` of the second family**, for the scales `j ⩽ n + 1`: the restrictions of the pairs of the class of the scale `n + 1` to the
domains of the scales `j ⩽ n` are arguments of the class of the scale `j`, and the pairs of the minimal configurations for small real data are arguments of the
classes of the scales `j ⩽ n` and belong to the class of the scale `n + 1`. -/
structure IsStepClass (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁) : Prop where
  args : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q U, (q, U) ∈ (𝔠 (n + 1) le_rfl).over Z → ∀ j, 1 ≤ j → ∀ hj : j ≤ n, ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y →
    (restrictPairTo 𝒢.S Z Y q, restrictRealTo 𝒢.S Z Y U) ∈ (𝔠 j (Nat.le_succ_of_le hj)).arg Y
  minimisers : ∃ ε : ℝ, 0 < ε ∧ ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W →
    (∀ j, 1 ≤ j → ∀ hj : j ≤ n, ∀ X, IsLocDomain 𝒢.S j X →
        (currentPair 𝒢.S hG X W, restrictSupport 𝒢.S (fineSet 𝒢.S X) W) ∈ (𝔠 j (Nat.le_succ_of_le hj)).arg X) ∧
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → (currentPair 𝒢.S hG Z W, restrictSupport 𝒢.S (fineSet 𝒢.S Z) W) ∈ (𝔠 (n + 1) le_rfl).over Z

variable {𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁}

/-- **The class of the scale `n + 1` is a class for the new terms.** -/
theorem IsStepClass.isArgClass (h : IsStepClass 𝒢 𝔠) {T : ∀ j : ℕ, OldFamily 𝒢.Q j α₀ α₁ E₀ κ} (hT : ∀ j, ∀ hj : j ≤ n, (T j).dom = (𝔠 j (Nat.le_succ_of_le hj)).toTermDomain) :
    IsArgClass 𝒢 T 𝒢.Q.Br 𝒢.Q.one_le_Br α₀ α₁ (𝔠 (n + 1) le_rfl).over where
  rep Z _ q U hq := (𝔠 (n + 1) le_rfl).rep Z q U hq
  args Z hZ q U hq j hj1 hj Y hY hYl := by rw [hT j hj]; exact h.args Z hZ q U hq j hj1 hj Y hY hYl
  gauge := (𝔠 (n + 1) le_rfl).gauge
  interior := (𝔠 (n + 1) le_rfl).interior

open Classical in
/-- The domain of the scale `j`: the class `𝔠 j` for `j ⩽ n`. The domains of the scales `j > n`, which are not read, are the whole spaces. -/
def stepDomain (𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁) (j : ℕ) : TermDomain 𝒢.Q j α₀ α₁ :=
  if hj : j ≤ n then (𝔠 j (Nat.le_succ_of_le hj)).toTermDomain else .full 𝒢.Q j α₀ α₁

theorem stepDomain_eq (𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁) {j : ℕ} (hj : j ≤ n) :
    stepDomain 𝔠 j = (𝔠 j (Nat.le_succ_of_le hj)).toTermDomain := dite_eq_left hj

theorem stepDomain_over (𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁) (j : ℕ) (X : Set 𝒢.Tr) :
    (stepDomain 𝔠 j).over X ⊆ (TermDomain.full 𝒢.Q j α₀ α₁).over X := by
  by_cases hj : j ≤ n
  · rw [stepDomain_eq 𝔠 hj]; exact (𝔠 j _).over_subset_full X
  · rw [show stepDomain 𝔠 j = .full 𝒢.Q j α₀ α₁ from dite_eq_right hj]

/-- **The couplings with the first family on the classes `𝔠 j`.** -/
def firstOnClass (𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁) (𝒞 : StepCouplings ρr 𝒢 α₀ α₁ E₁)
    (T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ) (hT : ∀ j, 𝒞.T j = (T j).toOldFamily) : StepCouplings ρr 𝒢 α₀ α₁ E₁ :=
  𝒞.onDom (stepDomain 𝔠) (fun j X => by rw [hT j]; exact (stepDomain 𝔠 j).set_sub X) fun j X => by rw [hT j]; exact stepDomain_over 𝔠 j X

open Classical in
/-- The second family at the scale `j`. The families of the scales `j > n`, which are not read, are multiples of the first one. -/
def secondFamily {a : ℝ} (ha : 0 < a) (T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ)
    (Tc : ∀ j (hj : j ≤ n), TermsOn 𝒢.Q j (𝔠 j (Nat.le_succ_of_le hj)).over (a * E₁) κ) (j : ℕ) : OldFamily 𝒢.Q j α₀ α₁ (a * E₁) κ :=
  if hj : j ≤ n then (Tc j hj).toOldFamilyOn (𝔠 j (Nat.le_succ_of_le hj)) else (T j).toOldFamily.scale a (by rw [abs_of_pos ha])

variable {a : ℝ} {ha : 0 < a} {T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ}
  {Tc : ∀ j (hj : j ≤ n), TermsOn 𝒢.Q j (𝔠 j (Nat.le_succ_of_le hj)).over (a * E₁) κ}

theorem secondFamily_eq {j : ℕ} (hj : j ≤ n) : secondFamily ha T Tc j = (Tc j hj).toOldFamilyOn (𝔠 j (Nat.le_succ_of_le hj)) := dite_eq_left hj

theorem secondFamily_dom (j : ℕ) : (secondFamily ha T Tc j).dom = stepDomain 𝔠 j := by
  by_cases hj : j ≤ n
  · rw [secondFamily_eq hj, stepDomain_eq 𝔠 hj]; rfl
  · rw [show secondFamily ha T Tc j = (T j).toOldFamily.scale a (by rw [abs_of_pos ha]) from dite_eq_right hj,
      show stepDomain 𝔠 j = .full 𝒢.Q j α₀ α₁ from dite_eq_right hj]
    rfl

/-- **The couplings with the second family** and the numbers `β^c_j`, which are coefficients of it with the reference length of the first. -/
def secondCouplings (𝒞 : StepCouplings ρr 𝒢 α₀ α₁ E₁) (ha : 0 < a) (T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ)
    (Tc : ∀ j (hj : j ≤ n), TermsOn 𝒢.Q j (𝔠 j (Nat.le_succ_of_le hj)).over (a * E₁) κ) (βc : ℕ → ℝ)
    (href : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ ch : ZoneChart 𝒢.S 𝒢.Q univ j hj,
      Cover.IsRefCoefficient ρr.a₆ ρr.C₂₀ ρr.δ₆ ρr.Ct ρr.Cs 𝒢.S 𝒢.Q hj ch (secondFamily ha T Tc j) (βc j / N) 𝒞.ℓr) :
    StepCouplings ρr 𝒢 α₀ α₁ (a * E₁) where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T := secondFamily ha T Tc
  β := βc
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref := href

/-- **The pairs of the minimal configurations for small real data are arguments of the constructions** at the scales `j ⩽ n`. -/
theorem HasSmallMinimisers.mem_baseArgs (G : GaugeGroup N) {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom}
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (hϱ : P₀.ϱ ≤ ν.layer.ϱb) (hM : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM)
    (hβd : ν.βd ≤ P₀.βb) {α₀ α₁ : ℝ} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root 𝒢.S N)} (hComplex : G.carrier ≤ G.complexified)
    (hd : ∀ j ≤ n, IsDerivedNumbers 𝒢.S N ρ r₀ r₁ c j α₀ α₁)
    (hr : 0 < ρ.θ * r₀) (hreps : SelfReps 𝒢 α₀ α₁) {ε₃ : ℝ} (hε₃ : 0 < ε₃) 
    (h𝓡 : HasSmallMinimisers 𝒢.Q {r | r ∈ 𝓡₀ ∧ IsLayerRegular hG 𝒢.S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) r.P} (n + 1) 𝒢.step.lt_k ε₃) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W → ∀ j, 1 ≤ j → j ≤ n → ∀ X, IsLocDomain 𝒢.S j X →
      (currentPair 𝒢.S hG X W, restrictSupport 𝒢.S (fineSet 𝒢.S X) W) ∈ baseArgs 𝒢.Q ρ r₀ r₁ c 𝓡 𝓡₀ j X := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  obtain ⟨ε', hε', hE2⟩ := smallMin_layerGauges G hG hGc hconn R₀ P₀ hP₀ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq
    (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ) (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hM) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hβd)
    (Nat.succ_pos n) 𝒢.step.lt_k hr
  obtain ⟨ε, hε, H⟩ := hreps (min ε₃ ε') (lt_min hε₃ hε')
  refine ⟨ε, hε, fun W hW j hj1 hjn X hX => ?_⟩
  obtain ⟨W₁, w, hw, rfl, hW₁, hrep⟩ := H W hW
  have h1 := smallMin_mem_baseArgs (𝓡 := 𝓡) hComplex h𝓡 (hW₁.mono (min_le_left _ _)) (hjn.trans (Nat.le_succ n)) (hd j hjn)
    (hE2 W₁ (hW₁.mono (min_le_right _ _)) j (hjn.trans (Nat.le_succ n)) _ X) (hrep j hj1 (hjn.trans (Nat.le_succ n)) X hX)
  have h2 := gauge_mem_baseArgs h1 hw
  rwa [currentPair_gauge 𝒢.S hG X W₁ w fun x => hComplex (hw x), supportGauge_restrict] at h2

end Step

/-- **`thm:collected-step`(i), (iii) for `𝐄_g^{(n+1)}`, on the classes of the second family.** Let `X` be a step on the torus for the first family `𝐄^{(j)}`, `β_j`,
regular terms on the whole spaces with the constant `E₁ ⩽ ½E₀`, for which `GainTheorem` holds (`small_field_step`), and let `𝐄_c^{(j)}`, `β^c_j` be families on
classes `𝔠 j` which satisfy `IsStepClass`, with the constant `aE₁`, `a ⩽ 1`. Then there is a step `X₁` with the old terms `𝐄 + 𝐄_c` and the numbers `β + β^c`, and
`𝐄_g`, the difference of the new terms, is on the class of the scale `n + 1` a family of regular terms with the constant `ae^{-3κ}` and the rate
`κ^♯ = κ_r - κ₂`. If the sums of both families are real, up to their values at the trivial data, then so are those of `𝐄_g`. -/
theorem gain_on_class (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hsimple : SimpleLie hG)
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρr : RefNumbers} {α₀ α₁ E₀ E₁ : ℝ} {𝔫 : FluctNums}
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρr α₀ α₁ E₀),
      P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → ν.βd ≤ P₀.βb → 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      -- the first family
      ∀ (𝒞 : StepCouplings ρr 𝒢 α₀ α₁ E₁) (T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ) (hT : ∀ j, 𝒞.T j = (T j).toOldFamily) (hE₁ : 0 < E₁) (hE : E₁ ≤ E₀),
      2 * E₁ ≤ E₀ → ∀ X : FluctStep 𝔫 𝒢 (𝒞.weaken hE₁ hE), GainTheorem X 𝒱 →
      -- the classes and the second family
      ∀ {𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁}, IsStepClass 𝒢 𝔠 →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ (Tc : ∀ j (hj : j ≤ n), TermsOn 𝒢.Q j (𝔠 j (Nat.le_succ_of_le hj)).over (a * E₁) κ) (βc : ℕ → ℝ)
        (href : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ ch : ZoneChart 𝒢.S 𝒢.Q univ j hj,
          Cover.IsRefCoefficient ρr.a₆ ρr.C₂₀ ρr.δ₆ ρr.Ct ρr.Cs 𝒢.S 𝒢.Q hj ch (secondFamily ha T Tc j) (βc j / N) 𝒞.ℓr),
      ∃ (hd : ∀ j, ((secondCouplings 𝒞 ha T Tc βc href).T j).dom = ((firstOnClass 𝔠 𝒞 T hT).T j).dom)
        (hl : LineRef (firstOnClass 𝔠 𝒞 T hT) (secondCouplings 𝒞 ha T Tc βc href) hd) (h1 : E₁ + |(1 : ℝ)| * (a * E₁) ≤ E₀)
        (X₁ : FluctStep 𝔫 𝒢 ((firstOnClass 𝔠 𝒞 T hT).line (secondCouplings 𝒞 ha T Tc βc href) hE₁ (mul_pos ha hE₁).le hd hl 1 h1)), X₁.cut = X.cut ∧
        -- (iii)
        ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (T j).E ∧
            RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (Tc j hjn).E) →
          RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k (gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br)) ∧
        -- (i)
        ∀ {κr : ℝ}, 11 / 10 * κ ≤ κr → κr ≤ 5 / 4 * κ → 5 * (X.C₁₁ * 𝔫.εf) ≤ PolymerGrid.c7 * Real.exp (-3 * κr) →
          ∃ Tg : TermsOn 𝒢.Q (n + 1) (𝔠 (n + 1) le_rfl).over (a * Real.exp (-3 * κ)) (κr - PolymerGrid.kappa2),
            ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → ∀ q U, (q, U) ∈ (𝔠 (n + 1) le_rfl).over Z → ∀ z,
              Tg.E Z q z = gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z := by
  obtain ⟨a₆, ha₆, H⟩ := line_ref G hG hGc hconn hsimple R₀ P₀ hP₀
  refine ⟨a₆, ha₆, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 ρr α₀ α₁ E₀ E₁ 𝔫 𝒱 hϱ hM hβd hα₀ hα₁ hα₀a hα₁a hκ 𝒞 T hT hE₁ hE hE2 X hX 𝔠 h𝔠 a ha ha1 Tc βc href
  have hd : ∀ j, ((secondCouplings 𝒞 ha T Tc βc href).T j).dom = ((firstOnClass 𝔠 𝒞 T hT).T j).dom := fun j => secondFamily_dom (ha := ha) (T := T) (Tc := Tc) j
  have hl := H (firstOnClass 𝔠 𝒞 T hT) (secondCouplings 𝒞 ha T Tc βc href) hd hϱ hM hβd hα₀ hα₁ hα₀a hα₁a hE₁ hκ rfl
  have h1 : E₁ + |(1 : ℝ)| * (a * E₁) ≤ E₀ := by
    rw [abs_one, one_mul]
    linarith only [hE2, mul_le_mul_of_nonneg_right ha1 hE₁.le]
  obtain ⟨ε, hε, hbg⟩ := h𝔠.minimisers
  have hE₁' : ∀ j, ((firstOnClass 𝔠 𝒞 T hT).T j).E = (T j).E := fun j => congrArg OldFamily.E (hT j)
  have harg : ∀ j, ∀ hj : j ≤ n, ((firstOnClass 𝔠 𝒞 T hT).T j).dom = (𝔠 j (Nat.le_succ_of_le hj)).toTermDomain := fun j hj => stepDomain_eq 𝔠 hj
  have hEc : ∀ j, ∀ hj : j ≤ n, ((secondCouplings 𝒞 ha T Tc βc href).T j).E = (Tc j hj).E := fun j hj =>
    congrArg OldFamily.E (secondFamily_eq (ha := ha) (T := T) hj)
  obtain ⟨X₁, hcut, hreal, hterm⟩ := hX (firstOnClass 𝔠 𝒞 T hT) (secondCouplings 𝒞 ha T Tc βc href) hE₁ ha ha1 hE2 hd hl h1 rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) (fun j Y q U hq w hw => by
      by_cases hj : j ≤ n
      · rw [harg j hj] at hq ⊢
        exact (𝔠 j _).arg_gauge Y q U hq w hw
      · have e : ((firstOnClass 𝔠 𝒞 T hT).T j).dom = .full 𝒢.Q j α₀ α₁ := dite_eq_right hj
        rw [e]; exact mem_univ _) hε fun W hW j Y z hm => by
      obtain ⟨hj1, hjn, -, hY, -⟩ := id hm
      rw [harg j hjn]
      exact (hbg W hW).1 j hj1 hjn Y hY
  refine ⟨hd, hl, h1, X₁, hcut, fun hR => hreal fun j hj1 hjn => ?_, fun hκ₁ hκ₂ h5 => hterm hκ₁ hκ₂ h5 (h𝔠.isArgClass harg)⟩
  rw [hE₁' j, hEc j hjn]
  exact hR j hj1 hjn

end CoreLean.WilsonLoop

end
