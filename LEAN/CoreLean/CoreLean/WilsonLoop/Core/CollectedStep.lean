module

public import CoreLean.StepBeta
public import CoreLean.WilsonLoop.Core.TermsOnLink
public import CoreLean.WilsonLoop.Core.CollectedGain

/-!
# The second family of regular terms of a step

Core (`BALABAN_CORE.tex`), `thm:collected-step`(i), (iii): the family `𝐄_c^{(n+1)} = 𝐄_g^{(n+1)} + Σ_{m_j = n+1} 𝐄'_j` (`eq:collected-step`). The first
summand is `gain_derived`; the second is a family on the pairs of the constructions with the rate `(23/20)κ` (`collectedTermsOn`), whose constant is at most
`½E^c_{n+1}` (`sum_collectedConst_le`).

* `HasSmallMinimisers.mem_orbitOver`: the pairs of the minimal configurations for small real data are pairs of the constructions at the scale `n + 1`.
* `realSums_of_real`, `RealSums.congr`: the reality of the sums, from that of the terms, and for families with the same terms on the class.
* `collected_step`: **the statement.**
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

/-- **The pairs of the minimal configurations for small real data are pairs of the constructions** at the scale `n + 1` of the step. -/
theorem HasSmallMinimisers.mem_orbitOver (G : GaugeGroup N) {hG : G.LieInput} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (hϱ : P₀.ϱ ≤ ν.layer.ϱb) (hM : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM)
    (hβd : ν.βd ≤ P₀.βb) {α₀ α₁ : ℝ} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root 𝒢.S N)} (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers 𝒢.S N ρ r₀ r₁ c (n + 1) α₀ α₁) (hr : 0 < ρ.θ * r₀) (hreps : SelfReps 𝒢 α₀ α₁) {ε₃ : ℝ} (hε₃ : 0 < ε₃)
    (h𝓡 : HasSmallMinimisers 𝒢.Q {r | r ∈ 𝓡₀ ∧ IsLayerRegular hG 𝒢.S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) r.P} (n + 1) 𝒢.step.lt_k ε₃) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
      (currentPair 𝒢.S hG Z W, restrictSupport 𝒢.S (fineSet 𝒢.S Z) W) ∈ orbitOver 𝒢.Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁ Z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  obtain ⟨ε', hε', hE2⟩ := smallMin_layerGauges G hG hGc hconn R₀ P₀ hP₀ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq
    (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ) (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hM) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hβd)
    (Nat.succ_pos n) 𝒢.step.lt_k hr
  obtain ⟨ε, hε, H⟩ := hreps (min ε₃ ε') (lt_min hε₃ hε')
  refine ⟨ε, hε, fun W hW Z hZ => ?_⟩
  obtain ⟨W₁, w, hw, rfl, hW₁, hrep⟩ := H W hW
  have hWG : ∀ μ x, W₁ μ x ∈ G.carrier := hW₁.elim fun B' h => h.2.2.1.1
  obtain ⟨rt, ⟨hrt, hreg⟩, hP, hrW⟩ := h𝓡 W₁ (hW₁.mono (min_le_left _ _))
  have hb : IsBelow rt.P (n + 1) (fun _ => univ) Z := by
    rw [hP]
    exact ⟨le_rfl, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, subset_univ Z⟩
  have hR1 : rt.P.restrict (n + 1) (fun _ => univ) Z = ⟨n + 1, fun _ => univ, Z, W₁, current (aC 𝒢.S) hG W₁, W₁⟩ := by rw [hP]; rfl
  obtain ⟨F, -, hF⟩ := exists_joined_of_real (Q := 𝒢.Q) (ρ := ρ) (c := c) (𝓡 := 𝓡) hComplex hn.valid hn.scale hn.torus hrt hb
    (fun _ _ _ _ => mem_univ _) ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩ (by rw [hP]; exact hWG) (by rw [hP]) (by rw [hP]; exact hrW)
    (by rw [hP]; exact fun μ x => current_mem_lie hG (SequenceAverages.a0 𝒢.S) hWG μ x) hreg
    (by rw [hP]; exact hE2 W₁ (hW₁.mono (min_le_right _ _)) (n + 1) le_rfl _ Z) (by rw [hP]; exact hrep (n + 1) (Nat.succ_pos n) le_rfl Z hZ) hn.α₀_le hn.α₁_le
  rw [hR1] at hF
  have h1 : (currentPair 𝒢.S hG Z W₁, restrictSupport 𝒢.S (fineSet 𝒢.S Z) W₁) ∈ derivedOver 𝒢.Q ρ r₀ r₁ c 𝓡 𝓡₀ (n + 1) α₀ α₁ Z :=
    ⟨_, F, hF, rfl, fun _ _ => rfl, rfl, _, hrep (n + 1) (Nat.succ_pos n) le_rfl Z hZ⟩
  have h2 := gauge_mem_orbitOver (derivedOver_subset_orbitOver h1) hw
  rwa [currentPair_gauge 𝒢.S hG Z W₁ w fun x => hComplex (hw x), supportGauge_restrict] at h2

section Reality

variable {S : SeqDom} {aV0 : ℝ} {m : ℕ} {hm : m ≤ S.k} {E E' : TermFamily (N := N) S}

omit [NeZero N] in
/-- The minimal configurations for the trivial data are minimal configurations for small real data. -/
theorem smallMin_of_one {ε : ℝ} (hε : 0 ≤ ε) {U₁ : Config N (SequenceAverages.N0 S)} (hU₁ : MinimalField (fullSeq S m hm) hG aV0 (fun _ => 1) U₁) :
    SmallMin hG S aV0 m hm ε U₁ := by
  refine ⟨0, fun _ => G.zero_mem_lie, fun _ => by rw [Pi.zero_apply, norm_zero]; exact hε, ?_⟩
  have e : (fun c => expU (Complex.I • (0 : LBond (fullSeq S m hm) → Mat) c)) = fun _ => 1 :=
    funext fun c => Units.ext (by rw [Pi.zero_apply, smul_zero, expU_val, NormedSpace.exp_zero]; rfl)
  rw [e]
  exact hU₁

/-- The sums of a family are real at the minimal configurations for small real data if its terms are. -/
theorem realSums_of_real {ε : ℝ} (hε : 0 < ε) (h : ∀ W, SmallMin hG S aV0 m hm ε W → ∀ Z, IsLocDomain S m Z → ∀ z ∈ S.TL m ∩ Z,
      (E Z (currentPair S hG Z W) z).im = 0) : RealSums hG S aV0 m hm E := by
  have key : ∀ W, SmallMin hG S aV0 m hm ε W → (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m), regularSumAt hG m E W z).im = 0 := fun W hW =>
    finsum_mem_induction (p := fun w : ℂ => w.im = 0) Complex.zero_im (fun _ _ h1 h2 => by rw [Complex.add_im, h1, h2, add_zero]) fun z hz =>
      finsum_mem_induction (p := fun w : ℂ => w.im = 0) (s := {X | IsLocDomain S m X ∧ z ∈ X}) Complex.zero_im
        (fun _ _ h1 h2 => by rw [Complex.add_im, h1, h2, add_zero]) fun Z hZ => h W hW Z hZ.1 z ⟨hz, hZ.2⟩
  refine ⟨ε, hε, fun B hB hBn U U₁ hU hU₁ => ?_⟩
  rw [Complex.sub_im, key U ⟨B, hB, hBn, hU⟩, key U₁ (smallMin_of_one hε.le hU₁), sub_zero]

/-- The reality of the sums depends on the terms at the minimal configurations for small real data only. -/
theorem RealSums.congr {ε : ℝ} (hε : 0 < ε) (h : ∀ W, SmallMin hG S aV0 m hm ε W → ∀ Z, IsLocDomain S m Z → ∀ z ∈ S.TL m ∩ Z,
      E Z (currentPair S hG Z W) z = E' Z (currentPair S hG Z W) z) (hE : RealSums hG S aV0 m hm E) : RealSums hG S aV0 m hm E' := by
  have key : ∀ W, SmallMin hG S aV0 m hm ε W → ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m), regularSumAt hG m E W z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL m), regularSumAt hG m E' W z := fun W hW =>
    finsum_mem_congr rfl fun z hz => finsum_mem_congr (s := {X | IsLocDomain S m X ∧ z ∈ X}) rfl fun Z hZ => h W hW Z hZ.1 z ⟨hz, hZ.2⟩
  obtain ⟨ε', hε', H⟩ := hE
  refine ⟨min ε ε', lt_min hε hε', fun B hB hBn U U₁ hU hU₁ => ?_⟩
  rw [← key U ⟨B, hB, fun c => (hBn c).trans (min_le_left _ _), hU⟩, ← key U₁ (smallMin_of_one hε.le hU₁)]
  exact H B hB (fun c => (hBn c).trans (min_le_right _ _)) U U₁ hU hU₁

end Reality

/-- **`thm:collected-step`(i), (iii).** In the setting of `gain_on_class`, let `Σ_{m_j = n+1} 𝐄'_j` be the sum `Tr` of the collected families, a family on the
class of the scale `n + 1` with a constant of at most `½E'` and the rate `(23/20)κ` (`collectedTermsOn`, `sum_collectedConst_le` with
`E' = E^c_{n+1}`), and let `ae^{-3κ} ⩽ ½E'`. Then `𝐄_c^{(n+1)} = 𝐄_g^{(n+1)} + Σ_{m_j = n+1} 𝐄'_j` is a family of regular terms on this class
with the constants `E'` and `κ`, and `𝐄_g` has the constant `ae^{-3κ}` and the rate `κ_r - κ₂`. If the sums of `𝐄`, `𝐄_c`, and of the collected families are
real, up to their values at the trivial data, then so are those of `𝐄_c^{(n+1)}`, and its coefficient `β(𝐄_c^{(n+1)})` is real. The coefficient exists and has
the bounds of `prop_polarisation`, since `𝐄_c^{(n+1)}` is a family of old terms (`TermsOn.toOldFamilyOn`). -/
theorem collected_step (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hsimple : SimpleLie hG)
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρr : RefNumbers} {α₀ α₁ E₀ E₁ : ℝ} {𝔫 : FluctNums}
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρr α₀ α₁ E₀),
      P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → ν.βd ≤ P₀.βb → 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      -- the first family
      ∀ (𝒞 : StepCouplings ρr 𝒢 α₀ α₁ E₁) (T : ∀ j, RegularTerms 𝒢.Q j α₀ α₁ E₁ κ) (hT : ∀ j, 𝒞.T j = (T j).toOldFamily) (hE₁ : 0 < E₁) (hE : E₁ ≤ E₀),
      2 * E₁ ≤ E₀ → ∀ X : FluctStep 𝔫 𝒢 (𝒞.weaken hE₁ hE), GainTheorem X 𝒱 →
      10 * PolymerGrid.kappa2 ≤ κ →
      -- the classes and the second family
      ∀ {𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁}, IsStepClass 𝒢 𝔠 →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ (Tc : ∀ j (hj : j ≤ n), TermsOn 𝒢.Q j (𝔠 j (Nat.le_succ_of_le hj)).over (a * E₁) κ) (βc : ℕ → ℝ)
        (href : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ ch : ZoneChart 𝒢.S 𝒢.Q univ j hj,
          Cover.IsRefCoefficient ρr.a₆ ρr.C₂₀ ρr.δ₆ ρr.Ct ρr.Cs 𝒢.S 𝒢.Q hj ch (secondFamily ha T Tc j) (βc j / N) 𝒞.ℓr),
      ∃ (hd : ∀ j, ((secondCouplings 𝒞 ha T Tc βc href).T j).dom = ((firstOnClass 𝔠 𝒞 T hT).T j).dom)
        (hl : LineRef (firstOnClass 𝔠 𝒞 T hT) (secondCouplings 𝒞 ha T Tc βc href) hd) (h1 : E₁ + |(1 : ℝ)| * (a * E₁) ≤ E₀)
        (X₁ : FluctStep 𝔫 𝒢 ((firstOnClass 𝔠 𝒞 T hT).line (secondCouplings 𝒞 ha T Tc βc href) hE₁ (mul_pos ha hE₁).le hd hl 1 h1)), X₁.cut = X.cut ∧
        ∀ {κr : ℝ}, 11 / 10 * κ ≤ κr → κr ≤ 5 / 4 * κ → 5 * (X.C₁₁ * 𝔫.εf) ≤ PolymerGrid.c7 * Real.exp (-3 * κr) →
        ∀ {e E' : ℝ} (Tr : TermsOn 𝒢.Q (n + 1) (𝔠 (n + 1) le_rfl).over e (23 / 20 * κ)), 0 ≤ e → e ≤ E' / 2 →
          a * Real.exp (-3 * κ) ≤ E' / 2 →
          ∃ (Tg : TermsOn 𝒢.Q (n + 1) (𝔠 (n + 1) le_rfl).over (a * Real.exp (-3 * κ)) (κr - PolymerGrid.kappa2))
            (Tn : TermsOn 𝒢.Q (n + 1) (𝔠 (n + 1) le_rfl).over E' κ),
            (∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → ∀ q U, (q, U) ∈ (𝔠 (n + 1) le_rfl).over Z → ∀ z,
              Tg.E Z q z = gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z) ∧
            (∀ Z q z, Tn.E Z q z = Tg.E Z q z + Tr.E Z q z) ∧
            ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (T j).E ∧
            RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (Tc j hjn).E) →
              RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k Tr.E → RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k Tn.E ∧
                -- the coefficient of `prop_polarisation` for the family `Tn` of old terms
                ∀ (ch : ZoneChart 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k)
                  (P : LBond (zoneT 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k) → LBond (zoneT 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k) → ℂ),
                  (∀ B₁ B₂, polForm 𝒢.S ch (Tn.toOldFamilyOn (𝔠 (n + 1) le_rfl)).E B₁ B₂ =
                    ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
                  (∀ b b', P b b' = P b' b) → (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta 𝒢.S 𝒢.Q 𝒢.step.lt_k P).im = 0) := by
  obtain ⟨a₆, ha₆, H⟩ := gain_on_class G hG hGc hconn hsimple R₀ P₀ hP₀
  obtain ⟨a₆', ha₆', Hβ⟩ := beta_real_old G hG hGc hconn hsimple R₀ P₀ hP₀
  refine ⟨min a₆ a₆', lt_min ha₆ ha₆', ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 ρr α₀ α₁ E₀ E₁ 𝔫 𝒱 hϱ hM hβd hα₀ hα₁ hα₀a hα₁a hκ 𝒞 T hT hE₁ hE hE2 X hX hκ2 𝔠 h𝔠 a ha ha1 Tc βc href
  obtain ⟨hd, hl, h1, X₁, hcut, hreal, hterm⟩ := H 𝒱 hϱ hM hβd hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) hκ 𝒞 T hT hE₁ hE hE2 X hX h𝔠
    ha ha1 Tc βc href
  refine ⟨hd, hl, h1, X₁, hcut, fun {κr} hκ₁ hκ₂ h5 {e E'} Tr he he' haE => ?_⟩
  obtain ⟨Tg, hTg⟩ := hterm hκ₁ hκ₂ h5
  obtain ⟨ε, hε, hmem⟩ := h𝔠.minimisers
  have hκ0 : 0 ≤ κ := le_trans (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))
    zero_le_one))) hκ2
  have hg0 : 0 ≤ a * Real.exp (-3 * κ) := mul_nonneg ha.le (Real.exp_pos _).le
  let Tn := ((Tg.weaken hg0 haE (by linarith only [hκ₁, hκ2])).add (Tr.weaken he he' (by linarith only [hκ0]))).weaken
    (κ' := κ) (E₁ := E') (add_nonneg (hg0.trans haE) (he.trans he')) (add_halves E').le le_rfl
  refine ⟨Tg, Tn, hTg, fun _ _ _ => rfl, fun hR hRr => ?_⟩
  -- the reality of the sums
  have h6 := RealSums.congr hε (fun W hW Z hZ z hz => (hTg Z hZ ⟨z, hz.2⟩ _ _ ((hmem W hW).2 Z hZ) z).symm) (hreal hR)
  have h7 := realSums_add_mul h6 hRr 1
  have h8 : RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k Tn.E := by
    refine RealSums.congr hε (fun W _ Z _ z _ => ?_) h7
    exact congrArg (Tg.E Z (currentPair 𝒢.S hG Z W) z + ·) ((congrArg (· * Tr.E Z (currentPair 𝒢.S hG Z W) z) Complex.ofReal_one).trans (one_mul _))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  exact ⟨h8, fun ch P hP hs => Hβ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ)
    (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hM) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hβd) (Nat.succ_pos n) 𝒢.step.lt_k ch hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) (Tn.toOldFamilyOn (𝔠 (n + 1) le_rfl)) h8 P hP hs⟩

end CoreLean.WilsonLoop

end
