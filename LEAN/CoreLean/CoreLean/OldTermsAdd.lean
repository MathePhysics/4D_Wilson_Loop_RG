module

public import CoreLean.LocalisedActionStatement
public import CoreLean.MinSums1

/-! # Sums of families of old terms

BALABAN_CORE.tex, `thm:collected-step`: the old terms of the fluctuation integral are the sums `𝐄^{(j)} + 𝐄_c^{(j)}` of a family of regular terms and of
a family on the pairs of the constructions, with the numbers `β_j + β^c_j`. The first family is restricted to the class of the pairs of the second one.
The coefficient `β(𝐄)` of `eq:coefficient` is linear in the family: it is formed with the second derivative at `0` of the sum `𝗌` of the terms at the minimal
configurations, which does not depend on the chart of these configurations, since the sums of two charts agree at the small real data
(`lem:minimal-sums`(i)) and are holomorphic.

* `OldFamily.onDom`: the terms on a smaller class of pairs; `OldFamily.weaken`: the same terms with a larger constant; `OldFamily.add`: the sum of two
  families on the same class.
* `polForm_chart`: the polarisation does not depend on the chart; `polForm_add`: it is linear.
* `IsRefCoefficient.weaken`, `isRefCoefficient_add`: **`β + β'` is a coefficient of `𝐄 + 𝐄'`**.
* `StepCouplings.onDom`, `StepCouplings.weaken`, `StepCouplings.add`: the couplings with these families. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths AverageHolo
  SequenceOperators RetainedSmallField RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Family

variable {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ E₁ κ : ℝ}

/-- **The terms on a smaller class of pairs.** -/
def _root_.CoreLean.RetainedSmallField.OldFamily.onDom (T : OldFamily Q j α₀ α₁ E₀ κ) (𝔡 : TermDomain Q j α₀ α₁)
    (hs : ∀ X, 𝔡.set X ⊆ T.dom.set X) (ho : ∀ X, 𝔡.over X ⊆ T.dom.over X) : OldFamily Q j α₀ α₁ E₀ κ where
  dom := 𝔡
  E := T.E
  holo X hX z hz _ c r f hf U hm := T.holo X hX z hz c r f hf U fun w hw => ⟨ho X (hm w hw).1, (hm w hw).2⟩
  gauge_inv X hX z hz q hq := T.gauge_inv X hX z hz q (hs X hq)
  bound X hX z hz q hq := T.bound X hX z hz q (hs X hq)
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h r B hB hBn U hU (fun X hXd => hs X (hX X hXd)) fun X hXd => hs X (hrX X hXd)⟩
  grid_covariant t ht X hX hsm z hz q U hq htq := T.grid_covariant t ht X hX hsm z hz q U (ho X hq) (ho _ htq)
  perm_covariant P hP X hX z hz q U hq h1 h2 hPq := T.perm_covariant P hP X hX z hz q U (ho X hq) h1 h2 (ho _ hPq)
  interior_local X hX z hz q hq q' hq' h1 h2 := T.interior_local X hX z hz q (hs X hq) q' (hs X hq') h1 h2

/-- The same terms with a larger constant. -/
def _root_.CoreLean.RetainedSmallField.OldFamily.weaken (T : OldFamily Q j α₀ α₁ E₀ κ) (h : E₀ ≤ E₁) : OldFamily Q j α₀ α₁ E₁ κ :=
  { T with bound := fun X hX z hz q hq => (T.bound X hX z hz q hq).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) }

omit [NeZero N] in
theorem regularSumAt_add (hj : j ≤ S.k) (E E' : TermFamily (N := N) S) (U : Config N (SequenceAverages.N0 S)) (z : Tor (ellT S.L S.mT)) :
    regularSumAt hG j (fun X q z => E X q z + E' X q z) U z = regularSumAt hG j E U z + regularSumAt hG j E' U z :=
  finsum_mem_add_distrib (s := {X | IsLocDomain S j X ∧ z ∈ X}) ((locDomains_finite S hj).subset fun _ hX => hX.1)

/-- **The sum `𝐄 + 𝐄'`** of two families on the same class of pairs. -/
def _root_.CoreLean.RetainedSmallField.OldFamily.add (T : OldFamily Q j α₀ α₁ E₀ κ) (T' : OldFamily Q j α₀ α₁ E₁ κ) (hd : T'.dom = T.dom) :
    OldFamily Q j α₀ α₁ (E₀ + E₁) κ where
  dom := T.dom
  E X q z := T.E X q z + T'.E X q z
  holo X hX z hz _ c r f hf U hm := (T.holo X hX z hz c r f hf U hm).add (T'.holo X hX z hz c r f hf U fun w hw => by rw [hd]; exact hm w hw)
  gauge_inv X hX z hz q hq h1 h2 w hw := congrArg₂ (· + ·) (T.gauge_inv X hX z hz q hq h1 h2 w hw)
    (T'.gauge_inv X hX z hz q (by rw [hd]; exact hq) h1 h2 w hw)
  bound X hX z hz q hq := (norm_add_le _ _).trans ((add_le_add (T.bound X hX z hz q hq)
    (T'.bound X hX z hz q (by rw [hd]; exact hq))).trans (le_of_eq (add_mul _ _ _).symm))
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    obtain ⟨ε', hε', h'⟩ := T'.sum_covariant hj
    refine ⟨min ε ε', lt_min hε hε', fun r B hB hBn U hU hX hrX => ?_⟩
    have e : ∀ V : Config N (SequenceAverages.N0 S), ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j),
        regularSumAt hG j (fun X q z => T.E X q z + T'.E X q z) V z =
          ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j T.E V z +
            ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j T'.E V z := fun V =>
      (finsum_congr fun z => finsum_congr fun _ => regularSumAt_add hj _ _ _ _).trans (finsum_mem_add_distrib (s := S.TL j) (S.finite_TL hj))
    rw [e, e, h r B hB (fun c => (hBn c).trans (min_le_left _ _)) U hU hX hrX,
      h' r B hB (fun c => (hBn c).trans (min_le_right _ _)) U hU (fun X hXd => by rw [hd]; exact hX X hXd) fun X hXd => by rw [hd]; exact hrX X hXd]
  grid_covariant t ht X hX hsm z hz q U hq htq := congrArg₂ (· + ·) (T.grid_covariant t ht X hX hsm z hz q U hq htq)
    (T'.grid_covariant t ht X hX hsm z hz q U (by rw [hd]; exact hq) (by rw [hd]; exact htq))
  perm_covariant P hP X hX z hz q U hq h1 h2 hPq := congrArg₂ (· + ·) (T.perm_covariant P hP X hX z hz q U hq h1 h2 hPq)
    (T'.perm_covariant P hP X hX z hz q U (by rw [hd]; exact hq) h1 h2 (by rw [hd]; exact hPq))
  interior_local X hX z hz q hq q' hq' h1 h2 := congrArg₂ (· + ·) (T.interior_local X hX z hz q hq q' hq' h1 h2)
    (T'.interior_local X hX z hz q (by rw [hd]; exact hq) q' (by rw [hd]; exact hq') h1 h2)

/-- The bound of `def:reference-coefficient` is linear in the constant of the family. -/
lemma refBound_linear (a₆ C₂₀ δ Ct Cs α₀ α₁ M x : ℝ) : ∃ K : ℝ, ∀ E, Cs * M ^ 6 * Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E M * x = E * K := by
  refine ⟨Cs * M ^ 6 * Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ 1 M * x, fun E => ?_⟩
  unfold Cover.polC9
  generalize (2 : ℝ) ^ (6 * 2 ^ 10) = y
  ring

/-- **A coefficient of a family is one of the same terms with a larger constant.** -/
theorem IsRefCoefficient.weaken {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {a₆ C₂₀ δ Ct Cs β ℓr : ℝ} {T : OldFamily Q j α₀ α₁ E₀ κ}
    (hE₀ : 0 < E₀) (h : Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) (hE : E₀ ≤ E₁) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c (T.weaken hE) β ℓr := by
  refine ⟨h.1, fun P hP => ?_⟩
  have h2 := h.2 P hP
  obtain ⟨K, hK⟩ := refBound_linear a₆ C₂₀ δ Ct Cs α₀ α₁ ((S.L : ℝ) ^ S.mM)
    (Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))))
  rw [hK] at h2 ⊢
  exact h2.trans (mul_le_mul_of_nonneg_right hE (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h2) hE₀))

/-- `𝗌` of a sum. -/
theorem polPhi_add {hj : j ≤ S.k} (c : ZoneChart S Q univ j hj) (E E' : TermFamily (N := N) S)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    polPhi S c (fun X q z => E X q z + E' X q z) B = polPhi S c E B + polPhi S c E' B := by
  unfold polPhi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => regularSumAt_add hj _ _ _ _

end Family

/-- **`β + β'` is a coefficient of `𝐄 + 𝐄'`**, for coefficients which are formed with any two charts (see the module documentation), in the setting of
`lem:minimal-sums`. -/
theorem isRefCoefficient_add (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c c' : ZoneChart S Q univ j hj) {α₀ α₁ E₀ E₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
    ∀ (T : OldFamily Q j α₀ α₁ E₀ κ) (T' : OldFamily Q j α₀ α₁ E₁ κ) (hd : T'.dom = T.dom) {b₆ C₂₀ δ Ct Cs β β' ℓr : ℝ},
      Cover.IsRefCoefficient b₆ C₂₀ δ Ct Cs S Q hj c T β ℓr → Cover.IsRefCoefficient b₆ C₂₀ δ Ct Cs S Q hj c' T' β' ℓr →
      Cover.IsRefCoefficient b₆ C₂₀ δ Ct Cs S Q hj c (T.add T' hd) (β + β') ℓr := by
  obtain ⟨a₆, κs, ha₆, -, H⟩ := minimal_sums_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨_, _, _, _, -, -, -, -, HP⟩ := prop_polarisation G hG hGc hconn R₀ P₀ hP₀ hsimple
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c c' α₀ α₁ E₀ E₁ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ T T' hd b₆ C₂₀ δ Ct Cs β β' ℓr h h'
  obtain ⟨ϱ, -, hϱ, -, -, hF⟩ := H S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀a hα₁a
  obtain ⟨ϱ', -, hϱ', -, hmin', hF'⟩ := H S Q hSL hSame hϱb hM hβd hj1 hj c' hα₀ hα₁ hα₀a hα₁a
  obtain ⟨hAT, -⟩ := hF T
  obtain ⟨hAT', hS⟩ := hF T'
  obtain ⟨hAT'', hS'⟩ := hF' T'
  -- the polarisation of the second family does not depend on the chart
  have hchart : ∀ B ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (min ϱ ϱ'),
      polPhi S c' T'.E B - polPhi S c T'.E B = 0 := by
    refine real_points_lieC G hGc hG (W := ℂ) (F := fun Z => polPhi S c' T'.E Z - polPhi S c T'.E Z) isOpen_ball (convex_ball _ _)
      (V := {Z | Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (min ϱ ϱ') ∧ ∀ cb, (Z cb : Mat) ∈ G.lie})
      (fun Z hZ => hZ.1) (fun Z hZ => hZ.2) ?_ ⟨0, mem_ball_self (lt_min hϱ hϱ'), fun _ => G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨min ϱ ϱ' - ‖Z₀‖, by linarith only [h0], fun Z hZr hZn => ⟨?_, hZr⟩⟩
      rw [mem_ball_zero_iff]
      have := norm_le_insert' Z Z₀
      linarith only [this, hZn]
    · intro Z hZ
      rw [mem_ball_zero_iff] at hZ
      exact ((hAT'' Z (hZ.trans_le (min_le_right _ _))).differentiableAt.sub
        (hAT' Z (hZ.trans_le (min_le_left _ _))).differentiableAt).differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      rw [mem_ball_zero_iff] at hZ
      have hm := hmin' Z hZr (hZ.trans_le (min_le_right _ _))
      exact sub_eq_zero.2 (((hS' Z hZr (hZ.trans_le (min_le_right _ _)) _ hm).2).symm.trans (hS Z hZr (hZ.trans_le (min_le_left _ _)) _ hm).2)
  have hform' : ∀ B₁ B₂, polForm S c' T'.E B₁ B₂ = polForm S c T'.E B₁ B₂ := fun B₁ B₂ => by
    have h1 : polPhi S c' T'.E =ᶠ[𝓝 0] polPhi S c T'.E := by
      filter_upwards [ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (lt_min hϱ hϱ')] with B hB
      exact sub_eq_zero.1 (hchart B hB)
    unfold polForm
    rw [(h1.iteratedFDeriv ℂ 2).eq_of_nhds]
  -- the polarisation of the sum
  have hform : ∀ B₁ B₂, polForm S c (T.add T' hd).E B₁ B₂ = polForm S c T.E B₁ B₂ + polForm S c T'.E B₁ B₂ := fun B₁ B₂ => by
    have h0 : ‖(0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ < ϱ := by rw [norm_zero]; exact hϱ
    have h1 : polPhi S c (T.add T' hd).E = polPhi S c T.E + polPhi S c T'.E := funext fun B => polPhi_add c T.E T'.E B
    unfold polForm
    rw [h1, iteratedFDeriv_add_apply (hAT 0 h0).contDiffAt (hAT' 0 h0).contDiffAt]
    rfl
  obtain ⟨P₁, hP₁, -⟩ := HP S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hE₀ hκ T
  refine ⟨h.1, fun P hP => ?_⟩
  have k1 := h.2 P₁ hP₁
  have k2 := h'.2 (fun b b' => P b b' - P₁ b b') fun B₁ B₂ => by
    have e1 := (hform B₁ B₂).symm.trans (hP B₁ B₂)
    rw [hP₁, ← eq_sub_iff_add_eq'] at e1
    rw [hform', e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b' _ => (sub_mul _ _ _).symm
  have k3 : Cover.polBeta S Q hj (fun b b' => P b b' - P₁ b b') = Cover.polBeta S Q hj P - Cover.polBeta S Q hj P₁ := by
    unfold Cover.polBeta polK
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => sub_mul _ _ _
  obtain ⟨K, hK⟩ := refBound_linear b₆ C₂₀ δ Ct Cs α₀ α₁ ((S.L : ℝ) ^ S.mM)
    (Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (ℓr / (4 * sp S.L S.k j))))
  rw [hK] at k1 k2 ⊢
  rw [k3] at k2
  have e : ((β + β' : ℝ) : ℂ) - Cover.polBeta S Q hj P =
      ((β : ℂ) - Cover.polBeta S Q hj P₁) + ((β' : ℂ) - (Cover.polBeta S Q hj P - Cover.polBeta S Q hj P₁)) := by
    rw [Complex.ofReal_add]; ring
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ E₀ E₁ : ℝ}

/-- **The couplings with the terms on smaller classes of pairs.** -/
def StepCouplings.onDom (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝔡 : ∀ j, TermDomain 𝒢.Q j α₀ α₁) (hs : ∀ j X, (𝔡 j).set X ⊆ (𝒞.T j).dom.set X)
    (ho : ∀ j X, (𝔡 j).over X ⊆ (𝒞.T j).dom.over X) : StepCouplings ρ 𝒢 α₀ α₁ E₀ :=
  { 𝒞 with
    T := fun j => (𝒞.T j).onDom (𝔡 j) (hs j) (ho j)
    ref := 𝒞.ref }

/-- The couplings with a larger constant. -/
def StepCouplings.weaken (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 < E₀) (hE : E₀ ≤ E₁) : StepCouplings ρ 𝒢 α₀ α₁ E₁ :=
  { 𝒞 with
    T := fun j => (𝒞.T j).weaken hE
    ref := fun j h1 hn hj => (𝒞.ref j h1 hn hj).imp fun _ h => IsRefCoefficient.weaken hE₀ h hE }

/-- **The couplings with the families `𝐄^{(j)} + 𝐄'^{(j)}` and the numbers `β_j + β'_j`**, with the coupling `g` of the first; the condition on the numbers
holds by `isRefCoefficient_add`. -/
def StepCouplings.add (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₁) (hd : ∀ j, (𝒞'.T j).dom = (𝒞.T j).dom)
    (href : ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ c : ZoneChart 𝒢.S 𝒢.Q univ j hj, Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj c
      ((𝒞.T j).add (𝒞'.T j) (hd j)) ((𝒞.β j + 𝒞'.β j) / N) 𝒞.ℓr) : StepCouplings ρ 𝒢 α₀ α₁ (E₀ + E₁) where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T j := (𝒞.T j).add (𝒞'.T j) (hd j)
  β j := 𝒞.β j + 𝒞'.β j
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref := href

end RetainedUnit
end CoreLean

end
