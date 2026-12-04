import CoreLean.PropagatorsCorComplete
import CoreLean.PropagatorsCorArith
import CoreLean.RetainedWalkSmall

/-! The parameter choices of the corollary on general sequences of domains. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds WalkBridge PartitionUnity
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Config[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The least power of `L` which reaches a real threshold, expressed
by its exponent. -/
def IsLeastPropagatorExponent (L : ℕ) (threshold : ℝ) (m : ℕ) : Prop :=
  IsLeast {n : ℕ | threshold ≤ (L : ℝ) ^ n} m

/-- The three prescriptions for the least powers in the corollary. -/
structure RetainedPropagatorCorollarySizes (L : ℕ) where
  m_sf : ℕ
  R_sf : ℕ
  m_sf_two : 2 ≤ m_sf
  R_sf_ge : 21 * L ≤ R_sf
  M₀star : ℝ
  ρ₀star : ℝ
  Mstar : ℝ
  M₀star_ge : (L : ℝ) ^ m_sf ≤ M₀star
  ρ₀star_ge : R_sf * (L : ℝ) ^ m_sf ≤ ρ₀star
  m₀ : ℕ
  r₀ : ℕ
  m₁ : ℕ
  m₀_least : IsLeastPropagatorExponent L M₀star m₀
  r₀_least : IsLeast {r : ℕ | ρ₀star ≤ (L : ℝ) ^ r * (L : ℝ) ^ m₀} r₀
  m₁_least : IsLeastPropagatorExponent L (max Mstar ((L : ℝ) * (L : ℝ) ^ r₀ * (L : ℝ) ^ m₀)) m₁

/-- The corollary uses the small-field constants and the coefficients
of the walk sums at the same rate. -/
structure RetainedPropagatorCorollaryParameters (L : ℕ) where
  size : RetainedPropagatorCorollarySizes L
  a_sf : ℝ
  δ_sf : ℝ
  a_sf_pos : 0 < a_sf
  δ_sf_pos : 0 < δ_sf
  C_w : ℝ
  C_w_pos : 0 < C_w
  Mstar_ge : 2 * ((5 : ℝ)^4 + 3^4 + (2 * L + 3)^4) * C_w ≤ size.Mstar
  B_sf : ℝ
  B_sf_pos : 0 < B_sf
  B_sf_holder : ℝ → ℝ
  B_sf_mixed : ℝ → ℝ → ℝ
  B_G : ℝ
  B_G_holder : ℝ → ℝ
  B_G_mixed : ℝ → ℝ → ℝ
  B_domain : ℝ
  B_G_ge : B_sf ≤ B_G
  B_G_holder_ge : ∀ β, 0 ≤ β → β < 1 → B_sf_holder β ≤ B_G_holder β
  B_G_mixed_ge : ∀ ε β, 0 < ε → ε ≤ 1 → 0 ≤ β → β < 1 → B_sf_mixed ε β ≤ B_G_mixed ε β

namespace RetainedPropagatorCorollaryParameters

variable {L : ℕ} (P : RetainedPropagatorCorollaryParameters L)

/-- The admissible wide-field threshold `a_w` of the walks. -/
def cutoff (N : ℕ) (c₄ : ℝ) : ℝ :=
  retainedWalkThreshold L (min (1 / (32 * L)) (P.a_sf / (18 * (L : ℝ) ^ 2))) c₄ N

/-- The common decay rate used to apply both alternatives. -/
def rate : ℝ := P.δ_sf / 2 ^ (15 : ℕ)

/-- The larger of the pointwise walk and projection kernel constants. -/
def coefficient (N : ℕ) : ℝ :=
  let cSum := 2 ^ (85 : ℕ) * (L : ℝ)^8 * Real.exp (2 * P.δ_sf) * P.δ_sf⁻¹ ^ 4
  max P.B_G (16 * (N : ℝ) * (L : ℝ)^10 * cSum^2 * P.B_domain^2 * (96 * P.B_sf))

end RetainedPropagatorCorollaryParameters

/-- The corollary uses the least admissible powers and common witnesses
for both retained alternatives. It also records the walk series at the
chosen local size and separation. -/
def RetainedPropagatorCorollary {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (c₄ : ℝ) : Prop :=
  ∃ P : RetainedPropagatorCorollaryParameters L,
    10 ≤ L ^ P.size.m₁ ∧ P.size.m_sf ≤ P.size.m₁ ∧
    0 < P.cutoff N c₄ ∧ P.cutoff N c₄ ≤ min (1 / (32 * (L : ℝ))) (c₄ / (30 * √N * (L : ℝ)^5)) ∧
    0 < P.rate ∧ P.rate ≤ P.δ_sf ∧
    ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
      0 ≤ P.B_sf_holder β ∧ 0 ≤ P.B_sf_mixed ε 0 ∧ 0 ≤ P.B_sf_mixed ε β ∧
      (∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R → P.size.m_sf ≤ S.mM →
        ∀ (ΩD : Set (Tor (ellT S.L S.mT))), WideDom S (S.ef ⁻¹' ΩD) →
        ∀ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
        ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ P.a_sf →
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
          let U : Config[S] := (RelativeAverage.oneC (N := N)).gauge u
          RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α →
          RetainedPropagatorConclusion hG ΩD U A P.δ_sf β ε
            P.B_sf (P.B_sf_holder β) (P.B_sf_mixed ε 0) (P.B_sf_mixed ε β)) ∧
      ∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config[S]) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Forms[S]),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ P.cutoff N c₄ →
        ((P.size.m₁ ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
          (P.size.m_sf ≤ S.mM ∧ ∃ u : Fine[S] → Matˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedPropagatorConclusion hG ΩD U A P.rate β ε (P.coefficient N)
          (P.B_G_holder β) (P.B_G_mixed ε 0) (P.B_G_mixed ε β) ∧
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
          ∀ hD : GridDirichlet S hM hR ΩD,
          10 * S.L ^ S.mM < S.L ^ S.mT → P.size.m₁ ≤ S.mM →
          ∃ (hme : P.size.m₀ + 1 ≤ P.size.r₀ + P.size.m₀)
            (heM : P.size.r₀ + P.size.m₀ + 1 ≤ S.mM),
            RetainedWalkSeriesClaims L S hG hM hR hme heM hD
              (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) P.δ_sf P.B_sf P.C_w)

/-- When the lower thresholds are powers, the least powers retain the
chosen exponents, including the least separation for the chosen local size. -/
def retainedPropagatorCorollarySizesAtPowers (L m_sf m₀ e m_w : ℕ)
    (hL : 3 ≤ L) (hm_sf : 2 ≤ m_sf) (hm₀ : m_sf ≤ m₀) (he : m₀ + 4 ≤ e) :
    RetainedPropagatorCorollarySizes L := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have he₀ : e - m₀ + m₀ = e := Nat.sub_add_cancel (by omega)
  have hpow : (L : ℝ) * (L : ℝ) ^ (e - m₀) * (L : ℝ) ^ m₀ = (L : ℝ) ^ (e + 1) := by
    rw [mul_assoc, ← pow_add, he₀, pow_succ']
  refine ⟨m_sf, 21 * L, hm_sf, le_rfl, (L : ℝ)^m₀, (L : ℝ)^e, (L : ℝ)^m_w,
    pow_le_pow_right₀ hL'.le hm₀, ?_, m₀, e - m₀, max m_w (e + 1), ?_, ?_, ?_⟩
  · have h21 : 21 ≤ L^3 :=
      (by norm_num : 21 ≤ (3 : ℕ)^3).trans (Nat.pow_le_pow_left hL _)
    have hR : (21 * L : ℕ) * L ^ m_sf ≤ L ^ e := calc
      _ ≤ L^4 * L^m_sf := Nat.mul_le_mul_right _ (by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ h21)
      _ = L^(4 + m_sf) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hR
  · refine ⟨?_, fun _ hn => (pow_le_pow_iff_right₀ hL').mp hn⟩
    show (L : ℝ)^m₀ ≤ (L : ℝ)^m₀
    exact le_rfl
  · refine ⟨?_, ?_⟩
    · show (L : ℝ)^e ≤ (L : ℝ)^(e - m₀) * (L : ℝ)^m₀
      rw [← pow_add, he₀]
    · intro n hn
      have hn' : (L : ℝ)^e ≤ (L : ℝ)^n * (L : ℝ)^m₀ := hn
      rw [← pow_add] at hn'
      have := (pow_le_pow_iff_right₀ hL').mp hn'
      omega
  · refine ⟨?_, ?_⟩
    · show max ((L : ℝ)^m_w) ((L : ℝ) * (L : ℝ)^(e - m₀) * (L : ℝ)^m₀) ≤
        (L : ℝ)^(max m_w (e+1))
      rw [hpow]
      exact max_le (pow_le_pow_right₀ hL'.le (le_max_left _ _))
        (pow_le_pow_right₀ hL'.le (le_max_right _ _))
    · intro n hn
      have hn' : max ((L : ℝ)^m_w) ((L : ℝ) * (L : ℝ)^(e - m₀) * (L : ℝ)^m₀) ≤
          (L : ℝ)^n := hn
      rw [hpow, max_le_iff] at hn'
      exact max_le ((pow_le_pow_iff_right₀ hL').mp hn'.1) ((pow_le_pow_iff_right₀ hL').mp hn'.2)

/-- The prescribed cutoff is positive and satisfies the three
smallness restrictions used by the two retained alternatives. -/
theorem retained_propagator_corollary_cutoff_bounds
    {L : ℕ} (hL : 1 ≤ L) (P : RetainedPropagatorCorollaryParameters L)
    {c₄ : ℝ} (hc₄ : 0 < c₄) :
    0 < P.cutoff N c₄ ∧
    P.cutoff N c₄ ≤ min (1 / (32 * (L : ℝ))) (c₄ / (30 * √N * (L : ℝ)^5)) ∧
    P.cutoff N c₄ ≤ P.a_sf := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hLp : (0 : ℝ) < L := zero_lt_one.trans_le hL'
  have ha := P.a_sf_pos
  obtain ⟨h1, h2, h3⟩ := PropagatorsCorArith.aw_bounds hL' hc₄.le hN P.a_sf_pos.le
  have hpos : 0 < P.cutoff N c₄ := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    exact div_pos (lt_min (lt_min (by positivity) (by positivity)) (by positivity)) (by positivity)
  exact ⟨hpos, le_min h1 h2, h3⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 7200 in
/-- The corollary at any reference sequence with the required lattice ratio.
All choices work uniformly for every sequence with that ratio. -/
theorem retained_propagator_corollary_at_reference (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {c₄ : ℝ} (hc₄ : 0 < c₄) :
    RetainedPropagatorCorollary hG R.L c₄ := by
  classical
  obtain ⟨mG, hmG, aG, rG, CG, haG, hrG, hCG, gData⟩ :=
    retained_propagators_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mL, eL, mW, _, hmW, aW, δ, B₀, Bsf, B, Cw, BG₀, haW, _, hδ, hδbase, hBase, hBsf,
    hB, hCw, hB₀sf, hB₀s, hBG₀, hB₀v, hBFormula, wData⟩ :=
    retained_propagator_wide_bounds_at_local_exponents R G hGc hG hconn
      (Cn := 1) (B_base := CG) le_rfl haG hrG
  obtain ⟨mA, aA, haA, _, hAnalytic⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn R.L R.three_le_L haG
  obtain ⟨mP, aP, haP, hPositive⟩ :=
    BlockFormDirichlet.retained_propagators_positive_of_wide_gauge G hGc hG hconn R.L R.three_le_L
  obtain ⟨aC, haC, hCovariant⟩ :=
    retained_propagators_covariant_of_wide_regular G hGc hG hconn R.L R.three_le_L
  obtain ⟨mS, _, hSize⟩ :=
    common_walk_size_of_rate R.L R.three_le_L (Cw := Cw) (Mbase := 0) hδ
  let m₀ := max mG mL
  let e := max eL (m₀ + 4)
  let mStar := max mS (max mW (max mA mP))
  let size := retainedPropagatorCorollarySizesAtPowers R.L mG m₀ e mStar
    R.three_le_L hmG (le_max_left _ _) (le_max_right _ _)
  let aSf := min aG (min aW (min aA (min aP aC)))
  have haSf : 0 < aSf := lt_min haG (lt_min haW (lt_min haA (lt_min haP haC)))
  let Beta := {β : ℝ // 0 ≤ β ∧ β < 1}
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  let bZero : Beta := ⟨0, by norm_num⟩
  have gβData (b : Beta) := gData b b.2.1 b.2.2
  have wβData (b : Beta) := wData b b.2.1 b.2.2
  choose BGβ hBGβ gε using gβData
  choose BWβ BW₁ BWG hBW₁ hBWβ hBWG wε using wβData
  have gεData (b : Beta) (s : Eps) := gε b s s.2.1 s.2.2
  have wεData (b : Beta) (s : Eps) := wε b s s.2.1 s.2.2
  choose BGp BGm hBGp hBGm gAlt using gεData
  choose BWp BWm BWC BW₂ BWGp BWGm hBWC hBW₂ hBWp hBWGp hBWm hBWGm wAlt using wεData
  let Bsβ (β : ℝ) := if h : 0 ≤ β ∧ β < 1 then BGβ ⟨β, h⟩ else 0
  let Bwβ (β : ℝ) := if h : 0 ≤ β ∧ β < 1 then BWβ ⟨β, h⟩ else 0
  let Bsm (ε β : ℝ) :=
    if h : (0 < ε ∧ ε ≤ 1) ∧ (0 ≤ β ∧ β < 1) then
      max (BGp bZero ⟨ε, h.1⟩) (BGm ⟨β, h.2⟩ ⟨ε, h.1⟩)
    else 0
  let Bwm (ε β : ℝ) :=
    if h : (0 < ε ∧ ε ≤ 1) ∧ (0 ≤ β ∧ β < 1) then
      max (BWp bZero ⟨ε, h.1⟩) (BWm ⟨β, h.2⟩ ⟨ε, h.1⟩)
    else 0
  let P : RetainedPropagatorCorollaryParameters R.L := {
    size := size
    a_sf := aSf
    δ_sf := δ
    a_sf_pos := haSf
    δ_sf_pos := hδ
    C_w := Cw
    C_w_pos := hCw
    Mstar_ge := (hSize mStar (le_max_left _ _)).2.1
    B_sf := Bsf
    B_sf_pos := hBsf
    B_sf_holder := Bsβ
    B_sf_mixed := Bsm
    B_G := max (16 * BG₀) (96 * Bsf)
    B_G_holder := fun β => max (Bsβ β) (Bwβ β)
    B_G_mixed := fun ε β => max (Bsm ε β) (Bwm ε β)
    B_domain := 96 * max Bsf B
    B_G_ge := (show Bsf ≤ 96 * Bsf by linarith only [hBsf]).trans (le_max_right _ _)
    B_G_holder_ge := fun _ _ _ => le_max_left _ _
    B_G_mixed_ge := fun _ _ _ _ _ _ => le_max_left _ _ }
  have hB₀ : P.coefficient N = B₀ := hBFormula.symm
  have hnB₀ : 0 ≤ P.coefficient N := hB₀.symm ▸ (by linarith only [hBsf, hB₀sf])
  obtain ⟨haw, hawLimit, hawSf⟩ :=
    retained_propagator_corollary_cutoff_bounds (N := N) (by have := R.three_le_L; omega) P hc₄
  have hr : 0 < P.rate := div_pos hδ (by norm_num)
  have hrδ : P.rate ≤ P.δ_sf := by
    change δ / 2 ^ (15 : ℕ) ≤ δ
    linarith only [hδ]
  have hLarge₁ : 3 ≤ P.size.m₁ := hmW.trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hm₁ : 10 ≤ R.L ^ P.size.m₁ :=
    (show 10 ≤ 3^3 by norm_num).trans
      ((Nat.pow_le_pow_left R.three_le_L 3).trans (Nat.pow_le_pow_right R.Lpos hLarge₁))
  refine ⟨P, hm₁, ?_, haw, hawLimit, hr, hrδ, ?_⟩
  · change mG ≤ max mStar (e + 1)
    have hG : mG ≤ m₀ := le_max_left _ _
    have he : m₀ + 4 ≤ e := le_max_right _ _
    exact (show mG ≤ e + 1 by omega).trans (le_max_right _ _)
  intro β ε hβ₀ hβ₁ hε₀ hε₁
  let b : Beta := ⟨β, hβ₀, hβ₁⟩
  let s : Eps := ⟨ε, hε₀, hε₁⟩
  have hgβ (b : Beta) : Bsβ b = BGβ b := by
    obtain ⟨b, hb⟩ := b
    simp only [Bsβ, dite_eq_left hb]
  have hwβ (b : Beta) : Bwβ b = BWβ b := by
    obtain ⟨b, hb⟩ := b
    simp only [Bwβ, dite_eq_left hb]
  have hgm (b : Beta) (s : Eps) : Bsm s b = max (BGp bZero s) (BGm b s) := by
    obtain ⟨b, hb⟩ := b
    obtain ⟨s, hs⟩ := s
    simp only [Bsm, dite_eq_left (And.intro hs hb)]
  have hwm (b : Beta) (s : Eps) : Bwm s b = max (BWp bZero s) (BWm b s) := by
    obtain ⟨b, hb⟩ := b
    obtain ⟨s, hs⟩ := s
    simp only [Bwm, dite_eq_left (And.intro hs hb)]
  have hsfβ : 0 ≤ P.B_sf_holder β := by
    change 0 ≤ Bsβ b
    rw [hgβ]
    exact hBGβ b
  have hsfm (b : Beta) : 0 ≤ Bsm s b := by
    rw [hgm]
    exact (hBGm b s).trans (le_max_right _ _)
  have hSfPoint : BGp bZero s ≤ Bsm s bZero := by rw [hgm]; exact le_max_left _ _
  have hSfMixed : BGm b s ≤ Bsm s b := by rw [hgm]; exact le_max_right _ _
  have hSfGeneration (S : SeqDom) (hSL : S.L = R.L) (hRm : P.size.R_sf ≤ S.R)
      (hM : P.size.m_sf ≤ S.mM) (ΩD : Set (Tor (ellT S.L S.mT)))
      (hWide : WideDom S (S.ef ⁻¹' ΩD)) (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
      (A : Forms[S]) (α : ℝ) (hα : 0 ≤ α) (hSmall : α ≤ P.a_sf)
      (hAc : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC)
      (hA : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) (RelativeAverage.oneC.gauge u) A α) :
      RetainedPropagatorConclusion hG ΩD (RelativeAverage.oneC.gauge u) A P.δ_sf β ε
        P.B_sf (P.B_sf_holder β) (P.B_sf_mixed ε 0) (P.B_sf_mixed ε β) := by
    have hSmallG := hSmall.trans (min_le_left aG _)
    have hmain := gAlt b s S hSL hM hRm ΩD hWide u hu A α hα hSmallG hAc hA
    have hzero := gAlt bZero s S hSL hM hRm ΩD hWide u hu A α hα hSmallG hAc hA
    exact (replace_pointwise_mixed_constant hmain hzero).weaken hδbase hBase (hgβ b).symm.le
      hSfPoint hSfMixed hBsf.le hsfβ (hsfm bZero) (hsfm b)
  refine ⟨hsfβ, hsfm bZero, hsfm b, hSfGeneration, ?_⟩
  intro S hSL hR ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall hAlt
  have hR₂₁ : 21 * S.L ≤ S.R := by
    change 21 * R.L ≤ S.R at hR
    rwa [hSL]
  have hSmall' : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aSf := hSmall.trans hawSf
  obtain ⟨_, haWS, haAS, haPS, haCS⟩ :
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aG ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aW ∧
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aA ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aP ∧
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aC := by
    simpa only [aSf, le_min_iff] using hSmall'
  have hExp : size.r₀ + size.m₀ = e := Nat.sub_add_cancel
    (show m₀ ≤ e from (show m₀ ≤ m₀ + 4 by omega).trans (le_max_right _ _))
  have hme : m₀ + 1 ≤ e := (by omega : m₀ + 1 ≤ m₀ + 4).trans (le_max_right _ _)
  have hStar (hSize : size.m₁ ≤ S.mM) : mW ≤ S.mM ∧ mA ≤ S.mM ∧ mP ≤ S.mM ∧ e + 1 ≤ S.mM := by
    have heS := (le_max_right mStar (e + 1)).trans hSize
    have hmS := (le_max_left mStar (e + 1)).trans hSize
    have hm := (le_max_right mS (max mW (max mA mP))).trans hmS
    exact ⟨(le_max_left _ _).trans hm,
      (le_max_left _ _).trans ((le_max_right _ _).trans hm),
      (le_max_right _ _).trans ((le_max_right _ _).trans hm), heS⟩
  have hWideAt (b : Beta) (hSize : size.m₁ ≤ S.mM) (hTor : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM : 12 ≤ S.L ^ S.mM) (hR₁₂ : 12 * S.L ≤ S.R) (hD : GridDirichlet S hM hR₁₂ ΩD) :
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
      let heM := (hStar hSize).2.2.2
      (RetainedPropagatorInvertible hG ΩD V ∧ PhysicalPropagatorBounds hG ΩD U V P.rate b ε
        B₀ (BWβ b) (BWp b s) (BWm b s)) ∧
      RetainedWalkSeriesClaims S.L S hG hM hR₁₂ hme heM hD V δ Bsf Cw := by
    intro V heM
    obtain ⟨hProj, hVecP, hVecL, hVecH, hV, hTransport, hSeries, hPlain, hL2, hHolder, hMix⟩ :=
      wAlt b s S hSL (hStar hSize).1 hR₂₁ hTor hM hR₁₂ hme heM (le_max_right _ _) le_rfl
        hD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA haWS
    have hBβ₀ : 0 ≤ BWβ b := (mul_nonneg (by norm_num) (hBW₁ b)).trans (hBWβ b)
    have hM₃ := hmW.trans (hStar hSize).1
    have hRate : P.rate ≤ δ / 2 := by
      change δ / 2 ^ (15 : ℕ) ≤ δ / 2
      linarith only [hδ]
    exact ⟨⟨hSeries.units,
      scalar_physical_propagator_estimates hG U V hM hR₁₂ hme heM hM₃ hD hRate hε₁ hCw.le
        hBsf.le hB (hBW₁ b) (hBW₂ b s) (hBWC b s) hB₀sf hB₀s (hBWβ b)
        (hBWp b s) (hBWm b s) hSeries hPlain hL2 hHolder hMix hV
        (fun y hy x _ => hTransport y hy x),
      hProj, vector_physical_propagator_estimates hG U V hBG₀ hB₀v (hBWG b) hBβ₀
        (hBWGp b s) (hBWGm b s) hVecP hVecL hVecH⟩, hSeries⟩
  constructor
  · rcases hAlt with ⟨hSize, hTor, hGrid⟩ | ⟨hSize, u, hu, rfl⟩
    · obtain ⟨_, hmAS, hmPS, heM⟩ := hStar hSize
      obtain ⟨_, _, _, _, hM, hR₁₂, _, hn, _⟩ :=
        retained_walk_product_geometry S m₀ eL e le_rfl heM hR₂₁ hTor
      have hPos := (hPositive S hSL hmPS hR₂₁ hTor ΩD hGrid hWide U hU α₀ hα₀ hReg
        ((le_add_of_nonneg_right hα₁).trans haPS)).2.2.2
      have hAn := hAnalytic S hSL hmAS hR₂₁ hTor ΩD hGrid hWide U α₀ hα₀ hU hReg A hAc
        α₁ hα₁ hA haAS
      have hCov := hCovariant S hSL hR₂₁ hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA haCS
      have getConc (b : Beta) :=
        let h := (hWideAt b hSize hTor hM hR₁₂ (hGrid hM hR₁₂)).1
        (⟨h.1, hPos, hAn, hCov, h.2⟩ :
          RetainedPropagatorConclusion hG ΩD U A P.rate b ε B₀ (BWβ b) (BWp b s) (BWm b s))
      have hWβ : BWβ b ≤ P.B_G_holder β := ((hwβ b).symm.le).trans (le_max_right _ _)
      have hWp : BWp bZero s ≤ P.B_G_mixed ε 0 := by
        change BWp bZero s ≤ max (Bsm s bZero) (Bwm s bZero)
        rw [hwm]
        exact (le_max_left _ _).trans (le_max_right _ _)
      have hWm : BWm b s ≤ P.B_G_mixed ε β := by
        change BWm b s ≤ max (Bsm s b) (Bwm s b)
        rw [hwm]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (replace_pointwise_mixed_constant (getConc b) (getConc bZero)).weaken le_rfl hB₀.symm.le
        hWβ hWp hWm hnB₀ (hsfβ.trans (le_max_left _ _))
        ((hsfm bZero).trans (le_max_left _ _)) ((hsfm b).trans (le_max_left _ _))
    · have hSmallα : α₁ ≤ P.a_sf := (le_add_of_nonneg_left (by positivity)).trans hSmall'
      exact (hSfGeneration S hSL hR hSize ΩD hWide u hu A α₁ hα₁ hSmallα hAc hA).weaken
        hrδ (P.B_G_ge.trans (le_max_left _ _)) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
        hnB₀ (hsfβ.trans (le_max_left _ _)) ((hsfm bZero).trans (le_max_left _ _))
        ((hsfm b).trans (le_max_left _ _))
  · intro hM hR₁₂ hD hTor hSize
    have h := (hWideAt b hSize hTor hM hR₁₂ hD).2
    have hAtRatio (L' : ℕ) (hL' : S.L = L') :
        RetainedWalkSeriesClaims L' S hG hM hR₁₂ hme (hStar hSize).2.2.2 hD
          (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) δ Bsf Cw := by
      subst L'
      exact h
    have hAt (e' : ℕ) (he' : e' = e) :
        ∃ (hme' : m₀ + 1 ≤ e') (heM' : e' + 1 ≤ S.mM),
          RetainedWalkSeriesClaims R.L S hG hM hR₁₂ hme' heM' hD
            (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) δ Bsf Cw := by
      subst e'
      exact ⟨hme, (hStar hSize).2.2.2, hAtRatio _ hSL⟩
    exact hAt _ hExp

/-- The propagator corollary with the least powers, exact regularity
threshold, and the common small-field and wide-field constants. -/
theorem retained_propagator_corollary (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {c₄ : ℝ} (hc₄ : 0 < c₄) : RetainedPropagatorCorollary hG L c₄ := by
  classical
  by_cases hExists : ∃ R : SeqDom, R.L = L
  · obtain ⟨R, rfl⟩ := hExists
    exact retained_propagator_corollary_at_reference R G hGc hG hconn hc₄
  · obtain ⟨mStar, hmStar, hSize⟩ :=
      common_walk_size_of_rate L hL (Cw := 1) (Mbase := 0) (δ := 1) one_pos
    let P : RetainedPropagatorCorollaryParameters L := {
      size := retainedPropagatorCorollarySizesAtPowers L 2 2 6 mStar hL le_rfl le_rfl le_rfl
      a_sf := 1
      δ_sf := 1
      a_sf_pos := one_pos
      δ_sf_pos := one_pos
      C_w := 1
      C_w_pos := one_pos
      Mstar_ge := (hSize mStar le_rfl).2.1
      B_sf := 1
      B_sf_pos := one_pos
      B_sf_holder := fun _ => 0
      B_sf_mixed := fun _ _ => 0
      B_G := 1
      B_G_holder := fun _ => 0
      B_G_mixed := fun _ _ => 0
      B_domain := 1
      B_G_ge := le_rfl
      B_G_holder_ge := fun _ _ _ => le_rfl
      B_G_mixed_ge := fun _ _ _ _ _ _ => le_rfl }
    obtain ⟨hCut, hCutCap, _⟩ :=
      retained_propagator_corollary_cutoff_bounds (N := N) (by omega) P hc₄
    have hmP : 3 ≤ P.size.m₁ := hmStar.trans (le_max_left _ _)
    have hSize₁ : 10 ≤ L ^ P.size.m₁ := (show 10 ≤ 3^3 by norm_num).trans
      ((Nat.pow_le_pow_left hL 3).trans (Nat.pow_le_pow_right (by omega) hmP))
    refine ⟨P, hSize₁, (by decide : 2 ≤ 7).trans (le_max_right _ _), hCut, hCutCap,
      by change 0 < (1 : ℝ) / 2 ^ (15 : ℕ); norm_num,
      by change (1 : ℝ) / 2 ^ (15 : ℕ) ≤ 1; norm_num, ?_⟩
    intro β ε _ _ _ _
    refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_⟩
    · intro S hSL
      exact (hExists ⟨S, hSL⟩).elim
    · intro S hSL
      exact (hExists ⟨S, hSL⟩).elim

end

end CoreLean.WalkLocal
