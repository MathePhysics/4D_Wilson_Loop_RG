import CoreLean.RetainedLandauGaugeData
import CoreLean.PairQuadraticProbeLevels
import CoreLean.WalkDirichletTransport
import CoreLean.PairDirichletLevelData
import CoreLean.RetainedAverageWeightedTheorem

/-! The relative-average remainder used in the a priori Landau estimate. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
open RelativeAverage RegularAverages AxialStraightLattice BoxGeometry
open SFBounds WalkLocal WalkBridge SmallFieldBlocks BlockFormDirichlet BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Nlv[" S "," l "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S) l

set_option maxHeartbeats 2400000 in
-- Apply the order-three bound to the physical level recursions.
/-- The relative-average remainder is quadratic in the fine field
measured in units of the layer bond. -/
theorem relative_remainder_bound_of_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε C_R : ℝ, 0 < ε ∧ 0 ≤ C_R ∧ ∀ S : SeqDom, hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (c : LBond S),
      (∀ l, 4 * hS S + 4 ≤ Nlv[S,l]) →
      ∀ e : ℝ, 0 ≤ e → e ≤ ε → LayerAverageLevelData S U c e →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      ‖RemainderLink.Cseq S (fun _ => True) logUnit U c A‖ ≤ C_R * t ^ 2 := by
  obtain ⟨δ, C, C₂, hδ, hC, hC₂, hOrder⟩ := order_iii (N := N) h hh
  let ε := min δ (1 / (C + 1)) / 4
  have hε : 0 < ε := div_pos (lt_min hδ (by positivity)) (by norm_num)
  refine ⟨ε, 4 * C₂, hε, by positivity, ?_⟩
  intro S hSeq U c hn e he heε d A t ht htε hA
  subst h
  let j := c.scale
  let μ := c.val.2.2
  let base := layerChartBase S c
  let V l := AverageHolo.moveC (d.reference l) (d.relative l)
  let B := Bseq (hS S) S.mT S.k (fun _ => True) logUnit U (aC S • A)
  let D := layerLineFirst S U A
  let L := ((2 * hS S + 1 : ℕ) : ℝ)
  have hL : 3 ≤ L := by rw [show L = S.L from Lr_hS S]; exact_mod_cast S.three_le_L
  have hTwo : 2 * t < δ := by
    have heMin := min_le_left δ (1 / (C + 1))
    dsimp only [ε] at htε
    linarith
  have heδ : e ≤ δ := by
    have heMin := min_le_left δ (1 / (C + 1))
    dsimp only [ε] at heε
    linarith
  have hSmall : C * (e + 2 * t) ≤ 1 := by
    have hBound : e + 2 * t ≤ 1 / (C + 1) := by
      have heMin := min_le_right δ (1 / (C + 1))
      have hinv : 0 ≤ 1 / (C + 1) := by positivity
      dsimp only [ε] at heε htε
      linarith
    have hp := (le_div_iff₀ (show 0 < C + 1 by positivity)).1 hBound
    nlinarith only [hp, add_nonneg he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)]
  have hRec (k : ℕ) (hk : k < j) (ρ : Fin 4) (x : Fin 4 → ℤ)
      (hx : RB (hS S) j μ (k + 1) x ρ) :
      B (k + 1) ρ (img (hS S) (base (k + 1)) (k + 1) x) =
        relLog (V k) (B k) (img (hS S) (base k) k x) ρ (hS S) := by
    have hBase := LevelsBridge.base_up (hS S) S.mT S.k
      (c0Of S (initialFine_inLat S c)) j k hk (hk.trans_le c.property.1)
    have hup := LevelsBridge.up_img (hS S) S.mT S.k base k
      (hk.trans_le c.property.1) hBase x hx.1
    simp only [B, Bseq, hup]
    apply congrFun (relLog_fun_local (by have := hn k; omega) ?_)
    intro ν z hz hz'
    obtain ⟨v, hv, h₁, h₂, rfl⟩ :=
      box_site (hn k) (base k) hx.1 hx.2.1 hx.2.2 ⟨hz, hz'⟩
    exact d.agrees k hk ν v ⟨hv, h₁, h₂⟩
  have hInit (ν : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) j μ 0 x ν) :
      ‖B 0 ν (img (hS S) (base 0) 0 x)‖ ≤ t * (L ^ j)⁻¹ ∧
        D 0 ν (img (hS S) (base 0) 0 x) = B 0 ν (img (hS S) (base 0) 0 x) := by
    refine ⟨?_, by simp [D, B, layerLineFirst, Bseq]⟩
    let y := initialFine S c + fun σ => (x σ : ZMod (SequenceAverages.N0 S))
    have hFine : c.ac * ‖A ν y‖ ≤ t := hA (y, ν) (layer_chart_bond_mem S c x ν hx)
    have hBase : base 0 = initialFine S c := baseOf_zero S (initialFine_inLat S c)
    simp only [B, Bseq, Pi.smul_apply, hBase, img_zero, norm_smul, aC, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos S).le]
    change a0 S * ‖A ν y‖ ≤ t * (L ^ j)⁻¹
    have hCoeff : a0 S * L ^ j = c.ac := by
      rw [show L = S.L from Lr_hS S]
      dsimp only [LBond.ac, sp, j, LBond.scale, a0]
      ring
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (show 0 < L by linarith) j)).2
    calc
      _ = (a0 S * L ^ j) * ‖A ν y‖ := mul_right_comm _ _ _
      _ ≤ t := by rw [hCoeff]; exact hFine
  have h := hOrder j μ (fun l => Nlv[S,l]) hn base d.reference V d.relative B D
    d.curvature d.size t e d.isGaugeField (fun _ _ _ _ _ _ _ => rfl)
    (fun k hk ρ x hx h₁ h₂ => d.boxBounds k hk ρ x ⟨hx, h₁, h₂⟩)
    (fun k hk ρ x hx h₁ h₂ => ⟨hRec k hk ρ x ⟨hx, h₁, h₂⟩,
      layerLineFirst_rec_active S U c (fun l _ => hn l) d A hk ⟨hx, h₁, h₂⟩⟩)
    d.small ht he heδ hTwo hSmall (fun ν x hx h₁ h₂ => hInit ν x ⟨hx, h₁, h₂⟩)
    j le_rfl μ 0 (RB_top S j μ).1 (RB_top S j μ).2.1 (RB_top S j μ).2.2
  have hOrigin := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at hOrigin
  have hAt : img (hS S) (base j) j 0 = crd S j c.val.2.1 := by
    rw [img_top]
    exact hOrigin.symm
  rw [hAt] at h
  have hLinear : D j μ (crd S j c.val.2.1) = RemainderLink.Lseq S (fun _ => True) logUnit U c A := by
    rw [RemainderLink.Lseq_apply, RemainderLink.ac_eq, Qseq_apply]
    simp only [D, layerLineFirst, map_smul, Pi.smul_apply, smul_smul]
    rfl
  rw [hLinear, Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at h
  refine h.trans ?_
  have hGeom := geom_partial hL j j le_rfl
  rw [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hGeom
  exact (mul_le_mul_of_nonneg_left hGeom (by positivity)).trans_eq (by ring)

/-- The local support bound in the units of the layer bond. -/
theorem gauge_layer_support_values (S : SeqDom)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ}
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α)
    (c : LBond S) (b : Site (SequenceAverages.N0 S) × Fin 4) (hb : b ∈ layerAverageSupport S c) :
    c.ac * ‖A b.2 b.1‖ ≤ S.L * α := by
  let j := S.toDomSeq.sc b.1
  have hScale : c.ac ≤ (S.L : ℝ) * sp S.L S.k j := by
    have h := S.sp_mono (retainedAverage_support_scales hRM c hb).2
    rw [SeqDom.sp_succ] at h
    exact h
  calc
    _ ≤ ((S.L : ℝ) * sp S.L S.k j) * ‖A b.2 b.1‖ :=
      mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
    _ = (S.L : ℝ) * (sp S.L S.k j * ‖A b.2 b.1‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hVal j (S.toDomSeq.sc_le _) b.2 b.1 (S.ef_mem_sc b.1)) (Nat.cast_nonneg _)

/-- The linear and quadratic terms give the chart bound for the actual
relative average, in the units of each layer bond. -/
theorem gauge_relative_average_scaled_bound (S : SeqDom)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {U : Config N (SequenceAverages.N0 S)} {C_Q α C_R : ℝ} (hα : 0 ≤ α)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (A : Form1 N (SequenceAverages.N0 S))
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α)
    (hRem : ∀ c : LBond S, ‖RemainderLink.Cseq S (fun _ => True) logUnit U c A‖ ≤ C_R * α ^ 2)
    (c : LBond S) :
    ‖(c.ac : ℂ) • relativeAverage S U A c‖ ≤ 2 * S.L * α + C_R * α ^ 2 := by
  have ha : (c.ac : ℂ) ≠ 0 := by exact_mod_cast c.ac_pos.ne'
  have hV : ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ S.L * α / c.ac := by
    intro b hb
    exact (le_div_iff₀ c.ac_pos).2 (by
      rw [mul_comm]; exact gauge_layer_support_values S hRM A hVal c b hb)
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hQ := hLocal.sup_bound A c _ (div_nonneg (mul_nonneg hL.le hα) c.ac_pos.le) hV
  simp only [relativeAverage, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hRem c))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le]
  exact (mul_le_mul_of_nonneg_left hQ c.ac_pos.le).trans_eq (by
    rw [mul_left_comm, mul_div_cancel₀ _ c.ac_pos.ne']
    ring)

set_option maxHeartbeats 2400000 in
-- Use the unperturbed case of the existing wide-domain chart construction.
/-- Uniform row bounds and finite remainders at the regular real base field. -/
theorem gauge_apriori_layer_data (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ c₂ C_R : ℝ, 0 < c₀ ∧ 0 < c₂ ∧ 0 ≤ C_R ∧
    ∀ S : SeqDom, hS S = h → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ Nlv[S,l]) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (S.L : ℝ) ^ S.mM * α₀ ≤ c₀ →
    RetainedAverageLocalBounds S U 2 ∧
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α₂ : ℝ), 0 ≤ α₂ → α₂ ≤ c₂ →
        (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
        ∀ c : LBond S, ‖RemainderLink.Cseq S (fun _ => True) logUnit U c A‖ ≤ C_R * α₂ ^ 2 := by
  let L := 2 * h + 1
  have hL : 3 ≤ L := by dsimp only [L]; omega
  obtain ⟨εR, K, hεR, hK, hRem⟩ := relative_remainder_bound_of_level_data (N := N) h hh
  obtain ⟨εQ, hεQ, hLocal⟩ := retainedAverage_local_of_level_data (N := N) h hh
  let e := min εR εQ
  have he : 0 < e := lt_min hεR hεQ
  obtain ⟨c₀, hc₀, hData⟩ := layerAverageLevelData_of_wide_regular G hGc hconn L hL he
  refine ⟨c₀, εR / L, K * (L : ℝ) ^ 2, hc₀, by positivity, by positivity, ?_⟩
  intro S hS' hR hn ΩD hWide U α₀ hα hU hReg hSize
  have hSL : S.L = L := by rw [L_eq S, hS']
  let D := S.ef ⁻¹' ΩD
  let A₀ : Form1 N (SequenceAverages.N0 S) := 0
  have hA₀ : RegCovFieldOn S (nearD S D) U A₀ 0 := by
    constructor <;> intros <;> simp [A₀, Ad]
  have hZero : truncD S D A₀ = 0 := by
    funext μ x
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
    · rw [truncD_of_not_mem hx]
      rfl
  have hDatum (c : LBond S) : Nonempty (LayerAverageLevelData S U c e) := by
    have h := hData S hSL hR hn hWide U α₀ hα hU hReg A₀
      (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      0 le_rfl hA₀ (by simpa using hSize) c
    rw [hZero, RelativeAverage.moveC_zero] at h
    exact h
  refine ⟨hLocal S hS' U hn he.le (min_le_right _ _) (fun c => (hDatum c).some) 2 le_rfl, ?_⟩
  intro A α₂ hα₂ hSmall hVal c
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hThreshold : (S.L : ℝ) * α₂ ≤ εR := by
    rw [mul_comm, hSL]
    exact (le_div_iff₀ (by positivity : 0 < (L : ℝ))).1 hSmall
  have h := hRem S hS' U c hn e he.le (min_le_left _ _) (hDatum c).some A
    ((S.L : ℝ) * α₂) (mul_nonneg hLpos.le hα₂) hThreshold
    (gauge_layer_support_values S hRM A hVal c)
  exact h.trans_eq (by rw [hSL]; ring)

end

end CoreLean.RetainedGauge
