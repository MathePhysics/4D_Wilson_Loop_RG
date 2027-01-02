module

public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OperationSecondLink
public import CoreLean.WilsonLoop.Core.OuterOperationSetup
public import CoreLean.WilsonLoop.Core.ZoneOperationGeometry
public import CoreLean.WilsonLoop.Core.ZoneReadFamily

/-!
# The zone around the old region of an operation

Core, `prop:third-pair`(iii), `prop:membership-chain`, `prop:membership-operation`.

* `forSmall_radiusRatio`: the radii `ρ_{1,i}` are at most `C_ρρ_{0,i}`.
* `forSmall_zone`: a zone around the old region, on which the numbers of the gluing hold with one small number `κρ_{1,h}`.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open OperationFamily Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages ParamExp LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The ratio of the radii** (Core, `def:admissible`(iv), the constants of the construction): `ρ_{1,i} ≤ C_ρρ_{0,i}` for the bound `C_ρ` of the ratio `C^α₁/C^α₀`. -/
theorem forSmall_radiusRatio (B : OperationBase G) : ForSmallOperations B fun {K T _ _ _ _ _ _} S ↦ T.Cα₁ ≤ K.Cρ * T.Cα₀ → ∀ i, S.Φ.ρ.ρ₁ i ≤ K.Cρ * S.Φ.ρ.ρ₀ i := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  refine (forSmall_secondRadius T (by linarith only [h₁]) (by linarith only [h₁, h₂]) (by linarith only [h₂]) h₃).mono fun a C h n S _ _ _ hC i ↦ ?_
  rw [S.hρ]
  exact (div_le_div_of_nonneg_right (h.2 K.Cρ hC (min i C.k) (min_le_right _ _)) hf₀.le).trans_eq (mul_div_assoc _ _ _)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The decay towards the lower layers is stronger than the growth of the radii: `L^{-16(h-i-2)}ρ_h ≤ 4ρ_i` (Core, `lem:factor-field`, `prop:membership-chain`(c)). -/
theorem oldLayerDecay_mul_radius_le {L : ℕ} (hL : 28 ≤ L) {ρ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ρ i) (hg : RadiusGrowth ρ) {i h : ℕ} (hi : i ≤ h) : oldLayerDecay L h i * ρ h ≤ 4 * ρ i := by
  have hL₁ : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hpos : 0 < (L : ℝ) ^ (16 * (h - i - 2)) := pow_pos (by linarith only [hL₁]) _
  have h₁ : (2 : ℝ) ^ (h - i) ≤ 4 * (L : ℝ) ^ (16 * (h - i - 2)) := by
    calc (2 : ℝ) ^ (h - i) ≤ 2 ^ (2 + 16 * (h - i - 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * 2 ^ (16 * (h - i - 2)) := by rw [pow_add]; norm_num
      _ ≤ 4 * (L : ℝ) ^ (16 * (h - i - 2)) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL₁ _) (by norm_num)
  have h₂ : ρ h ≤ 2 ^ (h - i) * ρ i := by
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Nat.sub_self, pow_zero, one_mul]
    · have h₃ : ρ h ≤ 3 / 4 * 2 ^ (h - i) * ρ i := hg i h hlt
      have h₄ : 0 ≤ 2 ^ (h - i) * ρ i := mul_nonneg (by positivity) (h₀ i)
      linarith only [h₃, h₄]
  rw [oldLayerDecay, inv_mul_le_iff₀ hpos]
  calc ρ h ≤ 2 ^ (h - i) * ρ i := h₂
    _ ≤ 4 * (L : ℝ) ^ (16 * (h - i - 2)) * ρ i := mul_le_mul_of_nonneg_right h₁ (h₀ i)
    _ = (L : ℝ) ^ (16 * (h - i - 2)) * (4 * ρ i) := by ring

/-- **The zone around the old region** (Core, `prop:third-pair`(iii), `prop:membership-chain`): there is a small number `κ`, such that the numbers of the gluing hold with the bound `κρ_{1,h}` of the inner move and of the gauge factors
near the old region, and with the bound `κ/8` of the gauge factors elsewhere. The number `κ` depends on the bound `C_ρ` of the ratio of the radii, and the radii of the regularity are small against `ρ₀`. The set `T₁` lies far from the old region, `T₂` in the shells around it, and `T'` around the transition. -/
theorem forSmall_zone [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ κ : OperationConstants G B → ℝ, (∀ K, 0 < κ K ∧ κ K ≤ 1) ∧ OperationConstants.IsBoundaryFree κ ∧ ForSmallOperations B fun {K T _ _ ϖ _ C _} S ↦ T.Cα₁ ≤ K.Cρ * T.Cα₀ → 32 * K.CJ * ϖ ≤ 1 →
    let 𝔟 := S.A.𝔫.toBoundaryParams
    let ρ := S.radii
    let q := S.small (κ K)
    ∃ (P : ZoneSetup S.Φ.D₀ G) (w : ℕ) (θb Kν s M : ℝ) (roomE scale : ℕ → ℝ) (T₁ T₂ T' : Finset (Site C.size)),
      P.IsThirdZone S.nbhd (S.A.readSites ∩ S.ℓ.support) S.A.readingNbhd w S.n S.n S.old ρ θb Kν q q s S.Φ.Q₀.βd S.ℓ.Ω S.link.field.toConfig ∧ Nonempty P.SmoothBand ∧
      ZoneSetup.ZoneReadFamilyNumbers P S.seq ρ S.old θb Kν q q (fun x ↦ if x ∈ T' then q / 8 else κ K / 8) (fun x ↦ if x ∈ T' then q / 8 else κ K / 8) M (8 * κ K) S.Φ.nb.η S.βm B.r roomE scale ∧
      -- the sets
      (P.O ⊆ S.A.outerReadingSet ∧ T₁ ⊆ S.A.outerReadingSet ∧ T₂ ⊆ S.A.outerReadingSet ∧ T' ⊆ S.A.outerReadingSet ∧ P.E ⊆ T' ∧ (∀ x ∈ P.E, ∀ μ ν, plaqCorners x μ ν ⊆ T') ∧ IsNearCover C S.ℓ.Ω S.n P.O T₁ T₂) ∧
      (∀ x ∈ T₁, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → x ∈ S.ℓ.Ω (S.n - 2)) ∧
      (∀ x ∈ T₂, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ x ∉ S.ℓ.Ω S.n) ∧
      (∀ x ∈ T', x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ (S.A.h𝒳.commonSeqOn 𝔟 S.A.hL S.A.Y₁).toDomSeq.sc x = S.old ∧ x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) ∧
      (∀ x ∈ P.I ∪ P.E, ∀ μ, (μ, x) ∈ bondsIn S.near) ∧
      -- the numbers in the unit `a_h`
      (∀ x ∈ P.E, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.E i → i ≤ S.old ∧ C.spacing i / C.spacing S.old * q ≤ innerNu ρ Kν * ρ.ρ₀ i) ∧
      (∀ i ≤ S.old, (layerOf P.Ω P.j P.E i).Nonempty → q ≤ (ρ.factor .large S.n i - roomE i) * ρ.ρ₁ i) ∧
      ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, x ∈ P.I ∪ P.E → i ≤ S.seq.toDomSeq.sc x ∧ C.spacing i / S.seq.spacingAt x * (q * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x)) ≤ roomE i / 2 * ρ.ρ₁ i := by
  obtain ⟨sG, hsG₀, hsG⟩ : ∃ r > 0, ZoneLogChart G r := exists_zoneLogChart B.hG
  obtain ⟨δG, hδG⟩ : ∃ δG : ℝ, δG = Classical.choose (ZoneSetup.exists_zoneReadGaugeLog G) := ⟨_, rfl⟩
  have hδG₀ : 0 < δG := hδG ▸ (Classical.choose_spec (ZoneSetup.exists_zoneReadGaugeLog G)).1
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : OperationConstants G B → ℝ, ∀ K, R₁ K = max K.Cρ 1 := ⟨_, fun _ ↦ rfl⟩
  have hR₁₁ (K : OperationConstants G B) : 1 ≤ R₁ K := (le_max_right K.Cρ 1).trans_eq (hR₁ K).symm
  have hR₁C (K : OperationConstants G B) : K.Cρ ≤ R₁ K := (le_max_left K.Cρ 1).trans_eq (hR₁ K).symm
  obtain ⟨Kν, hKν⟩ : ∃ Kν : ℝ, Kν = max (2 ^ 27) (512 * (B.L : ℝ) ^ 16) := ⟨_, rfl⟩
  have hKν₀ : 2 ^ 27 ≤ Kν := hKν ▸ le_max_left _ _
  have hKν₁ : 512 * (B.L : ℝ) ^ 16 ≤ Kν := hKν ▸ le_max_right _ _
  have hKνp : 0 < Kν := by linarith only [hKν₀]
  obtain ⟨V, hV⟩ : ∃ V : OperationConstants G B → ℝ, ∀ K, V K = 3072 * Kν * K.CJ * K.Cα * R₁ K := ⟨_, fun _ ↦ rfl⟩
  have hV₀ (K : OperationConstants G B) : 0 < V K := by
    have h₁ : 0 < K.CJ := one_pos.trans_le K.hCJ
    have h₂ : 0 < K.Cα := one_pos.trans_le K.hCα
    have h₃ : 0 < R₁ K := one_pos.trans_le (hR₁₁ K)
    rw [hV]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : OperationConstants G B → ℝ, ∀ K, κ K = min (1 / 2 ^ 40) (min (min (sG / 32) (δG / 1000)) (min (min (K.nb.η / 8000) (B.r / 1000)) (1 / V K))) := ⟨_, fun _ ↦ rfl⟩
  have hκ₀ (K : OperationConstants G B) : 0 < κ K := by
    rw [hκ]
    exact lt_min (by norm_num) (lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (div_pos K.hη (by norm_num)) (div_pos B.hr.pos (by norm_num))) (one_div_pos.2 (hV₀ K))))
  have hκ₁ (K : OperationConstants G B) : κ K ≤ 1 / 2 ^ 40 := by rw [hκ]; exact min_le_left _ _
  have hκs (K : OperationConstants G B) : κ K ≤ sG / 32 := by rw [hκ]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκδ (K : OperationConstants G B) : κ K ≤ δG / 1000 := by rw [hκ]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκη (K : OperationConstants G B) : κ K ≤ K.nb.η / 8000 := by rw [hκ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκr (K : OperationConstants G B) : κ K ≤ B.r / 1000 := by rw [hκ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκV (K : OperationConstants G B) : κ K * V K ≤ 1 := by
    have h : κ K ≤ 1 / V K := by rw [hκ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (hV₀ K)).1 h
  refine ⟨κ, fun K ↦ ⟨hκ₀ K, (hκ₁ K).trans (by norm_num)⟩, fun K ↦ by rw [hκ, hκ, hV, hV, hR₁, hR₁]; rfl, ((forSmall_radiusRatio B).and ((forSmall_constants B (2 ^ 36) one_pos).and (forSmall_sizes B (δ := fun _ ↦ 1) fun _ ↦ one_pos))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨hratio, ⟨_, hMc, _⟩, hsz⟩ hCρ hϖ
  have hratio := hratio hCρ
  have hk₀ : 0 < κ K := hκ₀ K
  -- the radii
  have hβ₀ : 0 < S.Φ.ρ.β := hsz.1
  have hvΦ : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hv : S.radii.IsValid N S.Φ.D₀.toSeqDom.L := hvΦ.narrow (σ := 1 / 2) hβ₀ (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S.Φ.ρ.narrowScale (1 / 2) := ⟨_, rfl⟩
  have hθΦ : S.Φ.ρ.θ = 1 / 2 := by rw [S.hρ]; rfl
  have hs₁ : 1 / 2 < s ∧ s ≤ 1 := by
    have h := hvΦ.narrowScale_mem hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
    rw [← hs, hθΦ] at h
    exact h
  have hs₀ : 0 < s := by linarith only [hs₁.1]
  have hsr : s * S.radii.room = 1 / 64 := by
    have h : S.Φ.ρ.narrowScale (1 / 2) * (S.Φ.ρ.narrow (1 / 2)).room = 1 / 2 * S.Φ.ρ.room := hvΦ.narrow_room hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
    have h₂ : S.Φ.ρ.room = 1 / 32 := by
      rw [S.hρ]
      change min ((1 / 8 : ℝ) * (1 / 2) / 2) ((1 - 1 / 2) * (1 - 1 / 8)) = 1 / 32
      norm_num
    rw [hs, h, h₂]
    norm_num
  have hroom : 1 / 64 ≤ S.radii.room := by
    have h : s * S.radii.room ≤ 1 * S.radii.room := mul_le_mul_of_nonneg_right hs₁.2 hv.room_nonneg
    linarith only [h, hsr]
  have hr₀ (i : ℕ) : 0 ≤ S.radii.ρ₀ i := hv.ρ₀_nonneg i
  have hr₁ (i : ℕ) : 0 ≤ S.radii.ρ₁ i := hv.ρ₁_nonneg i
  have hρs₀ (i : ℕ) : S.radii.ρ₀ i = s * S.Φ.ρ.ρ₀ i := by rw [hs]; rfl
  have hρs₁ (i : ℕ) : S.radii.ρ₁ i = s * S.Φ.ρ.ρ₁ i := by rw [hs]; rfl
  have hrat (i : ℕ) : S.radii.ρ₁ i ≤ R₁ K * S.radii.ρ₀ i := by
    rw [hρs₀, hρs₁, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hratio i).trans (mul_le_mul_of_nonneg_right (hR₁C K) (hvΦ.ρ₀_nonneg i))) hs₀.le
  have hold : S.old ≤ S.n := S.lt.le
  have hρh : 0 < S.radii.ρ₁ S.old ∧ S.radii.ρ₁ S.old ≤ 1 := by
    obtain ⟨-, h₁, h₂⟩ := hsz.2.2 S.old hold
    rw [hρs₁]
    exact ⟨mul_pos hs₀ h₁, (mul_le_of_le_one_left h₁.le hs₁.2).trans h₂⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = S.small (κ K) := ⟨_, rfl⟩
  have hqe : q = κ K * S.radii.ρ₁ S.old := hq
  have hq₀ : 0 < q := hqe ▸ mul_pos hk₀ hρh.1
  have hqκ : q ≤ κ K := hqe ▸ mul_le_of_le_one_right hk₀.le hρh.2
  have hq₁ : q ≤ 1 / 2 ^ 40 := hqκ.trans (hκ₁ K)
  -- the number `ν` of the inner radii
  have hCJe : S.radii.CJ = K.CJ := by change S.Φ.ρ.CJ = K.CJ; rw [S.hρ]; rfl
  have hCαe : S.radii.Cα = K.Cα := by change S.Φ.ρ.Cα = K.Cα; rw [S.hρ]; rfl
  have hν : 4 * (κ K * R₁ K) ≤ 1 / 2 * innerNu S.radii Kν := by
    have h₁ : 0 < K.CJ := one_pos.trans_le K.hCJ
    have h₂ : 0 < K.Cα := one_pos.trans_le K.hCα
    have h₃ : 0 < 6 * Kν * K.CJ * K.Cα := by positivity
    have h₄ : 1 / 64 / (6 * Kν * K.CJ * K.Cα) ≤ innerNu S.radii Kν := by
      rw [innerNu, hCJe, hCαe]
      exact div_le_div_of_nonneg_right hroom h₃.le
    have h₅ : 8 * (κ K * R₁ K) ≤ 1 / 64 / (6 * Kν * K.CJ * K.Cα) := by
      rw [le_div_iff₀ h₃]
      have h := hκV K
      rw [hV] at h
      linarith only [h]
    linarith only [h₄, h₅]
  have hνq {i : ℕ} (hi : i ≤ S.old) : q * oldLayerDecay C.L S.old i ≤ 1 / 2 * innerNu S.radii Kν * S.radii.ρ₀ i := by
    have hD : 0 ≤ oldLayerDecay C.L S.old i := inv_nonneg.2 (by positivity)
    calc q * oldLayerDecay C.L S.old i = κ K * (oldLayerDecay C.L S.old i * S.radii.ρ₁ S.old) := by rw [hqe]; ring
      _ ≤ κ K * (oldLayerDecay C.L S.old i * (R₁ K * S.radii.ρ₀ S.old)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrat _) hD) hk₀.le
      _ = κ K * R₁ K * (oldLayerDecay C.L S.old i * S.radii.ρ₀ S.old) := by ring
      _ ≤ κ K * R₁ K * (4 * S.radii.ρ₀ i) := mul_le_mul_of_nonneg_left (oldLayerDecay_mul_radius_le S.A.hL hr₀ hv.growth₀ hi) (mul_nonneg hk₀.le (zero_le_one.trans (hR₁₁ K)))
      _ = 4 * (κ K * R₁ K) * S.radii.ρ₀ i := by ring
      _ ≤ 1 / 2 * innerNu S.radii Kν * S.radii.ρ₀ i := mul_le_mul_of_nonneg_right hν (hr₀ i)
  have hdec : oldLayerDecay C.L S.old S.old = 1 := by
    rw [oldLayerDecay, Nat.sub_self, Nat.zero_sub, Nat.mul_zero, pow_zero, inv_one]
  have hν₀ : 0 ≤ innerNu S.radii Kν := by linarith only [hν, mul_nonneg hk₀.le (zero_le_one.trans (hR₁₁ K))]
  have hθ : 1 / 2 ≤ S.radii.θ ∧ S.radii.θ < 1 := ⟨hv.half_le, hv.lt_one⟩
  -- the geometry
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hL : 28 ≤ C.L := S.A.hL
  have heMc : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le
  have heM₁ : 1 ≤ S.A.𝔫.toBoundaryParams.eMc := S.A.𝔫.one_le_eMc
  have hh₁ : 1 ≤ S.old := S.one_le
  have hn₁ : 1 ≤ S.n := hh₁.trans hold
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = C.L ^ S.A.𝔫.toBoundaryParams.eMc := ⟨_, rfl⟩
  have hwr : (2 : ℝ) ^ 36 ≤ w := by
    have huse : S.A.𝔫.toBoundaryParams.eMc = K.eMc := by
      have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
        rw [S.h𝔫]
        exact S.hmin.usesMinimiserConstants B.hr B.hG
      exact hu.eMc_eq
    rw [hw, huse]
    push_cast
    rw [S.hCL]
    exact hMc
  have hw₃₂ : 32 ≤ w := by exact_mod_cast (show (32 : ℝ) ≤ w by linarith only [hwr])
  have hLh : 28 ≤ C.L ^ S.old := hL.trans (Nat.le_self_pow (by omega) _)
  have hsc {X : Finset (Site C.size)} {x : Site C.size} {i : ℕ} (hi : i ≤ S.n) (hx : x ∈ layerOf S.ℓ.Ω S.n X i) : x ∈ X ∧ S.ℓ.toDomainSeq.toDomSeq.sc x = i := by
    have h₁ : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := S.ℓ.toDomainSeq.le_sc_of_mem_layerOf hi hx
    rw [layerOf] at hx
    split_ifs at hx with hin
    · obtain ⟨hxX, hxi⟩ := Finset.mem_inter.1 hx
      refine ⟨hxX, le_antisymm (not_lt.1 fun h ↦ (Finset.mem_sdiff.1 hxi).2 ?_) h₁⟩
      exact (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).2 h)
    · exact ⟨(Finset.mem_inter.1 hx).1, le_antisymm ((S.ℓ.sc_le x).trans (not_lt.1 hin)) h₁⟩
  have hnear {x : Site C.size} (hx : x ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old)) : x ∈ S.ℓ.treatedRegion S.ξ.treated ∧ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old ∧ (x ∉ S.nbhd → S.ℓ.toDomainSeq.toDomSeq.sc x = S.old) := by
    rw [hw] at hx
    exact S.A.h𝒳.sc_of_mem_siteNbhd hL heMc hx
  have hball {x y : Site C.size} (hy : y ∈ siteNbhd S.nbhd (6 * w * C.L ^ S.old)) (hd : dinf x y ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x + 5) : x ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old) := by
    rw [hw] at hy ⊢
    exact S.A.h𝒳.mem_siteNbhd_of_dinf_le hL heM₁ heMc hy hd
  have hsupp {x : Site C.size} (hx : 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x) : x ∈ S.ℓ.support :=
    S.ℓ.Ω_one_subset_support hn₁ ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x 1).2 hx))
  have hreadN {x : Site C.size} (hx : x ∈ S.A.readSites ∩ S.ℓ.support) : x ∈ S.A.readingNbhd := by
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
    exact TermPieceChain.mem_readingNbhd.2 ⟨⟨S.ℓ.toDomainSeq.toDomSeq.sc x, S.ℓ.sc_le x, x, hx₁, hx₂, (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 (S.ℓ.toDomainSeq.toDomSeq.mem_sc x), by rw [dinf_self]; exact Nat.zero_le _⟩, Finset.mem_union_left _ hx₂⟩
  have hmemΩ {x : Site C.size} {i : ℕ} : x ∈ S.ℓ.Ω i ↔ i ≤ S.ℓ.toDomainSeq.toDomSeq.sc x :=
    (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).symm.trans (S.ℓ.toDomainSeq.toDomSeq.mem_iff x i)
  have hself {x : Site C.size} {m : ℕ} (hx : x ∉ siteNbhd S.nbhd m) : x ∉ S.nbhd := fun h ↦ hx (subset_siteNbhd S.nbhd m h)
  have h6₁₀ : siteNbhd S.nbhd (6 * w * C.L ^ S.old) ⊆ siteNbhd S.nbhd (10 * w * C.L ^ S.old) :=
    siteNbhd_mono (Finset.Subset.refl S.nbhd) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  -- the zone
  have hθI : (0 : ℝ) ∈ Set.Icc 0 S.radii.θ := ⟨le_rfl, by linarith only [hθ.1]⟩
  have hθ₂ : (S.radii.θ - 0) / 32 ≤ S.radii.θ ^ 2 - 0 := by
    have h : 1 / 2 * S.radii.θ ≤ S.radii.θ * S.radii.θ := mul_le_mul_of_nonneg_right hθ.1 hθI.2
    rw [pow_two]
    linarith only [h, hθI.2]
  have hnum (p : ℕ) (hp : 2 ≤ p) : ThirdZoneNumbers C N S.n S.n S.old S.radii 0 Kν q q sG p := by
    have h : ThirdZoneNumbers C N S.n S.n S.old S.radii 0 Kν (1 * (q + 0)) q sG p :=
      thirdZoneNumbers (C := C) (N := N) (n := S.n) (j := S.n) (h := S.old) (ρ := S.radii) (θb := 0) (K := Kν) (q := q) (p := p) hv hθI
        (innerGap (C := C) (N := N) (n := S.n) (j := S.n) (ρ := S.radii) (θb := 0) hv hθI (fun h ↦ absurd h (lt_irrefl _)) fun _ ↦ hθ₂) hKν₀ (by rw [S.hCL]; exact hKν₁)
        (A := 1) (b₀ := q) (ω := 0) (R := sG) zero_le_one hq₀.le le_rfl (by linarith only) (by linarith only [hq₁]) (by linarith only [hqκ, hκs K, hsG₀]) hp
    rwa [add_zero, one_mul] at h
  have hq29 : 2 ^ 29 * q ≤ S.radii.ρ₁ S.old := by
    rw [hqe, ← mul_assoc]
    exact mul_le_of_le_one_left hρh.1.le (by linarith only [hκ₁ K])
  have hXY : S.A.readSites ∩ S.ℓ.support ⊆ S.A.readingNbhd := fun x hx ↦ hreadN hx
  have hN₈ : 8 < SequenceAverages.N0 S.Φ.D₀.toSeqDom := by
    have h : 4 * C.L ^ S.n < C.size := C.toScales.four_mul_pow_lt_size S.ℓ.ord_le
    have h₁ : C.L ≤ C.L ^ S.n := Nat.le_self_pow (by omega) _
    rw [← S.Φ.D₀.size_eq_N0]
    omega
  have hβd : S.Φ.Q₀.βd ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < S.Φ.Q₀.βd ∧ S.Φ.Q₀.βd < 1 := by
    have h : S.Φ.Q₀.βd = B.βd := S.hβd.symm.trans K.hν.2.2.2.2
    rw [h]
    exact ⟨⟨B.hβd.1.le, B.hβd.2.le⟩, B.hβd⟩
  have hpowle {i : ℕ} (hi : i ≤ S.old) : C.L ^ i ≤ C.L ^ S.old := Nat.pow_le_pow_right C.L_pos hi
  have hwL : 32 * C.L ^ S.old ≤ w * C.L ^ S.old := Nat.mul_le_mul_right _ hw₃₂
  have h56 : 5 * w * C.L ^ S.old = 5 * (w * C.L ^ S.old) ∧ 6 * w * C.L ^ S.old = 6 * (w * C.L ^ S.old) ∧ 9 * w * C.L ^ S.old = 9 * (w * C.L ^ S.old) ∧ 10 * w * C.L ^ S.old = 10 * (w * C.L ^ S.old) ∧ (4 * w + 1) * C.L ^ S.old = 4 * (w * C.L ^ S.old) + C.L ^ S.old :=
    ⟨mul_assoc _ _ _, mul_assoc _ _ _, mul_assoc _ _ _, mul_assoc _ _ _, by ring⟩
  have hband : ∀ i ≤ S.n, ∀ x ∈ layerOf S.ℓ.Ω S.n Finset.univ i, ∀ y ∈ (S.A.readingNbhd \ siteNbhd S.nbhd (5 * w * C.L ^ S.old)) ∩ siteNbhd S.nbhd (6 * w * C.L ^ S.old),
      dinf x y ≤ C.L ^ i + 2 → i ≤ S.old ∧ 2 ^ 29 * q ≤ S.radii.ρ₁ i := by
    intro i hi x hx y hy hd
    obtain ⟨-, hsx⟩ := hsc hi hx
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.1 hy
    have hx₁₀ : x ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old) := hball (x := x) (y := y) hy₂ (by rw [hsx]; omega)
    obtain ⟨-, hle, heq⟩ := hnear (x := x) hx₁₀
    have hxW : x ∉ S.nbhd := by
      intro h
      have h₁ : C.L ^ i ≤ C.L ^ S.old := hpowle (hsx ▸ hle)
      refine (Finset.mem_sdiff.1 hy₁).2 (mem_siteNbhd.2 ⟨x, h, ?_⟩)
      rw [dinf_comm]
      omega
    have hih : i = S.old := hsx.symm.trans (heq hxW)
    rw [hih]
    exact ⟨le_rfl, hq29⟩
  have hY : S.A.readSites ∩ S.ℓ.support ⊆ S.A.readingNbhd ∧ ∀ x ∈ S.A.readSites ∩ S.ℓ.support, x ∈ siteNbhd S.nbhd (6 * w * C.L ^ S.old) → ∀ i ≤ S.n, i ≤ S.old → x ∈ layerOf S.ℓ.Ω S.n (S.A.readSites ∩ S.ℓ.support) i → siteNbhd {x} (C.L ^ i + 2) ⊆ S.A.readingNbhd := by
    refine ⟨hXY, fun x hx hxW i hi _ hxi y hy ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
    obtain rfl : z = x := Finset.mem_singleton.1 hz
    obtain ⟨-, hsx⟩ := hsc hi hxi
    have hyZ : y ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old) := by
      obtain ⟨u, hu, hzu⟩ := mem_siteNbhd.1 hxW
      have h₁ : C.L ^ i ≤ C.L ^ S.old := hpowle (hsx ▸ (hnear (x := z) (h6₁₀ hxW)).2.1)
      have h₂ : dinf y u ≤ dinf y z + dinf z u := dinf_triangle y z u
      exact mem_siteNbhd.2 ⟨u, hu, by omega⟩
    exact hg.mem_readingNbhd_of_near (x := z) (y := y) (hXY hx) (hnear (x := z) (h6₁₀ hxW)).1 (Finset.mem_inter.1 hx).2 (hnear (x := y) hyZ).1 (by rw [hsx]; omega)
  have hfar : ∀ x ∈ S.A.readSites ∩ S.ℓ.support, ∀ i ≤ S.n, x ∈ layerOf S.ℓ.Ω S.n (S.A.readSites ∩ S.ℓ.support) i → S.old < i →
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∈ siteNbhd S.nbhd (5 * w * C.L ^ S.old + 4 * C.L ^ S.old)) ∨ (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∉ siteNbhd S.nbhd (6 * w * C.L ^ S.old)) := by
    intro x _ i hi hxi hlt
    obtain ⟨-, hsx⟩ := hsc hi hxi
    refine Or.inr fun y hy hyW ↦ ?_
    have h : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := (hnear (x := x) (hball (x := x) (y := y) hyW (by rw [hsx, dinf_comm]; omega))).2.1
    omega
  obtain ⟨P, hP, -, ⟨hPκ₀, hPκ⟩, hB⟩ := exists_zoneSmooth (C := C) (N := N) (G := G) (n := S.n) (h := S.old) (w := w) (ρ := S.radii) (θb := 0) (K := Kν) (b := q) (q := q) (s := sG) (β := S.Φ.Q₀.βd)
    (W := S.nbhd) (X := S.A.readSites ∩ S.ℓ.support) (Y := S.A.readingNbhd) (Ω := S.ℓ.Ω) S.Φ.D₀ B.hG (GaugeGroup.carrier_le_complexified G) S.link.field.toConfig hsG hv S.ℓ.ord_le hN₈ hβd.1 S.ℓ.Ω_zero
    (fun i _ ↦ S.ℓ.toDomainSeq.Ω_anti (Nat.le_succ i)) hw₃₂ (by omega) hY hfar hband hnum
  have hj : P.j = S.n := hP.scale
  have hΩ : P.Ω = S.ℓ.Ω := hP.layers
  have hc₀ : P.c₀ = 32 * q := hP.value
  have hc : P.c = 512 * q := hP.gradient
  have hOm {x : Site C.size} (hx : x ∈ P.O) : x ∈ S.A.readingNbhd ∧ x ∉ siteNbhd S.nbhd (5 * w * C.L ^ S.old) := by
    rw [hP.outer] at hx
    exact Finset.mem_sdiff.1 hx
  have hEm {x : Site C.size} (hx : x ∈ P.E) : x ∈ P.O ∧ x ∈ siteNbhd S.nbhd (6 * w * C.L ^ S.old) ∧ x ∈ S.ℓ.treatedRegion S.ξ.treated ∧ S.ℓ.toDomainSeq.toDomSeq.sc x = S.old := by
    rw [hP.transition] at hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
    obtain ⟨h₃, -, h₄⟩ := hnear (x := x) (h6₁₀ h₂)
    exact ⟨h₁, h₂, h₃, h₄ (hself (hOm h₁).2)⟩
  have hIm {x : Site C.size} (hx : x ∈ P.I) : x ∈ S.A.readingNbhd ∧ x ∈ siteNbhd S.nbhd (6 * w * C.L ^ S.old) ∧ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 (hP.inner hx)
    exact ⟨h₁, h₂, (hnear (x := x) (h6₁₀ h₂)).2.1⟩
  have hIE {x : Site C.size} (hx : x ∈ P.I ∪ P.E) : x ∈ S.A.readingNbhd ∧ x ∈ siteNbhd S.nbhd (6 * w * C.L ^ S.old) ∧ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old := by
    rcases Finset.mem_union.1 hx with h | h
    · exact hIm h
    · exact ⟨(hOm (hEm h).1).1, (hEm h).2.1, (hEm h).2.2.2.le⟩
  have hlay {X : Finset (Site C.size)} {x : Site C.size} {i : ℕ} (hi : i ≤ P.j) (hx : x ∈ layerOf P.Ω P.j X i) : S.ℓ.toDomainSeq.toDomSeq.sc x = i := by
    rw [hj] at hi
    rw [hj, hΩ] at hx
    exact (hsc hi hx).2
  have hlayE {x : Site C.size} {i : ℕ} (hi : i ≤ P.j) (hx : x ∈ layerOf P.Ω P.j P.E i) : x ∈ P.E := by
    rw [hj] at hi
    rw [hj, hΩ] at hx
    exact (hsc hi hx).1
  have hseq {x : Site C.size} (hx : x ∈ S.A.readingNbhd) : S.seq.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := by
    have h : (S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams S.A.Y₁).toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := hg.sc_labelSeqOn hx
    rw [← hD₁] at h
    exact h
  have hspos (i : ℕ) : C.spacing i ≠ 0 := (C.toScales.spacing_pos i).ne'
  have hspAt {x : Site C.size} (hx : x ∈ S.A.readingNbhd) {i : ℕ} (hi : S.ℓ.toDomainSeq.toDomSeq.sc x = i) : C.spacing i / S.seq.spacingAt x = 1 := by
    change C.spacing i / C.spacing (S.seq.toDomSeq.sc x) = 1
    rw [hseq hx, hi]
    exact div_self (hspos i)
  have hfac (i : ℕ) (hi : i ≤ S.n) : 1 / 16 ≤ S.radii.factor .large S.n i ∧ S.radii.factor .large S.n i ≤ 1 := hv.factor_mem .large hi
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (Site C.size), T' = S.A.outerReadingSet ∩ siteNbhd S.nbhd (6 * w * C.L ^ S.old + 2) := ⟨_, rfl⟩
  have hout {x : Site C.size} (hx : x ∈ S.A.readingNbhd) (hx' : x ∉ siteNbhd S.nbhd ((4 * w + 1) * C.L ^ S.old)) : x ∈ S.A.outerReadingSet := by
    rw [hw] at hx'
    exact Finset.mem_sdiff.2 ⟨hx, hx'⟩
  have hOo : P.O ⊆ S.A.outerReadingSet := fun x hx ↦
    hout (hOm hx).1 fun h ↦ (hOm hx).2 (siteNbhd_mono (Finset.Subset.refl S.nbhd) (by omega) h)
  have hcorner {x : Site C.size} (hx : x ∈ P.E) {y : Site C.size} (hy : dinf y x ≤ 2) : y ∈ T' := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hEm hx
    obtain ⟨u, hu, hxu⟩ := mem_siteNbhd.1 h₂
    have htri : dinf y u ≤ dinf y x + dinf x u := dinf_triangle y x u
    have hy₁₀ : y ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old) := mem_siteNbhd.2 ⟨u, hu, by omega⟩
    have hyR : y ∈ S.A.readingNbhd := hg.mem_readingNbhd_of_near (x := x) (y := y) (hOm h₁).1 h₃ (hsupp (by rw [h₄]; exact hh₁)) (hnear (x := y) hy₁₀).1 (by omega)
    rw [hT']
    refine Finset.mem_inter.2 ⟨hout hyR fun h ↦ (hOm h₁).2 ?_, mem_siteNbhd.2 ⟨u, hu, by omega⟩⟩
    obtain ⟨v, hv', hyv⟩ := mem_siteNbhd.1 h
    have htri' : dinf x v ≤ dinf x y + dinf y v := dinf_triangle x y v
    rw [dinf_comm x y] at htri'
    exact mem_siteNbhd.2 ⟨v, hv', by omega⟩
  have hET' : P.E ⊆ T' := fun x hx ↦ hcorner hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hnew {x : Site C.size} (hx : x ∉ S.ℓ.treatedRegion S.ξ.treated) : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ↔ x ∈ S.ℓ.Ω S.n := by
    have h : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hx
    rw [hmemΩ, ← h]
    exact (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).symm.trans ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x S.n)
  have hnewZ {x : Site C.size} (hx : x ∈ S.ℓ.treatedRegion S.ξ.treated) : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n := by
    have h : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x = S.n := S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hx
    exact (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x S.n).2 h.ge)
  -- two near sites below the last layers lie both in the region or both outside
  have hsame {x y : Site C.size} (hx : x ∈ S.ℓ.treatedRegion S.ξ.treated) (hxn : x ∉ S.ℓ.Ω S.n) (hd : dinf x y < 2 * C.L ^ S.n) : y ∈ S.ℓ.treatedRegion S.ξ.treated := by
    by_contra hy
    obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hx
    have hyX : y ∉ (C.pi S.n S.ℓ.ord_le).unionSites X := fun h ↦ hy (mem_treatedRegion.2 ⟨X, hX, h⟩)
    have hMR : 0 < C.M * C.R S.n := by
      rcases Nat.eq_zero_or_pos (C.M * C.R S.n) with h | h
      · have h₁ : 1 ≤ C.M * C.R S.n * C.L ^ S.n := C.one_le_M_mul_R_mul_pow S.n
        rw [h, zero_mul] at h₁
        omega
      · exact h
    exact hxn ((S.A.h𝒳 X hX).mem_Ω_of_dinf_le hxX hyX (hd.trans_le (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hMR))))
  have hcover : IsNearCover C S.ℓ.Ω S.n P.O (S.A.outerReadingSet.filter fun x ↦ x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → x ∈ S.ℓ.Ω (S.n - 2))
      (S.A.outerReadingSet.filter fun x ↦ x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ x ∉ S.ℓ.Ω S.n) := by
    intro x hx i hi hxi
    obtain ⟨-, hsx⟩ := hsc hi hxi
    have hstep {y : Site C.size} (hd : dinf x y ≤ C.L ^ i + 2) : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc y + 1 := by
      rw [← hsx]
      exact S.ℓ.sc_le_succ_of_dinf_le hL (by omega) (x := x) (y := y) (by rw [hsx]; omega)
    by_cases hin : S.n ≤ i + 1
    · refine Or.inl fun y hy hd ↦ Finset.mem_filter.2 ⟨hOo hy, fun _ ↦ hmemΩ.2 ?_⟩
      have h := hstep hd
      omega
    have hpow : 28 * C.L ^ i ≤ C.L ^ S.n := by
      calc 28 * C.L ^ i ≤ C.L * C.L ^ i := Nat.mul_le_mul_right _ hL
        _ = C.L ^ (i + 1) := (pow_succ' _ _).symm
        _ ≤ C.L ^ S.n := Nat.pow_le_pow_right C.L_pos (by omega)
    have hpos : 1 ≤ C.L ^ i := Nat.one_le_pow _ _ C.L_pos
    have hlow {y : Site C.size} (hd : dinf x y ≤ C.L ^ i + 2) : y ∉ S.ℓ.Ω S.n := by
      intro h
      have h₁ : S.n ≤ S.ℓ.toDomainSeq.toDomSeq.sc y := hmemΩ.1 h
      have h₂ : C.L ^ S.n ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc y := Nat.pow_le_pow_right C.L_pos h₁
      have h₃ : S.ℓ.toDomainSeq.toDomSeq.sc y ≤ S.ℓ.toDomainSeq.toDomSeq.sc x + 1 := S.ℓ.sc_le_succ_of_dinf_le hL (by omega) (x := y) (y := x) (by rw [dinf_comm]; omega)
      omega
    have hxn : x ∉ S.ℓ.Ω S.n := hlow (y := x) (by rw [dinf_self]; exact Nat.zero_le _)
    by_cases hxZ : x ∈ S.ℓ.treatedRegion S.ξ.treated
    · exact Or.inr fun y hy hd ↦ Finset.mem_filter.2 ⟨hOo hy, hnewZ (hsame (x := x) (y := y) hxZ hxn (by omega)), hlow hd⟩
    · refine Or.inl fun y hy hd ↦ Finset.mem_filter.2 ⟨hOo hy, fun h ↦ absurd h ?_⟩
      have hyZ : y ∉ S.ℓ.treatedRegion S.ξ.treated := fun h' ↦ hxZ (hsame (x := y) (y := x) h' (hlow hd) (by rw [dinf_comm]; omega))
      exact fun h' ↦ hlow hd ((hnew hyZ).1 h')
  -- the gauge factors
  have htw (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 64) : t ≤ 1 ∧ (1 + t) * (1 + 2 * t) - 1 < 1 ∧ ((1 + t) * (1 + 2 * t) - 1 + ((1 + t) * (1 + 2 * t) - 1)) / (1 - ((1 + t) * (1 + 2 * t) - 1)) ≤ 8 * t := by
    have h₂ : t ^ 2 ≤ 1 / 64 * t := by rw [pow_two]; exact mul_le_mul_of_nonneg_right ht ht₀
    have h₃ : t ^ 3 ≤ 1 / 64 * t ^ 2 := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right ht (pow_nonneg ht₀ 2)
    have hu : (1 + t) * (1 + 2 * t) - 1 = 3 * t + 2 * t ^ 2 := by ring
    rw [hu]
    have h₁ : 3 * t + 2 * t ^ 2 < 1 := by linarith only [h₂, ht]
    refine ⟨by linarith only [ht], h₁, (div_le_iff₀ (sub_pos.2 h₁)).2 ?_⟩
    have h₄ : 8 * t * (1 - (3 * t + 2 * t ^ 2)) = 8 * t - 24 * t ^ 2 - 16 * t ^ 3 := by ring
    rw [h₄]
    linarith only [h₂, h₃, ht₀]
  have hCJ₀ : 0 < K.CJ := one_pos.trans_le K.hCJ
  have hreg (i : ℕ) : 16 * S.radii.CJ * S.radii.reg i ≤ S.radii.ρ₀ i := by
    have h₁ : S.radii.reg i = ϖ * S.Φ.ρ.ρ₀ i := by
      change S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i
      rw [S.hρ]
      rfl
    have h₂ : 0 ≤ S.Φ.ρ.ρ₀ i := hvΦ.ρ₀_nonneg i
    have h₃ : 16 * K.CJ * ϖ ≤ s := by linarith only [hϖ, hs₁.1]
    rw [h₁, hCJe, hρs₀]
    calc 16 * K.CJ * (ϖ * S.Φ.ρ.ρ₀ i) = 16 * K.CJ * ϖ * S.Φ.ρ.ρ₀ i := by ring
      _ ≤ s * S.Φ.ρ.ρ₀ i := mul_le_mul_of_nonneg_right h₃ h₂
  have hM₀ : 0 < 512 * q ∧ 512 * q ≤ 1 / 2 ^ 31 := ⟨by linarith only [hq₀], by linarith only [hq₁]⟩
  have hκw : P.κ ≤ 12 / 2 ^ 36 := by
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hwr hPκ₀.le).trans hPκ
  have hηe : S.Φ.nb.η = K.nb.η := by rw [S.hnb]
  refine ⟨P, w, 0, Kν, sG, 512 * q, fun _ ↦ 1 / 32, fun _ ↦ 1 / (512 * κ K), _, _, T', hq ▸ hP, hB, ?_, ⟨hOo, Finset.filter_subset _ _, Finset.filter_subset _ _, hT' ▸ Finset.inter_subset_left, hET', ?_, hcover⟩,
    fun x hx ↦ (Finset.mem_filter.1 hx).2, fun x hx ↦ (Finset.mem_filter.1 hx).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hq]
    refine ⟨⟨fun i _ ↦ hreg i, ?_, ?_, ?_⟩, ⟨⟨hM₀.1, hM₀.2.trans (by norm_num), by rw [hc₀]; linarith only [hq₀], hc.le⟩, fun i hi ↦ ⟨by norm_num, ?_⟩, ?_, ?_⟩, ⟨le_rfl, by linarith only [hq₀]⟩, by linarith only [hqκ, hk₀], ?_, ?_, ?_, ?_⟩
    · intro x hx i hi hxi
      have hsx : S.ℓ.toDomainSeq.toDomSeq.sc x = i := hlay hi hxi
      have hxR : x ∈ S.A.readingNbhd := (hIm hx).1
      have hih : i ≤ S.old := hsx ▸ (hIm hx).2.2
      refine ⟨by rw [hseq hxR, hsx], ?_⟩
      rw [hspAt hxR hsx, one_mul, hseq hxR, hsx]
      refine (hνq hih).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hν₀) (hr₀ i))
      linarith only [hθ.1]
    · intro x hx
      rw [hP.old, hseq (hOm (hEm hx).1).1, (hEm hx).2.2.2]
    · intro x hx
      have h := htw (q / 8) (by linarith only [hq₀]) (by linarith only [hq₁])
      rw [mul_div_cancel₀ q (by norm_num : (8 : ℝ) ≠ 0)] at h
      simp only [ite_eq_left (hET' hx)]
      exact h
    · rw [hj] at hi ⊢
      linarith only [(hfac i hi).1]
    · intro i _
      rw [hP.target]
      exact zoneTarget_le_one (C := C) (N := N) hv (hnum 2 le_rfl) i
    · intro i hi x hxi hx
      have hih : i = S.old := (hlay hi hxi).symm.trans (hEm hx).2.2.2
      have hiN : i ≤ S.n := hj ▸ hi
      have hκ512 : 512 * κ K ≤ 1 := by linarith only [hκ₁ K]
      have hκ0' : 0 < 512 * κ K := by linarith only [hk₀]
      have hMT : 512 * q * (1 / (512 * κ K)) = S.radii.ρ₁ S.old := by
        rw [hqe]
        field_simp
      have hR : (C.spacing P.h / C.spacing i) ^ 2 = 1 := by
        rw [hP.old, hih, div_self (hspos S.old), one_pow]
      change 1 ≤ 1 / (512 * κ K) ∧ (C.spacing P.h / C.spacing i) ^ 2 * (S.radii.factor .large P.j i * S.radii.ρ₁ i) ≤ 512 * q * (1 / (512 * κ K)) ∧
        500000 * (512 * q) * (512 * q + 2 * P.κ) * (3 + 1 / (512 * κ K)) ≤ (C.spacing P.h / C.spacing i) ^ 2 * (1 / 32 / 2 * S.radii.ρ₁ i)
      rw [hR, one_mul, one_mul, hMT, hj]
      refine ⟨(one_le_div hκ0').2 hκ512, ?_, ?_⟩
      · rw [← hih]
        exact mul_le_of_le_one_left (hr₁ i) (hfac i hiN).2
      · have h₁ : 512 * q * (3 + 1 / (512 * κ K)) ≤ 2 * S.radii.ρ₁ S.old := by
          rw [mul_add, hMT]
          linarith only [hq29, hq₀]
        have h₂ : 0 ≤ 512 * q + 2 * P.κ ∧ 512 * q + 2 * P.κ ≤ 1 / 2 ^ 29 := ⟨by linarith only [hM₀.1, hPκ₀], by linarith only [hM₀.2, hκw]⟩
        rw [hih]
        calc 500000 * (512 * q) * (512 * q + 2 * P.κ) * (3 + 1 / (512 * κ K)) = 500000 * (512 * q + 2 * P.κ) * (512 * q * (3 + 1 / (512 * κ K))) := by ring
          _ ≤ 500000 * (1 / 2 ^ 29) * (2 * S.radii.ρ₁ S.old) := mul_le_mul (mul_le_mul_of_nonneg_left h₂.2 (by norm_num)) h₁ (mul_nonneg hM₀.1.le (by positivity)) (by norm_num)
          _ ≤ 1 / 32 / 2 * S.radii.ρ₁ S.old := by linarith only [hρh.1]
    · intro x _
      by_cases hx : x ∈ T'
      · obtain ⟨h₁, h₂, h₃⟩ := htw (q / 8) (by linarith only [hq₀]) (by linarith only [hq₁])
        simp only [ite_eq_left hx]
        exact ⟨h₁, h₂, h₃.trans (by linarith only [hqκ, hk₀])⟩
      · obtain ⟨h₁, h₂, h₃⟩ := htw (κ K / 8) (by linarith only [hk₀]) (by linarith only [hκ₁ K])
        simp only [ite_eq_right hx]
        exact ⟨h₁, h₂, h₃.trans (by linarith only [hk₀])⟩
    · rw [← hδG, hc₀, hηe]
      exact ⟨by linarith only [hqκ, hκδ K, hδG₀, hk₀], by linarith only [hqκ, hκη K, K.hη, hk₀], by linarith only [hqκ, hκ₁ K], lt_min (by linarith only [hqκ, hκη K, K.hη, hk₀]) (by linarith only [hqκ, hκ₁ K])⟩
    · rw [hc₀]
      linarith only [hqκ, hκr K, B.hr.pos]
    · change 0 < (1 + S.Φ.Q₀.βd) / 2 ∧ (1 + S.Φ.Q₀.βd) / 2 < 1
      exact ⟨by linarith only [hβd.2.1], by linarith only [hβd.2.2]⟩
  · intro x hx μ ν c hc'
    obtain ⟨z, hz, hcz⟩ := mem_siteNbhd.1 (plaqCorners_subset_siteNbhd_two x μ ν hc')
    obtain rfl : z = x := Finset.mem_singleton.1 hz
    exact hcorner hx hcz
  · intro x hx
    rw [hT'] at hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
    have h₃ : x ∈ siteNbhd S.nbhd (10 * w * C.L ^ S.old) := siteNbhd_mono (Finset.Subset.refl S.nbhd) (by omega) h₂
    obtain ⟨h₄, -, h₅⟩ := hnear (x := x) h₃
    refine ⟨hnewZ h₄, ?_, ?_⟩
    · exact (hg.outerReadingUnits (Finset.Subset.refl S.A.Y₁) h₁).1.trans (h₅ (hself (Finset.mem_sdiff.1 h₁).2))
    · rw [← hw]
      exact siteNbhd_mono (Finset.Subset.refl S.nbhd) (by omega) h₂
  · intro x hx μ
    obtain ⟨h₁, h₂, -⟩ := hIE hx
    have hmem {y : Site C.size} (hy : dinf y x ≤ 1) : y ∈ S.near := by
      refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨?_, TermPieceChain.mem_linkSupport_of_mem_readingNbhd h₁ hy hn₁⟩, ?_⟩
      · rw [hD₁]
        by_contra h
        have h₃ : (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n < dinf y x := hg.readingMargin h₁ y h
        have h₄ : 0 < (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ S.n := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos C.L_pos)
        omega
      · obtain ⟨u, hu, hxu⟩ := mem_siteNbhd.1 h₂
        have htri : dinf y u ≤ dinf y x + dinf x u := dinf_triangle y x u
        rw [← hw]
        exact mem_siteNbhd.2 ⟨u, hu, by omega⟩
    exact mem_bondsIn.2 ⟨hmem (by rw [dinf_self]; exact Nat.zero_le _), hmem ((dinf_comm _ _).trans_le (dinf_self_add_unit x μ))⟩
  · intro x hx i hi hxi
    have hih : i = S.old := (hlay hi hxi).symm.trans (hEm hx).2.2.2
    refine ⟨hih.le, ?_⟩
    have h : q * oldLayerDecay C.L S.old S.old ≤ 1 / 2 * innerNu S.radii Kν * S.radii.ρ₀ S.old := hνq le_rfl
    have h₀ : 0 ≤ innerNu S.radii Kν * S.radii.ρ₀ S.old := mul_nonneg hν₀ (hr₀ _)
    rw [hdec, mul_one] at h
    rw [← hq, hih, div_self (hspos S.old), one_mul]
    linarith only [h, h₀]
  · intro i hi ⟨x, hxi⟩
    have hi' : i ≤ P.j := hj ▸ hi.trans hold
    have hih : i = S.old := (hlay hi' hxi).symm.trans (hEm (hlayE hi' hxi)).2.2.2
    have h : 1 / 32 * S.radii.ρ₁ i ≤ (S.radii.factor .large S.n i - 1 / 32) * S.radii.ρ₁ i :=
      mul_le_mul_of_nonneg_right (by linarith only [(hfac i (hi.trans hold)).1]) (hr₁ i)
    rw [← hq]
    refine le_trans ?_ h
    rw [hih]
    linarith only [hq29, hq₀]
  · intro i hi x hxi hx
    have hsx : S.ℓ.toDomainSeq.toDomSeq.sc x = i := hlay hi hxi
    obtain ⟨hxR, -, hle⟩ := hIE hx
    have hih : i ≤ S.old := hsx ▸ hle
    refine ⟨by rw [hseq hxR, hsx], ?_⟩
    rw [hspAt hxR hsx, one_mul, hseq hxR, hsx, ← hq]
    calc q * oldLayerDecay C.L S.old i = κ K * (oldLayerDecay C.L S.old i * S.radii.ρ₁ S.old) := by rw [hqe]; ring
      _ ≤ κ K * (4 * S.radii.ρ₁ i) := mul_le_mul_of_nonneg_left (oldLayerDecay_mul_radius_le S.A.hL hr₁ hv.growth₁ hih) hk₀.le
      _ = 4 * κ K * S.radii.ρ₁ i := by ring
      _ ≤ 1 / 32 / 2 * S.radii.ρ₁ i := mul_le_mul_of_nonneg_right (by linarith only [hκ₁ K]) (hr₁ i)

end CoreLean.WilsonLoop

end
