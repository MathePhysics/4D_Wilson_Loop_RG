module

public import CoreLean.WilsonLoop.Core.DepthPower
public import CoreLean.WilsonLoop.Core.InnerFamily
public import CoreLean.WilsonLoop.Core.OperationLayerRatio
public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.OperationZone
public import CoreLean.WilsonLoop.Core.OuterOperationCharts
public import CoreLean.WilsonLoop.Core.OuterSurfaceData
public import CoreLean.WilsonLoop.Core.SiteRoom

/-!
# The family over the real centre near and in the old region of an operation

Core, `prop:third-inside`, `prop:third-pair`(v), `eq:anchor-rotation`.

* `oldLayerDecay_mul_radius_le_pow`: the decay towards the lower layers against the growth of the radii and the room of the rotations.
* `forSmall_room_ge`: the room of the rotations at every site is at least a constant times `2^{-(n-l)}ρ_{0,l}`.
* `forSmall_collarDecay`: the decay over the collar of the old region is small against `2^{-(n-h)}ρ_{0,h}`.
* `forSmall_innerFamily`: near and in the old region the third configuration is a move of the real centre, with a form of any given multiple of `ρ_{1,h}`, with its first differences and with their modulus.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open OperationFamily Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages ParamExp LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The decay towards the lower layers is stronger than the growth of the radii and the factor of the room: `L^{-16(h-i-2)}ρ_h ≤ 16·2^{-(h-i)}ρ_i` (Core, `eq:third-inside-bounds`, `eq:anchor-rotation`). -/
theorem oldLayerDecay_mul_radius_le_pow {L : ℕ} (hL : 28 ≤ L) {ρ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ρ i) (hg : RadiusGrowth ρ) {i h : ℕ} (hi : i ≤ h) : oldLayerDecay L h i * ρ h ≤ 16 * (2⁻¹ ^ (h - i) * ρ i) := by
  have hL₁ : (4 : ℝ) ≤ L := by exact_mod_cast (by omega : 4 ≤ L)
  have hpos : 0 < (L : ℝ) ^ (16 * (h - i - 2)) := pow_pos (by linarith only [hL₁]) _
  have h₁ : (4 : ℝ) ^ (h - i) ≤ 16 * (L : ℝ) ^ (16 * (h - i - 2)) := by
    calc (4 : ℝ) ^ (h - i) ≤ 4 ^ (2 + 16 * (h - i - 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 * 4 ^ (16 * (h - i - 2)) := by rw [pow_add]; norm_num
      _ ≤ 16 * (L : ℝ) ^ (16 * (h - i - 2)) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL₁ _) (by norm_num)
  have h₂ : ρ h ≤ 2 ^ (h - i) * ρ i := by
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Nat.sub_self, pow_zero, one_mul]
    · have h₃ : ρ h ≤ 3 / 4 * 2 ^ (h - i) * ρ i := hg i h hlt
      have h₄ : 0 ≤ 2 ^ (h - i) * ρ i := mul_nonneg (by positivity) (h₀ i)
      linarith only [h₃, h₄]
  have h₅ : (2 : ℝ) ^ (h - i) = 4 ^ (h - i) * 2⁻¹ ^ (h - i) := by rw [← mul_pow]; norm_num
  have h₆ : 0 ≤ 2⁻¹ ^ (h - i) * ρ i := mul_nonneg (by positivity) (h₀ i)
  rw [oldLayerDecay, inv_mul_le_iff₀ hpos]
  calc ρ h ≤ 2 ^ (h - i) * ρ i := h₂
    _ = 4 ^ (h - i) * (2⁻¹ ^ (h - i) * ρ i) := by rw [h₅, mul_assoc]
    _ ≤ 16 * (L : ℝ) ^ (16 * (h - i - 2)) * (2⁻¹ ^ (h - i) * ρ i) := mul_le_mul_of_nonneg_right h₁ h₆
    _ = (L : ℝ) ^ (16 * (h - i - 2)) * (16 * (2⁻¹ ^ (h - i) * ρ i)) := by ring

/-- **The room of the rotations at a site** (Core, `eq:rotation-bound`, `eq:anchor-rotation`): at every site of the layer `l` it is at least `min(1, c_ac_ρ)2^{-(n-l)}ρ_{0,l}`. -/
theorem forSmall_room_ge (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ x, K.roomFactor * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) ≤ S.room x := by
  refine (forSmall_operationCouplings B (τ := fun _ ↦ 1) fun _ ↦ one_pos).mono fun {K _ f _ _ a C n} S ⟨_, h₂, _⟩ x ↦ ?_
  obtain ⟨l, hl⟩ : ∃ l, l = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hln : l ≤ n := hl ▸ S.ℓ.sc_le x
  have hρ : 0 ≤ S.Φ.ρ.ρ₀ l := S.hΦ.valid.ρ₀_nonneg l
  have hcρ : 0 < K.cρ := K.hcθ.2.2
  have hK₁ : K.roomFactor ≤ 1 := min_le_left _ _
  have hR : 0 ≤ 2⁻¹ ^ (S.n - l) * S.Φ.ρ.ρ₀ l := mul_nonneg (by positivity) hρ
  rw [← hl]
  refine Finset.le_min' _ _ _ fun u hu ↦ ?_
  rcases Finset.mem_insert.1 hu with rfl | hu
  · refine (mul_le_of_le_one_left hR hK₁).trans ?_
    have h : S.Φ.ρ.ρ₀ l ≤ 1 * S.Φ.c.rotationRadius (max 1 l) := (h₂ l hln).1
    rw [one_mul] at h
    rw [← hl, mul_comm]
    exact mul_le_mul h (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left (le_max_right 1 l) _)) (by positivity) (hρ.trans h)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hq, hxq⟩ := Finset.mem_filter.1 hq
    obtain ⟨k₁, k₂⟩ := S.t.1.formation.anchor_layer hq hxq
    have hql : q.1 = l := by
      have k₃ : q.1 ≤ l := hl ▸ S.ℓ.le_sc_iff.2 k₁
      have k₄ : ¬ q.1 + 1 ≤ l := fun h ↦ k₂ (S.ℓ.le_sc_iff.1 (hl ▸ h))
      omega
    have hrad : S.Φ.c.collection.ρ₂ l = K.cρ * S.Φ.ρ.ρ₀ l := by
      rw [S.hanchor l (hln.trans S.ℓ.ord_le), S.hρ]
      change _ = K.cρ * (a.α₀ (min l C.k) / f)
      rw [min_eq_left (hln.trans S.ℓ.ord_le)]
    have hc : C.anchorConst = ((B.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ := by rw [CubeSystem.anchorConst, S.hCL]
    rw [hql, hrad, hc]
    calc K.roomFactor * (2⁻¹ ^ (S.n - l) * S.Φ.ρ.ρ₀ l) ≤ ((B.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * K.cρ * (2⁻¹ ^ (S.n - l) * S.Φ.ρ.ρ₀ l) := mul_le_mul_of_nonneg_right (min_le_right _ _) hR
      _ = ((B.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * (K.cρ * S.Φ.ρ.ρ₀ l) * 2⁻¹ ^ (S.n - l) := by ring

/-- **The decay over the collar of the old region** (Core, `prop:third-inside`, the factor `e^{-δLMR_{h+1}}`): for an operation with a treated component it is at most any multiple of `2^{-(n-h)}ρ_{0,h}` for small couplings, since it is at most `ε_h²`. -/
theorem forSmall_collarDecay (B : OperationBase G) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {τ : OperationConstants G B → ℝ} (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ S.ξ.treated.Nonempty →
    Real.exp (-(κ₀ * (C.L * C.M * C.R (S.old + 1)))) ≤ τ K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) := by
  have hdecay : ForSmallOperations B fun {_ _ _ _ _ a C n} S ↦ Real.exp (-(κ₀ * (C.L * C.M * C.R (S.old + 1)))) ≤ a.ε S.old * a.ε n ∧ 0 < a.ε S.old ∧ 0 < a.ε n := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    have hp : 0 < T.p₀ := by linarith only [h₁]
    have hL₁ : 1 ≤ B.L := (by norm_num : 1 ≤ 28).trans B.hL
    refine ((forSmall_collar T hp (L := B.L) (M := B.L ^ K.e) hL₁ (Nat.one_le_pow _ _ hL₁) (c := κ₀) (τ := 1) hκ₀ one_pos (ν := 0) le_rfl).and (forSmall_basic T hp (by linarith only [h₁, h₂]) h₃ one_pos 0)).mono fun a C h n S _ _ _ ↦ ?_
    have hn : n ≤ C.k := S.ℓ.ord_le
    have hlt : S.old < n := S.lt
    have hold : S.old < C.k := hlt.trans_le hn
    have hCM : C.M = B.L ^ K.e := by rw [CubeSystem.M, S.hCL, S.hCe]
    have h₄ := (h.1 S.hCL hCM S.old hold).2.2
    have hε : 0 < a.ε S.old := (h.2.1 S.old hold.le).2.2.1
    have hx : (1 : ℝ) ≤ ((C.L * C.M * C.R (S.old + 1) : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)) (pow_pos C.L_pos _))
    have h₅ := (le_mul_of_one_le_left (Real.exp_pos (-(κ₀ * ((C.L * C.M * C.R (S.old + 1) : ℕ) : ℝ)))).le hx).trans h₄
    rw [one_mul, Nat.cast_mul, Nat.cast_mul, pow_two] at h₅
    have h₆ : a.ε S.old ≤ a.ε n := h.2.2.2.1 S.old n hlt.le hn
    exact ⟨h₅.trans (mul_le_mul_of_nonneg_left h₆ hε.le), hε, hε.trans_le h₆⟩
  refine ((hdecay.and (forSmall_operationCouplings B hτ)).and (forSmall_operationDepthPower B (Kc := fun _ ↦ 2) (A := fun _ ↦ 1) (τ := fun _ ↦ 1) (fun _ ↦ one_le_two) (fun _ ↦ one_pos) fun _ ↦ one_pos)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hd, hε, hεn⟩, _, hc, _⟩, hp⟩ hne
  have hltn : S.old < n := S.lt
  have hρ (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg i
  have h₁ : a.ε S.old ≤ τ K * S.Φ.ρ.ρ₀ S.old := (hc S.old hltn.le).2
  have hdep : n - S.old = (S.op n).depth := by
    obtain ⟨X, hX⟩ := hne
    have h : (S.op n).depth < n := (S.A.h𝒳 X hX).isActive.depth_lt
    change n - (n - (S.op n).depth) = (S.op n).depth
    omega
  have h₂ : a.ε n ≤ 2⁻¹ ^ (n - S.old) := by
    have h : 2 ^ (S.op n).depth * (1 * (a.ε n + S.Φ.ρ.ρ₀ n)) ≤ 1 := hp hne
    rw [one_mul, ← hdep] at h
    rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hρ n]) (by positivity)).trans h
  calc Real.exp (-(κ₀ * (C.L * C.M * C.R (S.old + 1)))) ≤ a.ε S.old * a.ε n := hd
    _ ≤ τ K * S.Φ.ρ.ρ₀ S.old * 2⁻¹ ^ (n - S.old) := mul_le_mul h₁ h₂ hεn.le (mul_nonneg (hτ K).le (hρ _))
    _ = τ K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) := by ring

/-- **The cube of a site of the reading set lies in the support of the third link** (Core, `def:term-pieces`(i), `def:support`): for a site of the support of the pair next to the reading domain. -/
theorem Label.TermPieceChain.IsPieceGeometry.unitCube_subset_sites {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳} (hg : A.IsPieceGeometry) {x : Site C.size} (hx : x ∈ A.readingNbhd) (hxs : x ∈ ℓ.support) :
    (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).unitCube x ⊆ A.Y₁ ∩ ℓ.linkSupport := by
  have hL : 28 ≤ C.L := A.hL
  have he : 2 ≤ C.eM := (Nat.le_add_left 2 _).trans A.𝔫.toBoundaryParams.eMc_add_two_le
  have hLM : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by omega) _
  have hsc : (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := hg.sc_labelSeqOn hx
  intro z hz
  have hd : dinf z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x := by
    have h : dinf z x ≤ 2 * C.L ^ (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).toDomSeq.sc x := (DomainSeq.mem_unitCube (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁)).1 hz
    rwa [hsc] at h
  refine Finset.mem_inter.2 ⟨by_contra fun hzY ↦ ?_, ?_⟩
  · have h₁ : (4 * C.L ^ A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf z x := hg.readingMargin hx z hzY
    have h₂ : 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x ≤ (4 * C.L ^ A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n := Nat.mul_le_mul (Nat.le_add_left 2 _) (Nat.pow_le_pow_right C.L_pos (ℓ.sc_le x))
    omega
  · rcases Nat.eq_zero_or_pos (ℓ.toDomainSeq.toDomSeq.sc x) with h₀ | h₀
    · rw [h₀, pow_zero, mul_one] at hd
      have hM : 2 ≤ C.M := by
        change 2 ≤ C.L ^ C.eM
        omega
      exact ℓ.mem_linkSupport_of_dinf_le_of_mem_support (x := z) (y := x) hxs (hd.trans hM)
    · refine (ℓ.hasCollar_linkSupport hL).unitCube_subset (x := x) ?_ h₀ ((DomainSeq.mem_unitCube ℓ.toDomainSeq).2 hd)
      omega

/-- **The sites near the old region lie near the old regions of the components in `Y₁`** (Core, `def:chain-pair`(v)), for a set `Y₁` which contains every component that it meets. -/
theorem Label.AreSmallOld.mem_siteNbhd_componentsIn {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {Y₁ : Finset (Site C.size)}
    (hYX : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {x : Site C.size} (hxY : x ∈ Y₁) (hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    x ∈ siteNbhd (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hone : ℓ.AreSmallOld P {X} := fun Y hY ↦ (Finset.mem_singleton.1 hY) ▸ h𝒳 X hX
  have h₁ : x ∈ siteNbhd (ℓ.chainNbhd P {X} 2) (10 * C.L ^ eMc * C.L ^ P.oldOrder n) :=
    mem_siteNbhd.2 ⟨w, mem_chainNbhd.2 ⟨X, Finset.mem_singleton_self X, hwX⟩, hxw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))⟩
  obtain ⟨Y, hY, hxX⟩ := mem_treatedRegion.1 (hone.sc_of_mem_siteNbhd hL heMc h₁).1
  rw [Finset.mem_singleton.1 hY] at hxX
  exact mem_siteNbhd.2 ⟨w, mem_chainNbhd.2 ⟨X, mem_componentsIn.2 ⟨hX, hYX X hX ⟨x, Finset.mem_inter.2 ⟨hxX, hxY⟩⟩⟩, hwX⟩, hxw⟩

/-- **The family over the real centre near and in the old region** (Core, `prop:third-inside`, `prop:third-pair`(v)): the form is bounded by any given multiple of `ρ_{1,h}` with the decay towards the lower layers, with its first
differences, and with their modulus. The gauge of the move is close to that of the argument. The data of the components at the pair and at the gauge field of the centre have the same field of the box, so that they differ by a multiple of `a_h/a_n`
next to the old region and agree in it. -/
theorem forSmall_innerFamily [ConnectedSpace G.carrier] (B : OperationBase G) {κ κr : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκr : ∀ K, 0 < κr K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasCentreComponents → S.HasThirdField →
    ∃ (F : ℂ → Form1 N C.size) (k : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, F x μ y ∈ G.lie) ∧ ∀ y, k x y ∈ G.carrier) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        S.seq.IsCurrentMove S.Φ.c.hG S.near S.link.field.toConfig (fun x ↦ S.small (κ K) * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x)) (F (y * Complex.I)) (k (y * Complex.I)) (S.config (y * Complex.I)) ∧
        (∀ x ∈ S.near, S.seq.unitCube x ⊆ S.sites →
          IsLinkBound S.link.field.toConfig (S.seq.spacingAt x) (S.seq.toDomSeq.sc x) S.βm x (F (y * Complex.I)) (S.small (κ K) * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x))) ∧
        ∀ x ∈ S.near, S.IsNearArgument (κr K) (y * Complex.I) x (k (y * Complex.I) x)⁻¹ := by
  have hL28 : 28 ≤ B.L := B.hL
  have hL₀ : (0 : ℝ) < B.L := by exact_mod_cast (by omega : 0 < B.L)
  obtain ⟨c₀, ϱ, C₁, Aε, Cd, ρF, δ, hδ, hc₀, hC₁, hAε, hCd, hρF, H⟩ := MinimiserConstants.IsMinimalOrbit.exists_family_thirdInner (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.hKₘ B.moved B.hL
  -- the constants
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + B.βd) / 2 := ⟨_, rfl⟩
  have hβ₀ : 0 < β := by rw [hβ]; linarith only [B.hβd.1]
  have hβ₁ : β < 1 := by rw [hβ]; linarith only [B.hβd.2]
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ, cH = (InteriorSchauder.CI β + 2 * B.L) * (B.L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hcH₀ : 0 ≤ cH := by
    have h := InteriorSchauder.CI_nonneg hβ₀ hβ₁
    rw [hcH]
    positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = C₁ + 327680 * (cH * Cd) + 1 := ⟨_, rfl⟩
  have hHd : 0 ≤ cH * Cd := mul_nonneg hcH₀ hCd
  have hP₁ : 1 ≤ P := by linarith only [hP, hC₁, hHd]
  have hP₀ : 0 < P := one_pos.trans_le hP₁
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = min c₀ (1 / (4096 * (cH * Aε + 1))) := ⟨_, rfl⟩
  have hHA : 0 ≤ cH * Aε := mul_nonneg hcH₀ hAε
  have hc₁₀ : 0 < c₁ := by
    rw [hc₁]
    exact lt_min hc₀ (by positivity)
  have hrf (K : OperationConstants G B) : 0 < K.roomFactor := lt_min one_pos (mul_pos (by positivity) K.hcθ.2.2)
  have hCα (K : OperationConstants G B) : 0 < K.Cα := one_pos.trans_le K.hCα
  have hCς (K : OperationConstants G B) : 0 ≤ K.Cς := K.hCς
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : OperationConstants G B → ℝ, ∀ K, τ₀ K = min (min (κ K / (2 * P * K.Cα)) (κr K * K.roomFactor / (32 * P))) (1 / (64 * P)) := ⟨_, fun _ ↦ rfl⟩
  have hτ₀₀ (K : OperationConstants G B) : 0 < τ₀ K := by
    rw [hτ₀]
    exact lt_min (lt_min (div_pos (hκ K) (by have := hCα K; positivity)) (div_pos (mul_pos (hκr K) (hrf K)) (by positivity))) (by positivity)
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : OperationConstants G B → ℝ, ∀ K, ϑ K = min (K.nb.ε / 18) 1 := ⟨_, fun _ ↦ rfl⟩
  have hϑ₀ (K : OperationConstants G B) : 0 < ϑ K := by
    rw [hϑ]
    exact lt_min (div_pos K.hε.1 (by norm_num)) one_pos
  refine ((((forSmall_constants B (max ϱ B.L) hc₁₀).and (forSmall_sizes B (δ := fun K ↦ 1 / (64 * (K.Cς + 1))) fun K ↦ by have := hCς K; positivity)).and
    (forSmall_outerCharts B ⟨1, 0, 0, 0, 1, 1, 0, ρF, 1, 1, 1, by simp [hρF]⟩ hϑ₀)).and
    (((forSmall_layerRatio B (τ := fun K ↦ τ₀ K / (12 * (K.Cς + 1))) fun K ↦ by have := hCς K; have := hτ₀₀ K; positivity).and
      (forSmall_collarDecay B hδ (τ := fun K ↦ τ₀ K / 2) fun K ↦ half_pos (hτ₀₀ K))).and ((forSmall_room_ge B).and (forSmall_operationCouplings B (τ := fun _ ↦ 1) fun _ ↦ one_pos)))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hMc, hϱ₀, hεc⟩, hβρ, _, hsz⟩, hcha⟩, ⟨⟨Hlay, hexp⟩, hroom, _, _, hmono⟩⟩ hcc hthird
  obtain ⟨L⟩ := hthird.nonempty_thirdLink
  have hltn : S.old < n := S.lt
  have hCL : C.L = B.L := S.hCL
  have hϱ : ϱ ≤ (B.L : ℝ) ^ K.eMc := (le_max_left _ _).trans hϱ₀
  have hL : 28 ≤ C.L := S.A.hL
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hvΦ : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ i := hvΦ.ρ₀_nonneg i
  have hCςK := hCς K
  have hτK := hτ₀₀ K
  have hn₁ : 1 ≤ n := (Nat.zero_le _).trans_lt hltn
  -- the charts of the family
  obtain ⟨U₀, Bf, fm₁, -, fa, fr, fmv, -⟩ := hcha L (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  -- the geometry
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have heMc : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact ⟨he₁, hgr⟩
  have hYu : (C.cells n S.ℓ.ord_le).IsUnion S.D.Y₁ := by
    rw [hD₁]
    exact hg.cells
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by
    rw [hD₁]
    exact hg.outerPieceSaturated
  have hYY₂ : S.D.Y₁ ⊆ S.Y₂ := hD₁.le.trans hD₁₂
  obtain ⟨-, -, -, -, -, hreg₁, hcen₁⟩ := (S.hcentre S.D S.hD).1
  rw [K.hKd] at hcen₁
  -- the numbers of the rows
  have hrat : 0 ≤ C.spacing S.old / C.spacing n ∧ C.spacing S.old / C.spacing n ≤ 1 :=
    ⟨div_nonneg (C.spacing_pos _).le (C.spacing_pos n).le, (div_le_one (C.spacing_pos n)).2 (C.toScales.spacing_monotone hltn.le)⟩
  obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := (L.toSecondLink.isPoint_member (y := 0) ⟨by norm_num, by norm_num⟩).input.exists_le
  have hς₀ : 0 ≤ S.ς := by linarith only [h₃₀, h₂₀, hle, S.ht₀, (L.toSecondLink.isPoint_member (y := 0) ⟨by norm_num, by norm_num⟩).input.base_nonneg]
  have hςρ : S.ς ≤ K.Cς * S.Φ.ρ.ρ₀ n := S.hς
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = S.ς * (C.spacing S.old / C.spacing n) := ⟨_, rfl⟩
  have hw₀ : 0 ≤ w := hw ▸ mul_nonneg hς₀ hrat.1
  have hw₁ : w ≤ K.Cς * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) := by
    have h := mul_le_mul_of_nonneg_right hςρ hrat.1
    linarith only [hw, h]
  have hw₂ : w ≤ 1 / 64 := by
    have h₁ : w ≤ S.ς := hw ▸ mul_le_of_le_one_right hς₀ hrat.2
    have h₂ : S.Φ.ρ.ρ₀ n ≤ 1 / (64 * (K.Cς + 1)) := (hsz n le_rfl).1.2
    have h₃ : K.Cς * S.Φ.ρ.ρ₀ n ≤ (K.Cς + 1) * (1 / (64 * (K.Cς + 1))) := mul_le_mul (by linarith only) h₂ (hρ₀ n) (by linarith only [hCςK])
    have h₄ : (K.Cς + 1) * (1 / (64 * (K.Cς + 1))) = 1 / 64 := by
      have : K.Cς + 1 ≠ 0 := by linarith only [hCςK]
      field_simp
    linarith only [h₁, hςρ, h₃, h₄]
  have hη : 0 ≤ ϑ K ∧ 18 * ϑ K ≤ K.nb.ε ∧ ϑ K ≤ 1 := by
    have h₁ : ϑ K ≤ K.nb.ε / 18 := (hϑ K).trans_le (min_le_left _ _)
    exact ⟨(hϑ₀ K).le, by linarith only [h₁], (hϑ K).trans_le (min_le_right _ _)⟩
  -- the rows next to the old region
  have hrows : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ∀ c, S.seq.lbondCentre c ∈ S.ℓ.thirdInsideSites S.ops X 16 →
      ‖S.seq.centredRows S.sites S.link (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I))) c‖ ≤ 6 * w := by
    intro y hy X hX' c hc
    obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX'
    have hXs : (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := hXY.trans hYY₂
    have hpt := L.toSecondLink.isPoint_member hy
    have hcomp := hpt.component X hX hXs
    have hcompc := hcc.component X hX hXs
    have hdat := hcc.data_eq X hX hXs
    have hXs' := S.A.h𝒳 X hX
    obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (L.toSecondLink.member (y * Complex.I)).args.config n) := ⟨_, rfl⟩
    obtain ⟨V₁, hV₁⟩ : ∃ V₁ : ComplexData N C.toScales, V₁ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages S.centre.base.toConfig n) := ⟨_, rfl⟩
    obtain ⟨Wd, hWd⟩ : ∃ Wd : ComplexData N C.toScales, Wd = hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (L.toSecondLink.member (y * Complex.I)).args.config n) V₀ ((S.v Complex.I).f X).box ((S.v Complex.I).f X).old.toComplex := ⟨_, rfl⟩
    have hlab : (L.toSecondLink.member (y * Complex.I)).args.labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) Wd (((S.v Complex.I).f X).starForms S.ℓ X) 0 := by
      rw [hWd, hV₀]
      exact hpt.labelData X hX hXs
    have hlabc : S.centre.labelData X = hXs'.realLabelData S.A.hL S.A.𝔫 (S.A.centre.label X).data (S.A.centre.label X).coord 0 := hcomp.labelData_eq
    have hmv : ∀ (hh : (S.op n).oldOrder n ≤ C.k), ∀ b ∈ hXs'.boxBonds S.A.hL ((S.op n).oldOrder n) hh, b ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 (S.op n).depth).layerBonds ((S.op n).oldOrder n) hh → b ∈ C.bondsWithin ((S.op n).oldOrder n) hh (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3) →
        G.IsMoveOn {b} ((S.A.centre.label X).data.toComplex ((S.op n).oldOrder n)) (6 * w) (Wd ((S.op n).oldOrder n)) := by
      intro hh b hb _ _ b' hb'
      rw [Finset.mem_singleton.1 hb']
      have hBd := hXs'.boxBonds_subset_stageDataBonds S.A.hL S.A.𝔫 _ hh hb
      have k₀ : G.IsMoveOn {b} 1 w (V₀ ((S.op n).oldOrder n)) := by
        rw [hV₀, hw]
        exact hcomp.reference_move _ hh hltn b hb
      have k₁ : G.IsMoveOn {b} 1 w (V₁ ((S.op n).oldOrder n)) := by
        rw [hV₁, hw]
        exact hcompc.reference_move _ hh hltn b hb
      obtain ⟨Y, hY, hYn, hYe⟩ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ 3 * w ∧ V₀ ((S.op n).oldOrder n) b.1 b.2 = expU (Complex.I • Y) * V₁ ((S.op n).oldOrder n) b.1 b.2 :=
        (k₀.of_common B.hG k₁ (by linarith only [hw₂])) b (Finset.mem_singleton_self b)
      obtain ⟨E, hE⟩ : ∃ E : (Matrix (Fin N) (Fin N) ℂ)ˣ, E = expU (Complex.I • ((S.v Complex.I).f X).box ((S.op n).oldOrder n) b) := ⟨_, rfl⟩
      have hEG : E ∈ G.carrier := hE ▸ RetainedSmallField.expU_mem_of_lie (hcomp.box_le _ hh b hb).1
      have e₀ : Wd ((S.op n).oldOrder n) b.1 b.2 = E * V₀ ((S.op n).oldOrder n) b.1 b.2 := by
        rw [hWd, hE, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh hBd, ComplexData.piecewise_apply_of_mem hh hb]
      have e₁ : (S.A.centre.label X).data.toComplex ((S.op n).oldOrder n) b.1 b.2 = E * V₁ ((S.op n).oldOrder n) b.1 b.2 := by
        rw [← hdat, hE, hV₁, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh hBd, ComplexData.piecewise_apply_of_mem hh hb]
      refine ⟨Ad E Y, GaugeGroup.Ad_mem_lieC_of_mem hEG hY, ?_, ?_⟩
      · rw [GaugeGroup.opNorm_Ad hEG]
        linarith only [hYn, hw₀]
      · rw [e₀, e₁, hYe, ← Ad_smul, ← expU_conj]
        group
    exact S.A.h𝒳.norm_centredRows_inside (P := S.op n) S.A.hL S.A.𝔫 hX hXY (ZX := S.A.centre.label X) (Wd := Wd) (Af := ((S.v Complex.I).f X).starForms S.ℓ X) (A := S.args (y * Complex.I)) (Z := S.centre) hlab hlabc
      (b₀ := 6 * w) (by linarith only [hw₀]) (by linarith only [hw₂, Real.log_two_gt_d9]) hmv S.sites (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) c hc
  -- the family
  have hεc₀ : K.nb.ε ≤ c₀ := hεc.trans (hc₁.trans_le (min_le_left _ _))
  obtain ⟨F, k, hFr, hF⟩ := H (eMc := K.eMc) hMc hϱ (C' := C) S.A.hL (𝔫 := S.A.𝔫) hS (n := n) (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) S.A.h𝒳 (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) (Y₃ := S.Y₃) hY₁ hYu hYX (Z := S.centre) (ε := K.nb.ε) hε₀ hεc₀ hreg₁ hcen₁
    (η := ϑ K) hη.1 hη.2.1 (A := S.args) fm₁ fa fr (U₀ := U₀) (B := Bf) (k := L.k₂) fmv heMc (b₀ := 6 * w) (by linarith only [hw₀]) hrows
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 6 * w + Real.exp (-(δ * (C.L * C.M * C.R (S.old + 1)))) * ϑ K := ⟨_, rfl⟩
  have hb₀ : 0 ≤ b := by
    have h : 0 ≤ Real.exp (-(δ * (C.L * C.M * C.R (S.old + 1)))) * ϑ K := mul_nonneg (Real.exp_pos _).le hη.1
    linarith only [hb, hw₀, h]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := hr ▸ mul_nonneg (by positivity) (hρ₀ _)
  have hr₁ : r ≤ S.Φ.ρ.ρ₀ S.old := hr ▸ mul_le_of_le_one_left (hρ₀ _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hbr (hne : S.ξ.treated.Nonempty) : b ≤ τ₀ K * r := by
    obtain ⟨X, hX⟩ := hne
    have hob : S.old ≤ (S.op n).toOperationParams.baseOrder C n := (S.A.h𝒳 X hX).isActive.oldOrder_lt_baseOrder.le
    have h₁ : C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n ≤ τ₀ K / (12 * (K.Cς + 1)) * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) := Hlay ⟨X, hX⟩ S.old hob
    rw [← hr] at h₁
    have h₂ : K.Cς * (C.spacing S.old / C.spacing n * S.Φ.ρ.ρ₀ n) ≤ (K.Cς + 1) * (τ₀ K / (12 * (K.Cς + 1)) * r) := mul_le_mul (by linarith only) h₁ (mul_nonneg hrat.1 (hρ₀ n)) (by linarith only [hCςK])
    have h₃ : (K.Cς + 1) * (τ₀ K / (12 * (K.Cς + 1)) * r) = τ₀ K * r / 12 := by
      have : K.Cς + 1 ≠ 0 := by linarith only [hCςK]
      field_simp
    have h₄ : Real.exp (-(δ * (C.L * C.M * C.R (S.old + 1)))) ≤ τ₀ K / 2 * r := hr ▸ hexp ⟨X, hX⟩
    have h₅ : Real.exp (-(δ * (C.L * C.M * C.R (S.old + 1)))) * ϑ K ≤ Real.exp (-(δ * (C.L * C.M * C.R (S.old + 1)))) := mul_le_of_le_one_right (Real.exp_pos _).le hη.2.2
    linarith only [hb, hw₁, h₂, h₃, h₄, h₅]
  -- the radius of the statement
  have hq : S.ξ.treated.Nonempty → P * b ≤ S.small (κ K) := fun hne ↦ by
    have h₁ : S.Φ.ρ.ρ₀ S.old ≤ K.Cα * S.Φ.ρ.ρ₁ S.old := by
      have h : S.Φ.ρ.ρ₀ S.old ≤ S.Φ.ρ.Cα * S.Φ.ρ.ρ₁ S.old := hvΦ.ρ₀_le S.old
      have e : S.Φ.ρ.Cα = K.Cα := by rw [S.hρ]; rfl
      rwa [e] at h
    have hρ₁ : 0 ≤ S.Φ.ρ.ρ₁ S.old := hvΦ.ρ₁_nonneg _
    have h₂ : τ₀ K ≤ κ K / (2 * P * K.Cα) := (hτ₀ K).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h₃ : τ₀ K * (2 * P * K.Cα) ≤ κ K := (le_div_iff₀ (by have := hCα K; positivity)).1 h₂
    have h₄ : P * b ≤ P * (τ₀ K * (K.Cα * S.Φ.ρ.ρ₁ S.old)) := mul_le_mul_of_nonneg_left ((hbr hne).trans (mul_le_mul_of_nonneg_left (hr₁.trans h₁) hτK.le)) hP₀.le
    have h₅ : τ₀ K * (2 * P * K.Cα) * S.Φ.ρ.ρ₁ S.old ≤ κ K * S.Φ.ρ.ρ₁ S.old := mul_le_mul_of_nonneg_right h₃ hρ₁
    have h₆ : 1 / 2 ≤ S.Φ.ρ.narrowScale (1 / 2) := by
      have h : S.Φ.ρ.θ < S.Φ.ρ.narrowScale (1 / 2) := (hvΦ.narrowScale_mem hβρ (σ := 1 / 2) (by norm_num) (by norm_num)).1
      have e : S.Φ.ρ.θ = 1 / 2 := by rw [S.hρ]; rfl
      linarith only [h, e]
    have h₇ : κ K * (1 / 2 * S.Φ.ρ.ρ₁ S.old) ≤ κ K * (S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.ρ₁ S.old) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₆ hρ₁) (hκ K).le
    change P * b ≤ κ K * (S.Φ.ρ.narrowScale (1 / 2) * S.Φ.ρ.ρ₁ S.old)
    linarith only [h₄, h₅, h₇]
  -- the sites near the old region
  have hnear {x : Site C.size} (hx : x ∈ S.near) : S.ξ.treated.Nonempty ∧ x ∈ S.ξ.region ∧ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.old ∧ x ∈ (S.D.Y₁ ∩ S.ℓ.linkSupport) ∩ siteNbhd (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := by
    obtain ⟨hxs, hxn⟩ := Finset.mem_inter.1 hx
    have h₁ : x ∈ siteNbhd S.nbhd (10 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old) := siteNbhd_mono (Finset.Subset.refl _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hxn
    obtain ⟨h₂, h₃, -⟩ := S.A.h𝒳.sc_of_mem_siteNbhd hL heMc h₁
    obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h₂
    exact ⟨⟨X, hX⟩, h₂, h₃, Finset.mem_inter.2 ⟨hxs, S.A.h𝒳.mem_siteNbhd_componentsIn hL heMc hYX (Finset.mem_inter.1 hxs).1 hxn⟩⟩
  have hdec (i : ℕ) : 0 ≤ oldLayerDecay C.L S.old i := oldLayerDecay_nonneg _ _ _
  refine ⟨F, k, hFr, fun y hy ↦ ?_⟩
  obtain ⟨hFa, hka, hmv, κ', hκ', hrel⟩ := hF y hy
  rw [← hb] at hmv
  have hκ'' : ∀ x ∈ S.near, κ' x ≤ Cd * b * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x) := fun x hx ↦ by
    rw [hb]
    exact hκ' x (hnear hx).2.2.2
  have hmv' : S.seq.IsCurrentMove S.Φ.c.hG S.near S.link.field.toConfig (fun x ↦ C₁ * b * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x)) (F (y * Complex.I)) (k (y * Complex.I)) (S.config (y * Complex.I)) := by
    rw [← S.config₁_eq (y * Complex.I)]
    exact hmv.mono (fun x hx ↦ (hnear hx).2.2.2) fun x _ ↦ le_rfl
  have hC₁P : C₁ * b ≤ P * b := mul_le_mul_of_nonneg_right (by linarith only [hP, hHd]) hb₀
  refine ⟨hFa, hka, hmv'.mono (Finset.Subset.refl _) fun x hx ↦ mul_le_mul_of_nonneg_right (hC₁P.trans (hq (hnear hx).1)) (hdec _), fun x hx hxT ↦ ?_, fun x hx ↦ ?_⟩
  · -- the modulus of the first differences
    have hβm : S.βm = β := by
      change (1 + S.Φ.Q₀.βd) / 2 = β
      rw [hβ, ← S.hβd, K.hν.2.2.2.2]
    have hcost (m : ℝ) : holderDecayCost C.toScales β m = cH * m := by
      change (InteriorSchauder.CI β + 2 * (C.L : ℝ)) * ((C.L : ℝ) ^ 3 * m) = cH * m
      rw [hcH, hCL]
      ring
    have hd₀ : 0 ≤ Cd * b * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x) := mul_nonneg (mul_nonneg hCd hb₀) (hdec _)
    have hRM : 4 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := by
      have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by rw [S.h𝔫]; exact S.hmin.usesMinimiserConstants B.hr B.hG
      have h₁ : C.L ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := by
        have he : S.A.𝔫.toBoundaryParams.eMc = K.eMc := hu.eMc_eq
        rw [he, hCL]
        exact_mod_cast (le_max_right _ _).trans hϱ₀
      omega
    have hsm : 8 * holderDecayCost C.toScales β (Aε * K.nb.ε) < 1 / 256 := by
      have h₁ : K.nb.ε ≤ 1 / (4096 * (cH * Aε + 1)) := hεc.trans (hc₁.trans_le (min_le_right _ _))
      have h₂ : K.nb.ε * (4096 * (cH * Aε + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 h₁
      rw [hcost]
      linarith only [h₂, hε₀]
    have e₁ : AdF1 (fun _ ↦ ((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹) (F (y * Complex.I)) = F (y * Complex.I) := funext fun μ ↦ funext fun z ↦ by
      change Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ (F (y * Complex.I) μ z) = F (y * Complex.I) μ z
      rw [inv_one, Ad_one]
    have h := hrel.isLinkBound_decay (x := x) (d := Cd * b * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x)) (β := β) (A := (0 : Form1 N C.size)) (u := fun _ ↦ 1) (U := S.link.field.toConfig) hRM (mul_nonneg hAε hε₀.le) (hκ'' x hx) hd₀ hβ₀ hβ₁ hsm
      S.link.field.isGField_toConfig hxT (fun d _ ↦ by rw [expMul_zero_left]; exact (congrFun (congrFun (gauge_one_eq S.link.field.toConfig) d.1) d.2).symm)
      (fun z _ Z ↦ by rw [inv_one, Ad_one]; linarith only [norm_nonneg Z]) fun z _ ↦ by rw [unitNorm_zero]; norm_num
    rw [e₁, hcost] at h
    rw [hβm]
    refine h.mono ?_
    have h₁ : 327680 * (cH * Cd) * b ≤ P * b := mul_le_mul_of_nonneg_right (by linarith only [hP, hC₁]) hb₀
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (hq (hnear hx).1)) (hdec (S.seq.toDomSeq.sc x))
    linarith only [h₂]
  · -- the gauge of the move
    obtain ⟨hne, hxr, hxo, -⟩ := hnear hx
    obtain ⟨j, hj⟩ : ∃ j, j = S.seq.toDomSeq.sc x := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hjl : j ≤ l := by
      rw [hj, hl]
      refine (S.ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).2 ?_)
      exact (Finset.mem_inter.1 ((DomainSeq.mem_toDomSeq_Ω S.seq).1 (S.seq.toDomSeq.mem_sc x))).1
    have hlo : l ≤ S.old := hl ▸ hxo
    have hk₁ : ‖(k (y * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C₁ * b * oldLayerDecay C.L S.old j := by
      have h := hmv'.size_le x hx
      rw [← hj] at h
      exact (le_add_of_nonneg_left (mul_nonneg (C.spacing_pos _).le (norm_nonneg _))).trans h
    have hX₀ : 0 ≤ 2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l := mul_nonneg (by positivity) (hρ₀ l)
    have h₁ : oldLayerDecay C.L S.old j * r ≤ 16 * (2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l) := by
      have k₁ : oldLayerDecay C.L S.old j * S.Φ.ρ.ρ₀ S.old ≤ 16 * (2⁻¹ ^ (S.old - j) * S.Φ.ρ.ρ₀ j) := oldLayerDecay_mul_radius_le_pow hL hρ₀ hvΦ.growth₀ (hjl.trans hlo)
      have k₂ : S.Φ.ρ.ρ₀ j ≤ S.Φ.ρ.ρ₀ l := hmono j l hjl (hlo.trans hltn.le)
      have k₃ : (2⁻¹ : ℝ) ^ (n - S.old) * 2⁻¹ ^ (S.old - j) ≤ 2⁻¹ ^ (n - l) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc oldLayerDecay C.L S.old j * r = 2⁻¹ ^ (n - S.old) * (oldLayerDecay C.L S.old j * S.Φ.ρ.ρ₀ S.old) := by rw [hr]; ring
        _ ≤ 2⁻¹ ^ (n - S.old) * (16 * (2⁻¹ ^ (S.old - j) * S.Φ.ρ.ρ₀ j)) := mul_le_mul_of_nonneg_left k₁ (by positivity)
        _ = 16 * ((2⁻¹ ^ (n - S.old) * 2⁻¹ ^ (S.old - j)) * S.Φ.ρ.ρ₀ j) := by ring
        _ ≤ 16 * (2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l) := mul_le_mul_of_nonneg_left (mul_le_mul k₃ k₂ (hρ₀ j) (by positivity)) (by norm_num)
    obtain ⟨X₀, hX₁⟩ : ∃ X₀ : ℝ, X₀ = 2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l := ⟨_, rfl⟩
    rw [← hX₁] at h₁ hX₀
    have hPτ : 0 ≤ P * τ₀ K := mul_nonneg hP₀.le hτK.le
    have h₂ : C₁ * b * oldLayerDecay C.L S.old j ≤ 16 * (P * τ₀ K) * X₀ := by
      have k₁ : C₁ * b ≤ P * (τ₀ K * r) := hC₁P.trans (mul_le_mul_of_nonneg_left (hbr hne) hP₀.le)
      have k₂ : C₁ * b * oldLayerDecay C.L S.old j ≤ P * (τ₀ K * r) * oldLayerDecay C.L S.old j := mul_le_mul_of_nonneg_right k₁ (hdec j)
      have k₃ : P * τ₀ K * (oldLayerDecay C.L S.old j * r) ≤ P * τ₀ K * (16 * X₀) := mul_le_mul_of_nonneg_left h₁ hPτ
      linarith only [k₂, k₃]
    have hX₂ : X₀ ≤ 1 := by
      have k₁ : X₀ ≤ S.Φ.ρ.ρ₀ l := hX₁ ▸ mul_le_of_le_one_left (hρ₀ l) (pow_le_one₀ (by norm_num) (by norm_num))
      have k₂ : S.Φ.ρ.ρ₀ l ≤ 1 / (64 * (K.Cς + 1)) := (hsz l (hlo.trans hltn.le)).1.2
      have k₃ : 1 / (64 * (K.Cς + 1)) ≤ 1 := (div_le_one (by linarith only [hCςK])).2 (by linarith only [hCςK])
      exact (k₁.trans k₂).trans k₃
    have h₃ : P * τ₀ K ≤ 1 / 64 := by
      have k₁ : τ₀ K ≤ 1 / (64 * P) := (hτ₀ K).trans_le (min_le_right _ _)
      have k₂ : τ₀ K * (64 * P) ≤ 1 := (le_div_iff₀ (by positivity)).1 k₁
      linarith only [k₂]
    have h₄ : 16 * (P * τ₀ K) * X₀ ≤ 1 / 2 := by
      have k₁ : P * τ₀ K * X₀ ≤ 1 / 64 * 1 := mul_le_mul h₃ hX₂ hX₀ (by norm_num)
      linarith only [k₁]
    have h₅ : 2 * (16 * (P * τ₀ K) * X₀) ≤ κr K * S.room x := by
      have k₁ : τ₀ K ≤ κr K * K.roomFactor / (32 * P) := (hτ₀ K).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have k₂ : τ₀ K * (32 * P) ≤ κr K * K.roomFactor := (le_div_iff₀ (by positivity)).1 k₁
      have k₃ : τ₀ K * (32 * P) * X₀ ≤ κr K * K.roomFactor * X₀ := mul_le_mul_of_nonneg_right k₂ hX₀
      have k₄ : K.roomFactor * X₀ ≤ S.room x := by
        rw [hX₁, hl]
        exact hroom x
      have k₅ : κr K * (K.roomFactor * X₀) ≤ κr K * S.room x := mul_le_mul_of_nonneg_left k₄ (hκr K).le
      linarith only [k₃, k₅]
    have hk₂ : ‖(k (y * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 16 * (P * τ₀ K) * X₀ := hk₁.trans h₂
    have hk₃ : ‖(((k (y * Complex.I) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (16 * (P * τ₀ K) * X₀) := Units.norm_inv_sub_one_le_two_mul (k (y * Complex.I) x) hk₂ h₄
    have hδ₀ : 0 ≤ 16 * (P * τ₀ K) * X₀ := (norm_nonneg _).trans hk₂
    have hanc : AnchorBound (k (y * Complex.I) x)⁻¹ (κr K * S.room x) := by
      refine ⟨hk₃.trans h₅, ?_⟩
      rw [inv_inv]
      exact hk₂.trans ((by linarith only [hδ₀] : 16 * (P * τ₀ K) * X₀ ≤ 2 * (16 * (P * τ₀ K) * X₀)).trans h₅)
    exact ⟨fun h ↦ absurd hxr h, fun _ ↦ ⟨1, G.carrier.one_mem, by rw [inv_one, mul_one]; exact hanc⟩, fun _ _ _ ↦ hanc⟩

end CoreLean.WilsonLoop

end
