module

public import CoreLean.WilsonLoop.Core.AverageRadius
public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.RootFlowBase

/-!
# The base of a pair, continued by its gauge field

Core, `def:label`, `def:chain-pair`, `lem:collar-flow`: a pair is given on the bonds of the support of its label, and the chain at the pair is formed on a support with one more layer of cubes. On the bonds between the two supports the pair is its gauge field. All
these bonds lie in the layer zero, thus their values are data, and the base of the pair, continued by the gauge field, is still the transform of the minimiser of its own averages.

## Main statements

* `DomainSeq.IsRegularCentre.exists_isMinimiserAtDefined_data`: the minimiser about a regular centre is defined at the data of the centre.
* `baseRadius`: the number below which `a^v_0` is for the extension of a base.
* `HasSupportMovedMinimiser.exists_isFlowBase_extend`: **the continued base is a base of the flow** on the larger support.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField SmallFieldBlocks LocalisedSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The minimiser about a regular centre is defined at the data of the centre** (Core, `def:chain-pair`(ii)), for a small number `a^v_0`. -/
theorem DomainSeq.IsRegularCentre.exists_isMinimiserAtDefined_data (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}, 2 * S.L ≤ R * S.L ^ e → D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → 0 ≤ a₀v → a₀v ≤ c →
      ∀ {Z : MinimiserCentre G S}, D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.radius → D.IsMinimiserAtDefined hG W a₀v Z Z.data.toComplex := by
  obtain ⟨c, hc, hmin⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e he R _ D W a₀v a₁v B₃ hRM H hcol ha₀ hac Z hZ hρ
  have hmove (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (Z.data.toComplex i) 0 (Z.data.toComplex i) := fun b _ ↦
    ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, by rw [smul_zero, expU_zero, one_mul]⟩
  have hrows := DomainSeq.centredRows_mem_rowPolydiscC hG le_rfl (by linarith only [Real.log_two_gt_d9]) hmove
  refine hmin hS D hRM W hcol a₀v Z.radius Z.bound Z.data Z.field hZ.isBase a₀v ha₀ hac ?_ _ (fun b ↦ ?_) ⟨hrows.1, hrows.2.trans hρ⟩ ?_
  · exact hZ.restrict_field ▸ (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hZ.isRegularData).1.1
  · exact ((DomainSeq.isMoveOn_piecewise_centre hG le_rfl hmove _ b.2.1).norm_mul_inv_sub_one_le (by norm_num) (D.mem_layerBonds_lbondSite b)).trans_lt (by norm_num)
  · exact (mul_eq_zero_of_right Z.bound (le_antisymm hrows.2 (norm_nonneg _))).trans_le hc.le

/-- **The number below which `a^v_0` is** for the extension of a base (Core, `sec:constants`): the smallest one of those of the averages at complex data, of the minimiser at the averages of a base, and of the minimiser at the data of its centre. It depends on `G`, `r` and `L` only. -/
def baseRadius (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  min (averageRadius hr hG L) (min (exists_isMinimiserAtDefined_of_isBaseRep (N := N) hr hG L).choose (DomainSeq.IsRegularCentre.exists_isMinimiserAtDefined_data (hr := hr) hG L).choose)

theorem baseRadius_pos (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : 0 < baseRadius hr hG L :=
  lt_min (averageRadius_pos hr hG L) (lt_min (exists_isMinimiserAtDefined_of_isBaseRep (N := N) hr hG L).choose_spec.choose_spec.1 (DomainSeq.IsRegularCentre.exists_isMinimiserAtDefined_data (hr := hr) hG L).choose_spec.1)

/-- **The base of a pair, continued by its gauge field, is a base of the flow** (Core, `def:chain-pair`, `lem:collar-flow`, `lem:support`): there are `c > 0`, `A₁ ≥ 1` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following
property. Let `T'` be a support inside the support `Y` of a localised setting, such that both ends of every bond of `Y` which is not a bond of `T'` lie in the layer zero. Let `W = e^{ia₀𝐒}U` be a base over the reference field `U` on `Y`, which on `T'` is the transform by `g₀` of the
minimiser of its averages about a centre `Z'` with the data of `U`. Then `W` is a base of the flow on `Y`, with the transformation `g₀` on `T'` and `1` elsewhere. -/
theorem HasSupportMovedMinimiser.exists_isFlowBase_extend [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A₁ ϱ : ℝ, 0 < c ∧ 1 ≤ A₁ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers}, K.Fits 𝔖.D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → K.a₀v ≤ baseRadius hr hG L → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T T' : 𝔖.D'.Support K.eM₁ heM₁ K.R₂), T.sites = 𝔖.Y → T'.sites ⊆ 𝔖.Y →
      (∀ b ∈ bondsIn 𝔖.Y, b ∉ bondsIn T'.sites → 𝔖.D'.toDomSeq.sc b.2 = 0 ∧ 𝔖.D'.toDomSeq.sc (b.2 + unit _ b.1) = 0) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {U : SupportField G 𝔖.X} {Z Z' : MinimiserCentre G S} {t : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c → 𝔖.IsReferenceCentre hr hG ν U Z → IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε → 𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε Z.data Z →
      IsRegularData hr 𝔖.D' T'.sites Z'.data ε → 𝔖.D'.IsCentreAt hr hG T'.sites K.a₀v K.a₁v Kd ε Z'.data Z' → (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi T'.sites → Z'.data i b.1 b.2 = Z.data i b.1 b.2) →
      ∀ {τ₀ : ℝ} {A : Form1 N S.size} {W : Config N S.size}, 0 ≤ τ₀ → τ₀ ≤ c → A₁ * τ₀ ≤ ν.radius → A₁ * τ₀ ≤ ε → IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig A W →
      ∀ {g₀ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, EqOnBondsIn T'.sites W ((𝔖.D'.minimiserAt hG T'.sites Z' (S.complexAverages W)).gauge g₀) → (∀ x ∈ T'.sites, g₀ x ∈ G.complexified) → (∀ x ∈ T'.sites, g₀ (bc 𝔖.D'.toDomSeq x) = 1) →
      (∀ x ∈ T'.sites, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (g₀ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (g₀ x)⁻¹ X‖ ≤ 2 * ‖X‖) →
      𝔖.IsFlowBase hG ν U Z τ₀ ⟨W, A, fun x ↦ if x ∈ T'.sites then g₀ x else 1⟩ := by
  obtain ⟨c₁, A₂, ϱ₁, hc₁, hA₂, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  obtain ⟨K₁, hc₂, hK₁, hdef⟩ := (exists_isMinimiserAtDefined_of_isBaseRep (N := N) hr hG L).choose_spec
  obtain ⟨c₂, hc₂e⟩ : ∃ c₂ : ℝ, c₂ = (exists_isMinimiserAtDefined_of_isBaseRep (N := N) hr hG L).choose := ⟨_, rfl⟩
  rw [← hc₂e] at hc₂ hdef
  obtain ⟨hc₃, hav⟩ := (DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose_spec
  obtain ⟨c₃, hc₃e⟩ : ∃ c₃ : ℝ, c₃ = averageRadius hr hG L := ⟨_, rfl⟩
  change 0 < averageRadius hr hG L at hc₃
  rw [← hc₃e] at hc₃
  obtain ⟨-, hdata⟩ := (DomainSeq.IsRegularCentre.exists_isMinimiserAtDefined_data (hr := hr) hG L).choose_spec
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd₀ : 0 < Kd.Cd := zero_lt_one.trans_le hCd
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Kd.Cd * (1 + Kd.B₆) := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hA₂₀ : 0 ≤ A₂ := zero_le_one.trans hA₂
  refine ⟨min (min c₁ c₂) (min c₃ (min c₂ c₃ / q)), A₂ * K₁, ϱ₁, by positivity, by nlinarith only [hA₂, hK₁], ?_⟩
  intro S hSL hmT e e' he he' R R' _ 𝔖 ν hfit hϱ hM hR ha₀ ha₁ hac heM₁ T T' hTY hT' hlay ε hε hεc U Z Z' t hU ht htc hZ hreg hcen hreg' hcen' hZZ τ₀ A W hτ hτc hτν hτε hW g₀ hWg hg hgb hgA
  rw [baseRadius, le_min_iff, le_min_iff, ← hc₂e] at hac
  simp only [le_min_iff] at hεc htc hτc
  have H := hK.minimiserHyp hfit T
  have H' := hK.minimiserHyp hfit T'
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := hTY ▸ H.hasCollar
  have hU₀ : 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v K.B₃ := by
    rw [ha₀, ha₁]
    exact hTY ▸ H.toMinimiserUniquenessHyp
  have hν₀ : 0 ≤ ν.a₀v := ha₀ ▸ K.a₀v_pos.le
  -- the polydisc of the centre is small
  have hbd : 0 ≤ Z.bound := hcen.bound_eq ▸ hB₆
  have hrd : 0 ≤ Z.radius := hcen.radius_eq ▸ mul_nonneg hCd₀.le hε
  have hεq : ε * q ≤ min c₂ c₃ := (le_div_iff₀ hq₀).1 hεc.2.2
  have hεr : Z.radius ≤ ε * q := by
    rw [hcen.radius_eq, hq, mul_comm ε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hε, hB₆]) hCd₀.le
  have hεb : Z.bound * Z.radius ≤ ε * q := by
    rw [hcen.radius_eq, hcen.bound_eq, hq]
    nlinarith only [mul_nonneg hCd₀.le hε]
  -- the averages of the base are a move of the data, and the minimiser is defined there
  have hKτ : K₁ * τ₀ ≤ A₂ * K₁ * τ₀ := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hK₁) hτ) hA₂
  obtain ⟨-, hmove, hWdef⟩ := hdef hSL hmT 𝔖 ν H.two_mul_L_le hU₀ hcol hν₀ (ha₀.trans_le hac.2.1) hU ht htc.1.2 hZ hbd (hεb.trans (hεq.trans (min_le_left _ _))) hτ hτc.1.2 (hKτ.trans hτν) hW
  obtain ⟨V, hV⟩ : ∃ V : ComplexData N S, V = S.complexAverages W := ⟨_, rfl⟩
  rw [← hV] at hmove hWdef hWg
  obtain ⟨P, hP⟩ : ∃ P : Config N S.size, P = 𝔖.D'.minimiserAt hG 𝔖.Y Z V := ⟨_, rfl⟩
  have hcells {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : S.bondCells hi b ⊆ 𝔖.Y :=
    hcol.containsLayerBlocks H.two_mul_L_le i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2
  have hPV (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : S.complexAverages P i b.1 b.2 = V i b.1 b.2 := by
    rw [hP]
    exact hav hSL hmT 𝔖.D' H.two_mul_L_le 𝔖.Y hcol ν.a₀v Z hν₀ (ha₀.trans_le hac.1) hbd ((hεr.trans (hεq.trans (min_le_right _ _))).trans_eq hc₃e) ((hεb.trans (hεq.trans (min_le_right _ _))).trans_eq hc₃e) V hWdef i hi b hb (hcells hi hb hbY)
  -- the averages of the field of the centre are its data
  have hZV (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) : S.complexAverages Z.field.toConfig i b.1 b.2 = Z.data.toComplex i b.1 b.2 := by
    have hZc := hdata hSL H.two_mul_L_le hU₀ hcol hν₀ (ha₀.trans_le hac.2.2) hZ.toIsRegularCentre hrd
    have h := hav hSL hmT 𝔖.D' H.two_mul_L_le 𝔖.Y hcol ν.a₀v Z hν₀ (ha₀.trans_le hac.1) hbd ((hεr.trans (hεq.trans (min_le_right _ _))).trans_eq hc₃e) ((hεb.trans (hεq.trans (min_le_right _ _))).trans_eq hc₃e) Z.data.toComplex hZc i hi b hb (hcells hi hb hbY)
    rwa [show 𝔖.D'.minimiserAt hG 𝔖.Y Z Z.data.toComplex = Z.field.toConfig from hZ.toIsRegularCentre.centredMinimiser_eq fun i hi b _ _ ↦ Data.toComplex_apply _ _ _ _] at h
  -- on the smaller support this minimiser is that of the pair
  have hPT : EqOnBondsIn T'.sites P (𝔖.D'.minimiserAt hG T'.sites Z' V) := by
    have hm' (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi T'.sites) (Z'.data.toComplex i) 0 (S.complexAverages Z.field.toConfig i) := by
      intro b hb
      obtain ⟨h₁, h₂⟩ := mem_inter.1 hb
      refine ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, ?_⟩
      rw [smul_zero, expU_zero, one_mul, hZV i hi b h₁ (Scales.bondsWithin_mono hT' h₂), Data.toComplex_apply, Data.toComplex_apply, hZZ i hi b h₁ h₂]
    obtain ⟨-, -, h⟩ := hres hmT (D := 𝔖.D') (D' := 𝔖.D') hfit hϱ hM hR hfit hϱ hM hR T T' (hTY ▸ hT') (fun _ ↦ subset_rfl) hε hεc.1.1 (hTY ▸ hreg) (hTY ▸ hcen) hreg' hcen' (mul_nonneg (zero_le_one.trans hK₁) hτ) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact hτε) hm' (V := V) (hTY ▸ hmove)
    rw [hTY] at h
    have he : 𝔖.D'.minimiserAt hG T'.sites Z' (S.complexAverages P) = 𝔖.D'.minimiserAt hG T'.sites Z' V := DomainSeq.minimiserAt_congr fun i hi b hb hbT ↦ hPV i hi b hb (Scales.bondsWithin_mono hT' hbT)
    rw [hP] at he ⊢
    exact fun b hb ↦ (h b hb).trans (congrFun (congrFun he b.1) b.2)
  -- a site of the layer zero is the centre of its block
  have hbc₀ {x : Site S.size} (hx : 𝔖.D'.toDomSeq.sc x = 0) : bc 𝔖.D'.toDomSeq x = x := by
    refine bc_eq_self_of_inLat 𝔖.D'.toDomSeq fun μ ↦ ⟨(x μ).val, ?_⟩
    rw [hx, pow_zero, Nat.cast_one, one_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hg₀ {x : Site S.size} (hx : 𝔖.D'.toDomSeq.sc x = 0) : (if x ∈ T'.sites then g₀ x else 1) = 1 := by
    split_ifs with h
    · have h₁ := hgb x h
      rwa [hbc₀ hx] at h₁
    · rfl
  refine ⟨hW, hV ▸ hWdef, ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ X ↦ ?_⟩
  · intro b hb
    change W b.1 b.2 = (𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages W)).gauge (fun x ↦ if x ∈ T'.sites then g₀ x else 1) b.1 b.2
    rw [← hV, ← hP]
    by_cases hbT : b ∈ bondsIn T'.sites
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hbT
      rw [hWg b hbT, Config.gauge, Config.gauge, ite_eq_left h₁, ite_eq_left h₂, hPT b hbT]
    · obtain ⟨h₁, h₂⟩ := hlay b hb hbT
      rw [Config.gauge, hg₀ h₁, hg₀ h₂, inv_one, one_mul, mul_one]
      -- the bond is a datum of the layer zero
      have hΩ {x : Site S.size} (hx : 𝔖.D'.toDomSeq.sc x = 0) : x ∉ 𝔖.D'.Ω 1 := fun h ↦ by
        have h' := (𝔖.D'.toDomSeq.mem_iff x 1).1 (𝔖.D'.mem_toDomSeq_Ω.2 h)
        omega
      have hl : (b.1, b.2.cast S.cellNum_zero.symm) ∈ 𝔖.D'.layerBonds 0 (Nat.zero_le _) := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨hΩ h₁, hΩ h₂⟩
      have hbY : (b.1, b.2.cast S.cellNum_zero.symm) ∈ S.bondsWithin 0 (Nat.zero_le _) 𝔖.Y := by
        refine Scales.mem_bondsWithin.2 ⟨?_, ?_⟩
        · exact (S.centre_cells_zero_cast b.2).symm ▸ (mem_bondsIn.1 hb).1
        · exact (S.centre_cells_zero_cast_add_unit b.2 b.1).symm ▸ (mem_bondsIn.1 hb).2
      have h₀ (Q : Config N S.size) : S.complexAverages Q 0 b.1 (b.2.cast S.cellNum_zero.symm) = Q b.1 b.2 := by
        rw [Scales.complexAverages_of_le _ (Nat.zero_le _)]
        change (Q.cast S.size_eq_nn) b.1 ((b.2.cast S.cellNum_zero.symm).cast (Scales.cellNum_eq_nn (Nat.zero_le _))) = Q b.1 b.2
        rw [Site.cast_cast, Config.cast_apply_cast]
      rw [← h₀ W, ← h₀ P, ← hV]
      exact (hPV 0 (Nat.zero_le _) _ hl hbY).symm
  · change (if x ∈ T'.sites then g₀ x else 1) ∈ G.complexified
    split_ifs with h
    exacts [hg x h, one_mem _]
  · change (if bc 𝔖.D'.toDomSeq x ∈ T'.sites then g₀ (bc 𝔖.D'.toDomSeq x) else 1) = 1
    split_ifs with h
    · have h₁ := hgb _ h
      rwa [bc_bc] at h₁
    · rfl
  · change ‖Ad (if x ∈ T'.sites then g₀ x else 1) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (if x ∈ T'.sites then g₀ x else 1)⁻¹ X‖ ≤ 2 * ‖X‖
    split_ifs with h
    · exact hgA x h X
    · have h₁ : Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) X = X := by simp only [Ad, Units.val_one, inv_one, one_mul, mul_one]
      rw [inv_one, h₁]
      exact ⟨by linarith only [norm_nonneg X], by linarith only [norm_nonneg X]⟩

end CoreLean.WilsonLoop

end
